#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_rewriter_internal.hpp"
#include "theory/bv/aig.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

using namespace rewriter_detail;

namespace {

uint32_t idx_u32(std::string_view s) {
    return static_cast<uint32_t>(std::stoul(std::string(s)));
}

bool is_const_or_extract(const Term* t) {
    if (t->is_constant()) return true;
    if (t->is_application()) {
        std::string_view fn = t->as_app()->function()->name();
        if (fn == smtlib::EXTRACT || fn == smtlib::ZERO_EXTEND || fn == smtlib::SIGN_EXTEND ||
            fn == smtlib::CONCAT) return true;
    }
    return false;
}

} // namespace

FunctionSymbol* BvRewriter::get_extract_fn(Sort* arg_sort, uint32_t hi, uint32_t lo) {
    ExtractFnKey key{arg_sort, (static_cast<uint64_t>(hi) << 32) | lo};
    if (auto it = extract_fn_cache_.find(key); it != extract_fn_cache_.end()) {
        return it->second;
    }
    std::array<std::string, 2> idxs{std::to_string(hi), std::to_string(lo)};
    std::array<std::string_view, 2> svs{idxs[0], idxs[1]};
    std::array<Sort*, 1> s1{arg_sort};
    FunctionSymbol* fn = th_.get_function_with_result(smtlib::EXTRACT, svs, nullptr, s1);
    if (extract_fn_cache_.size() < 65536) {
        extract_fn_cache_.emplace(key, fn);
    }
    return fn;
}

Term* BvRewriter::rewrite_extract(FunctionSymbol* fn, Term* arg, uint32_t hi, uint32_t lo, uint32_t depth) {
    constexpr uint32_t kMaxExtractDepth = 32;
    if (cur_term_req_ && (++extract_steps_ & 4095u) == 0 &&
        cur_term_req_->is_termination_requested()) {
        throw BvTimeout{};
    }
    uint32_t aw = arg->sort()->bitvec_width();
    if (lo == 0 && hi == aw - 1) return arg;
    uint32_t out_w = hi - lo + 1;
    if (arg->is_constant()) {
        BigInt v = arg->as_const()->rational().numerator();
        return th_.bitvec_const(bv_mask(BigInt::smt_div(v, cached_pow2(lo)), out_w), out_w);
    }
    if (!arg->is_application()) {
        return th_.term(fn ? fn : get_extract_fn(arg->sort(), hi, lo), arg);
    }
    ExtractKey key{arg, (static_cast<uint64_t>(hi) << 32) | lo};
    if (auto cit = extract_cache_.find(key); cit != extract_cache_.end()) {
        return cit->second;
    }
    if (depth >= kMaxExtractDepth) {
        return th_.term(fn ? fn : get_extract_fn(arg->sort(), hi, lo), arg);
    }
    auto compute = [&]() -> Term* {
    auto* ia = arg->as_app();
    std::string_view iname = ia->function()->name();
    auto make_extract = [&](Term* x, uint32_t ehi, uint32_t elo) -> Term* {
        return rewrite_extract(nullptr, x, ehi, elo, depth + 1);
    };
    auto make_concat = [&](Term* hi_t, Term* lo_t) -> Term* {
        Sort* s2[2] = {hi_t->sort(), lo_t->sort()};
        return th_.term(th_.get_function(smtlib::CONCAT, s2), hi_t, lo_t);
    };
    auto make_bvnot = [&](Term* x) -> Term* {
        Sort* s1[1] = {x->sort()};
        return th_.term(th_.get_function(smtlib::BVNOT, s1), x);
    };

    if (iname == smtlib::EXTRACT && ia->num_params() == 1) {
        uint32_t lo2 = idx_u32(ia->function()->indices()[1]);
        return make_extract(ia->param(0), hi + lo2, lo + lo2);
    }
    if (iname == smtlib::ZERO_EXTEND && ia->num_params() == 1) {
        Term* inner = ia->param(0);
        uint32_t iw = inner->sort()->bitvec_width();
        if (lo >= iw) return th_.bitvec_const(BigInt(0), out_w);
        if (hi < iw) return make_extract(inner, hi, lo);
        return make_concat(th_.bitvec_const(BigInt(0), hi - iw + 1), make_extract(inner, iw - 1, lo));
    }
    if (iname == smtlib::SIGN_EXTEND && ia->num_params() == 1) {
        Term* inner = ia->param(0);
        uint32_t iw = inner->sort()->bitvec_width();
        if (hi < iw) return make_extract(inner, hi, lo);
        if (lo >= iw - 1) {
            Term* sign = make_extract(inner, iw - 1, iw - 1);
            if (out_w == 1) return sign;
            std::string rep_s = std::to_string(out_w);
            std::array<std::string_view, 1> svs{rep_s};
            std::array<Sort*, 1> s1{sign->sort()};
            return th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), sign);
        }
        std::string rep_s = std::to_string(hi - iw + 1);
        std::array<std::string_view, 1> svs{rep_s};
        Term* sign = make_extract(inner, iw - 1, iw - 1);
        std::array<Sort*, 1> s1{sign->sort()};
        Term* pad = (hi - iw + 1 == 1) ? sign : th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), sign);
        return make_concat(pad, make_extract(inner, iw - 1, lo));
    }
    if (iname == smtlib::CONCAT && ia->num_params() == 2) {
        Term* left = ia->param(0);  // high bits
        Term* right = ia->param(1); // low bits
        uint32_t rw = right->sort()->bitvec_width();
        if (hi < rw) return make_extract(right, hi, lo);
        if (lo >= rw) return make_extract(left, hi - rw, lo - rw);
        // Spanning boundary: concat upper slice of left with lower slice of right
        return make_concat(make_extract(left, hi - rw, 0), make_extract(right, rw - 1, lo));
    }
    if (iname == smtlib::BVNOT && ia->num_params() == 1) {
        Term* inner = ia->param(0);
        // Push extract through (bvnot (concat a b)) and (bvnot ((_ extract ...) x))
        if (inner->is_application()) {
            auto* i2 = inner->as_app();
            std::string_view n2 = i2->function()->name();
            if (n2 == smtlib::EXTRACT && i2->num_params() == 1) {
                uint32_t lo2 = idx_u32(i2->function()->indices()[1]);
                return make_bvnot(make_extract(i2->param(0), hi + lo2, lo + lo2));
            }
            if (n2 == smtlib::CONCAT && i2->num_params() == 2) {
                uint32_t rw = i2->param(1)->sort()->bitvec_width();
                if (hi < rw) return make_bvnot(make_extract(i2->param(1), hi, lo));
                if (lo >= rw) return make_bvnot(make_extract(i2->param(0), hi - rw, lo - rw));
                return make_concat(make_bvnot(make_extract(i2->param(0), hi - rw, 0)),
                                   make_bvnot(make_extract(i2->param(1), rw - 1, lo)));
            }
        }
        return make_bvnot(make_extract(inner, hi, lo));
    }
    if (iname == smtlib::BVSHL && ia->num_params() == 2 && ia->param(1)->is_constant()) {
        BigInt kb = ia->param(1)->as_const()->rational().numerator();
        if (kb >= BigInt(aw) || kb > BigInt(hi)) return th_.bitvec_const(BigInt(0), out_w);
        uint32_t k = static_cast<uint32_t>(kb.to_u64());
        if (k == 0) return make_extract(ia->param(0), hi, lo);
        if (lo >= k) return make_extract(ia->param(0), hi - k, lo - k);
        return make_concat(make_extract(ia->param(0), hi - k, 0), th_.bitvec_const(BigInt(0), k - lo));
    }
    if (iname == smtlib::BVLSHR && ia->num_params() == 2 && ia->param(1)->is_constant()) {
        BigInt kb = ia->param(1)->as_const()->rational().numerator();
        if (kb >= BigInt(aw) || kb >= BigInt(aw - lo)) return th_.bitvec_const(BigInt(0), out_w);
        uint32_t k = static_cast<uint32_t>(kb.to_u64());
        if (k == 0) return make_extract(ia->param(0), hi, lo);
        if (k < aw - hi) return make_extract(ia->param(0), hi + k, lo + k);
        return make_concat(th_.bitvec_const(BigInt(0), hi + k - (aw - 1)), make_extract(ia->param(0), aw - 1, lo + k));
    }
    if (iname == smtlib::BVASHR && ia->num_params() == 2 && ia->param(1)->is_constant()) {
        BigInt kb = ia->param(1)->as_const()->rational().numerator();
        if (kb == BigInt(0)) return make_extract(ia->param(0), hi, lo);
        if (kb < BigInt(aw)) {
            uint32_t k = static_cast<uint32_t>(kb.to_u64());
            if (k < aw - hi) return make_extract(ia->param(0), hi + k, lo + k);
        }
    }
    if (iname == smtlib::ITE && ia->num_params() == 3 &&
        (is_const_or_extract(ia->param(1)) || is_const_or_extract(ia->param(2)))) {
        Term* t1 = make_extract(ia->param(1), hi, lo);
        Term* t2 = make_extract(ia->param(2), hi, lo);
        if (t1 == t2) return t1;
        return th_.mk_ite(ia->param(0), t1, t2);
    }
    if ((iname == smtlib::BVAND || iname == smtlib::BVOR || iname == smtlib::BVXOR) &&
        ia->num_params() == 2) {
        auto is_const_val_extract = [](const Term* t) noexcept {
            return t->is_constant() ||
                   (t->is_application() && t->as_app()->function()->name() == smtlib::EXTRACT);
        };
        if (is_const_val_extract(ia->param(0)) || is_const_val_extract(ia->param(1))) {
            Term* a = make_extract(ia->param(0), hi, lo);
            Term* b = make_extract(ia->param(1), hi, lo);
            if (a->id() > b->id()) std::swap(a, b);
            Sort* s2[2] = {a->sort(), b->sort()};
            return th_.term(th_.get_function(iname, s2), a, b);
        }
    }
    if (lo == 0 && iname == smtlib::BVNEG && ia->num_params() == 1 && out_w < aw) {
        Term* a = make_extract(ia->param(0), hi, 0);
        Sort* s1[1] = {a->sort()};
        return th_.term(th_.get_function(smtlib::BVNEG, s1), a);
    }
    if (lo == 0 && (iname == smtlib::BVADD || iname == smtlib::BVSUB || iname == smtlib::BVMUL) &&
        ia->num_params() >= 2 &&
        (out_w <= aw / 2 || (ia->num_params() == 2 && (ia->param(0)->is_constant() || ia->param(1)->is_constant())))) {
        auto ps_ext = ia->parameters();
        std::vector<Term*> ex_ps;
        ex_ps.reserve(ps_ext.size());
        for (Term* p : ps_ext) ex_ps.push_back(make_extract(p, hi, 0));
        if (iname == smtlib::BVADD || iname == smtlib::BVMUL) {
            std::sort(ex_ps.begin(), ex_ps.end(), [](Term* x, Term* y) { return x->id() < y->id(); });
        }
        Sort* s2[2] = {ex_ps[0]->sort(), ex_ps[0]->sort()};
        FunctionSymbol* ef = th_.get_function(iname, s2);
        Term* acc = ex_ps[0];
        for (size_t i = 1; i < ex_ps.size(); ++i) {
            acc = th_.term(ef, acc, ex_ps[i]);
        }
        return acc;
    }
    return th_.term(fn ? fn : get_extract_fn(arg->sort(), hi, lo), arg);
    };
    Term* res = compute();
    extract_cache_.emplace(key, res);
    return res;
}

Term* BvRewriter::rewrite_app_bv_bitops(
    ApplicationTerm* app,
    std::vector<Term*>& ps,
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst) {
    (void)subst;
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    Sort* rs = app->sort()->real_sort();
    uint32_t w = rs->bitvec_width();
    const BigInt& mod = cached_pow2(w);
    const BigInt& all1 = cached_all1(w);
    auto bv_val = [](Term* x) { return x->as_const()->rational().numerator(); };
    auto mk_bvneg = [&](Term* x) -> Term* { return mk_bvneg_term(th_, rs, w, x); };

    if (name == smtlib::BVNOT && ps.size() == 1) {
        if (ps[0]->is_constant()) return th_.bitvec_const(all1 - bv_val(ps[0]), w);
        if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNOT &&
            ps[0]->as_app()->num_params() == 1) {
            return ps[0]->as_app()->param(0);
        }
        // BV_NOT_BV_NEG: (bvnot (bvneg x)) == x - 1 == x + all1 (mod 2^w)
        if (w >= 2 && ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNEG &&
            ps[0]->as_app()->num_params() == 1) {
            Term* inner = ps[0]->as_app()->param(0);
            if (inner->is_constant()) return th_.bitvec_const(bv_mask(bv_val(inner) + all1, w), w);
            Sort* s2[2] = {rs, rs};
            return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(all1, w), inner);
        }
        // De Morgan shrinkage (massive win on Alive2 undef masks!):
        // (bvnot (bvor (bvnot x) y)) -> (bvand x (bvnot y)) when at least one child is a bvnot
        if (ps[0]->is_application() && ps[0]->as_app()->num_params() == 2) {
            auto* ia = ps[0]->as_app();
            std::string_view inn = ia->function()->name();
            if (inn == smtlib::BVOR || inn == smtlib::BVAND) {
                Term* x0 = ia->param(0);
                Term* x1 = ia->param(1);
                bool n0 = x0->is_application() && x0->as_app()->function()->name() == smtlib::BVNOT && x0->as_app()->num_params() == 1;
                bool n1 = x1->is_application() && x1->as_app()->function()->name() == smtlib::BVNOT && x1->as_app()->num_params() == 1;
                if (n0 || n1) {
                    Sort* s1[1] = {rs};
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                    Term* nx0 = n0 ? x0->as_app()->param(0) : th_.term(notf, x0);
                    Term* nx1 = n1 ? x1->as_app()->param(0) : th_.term(notf, x1);
                    return th_.term(th_.get_function(inn == smtlib::BVOR ? smtlib::BVAND : smtlib::BVOR, s2), nx0, nx1);
                }
            }
        }
        return th_.term(fn, ps[0]);
    }
    if (name == smtlib::BVAND) {
        BigInt cmask = all1;
        std::vector<Term*> flat;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        size_t expanded = 0;
        bool simplified = false;
        constexpr size_t MAX_FLAT = 16;
        for (Term* p : ps) {
            std::vector<Term*> st{p};
            while (!st.empty()) {
                Term* x = st.back(); st.pop_back();
                if (x->is_constant()) {
                    cmask = cmask & bv_val(x);
                    simplified = true;
                    if (cmask.is_zero()) return th_.bitvec_const(BigInt(0), w);
                    continue;
                }
                if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVAND) {
                    ++expanded;
                    for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                    continue;
                }
                if (seen.insert(x).second) flat.push_back(x);
                else simplified = true;
            }
        }
        for (Term* x : flat) {
            if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                seen.count(x->as_app()->param(0))) {
                return th_.bitvec_const(BigInt(0), w);
            }
        }
        // Absorption: (and a (or a b)) -> a, plus BV_AND_XOR / BV_AND_XNOR.
        if (flat.size() == 2 && cmask == all1) {
            auto absorbs = [](Term* x, Term* y) {
                if (!y->is_application() || y->as_app()->function()->name() != smtlib::BVOR ||
                    y->as_app()->num_params() != 2) return false;
                return y->as_app()->param(0) == x || y->as_app()->param(1) == x;
            };
            if (absorbs(flat[0], flat[1])) return flat[0];
            if (absorbs(flat[1], flat[0])) return flat[1];
            auto try_and_xor = [&](Term* x, Term* y) -> Term* {
                if (!y->is_application()) return nullptr;
                bool inv_xor = false;
                Term* xy = y;
                if (xy->as_app()->function()->name() == smtlib::BVNOT && xy->as_app()->num_params() == 1) {
                    inv_xor = true;
                    xy = xy->as_app()->param(0);
                }
                if (!xy->is_application() || xy->as_app()->function()->name() != smtlib::BVXOR ||
                    xy->as_app()->num_params() != 2) return nullptr;
                Term* u = xy->as_app()->param(0);
                Term* v = xy->as_app()->param(1);
                Sort* s1[1] = {rs};
                Sort* s2[2] = {rs, rs};
                FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                FunctionSymbol* andf = th_.get_function(smtlib::BVAND, s2);
                auto mk_res = [&](Term* other, bool neg_other) -> Term* {
                    Term* rhs = neg_other ? th_.term(notf, other) : other;
                    return th_.term(andf, x, rhs);
                };
                if (x == u) return mk_res(v, !inv_xor);
                if (x == v) return mk_res(u, !inv_xor);
                if (is_bv_not_of(x, u)) return mk_res(v, inv_xor);
                if (is_bv_not_of(x, v)) return mk_res(u, inv_xor);
                return nullptr;
            };
            if (Term* r = try_and_xor(flat[0], flat[1])) return r;
            if (Term* r = try_and_xor(flat[1], flat[0])) return r;
            // BV_AND_CONCAT: simplify aligned concat pairs with all-zero/all-one padding halves
            // (plus De Morgan bvnot(concat) duals).
            auto try_and_concat = [&](Term* x, Term* y) -> Term* {
                bool inv_x = x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                             x->as_app()->num_params() == 1;
                bool inv_y = y->is_application() && y->as_app()->function()->name() == smtlib::BVNOT &&
                             y->as_app()->num_params() == 1;
                if (inv_x != inv_y) return nullptr;
                Term* cx = inv_x ? x->as_app()->param(0) : x;
                Term* cy = inv_y ? y->as_app()->param(0) : y;
                if (!cx->is_application() || cx->as_app()->function()->name() != smtlib::CONCAT ||
                    cx->as_app()->num_params() != 2) return nullptr;
                if (!cy->is_application() || cy->as_app()->function()->name() != smtlib::CONCAT ||
                    cy->as_app()->num_params() != 2) return nullptr;
                Term* x_hi = cx->as_app()->param(0);
                Term* x_lo = cx->as_app()->param(1);
                Term* y_hi = cy->as_app()->param(0);
                Term* y_lo = cy->as_app()->param(1);
                if (x_hi->sort() != y_hi->sort()) return nullptr;
                if (!x_hi->is_constant() || !y_lo->is_constant()) return nullptr;
                if (!inv_x) {
                    if (is_bv_zero(x_hi)) {
                        if (is_bv_zero(y_lo)) return th_.bitvec_const(BigInt(0), w);
                        if (is_bv_all1(y_lo)) return x;
                    }
                    if (is_bv_all1(x_hi) && is_bv_all1(y_lo)) {
                        Sort* sc[2] = {y_hi->sort(), x_lo->sort()};
                        return th_.term(th_.get_function(smtlib::CONCAT, sc), y_hi, x_lo);
                    }
                } else {
                    Sort* s1[1] = {rs};
                    if (is_bv_all1(x_hi)) {
                        if (is_bv_all1(y_lo)) return th_.bitvec_const(BigInt(0), w);
                        if (is_bv_zero(y_lo)) return x;
                    }
                    if (is_bv_zero(x_hi) && is_bv_zero(y_lo)) {
                        Sort* sc[2] = {y_hi->sort(), x_lo->sort()};
                        Term* inner = th_.term(th_.get_function(smtlib::CONCAT, sc), y_hi, x_lo);
                        return th_.term(th_.get_function(smtlib::BVNOT, s1), inner);
                    }
                }
                return nullptr;
            };
            if (Term* r = try_and_concat(flat[0], flat[1])) return r;
            if (Term* r = try_and_concat(flat[1], flat[0])) return r;
        }
        if (flat.empty()) return th_.bitvec_const(cmask, w);
        // Contiguous bitmask (bvand #b0..01..10..0 x) -> zero-padded extract (enables extract pushdown into concat/bvmul/bvadd!)
        if (cmask != all1 && w >= 2) {
            uint32_t lo = static_cast<uint32_t>(mpz_scan1(cmask.raw(), 0));
            uint32_t hi = static_cast<uint32_t>(mpz_sizeinbase(cmask.raw(), 2)) - 1u;
            if (hi < w && mpz_popcount(cmask.raw()) == static_cast<mp_bitcnt_t>(hi - lo + 1u)) {
                std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
                Term* inner = flat[0];
                if (flat.size() > 1) {
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* bf = th_.get_function(smtlib::BVAND, s2);
                    for (size_t i = 1; i < flat.size(); ++i) inner = th_.term(bf, inner, flat[i]);
                }
                Term* res = rewrite_extract(nullptr, inner, hi, lo);
                if (res->is_constant()) {
                    BigInt v = bv_val(res);
                    if (lo > 0) v = v * cached_pow2(lo);
                    return th_.bitvec_const(v, w);
                }
                if (lo > 0) {
                    Term* lo_z = th_.bitvec_const(BigInt(0), lo);
                    Sort* sc[2] = {res->sort(), lo_z->sort()};
                    res = th_.term(th_.get_function(smtlib::CONCAT, sc), res, lo_z);
                }
                if (hi + 1u < w) {
                    Term* hi_z = th_.bitvec_const(BigInt(0), w - 1u - hi);
                    Sort* sc[2] = {hi_z->sort(), res->sort()};
                    res = th_.term(th_.get_function(smtlib::CONCAT, sc), hi_z, res);
                }
                return res;
            }
        }
        if (!simplified && expanded > 0 && ps.size() == 2 && flat.size() > 2) {
            Term* a0 = ps[0]; Term* a1 = ps[1];
            if (a0->id() > a1->id()) std::swap(a0, a1);
            return th_.term(fn, a0, a1);
        }
        std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
        if (cmask != all1) flat.push_back(th_.bitvec_const(cmask, w));
        if (flat.size() == 1) return flat[0];
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* bf = th_.get_function(smtlib::BVAND, s2);
        Term* acc = flat[0];
        for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
        return acc;
    }
    if (name == smtlib::BVOR) {
        BigInt cmask(0);
        std::vector<Term*> flat;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        size_t expanded = 0;
        bool simplified = false;
        constexpr size_t MAX_FLAT = 16;
        for (Term* p : ps) {
            std::vector<Term*> st{p};
            while (!st.empty()) {
                Term* x = st.back(); st.pop_back();
                if (x->is_constant()) {
                    cmask = cmask | bv_val(x);
                    simplified = true;
                    if (cmask == all1) return th_.bitvec_const(all1, w);
                    continue;
                }
                if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVOR) {
                    ++expanded;
                    for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                    continue;
                }
                if (seen.insert(x).second) flat.push_back(x);
                else simplified = true;
            }
        }
        for (Term* x : flat) {
            if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                seen.count(x->as_app()->param(0))) {
                return th_.bitvec_const(all1, w);
            }
        }
        // Absorption: (or a (and a b)) -> a
        if (flat.size() == 2 && cmask.is_zero()) {
            auto absorbs = [](Term* x, Term* y) {
                if (!y->is_application() || y->as_app()->function()->name() != smtlib::BVAND ||
                    y->as_app()->num_params() != 2) return false;
                return y->as_app()->param(0) == x || y->as_app()->param(1) == x;
            };
            if (absorbs(flat[0], flat[1])) return flat[0];
            if (absorbs(flat[1], flat[0])) return flat[1];
        }
        if (flat.empty()) return th_.bitvec_const(cmask, w);
        // Generalized n-ary disjoint-interval BVOR -> zero-gate concat (subsumes NORM_BV_OR_CONCAT!)
        if (cmask.is_zero() && flat.size() >= 2) {
            if (Term* merged = try_merge_disjoint_concat(th_, flat, w)) {
                return merged;
            }
        }
        if (!simplified && expanded > 0 && ps.size() == 2 && flat.size() > 2) {
            Term* a0 = ps[0]; Term* a1 = ps[1];
            if (a0->id() > a1->id()) std::swap(a0, a1);
            return th_.term(fn, a0, a1);
        }
        std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
        if (!cmask.is_zero()) flat.push_back(th_.bitvec_const(cmask, w));
        if (flat.size() == 1) return flat[0];
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* bf = th_.get_function(smtlib::BVOR, s2);
        Term* acc = flat[0];
        for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
        return acc;
    }
    if (name == smtlib::BVXOR) {
        BigInt cmask(0);
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> odd;
        std::vector<Term*> order;
        size_t expanded = 0;
        bool simplified = false;
        constexpr size_t MAX_FLAT = 16;
        for (Term* p : ps) {
            std::vector<Term*> st{p};
            while (!st.empty()) {
                Term* x = st.back(); st.pop_back();
                if (x->is_constant()) { cmask = cmask ^ bv_val(x); simplified = true; continue; }
                if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                    x->as_app()->num_params() == 1) {
                    cmask = cmask ^ all1;
                    simplified = true;
                    st.push_back(x->as_app()->param(0));
                    continue;
                }
                if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVXOR) {
                    ++expanded;
                    for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                    continue;
                }
                if (!odd.erase(x)) { odd.insert(x); order.push_back(x); }
                else simplified = true;
            }
        }
        std::vector<Term*> flat;
        for (Term* x : order) if (odd.count(x)) { flat.push_back(x); odd.erase(x); }
        if (flat.empty()) return th_.bitvec_const(cmask, w);
        if (!simplified && expanded > 0 && ps.size() == 2 && flat.size() > 2) {
            Term* a0 = ps[0]; Term* a1 = ps[1];
            if (a0->id() > a1->id()) std::swap(a0, a1);
            return th_.term(fn, a0, a1);
        }
        // Bitwuzla NORM_BV_XOR_CONCAT: (bvxor (concat 0 a) (concat b 0)) -> (concat b a)
        if (flat.size() == 2 && cmask.is_zero() &&
            flat[0]->is_application() && flat[1]->is_application() &&
            flat[0]->as_app()->function()->name() == smtlib::CONCAT &&
            flat[1]->as_app()->function()->name() == smtlib::CONCAT &&
            flat[0]->as_app()->num_params() == 2 && flat[1]->as_app()->num_params() == 2) {
            auto* c0 = flat[0]->as_app();
            auto* c1 = flat[1]->as_app();
            if (c0->param(0)->sort()->bitvec_width() == c1->param(0)->sort()->bitvec_width()) {
                if (is_bv_zero(c0->param(0)) && is_bv_zero(c1->param(1))) {
                    Sort* sc[2] = {c1->param(0)->sort(), c0->param(1)->sort()};
                    return th_.term(th_.get_function(smtlib::CONCAT, sc), c1->param(0), c0->param(1));
                }
                if (is_bv_zero(c0->param(1)) && is_bv_zero(c1->param(0))) {
                    Sort* sc[2] = {c0->param(0)->sort(), c1->param(1)->sort()};
                    return th_.term(th_.get_function(smtlib::CONCAT, sc), c0->param(0), c1->param(1));
                }
            }
        }
        std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* bf = th_.get_function(smtlib::BVXOR, s2);
        Term* acc = flat[0];
        for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
        if (cmask == all1) {
            Sort* s1[1] = {rs};
            return th_.term(th_.get_function(smtlib::BVNOT, s1), acc);
        }
        if (!cmask.is_zero()) acc = th_.term(bf, acc, th_.bitvec_const(cmask, w));
        return acc;
    }
    if (name == smtlib::BVSHL && ps.size() == 2) {
        auto mk_const_shl = [&](Term* x, const BigInt& sh) -> Term* {
            if (sh.is_zero()) return x;
            if (sh >= BigInt(w)) return th_.bitvec_const(BigInt(0), w);
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            if (x->is_constant()) {
                return th_.bitvec_const(bv_mask(bv_val(x) * cached_pow2(k), w), w);
            }
            // Constant shift-left -> zero-gate concat(extract, 0).
            Term* lo = rewrite_extract(nullptr, x, w - k - 1, 0);
            Term* z = th_.bitvec_const(BigInt(0), k);
            Sort* sc[2] = {lo->sort(), z->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z);
        };
        if (is_bv_zero(ps[0]) || is_bv_zero(ps[1])) return ps[0];
        // NORM_BV_SHL_NEG: (bvshl (bvneg a) b) -> (bvneg (bvshl a b))
        if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNEG &&
            ps[0]->as_app()->num_params() == 1) {
            Term* inner_shl = th_.term(fn, ps[0]->as_app()->param(0), ps[1]);
            return mk_bvneg(inner_shl);
        }
        if (ps[1]->is_constant()) {
            return mk_const_shl(ps[0], bv_val(ps[1]));
        }
        // Shift by constant-branch ITE -> single MUX over zero-gate shifted wires.
        if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::ITE &&
            ps[1]->as_app()->num_params() == 3 &&
            ps[1]->as_app()->param(1)->is_constant() &&
            ps[1]->as_app()->param(2)->is_constant()) {
            auto* ia = ps[1]->as_app();
            Term* tb = mk_const_shl(ps[0], bv_val(ia->param(1)));
            Term* eb = mk_const_shl(ps[0], bv_val(ia->param(2)));
            return (tb == eb) ? tb : th_.mk_ite(ia->param(0), tb, eb);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVLSHR && ps.size() == 2) {
        auto mk_const_lshr = [&](Term* x, const BigInt& sh) -> Term* {
            if (sh.is_zero()) return x;
            if (sh >= BigInt(w)) return th_.bitvec_const(BigInt(0), w);
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            if (x->is_constant()) {
                return th_.bitvec_const(BigInt::smt_div(bv_val(x), cached_pow2(k)), w);
            }
            Term* hi = rewrite_extract(nullptr, x, w - 1, k);
            Term* z = th_.bitvec_const(BigInt(0), k);
            Sort* sc[2] = {z->sort(), hi->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), z, hi);
        };
        if (is_bv_zero(ps[0]) || is_bv_zero(ps[1])) return ps[0];
        // For all w >= 1 and 0 <= x < 2^w, x < 2^x so floor(x / 2^x) == 0.
        if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
        // BV_SHR_NOT: (bvlshr (bvnot a) a) -> (bvlshr ~0 a) since bits >= a of a are 0.
        if (is_bv_not_of(ps[0], ps[1])) {
            return th_.term(fn, th_.bitvec_const(all1, w), ps[1]);
        }
        if (ps[1]->is_constant()) {
            return mk_const_lshr(ps[0], bv_val(ps[1]));
        }
        if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::ITE &&
            ps[1]->as_app()->num_params() == 3 &&
            ps[1]->as_app()->param(1)->is_constant() &&
            ps[1]->as_app()->param(2)->is_constant()) {
            auto* ia = ps[1]->as_app();
            Term* tb = mk_const_lshr(ps[0], bv_val(ia->param(1)));
            Term* eb = mk_const_lshr(ps[0], bv_val(ia->param(2)));
            return (tb == eb) ? tb : th_.mk_ite(ia->param(0), tb, eb);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVASHR && ps.size() == 2) {
        auto mk_const_ashr = [&](Term* x, const BigInt& sh) -> Term* {
            if (sh.is_zero()) return x;
            if (x->is_constant()) {
                BigInt a = bv_val(x);
                bool neg = a >= cached_pow2(w - 1);
                if (sh >= BigInt(w)) return th_.bitvec_const(neg ? all1 : BigInt(0), w);
                uint32_t k = static_cast<uint32_t>(sh.to_u64());
                BigInt q = BigInt::smt_div(a, cached_pow2(k));
                return th_.bitvec_const(bv_mask(neg ? (mod - cached_pow2(w - k) + q) : q, w), w);
            }
            Term* msb = rewrite_extract(nullptr, x, w - 1, w - 1);
            if (sh >= BigInt(w)) {
                if (w == 1) return x;
                std::string rep_s = std::to_string(w);
                std::array<std::string_view, 1> svs{rep_s};
                std::array<Sort*, 1> s1{msb->sort()};
                return th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), msb);
            }
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            Term* hi = rewrite_extract(nullptr, x, w - 1, k);
            Term* sign_fill = msb;
            if (k > 1) {
                std::string rep_s = std::to_string(k);
                std::array<std::string_view, 1> svs{rep_s};
                std::array<Sort*, 1> s1{msb->sort()};
                sign_fill = th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), msb);
            }
            Sort* sc[2] = {sign_fill->sort(), hi->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), sign_fill, hi);
        };
        if (is_bv_zero(ps[0]) || is_bv_all1(ps[0]) || is_bv_zero(ps[1])) return ps[0];
        if (ps[0] == ps[1]) {
            if (w == 1) return ps[0];
            if (ps[0]->is_constant()) {
                bool neg = bv_val(ps[0]) >= cached_pow2(w - 1);
                return th_.bitvec_const(neg ? all1 : BigInt(0), w);
            }
            // For all w >= 1: x >= 0 => x < 2^x (result 0); x < 0 => unsigned(x) >= 2^(w-1) >= w (result all1).
            Term* msb = rewrite_extract(nullptr, ps[0], w - 1, w - 1);
            std::string rep_s = std::to_string(w);
            std::array<std::string_view, 1> svs{rep_s};
            std::array<Sort*, 1> s1{msb->sort()};
            return th_.term(th_.get_function_with_result(smtlib::REPEAT, svs, nullptr, s1), msb);
        }
        if (ps[1]->is_constant()) {
            return mk_const_ashr(ps[0], bv_val(ps[1]));
        }
        if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::ITE &&
            ps[1]->as_app()->num_params() == 3 &&
            ps[1]->as_app()->param(1)->is_constant() &&
            ps[1]->as_app()->param(2)->is_constant()) {
            auto* ia = ps[1]->as_app();
            Term* tb = mk_const_ashr(ps[0], bv_val(ia->param(1)));
            Term* eb = mk_const_ashr(ps[0], bv_val(ia->param(2)));
            return (tb == eb) ? tb : th_.mk_ite(ia->param(0), tb, eb);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVCOMP && ps.size() == 2) {
        if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(1), 1);
        if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(BigInt(0), 1);
        if (is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(BigInt(0), 1);
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVNAND && ps.size() == 2) {
        if (ps[0] == ps[1] || is_bv_all1(ps[1])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[0]); }
        if (is_bv_all1(ps[0])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[1]); }
        if (is_bv_zero(ps[0]) || is_bv_zero(ps[1]) || is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(all1, w);
        if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(all1 - (bv_val(ps[0]) & bv_val(ps[1])), w);
        if (ps[0]->id() > ps[1]->id()) std::swap(ps[0], ps[1]);
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVNOR && ps.size() == 2) {
        if (ps[0] == ps[1] || is_bv_zero(ps[1])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[0]); }
        if (is_bv_zero(ps[0])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[1]); }
        if (is_bv_all1(ps[0]) || is_bv_all1(ps[1]) || is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(BigInt(0), w);
        if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(all1 - (bv_val(ps[0]) | bv_val(ps[1])), w);
        if (ps[0]->id() > ps[1]->id()) std::swap(ps[0], ps[1]);
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVXNOR && ps.size() == 2) {
        if (ps[0] == ps[1]) return th_.bitvec_const(all1, w);
        if (is_bv_not_of(ps[0], ps[1])) return th_.bitvec_const(BigInt(0), w);
        if (is_bv_all1(ps[0])) return ps[1];
        if (is_bv_all1(ps[1])) return ps[0];
        if (is_bv_zero(ps[0])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[1]); }
        if (is_bv_zero(ps[1])) { Sort* s1[1] = {rs}; return th_.term(th_.get_function(smtlib::BVNOT, s1), ps[0]); }
        if (ps[0]->is_constant() && ps[1]->is_constant()) return th_.bitvec_const(all1 - (bv_val(ps[0]) ^ bv_val(ps[1])), w);
        if (ps[0]->id() > ps[1]->id()) std::swap(ps[0], ps[1]);
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::CONCAT && ps.size() == 2) {
        // Flatten concat chains and merge adjacent constants + adjacent extracts (Bitwuzla BV_CONCAT_EXTRACT!)
        std::vector<Term*> parts;
        std::vector<Term*> st{ps[1], ps[0]}; // pop high bits first
        while (!st.empty()) {
            Term* x = st.back(); st.pop_back();
            if (x->is_application() && x->as_app()->function()->name() == smtlib::CONCAT &&
                x->as_app()->num_params() == 2) {
                st.push_back(x->as_app()->param(1));
                st.push_back(x->as_app()->param(0));
                continue;
            }
            if (!parts.empty()) {
                Term* prev = parts.back();
                if (prev->is_constant() && x->is_constant()) {
                    uint32_t lw = x->sort()->bitvec_width();
                    uint32_t nw = prev->sort()->bitvec_width() + lw;
                    parts.back() = th_.bitvec_const(bv_val(prev) * cached_pow2(lw) + bv_val(x), nw);
                    continue;
                }
                bool inv_p = prev->is_application() && prev->as_app()->function()->name() == smtlib::BVNOT &&
                             prev->as_app()->num_params() == 1;
                bool inv_x = x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
                             x->as_app()->num_params() == 1;
                if (inv_p && inv_x) {
                    Term* ep = prev->as_app()->param(0);
                    Term* ex = x->as_app()->param(0);
                    if (ep->is_application() && ex->is_application() &&
                        ep->as_app()->function()->name() == smtlib::EXTRACT &&
                        ex->as_app()->function()->name() == smtlib::EXTRACT &&
                        ep->as_app()->num_params() == 1 && ex->as_app()->num_params() == 1 &&
                        ep->as_app()->param(0) == ex->as_app()->param(0) &&
                        idx_u32(ep->as_app()->function()->indices()[1]) ==
                            idx_u32(ex->as_app()->function()->indices()[0]) + 1) {
                        Term* merged = rewrite_extract(nullptr, ep->as_app()->param(0),
                                                       idx_u32(ep->as_app()->function()->indices()[0]),
                                                       idx_u32(ex->as_app()->function()->indices()[1]));
                        Sort* ns1[1] = {merged->sort()};
                        parts.back() = th_.term(th_.get_function(smtlib::BVNOT, ns1), merged);
                        continue;
                    }
                    // NORM_BV_CONCAT_BV_NOT: (concat (bvnot a) (bvnot b)) -> (bvnot (concat a b)).
                    Sort* sc[2] = {ep->sort(), ex->sort()};
                    Term* inner = th_.term(th_.get_function(smtlib::CONCAT, sc), ep, ex);
                    Sort* ns1[1] = {inner->sort()};
                    parts.back() = th_.term(th_.get_function(smtlib::BVNOT, ns1), inner);
                    continue;
                }
                if (!inv_p && !inv_x) {
                    if (prev->is_application() && x->is_application() &&
                        prev->as_app()->function()->name() == smtlib::EXTRACT &&
                        x->as_app()->function()->name() == smtlib::EXTRACT &&
                        prev->as_app()->num_params() == 1 && x->as_app()->num_params() == 1 &&
                        prev->as_app()->param(0) == x->as_app()->param(0)) {
                        uint32_t u1 = idx_u32(prev->as_app()->function()->indices()[0]);
                        uint32_t l1 = idx_u32(prev->as_app()->function()->indices()[1]);
                        uint32_t u2 = idx_u32(x->as_app()->function()->indices()[0]);
                        uint32_t l2 = idx_u32(x->as_app()->function()->indices()[1]);
                        if (l1 == u2 + 1) {
                            parts.back() = rewrite_extract(nullptr, prev->as_app()->param(0), u1, l2);
                            continue;
                        }
                    }
                }
            }
            parts.push_back(x);
        }
        if (parts.size() == 1) return parts[0];
        Term* acc = parts.back();
        for (size_t i = parts.size() - 1; i > 0; --i) {
            Sort* sc[2] = {parts[i - 1]->sort(), acc->sort()};
            acc = th_.term(th_.get_function(smtlib::CONCAT, sc), parts[i - 1], acc);
        }
        // BV_CONCAT_AND: push binary bvand with a constant operand out of concat.
        if (parts.size() == 2) {
            auto try_cat_and = [&](Term* side, Term* other, bool on_left) -> Term* {
                bool inv = side->is_application() && side->as_app()->function()->name() == smtlib::BVNOT &&
                           side->as_app()->num_params() == 1;
                Term* inner = inv ? side->as_app()->param(0) : side;
                if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::BVAND ||
                    inner->as_app()->num_params() != 2) return nullptr;
                Term* c0 = inner->as_app()->param(0);
                Term* c1 = inner->as_app()->param(1);
                if (!c0->is_constant() && !c1->is_constant()) return nullptr;
                Sort* s1_o[1] = {other->sort()};
                Term* o_adj = inv ? th_.term(th_.get_function(smtlib::BVNOT, s1_o), other) : other;
                auto mk_c = [&](Term* a_t, Term* b_t) -> Term* {
                    Term* l_t = on_left ? a_t : b_t;
                    Term* r_t = on_left ? b_t : a_t;
                    Sort* sc[2] = {l_t->sort(), r_t->sort()};
                    return th_.term(th_.get_function(smtlib::CONCAT, sc), l_t, r_t);
                };
                Sort* s2[2] = {rs, rs};
                Term* res = th_.term(th_.get_function(smtlib::BVAND, s2), mk_c(c0, o_adj), mk_c(c1, o_adj));
                if (inv) {
                    Sort* ns1[1] = {rs};
                    res = th_.term(th_.get_function(smtlib::BVNOT, ns1), res);
                }
                return res;
            };
            if (Term* r = try_cat_and(parts[0], parts[1], true)) return r;
            if (Term* r = try_cat_and(parts[1], parts[0], false)) return r;
        }
        return acc;
    }
    if (name == smtlib::EXTRACT && ps.size() == 1) {
        return rewrite_extract(fn, ps[0], idx_u32(fn->indices()[0]), idx_u32(fn->indices()[1]));
    }
    if (name == smtlib::ZERO_EXTEND && ps.size() == 1) {
        if (idx_u32(fn->indices()[0]) == 0) return ps[0];
        if (ps[0]->is_constant()) return th_.bitvec_const(bv_val(ps[0]), w);
        return th_.term(fn, ps[0]);
    }
    if (name == smtlib::SIGN_EXTEND && ps.size() == 1) {
        if (idx_u32(fn->indices()[0]) == 0) return ps[0];
        if (ps[0]->is_constant()) return th_.bitvec_const(bv_mask(bv_signed(bv_val(ps[0]), ps[0]->sort()->bitvec_width()), w), w);
        return th_.term(fn, ps[0]);
    }
    if (name == smtlib::REPEAT && ps.size() == 1) {
        uint32_t k = idx_u32(fn->indices()[0]);
        if (k == 1) return ps[0];
        if (ps[0]->is_constant()) {
            uint32_t pw = ps[0]->sort()->bitvec_width();
            BigInt inner = bv_val(ps[0]), r = inner;
            for (uint32_t i = 1; i < k; ++i) r = r * cached_pow2(pw) + inner;
            return th_.bitvec_const(r, w);
        }
        return th_.term(fn, ps[0]);
    }
    if ((name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) && ps.size() == 1) {
        uint32_t k = idx_u32(fn->indices()[0]) % w;
        if (k == 0) return ps[0];
        uint32_t kl = (name == smtlib::ROTATE_RIGHT) ? ((w - k) % w) : k;
        if (ps[0]->is_constant()) {
            BigInt a = bv_val(ps[0]);
            return th_.bitvec_const(bv_mask(a * cached_pow2(kl), w) + BigInt::smt_div(a, cached_pow2(w - kl)), w);
        }
        if (w >= 2 && kl > 0) {
            Term* hi = rewrite_extract(nullptr, ps[0], w - kl - 1, 0);
            Term* lo = rewrite_extract(nullptr, ps[0], w - 1, w - kl);
            Sort* sc[2] = {hi->sort(), lo->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), hi, lo);
        }
        return th_.term(fn, ps[0]);
    }

    return nullptr;
}

} // namespace helix::bv
