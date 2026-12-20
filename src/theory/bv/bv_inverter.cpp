#include "theory/bv/bv_inverter.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"

#include <gmp.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <unordered_set>

namespace smtinterpol::bv {

namespace {

uint32_t parse_u32(std::string_view s) {
    return static_cast<uint32_t>(std::stoul(std::string(s)));
}

std::string_view swap_predicate(std::string_view p) {
    if (p == smtlib::BVULT) return smtlib::BVUGT;
    if (p == smtlib::BVULE) return smtlib::BVUGE;
    if (p == smtlib::BVUGT) return smtlib::BVULT;
    if (p == smtlib::BVUGE) return smtlib::BVULE;
    if (p == smtlib::BVSLT) return smtlib::BVSGT;
    if (p == smtlib::BVSLE) return smtlib::BVSGE;
    if (p == smtlib::BVSGT) return smtlib::BVSLT;
    if (p == smtlib::BVSGE) return smtlib::BVSLE;
    return p;
}

std::string_view negate_predicate(std::string_view p) {
    if (p == smtlib::BVULT) return smtlib::BVUGE;
    if (p == smtlib::BVUGT) return smtlib::BVULE;
    if (p == smtlib::BVUGE) return smtlib::BVULT;
    if (p == smtlib::BVULE) return smtlib::BVUGT;
    if (p == smtlib::BVSLT) return smtlib::BVSGE;
    if (p == smtlib::BVSGT) return smtlib::BVSLE;
    if (p == smtlib::BVSGE) return smtlib::BVSLT;
    if (p == smtlib::BVSLE) return smtlib::BVSGT;
    if (p == smtlib::DISTINCT) return smtlib::EQUALS;
    return smtlib::DISTINCT;
}

bool is_supported_top_pred(std::string_view fn, size_t nparams) noexcept {
    if (nparams != 2) return false;
    return fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
           fn == smtlib::BVULT || fn == smtlib::BVULE ||
           fn == smtlib::BVUGT || fn == smtlib::BVUGE ||
           fn == smtlib::BVSLT || fn == smtlib::BVSLE ||
           fn == smtlib::BVSGT || fn == smtlib::BVSGE;
}

using ParentMap = std::unordered_map<Term*, std::vector<std::pair<Term*, size_t>>, TermPtrHash, TermPtrEq>;

ParentMap compute_parents(Term* root) {
    ParentMap parents;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* cur = st.back();
        st.pop_back();
        if (!cur) continue;
        bool inserted = vis.insert(cur).second;
        if (!cur->is_application()) continue;
        auto* app = cur->as_app();
        size_t n = app->num_params();
        for (size_t i = 0; i < n; ++i) {
            Term* ch = app->param(i);
            parents[ch].emplace_back(cur, i);
        }
        if (inserted) {
            for (size_t i = 0; i < n; ++i) {
                st.push_back(app->param(i));
            }
        }
    }
    return parents;
}

Term* replace_child_at(Theory& th, Term* parent, size_t idx, Term* new_child) {
    auto* app = parent->as_app();
    size_t n = app->num_params();
    std::vector<Term*> args(n);
    for (size_t i = 0; i < n; ++i) {
        args[i] = (i == idx) ? new_child : app->param(i);
    }
    return th.term(app->function(), args);
}

} // namespace

BvInverter::BvInverter(Theory& th, uint32_t& fresh_ctr, bool underdet)
    : th_(th), fresh_ctr_(fresh_ctr), underdet_(underdet) {}

Term* BvInverter::mk_bv_const(const BigInt& v, uint32_t w) const {
    return th_.bitvec_const(BigInt::smt_mod(v, BigInt::pow2(w)), w);
}
Term* BvInverter::mk_zero(uint32_t w) const { return th_.bitvec_const(BigInt(0), w); }
Term* BvInverter::mk_one(uint32_t w) const { return mk_bv_const(BigInt(1), w); }
Term* BvInverter::mk_ones(uint32_t w) const { return th_.bitvec_const(BigInt::pow2(w) - BigInt(1), w); }
Term* BvInverter::mk_min_signed(uint32_t w) const { return th_.bitvec_const(BigInt::pow2(w - 1), w); }
Term* BvInverter::mk_max_signed(uint32_t w) const { return th_.bitvec_const(BigInt::pow2(w - 1) - BigInt(1), w); }

Term* BvInverter::mk_un(std::string_view fn, Term* a) const {
    Sort* s1[1] = {a->sort()};
    return th_.term(th_.get_function(fn, s1), a);
}

Term* BvInverter::mk_bin(std::string_view fn, Term* a, Term* b) const {
    if (fn == smtlib::AND) return th_.mk_and(a, b);
    if (fn == smtlib::OR) return th_.mk_or(a, b);
    if (fn == smtlib::IMPLIES) return th_.mk_implies(a, b);
    Sort* s2[2] = {a->sort(), b->sort()};
    return th_.term(th_.get_function(fn, s2), a, b);
}

Term* BvInverter::mk_pred(std::string_view fn, Term* a, Term* b) const {
    if (fn == smtlib::EQUALS) return th_.mk_eq(a, b);
    if (fn == smtlib::DISTINCT) return th_.mk_distinct(std::array<Term*, 2>{a, b});
    return mk_bin(fn, a, b);
}

Term* BvInverter::mk_extract(Term* a, uint32_t hi, uint32_t lo) const {
    std::array<std::string, 2> idxs{std::to_string(hi), std::to_string(lo)};
    std::array<std::string_view, 2> svs{idxs[0], idxs[1]};
    std::array<Sort*, 1> s1{a->sort()};
    return th_.term(th_.get_function_with_result(smtlib::EXTRACT, svs, nullptr, s1), a);
}

Term* BvInverter::mk_concat(Term* hi, Term* lo) const {
    Sort* s2[2] = {hi->sort(), lo->sort()};
    return th_.term(th_.get_function(smtlib::CONCAT, s2), hi, lo);
}

Term* BvInverter::mk_zext(Term* a, uint32_t n) const {
    if (n == 0) return a;
    std::string ns = std::to_string(n);
    std::array<std::string_view, 1> svs{ns};
    std::array<Sort*, 1> s1{a->sort()};
    return th_.term(th_.get_function_with_result(smtlib::ZERO_EXTEND, svs, nullptr, s1), a);
}

Term* BvInverter::mk_sext(Term* a, uint32_t n) const {
    if (n == 0) return a;
    std::string ns = std::to_string(n);
    std::array<std::string_view, 1> svs{ns};
    std::array<Sort*, 1> s1{a->sort()};
    return th_.term(th_.get_function_with_result(smtlib::SIGN_EXTEND, svs, nullptr, s1), a);
}

Term* BvInverter::mk_fresh_const(Sort* s) {
    FunctionSymbol* fn = th_.get_or_create_fresh_aux_fun(
        "@bqiv_" + std::to_string(fresh_ctr_++), {}, s);
    return th_.term(fn);
}

Term* BvInverter::prepare_for_invert(Term* root) const {
    if (!root) return nullptr;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    struct Frame { Term* t; bool post; };
    std::vector<Frame> st{{root, false}};
    std::vector<Term*> rstack;

    while (!st.empty()) {
        Frame fr = st.back();
        st.pop_back();
        Term* t = fr.t;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!fr.post) {
            if (!t->is_application()) { rstack.push_back(t); continue; }
            if (auto it = memo.find(t); it != memo.end()) { rstack.push_back(it->second); continue; }
            auto* app = t->as_app();
            st.push_back({t, true});
            size_t n = app->num_params();
            for (size_t i = n; i > 0; --i) st.push_back({app->param(i - 1), false});
        } else {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            size_t n = app->num_params();
            size_t base = rstack.size() - n;
            Term* res = nullptr;
            if (fn == smtlib::BVNEG && n == 1) {
                Term* a = rstack[base];
                uint32_t w = a->sort()->bitvec_width();
                res = mk_bin(smtlib::BVADD, mk_un(smtlib::BVNOT, a), mk_one(w));
            } else if (fn == smtlib::BVSUB && n == 2) {
                Term* a = rstack[base];
                Term* b = rstack[base + 1];
                uint32_t w = a->sort()->bitvec_width();
                res = mk_bin(smtlib::BVADD, a, mk_bin(smtlib::BVADD, mk_un(smtlib::BVNOT, b), mk_one(w)));
            } else if (fn == smtlib::ZERO_EXTEND && n == 1) {
                uint32_t ext = parse_u32(app->function()->indices()[0]);
                res = (ext == 0) ? rstack[base] : mk_concat(mk_zero(ext), rstack[base]);
            } else if (fn == smtlib::SIGN_EXTEND && n == 1 &&
                       parse_u32(app->function()->indices()[0]) == 0) {
                res = rstack[base];
            } else if (fn == smtlib::BVNAND && n == 2) {
                res = mk_un(smtlib::BVNOT, mk_bin(smtlib::BVAND, rstack[base], rstack[base + 1]));
            } else if (fn == smtlib::BVNOR && n == 2) {
                res = mk_un(smtlib::BVNOT, mk_bin(smtlib::BVOR, rstack[base], rstack[base + 1]));
            } else if (fn == smtlib::BVXNOR && n == 2) {
                res = mk_un(smtlib::BVNOT, mk_bin(smtlib::BVXOR, rstack[base], rstack[base + 1]));
            } else if (fn == smtlib::IMPLIES && n == 2) {
                res = th_.mk_or(th_.mk_not(rstack[base]), rstack[base + 1]);
            } else if ((fn == smtlib::BVADD || fn == smtlib::BVAND || fn == smtlib::BVOR ||
                        fn == smtlib::BVXOR || fn == smtlib::BVMUL) && n > 2) {
                Term* acc = rstack[base];
                for (size_t i = 1; i < n; ++i) acc = mk_bin(fn, acc, rstack[base + i]);
                res = acc;
            } else if ((fn == smtlib::AND || fn == smtlib::OR) && n > 2) {
                Term* acc = rstack[base];
                for (size_t i = 1; i < n; ++i) acc = mk_bin(fn, acc, rstack[base + i]);
                res = acc;
            } else {
                bool ch = false;
                for (size_t i = 0; i < n; ++i) {
                    if (rstack[base + i] != app->param(i)) { ch = true; break; }
                }
                res = ch ? th_.term(app->function(), std::span<Term* const>(rstack.data() + base, n)) : t;
            }
            rstack.resize(base);
            memo[t] = res;
            rstack.push_back(res);
        }
    }
    return rstack.back();
}

bool BvInverter::is_invertible(Term* node) {
    if (!node || !node->is_application()) return false;
    auto* app = node->as_app();
    std::string_view fn = app->function()->name();
    size_t n = app->num_params();
    if (fn == smtlib::NOT || fn == smtlib::BVNOT || fn == smtlib::EXTRACT || fn == smtlib::SIGN_EXTEND) {
        return n == 1;
    }
    if (fn == smtlib::ITE) return n == 3;
    if (fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::EQUALS || fn == smtlib::DISTINCT ||
        fn == smtlib::BVADD || fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR ||
        fn == smtlib::BVMUL || fn == smtlib::BVUDIV || fn == smtlib::BVUREM ||
        fn == smtlib::BVSHL || fn == smtlib::BVLSHR || fn == smtlib::BVASHR ||
        fn == smtlib::CONCAT ||
        fn == smtlib::BVULT || fn == smtlib::BVUGT || fn == smtlib::BVULE || fn == smtlib::BVUGE ||
        fn == smtlib::BVSLT || fn == smtlib::BVSGT || fn == smtlib::BVSLE || fn == smtlib::BVSGE) {
        return n == 2;
    }
    return false;
}

BvInverter::Path BvInverter::compute_path(Term* node, Term* x) const {
    if (!node || !x || node == x) return {};
    ParentMap parents = compute_parents(node);
    auto it = parents.find(x);
    if (it == parents.end()) return {};
    Path res;
    Term* cur_child = x;
    while (it != parents.end() && !it->second.empty()) {
        const auto& pars = it->second;
        if (pars.size() > 1) return {}; // multiple occurrences
        Term* par = pars[0].first;
        size_t idx = pars[0].second;
        if (par != x && !is_invertible(par)) return {};
        // Guard against any cycles (impossible on Term DAGs, cheap check)
        if (!res.emplace(par, idx).second) return {};
        cur_child = par;
        it = parents.find(cur_child);
    }
    if (!res.count(node)) return {};
    return res;
}

std::pair<Term*, std::vector<Term*>> BvInverter::invert(Term* node, Term* x) {
    Path path = compute_path(node, x);
    return invert(node, x, path);
}

std::pair<Term*, std::vector<Term*>> BvInverter::invert(Term* node, Term* x, const Path& path) {
    bail_ = false;
    if (path.empty() || !node || !node->is_application()) return {nullptr, {}};

    std::vector<Term*> conds;
    Term* cur = node;
    auto pit = path.find(cur);
    if (pit == path.end()) return {nullptr, {}};
    size_t idx = pit->second;
    std::string_view predicate = cur->as_app()->function()->name();
    bool negate = (predicate == smtlib::NOT);
    if (negate) {
        cur = cur->as_app()->param(idx);
        if (!cur->is_application()) return {nullptr, {}};
        pit = path.find(cur);
        if (pit == path.end()) return {nullptr, {}};
        idx = pit->second;
        predicate = cur->as_app()->function()->name();
    }

    Term* t = nullptr;
    Term* next = nullptr;
    if (predicate == smtlib::AND || predicate == smtlib::ITE) {
        t = negate ? th_.false_term() : th_.true_term();
    } else if (is_supported_top_pred(predicate, cur->as_app()->num_params())) {
        Term* cur_idx = cur->as_app()->param(idx);
        Term* cur_other = cur->as_app()->param(1 - idx);
        if (predicate == smtlib::EQUALS && !negate) {
            size_t idx_x = idx;
            next = cur_idx;
            if (next != x) {
                auto it2 = path.find(next);
                if (it2 != path.end()) {
                    idx_x = it2->second;
                    next = cur_idx->as_app()->param(idx_x);
                }
            }
            t = inverse(cur_idx, idx_x, cur_other);
        }
        if (!t) {
            Term* icond = nullptr;
            std::tie(icond, next) = ic_top(cur, idx, path, negate);
            if (bail_ || !icond || !next) return {nullptr, {}};
            Term* xx = mk_fresh_const(next->sort());
            // Replace exact `next` slot inside `cur` (single occurrence guaranteed by compute_path)
            Term* pred = nullptr;
            if (cur->as_app()->param(idx) == next) {
                pred = replace_child_at(th_, cur, idx, xx);
            } else {
                Term* sub = cur->as_app()->param(idx);
                auto sit = path.find(sub);
                if (sit == path.end() || sub->as_app()->param(sit->second) != next) {
                    return {nullptr, {}};
                }
                Term* new_sub = replace_child_at(th_, sub, sit->second, xx);
                pred = replace_child_at(th_, cur, idx, new_sub);
            }
            if (negate) pred = th_.mk_not(pred);
            conds.push_back(th_.mk_implies(icond, pred));
            t = xx;
        }
        cur = next;
    } else {
        return {nullptr, {}};
    }

    while (cur != x) {
        auto it = path.find(cur);
        if (it == path.end()) return {nullptr, {}};
        idx = it->second;
        next = cur->as_app()->param(idx);
        Term* inv = inverse(cur, idx, t);
        if (!inv) {
            Term* icond = ic_dispatch(smtlib::EQUALS, cur, t, 0, idx);
            if (bail_ || !icond) return {nullptr, {}};
            Term* xx = mk_fresh_const(next->sort());
            Term* rebuilt = replace_child_at(th_, cur, idx, xx);
            Term* pred = th_.mk_eq(rebuilt, t);
            conds.push_back(th_.mk_implies(icond, pred));
            t = xx;
        } else {
            t = inv;
        }
        cur = next;
    }
    return {t, std::move(conds)};
}

Term* BvInverter::ic_equal(Term* node, Term* t, size_t idx_x) {
    bail_ = false;
    Term* res = ic_dispatch(smtlib::EQUALS, node, t, 0, idx_x);
    return bail_ ? nullptr : res;
}

Term* BvInverter::ic_for_pred(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    bail_ = false;
    Term* res = ic_dispatch(predicate, node, t, 0, idx_x);
    return bail_ ? nullptr : res;
}

Term* BvInverter::inverse(Term* node, size_t idx, Term* t) {
    if (!node->is_application()) return t; // variable or constant
    auto* app = node->as_app();
    std::string_view fn = app->function()->name();
    size_t n = app->num_params();
    if (n == 0) return t; // 0-ary constant

    if ((fn == smtlib::NOT || fn == smtlib::BVNOT) && n == 1) {
        return mk_un(fn, t);
    }
    if (underdet_ && fn == smtlib::EXTRACT && n == 1) {
        assert(idx == 0);
        uint32_t w = app->param(0)->sort()->bitvec_width();
        uint32_t hi = parse_u32(app->function()->indices()[0]);
        uint32_t lo = parse_u32(app->function()->indices()[1]);
        Term* res = t;
        if (lo > 0) res = mk_concat(res, mk_fresh_const(th_.get_bitvec_sort(lo)));
        if (hi + 1 < w) res = mk_concat(mk_fresh_const(th_.get_bitvec_sort(w - 1 - hi)), res);
        return res;
    }
    if (underdet_ && fn == smtlib::ITE && n == 3) {
        if (idx == 0) return th_.mk_eq(app->param(1), t);
        return t;
    }
    if (n != 2) return nullptr;

    Term* s = app->param(1 - idx);
    if (fn == smtlib::BVADD) {
        return mk_bin(smtlib::BVSUB, t, s);
    }
    if (fn == smtlib::BVXOR) {
        return mk_bin(smtlib::BVXOR, t, s);
    }
    if (fn == smtlib::BVMUL && s->is_constant()) {
        uint32_t w = s->sort()->bitvec_width();
        BigInt sv = BigInt::smt_mod(s->as_const()->rational().numerator(), BigInt::pow2(w));
        if (mpz_odd_p(sv.raw())) {
            BigInt inv;
            BigInt mod = BigInt::pow2(w);
            if (mpz_invert(inv.raw(), sv.raw(), mod.raw())) {
                return mk_bin(smtlib::BVMUL, mk_bv_const(inv, w), t);
            }
        }
    }
    if (underdet_ && fn == smtlib::CONCAT) {
        uint32_t bw_x = app->param(idx)->sort()->bitvec_width();
        uint32_t bw_t = t->sort()->bitvec_width();
        if (idx == 0) return mk_extract(t, bw_t - 1, bw_t - bw_x);
        return mk_extract(t, bw_x - 1, 0);
    }
    return nullptr;
}

std::pair<Term*, Term*> BvInverter::ic_top(Term* node, size_t idx, const Path& path, bool negate) {
    std::string_view kind = node->as_app()->function()->name();
    if (negate) kind = negate_predicate(kind);
    Term* x = node->as_app()->param(idx);
    Term* s = node->as_app()->param(1 - idx);
    if (x->is_application()) {
        std::string_view xk = x->as_app()->function()->name();
        if (xk == smtlib::BVAND || xk == smtlib::BVOR || xk == smtlib::BVASHR ||
            xk == smtlib::CONCAT || xk == smtlib::EXTRACT || xk == smtlib::BVMUL ||
            xk == smtlib::BVLSHR || xk == smtlib::BVSHL || xk == smtlib::SIGN_EXTEND ||
            xk == smtlib::BVUREM || xk == smtlib::BVUDIV || xk == smtlib::ITE) {
            auto pit = path.find(x);
            if (pit != path.end()) {
                size_t idx_x = pit->second;
                return {ic_dispatch(kind, x, s, idx, idx_x), x->as_app()->param(idx_x)};
            }
        }
    }
    return {ic_predicate(idx ? swap_predicate(kind) : kind, s), x};
}

Term* BvInverter::ic_dispatch(std::string_view predicate, Term* node, Term* t, size_t idx, size_t idx_x) {
    if (idx) predicate = swap_predicate(predicate);
    if (!node->is_application()) return ic_predicate(predicate, t);
    auto* app = node->as_app();
    std::string_view fn = app->function()->name();
    if (app->num_params() == 0 || fn == smtlib::NOT || fn == smtlib::BVNOT ||
        fn == smtlib::BVADD || fn == smtlib::BVXOR || fn == smtlib::EXTRACT) {
        return ic_predicate(predicate, t);
    }
    if (fn == smtlib::AND) return ic_and(predicate, node, t, idx_x);
    if (fn == smtlib::OR) return ic_or(predicate, node, t, idx_x);
    if (fn == smtlib::ITE) return ic_ite(predicate, node, t, idx_x);
    if (fn == smtlib::BVAND) return ic_bv_and(predicate, node, t, idx_x);
    if (fn == smtlib::BVOR) return ic_bv_or(predicate, node, t, idx_x);
    if (fn == smtlib::BVASHR) return ic_bv_ashr(predicate, node, t, idx_x);
    if (fn == smtlib::CONCAT) return ic_bv_concat(predicate, node, t, idx_x);
    if (fn == smtlib::BVMUL) return ic_bv_mul(predicate, node, t, idx_x);
    if (fn == smtlib::BVLSHR) return ic_bv_shr(predicate, node, t, idx_x);
    if (fn == smtlib::BVSHL) return ic_bv_shl(predicate, node, t, idx_x);
    if (fn == smtlib::SIGN_EXTEND) return ic_bv_sext(predicate, node, t, idx_x);
    if (fn == smtlib::BVUREM) return ic_bv_urem(predicate, node, t, idx_x);
    if (fn == smtlib::BVUDIV) return ic_bv_udiv(predicate, node, t, idx_x);

    if (fn == smtlib::BVSLT || fn == smtlib::BVSGT) {
        Term* s = app->param(1 - idx_x);
        uint32_t bw = s->sort()->bitvec_width();
        if ((fn == smtlib::BVSLT && idx_x == 0) || (fn == smtlib::BVSGT && idx_x == 1)) {
            return th_.mk_implies(t, mk_pred(smtlib::DISTINCT, s, mk_min_signed(bw)));
        }
        return th_.mk_implies(t, mk_pred(smtlib::DISTINCT, s, mk_max_signed(bw)));
    }
    if (fn == smtlib::BVULT || fn == smtlib::BVUGT) {
        Term* s = app->param(1 - idx_x);
        uint32_t bw = s->sort()->bitvec_width();
        if ((fn == smtlib::BVULT && idx_x == 0) || (fn == smtlib::BVUGT && idx_x == 1)) {
            return th_.mk_implies(t, mk_pred(smtlib::DISTINCT, s, mk_zero(bw)));
        }
        return th_.mk_implies(t, mk_pred(smtlib::DISTINCT, s, mk_ones(bw)));
    }
    if (fn == smtlib::BVSLE || fn == smtlib::BVSGE) {
        Term* s = app->param(1 - idx_x);
        uint32_t bw = s->sort()->bitvec_width();
        if ((fn == smtlib::BVSLE && idx_x == 0) || (fn == smtlib::BVSGE && idx_x == 1)) {
            return th_.mk_implies(th_.mk_not(t), mk_pred(smtlib::DISTINCT, s, mk_max_signed(bw)));
        }
        return th_.mk_implies(th_.mk_not(t), mk_pred(smtlib::DISTINCT, s, mk_min_signed(bw)));
    }
    if (fn == smtlib::BVULE || fn == smtlib::BVUGE) {
        Term* s = app->param(1 - idx_x);
        uint32_t bw = s->sort()->bitvec_width();
        if ((fn == smtlib::BVULE && idx_x == 0) || (fn == smtlib::BVUGE && idx_x == 1)) {
            return th_.mk_implies(th_.mk_not(t), mk_pred(smtlib::DISTINCT, s, mk_ones(bw)));
        }
        return th_.mk_implies(th_.mk_not(t), mk_pred(smtlib::DISTINCT, s, mk_zero(bw)));
    }
    return th_.true_term();
}

Term* BvInverter::ic_predicate(std::string_view predicate, Term* t) {
    if (!t->sort()->is_bitvec_sort()) return th_.true_term();
    uint32_t bw = t->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw));
    if (predicate == smtlib::BVUGT) return mk_pred(smtlib::DISTINCT, t, mk_ones(bw));
    if (predicate == smtlib::BVSLT) return mk_pred(smtlib::DISTINCT, t, mk_min_signed(bw));
    if (predicate == smtlib::BVSGT) return mk_pred(smtlib::DISTINCT, t, mk_max_signed(bw));
    return th_.true_term();
}

Term* BvInverter::ic_and(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    if (predicate == smtlib::DISTINCT) return th_.mk_or(s, t);
    return th_.mk_eq(th_.mk_and(t, s), t);
}

Term* BvInverter::ic_or(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    if (predicate == smtlib::DISTINCT) return th_.mk_or(th_.mk_not(s), th_.mk_not(t));
    return th_.mk_eq(th_.mk_or(t, s), t);
}

Term* BvInverter::ic_ite(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    auto* app = node->as_app();
    if (idx_x == 0) {
        return th_.mk_or(mk_pred(predicate, app->param(1), t), mk_pred(predicate, app->param(2), t));
    }
    Term* c = app->param(0);
    Term* s = app->param(3 - idx_x);
    Term* ic_x = ic_predicate(predicate, t);
    Term* ic_s = mk_pred(predicate, s, t);
    return (idx_x == 1) ? th_.mk_ite(c, ic_x, ic_s) : th_.mk_ite(c, ic_s, ic_x);
}

Term* BvInverter::ic_bv_and(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw));
    if (predicate == smtlib::BVULE) return th_.true_term();
    if (predicate == smtlib::BVUGT) return mk_bin(smtlib::BVULT, t, s);
    if (predicate == smtlib::BVUGE) return mk_bin(smtlib::BVUGE, s, t);
    if (predicate == smtlib::BVSLT) {
        return mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVAND, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, t)), s), t);
    }
    if (predicate == smtlib::BVSLE) {
        return mk_bin(smtlib::BVUGE, s, mk_bin(smtlib::BVAND, t, mk_min_signed(bw)));
    }
    if (predicate == smtlib::BVSGT) {
        return mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVAND, s, mk_max_signed(bw)));
    }
    if (predicate == smtlib::BVSGE) {
        return th_.mk_or(
            th_.mk_eq(mk_bin(smtlib::BVAND, s, t), t),
            mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVAND, mk_bin(smtlib::BVSUB, t, s), s)));
    }
    if (predicate == smtlib::DISTINCT) {
        Term* z = mk_zero(bw);
        return th_.mk_or(mk_pred(smtlib::DISTINCT, s, z), mk_pred(smtlib::DISTINCT, t, z));
    }
    return th_.mk_eq(mk_bin(smtlib::BVAND, t, s), t);
}

Term* BvInverter::ic_bv_or(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) return mk_bin(smtlib::BVULT, s, t);
    if (predicate == smtlib::BVULE) return mk_bin(smtlib::BVUGE, t, s);
    if (predicate == smtlib::BVUGT) return mk_bin(smtlib::BVULT, t, mk_ones(bw));
    if (predicate == smtlib::BVUGE) return th_.true_term();
    if (predicate == smtlib::BVSLT) {
        return mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVOR, mk_un(smtlib::BVNOT, mk_bin(smtlib::BVSUB, s, t)), s), t);
    }
    if (predicate == smtlib::BVSLE) {
        return mk_bin(smtlib::BVSGE, t, mk_bin(smtlib::BVOR, s, mk_min_signed(bw)));
    }
    if (predicate == smtlib::BVSGT) {
        return mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVOR, s, mk_max_signed(bw)));
    }
    if (predicate == smtlib::BVSGE) {
        return mk_bin(smtlib::BVSGE, s, mk_bin(smtlib::BVAND, s, t));
    }
    if (predicate == smtlib::DISTINCT) {
        Term* o = mk_ones(bw);
        return th_.mk_or(mk_pred(smtlib::DISTINCT, s, o), mk_pred(smtlib::DISTINCT, t, o));
    }
    return th_.mk_eq(mk_bin(smtlib::BVOR, t, s), t);
}

Term* BvInverter::ic_bv_mul(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    Term* mask = mk_bin(smtlib::BVOR, mk_un(smtlib::BVNEG, s), s);
    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw));
    if (predicate == smtlib::BVULE) return th_.true_term();
    if (predicate == smtlib::BVUGT) return mk_bin(smtlib::BVULT, t, mask);
    if (predicate == smtlib::BVUGE) return mk_bin(smtlib::BVUGE, mask, t);
    if (predicate == smtlib::BVSLT) {
        return mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVAND, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, t)), mask), t);
    }
    if (predicate == smtlib::BVSLE) {
        Term* z = mk_zero(bw);
        return th_.mk_not(th_.mk_and(th_.mk_eq(s, z), mk_bin(smtlib::BVSLT, t, s)));
    }
    if (predicate == smtlib::BVSGT) {
        return mk_bin(smtlib::BVSLT, t,
                      mk_bin(smtlib::BVSUB, t,
                             mk_bin(smtlib::BVOR, mk_bin(smtlib::BVOR, s, t), mk_un(smtlib::BVNEG, s))));
    }
    if (predicate == smtlib::BVSGE) {
        return mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVAND, mask, mk_max_signed(bw)), t);
    }
    if (predicate == smtlib::DISTINCT) {
        Term* z = mk_zero(bw);
        return th_.mk_or(mk_pred(smtlib::DISTINCT, s, z), mk_pred(smtlib::DISTINCT, t, z));
    }
    return th_.mk_eq(mk_bin(smtlib::BVAND, mask, t), t);
}

Term* BvInverter::ic_bv_udiv(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) return th_.mk_and(mk_bin(smtlib::BVULT, z, s), mk_bin(smtlib::BVULT, z, t));
        return th_.mk_and(
            mk_bin(smtlib::BVULT, z, mk_un(smtlib::BVNOT, mk_bin(smtlib::BVAND, mk_un(smtlib::BVNEG, t), s))),
            mk_bin(smtlib::BVULT, z, t));
    }
    if (predicate == smtlib::BVULE) {
        if (idx_x == 0) {
            return mk_bin(smtlib::BVUGE, mk_bin(smtlib::BVOR, s, t), mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, s)));
        }
        return mk_bin(smtlib::BVULT, mk_zero(bw), mk_bin(smtlib::BVOR, mk_un(smtlib::BVNOT, s), t));
    }
    if (predicate == smtlib::BVUGT) {
        Term* ones = mk_ones(bw);
        if (idx_x == 0) return mk_bin(smtlib::BVUGT, mk_bin(smtlib::BVUDIV, ones, s), t);
        return mk_bin(smtlib::BVULT, t, ones);
    }
    if (predicate == smtlib::BVUGE) {
        if (idx_x == 0) {
            return th_.mk_eq(mk_bin(smtlib::BVAND, mk_bin(smtlib::BVUDIV, mk_bin(smtlib::BVMUL, s, t), t), s), s);
        }
        return th_.true_term();
    }
    if (predicate == smtlib::BVSLT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_implies(mk_bin(smtlib::BVSLE, t, z),
                                  mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVUDIV, mk_min_signed(bw), s), t));
        }
        return th_.mk_or(mk_bin(smtlib::BVSLT, s, t), mk_bin(smtlib::BVSGE, t, z));
    }
    if (predicate == smtlib::BVSLE) {
        if (idx_x == 0) {
            Term* z = mk_zero(bw);
            return th_.mk_or(
                th_.mk_eq(mk_bin(smtlib::BVUDIV, mk_bin(smtlib::BVMUL, s, t), s), t),
                th_.mk_implies(mk_bin(smtlib::BVSLE, t, z),
                               mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVUDIV, mk_min_signed(bw), s), t)));
        }
        return th_.mk_or(mk_bin(smtlib::BVSGE, t, mk_ones(bw)), mk_bin(smtlib::BVSGE, t, s));
    }
    if (predicate == smtlib::BVSGT) {
        if (idx_x == 0) {
            return th_.mk_or(
                mk_bin(smtlib::BVSGT, mk_bin(smtlib::BVUDIV, mk_ones(bw), s), t),
                mk_bin(smtlib::BVSGT, mk_bin(smtlib::BVUDIV, mk_max_signed(bw), s), t));
        }
        if (bw > 1) {
            Term* z = mk_zero(bw);
            Term* one = mk_one(bw);
            return th_.mk_and(
                th_.mk_implies(mk_bin(smtlib::BVSGE, s, z), mk_bin(smtlib::BVSGT, s, t)),
                th_.mk_implies(mk_bin(smtlib::BVSLT, s, z), mk_bin(smtlib::BVSGT, mk_bin(smtlib::BVLSHR, s, one), t)));
        }
        return mk_bin(smtlib::BVSGT, s, t);
    }
    if (predicate == smtlib::BVSGE) {
        if (idx_x == 0) {
            return th_.mk_or(
                mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVUDIV, mk_ones(bw), s), t),
                mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVUDIV, mk_max_signed(bw), s), t));
        }
        if (bw > 1) {
            Term* z = mk_zero(bw);
            Term* one = mk_one(bw);
            return th_.mk_and(
                th_.mk_implies(mk_bin(smtlib::BVSGE, s, z), mk_bin(smtlib::BVSGE, s, t)),
                th_.mk_implies(mk_bin(smtlib::BVSLT, s, z), mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVLSHR, s, one), t)));
        }
        return mk_bin(smtlib::BVSGE, s, t);
    }
    if (predicate == smtlib::DISTINCT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_or(mk_pred(smtlib::DISTINCT, s, z), mk_pred(smtlib::DISTINCT, t, mk_ones(bw)));
        }
        if (bw > 1) return th_.true_term();
        return th_.mk_eq(mk_bin(smtlib::BVAND, s, t), z);
    }
    if (idx_x == 0) {
        return th_.mk_eq(mk_bin(smtlib::BVUDIV, mk_bin(smtlib::BVMUL, s, t), s), t);
    }
    return th_.mk_eq(mk_bin(smtlib::BVUDIV, s, mk_bin(smtlib::BVUDIV, s, t)), t);
}

Term* BvInverter::ic_bv_urem(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw));
    if (predicate == smtlib::BVULE) return th_.true_term();
    if (predicate == smtlib::BVUGT) {
        if (idx_x == 0) return mk_bin(smtlib::BVULT, t, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, s)));
        return mk_bin(smtlib::BVULT, t, s);
    }
    if (predicate == smtlib::BVUGE) {
        if (idx_x == 0) return mk_bin(smtlib::BVUGE, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, s)), t);
        return th_.mk_or(
            mk_bin(smtlib::BVUGE,
                   mk_bin(smtlib::BVAND, mk_bin(smtlib::BVSUB, mk_bin(smtlib::BVADD, t, t), s), s), t),
            mk_bin(smtlib::BVULT, t, s));
    }
    if (predicate == smtlib::BVSLT) {
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSLT, mk_un(smtlib::BVNOT, t),
                          mk_bin(smtlib::BVOR, mk_un(smtlib::BVNEG, s), mk_un(smtlib::BVNEG, t)));
        }
        return th_.mk_or(mk_bin(smtlib::BVSLT, s, t), mk_bin(smtlib::BVSLT, mk_zero(bw), t));
    }
    if (predicate == smtlib::BVSLE) {
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSLT, mk_ones(bw), mk_bin(smtlib::BVAND, mk_un(smtlib::BVNEG, s), t));
        }
        return th_.mk_or(mk_bin(smtlib::BVULT, t, mk_min_signed(bw)), mk_bin(smtlib::BVSGE, t, s));
    }
    if (predicate == smtlib::BVSGT) {
        Term* z = mk_zero(bw);
        Term* one = mk_one(bw);
        if (idx_x == 0) {
            return th_.mk_and(
                th_.mk_and(
                    th_.mk_implies(mk_bin(smtlib::BVSGT, s, z),
                                  mk_bin(smtlib::BVSLT, t, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, s)))),
                    th_.mk_implies(mk_bin(smtlib::BVSLE, s, z),
                                  mk_pred(smtlib::DISTINCT, t, mk_max_signed(bw)))),
                th_.mk_or(mk_pred(smtlib::DISTINCT, t, z), mk_pred(smtlib::DISTINCT, s, one)));
        }
        return th_.mk_and(
            th_.mk_implies(mk_bin(smtlib::BVSGE, s, z), mk_bin(smtlib::BVSGT, s, t)),
            th_.mk_implies(mk_bin(smtlib::BVSLT, s, z),
                          mk_bin(smtlib::BVSGT, mk_bin(smtlib::BVLSHR, mk_bin(smtlib::BVSUB, s, one), one), t)));
    }
    if (predicate == smtlib::BVSGE) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_or(mk_bin(smtlib::BVSLT, t, s), mk_bin(smtlib::BVSGE, z, s));
        }
        return th_.mk_and(
            th_.mk_implies(mk_bin(smtlib::BVSGE, s, z), mk_bin(smtlib::BVSGE, s, t)),
            th_.mk_implies(th_.mk_and(mk_bin(smtlib::BVSLT, s, z), mk_bin(smtlib::BVSGE, t, z)),
                          mk_bin(smtlib::BVUGT, mk_bin(smtlib::BVSUB, s, t), t)));
    }
    if (predicate == smtlib::DISTINCT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_or(mk_pred(smtlib::DISTINCT, s, mk_one(bw)), mk_pred(smtlib::DISTINCT, t, z));
        }
        return th_.mk_or(mk_pred(smtlib::DISTINCT, s, z), mk_pred(smtlib::DISTINCT, t, z));
    }
    if (idx_x == 0) {
        return mk_bin(smtlib::BVUGE, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, s)), t);
    }
    return mk_bin(smtlib::BVUGE,
                  mk_bin(smtlib::BVAND, mk_bin(smtlib::BVSUB, mk_bin(smtlib::BVADD, t, t), s), s), t);
}

Term* BvInverter::ic_shift_for_all_i(std::string_view predicate, std::string_view op, Term* s, Term* t) {
    uint32_t bw = s->sort()->bitvec_width();
    if (bw > 64) {
        bail_ = true;
        return nullptr;
    }
    std::vector<Term*> args;
    args.reserve(bw + 1);
    for (uint32_t i = 0; i <= bw; ++i) {
        args.push_back(mk_pred(predicate, mk_bin(op, s, mk_bv_const(BigInt(i), bw)), t));
    }
    return th_.mk_or(args);
}

Term* BvInverter::ic_bv_shr(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw));
    if (predicate == smtlib::BVULE) return th_.true_term();
    if (predicate == smtlib::BVUGT) {
        if (idx_x == 0) return mk_bin(smtlib::BVULT, t, mk_bin(smtlib::BVLSHR, mk_un(smtlib::BVNOT, s), s));
        return mk_bin(smtlib::BVULT, t, s);
    }
    if (predicate == smtlib::BVUGE) {
        if (idx_x == 0) return th_.mk_eq(mk_bin(smtlib::BVLSHR, mk_bin(smtlib::BVSHL, t, s), s), t);
        return mk_bin(smtlib::BVUGE, s, t);
    }
    if (predicate == smtlib::BVSLT) {
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVLSHR, mk_un(smtlib::BVNOT, mk_un(smtlib::BVNEG, t)), s), t);
        }
        return th_.mk_or(mk_bin(smtlib::BVSLT, s, t), mk_bin(smtlib::BVSLT, mk_zero(bw), t));
    }
    if (predicate == smtlib::BVSLE) {
        if (idx_x == 0) return mk_bin(smtlib::BVSGE, t, mk_bin(smtlib::BVLSHR, t, s));
        return th_.mk_or(mk_bin(smtlib::BVULT, t, mk_min_signed(bw)), mk_bin(smtlib::BVSGE, t, s));
    }
    if (predicate == smtlib::BVSGT) {
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVLSHR, mk_bin(smtlib::BVSHL, mk_max_signed(bw), s), s));
        }
        Term* z = mk_zero(bw);
        Term* one = mk_one(bw);
        return th_.mk_and(
            th_.mk_implies(mk_bin(smtlib::BVSLT, s, z), mk_bin(smtlib::BVSGT, mk_bin(smtlib::BVLSHR, s, one), t)),
            th_.mk_implies(mk_bin(smtlib::BVSGE, s, z), mk_bin(smtlib::BVSGT, s, t)));
    }
    if (predicate == smtlib::BVSGE) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_implies(mk_pred(smtlib::DISTINCT, s, z),
                                  mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVLSHR, mk_ones(bw), s), t));
        }
        Term* one = mk_one(bw);
        return th_.mk_and(
            th_.mk_implies(mk_bin(smtlib::BVSLT, s, z), mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVLSHR, s, one), t)),
            th_.mk_implies(mk_bin(smtlib::BVSGE, s, z), mk_bin(smtlib::BVSGE, s, t)));
    }
    if (predicate == smtlib::DISTINCT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_or(mk_pred(smtlib::DISTINCT, t, z),
                             mk_bin(smtlib::BVULT, s, mk_bv_const(BigInt(bw), bw)));
        }
        return th_.mk_or(mk_pred(smtlib::DISTINCT, s, z), mk_pred(smtlib::DISTINCT, t, z));
    }
    if (idx_x == 0) return th_.mk_eq(mk_bin(smtlib::BVLSHR, mk_bin(smtlib::BVSHL, t, s), s), t);
    return ic_shift_for_all_i(smtlib::EQUALS, smtlib::BVLSHR, s, t);
}

Term* BvInverter::ic_bv_ashr(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) return mk_pred(smtlib::DISTINCT, t, z);
        return th_.mk_and(
            th_.mk_or(mk_bin(smtlib::BVULT, s, t), mk_bin(smtlib::BVSGE, s, z)),
            mk_pred(smtlib::DISTINCT, t, z));
    }
    if (predicate == smtlib::BVULE) {
        if (idx_x == 0) return th_.true_term();
        return th_.mk_or(mk_bin(smtlib::BVULT, s, mk_min_signed(bw)), mk_bin(smtlib::BVUGE, t, s));
    }
    if (predicate == smtlib::BVUGT) {
        if (idx_x == 0) return mk_bin(smtlib::BVULT, t, mk_ones(bw));
        return th_.mk_or(
            mk_bin(smtlib::BVSLT, s, mk_bin(smtlib::BVLSHR, s, mk_un(smtlib::BVNOT, t))),
            mk_bin(smtlib::BVULT, t, s));
    }
    if (predicate == smtlib::BVUGE) {
        if (idx_x == 0) return th_.true_term();
        return th_.mk_not(th_.mk_and(mk_bin(smtlib::BVULT, s, mk_un(smtlib::BVNOT, s)),
                                     mk_bin(smtlib::BVULT, s, t)));
    }
    if (predicate == smtlib::BVSLT) {
        if (idx_x == 0) return mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVASHR, mk_min_signed(bw), s), t);
        return th_.mk_or(mk_bin(smtlib::BVSLT, s, t), mk_bin(smtlib::BVSLT, mk_zero(bw), t));
    }
    if (predicate == smtlib::BVSLE) {
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSGE, t, mk_un(smtlib::BVNOT, mk_bin(smtlib::BVLSHR, mk_max_signed(bw), s)));
        }
        return th_.mk_or(mk_bin(smtlib::BVSGE, t, mk_zero(bw)), mk_bin(smtlib::BVSGE, t, s));
    }
    if (predicate == smtlib::BVSGT) {
        Term* maxs = mk_max_signed(bw);
        if (idx_x == 0) return mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVLSHR, maxs, s));
        return th_.mk_and(mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVAND, s, maxs)),
                          mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVOR, s, maxs)));
    }
    if (predicate == smtlib::BVSGE) {
        if (idx_x == 0) return mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVLSHR, mk_max_signed(bw), s), t);
        return th_.mk_not(th_.mk_and(mk_bin(smtlib::BVULT, t, mk_un(smtlib::BVNOT, t)),
                                     mk_bin(smtlib::BVSLT, s, t)));
    }
    if (predicate == smtlib::DISTINCT) {
        if (idx_x == 0) return th_.true_term();
        Term* z = mk_zero(bw);
        Term* o = mk_ones(bw);
        return th_.mk_and(
            th_.mk_or(mk_pred(smtlib::DISTINCT, t, z), mk_pred(smtlib::DISTINCT, s, z)),
            th_.mk_or(mk_pred(smtlib::DISTINCT, t, o), mk_pred(smtlib::DISTINCT, s, o)));
    }
    if (idx_x == 0) {
        Term* w_c = mk_bv_const(BigInt(bw), bw);
        Term* z = mk_zero(bw);
        Term* o = mk_ones(bw);
        return th_.mk_and(
            th_.mk_implies(mk_bin(smtlib::BVULT, s, w_c),
                           th_.mk_eq(mk_bin(smtlib::BVASHR, mk_bin(smtlib::BVSHL, t, s), s), t)),
            th_.mk_implies(mk_bin(smtlib::BVUGE, s, w_c),
                           th_.mk_or(th_.mk_eq(t, o), th_.mk_eq(t, z))));
    }
    return ic_shift_for_all_i(smtlib::EQUALS, smtlib::BVASHR, s, t);
}

Term* BvInverter::ic_bv_shl(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw = s->sort()->bitvec_width();
    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw));
    if (predicate == smtlib::BVULE) return th_.true_term();
    if (predicate == smtlib::BVUGT) {
        if (idx_x == 0) return mk_bin(smtlib::BVULT, t, mk_bin(smtlib::BVSHL, mk_ones(bw), s));
        return ic_shift_for_all_i(smtlib::BVUGT, smtlib::BVSHL, s, t);
    }
    if (predicate == smtlib::BVUGE) {
        if (idx_x == 0) return mk_bin(smtlib::BVUGE, mk_bin(smtlib::BVSHL, mk_ones(bw), s), t);
        return ic_shift_for_all_i(smtlib::BVUGE, smtlib::BVSHL, s, t);
    }
    if (predicate == smtlib::BVSLT) {
        Term* mins = mk_min_signed(bw);
        if (idx_x == 0) return mk_bin(smtlib::BVSLT, mk_bin(smtlib::BVSHL, mk_bin(smtlib::BVLSHR, mins, s), s), t);
        return mk_bin(smtlib::BVULT, mk_bin(smtlib::BVSHL, mins, s), mk_bin(smtlib::BVADD, t, mins));
    }
    if (predicate == smtlib::BVSLE) {
        Term* mins = mk_min_signed(bw);
        if (idx_x == 0) return mk_bin(smtlib::BVULT, mk_bin(smtlib::BVLSHR, t, mk_bin(smtlib::BVLSHR, t, s)), mins);
        return mk_bin(smtlib::BVULT, mk_bin(smtlib::BVLSHR, t, s), mins);
    }
    if (predicate == smtlib::BVSGT) {
        Term* maxs = mk_max_signed(bw);
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSLT, t, mk_bin(smtlib::BVAND, mk_bin(smtlib::BVSHL, maxs, s), maxs));
        }
        return ic_shift_for_all_i(smtlib::BVSGT, smtlib::BVSHL, s, t);
    }
    if (predicate == smtlib::BVSGE) {
        Term* maxs = mk_max_signed(bw);
        if (idx_x == 0) {
            return mk_bin(smtlib::BVSGE, mk_bin(smtlib::BVAND, mk_bin(smtlib::BVSHL, maxs, s), maxs), t);
        }
        return ic_shift_for_all_i(smtlib::BVSGE, smtlib::BVSHL, s, t);
    }
    if (predicate == smtlib::DISTINCT) {
        Term* z = mk_zero(bw);
        if (idx_x == 0) {
            return th_.mk_or(mk_pred(smtlib::DISTINCT, t, z),
                             mk_bin(smtlib::BVULT, s, mk_bv_const(BigInt(bw), bw)));
        }
        return th_.mk_or(mk_pred(smtlib::DISTINCT, s, z), mk_pred(smtlib::DISTINCT, t, z));
    }
    if (idx_x == 0) return th_.mk_eq(mk_bin(smtlib::BVSHL, mk_bin(smtlib::BVLSHR, t, s), s), t);
    return ic_shift_for_all_i(smtlib::EQUALS, smtlib::BVSHL, s, t);
}

Term* BvInverter::ic_bv_concat(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    Term* x = node->as_app()->param(idx_x);
    Term* s = node->as_app()->param(1 - idx_x);
    uint32_t bw_x = x->sort()->bitvec_width();
    uint32_t bw_s = s->sort()->bitvec_width();
    uint32_t bw_t = t->sort()->bitvec_width();
    Term* t_x = (idx_x == 0) ? mk_extract(t, bw_t - 1, bw_t - bw_x) : mk_extract(t, bw_x - 1, 0);
    Term* t_s = (idx_x == 0) ? mk_extract(t, bw_s - 1, 0) : mk_extract(t, bw_t - 1, bw_t - bw_s);

    if (predicate == smtlib::BVULT) {
        Term* z = mk_zero(bw_x);
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, z), mk_bin(smtlib::BVULT, s, t_s));
        return th_.mk_and(mk_bin(smtlib::BVULE, s, t_s),
                          th_.mk_implies(th_.mk_eq(s, t_s), mk_pred(smtlib::DISTINCT, t_x, z)));
    }
    if (predicate == smtlib::BVULE) {
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, mk_zero(bw_x)), mk_bin(smtlib::BVULE, s, t_s));
        return mk_bin(smtlib::BVULE, s, t_s);
    }
    if (predicate == smtlib::BVUGT) {
        Term* o = mk_ones(bw_x);
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, o), mk_bin(smtlib::BVUGT, s, t_s));
        return th_.mk_and(mk_bin(smtlib::BVUGE, s, t_s),
                          th_.mk_implies(th_.mk_eq(s, t_s), mk_pred(smtlib::DISTINCT, t_x, o)));
    }
    if (predicate == smtlib::BVUGE) {
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, mk_ones(bw_x)), mk_bin(smtlib::BVUGE, s, t_s));
        return mk_bin(smtlib::BVUGE, s, t_s);
    }
    if (predicate == smtlib::BVSLT) {
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, mk_min_signed(bw_x)), mk_bin(smtlib::BVULT, s, t_s));
        return th_.mk_and(mk_bin(smtlib::BVSLE, s, t_s),
                          th_.mk_implies(th_.mk_eq(s, t_s), mk_pred(smtlib::DISTINCT, t_x, mk_zero(bw_x))));
    }
    if (predicate == smtlib::BVSLE) {
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, mk_min_signed(bw_x)), mk_bin(smtlib::BVULE, s, t_s));
        return mk_bin(smtlib::BVSLE, s, t_s);
    }
    if (predicate == smtlib::BVSGT) {
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, mk_max_signed(bw_x)), mk_bin(smtlib::BVUGT, s, t_s));
        return th_.mk_and(mk_bin(smtlib::BVSGE, s, t_s),
                          th_.mk_implies(th_.mk_eq(s, t_s), mk_pred(smtlib::DISTINCT, t_x, mk_ones(bw_x))));
    }
    if (predicate == smtlib::BVSGE) {
        if (idx_x == 0) return th_.mk_implies(th_.mk_eq(t_x, mk_max_signed(bw_x)), mk_bin(smtlib::BVUGE, s, t_s));
        return mk_bin(smtlib::BVSGE, s, t_s);
    }
    if (predicate == smtlib::DISTINCT) return th_.true_term();
    return th_.mk_eq(s, t_s);
}

Term* BvInverter::ic_bv_sext(std::string_view predicate, Term* node, Term* t, size_t idx_x) {
    (void)idx_x;
    Term* x = node->as_app()->param(0);
    uint32_t bw_t = t->sort()->bitvec_width();
    uint32_t bw_x = x->sort()->bitvec_width();
    uint32_t n = bw_t - bw_x;
    if (n == 0) return ic_predicate(predicate, t);

    if (predicate == smtlib::BVULT) return mk_pred(smtlib::DISTINCT, t, mk_zero(bw_t));
    if (predicate == smtlib::BVUGT) return mk_pred(smtlib::DISTINCT, t, mk_ones(bw_t));
    if (predicate == smtlib::BVSLT) return mk_bin(smtlib::BVSLT, mk_sext(mk_min_signed(bw_x), n), t);
    if (predicate == smtlib::BVSGT) return mk_bin(smtlib::BVSLT, t, mk_zext(mk_max_signed(bw_x), n));
    if (predicate == smtlib::BVSLE) {
        return mk_bin(smtlib::BVSGE, t, mk_un(smtlib::BVNOT, mk_zext(mk_max_signed(bw_x), n)));
    }
    if (predicate == smtlib::BVSGE) {
        uint32_t u = bw_t - 1;
        uint32_t l = bw_t - 1 - n;
        Term* ex = mk_extract(t, u, l);
        return th_.mk_or(
            th_.mk_or(th_.mk_eq(ex, mk_zero(n + 1)), th_.mk_eq(ex, mk_ones(n + 1))),
            mk_bin(smtlib::BVSLT, t, mk_zext(mk_max_signed(bw_x), n)));
    }
    if (predicate == smtlib::BVULE || predicate == smtlib::BVUGE || predicate == smtlib::DISTINCT) {
        return th_.true_term();
    }
    uint32_t u = bw_t - 1;
    uint32_t l = bw_t - 1 - n;
    Term* ex = mk_extract(t, u, l);
    return th_.mk_or(th_.mk_eq(ex, mk_zero(n + 1)), th_.mk_eq(ex, mk_ones(n + 1)));
}

} // namespace smtinterpol::bv
