#include "theory/bv/bv_rewriter.hpp"
#include "theory/bv/bv_rewriter_internal.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

using namespace rewriter_detail;

namespace {

// Conservative sound unsigned interval [lo, hi] for a BV term (0 <= lo <= val <= hi < 2^w).
void bv_unsigned_interval(Term* t, uint32_t w, BigInt& lo, BigInt& hi, int depth, int& budget) {
    if (!t || depth > 12 || budget <= 0 || w == 0 || !t->sort()->is_bitvec_sort()) {
        lo = BigInt(0);
        hi = cached_all1(w);
        return;
    }
    --budget;
    if (t->is_constant()) {
        lo = hi = bv_mask(t->as_const()->rational().numerator(), w);
        return;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::ZERO_EXTEND && app->num_params() == 1) {
            uint32_t iw = app->param(0)->sort()->bitvec_width();
            bv_unsigned_interval(app->param(0), iw, lo, hi, depth + 1, budget);
            return;
        }
        if (fn == smtlib::CONCAT && app->num_params() == 2) {
            uint32_t lw = app->param(0)->sort()->bitvec_width();
            uint32_t rw = app->param(1)->sort()->bitvec_width();
            BigInt ll, lh, rl, rh;
            bv_unsigned_interval(app->param(0), lw, ll, lh, depth + 1, budget);
            bv_unsigned_interval(app->param(1), rw, rl, rh, depth + 1, budget);
            lo = ll * cached_pow2(rw) + rl;
            hi = lh * cached_pow2(rw) + rh;
            return;
        }
        if (fn == smtlib::BVLSHR && app->num_params() == 2 && app->param(1)->is_constant()) {
            BigInt sh = bv_mask(app->param(1)->as_const()->rational().numerator(), w);
            if (sh >= BigInt(w)) {
                lo = hi = BigInt(0);
                return;
            }
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            BigInt al, ah;
            bv_unsigned_interval(app->param(0), w, al, ah, depth + 1, budget);
            lo = BigInt::smt_div(al, cached_pow2(k));
            hi = BigInt::smt_div(ah, cached_pow2(k));
            return;
        }
        if (fn == smtlib::BVAND && app->num_params() == 2) {
            BigInt al, ah, bl, bh;
            bv_unsigned_interval(app->param(0), w, al, ah, depth + 1, budget);
            bv_unsigned_interval(app->param(1), w, bl, bh, depth + 1, budget);
            lo = BigInt(0);
            hi = (ah < bh) ? ah : bh;
            return;
        }
        if (fn == smtlib::BVADD && app->num_params() == 2) {
            BigInt al, ah, bl, bh;
            bv_unsigned_interval(app->param(0), w, al, ah, depth + 1, budget);
            bv_unsigned_interval(app->param(1), w, bl, bh, depth + 1, budget);
            BigInt sum_hi = ah + bh;
            if (sum_hi < cached_pow2(w)) {
                lo = al + bl;
                hi = sum_hi;
                return;
            }
        }
        if (fn == smtlib::ITE && app->num_params() == 3) {
            BigInt tl, th_, el, eh;
            bv_unsigned_interval(app->param(1), w, tl, th_, depth + 1, budget);
            bv_unsigned_interval(app->param(2), w, el, eh, depth + 1, budget);
            lo = (tl < el) ? tl : el;
            hi = (th_ > eh) ? th_ : eh;
            return;
        }
    }
    lo = BigInt(0);
    hi = cached_all1(w);
}

Term* strip_leading_zero_ext(Term* t, uint32_t& out_iw) {
    if (!t || !t->is_application()) return nullptr;
    auto* app = t->as_app();
    std::string_view fn = app->function()->name();
    if (fn == smtlib::ZERO_EXTEND && app->num_params() == 1) {
        out_iw = app->param(0)->sort()->bitvec_width();
        return app->param(0);
    }
    if (fn == smtlib::CONCAT && app->num_params() == 2 && is_bv_zero(app->param(0))) {
        out_iw = app->param(1)->sort()->bitvec_width();
        return app->param(1);
    }
    return nullptr;
}

} // namespace

Term* BvRewriter::rewrite_app_bv_arith(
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

    if (name == smtlib::BVNEG && ps.size() == 1) {
        return mk_bvneg(ps[0]);
    }
    if (name == smtlib::BVADD) {
        // 1. O(1) constant hoisting & peeling on binary BVADD preserves shared DAG subterms
        //    (critical for nested let-bound prefix-sum chains like (bvadd C @def_k)!).
        if (ps.size() == 2) {
            if (ps[0]->is_constant() && ps[1]->is_constant()) {
                return th_.bitvec_const(bv_mask(bv_val(ps[0]) + bv_val(ps[1]), w), w);
            }
            BigInt c_hoist(0);
            Term* rem[2] = {ps[0], ps[1]};
            bool peeled = false;
            auto peel_const = [&](Term*& t) {
                int g = 0;
                while (g++ < 8) {
                    if (t->is_constant()) {
                        c_hoist = bv_mask(c_hoist + bv_val(t), w);
                        t = nullptr;
                        peeled = true;
                        return;
                    }
                    if (!t->is_application()) return;
                    auto* ta = t->as_app();
                    std::string_view tn = ta->function()->name();
                    if (tn == smtlib::BVADD && ta->num_params() == 2) {
                        if (ta->param(0)->is_constant()) {
                            c_hoist = bv_mask(c_hoist + bv_val(ta->param(0)), w);
                            t = ta->param(1);
                            peeled = true;
                            continue;
                        }
                        if (ta->param(1)->is_constant()) {
                            c_hoist = bv_mask(c_hoist + bv_val(ta->param(1)), w);
                            t = ta->param(0);
                            peeled = true;
                            continue;
                        }
                    }
                    if (tn == smtlib::BVSUB && ta->num_params() == 2 && ta->param(1)->is_constant()) {
                        c_hoist = bv_mask(c_hoist - bv_val(ta->param(1)), w);
                        t = ta->param(0);
                        peeled = true;
                        continue;
                    }
                    return;
                }
            };
            peel_const(rem[0]);
            peel_const(rem[1]);
            if (!rem[0] && !rem[1]) return th_.bitvec_const(c_hoist, w);
            if (!rem[0] || !rem[1]) {
                Term* single = rem[0] ? rem[0] : rem[1];
                if (c_hoist.is_zero()) return single;
                if (c_hoist == BigInt(1) && single->is_application() &&
                    single->as_app()->function()->name() == smtlib::BVNOT &&
                    single->as_app()->num_params() == 1) {
                    return mk_bvneg(single->as_app()->param(0));
                }
                // BV_ADD_ITE2: (+ C (ite cond C1 C2)) -> (ite cond (C+C1) (C+C2))
                if (single->is_application() && single->as_app()->function()->name() == smtlib::ITE &&
                    single->as_app()->num_params() == 3 &&
                    single->as_app()->param(1)->is_constant() &&
                    single->as_app()->param(2)->is_constant()) {
                    auto* ia = single->as_app();
                    Term* nt = th_.bitvec_const(bv_mask(c_hoist + bv_val(ia->param(1)), w), w);
                    Term* ne = th_.bitvec_const(bv_mask(c_hoist + bv_val(ia->param(2)), w), w);
                    return (nt == ne) ? nt : th_.mk_ite(ia->param(0), nt, ne);
                }
                Sort* s2[2] = {rs, rs};
                return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(c_hoist, w), single);
            }
            if (rem[0] == rem[1]) {
                Sort* s2[2] = {rs, rs};
                Term* dbl = nullptr;
                if (w == 1) {
                    dbl = th_.bitvec_const(BigInt(0), 1);
                } else {
                    Term* lo = rewrite_extract(nullptr, rem[0], w - 2, 0);
                    Term* z = th_.bitvec_const(BigInt(0), 1);
                    Sort* sc[2] = {lo->sort(), z->sort()};
                    dbl = th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z);
                }
                if (c_hoist.is_zero()) return dbl;
                return th_.term(th_.get_function(smtlib::BVADD, s2), th_.bitvec_const(c_hoist, w), dbl);
            }
            if (is_bv_not_of(rem[0], rem[1])) {
                return th_.bitvec_const(bv_mask(c_hoist + all1, w), w);
            }
            if (c_hoist.is_zero()) {
                // (~a) + (a urem b) == ~(a - (a urem b)) == ~((a udiv b) * b) for all a, b (incl. b == 0).
                auto try_not_add_urem = [&](Term* nt, Term* rt) -> Term* {
                    if (!nt->is_application() || nt->as_app()->function()->name() != smtlib::BVNOT ||
                        nt->as_app()->num_params() != 1) return nullptr;
                    if (!rt->is_application() || rt->as_app()->function()->name() != smtlib::BVUREM ||
                        rt->as_app()->num_params() != 2) return nullptr;
                    Term* a_t = nt->as_app()->param(0);
                    if (rt->as_app()->param(0) != a_t) return nullptr;
                    Term* b_t = rt->as_app()->param(1);
                    Sort* s1[1] = {rs};
                    Sort* s2[2] = {rs, rs};
                    Term* q_t = th_.term(th_.get_function(smtlib::BVUDIV, s2), a_t, b_t);
                    Term* m0 = q_t;
                    Term* m1 = b_t;
                    if (m0->id() > m1->id()) std::swap(m0, m1);
                    Term* prod = th_.term(th_.get_function(smtlib::BVMUL, s2), m0, m1);
                    return th_.term(th_.get_function(smtlib::BVNOT, s1), prod);
                };
                if (Term* r = try_not_add_urem(rem[0], rem[1])) return r;
                if (Term* r = try_not_add_urem(rem[1], rem[0])) return r;
                // BV_ADD_ITE1: (bvadd (ite c a b) (ite c d e)) (or both bvnot-wrapped) when a==d or b==e
                auto peel_inv_ite_bv = [](Term* x, bool& inv, ApplicationTerm*& ite_a) -> bool {
                    inv = false;
                    Term* cur = x;
                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVNOT &&
                        cur->as_app()->num_params() == 1) {
                        inv = true;
                        cur = cur->as_app()->param(0);
                    }
                    if (cur->is_application() && cur->as_app()->function()->name() == smtlib::ITE &&
                        cur->as_app()->num_params() == 3) {
                        ite_a = cur->as_app();
                        return true;
                    }
                    return false;
                };
                bool inv0 = false, inv1 = false;
                ApplicationTerm *it0 = nullptr, *it1 = nullptr;
                if (peel_inv_ite_bv(rem[0], inv0, it0) && peel_inv_ite_bv(rem[1], inv1, it1) &&
                    inv0 == inv1 && it0->param(0) == it1->param(0) &&
                    (it0->param(1) == it1->param(1) || it0->param(2) == it1->param(2))) {
                    Sort* s1[1] = {rs};
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                    FunctionSymbol* addf = th_.get_function(smtlib::BVADD, s2);
                    auto opt_inv = [&](Term* x) { return inv0 ? th_.term(notf, x) : x; };
                    Term* tb = th_.term(addf, opt_inv(it0->param(1)), opt_inv(it1->param(1)));
                    Term* eb = th_.term(addf, opt_inv(it0->param(2)), opt_inv(it1->param(2)));
                    return (tb == eb) ? tb : th_.mk_ite(it0->param(0), tb, eb);
                }
                // BV_ADD_ITE2 (general): (bvadd x (ite c 0 e)) -> (ite c x (bvadd x e))
                auto try_add_ite_zero = [&](Term* ite_t, Term* other) -> Term* {
                    if (!ite_t->is_application() || ite_t->as_app()->function()->name() != smtlib::ITE ||
                        ite_t->as_app()->num_params() != 3) return nullptr;
                    auto* ia = ite_t->as_app();
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* addf = th_.get_function(smtlib::BVADD, s2);
                    if (is_bv_zero(ia->param(1))) {
                        return th_.mk_ite(ia->param(0), other, th_.term(addf, ia->param(2), other));
                    }
                    if (is_bv_zero(ia->param(2))) {
                        return th_.mk_ite(ia->param(0), th_.term(addf, ia->param(1), other), other);
                    }
                    return nullptr;
                };
                if (Term* r = try_add_ite_zero(rem[0], rem[1])) return r;
                if (Term* r = try_add_ite_zero(rem[1], rem[0])) return r;
            }
            // Check disjoint-interval concat merge on unflattened binary args before anything else.
            if (c_hoist.is_zero()) {
                if (Term* merged = try_merge_disjoint_concat(th_, ps, w)) return merged;
            }
            // Quick check if rem[0]/rem[1] cancel structurally via topological queue;
            // if NO non-constant term merges/cancels, keep the peeled binary node intact!
            auto try_cancel_binary = [&]() -> Term* {
                BigInt csum = c_hoist;
                std::map<uint32_t, std::pair<Term*, BigInt>, std::greater<uint32_t>> work;
                std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
                std::vector<Term*> order;
                size_t expanded = 0;
                bool nonconst_cancelled = false;
                constexpr size_t MAX_FLAT = 16;
                auto add_w = [&](Term* x, const BigInt& c) {
                    BigInt cm = bv_mask(c, w);
                    if (cm.is_zero()) { nonconst_cancelled = true; return; }
                    if (x->is_constant()) {
                        csum = bv_mask(csum + cm * bv_val(x), w);
                        return;
                    }
                    auto it = work.find(x->id());
                    if (it == work.end()) work.emplace(x->id(), std::make_pair(x, cm));
                    else {
                        BigInt s = bv_mask(it->second.second + cm, w);
                        if (s.is_zero()) { nonconst_cancelled = true; work.erase(it); }
                        else it->second.second = std::move(s);
                    }
                };
                add_w(rem[0], BigInt(1));
                add_w(rem[1], BigInt(1));
                while (!work.empty()) {
                    auto it = work.begin();
                    Term* x = it->second.first;
                    BigInt mult = std::move(it->second.second);
                    work.erase(it);
                    if (expanded < MAX_FLAT && x->is_application()) {
                        auto* xa = x->as_app();
                        std::string_view xn = xa->function()->name();
                        if (xn == smtlib::BVADD) {
                            ++expanded;
                            for (Term* xp : xa->parameters()) add_w(xp, mult);
                            continue;
                        }
                        if (xn == smtlib::BVNEG && xa->num_params() == 1) {
                            ++expanded;
                            add_w(xa->param(0), mod - mult);
                            continue;
                        }
                        if (xn == smtlib::BVNOT && xa->num_params() == 1) {
                            // bvnot(a) == -a - 1 (mod 2^w)
                            ++expanded;
                            csum = bv_mask(csum + mult * all1, w);
                            add_w(xa->param(0), mod - mult);
                            continue;
                        }
                        if (xn == smtlib::BVSUB && xa->num_params() == 2) {
                            ++expanded;
                            add_w(xa->param(0), mult);
                            add_w(xa->param(1), mod - mult);
                            continue;
                        }
                        if (xn == smtlib::BVMUL && xa->num_params() == 2) {
                            if (xa->param(1)->is_constant()) {
                                ++expanded;
                                add_w(xa->param(0), mult * bv_val(xa->param(1)));
                                continue;
                            }
                            if (xa->param(0)->is_constant()) {
                                ++expanded;
                                add_w(xa->param(1), mult * bv_val(xa->param(0)));
                                continue;
                            }
                        }
                    }
                    auto oit = coeffs.find(x);
                    if (oit == coeffs.end()) { coeffs.emplace(x, mult); order.push_back(x); }
                    else {
                        BigInt s = bv_mask(oit->second + mult, w);
                        if (s.is_zero()) nonconst_cancelled = true;
                        oit->second = std::move(s);
                    }
                }
                if (!nonconst_cancelled) return nullptr;
                // Never shatter a shared binary BVADD DAG into a larger flat sum:
                // only commit when cancellation genuinely collapses the result to <= 2 non-const terms!
                size_t live_terms = 0;
                for (Term* x : order) {
                    if (!coeffs[x].is_zero()) ++live_terms;
                }
                if (live_terms > 2) return nullptr;
                Sort* s2[2] = {rs, rs};
                std::sort(order.begin(), order.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
                std::vector<Term*> flat;
                flat.reserve(live_terms);
                for (Term* x : order) {
                    BigInt c = coeffs[x];
                    if (c.is_zero()) continue;
                    if (c == BigInt(1)) flat.push_back(x);
                    else if (c == all1) flat.push_back(mk_bvneg(x));
                    else {
                        uint32_t k = 0;
                        Term* ct = th_.bitvec_const(c, w);
                        if (is_bv_pow2(ct, k) && k >= 1 && k < w) {
                            Term* lo = rewrite_extract(nullptr, x, w - k - 1, 0);
                            Term* z = th_.bitvec_const(BigInt(0), k);
                            Sort* sc[2] = {lo->sort(), z->sort()};
                            flat.push_back(th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z));
                        } else {
                            flat.push_back(th_.term(th_.get_function(smtlib::BVMUL, s2), x, ct));
                        }
                    }
                }
                if (flat.empty()) return th_.bitvec_const(csum, w);
                if (flat.size() == 1 && csum == BigInt(1) && flat[0]->is_application() &&
                    flat[0]->as_app()->function()->name() == smtlib::BVNOT &&
                    flat[0]->as_app()->num_params() == 1) {
                    return mk_bvneg(flat[0]->as_app()->param(0));
                }
                if (csum.is_zero() && flat.size() >= 2) {
                    if (Term* merged = try_merge_disjoint_concat(th_, flat, w)) return merged;
                }
                if (w == 1 && flat.size() == 2 && csum.is_zero()) {
                    return th_.term(th_.get_function(smtlib::BVXOR, s2), flat[0], flat[1]);
                }
                FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
                Term* acc = flat[0];
                for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
                if (!csum.is_zero()) acc = th_.term(bf, th_.bitvec_const(csum, w), acc);
                return acc;
            };
            if (Term* r = try_cancel_binary()) return r;
            if (rem[0]->id() > rem[1]->id()) std::swap(rem[0], rem[1]);
            Sort* s2[2] = {rs, rs};
            FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
            Term* core = th_.term(bf, rem[0], rem[1]);
            if (w == 1 && c_hoist.is_zero()) {
                core = th_.term(th_.get_function(smtlib::BVXOR, s2), rem[0], rem[1]);
            }
            if (peeled && !c_hoist.is_zero()) return th_.term(bf, th_.bitvec_const(c_hoist, w), core);
            return core;
        }
        // N-ary BVADD (ps.size() >= 3): full topological max-id combination with constant hoisted to top.
        BigInt csum(0);
        std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
        std::vector<Term*> order;
        std::map<uint32_t, std::pair<Term*, BigInt>, std::greater<uint32_t>> work;
        size_t expanded = 0;
        constexpr size_t MAX_FLAT = 16;
        auto add_work = [&](Term* x, const BigInt& c) {
            BigInt cm = bv_mask(c, w);
            if (cm.is_zero()) return;
            if (x->is_constant()) {
                csum = bv_mask(csum + cm * bv_val(x), w);
                return;
            }
            auto it = work.find(x->id());
            if (it == work.end()) {
                work.emplace(x->id(), std::make_pair(x, cm));
            } else {
                BigInt s = bv_mask(it->second.second + cm, w);
                if (s.is_zero()) work.erase(it);
                else it->second.second = std::move(s);
            }
        };
        auto add_coeff = [&](Term* t, const BigInt& c) {
            BigInt cm = bv_mask(c, w);
            if (cm.is_zero()) return;
            auto it = coeffs.find(t);
            if (it == coeffs.end()) {
                coeffs.emplace(t, cm);
                order.push_back(t);
            } else {
                it->second = bv_mask(it->second + cm, w);
            }
        };
        for (Term* p : ps) add_work(p, BigInt(1));
        while (!work.empty()) {
            auto it = work.begin();
            Term* x = it->second.first;
            BigInt mult = std::move(it->second.second);
            work.erase(it);
            if (expanded < MAX_FLAT && x->is_application()) {
                auto* xa = x->as_app();
                std::string_view xn = xa->function()->name();
                if (xn == smtlib::BVADD) {
                    ++expanded;
                    for (Term* xp : xa->parameters()) add_work(xp, mult);
                    continue;
                }
                if (xn == smtlib::BVNEG && xa->num_params() == 1) {
                    ++expanded;
                    add_work(xa->param(0), mod - mult);
                    continue;
                }
                if (xn == smtlib::BVSUB && xa->num_params() == 2) {
                    ++expanded;
                    add_work(xa->param(0), mult);
                    add_work(xa->param(1), mod - mult);
                    continue;
                }
                if (xn == smtlib::BVMUL && xa->num_params() == 2) {
                    if (xa->param(1)->is_constant()) {
                        ++expanded;
                        add_work(xa->param(0), mult * bv_val(xa->param(1)));
                        continue;
                    }
                    if (xa->param(0)->is_constant()) {
                        ++expanded;
                        add_work(xa->param(1), mult * bv_val(xa->param(0)));
                        continue;
                    }
                }
            }
            add_coeff(x, mult);
        }
        std::vector<Term*> flat;
        flat.reserve(order.size());
        std::sort(order.begin(), order.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
        Sort* s1[1] = {rs};
        Sort* s2[2] = {rs, rs};
        for (Term* x : order) {
            BigInt c = coeffs[x];
            if (c.is_zero()) continue;
            if (c == BigInt(1)) {
                flat.push_back(x);
            } else if (c == all1) {
                flat.push_back(th_.term(th_.get_function(smtlib::BVNEG, s1), x));
            } else {
                uint32_t k = 0;
                Term* ct = th_.bitvec_const(c, w);
                if (is_bv_pow2(ct, k) && k >= 1 && k < w) {
                    Term* lo = rewrite_extract(nullptr, x, w - k - 1, 0);
                    Term* z = th_.bitvec_const(BigInt(0), k);
                    Sort* sc[2] = {lo->sort(), z->sort()};
                    flat.push_back(th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z));
                } else {
                    flat.push_back(th_.term(th_.get_function(smtlib::BVMUL, s2), x, ct));
                }
            }
        }
        if (flat.empty()) return th_.bitvec_const(csum, w);
        if (flat.size() == 1 && csum.is_zero()) return flat[0];
        if (flat.size() == 1 && csum == BigInt(1) && flat[0]->is_application() &&
            flat[0]->as_app()->function()->name() == smtlib::BVNOT &&
            flat[0]->as_app()->num_params() == 1) {
            return th_.term(th_.get_function(smtlib::BVNEG, s1), flat[0]->as_app()->param(0));
        }
        if (flat.size() == 2 && csum.is_zero() && is_bv_not_of(flat[0], flat[1])) {
            return th_.bitvec_const(all1, w);
        }
        // (~a) + (a urem b) == ~(a - (a urem b)) == ~((a udiv b) * b) for all a, b (incl. b == 0).
        if (flat.size() == 2 && csum.is_zero()) {
            auto try_not_add_urem = [&](Term* nt, Term* rt) -> Term* {
                if (!nt->is_application() || nt->as_app()->function()->name() != smtlib::BVNOT ||
                    nt->as_app()->num_params() != 1) return nullptr;
                if (!rt->is_application() || rt->as_app()->function()->name() != smtlib::BVUREM ||
                    rt->as_app()->num_params() != 2) return nullptr;
                Term* a_t = nt->as_app()->param(0);
                if (rt->as_app()->param(0) != a_t) return nullptr;
                Term* b_t = rt->as_app()->param(1);
                Term* q_t = th_.term(th_.get_function(smtlib::BVUDIV, s2), a_t, b_t);
                Term* m0 = q_t;
                Term* m1 = b_t;
                if (m0->id() > m1->id()) std::swap(m0, m1);
                Term* prod = th_.term(th_.get_function(smtlib::BVMUL, s2), m0, m1);
                return th_.term(th_.get_function(smtlib::BVNOT, s1), prod);
            };
            if (Term* r = try_not_add_urem(flat[0], flat[1])) return r;
            if (Term* r = try_not_add_urem(flat[1], flat[0])) return r;
        }
        if (csum.is_zero() && flat.size() >= 2) {
            if (Term* merged = try_merge_disjoint_concat(th_, flat, w)) {
                return merged;
            }
        }
        if (w == 1 && flat.size() == 2 && csum.is_zero()) {
            return th_.term(th_.get_function(smtlib::BVXOR, s2), flat[0], flat[1]);
        }
        FunctionSymbol* bf = th_.get_function(smtlib::BVADD, s2);
        Term* acc = flat[0];
        for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
        if (!csum.is_zero()) acc = th_.term(bf, th_.bitvec_const(csum, w), acc);
        return acc;
    }
    if (name == smtlib::BVSUB && ps.size() == 2) {
        if (ps[0]->is_constant() && ps[1]->is_constant()) {
            return th_.bitvec_const(bv_mask(bv_val(ps[0]) - bv_val(ps[1]), w), w);
        }
        if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
        if (is_bv_zero(ps[1])) return ps[0];
        if (is_bv_zero(ps[0])) {
            Sort* s1[1] = {rs};
            return th_.term(th_.get_function(smtlib::BVNEG, s1), ps[1]);
        }
        // a - (a urem b) == (a udiv b) * b for all a, b (incl. b == 0).
        if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::BVUREM &&
            ps[1]->as_app()->num_params() == 2 && ps[1]->as_app()->param(0) == ps[0]) {
            Sort* s2[2] = {rs, rs};
            Term* b_t = ps[1]->as_app()->param(1);
            Term* q_t = th_.term(th_.get_function(smtlib::BVUDIV, s2), ps[0], b_t);
            Term* m0 = q_t;
            Term* m1 = b_t;
            if (m0->id() > m1->id()) std::swap(m0, m1);
            return th_.term(th_.get_function(smtlib::BVMUL, s2), m0, m1);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVMUL) {
        // BV_MUL_BV1: 1-bit bvmul is bvand.
        if (w == 1 && ps.size() == 2) {
            Sort* s2[2] = {rs, rs};
            return th_.term(th_.get_function(smtlib::BVAND, s2), ps[0], ps[1]);
        }
        // BV_MUL_ITE: (bvmul x (ite c 0 e)) -> (ite c 0 (bvmul x e)).
        if (ps.size() == 2) {
            auto try_mul_ite_zero = [&](Term* ite_t, Term* other) -> Term* {
                if (!ite_t->is_application() || ite_t->as_app()->function()->name() != smtlib::ITE ||
                    ite_t->as_app()->num_params() != 3) return nullptr;
                auto* ia = ite_t->as_app();
                Sort* s2[2] = {rs, rs};
                FunctionSymbol* mulf = th_.get_function(smtlib::BVMUL, s2);
                if (is_bv_zero(ia->param(1))) {
                    return th_.mk_ite(ia->param(0), ia->param(1), th_.term(mulf, ia->param(2), other));
                }
                if (is_bv_zero(ia->param(2))) {
                    return th_.mk_ite(ia->param(0), th_.term(mulf, ia->param(1), other), ia->param(2));
                }
                return nullptr;
            };
            if (Term* r = try_mul_ite_zero(ps[0], ps[1])) return r;
            if (Term* r = try_mul_ite_zero(ps[1], ps[0])) return r;
        }
        // BV_MUL_CONST_ADD: (bvmul c (bvadd a d)) -> (bvadd (bvmul c a) (c*d)) when a or d is constant.
        if (ps.size() == 2) {
            auto try_mul_const_add = [&](Term* ct, Term* add_t) -> Term* {
                if (!ct->is_constant() || !add_t->is_application() ||
                    add_t->as_app()->function()->name() != smtlib::BVADD ||
                    add_t->as_app()->num_params() != 2) return nullptr;
                Term* a0 = add_t->as_app()->param(0);
                Term* a1 = add_t->as_app()->param(1);
                if (!a0->is_constant() && !a1->is_constant()) return nullptr;
                BigInt cv = bv_val(ct);
                Term* k_t = a0->is_constant() ? a0 : a1;
                Term* v_t = a0->is_constant() ? a1 : a0;
                Term* c_prod = th_.bitvec_const(bv_mask(cv * bv_val(k_t), w), w);
                Sort* s2[2] = {rs, rs};
                Term* m = th_.term(th_.get_function(smtlib::BVMUL, s2), v_t, ct);
                return th_.term(th_.get_function(smtlib::BVADD, s2), c_prod, m);
            };
            if (Term* r = try_mul_const_add(ps[0], ps[1])) return r;
            if (Term* r = try_mul_const_add(ps[1], ps[0])) return r;
        }
        BigInt cprod(1);
        std::vector<Term*> flat;
        size_t expanded = 0;
        size_t const_hits = 0;
        bool stripped_neg = false;
        constexpr size_t MAX_FLAT = 8;
        for (Term* p : ps) {
            std::vector<Term*> st{p};
            while (!st.empty()) {
                Term* x = st.back(); st.pop_back();
                if (x->is_constant()) {
                    cprod = bv_mask(cprod * bv_val(x), w);
                    ++const_hits;
                    if (cprod.is_zero()) return th_.bitvec_const(BigInt(0), w);
                    continue;
                }
                if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNEG &&
                    x->as_app()->num_params() == 1) {
                    cprod = bv_mask(mod - cprod, w);
                    stripped_neg = true;
                    st.push_back(x->as_app()->param(0));
                    continue;
                }
                if (expanded < MAX_FLAT && x->is_application() && x->as_app()->function()->name() == smtlib::BVMUL) {
                    ++expanded;
                    for (Term* xp : x->as_app()->parameters()) st.push_back(xp);
                    continue;
                }
                flat.push_back(x);
            }
        }
        if (flat.empty()) return th_.bitvec_const(cprod, w);
        if (!stripped_neg && const_hits < 2 && expanded > 0 && ps.size() == 2 &&
            (flat.size() + (cprod == BigInt(1) ? 0 : 1)) > 2) {
            Sort* s2[2] = {rs, rs};
            Term* a0 = ps[0]; Term* a1 = ps[1];
            if (a0->id() > a1->id()) std::swap(a0, a1);
            return th_.term(th_.get_function(smtlib::BVMUL, s2), a0, a1);
        }
        std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
        Sort* s2[2] = {rs, rs};
        FunctionSymbol* bf = th_.get_function(smtlib::BVMUL, s2);
        Term* acc = flat[0];
        for (size_t i = 1; i < flat.size(); ++i) acc = th_.term(bf, acc, flat[i]);
        if (cprod == BigInt(1)) return acc;
        if (cprod == all1) {
            return mk_bvneg(acc);
        }
        // BV_MUL_CONST_SHL: (bvmul c1 (bvshl c2 a)) -> (bvshl (c1*c2) a)
        // Must run before pow2 concat lowering so (bvmul 2^k (bvshl c2 a)) folds directly.
        if (acc->is_application() && acc->as_app()->function()->name() == smtlib::BVSHL &&
            acc->as_app()->num_params() == 2 && acc->as_app()->param(0)->is_constant()) {
            BigInt nc = bv_mask(cprod * bv_val(acc->as_app()->param(0)), w);
            if (nc.is_zero()) return th_.bitvec_const(BigInt(0), w);
            return th_.term(th_.get_function(smtlib::BVSHL, s2),
                            th_.bitvec_const(nc, w), acc->as_app()->param(1));
        }
        // Power-of-2 and negated power-of-2 multiplication -> zero-gate concat(extract, 0)
        Term* ct = th_.bitvec_const(cprod, w);
        uint32_t k = 0;
        if (is_bv_pow2(ct, k) && k >= 1 && k < w) {
            Term* lo = rewrite_extract(nullptr, acc, w - k - 1, 0);
            Term* z = th_.bitvec_const(BigInt(0), k);
            Sort* sc[2] = {lo->sort(), z->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z);
        }
        Term* nct = th_.bitvec_const(bv_mask(mod - cprod, w), w);
        if (is_bv_pow2(nct, k) && k >= 1 && k < w) {
            Term* lo = rewrite_extract(nullptr, acc, w - k - 1, 0);
            Term* z = th_.bitvec_const(BigInt(0), k);
            Sort* sc[2] = {lo->sort(), z->sort()};
            return mk_bvneg(th_.term(th_.get_function(smtlib::CONCAT, sc), lo, z));
        }
        return th_.term(bf, acc, ct);
    }
    if (name == smtlib::BVUDIV && ps.size() == 2) {
        if (is_bv_zero(ps[1])) return th_.bitvec_const(all1, w);
        if (is_bv_one(ps[1])) return ps[0];
        if (ps[0]->is_constant() && ps[1]->is_constant()) {
            return th_.bitvec_const(BigInt::smt_div(bv_val(ps[0]), bv_val(ps[1])), w);
        }
        if (is_bv_zero(ps[0])) {
            Term* z = th_.bitvec_const(BigInt(0), w);
            return th_.mk_ite(th_.mk_eq(ps[1], z), th_.bitvec_const(all1, w), z);
        }
        if (ps[0] == ps[1]) {
            if (w == 1) return th_.bitvec_const(all1, 1);
            Term* z = th_.bitvec_const(BigInt(0), w);
            return th_.mk_ite(th_.mk_eq(ps[0], z), th_.bitvec_const(all1, w),
                              th_.bitvec_const(BigInt(1), w));
        }
        uint32_t k = 0;
        if (is_bv_pow2(ps[1], k) && k >= 1) {
            if (k >= w) return th_.bitvec_const(BigInt(0), w);
            Term* hi = rewrite_extract(nullptr, ps[0], w - 1, k);
            Term* z = th_.bitvec_const(BigInt(0), k);
            Sort* sc[2] = {z->sort(), hi->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), z, hi);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVUREM && ps.size() == 2) {
        if (is_bv_zero(ps[1])) return ps[0];
        if (is_bv_one(ps[1])) return th_.bitvec_const(BigInt(0), w);
        if (ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
        if (is_bv_zero(ps[0])) return th_.bitvec_const(BigInt(0), w);
        if (ps[0]->is_constant() && ps[1]->is_constant()) {
            return th_.bitvec_const(BigInt::smt_mod(bv_val(ps[0]), bv_val(ps[1])), w);
        }
        // (a urem b) urem (a udiv b) == a urem (a udiv b) for all a, b (incl. b == 0, q == 0).
        if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVUREM &&
            ps[0]->as_app()->num_params() == 2 &&
            ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::BVUDIV &&
            ps[1]->as_app()->num_params() == 2 &&
            ps[0]->as_app()->param(0) == ps[1]->as_app()->param(0) &&
            ps[0]->as_app()->param(1) == ps[1]->as_app()->param(1)) {
            return th_.term(fn, ps[0]->as_app()->param(0), ps[1]);
        }
        // (~(a urem b)) urem b == (~a) urem b for all a, b (incl. b == 0).
        if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::BVNOT &&
            ps[0]->as_app()->num_params() == 1) {
            Term* inner = ps[0]->as_app()->param(0);
            if (inner->is_application() && inner->as_app()->function()->name() == smtlib::BVUREM &&
                inner->as_app()->num_params() == 2 && inner->as_app()->param(1) == ps[1]) {
                Sort* s1[1] = {rs};
                return th_.term(fn, th_.term(th_.get_function(smtlib::BVNOT, s1), inner->as_app()->param(0)), ps[1]);
            }
        }
        uint32_t k = 0;
        if (is_bv_pow2(ps[1], k) && k >= 1) {
            if (k >= w) return ps[0];
            Term* lo = rewrite_extract(nullptr, ps[0], k - 1, 0);
            Term* z = th_.bitvec_const(BigInt(0), w - k);
            Sort* sc[2] = {z->sort(), lo->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), z, lo);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVSDIV && ps.size() == 2) {
        if (is_bv_one(ps[1])) return ps[0];
        if (is_bv_all1(ps[1])) {
            Sort* s1[1] = {rs};
            return th_.term(th_.get_function(smtlib::BVNEG, s1), ps[0]);
        }
        if (ps[0]->is_constant() && ps[1]->is_constant()) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= cached_pow2(w - 1), sb = b >= cached_pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? all1 : BigInt::smt_div(aa, ab);
            return th_.bitvec_const(bv_mask(sa == sb ? u : (mod - u), w), w);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVSREM && ps.size() == 2) {
        if (is_bv_zero(ps[1])) return ps[0];
        if (is_bv_one(ps[1]) || is_bv_all1(ps[1]) || ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
        if (ps[0]->is_constant() && ps[1]->is_constant()) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= cached_pow2(w - 1), sb = b >= cached_pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            return th_.bitvec_const(bv_mask(sa ? (mod - u) : u, w), w);
        }
        return th_.term(fn, ps[0], ps[1]);
    }
    if (name == smtlib::BVSMOD && ps.size() == 2) {
        if (is_bv_zero(ps[1])) return ps[0];
        if (is_bv_one(ps[1]) || ps[0] == ps[1]) return th_.bitvec_const(BigInt(0), w);
        uint32_t k = 0;
        if (is_bv_pow2(ps[1], k) && k >= 1 && k + 1 < w) {
            // For strictly positive 2^k (k <= w - 2), bvsmod(x, 2^k) == x mod 2^k for all x.
            Term* lo = rewrite_extract(nullptr, ps[0], k - 1, 0);
            Term* z = th_.bitvec_const(BigInt(0), w - k);
            Sort* sc[2] = {z->sort(), lo->sort()};
            return th_.term(th_.get_function(smtlib::CONCAT, sc), z, lo);
        }
        if (ps[0]->is_constant() && ps[1]->is_constant()) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= cached_pow2(w - 1), sb = b >= cached_pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            if (u.is_zero()) return th_.bitvec_const(BigInt(0), w);
            if (!sa && !sb) return th_.bitvec_const(bv_mask(u, w), w);
            if (sa && !sb) return th_.bitvec_const(bv_mask((mod - u) + b, w), w);
            if (!sa && sb) return th_.bitvec_const(bv_mask(u + b, w), w);
            return th_.bitvec_const(bv_mask(mod - u, w), w);
        }
        return th_.term(fn, ps[0], ps[1]);
    }

    return nullptr;
}

Term* BvRewriter::rewrite_app_bv_cmp(
    ApplicationTerm* app,
    std::vector<Term*>& ps) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    // ----- BV comparisons -----
    if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
         name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE) &&
        ps.size() == 2) {
        Term* a = ps[0]; Term* b = ps[1];
        if (a == b) {
            bool eq_true = (name == smtlib::BVULE || name == smtlib::BVUGE ||
                            name == smtlib::BVSLE || name == smtlib::BVSGE);
            return eq_true ? th_.true_term() : th_.false_term();
        }
        if (name == smtlib::BVULT && is_bv_zero(b)) return th_.false_term();
        if (name == smtlib::BVULE && (is_bv_zero(a) || is_bv_all1(b))) return th_.true_term();
        if (name == smtlib::BVUGT && is_bv_zero(a)) return th_.false_term();
        if (name == smtlib::BVUGE && (is_bv_all1(a) || is_bv_zero(b))) return th_.true_term();
        if (name == smtlib::BVSLT || name == smtlib::BVSLE ||
            name == smtlib::BVSGT || name == smtlib::BVSGE) {
            uint32_t pw = a->sort()->bitvec_width();
            auto is_min_s = [&](const Term* t) {
                return t->is_constant() &&
                       t->as_const()->rational().numerator() == cached_pow2(pw - 1);
            };
            auto is_max_s = [&](const Term* t) {
                return t->is_constant() &&
                       t->as_const()->rational().numerator() == cached_pow2(pw - 1) - BigInt(1);
            };
            if (name == smtlib::BVSLT && (is_min_s(b) || is_max_s(a))) return th_.false_term();
            if (name == smtlib::BVSLE && (is_min_s(a) || is_max_s(b))) return th_.true_term();
            if (name == smtlib::BVSGT && (is_min_s(a) || is_max_s(b))) return th_.false_term();
            if (name == smtlib::BVSGE && (is_min_s(b) || is_max_s(a))) return th_.true_term();
        }
        if (a->is_constant() && b->is_constant()) {
            uint32_t pw = a->sort()->bitvec_width();
            BigInt va = a->as_const()->rational().numerator();
            BigInt vb = b->as_const()->rational().numerator();
            bool r = false;
            if (name == smtlib::BVULT) r = va < vb;
            else if (name == smtlib::BVULE) r = va <= vb;
            else if (name == smtlib::BVUGT) r = va > vb;
            else if (name == smtlib::BVUGE) r = va >= vb;
            else {
                BigInt sa = bv_signed(va, pw), sb = bv_signed(vb, pw);
                if (name == smtlib::BVSLT) r = sa < sb;
                else if (name == smtlib::BVSLE) r = sa <= sb;
                else if (name == smtlib::BVSGT) r = sa > sb;
                else r = sa >= sb;
            }
            return r ? th_.true_term() : th_.false_term();
        }
        // Conservative unsigned interval folding + leading-zero narrowing + wrap-around identities.
        {
            uint32_t pw = a->sort()->bitvec_width();
            if (name == smtlib::BVULT || name == smtlib::BVULE ||
                name == smtlib::BVUGT || name == smtlib::BVUGE) {
                BigInt al, ah, bl, bh;
                int budget_a = 64, budget_b = 64;
                bv_unsigned_interval(a, pw, al, ah, 0, budget_a);
                bv_unsigned_interval(b, pw, bl, bh, 0, budget_b);
                if (name == smtlib::BVULT) {
                    if (ah < bl) return th_.true_term();
                    if (al >= bh) return th_.false_term();
                } else if (name == smtlib::BVULE) {
                    if (ah <= bl) return th_.true_term();
                    if (al > bh) return th_.false_term();
                } else if (name == smtlib::BVUGT) {
                    if (al > bh) return th_.true_term();
                    if (ah <= bl) return th_.false_term();
                } else {
                    if (al >= bh) return th_.true_term();
                    if (ah < bl) return th_.false_term();
                }
                auto try_strip_cmp_const = [&](Term* x, Term* c_t, std::string_view cmp_op) -> Term* {
                    if (!c_t->is_constant()) return nullptr;
                    uint32_t iw = 0;
                    Term* inner = strip_leading_zero_ext(x, iw);
                    if (!inner || iw == 0 || iw >= pw) return nullptr;
                    BigInt vc = bv_mask(c_t->as_const()->rational().numerator(), pw);
                    if (vc >= cached_pow2(iw)) {
                        bool is_lt_or_le = (cmp_op == smtlib::BVULT || cmp_op == smtlib::BVULE);
                        return is_lt_or_le ? th_.true_term() : th_.false_term();
                    }
                    Sort* s2[2] = {inner->sort(), inner->sort()};
                    return th_.term(th_.get_function(cmp_op, s2), inner, th_.bitvec_const(vc, iw));
                };
                if (Term* r = try_strip_cmp_const(a, b, name)) return r;
                std::string_view flipped = (name == smtlib::BVULT) ? smtlib::BVUGT :
                                           (name == smtlib::BVULE) ? smtlib::BVUGE :
                                           (name == smtlib::BVUGT) ? smtlib::BVULT : smtlib::BVULE;
                if (Term* r = try_strip_cmp_const(b, a, flipped)) return r;
                auto try_add_self_cmp = [&](Term* x, Term* add_t, bool x_on_lhs) -> Term* {
                    if (!add_t->is_application() || add_t->as_app()->function()->name() != smtlib::BVADD ||
                        add_t->as_app()->num_params() != 2) return nullptr;
                    auto* aa = add_t->as_app();
                    Term* c_t = nullptr;
                    if (aa->param(0) == x && aa->param(1)->is_constant()) c_t = aa->param(1);
                    else if (aa->param(1) == x && aa->param(0)->is_constant()) c_t = aa->param(0);
                    else return nullptr;
                    BigInt cv = bv_mask(c_t->as_const()->rational().numerator(), pw);
                    if (cv.is_zero()) return nullptr;
                    BigInt thresh = cached_pow2(pw) - cv;
                    Sort* s2[2] = {x->sort(), x->sort()};
                    bool lt_side = (x_on_lhs && (name == smtlib::BVULT || name == smtlib::BVULE)) ||
                                   (!x_on_lhs && (name == smtlib::BVUGT || name == smtlib::BVUGE));
                    return th_.term(th_.get_function(lt_side ? smtlib::BVULT : smtlib::BVUGE, s2),
                                    x, th_.bitvec_const(thresh, pw));
                };
                if (Term* r = try_add_self_cmp(a, b, true)) return r;
                if (Term* r = try_add_self_cmp(b, a, false)) return r;
            }
        }
        // Bitwuzla BV_ULT_CONCAT / BV_SLT_CONCAT / ZERO_EXTEND / SIGN_EXTEND prefix/suffix stripping!
        if (a->is_application() && b->is_application()) {
            auto* aa = a->as_app();
            auto* ba = b->as_app();
            std::string_view an = aa->function()->name();
            std::string_view bn = ba->function()->name();
            if (an == smtlib::CONCAT && bn == smtlib::CONCAT &&
                aa->num_params() == 2 && ba->num_params() == 2 &&
                aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                if (aa->param(0) == ba->param(0)) {
                    // Same high prefix (sign bit matches too!): always reduces to unsigned compare on low bits!
                    std::string_view ucmp = name;
                    if (name == smtlib::BVSLT) ucmp = smtlib::BVULT;
                    else if (name == smtlib::BVSLE) ucmp = smtlib::BVULE;
                    else if (name == smtlib::BVSGT) ucmp = smtlib::BVUGT;
                    else if (name == smtlib::BVSGE) ucmp = smtlib::BVUGE;
                    Sort* s2[2] = {aa->param(1)->sort(), ba->param(1)->sort()};
                    return th_.term(th_.get_function(ucmp, s2), aa->param(1), ba->param(1));
                }
                if (aa->param(1) == ba->param(1)) {
                    Sort* s2[2] = {aa->param(0)->sort(), ba->param(0)->sort()};
                    return th_.term(th_.get_function(name, s2), aa->param(0), ba->param(0));
                }
                if (aa->param(0)->is_constant() && ba->param(0)->is_constant()) {
                    BigInt va = aa->param(0)->as_const()->rational().numerator();
                    BigInt vb = ba->param(0)->as_const()->rational().numerator();
                    uint32_t hw = aa->param(0)->sort()->bitvec_width();
                    if (name == smtlib::BVULT || name == smtlib::BVULE) return (va < vb) ? th_.true_term() : th_.false_term();
                    if (name == smtlib::BVUGT || name == smtlib::BVUGE) return (va > vb) ? th_.true_term() : th_.false_term();
                    BigInt sa = bv_signed(va, hw), sb = bv_signed(vb, hw);
                    if (name == smtlib::BVSLT || name == smtlib::BVSLE) return (sa < sb) ? th_.true_term() : th_.false_term();
                    if (name == smtlib::BVSGT || name == smtlib::BVSGE) return (sa > sb) ? th_.true_term() : th_.false_term();
                }
            }
            if (an == smtlib::ZERO_EXTEND && bn == smtlib::ZERO_EXTEND &&
                aa->num_params() == 1 && ba->num_params() == 1 &&
                aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                std::string_view ucmp = name;
                if (name == smtlib::BVSLT) ucmp = smtlib::BVULT;
                else if (name == smtlib::BVSLE) ucmp = smtlib::BVULE;
                else if (name == smtlib::BVSGT) ucmp = smtlib::BVUGT;
                else if (name == smtlib::BVSGE) ucmp = smtlib::BVUGE;
                Sort* s2[2] = {aa->param(0)->sort(), ba->param(0)->sort()};
                return th_.term(th_.get_function(ucmp, s2), aa->param(0), ba->param(0));
            }
            if (an == smtlib::SIGN_EXTEND && bn == smtlib::SIGN_EXTEND &&
                aa->num_params() == 1 && ba->num_params() == 1 &&
                aa->param(0)->sort()->bitvec_width() == ba->param(0)->sort()->bitvec_width()) {
                Sort* s2[2] = {aa->param(0)->sort(), ba->param(0)->sort()};
                return th_.term(th_.get_function(name, s2), aa->param(0), ba->param(0));
            }
        }
        // Unsigned division Galois-connection canonicalizations (sound for ALL a, b, c incl. 0):
        //   (bvudiv a b) < c  <==>  (bvudiv a c) < b
        //   (bvudiv a b) >= c <==>  b <= (bvudiv a c)
        //   a < ~(bvudiv a b) <==>  (bvudiv a b) < ~a  <==>  (bvudiv a ~a) < b
        {
            Sort* s2[2] = {a->sort(), a->sort()};
            auto is_udiv2 = [](Term* t) noexcept {
                return t->is_application() && t->as_app()->function()->name() == smtlib::BVUDIV &&
                       t->as_app()->num_params() == 2;
            };
            auto mk_udiv_lt_canon = [&](Term* num, Term* den, Term* rhs) -> Term* {
                if (rhs->id() < den->id()) {
                    Term* swapped = th_.term(th_.get_function(smtlib::BVUDIV, s2), num, rhs);
                    return th_.term(th_.get_function(smtlib::BVULT, s2), swapped, den);
                }
                return th_.term(th_.get_function(smtlib::BVULT, s2),
                                th_.term(th_.get_function(smtlib::BVUDIV, s2), num, den), rhs);
            };
            auto mk_udiv_le_canon = [&](Term* b_t, Term* num, Term* c_t) -> Term* {
                if (b_t->id() < c_t->id()) {
                    Term* swapped = th_.term(th_.get_function(smtlib::BVUDIV, s2), num, b_t);
                    return th_.term(th_.get_function(smtlib::BVULE, s2), c_t, swapped);
                }
                return th_.term(th_.get_function(smtlib::BVULE, s2),
                                b_t, th_.term(th_.get_function(smtlib::BVUDIV, s2), num, c_t));
            };
            if (name == smtlib::BVULT) {
                if (b->is_application() && b->as_app()->function()->name() == smtlib::BVNOT &&
                    b->as_app()->num_params() == 1 && is_udiv2(b->as_app()->param(0)) &&
                    b->as_app()->param(0)->as_app()->param(0) == a) {
                    Sort* s1[1] = {a->sort()};
                    Term* nota = th_.term(th_.get_function(smtlib::BVNOT, s1), a);
                    return mk_udiv_lt_canon(a, b->as_app()->param(0)->as_app()->param(1), nota);
                }
                if (is_udiv2(a) && b->id() < a->as_app()->param(1)->id()) {
                    return mk_udiv_lt_canon(a->as_app()->param(0), a->as_app()->param(1), b);
                }
            } else if (name == smtlib::BVUGT) {
                if (a->is_application() && a->as_app()->function()->name() == smtlib::BVNOT &&
                    a->as_app()->num_params() == 1 && is_udiv2(a->as_app()->param(0)) &&
                    a->as_app()->param(0)->as_app()->param(0) == b) {
                    Sort* s1[1] = {a->sort()};
                    Term* notb = th_.term(th_.get_function(smtlib::BVNOT, s1), b);
                    return mk_udiv_lt_canon(b, a->as_app()->param(0)->as_app()->param(1), notb);
                }
                if (is_udiv2(b)) {
                    return mk_udiv_lt_canon(b->as_app()->param(0), b->as_app()->param(1), a);
                }
            } else if (name == smtlib::BVUGE && is_udiv2(a)) {
                return mk_udiv_le_canon(a->as_app()->param(1), a->as_app()->param(0), b);
            } else if (name == smtlib::BVULE && is_udiv2(b) && a->id() < b->as_app()->param(1)->id()) {
                return mk_udiv_le_canon(a, b->as_app()->param(0), b->as_app()->param(1));
            }
        }
        // BV_SLT_BV_UDIV1: (bvslt 0 (bvudiv c t)) with msb(c) == 0 -> (and (bvule t c) (bvult 0 t))
        if (name == smtlib::BVSLT && is_bv_zero(a) && b->is_application() &&
            b->as_app()->function()->name() == smtlib::BVUDIV && b->as_app()->num_params() == 2 &&
            b->as_app()->param(0)->is_constant()) {
            uint32_t pw = a->sort()->bitvec_width();
            BigInt cval = b->as_app()->param(0)->as_const()->rational().numerator();
            if (cval < cached_pow2(pw - 1)) {
                if (cval.is_zero()) return th_.false_term();
                Term* ct = b->as_app()->param(0);
                Term* tt = b->as_app()->param(1);
                Sort* s2[2] = {a->sort(), a->sort()};
                return th_.mk_and(th_.term(th_.get_function(smtlib::BVULE, s2), tt, ct),
                                  th_.term(th_.get_function(smtlib::BVULT, s2), a, tt));
            }
        }
        // BV_ULT_ITE / BV_SLT_ITE: lift shared-condition ITE when one branch matches.
        if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
             name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE)) {
            auto peel_inv_ite_c = [](Term* x, bool& inv, ApplicationTerm*& ite_a) -> bool {
                inv = false;
                Term* cur = x;
                if (cur->is_application() && cur->as_app()->function()->name() == smtlib::BVNOT &&
                    cur->as_app()->num_params() == 1) {
                    inv = true;
                    cur = cur->as_app()->param(0);
                }
                if (cur->is_application() && cur->as_app()->function()->name() == smtlib::ITE &&
                    cur->as_app()->num_params() == 3) {
                    ite_a = cur->as_app();
                    return true;
                }
                return false;
            };
            bool ia0 = false, ia1 = false;
            ApplicationTerm *it0 = nullptr, *it1 = nullptr;
            if (peel_inv_ite_c(a, ia0, it0) && peel_inv_ite_c(b, ia1, it1) &&
                ia0 == ia1 && it0->param(0) == it1->param(0) &&
                (it0->param(1) == it1->param(1) || it0->param(2) == it1->param(2))) {
                Sort* s1[1] = {a->sort()};
                FunctionSymbol* notf = th_.get_function(smtlib::BVNOT, s1);
                auto opt_inv = [&](Term* x) { return ia0 ? th_.term(notf, x) : x; };
                Term* ct = th_.term(fn, opt_inv(it0->param(1)), opt_inv(it1->param(1)));
                Term* ce = th_.term(fn, opt_inv(it0->param(2)), opt_inv(it1->param(2)));
                return (ct == ce) ? ct : th_.mk_ite(it0->param(0), ct, ce);
            }
        }
        // Canonicalize > / >= to < / <= so matching conditions share a single Term*.
        if (name == smtlib::BVUGT || name == smtlib::BVUGE || name == smtlib::BVSGT || name == smtlib::BVSGE) {
            std::string_view canon = (name == smtlib::BVUGT) ? smtlib::BVULT :
                                     (name == smtlib::BVUGE) ? smtlib::BVULE :
                                     (name == smtlib::BVSGT) ? smtlib::BVSLT : smtlib::BVSLE;
            Sort* s2[2] = {b->sort(), a->sort()};
            return th_.term(th_.get_function(canon, s2), b, a);
        }
        return th_.term(fn, a, b);
    }

    // ----- SMT-LIB 2.6 overflow predicates (identities & constant folding) -----
    if (name == smtlib::BVNEGO && ps.size() == 1 && ps[0]->is_constant()) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        return (ps[0]->as_const()->rational().numerator() == cached_pow2(pw - 1)) ? th_.true_term() : th_.false_term();
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO) && ps.size() == 2 &&
        (is_bv_zero(ps[0]) || is_bv_zero(ps[1]))) {
        return th_.false_term();
    }
    if ((name == smtlib::BVUSUBO || name == smtlib::BVSSUBO) && ps.size() == 2 &&
        (is_bv_zero(ps[1]) || ps[0] == ps[1])) {
        return th_.false_term();
    }
    if (name == smtlib::BVUMULO && ps.size() == 2 &&
        (is_bv_zero(ps[0]) || is_bv_zero(ps[1]) || is_bv_one(ps[0]) || is_bv_one(ps[1]))) {
        return th_.false_term();
    }
    if (name == smtlib::BVSMULO && ps.size() == 2) {
        if (is_bv_zero(ps[0]) || is_bv_zero(ps[1])) return th_.false_term();
        // On 1-bit signed BV, #b1 represents -1, and (-1)*(-1) = +1 overflows [-1, 0].
        uint32_t pw = ps[0]->sort()->bitvec_width();
        if (pw >= 2 && (is_bv_one(ps[0]) || is_bv_one(ps[1]))) return th_.false_term();
    }
    if (name == smtlib::BVSDIVO && ps.size() == 2 && is_bv_zero(ps[1])) {
        return th_.false_term();
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO || name == smtlib::BVUSUBO ||
         name == smtlib::BVSSUBO || name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
         name == smtlib::BVSDIVO) && ps.size() == 2 && ps[0]->is_constant() && ps[1]->is_constant()) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        const BigInt& mod = cached_pow2(pw);
        const BigInt& max_s = cached_all1(pw - 1);
        BigInt min_s = -cached_pow2(pw - 1);
        BigInt va = ps[0]->as_const()->rational().numerator();
        BigInt vb = ps[1]->as_const()->rational().numerator();
        BigInt sa = bv_signed(va, pw), sb = bv_signed(vb, pw);
        bool r = false;
        if (name == smtlib::BVUADDO) r = (va + vb) >= mod;
        else if (name == smtlib::BVSADDO) { BigInt s = sa + sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUSUBO) r = va < vb;
        else if (name == smtlib::BVSSUBO) { BigInt s = sa - sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUMULO) r = (va * vb) >= mod;
        else if (name == smtlib::BVSMULO) { BigInt p = sa * sb; r = p > max_s || p < min_s; }
        else r = (va == cached_pow2(pw - 1) && vb == cached_all1(pw));
        return r ? th_.true_term() : th_.false_term();
    }

    return nullptr;
}

} // namespace helix::bv
