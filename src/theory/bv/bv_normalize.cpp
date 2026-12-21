#include "theory/bv/bv_normalize.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bitblaster.hpp"
#include "theory/bv/bv_rewriter.hpp"

#include <algorithm>
#include <cstdint>
#include <functional>
#include <map>
#include <unordered_map>
#include <vector>

namespace helix::bv {

namespace {

BigInt bv_mask_n(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return r;
}

BigInt bv_pow2_n(uint32_t w) {
    return BigInt::pow2(w);
}

bool is_bv_add_like(Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    auto* a = t->as_app();
    std::string_view fn = a->function()->name();
    return fn == smtlib::BVADD || fn == smtlib::BVSUB || fn == smtlib::BVNEG ||
           (fn == smtlib::BVMUL && a->num_params() == 2 &&
            (a->param(0)->is_constant() || a->param(1)->is_constant()));
}

// Topological max-id linear occurrence collector over Z / 2^w Z.
// Stops expanding once `expanded >= max_exp` (but still cancels exact matching terms!).
void collect_linear_terms(Term* root,
                          uint32_t w,
                          std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& out_terms,
                          BigInt& out_const,
                          size_t max_exp) {
    BigInt mod = bv_pow2_n(w);
    std::map<uint32_t, std::pair<Term*, BigInt>, std::greater<uint32_t>> work;
    auto add_work = [&](Term* t, const BigInt& c) {
        BigInt cm = bv_mask_n(c, w);
        if (cm.is_zero()) return;
        if (t->is_constant()) {
            out_const = bv_mask_n(out_const + cm * t->as_const()->rational().numerator(), w);
            return;
        }
        auto it = work.find(t->id());
        if (it == work.end()) {
            work.emplace(t->id(), std::make_pair(t, cm));
        } else {
            BigInt s = bv_mask_n(it->second.second + cm, w);
            if (s.is_zero()) work.erase(it);
            else it->second.second = std::move(s);
        }
    };
    add_work(root, BigInt(1));
    size_t expanded = 0;
    while (!work.empty()) {
        auto it = work.begin();
        Term* x = it->second.first;
        BigInt mult = std::move(it->second.second);
        work.erase(it);
        if (expanded < max_exp && x->is_application()) {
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
                    add_work(xa->param(0), mult * xa->param(1)->as_const()->rational().numerator());
                    continue;
                }
                if (xa->param(0)->is_constant()) {
                    ++expanded;
                    add_work(xa->param(1), mult * xa->param(0)->as_const()->rational().numerator());
                    continue;
                }
            }
        }
        auto oit = out_terms.find(x);
        if (oit == out_terms.end()) {
            out_terms.emplace(x, std::move(mult));
        } else {
            BigInt s = bv_mask_n(oit->second + mult, w);
            if (s.is_zero()) out_terms.erase(oit);
            else oit->second = std::move(s);
        }
    }
}

Term* mk_scaled(Theory& th, Sort* s, uint32_t w, Term* t, const BigInt& c) {
    BigInt all1 = bv_pow2_n(w) - BigInt(1);
    if (c == BigInt(1)) return t;
    if (c == all1) {
        Sort* s1[1] = {s};
        return th.term(th.get_function(smtlib::BVNEG, s1), t);
    }
    Sort* s2[2] = {s, s};
    return th.term(th.get_function(smtlib::BVMUL, s2), t, th.bitvec_const(c, w));
}

Term* build_sum(Theory& th, Sort* s, uint32_t w, const std::vector<Term*>& terms, const BigInt& c) {
    std::vector<Term*> all = terms;
    if (!c.is_zero()) all.push_back(th.bitvec_const(c, w));
    if (all.empty()) return th.bitvec_const(BigInt(0), w);
    std::sort(all.begin(), all.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
    Sort* s2[2] = {s, s};
    FunctionSymbol* addf = th.get_function(smtlib::BVADD, s2);
    Term* acc = all[0];
    for (size_t i = 1; i < all.size(); ++i) acc = th.term(addf, acc, all[i]);
    return acc;
}

// Local bounded AIG node counter for scoring candidate BV normalizations (AigScore).
// Returns SIZE_MAX if the term exceeds the node budget or contains unsupported ops.
size_t compute_aig_score(Term* root, uint32_t budget) {
    AigMgr mgr;
    BitBlaster bb(mgr);
    std::unordered_map<Term*, Bits, TermPtrHash, TermPtrEq> cache;
    std::function<bool(Term*, Bits&)> enc = [&](Term* t, Bits& out) -> bool {
        if (mgr.num_nodes() > budget) return false;
        if (auto it = cache.find(t); it != cache.end()) {
            out = it->second;
            return true;
        }
        Sort* rs = t->sort()->real_sort();
        if (!rs->is_bitvec_sort()) return false;
        uint32_t w = rs->bitvec_width();
        if (w == 0 || w > 128) return false;
        if (t->is_constant()) {
            out = bb.bv_const(t->as_const()->rational().numerator(), w);
        } else if (t->is_application()) {
            auto* a = t->as_app();
            std::string_view fn = a->function()->name();
            size_t n = a->num_params();
            if (fn == smtlib::BVADD && n >= 2) {
                if (!enc(a->param(0), out)) return false;
                for (size_t i = 1; i < n; ++i) {
                    Bits rhs;
                    if (!enc(a->param(i), rhs)) return false;
                    out = bb.bv_add(out, rhs);
                    if (mgr.num_nodes() > budget) return false;
                }
            } else if (fn == smtlib::BVSUB && n == 2) {
                Bits l, r;
                if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                out = bb.bv_sub(l, r);
            } else if (fn == smtlib::BVNEG && n == 1) {
                Bits l;
                if (!enc(a->param(0), l)) return false;
                out = bb.bv_neg(l);
            } else if (fn == smtlib::BVMUL && n >= 2) {
                if (!enc(a->param(0), out)) return false;
                for (size_t i = 1; i < n; ++i) {
                    Bits rhs;
                    if (!enc(a->param(i), rhs)) return false;
                    out = bb.bv_mul(out, rhs);
                    if (mgr.num_nodes() > budget) return false;
                }
            } else {
                // Treat other subterms as fresh symbolic inputs so common subterms stay shared!
                out = bb.bv_var(w);
            }
        } else {
            out = bb.bv_var(w);
        }
        if (mgr.num_nodes() > budget) return false;
        cache.emplace(t, out);
        return true;
    };
    Bits dummy;
    if (!enc(root, dummy)) return static_cast<size_t>(-1);
    return mgr.num_nodes();
}

} // namespace

Term* BvNormalize::normalize_bv_eq(Theory& th, Term* eq) {
    if (!eq || !eq->is_application()) return eq;
    auto* app = eq->as_app();
    if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) return eq;
    Term* lhs = app->param(0);
    Term* rhs = app->param(1);
    Sort* rs = lhs->sort()->real_sort();
    if (!rs->is_bitvec_sort()) return eq;
    uint32_t w = rs->bitvec_width();
    if (w == 0) return eq;
    if (!is_bv_add_like(lhs) && !is_bv_add_like(rhs)) return eq;

    // Collect lhs - rhs mod 2^w
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> lt, rt;
    BigInt lc(0), rc(0);
    collect_linear_terms(lhs, w, lt, lc, 64);
    collect_linear_terms(rhs, w, rt, rc, 64);

    BigInt mod = bv_pow2_n(w);
    BigInt half = bv_pow2_n(w - 1);
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> diff;
    for (const auto& [t, c] : lt) diff[t] = bv_mask_n(diff[t] + c, w);
    for (const auto& [t, c] : rt) diff[t] = bv_mask_n(diff[t] + (mod - c), w);
    BigInt dc = bv_mask_n(lc + (mod - rc), w);

    // Count non-zero entries and check if anything cancelled or moved neg across `=`.
    size_t orig_count = lt.size() + rt.size() + (!lc.is_zero() ? 1 : 0) + (!rc.is_zero() ? 1 : 0);
    std::vector<std::pair<Term*, BigInt>> pos_terms, neg_terms;
    for (const auto& [t, c] : diff) {
        if (c.is_zero()) continue;
        // Treat coeff > 2^(w-1) (or == 2^w - 1) as negative to move cleanly to the other side.
        if (c >= half && w >= 2) {
            neg_terms.emplace_back(t, bv_mask_n(mod - c, w));
        } else {
            pos_terms.emplace_back(t, c);
        }
    }
    if (pos_terms.empty() && neg_terms.empty()) {
        return dc.is_zero() ? th.true_term() : th.false_term();
    }

    auto has_neg_coeff = [&](const std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& m) {
        for (const auto& [t, c] : m) {
            if (!c.is_zero() && c >= half && w >= 2) return true;
        }
        return false;
    };
    bool orig_has_neg = has_neg_coeff(lt) || has_neg_coeff(rt);
    size_t new_count = pos_terms.size() + neg_terms.size() + (!dc.is_zero() ? 1 : 0);

    // Accept only when terms strictly cancel OR (on small equalities) negative terms move cleanly across `=`.
    if (new_count >= orig_count && !(orig_has_neg && orig_count <= 8)) {
        return eq;
    }

    BigInt l_const(0), r_const(0);
    if (!dc.is_zero()) {
        if (pos_terms.empty()) {
            l_const = dc;
        } else if (neg_terms.empty()) {
            r_const = bv_mask_n(mod - dc, w);
        } else if (dc >= half && w >= 2) {
            r_const = bv_mask_n(mod - dc, w);
        } else {
            l_const = dc;
        }
    }
    std::vector<Term*> l_vec, r_vec;
    l_vec.reserve(pos_terms.size());
    r_vec.reserve(neg_terms.size());
    for (const auto& [t, c] : pos_terms) l_vec.push_back(mk_scaled(th, rs, w, t, c));
    for (const auto& [t, c] : neg_terms) r_vec.push_back(mk_scaled(th, rs, w, t, c));

    Term* nl = build_sum(th, rs, w, l_vec, l_const);
    Term* nr = build_sum(th, rs, w, r_vec, r_const);
    if (nl == nr) return th.true_term();
    if (nl->is_constant() && nr->is_constant()) return th.false_term();
    if (nl->id() > nr->id()) std::swap(nl, nr);
    Term* res = th.mk_eq(nl, nr);
    if (res == eq) return eq;

    // Require strictly fewer terms/negations or strictly fewer original occurrences.
    if (new_count < orig_count) return res;
    if (orig_has_neg && !neg_terms.empty() && new_count <= orig_count) return res;
    if (orig_has_neg && neg_terms.empty() && pos_terms.size() == 1 && l_const.is_zero()) return res;
    return eq;
}

Term* BvNormalize::factor_bv_add(Theory& th, Term* add_term) {
    if (!add_term || !add_term->is_application()) return add_term;
    auto* app = add_term->as_app();
    if (app->function()->name() != smtlib::BVADD || app->num_params() < 2) return add_term;
    Sort* rs = add_term->sort()->real_sort();
    if (!rs->is_bitvec_sort()) return add_term;
    uint32_t w = rs->bitvec_width();
    if (w < 2) return add_term;

    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> terms;
    BigInt csum(0);
    collect_linear_terms(add_term, w, terms, csum, 32);
    if (terms.size() < 2) {
        if (terms.empty()) return th.bitvec_const(csum, w);
        return add_term;
    }

    // Collect non-constant multiplicative factors across all summands.
    // Note: treat a bare summand `x` as having factor `x` with cofactor `1`.
    struct FactorUse {
        Term* summand;
        BigInt coeff;
        Term* cofactor; // nullptr means 1
    };
    std::unordered_map<Term*, std::vector<FactorUse>, TermPtrHash, TermPtrEq> uses;
    for (const auto& [t, c] : terms) {
        if (c.is_zero()) continue;
        if (t->is_application() && t->as_app()->function()->name() == smtlib::BVMUL &&
            t->as_app()->num_params() == 2) {
            Term* p0 = t->as_app()->param(0);
            Term* p1 = t->as_app()->param(1);
            if (!p0->is_constant() && !p1->is_constant()) {
                uses[p0].push_back({t, c, p1});
                if (p1 != p0) uses[p1].push_back({t, c, p0});
                continue;
            }
        }
        uses[t].push_back({t, c, nullptr});
    }

    Term* best_factor = nullptr;
    size_t best_gain = 0;
    for (const auto& [fac, ulist] : uses) {
        if (ulist.size() < 2) continue;
        // Count how many actual non-constant BVMUL occurrences we save.
        size_t mul_hits = 0;
        for (const auto& u : ulist) {
            if (u.cofactor != nullptr) ++mul_hits;
        }
        if (mul_hits == 0) continue;
        size_t gain = ulist.size() - 1;
        if (gain > best_gain || (gain == best_gain && best_factor && fac->id() < best_factor->id())) {
            best_gain = gain;
            best_factor = fac;
        }
    }
    if (!best_factor) return add_term;

    const auto& chosen = uses[best_factor];
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> used_summands;
    std::vector<Term*> cofac_terms;
    BigInt cofac_const(0);
    for (const auto& u : chosen) {
        used_summands[u.summand] = true;
        if (u.cofactor == nullptr) {
            cofac_const = bv_mask_n(cofac_const + u.coeff, w);
        } else {
            cofac_terms.push_back(mk_scaled(th, rs, w, u.cofactor, u.coeff));
        }
    }
    Term* inner = build_sum(th, rs, w, cofac_terms, cofac_const);
    Sort* s2[2] = {rs, rs};
    Term* factored = th.term(th.get_function(smtlib::BVMUL, s2), best_factor, inner);
    std::vector<Term*> rem;
    rem.push_back(factored);
    for (const auto& [t, c] : terms) {
        if (used_summands.count(t) || c.is_zero()) continue;
        rem.push_back(mk_scaled(th, rs, w, t, c));
    }
    Term* cand = build_sum(th, rs, w, rem, csum);
    if (cand == add_term) return add_term;

    // Gate factoring with bounded local AigScore (accept strictly smaller AIGs).
    constexpr uint32_t kAigBudget = 4096;
    size_t old_score = compute_aig_score(add_term, kAigBudget);
    size_t new_score = compute_aig_score(cand, kAigBudget);
    if (old_score != static_cast<size_t>(-1) && new_score != static_cast<size_t>(-1) &&
        new_score < old_score) {
        return cand;
    }
    return add_term;
}

bool BvNormalize::normalize_assertions(Theory& th,
                                       BvRewriter& rewriter,
                                       std::vector<Term*>& assertions,
                                       const std::vector<bool>& skip_assert,
                                       TerminationRequest* term_req) {
    if (assertions.empty()) return false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    uint64_t steps = 0;
    bool any_changed = false;

    auto rewrite_dag = [&](Term* root) -> Term* {
        struct Frame {
            Term* t;
            bool post;
        };
        std::vector<Frame> st{{root, false}};
        std::vector<Term*> rstack;
        while (!st.empty()) {
            if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
                throw BvTimeout{};
            }
            Frame fr = st.back();
            st.pop_back();
            Term* t = fr.t;
            while (t && t->is_annotated()) t = t->as_annot()->subterm();
            if (!fr.post) {
                if (!t || !t->is_application()) {
                    rstack.push_back(t);
                    continue;
                }
                if (auto it = memo.find(t); it != memo.end()) {
                    rstack.push_back(it->second);
                    continue;
                }
                auto* app = t->as_app();
                size_t n = app->num_params();
                if (n == 0) {
                    memo.emplace(t, t);
                    rstack.push_back(t);
                    continue;
                }
                st.push_back({t, true});
                for (size_t i = n; i > 0; --i) {
                    st.push_back({app->param(i - 1), false});
                }
            } else {
                auto* app = t->as_app();
                size_t n = app->num_params();
                size_t base = rstack.size() - n;
                bool ch = false;
                for (size_t i = 0; i < n; ++i) {
                    if (rstack[base + i] != app->param(i)) {
                        ch = true;
                        break;
                    }
                }
                Term* res = ch ? th.term(app->function(),
                                         std::span<Term* const>(rstack.data() + base, n))
                               : t;
                rstack.resize(base);
                if (res->is_application()) {
                    std::string_view fn = res->as_app()->function()->name();
                    if (fn == smtlib::EQUALS && res->as_app()->num_params() == 2) {
                        res = normalize_bv_eq(th, res);
                    } else if (fn == smtlib::BVADD && res->as_app()->num_params() >= 2) {
                        res = factor_bv_add(th, res);
                    }
                }
                memo.emplace(t, res);
                rstack.push_back(res);
            }
        }
        return rstack.back();
    };

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        Term* na = rewrite_dag(a);
        if (na != a) {
            assertions[i] = rewriter.rewrite(na, {}, term_req);
            any_changed = true;
        }
    }
    return any_changed;
}

} // namespace helix::bv
