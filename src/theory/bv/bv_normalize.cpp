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
#include <span>
#include <unordered_map>
#include <unordered_set>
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

uint32_t parse_idx_u32(std::string_view s) noexcept {
    uint32_t v = 0;
    for (char c : s) {
        if (c >= '0' && c <= '9') v = v * 10u + static_cast<uint32_t>(c - '0');
    }
    return v;
}

bool is_const_var_n(const Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    const FunctionSymbol* fn = app->function();
    return app->num_params() == 0 && fn->is_uninterpreted() && !fn->is_defined();
}

bool is_bv_add_like(Term* t) noexcept {
    if (!t || !t->is_application()) return false;
    auto* a = t->as_app();
    std::string_view fn = a->function()->name();
    return fn == smtlib::BVADD || fn == smtlib::BVSUB || fn == smtlib::BVNEG ||
           fn == smtlib::BVNOT ||
           (fn == smtlib::BVMUL && a->num_params() == 2 &&
            (a->param(0)->is_constant() || a->param(1)->is_constant()));
}

// Topological max-id linear occurrence collector over Z / 2^w Z.
// Handles bvadd, bvsub, bvneg, bvnot (-x - 1), and bvmul by constant.
// Stops expanding once `expanded >= max_exp` (still cancels exact matching terms).
void collect_linear_terms(Term* root,
                          uint32_t w,
                          std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& out_terms,
                          BigInt& out_const,
                          size_t max_exp) {
    BigInt mod = bv_pow2_n(w);
    BigInt all1 = mod - BigInt(1);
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
            if (xn == smtlib::BVNOT && xa->num_params() == 1) {
                // bvnot(a) == -a - 1 (mod 2^w)
                ++expanded;
                out_const = bv_mask_n(out_const + mult * all1, w);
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

// Shared-DAG bounded AIG node counter for scoring single terms or whole assertion sets.
// Uses square-multiplier encoding when `a == b`, and handles core bitwise/shift/slice/cmp ops.
// Returns SIZE_MAX if the DAG exceeds `budget` or contains unsupported sorts / width > 128.
size_t compute_aig_score_multi(Theory& th, std::span<Term* const> roots, uint32_t budget) {
    AigMgr mgr;
    BitBlaster bb(mgr);
    std::unordered_map<Term*, Bits, TermPtrHash, TermPtrEq> cache;
    std::function<bool(Term*, Bits&)> enc = [&](Term* t, Bits& out) -> bool {
        if (!t || mgr.num_nodes() > budget) return false;
        if (auto it = cache.find(t); it != cache.end()) {
            out = it->second;
            return true;
        }
        Sort* rs = t->sort()->real_sort();
        if (rs->is_bool_sort()) {
            if (t == th.true_term()) {
                out = {AIG_TRUE};
            } else if (t == th.false_term()) {
                out = {AIG_FALSE};
            } else if (t->is_application()) {
                auto* a = t->as_app();
                std::string_view fn = a->function()->name();
                size_t n = a->num_params();
                if (fn == smtlib::NOT && n == 1) {
                    Bits x;
                    if (!enc(a->param(0), x)) return false;
                    out = {mgr.mk_not(x[0])};
                } else if (fn == smtlib::AND && n >= 2) {
                    if (!enc(a->param(0), out)) return false;
                    for (size_t i = 1; i < n; ++i) {
                        Bits r;
                        if (!enc(a->param(i), r)) return false;
                        out = {mgr.mk_and(out[0], r[0])};
                        if (mgr.num_nodes() > budget) return false;
                    }
                } else if (fn == smtlib::OR && n >= 2) {
                    if (!enc(a->param(0), out)) return false;
                    for (size_t i = 1; i < n; ++i) {
                        Bits r;
                        if (!enc(a->param(i), r)) return false;
                        out = {mgr.mk_or(out[0], r[0])};
                        if (mgr.num_nodes() > budget) return false;
                    }
                } else if (fn == smtlib::IMPLIES && n == 2) {
                    Bits l, r;
                    if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                    out = {mgr.mk_or(mgr.mk_not(l[0]), r[0])};
                } else if (fn == smtlib::XOR && n >= 2) {
                    if (!enc(a->param(0), out)) return false;
                    for (size_t i = 1; i < n; ++i) {
                        Bits r;
                        if (!enc(a->param(i), r)) return false;
                        out = {mgr.mk_xor(out[0], r[0])};
                        if (mgr.num_nodes() > budget) return false;
                    }
                } else if (fn == smtlib::ITE && n == 3) {
                    Bits c, t1, e1;
                    if (!enc(a->param(0), c) || !enc(a->param(1), t1) || !enc(a->param(2), e1)) return false;
                    out = {mgr.mk_ite(c[0], t1[0], e1[0])};
                } else if (fn == smtlib::EQUALS && n == 2 &&
                           (a->param(0)->sort()->real_sort()->is_bool_sort() ||
                            a->param(0)->sort()->real_sort()->is_bitvec_sort())) {
                    Bits l, r;
                    if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                    out = {bb.bv_eq(l, r)};
                } else if (fn == smtlib::DISTINCT && n == 2 &&
                           (a->param(0)->sort()->real_sort()->is_bool_sort() ||
                            a->param(0)->sort()->real_sort()->is_bitvec_sort())) {
                    Bits l, r;
                    if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                    out = {mgr.mk_not(bb.bv_eq(l, r))};
                } else if (n == 2 &&
                           (fn == smtlib::BVULT || fn == smtlib::BVULE || fn == smtlib::BVUGT ||
                            fn == smtlib::BVUGE || fn == smtlib::BVSLT || fn == smtlib::BVSLE ||
                            fn == smtlib::BVSGT || fn == smtlib::BVSGE)) {
                    Bits l, r;
                    if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                    if (fn == smtlib::BVULT) out = {bb.bv_ult(l, r)};
                    else if (fn == smtlib::BVULE) out = {bb.bv_ule(l, r)};
                    else if (fn == smtlib::BVUGT) out = {bb.bv_ult(r, l)};
                    else if (fn == smtlib::BVUGE) out = {bb.bv_ule(r, l)};
                    else if (fn == smtlib::BVSLT) out = {bb.bv_slt(l, r)};
                    else if (fn == smtlib::BVSLE) out = {bb.bv_sle(l, r)};
                    else if (fn == smtlib::BVSGT) out = {bb.bv_slt(r, l)};
                    else out = {bb.bv_sle(r, l)};
                } else {
                    out = bb.bv_var(1);
                }
            } else {
                out = bb.bv_var(1);
            }
            if (mgr.num_nodes() > budget) return false;
            cache.emplace(t, out);
            return true;
        }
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
            } else if (fn == smtlib::BVNOT && n == 1) {
                Bits l;
                if (!enc(a->param(0), l)) return false;
                out = bb.bv_not(l);
            } else if (fn == smtlib::BVAND && n >= 2) {
                if (!enc(a->param(0), out)) return false;
                for (size_t i = 1; i < n; ++i) {
                    Bits rhs;
                    if (!enc(a->param(i), rhs)) return false;
                    out = bb.bv_and(out, rhs);
                    if (mgr.num_nodes() > budget) return false;
                }
            } else if (fn == smtlib::BVOR && n >= 2) {
                if (!enc(a->param(0), out)) return false;
                for (size_t i = 1; i < n; ++i) {
                    Bits rhs;
                    if (!enc(a->param(i), rhs)) return false;
                    out = bb.bv_or(out, rhs);
                    if (mgr.num_nodes() > budget) return false;
                }
            } else if (fn == smtlib::BVXOR && n >= 2) {
                if (!enc(a->param(0), out)) return false;
                for (size_t i = 1; i < n; ++i) {
                    Bits rhs;
                    if (!enc(a->param(i), rhs)) return false;
                    out = bb.bv_xor(out, rhs);
                    if (mgr.num_nodes() > budget) return false;
                }
            } else if (fn == smtlib::BVMUL && n >= 2) {
                if (!enc(a->param(0), out)) return false;
                for (size_t i = 1; i < n; ++i) {
                    if (n == 2 && a->param(0) == a->param(1)) {
                        out = bb.bv_mul_square(out);
                    } else {
                        Bits rhs;
                        if (!enc(a->param(i), rhs)) return false;
                        out = bb.bv_mul(out, rhs);
                    }
                    if (mgr.num_nodes() > budget) return false;
                }
            } else if (fn == smtlib::BVSHL && n == 2) {
                Bits l, r;
                if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                out = bb.bv_shl(l, r);
            } else if (fn == smtlib::BVLSHR && n == 2) {
                Bits l, r;
                if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                out = bb.bv_lshr(l, r);
            } else if (fn == smtlib::BVASHR && n == 2) {
                Bits l, r;
                if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                out = bb.bv_ashr(l, r);
            } else if (fn == smtlib::CONCAT && n == 2) {
                Bits l, r;
                if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                out = bb.bv_concat(l, r);
            } else if (fn == smtlib::EXTRACT && n == 1 && a->function()->indices().size() == 2) {
                Bits l;
                if (!enc(a->param(0), l)) return false;
                uint32_t hi = parse_idx_u32(a->function()->indices()[0]);
                uint32_t lo = parse_idx_u32(a->function()->indices()[1]);
                out = bb.bv_extract(l, hi, lo);
            } else if (fn == smtlib::ZERO_EXTEND && n == 1 && a->function()->indices().size() == 1) {
                Bits l;
                if (!enc(a->param(0), l)) return false;
                uint32_t ext = parse_idx_u32(a->function()->indices()[0]);
                out = bb.bv_zero_extend(l, ext);
            } else if (fn == smtlib::SIGN_EXTEND && n == 1 && a->function()->indices().size() == 1) {
                Bits l;
                if (!enc(a->param(0), l)) return false;
                uint32_t ext = parse_idx_u32(a->function()->indices()[0]);
                out = bb.bv_sign_extend(l, ext);
            } else if (fn == smtlib::ITE && n == 3) {
                Bits c, t1, e1;
                if (!enc(a->param(0), c) || !enc(a->param(1), t1) || !enc(a->param(2), e1)) return false;
                out = bb.bv_ite(c[0], t1, e1);
            } else if (fn == smtlib::BVCOMP && n == 2) {
                Bits l, r;
                if (!enc(a->param(0), l) || !enc(a->param(1), r)) return false;
                out = {bb.bv_eq(l, r)};
            } else {
                // Expensive/opaque ops (e.g. bvudiv/bvurem) stay abstract symbolic leaves.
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
    for (Term* r : roots) {
        if (!enc(r, dummy)) return static_cast<size_t>(-1);
    }
    return mgr.num_nodes();
}

size_t compute_aig_score(Term* root, uint32_t budget) {
    if (!root) return static_cast<size_t>(-1);
    Theory* th = root->sort()->symbol()->theory();
    return compute_aig_score_multi(*th, std::span<Term* const>(&root, 1), budget);
}

// Canonical base representative for grouping related summands across global adder chains.
Term* adder_cmp_repr(Term* node) noexcept {
    Term* cur = node;
    while (cur && cur->is_application()) {
        auto* a = cur->as_app();
        std::string_view fn = a->function()->name();
        if (fn == smtlib::CONCAT && a->num_params() == 2) {
            cur = a->param(1);
        } else if ((fn == smtlib::EXTRACT || fn == smtlib::BVNOT || fn == smtlib::BVNEG) &&
                   a->num_params() == 1) {
            cur = a->param(0);
        } else {
            break;
        }
    }
    return cur;
}

// Global adder-chain common-prefix normalization (modeled after Bitwuzla's PassNormalize
// Pass 2 `normalize_adders`), extended to share positive and negated occurrences of identical
// base sub-sums via `bvadd(pos_sum, bvneg(neg_sum))` over Z / 2^w Z.
// Accepts the rewritten assertion set only when the shared-DAG AIG score strictly shrinks.
bool normalize_adder_chains(Theory& th,
                            BvRewriter& rewriter,
                            std::vector<Term*>& assertions,
                            const std::vector<bool>& skip_assert,
                            const std::vector<bool>* is_subst_def,
                            TerminationRequest* term_req) {
    struct AdderInfo {
        uint32_t width = 0;
        Sort* sort = nullptr;
        std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> terms;
        BigInt const_sum;
    };

    std::vector<Term*> chain_order;
    std::unordered_map<Term*, AdderInfo, TermPtrHash, TermPtrEq> adders;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> visited;
    std::vector<Term*> visit;
    uint64_t steps = 0;

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
        if (is_subst_def && i < is_subst_def->size() && (*is_subst_def)[i]) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        visit.push_back(a);
    }

    while (!visit.empty()) {
        if (term_req && (++steps & 4095u) == 0 && term_req->is_termination_requested()) {
            throw BvTimeout{};
        }
        Term* cur = visit.back();
        visit.pop_back();
        while (cur && cur->is_annotated()) cur = cur->as_annot()->subterm();
        if (!cur || !cur->is_application() || !visited.insert(cur).second) continue;

        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        Sort* rs = cur->sort()->real_sort();
        if (rs->is_bitvec_sort() && rs->bitvec_width() > 64) {
            // Skip global scoring & adder restructuring when wide BVs (> 64) appear.
            return false;
        }
        if (fn == smtlib::BVADD && app->num_params() >= 2 &&
            rs->is_bitvec_sort() && rs->bitvec_width() >= 2 && rs->bitvec_width() <= 64) {
            AdderInfo info;
            info.width = rs->bitvec_width();
            info.sort = rs;
            collect_linear_terms(cur, info.width, info.terms, info.const_sum, 256);
            if (info.terms.size() >= 2) {
                for (const auto& [leaf, _] : info.terms) visit.push_back(leaf);
                chain_order.push_back(cur);
                adders.emplace(cur, std::move(info));
                continue;
            }
        }
        for (Term* p : app->parameters()) visit.push_back(p);
    }

    if (chain_order.size() < 2) return false;

    // Assign chain IDs ordered by chain length descending (longest chains first).
    std::sort(chain_order.begin(), chain_order.end(), [&](Term* a, Term* b) {
        const auto& ta = adders[a].terms;
        const auto& tb = adders[b].terms;
        if (ta.size() != tb.size()) return ta.size() > tb.size();
        return a->id() < b->id();
    });
    std::unordered_map<Term*, uint64_t, TermPtrHash, TermPtrEq> chain_id;
    chain_id.reserve(chain_order.size() * 2);
    for (size_t i = 0; i < chain_order.size(); ++i) chain_id.emplace(chain_order[i], i);

    // Map each base representative to the sorted list of chain IDs containing it.
    std::unordered_map<Term*, std::vector<uint64_t>, TermPtrHash, TermPtrEq> repr_chains;
    for (Term* chain : chain_order) {
        uint64_t cid = chain_id[chain];
        for (const auto& [t, _] : adders[chain].terms) {
            Term* r = adder_cmp_repr(t);
            repr_chains[r].push_back(cid);
        }
    }
    for (auto& [_, vec] : repr_chains) {
        std::sort(vec.begin(), vec.end());
        vec.erase(std::unique(vec.begin(), vec.end()), vec.end());
    }

    // Require at least one non-constant base term to appear in >= 2 chains.
    bool has_shared = false;
    for (const auto& [_, vec] : repr_chains) {
        if (vec.size() >= 2) {
            has_shared = true;
            break;
        }
    }
    if (!has_shared) return false;

    auto cmp_terms = [&](Term* a, Term* b) {
        Term* ra = adder_cmp_repr(a);
        Term* rb = adder_cmp_repr(b);
        const auto& va = repr_chains[ra];
        const auto& vb = repr_chains[rb];
        if (va != vb) {
            size_t m = std::min(va.size(), vb.size());
            for (size_t i = 0; i < m; ++i) {
                if (va[i] != vb[i]) return va[i] < vb[i];
            }
            if (va.size() != vb.size()) return va.size() > vb.size();
        }
        if (ra->id() != rb->id()) return ra->id() < rb->id();
        return a->id() < b->id();
    };

    // Build replacement term for each chain:
    //   pos_sum + bvneg(neg_sum) + const_sum
    // Both pos_sum and neg_sum fold in identical global order so S and -S share the same DAG!
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> repl;
    repl.reserve(chain_order.size() * 2);
    for (Term* chain : chain_order) {
        const auto& info = adders[chain];
        uint32_t w = info.width;
        Sort* s = info.sort;
        BigInt all1 = bv_pow2_n(w) - BigInt(1);
        std::vector<Term*> pos_elems;
        std::vector<Term*> neg_elems;
        pos_elems.reserve(info.terms.size());
        neg_elems.reserve(info.terms.size());
        for (const auto& [t, coeff] : info.terms) {
            if (coeff.is_zero()) continue;
            if (coeff == all1) {
                neg_elems.push_back(t);
            } else {
                pos_elems.push_back(t);
            }
        }
        std::sort(pos_elems.begin(), pos_elems.end(), cmp_terms);
        std::sort(neg_elems.begin(), neg_elems.end(), cmp_terms);

        Sort* s1[1] = {s};
        Sort* s2[2] = {s, s};
        FunctionSymbol* addf = th.get_function(smtlib::BVADD, s2);
        FunctionSymbol* negf = th.get_function(smtlib::BVNEG, s1);

        auto fold_group = [&](const std::vector<Term*>& elems, bool is_neg) -> Term* {
            if (elems.empty()) return nullptr;
            auto materialize = [&](Term* t) -> Term* {
                const BigInt& c = info.terms.at(t);
                if (is_neg || c == BigInt(1)) return t;
                return mk_scaled(th, s, w, t, c);
            };
            Term* acc = materialize(elems[0]);
            for (size_t i = 1; i < elems.size(); ++i) {
                acc = th.term(addf, materialize(elems[i]), acc);
            }
            return acc;
        };

        Term* pos_sum = fold_group(pos_elems, false);
        Term* neg_sum = fold_group(neg_elems, true);
        Term* body = nullptr;
        if (pos_sum && neg_sum) {
            body = th.term(th.get_function(smtlib::BVSUB, s2), pos_sum, neg_sum);
        } else if (pos_sum) {
            body = pos_sum;
        } else if (neg_sum) {
            body = th.term(negf, neg_sum);
        } else {
            body = th.bitvec_const(BigInt(0), w);
        }
        if (!info.const_sum.is_zero()) {
            body = th.term(addf, th.bitvec_const(info.const_sum, w), body);
        }
        if (body != chain) repl.emplace(chain, body);
    }

    if (repl.empty()) return false;

    // Substitute chains bottom-up across active assertions without flattening/re-sorting.
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> smemo;
    auto subst_dag = [&](Term* root) -> Term* {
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
                if (auto rit = repl.find(t); rit != repl.end()) {
                    rstack.push_back(rit->second);
                    continue;
                }
                if (auto mit = smemo.find(t); mit != smemo.end()) {
                    rstack.push_back(mit->second);
                    continue;
                }
                auto* app = t->as_app();
                size_t n = app->num_params();
                if (n == 0) {
                    smemo.emplace(t, t);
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
                smemo.emplace(t, res);
                rstack.push_back(res);
            }
        }
        return rstack.back();
    };

    std::vector<Term*> cand_all = assertions;
    std::vector<Term*> old_changed;
    std::vector<Term*> new_changed;
    bool found_false = false;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (i < skip_assert.size() && skip_assert[i]) continue;
        if (is_subst_def && i < is_subst_def->size() && (*is_subst_def)[i]) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        Term* na = subst_dag(a);
        if (na != a) {
            Term* rw = rewriter.rewrite(na, {}, term_req);
            cand_all[i] = rw;
            if (rw == th.false_term()) {
                found_false = true;
                break;
            }
            if (rw != a) {
                old_changed.push_back(a);
                new_changed.push_back(rw);
            }
        }
    }

    if (found_false) {
        assertions.swap(cand_all);
        return true;
    }
    if (old_changed.empty()) return false;

    constexpr uint32_t kGlobalAigBudget = 100000;
    size_t new_score = compute_aig_score_multi(th, new_changed, kGlobalAigBudget);
    if (new_score == static_cast<size_t>(-1)) return false;
    // Cap old_score at new_score: if the original DAG already exceeds new_score nodes,
    // new_score is strictly smaller even without finishing the original encoding.
    size_t old_score = compute_aig_score_multi(th, old_changed,
                                               static_cast<uint32_t>(std::min<size_t>(new_score, kGlobalAigBudget)));
    if (old_score == static_cast<size_t>(-1) || new_score < old_score) {
        assertions.swap(cand_all);
        return true;
    }
    return false;
}

void collect_var_occurrences(Term* root,
                             const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& cand_vars,
                             std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out_blocked,
                             size_t& step_budget) {
    if (!root || cand_vars.empty() || step_budget == 0) return;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        if (step_budget == 0) return;
        --step_budget;
        Term* t = st.back();
        st.pop_back();
        while (t && t->is_annotated()) t = t->as_annot()->subterm();
        if (!t || !vis.insert(t).second) continue;
        if (cand_vars.count(t)) {
            out_blocked.insert(t);
            continue;
        }
        if (t->is_let()) {
            st.push_back(t->as_let()->subterm());
            for (Term* v : t->as_let()->values()) st.push_back(v);
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) st.push_back(p);
        }
    }
}

Term* build_linear_rhs(Theory& th,
                       Sort* s,
                       uint32_t w,
                       const std::map<uint32_t, std::pair<Term*, BigInt>>& vars,
                       const std::map<uint32_t, std::pair<Term*, BigInt>>& params,
                       const BigInt& constant,
                       const BigInt& scale) {
    std::vector<Term*> parts;
    parts.reserve(vars.size() + params.size());
    for (const auto& [id, tp] : vars) {
        (void)id;
        BigInt c = bv_mask_n(tp.second * scale, w);
        if (!c.is_zero()) parts.push_back(mk_scaled(th, s, w, tp.first, c));
    }
    for (const auto& [id, tp] : params) {
        (void)id;
        BigInt c = bv_mask_n(tp.second * scale, w);
        if (!c.is_zero()) parts.push_back(mk_scaled(th, s, w, tp.first, c));
    }
    BigInt cval = bv_mask_n(constant * scale, w);
    return build_sum(th, s, w, parts, cval);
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

    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> lt, rt;
    BigInt lc(0), rc(0);
    collect_linear_terms(lhs, w, lt, lc, 64);
    collect_linear_terms(rhs, w, rt, rc, 64);

    BigInt mod = bv_pow2_n(w);
    BigInt half = bv_pow2_n(w - 1);
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> diff;
    for (const auto& [t, c] : lt) diff[t] = bv_mask_n(diff[t] + c, w);
    bool cross_overlap = (!lc.is_zero() && !rc.is_zero());
    for (const auto& [t, c] : rt) {
        if (lt.count(t)) cross_overlap = true;
        diff[t] = bv_mask_n(diff[t] + (mod - c), w);
    }
    BigInt dc = bv_mask_n(lc + (mod - rc), w);

    size_t orig_count = lt.size() + rt.size() + (!lc.is_zero() ? 1 : 0) + (!rc.is_zero() ? 1 : 0);
    std::vector<std::pair<Term*, BigInt>> pos_terms, neg_terms;
    for (const auto& [t, c] : diff) {
        if (c.is_zero()) continue;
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

    // Do not shatter a large shared BVADD DAG on one side when there is zero cross-side
    // cancellation and the equality is not a small negation-elimination rewrite (unless
    // distributing bvmul(const, bvadd(...)) strictly shrinks the local AIG cost).
    bool has_const_mul_over_add = false;
    auto check_dist = [&](Term* root) {
        std::vector<Term*> st{root};
        size_t budget = 32;
        while (!st.empty() && budget-- > 0) {
            Term* cur = st.back(); st.pop_back();
            if (!cur || !cur->is_application()) continue;
            auto* ca = cur->as_app();
            std::string_view cn = ca->function()->name();
            if (cn == smtlib::BVMUL && ca->num_params() == 2) {
                Term* other = ca->param(0)->is_constant() ? ca->param(1) :
                              (ca->param(1)->is_constant() ? ca->param(0) : nullptr);
                if (other && other->is_application()) {
                    std::string_view on = other->as_app()->function()->name();
                    if (on == smtlib::BVADD || on == smtlib::BVSUB || on == smtlib::BVNEG) {
                        has_const_mul_over_add = true;
                        return;
                    }
                }
            }
            if (cn == smtlib::BVADD || cn == smtlib::BVSUB || cn == smtlib::BVNEG || cn == smtlib::BVMUL) {
                for (Term* cp : ca->parameters()) st.push_back(cp);
            }
        }
    };
    if (!cross_overlap && orig_count > 6 && !(pos_terms.size() + neg_terms.size() <= 2)) {
        check_dist(lhs);
        if (!has_const_mul_over_add) check_dist(rhs);
        if (!has_const_mul_over_add || orig_count > 48) return eq;
    }

    const bool allow_aig_tie = has_const_mul_over_add && new_count <= orig_count && orig_count <= 48;
    if (new_count >= orig_count && !(orig_has_neg && orig_count <= 8) && !allow_aig_tie) {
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

    if (new_count < orig_count) return res;
    if (orig_has_neg && !neg_terms.empty() && new_count <= orig_count) return res;
    if (orig_has_neg && neg_terms.empty() && pos_terms.size() == 1 && l_const.is_zero()) return res;
    if (allow_aig_tie) {
        constexpr uint32_t kAigBudget = 16384;
        size_t old_score = compute_aig_score(eq, kAigBudget);
        size_t new_score = compute_aig_score(res, kAigBudget);
        if (old_score != static_cast<size_t>(-1) && new_score != static_cast<size_t>(-1) &&
            new_score < old_score) {
            return res;
        }
    }
    return eq;
}

Term* BvNormalize::normalize_bv_diseq(Theory& th, Term* diseq) {
    if (!diseq || !diseq->is_application()) return diseq;
    auto* app = diseq->as_app();
    std::string_view fn = app->function()->name();
    bool is_not_eq = false;
    bool is_distinct = false;
    Term* eq_term = nullptr;
    Term* lhs = nullptr;
    Term* rhs = nullptr;

    if (fn == smtlib::NOT && app->num_params() == 1) {
        Term* inner = app->param(0);
        while (inner && inner->is_annotated()) inner = inner->as_annot()->subterm();
        if (!inner || !inner->is_application()) return diseq;
        auto* ia = inner->as_app();
        if (ia->function()->name() != smtlib::EQUALS || ia->num_params() != 2) return diseq;
        is_not_eq = true;
        eq_term = inner;
        lhs = ia->param(0);
        rhs = ia->param(1);
    } else if (fn == smtlib::DISTINCT && app->num_params() == 2) {
        is_distinct = true;
        lhs = app->param(0);
        rhs = app->param(1);
    } else {
        return diseq;
    }

    Sort* rs = lhs->sort()->real_sort();
    // Bool / 1-bit BV disequality -> equality with negation when one side is a var or constant.
    if (rs->is_bool_sort()) {
        if (lhs == rhs) return th.false_term();
        bool l_vc = is_const_var_n(lhs) || lhs == th.true_term() || lhs == th.false_term();
        bool r_vc = is_const_var_n(rhs) || rhs == th.true_term() || rhs == th.false_term();
        if (l_vc && !r_vc) return th.mk_eq(lhs, th.mk_not(rhs));
        if (r_vc && !l_vc) return th.mk_eq(rhs, th.mk_not(lhs));
        return diseq;
    }
    if (!rs->is_bitvec_sort()) return diseq;
    uint32_t w = rs->bitvec_width();
    if (w == 1) {
        if (lhs == rhs) return th.false_term();
        if (lhs->is_constant() && rhs->is_constant()) return th.true_term();
        Sort* s1[1] = {rs};
        if (is_const_var_n(lhs) || lhs->is_constant()) {
            return th.mk_eq(lhs, th.term(th.get_function(smtlib::BVNOT, s1), rhs));
        }
        if (is_const_var_n(rhs) || rhs->is_constant()) {
            return th.mk_eq(rhs, th.term(th.get_function(smtlib::BVNOT, s1), lhs));
        }
        return diseq;
    }

    // Wider BV disequality: cancel common additive summands via normalize_bv_eq.
    if (!eq_term) eq_term = th.mk_eq(lhs, rhs);
    Term* neq = normalize_bv_eq(th, eq_term);
    if (neq == eq_term) return diseq;
    if (neq == th.true_term()) return th.false_term();
    if (neq == th.false_term()) return th.true_term();
    if (is_not_eq) return th.mk_not(neq);
    if (is_distinct && neq->is_application() && neq->as_app()->function()->name() == smtlib::EQUALS &&
        neq->as_app()->num_params() == 2) {
        Sort* s2[2] = {rs, rs};
        return th.term(th.get_function(smtlib::DISTINCT, s2),
                       neq->as_app()->param(0), neq->as_app()->param(1));
    }
    return th.mk_not(neq);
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

    constexpr uint32_t kAigBudget = 4096;
    size_t old_score = compute_aig_score(add_term, kAigBudget);
    size_t new_score = compute_aig_score(cand, kAigBudget);
    if (old_score != static_cast<size_t>(-1) && new_score != static_cast<size_t>(-1) &&
        new_score < old_score) {
        return cand;
    }
    return add_term;
}

Term* BvNormalize::normalize_bv_mul(Theory& th, Term* mul_term) {
    if (!mul_term || !mul_term->is_application()) return mul_term;
    auto* app = mul_term->as_app();
    if (app->function()->name() != smtlib::BVMUL || app->num_params() < 2) return mul_term;
    Sort* rs = mul_term->sort()->real_sort();
    if (!rs->is_bitvec_sort()) return mul_term;
    uint32_t w = rs->bitvec_width();
    if (w == 0) return mul_term;

    // Topological max-id flattening of nested BVMUL chains.
    BigInt cprod(1);
    std::map<uint32_t, std::pair<Term*, uint32_t>, std::greater<uint32_t>> work;
    std::map<uint32_t, std::pair<Term*, uint32_t>> occs;
    size_t raw_leaves = 0;
    size_t const_cnt = 0;
    bool has_nested_mul = false;
    auto add_w = [&](Term* t, uint32_t mult) {
        if (t->is_constant()) {
            ++const_cnt;
            BigInt cv = bv_mask_n(t->as_const()->rational().numerator(), w);
            for (uint32_t k = 0; k < mult; ++k) cprod = bv_mask_n(cprod * cv, w);
            return;
        }
        auto it = work.find(t->id());
        if (it == work.end()) work.emplace(t->id(), std::make_pair(t, mult));
        else it->second.second += mult;
    };
    for (Term* p : app->parameters()) {
        if (p->is_application() && p->as_app()->function()->name() == smtlib::BVMUL) {
            has_nested_mul = true;
        }
        add_w(p, 1);
    }
    if (!has_nested_mul && const_cnt <= 1) return mul_term;

    size_t expanded = 0;
    constexpr size_t kMaxExp = 32;
    while (!work.empty()) {
        auto it = work.begin();
        Term* x = it->second.first;
        uint32_t mult = it->second.second;
        work.erase(it);
        if (cprod.is_zero()) return th.bitvec_const(BigInt(0), w);
        if (expanded < kMaxExp && x->is_application() &&
            x->as_app()->function()->name() == smtlib::BVMUL && x->as_app()->num_params() >= 2) {
            ++expanded;
            for (Term* xp : x->as_app()->parameters()) add_w(xp, mult);
            continue;
        }
        raw_leaves += mult;
        auto oit = occs.find(x->id());
        if (oit == occs.end()) occs.emplace(x->id(), std::make_pair(x, mult));
        else oit->second.second += mult;
    }
    if (cprod.is_zero()) return th.bitvec_const(BigInt(0), w);
    if (occs.empty()) return th.bitvec_const(cprod, w);

    // Check if anything actually simplified or enables grouping duplicate factors (squares).
    bool has_dup = false;
    for (const auto& [id, tp] : occs) {
        (void)id;
        if (tp.second >= 2) { has_dup = true; break; }
    }
    if (const_cnt < 2 && cprod == BigInt(1) && !has_dup) return mul_term;
    if (raw_leaves > 24) return mul_term;

    // Build squares first (a*a) so BitBlaster::bv_mul_square triggers, then remaining factors.
    Sort* s2[2] = {rs, rs};
    FunctionSymbol* mulf = th.get_function(smtlib::BVMUL, s2);
    std::vector<Term*> parts;
    for (const auto& [id, tp] : occs) {
        (void)id;
        uint32_t rem = tp.second;
        if (rem >= 2) {
            Term* sq = th.term(mulf, tp.first, tp.first);
            while (rem >= 2) {
                parts.push_back(sq);
                rem -= 2;
            }
        }
        if (rem == 1) parts.push_back(tp.first);
    }
    if (cprod != BigInt(1)) parts.push_back(th.bitvec_const(cprod, w));
    if (parts.empty()) return th.bitvec_const(BigInt(1), w);
    Term* cand = parts[0];
    for (size_t i = 1; i < parts.size(); ++i) cand = th.term(mulf, cand, parts[i]);
    if (cand == mul_term) return mul_term;

    // Constant-only folding is always accepted; otherwise gate with AigScore.
    if (const_cnt >= 2 && !has_dup) return cand;
    constexpr uint32_t kAigBudget = 4096;
    size_t old_score = compute_aig_score(mul_term, kAigBudget);
    size_t new_score = compute_aig_score(cand, kAigBudget);
    if (old_score != static_cast<size_t>(-1) && new_score != static_cast<size_t>(-1) &&
        new_score < old_score) {
        return cand;
    }
    return mul_term;
}

Term* BvNormalize::normalize_bv_and(Theory& th, Term* and_term) {
    if (!and_term || !and_term->is_application()) return and_term;
    auto* app = and_term->as_app();
    if (app->function()->name() != smtlib::BVAND || app->num_params() < 2) return and_term;
    Sort* rs = and_term->sort()->real_sort();
    if (!rs->is_bitvec_sort()) return and_term;
    uint32_t w = rs->bitvec_width();
    if (w == 0) return and_term;

    BigInt all1 = bv_pow2_n(w) - BigInt(1);
    BigInt cmask = all1;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    std::vector<Term*> flat;
    std::vector<Term*> st;
    for (size_t i = app->num_params(); i > 0; --i) st.push_back(app->param(i - 1));
    size_t expanded = 0;
    size_t raw_const_cnt = 0;
    bool dup_dropped = false;
    bool dropped_all1 = false;
    constexpr size_t kMaxExp = 32;
    while (!st.empty()) {
        Term* x = st.back();
        st.pop_back();
        while (x && x->is_annotated()) x = x->as_annot()->subterm();
        if (!x) continue;
        if (x->is_constant()) {
            ++raw_const_cnt;
            BigInt cv = bv_mask_n(x->as_const()->rational().numerator(), w);
            if (cv == all1) dropped_all1 = true;
            cmask = cmask & cv;
            if (cmask.is_zero()) return th.bitvec_const(BigInt(0), w);
            continue;
        }
        if (expanded < kMaxExp && x->is_application() &&
            x->as_app()->function()->name() == smtlib::BVAND && x->as_app()->num_params() >= 2) {
            ++expanded;
            auto ps = x->as_app()->parameters();
            for (size_t i = ps.size(); i > 0; --i) st.push_back(ps[i - 1]);
            continue;
        }
        if (seen.insert(x).second) {
            flat.push_back(x);
        } else {
            dup_dropped = true;
        }
    }
    for (Term* x : flat) {
        if (x->is_application() && x->as_app()->function()->name() == smtlib::BVNOT &&
            x->as_app()->num_params() == 1 && seen.count(x->as_app()->param(0))) {
            return th.bitvec_const(BigInt(0), w);
        }
    }
    if (!dup_dropped && !dropped_all1 && raw_const_cnt < 2) return and_term;
    if (flat.empty()) return th.bitvec_const(cmask, w);
    std::sort(flat.begin(), flat.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
    if (cmask != all1) flat.push_back(th.bitvec_const(cmask, w));
    if (flat.size() == 1) return flat[0];
    Sort* s2[2] = {rs, rs};
    FunctionSymbol* andf = th.get_function(smtlib::BVAND, s2);
    Term* acc = flat[0];
    for (size_t i = 1; i < flat.size(); ++i) acc = th.term(andf, acc, flat[i]);
    return acc;
}

bool BvNormalize::normalize_assertions(Theory& th,
                                       BvRewriter& rewriter,
                                       std::vector<Term*>& assertions,
                                       const std::vector<bool>& skip_assert,
                                       const std::vector<bool>* is_subst_def,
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
                    size_t rn = res->as_app()->num_params();
                    if (fn == smtlib::EQUALS && rn == 2) {
                        res = normalize_bv_eq(th, res);
                    } else if ((fn == smtlib::NOT && rn == 1) ||
                               (fn == smtlib::DISTINCT && rn == 2)) {
                        res = normalize_bv_diseq(th, res);
                    } else if (fn == smtlib::BVADD && rn >= 2) {
                        res = factor_bv_add(th, res);
                    } else if (fn == smtlib::BVMUL && rn >= 2) {
                        res = normalize_bv_mul(th, res);
                    } else if (fn == smtlib::BVAND && rn >= 2) {
                        res = normalize_bv_and(th, res);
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
        if (is_subst_def && i < is_subst_def->size() && (*is_subst_def)[i]) continue;
        Term* a = assertions[i];
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        Term* na = rewrite_dag(a);
        if (na != a) {
            assertions[i] = rewriter.rewrite(na, {}, term_req);
            any_changed = true;
        }
    }
    if (normalize_adder_chains(th, rewriter, assertions, skip_assert, is_subst_def, term_req)) {
        any_changed = true;
    }
    return any_changed;
}

GaussResult BvNormalize::gauss_elim_mod2w(Theory& th,
                                          BvRewriter& rewriter,
                                          std::vector<Term*>& assertions,
                                          const std::vector<bool>& skip_assert,
                                          const std::vector<bool>& is_subst_def,
                                          SubstMap& subst_map,
                                          std::vector<Term*>& subst_undo,
                                          TermSet& declared_consts,
                                          TerminationRequest* term_req) {
    struct LinRow {
        std::map<uint32_t, std::pair<Term*, BigInt>> vars;
        std::map<uint32_t, std::pair<Term*, BigInt>> params;
        BigInt constant{0};
        bool active = true;
    };

    std::map<uint32_t, std::vector<LinRow>> groups;
    std::map<uint32_t, Sort*> width_sort;
    uint64_t steps = 0;
    constexpr size_t kMaxRowsPerWidth = 256;
    constexpr size_t kMaxTermsPerRow = 64;
    constexpr size_t kMaxElims = 128;
    constexpr size_t kMaxRhsTerms = 24;

    for (size_t i = 0; i < assertions.size(); ++i) {
        if (term_req && (++steps & 1023u) == 0 && term_req->is_termination_requested()) {
            throw BvTimeout{};
        }
        if (i < skip_assert.size() && skip_assert[i]) continue;
        if (i < is_subst_def.size() && is_subst_def[i]) continue;
        Term* a = assertions[i];
        while (a && a->is_annotated()) a = a->as_annot()->subterm();
        if (!a || !a->is_application()) continue;
        auto* app = a->as_app();
        if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) continue;
        Term* lhs = app->param(0);
        Term* rhs = app->param(1);
        Sort* rs = lhs->sort()->real_sort();
        if (!rs->is_bitvec_sort()) continue;
        uint32_t w = rs->bitvec_width();
        if (w == 0 || w > 1024) continue;
        if (groups[w].size() >= kMaxRowsPerWidth) continue;

        std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> lt, rt;
        BigInt lc(0), rc(0);
        collect_linear_terms(lhs, w, lt, lc, 64);
        collect_linear_terms(rhs, w, rt, rc, 64);

        BigInt mod = bv_pow2_n(w);
        std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> diff;
        for (const auto& [t, c] : lt) diff[t] = bv_mask_n(diff[t] + c, w);
        for (const auto& [t, c] : rt) diff[t] = bv_mask_n(diff[t] + (mod - c), w);
        BigInt dc = bv_mask_n(lc + (mod - rc), w);

        LinRow row;
        row.constant = dc;
        bool too_big = false;
        for (const auto& [t, c] : diff) {
            if (c.is_zero()) continue;
            if (is_const_var_n(t) && !subst_map.count(t)) {
                row.vars.emplace(t->id(), std::make_pair(t, c));
            } else {
                row.params.emplace(t->id(), std::make_pair(t, c));
            }
            if (row.vars.size() + row.params.size() > kMaxTermsPerRow) {
                too_big = true;
                break;
            }
        }
        if (too_big) continue;
        if (row.vars.empty() && row.params.empty()) {
            if (!row.constant.is_zero()) return GaussResult::UNSAT;
            continue;
        }
        // Only enter rows that have at least one unsubstituted BV variable.
        if (row.vars.empty()) continue;
        groups[w].push_back(std::move(row));
        width_sort.emplace(w, rs);
    }

    auto check_parity_unsat = [&](uint32_t w, const LinRow& r) -> bool {
        if (r.vars.empty() && r.params.empty()) return !r.constant.is_zero();
        if (!r.params.empty() || r.constant.is_zero()) return false;
        mp_bitcnt_t min_tz = w;
        for (const auto& [id, tp] : r.vars) {
            (void)id;
            mp_bitcnt_t tz = mpz_scan1(tp.second.raw(), 0);
            if (tz < min_tz) min_tz = tz;
            if (min_tz == 0) return false;
        }
        mp_bitcnt_t c_tz = mpz_scan1(r.constant.raw(), 0);
        return c_tz < min_tz;
    };

    bool any_committed = false;
    size_t total_elims = 0;

    for (auto& [w, rows] : groups) {
        if (rows.empty()) continue;
        // Require either >= 2 rows for this width, or a row where linear cancellation applies.
        // Always check parity contradiction even for a single row!
        for (const auto& r : rows) {
            if (check_parity_unsat(w, r)) return GaussResult::UNSAT;
        }

        // Block any variable that occurs inside any row's non-var `params` so elimination
        // never introduces a hidden cycle or leaves stale occurrences inside opaque subterms.
        TermSet cand_vars;
        for (const auto& r : rows) {
            for (const auto& [id, tp] : r.vars) {
                (void)id;
                cand_vars.insert(tp.first);
            }
        }
        TermSet blocked;
        size_t occ_budget = 20000;
        for (const auto& r : rows) {
            for (const auto& [id, tp] : r.params) {
                (void)id;
                collect_var_occurrences(tp.first, cand_vars, blocked, occ_budget);
                if (occ_budget == 0) break;
            }
            if (occ_budget == 0) break;
        }
        if (occ_budget == 0) continue; // Conservative bailout on massive DAGs

        BigInt mod = bv_pow2_n(w);
        Sort* s = width_sort[w];

        struct ElimEntry {
            Term* var;
            Term* rhs;
        };
        std::vector<ElimEntry> elims;
        while (total_elims < kMaxElims) {
            if (term_req && (++steps & 63u) == 0 && term_req->is_termination_requested()) {
                throw BvTimeout{};
            }
            int best_row = -1;
            uint32_t best_var_id = 0;
            size_t best_len = SIZE_MAX;
            for (size_t ri = 0; ri < rows.size(); ++ri) {
                const LinRow& r = rows[ri];
                if (!r.active || r.vars.empty()) continue;
                size_t len = r.vars.size() + r.params.size();
                if (len > kMaxRhsTerms + 1) continue;
                for (const auto& [vid, tp] : r.vars) {
                    if (blocked.count(tp.first)) continue;
                    if (!mpz_odd_p(tp.second.raw())) continue;
                    if (len < best_len || (len == best_len && vid < best_var_id)) {
                        best_len = len;
                        best_row = static_cast<int>(ri);
                        best_var_id = vid;
                    }
                    break;
                }
            }
            if (best_row < 0) break;

            LinRow piv = rows[static_cast<size_t>(best_row)];
            rows[static_cast<size_t>(best_row)].active = false;
            auto pit = piv.vars.find(best_var_id);
            Term* pvar = pit->second.first;
            BigInt pcoeff = pit->second.second;
            piv.vars.erase(pit);

            BigInt neg_p = bv_mask_n(mod - pcoeff, w);
            BigInt inv;
            if (!mpz_invert(inv.raw(), neg_p.raw(), mod.raw())) continue;
            inv = bv_mask_n(inv, w);

            // v == sum (inv * c) * u + sum (inv * cp) * p + (inv * const)  (mod 2^w)
            Term* rhs = build_linear_rhs(th, s, w, piv.vars, piv.params, piv.constant, inv);
            rhs = rewriter.rewrite(rhs, subst_map, term_req);
            if (BvRewriter::occurs_in_with_subst(pvar, rhs, subst_map)) continue;

            // Substitute `pvar` out of every other active row of width `w`.
            for (size_t ri = 0; ri < rows.size(); ++ri) {
                LinRow& r = rows[ri];
                if (!r.active) continue;
                auto rit = r.vars.find(best_var_id);
                if (rit == r.vars.end()) continue;
                if (r.vars.size() + r.params.size() + piv.vars.size() + piv.params.size() > 96) {
                    continue;
                }
                BigInt rc = rit->second.second;
                BigInt mult = bv_mask_n(rc * inv, w);
                r.vars.erase(rit);
                for (const auto& [uid, utp] : piv.vars) {
                    BigInt nc = bv_mask_n(mult * utp.second, w);
                    if (nc.is_zero()) continue;
                    auto uit = r.vars.find(uid);
                    if (uit == r.vars.end()) r.vars.emplace(uid, std::make_pair(utp.first, nc));
                    else {
                        BigInt sum = bv_mask_n(uit->second.second + nc, w);
                        if (sum.is_zero()) r.vars.erase(uit);
                        else uit->second.second = std::move(sum);
                    }
                }
                for (const auto& [pid, ptp] : piv.params) {
                    BigInt nc = bv_mask_n(mult * ptp.second, w);
                    if (nc.is_zero()) continue;
                    auto ppit = r.params.find(pid);
                    if (ppit == r.params.end()) r.params.emplace(pid, std::make_pair(ptp.first, nc));
                    else {
                        BigInt sum = bv_mask_n(ppit->second.second + nc, w);
                        if (sum.is_zero()) r.params.erase(ppit);
                        else ppit->second.second = std::move(sum);
                    }
                }
                r.constant = bv_mask_n(r.constant + mult * piv.constant, w);
                if (check_parity_unsat(w, r)) return GaussResult::UNSAT;
                if (r.vars.empty() && r.params.empty()) r.active = false;
            }

            elims.push_back({pvar, rhs});
            ++total_elims;
        }

        // Commit acyclic eliminations into subst_map. Since pvar_0 may mention pvar_1
        // (eliminated later), commit in forward order after verifying acyclicity.
        for (const auto& e : elims) {
            if (subst_map.count(e.var)) continue;
            if (BvRewriter::occurs_in_with_subst(e.var, e.rhs, subst_map)) continue;
            subst_map.emplace(e.var, e.rhs);
            subst_undo.push_back(e.var);
            declared_consts.insert(e.var);
            any_committed = true;
        }
    }

    return any_committed ? GaussResult::CHANGED : GaussResult::NO_CHANGE;
}

} // namespace helix::bv
