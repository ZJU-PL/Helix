#include "fo/fo_clause.hpp"

#include "fo/fo_arith.hpp"
#include "fo/fo_sat_subsumption.hpp"

#include <algorithm>
#include <array>
#include <sstream>
#include <unordered_map>

namespace helix::fo {

void orient_lit(const FoTermArena& arena, FoLit& lit) {
    if (!lit.is_eq || lit.lhs == lit.rhs) return;
    KboOrd ord = kbo_compare(arena, lit.lhs, lit.rhs);
    if (ord == KboOrd::LT) {
        std::swap(lit.lhs, lit.rhs);
    } else if (ord == KboOrd::INCOMP && lit.lhs > lit.rhs) {
        std::swap(lit.lhs, lit.rhs);
    }
}

KboOrd lit_kbo_compare(const FoTermArena& arena, const FoLit& a, const FoLit& b) {
    if (a == b) return KboOrd::EQ;
    auto get_max_terms = [&](const FoLit& l, FoTermId& t1, FoTermId& t2, int& count) {
        if (!l.is_eq) {
            t1 = l.lhs;
            count = 1;
        } else {
            t1 = l.lhs;
            t2 = l.rhs;
            count = 2;
        }
    };
    FoTermId a1 = kNullTerm, a2 = kNullTerm, b1 = kNullTerm, b2 = kNullTerm;
    int na = 0, nb = 0;
    get_max_terms(a, a1, a2, na);
    get_max_terms(b, b1, b2, nb);

    auto term_gt_all = [&](FoTermId x, FoTermId y1, FoTermId y2, int ny) {
        if (kbo_compare(arena, x, y1) != KboOrd::GT) return false;
        if (ny == 2 && kbo_compare(arena, x, y2) != KboOrd::GT) return false;
        return true;
    };
    if (term_gt_all(a1, b1, b2, nb) || (na == 2 && term_gt_all(a2, b1, b2, nb))) {
        return KboOrd::GT;
    }
    if (term_gt_all(b1, a1, a2, na) || (nb == 2 && term_gt_all(b2, a1, a2, na))) {
        return KboOrd::LT;
    }
    // Same atom, opposite polarity: negative > positive (standard superposition multiset ordering).
    if (a.is_eq == b.is_eq && a.lhs == b.lhs && a.rhs == b.rhs && a.positive != b.positive) {
        return a.positive ? KboOrd::LT : KboOrd::GT;
    }
    return KboOrd::INCOMP;
}

uint64_t hash_clause_lits(const std::vector<FoLit>& lits) noexcept {
    uint64_t h = static_cast<uint64_t>(lits.size()) * 0x9e3779b97f4a7c15ULL;
    for (const FoLit& l : lits) {
        uint64_t lh = (static_cast<uint64_t>(l.lhs) << 32) ^ static_cast<uint64_t>(l.rhs);
        if (l.positive) lh ^= 0x5555555555555555ULL;
        if (l.is_eq) lh ^= 0xAAAAAAAAAAAAAAAAULL;
        h ^= lh + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

namespace {

bool lit_less_canon(const FoLit& a, const FoLit& b) noexcept {
    if (a.positive != b.positive) return !a.positive && b.positive; // negative first
    if (a.is_eq != b.is_eq) return !a.is_eq && b.is_eq;
    if (a.lhs != b.lhs) return a.lhs < b.lhs;
    return a.rhs < b.rhs;
}

// Reallocation-safe alpha-renaming of variables in `t` to 0, 1, 2, ...
FoTermId rename_term_vars(FoTermArena& arena, FoTermId t,
                          FoSubst& vmap,
                          uint16_t& next_idx) {
    if (is_var(t)) {
        FoTermId mapped = kNullTerm;
        if (vmap.find_val(t, mapped)) return mapped;
        FoTermId nv = make_var(var_sort(t), next_idx++);
        vmap.bind(t, nv);
        return nv;
    }
    if (arena.is_ground(t)) return t;
    const FoSymId sym = arena.sym_of(t);
    const uint32_t off = arena.node(t).args_offset;
    const uint16_t ar = arena.arity_of(t);
    std::array<FoTermId, 8> small_args;
    std::vector<FoTermId> big_args;
    FoTermId* dst = nullptr;
    if (ar <= small_args.size()) {
        dst = small_args.data();
    } else {
        big_args.resize(ar);
        dst = big_args.data();
    }
    bool changed = false;
    for (uint16_t i = 0; i < ar; ++i) {
        FoTermId a = arena.arg_at(off, i);
        FoTermId na = rename_term_vars(arena, a, vmap, next_idx);
        if (na != a) changed = true;
        dst[i] = na;
    }
    return changed ? arena.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
}

// Cheap single-pass Condensation: if matching literal `i` onto literal `j` gives a simultaneous
// substitution `σ` such that EVERY literal of `Cσ` (oriented) already belongs to `C \ {i}`,
// then `Cσ ⊂ C` is strictly smaller and 100% logically equivalent to `C`.
void condense_clause_lits(FoTermArena& arena, std::vector<FoLit>& lits) {
    if (lits.size() < 2 || lits.size() > 12) return;
    bool progress = true;
    while (progress && lits.size() >= 2) {
        progress = false;
        for (size_t i = 0; i < lits.size() && !progress; ++i) {
            const FoLit& li = lits[i];
            for (size_t j = 0; j < lits.size() && !progress; ++j) {
                if (i == j) continue;
                const FoLit& lj = lits[j];
                if (li.positive != lj.positive || li.is_eq != lj.is_eq) continue;

                auto try_subst = [&](const FoSubst& sub) -> bool {
                    if (sub.empty()) return false;
                    // Check every literal k != i maps to some literal in lits \ {i}.
                    for (size_t k = 0; k < lits.size(); ++k) {
                        if (k == i) continue;
                        FoLit mapped = lits[k];
                        mapped.lhs = fo_apply_match_subst(arena, mapped.lhs, sub);
                        if (mapped.is_eq) {
                            mapped.rhs = fo_apply_match_subst(arena, mapped.rhs, sub);
                            orient_lit(arena, mapped);
                        }
                        bool found = false;
                        for (size_t m = 0; m < lits.size(); ++m) {
                            if (m == i) continue;
                            if (lits[m] == mapped) {
                                found = true;
                                break;
                            }
                        }
                        if (!found) return false;
                    }
                    // Verified `Cσ ⊆ C \ {i}`! Drop literal `i` and replace with `Cσ`.
                    std::vector<FoLit> condensed;
                    condensed.reserve(lits.size() - 1);
                    for (size_t k = 0; k < lits.size(); ++k) {
                        if (k == i) continue;
                        FoLit mapped = lits[k];
                        mapped.lhs = fo_apply_match_subst(arena, mapped.lhs, sub);
                        if (mapped.is_eq) {
                            mapped.rhs = fo_apply_match_subst(arena, mapped.rhs, sub);
                            orient_lit(arena, mapped);
                        }
                        condensed.push_back(mapped);
                    }
                    std::sort(condensed.begin(), condensed.end(), lit_less_canon);
                    condensed.erase(std::unique(condensed.begin(), condensed.end()), condensed.end());
                    lits = std::move(condensed);
                    return true;
                };

                if (!li.is_eq) {
                    FoSubst sub;
                    if (fo_match(arena, li.lhs, lj.lhs, sub) && try_subst(sub)) {
                        progress = true;
                    }
                } else {
                    FoSubst sub1;
                    if (fo_match(arena, li.lhs, lj.lhs, sub1) &&
                        fo_match(arena, li.rhs, lj.rhs, sub1) && try_subst(sub1)) {
                        progress = true;
                    } else if (lj.lhs != lj.rhs) {
                        FoSubst sub2;
                        if (fo_match(arena, li.lhs, lj.rhs, sub2) &&
                            fo_match(arena, li.rhs, lj.lhs, sub2) && try_subst(sub2)) {
                            progress = true;
                        }
                    }
                }
            }
        }
    }
    // Full multi-literal condensation fallback (handles simultaneous multi-literal matches
    // that pairwise single-match condensation cannot detect).
    if (lits.size() >= 3 && lits.size() <= 12) {
        (void)detail::fo_sat_condense(arena, lits, 12);
    }
}

} // namespace

bool normalize_clause_lits(FoTermArena& arena,
                           std::vector<FoLit>& lits,
                           const FoArithContext* arith,
                           bool shield_abstraction) {
    // 1. Destructive Equality Resolution (DER):
    //    `X != t ∨ C(X)` (where X does not occur in t)  <==>  `C(t)`!
    //    Bounded loop so nested chains `X != Y ∨ Y != c ∨ P(X)` collapse completely.
    bool der_changed = true;
    uint32_t der_iters = 0;
    while (der_changed && der_iters < 32) {
        der_changed = false;
        ++der_iters;
        for (size_t i = 0; i < lits.size(); ++i) {
            const FoLit& l = lits[i];
            if (!l.is_eq || l.positive) continue;
            if (l.lhs == l.rhs) {
                lits.erase(lits.begin() + static_cast<std::ptrdiff_t>(i));
                der_changed = true;
                break;
            }
            if (arith && shield_abstraction && arith->is_shielded_abstraction_lit(arena, lits, i)) {
                continue;
            }
            FoTermId var_side = kNullTerm;
            FoTermId term_side = kNullTerm;
            if (is_var(l.lhs) && !arena.occurs_var(l.lhs, l.rhs)) {
                var_side = l.lhs;
                term_side = l.rhs;
            } else if (is_var(l.rhs) && !arena.occurs_var(l.rhs, l.lhs)) {
                var_side = l.rhs;
                term_side = l.lhs;
            }
            if (var_side != kNullTerm) {
                FoSubst sub;
                sub.bind(var_side, term_side);
                lits.erase(lits.begin() + static_cast<std::ptrdiff_t>(i));
                for (FoLit& ol : lits) {
                    ol.lhs = fo_apply_match_subst(arena, ol.lhs, sub);
                    if (ol.is_eq) ol.rhs = fo_apply_match_subst(arena, ol.rhs, sub);
                }
                der_changed = true;
                break;
            }
        }
    }

    // 2. Drop trivial `t != t`, detect `t = t` tautology, and orient equalities.
    std::vector<FoLit> cleaned;
    cleaned.reserve(lits.size());
    for (FoLit& l : lits) {
        if (l.is_eq) {
            if (l.lhs == l.rhs) {
                if (l.positive) return true; // Tautology `t = t`
                continue;                    // Drop `t != t`
            }
            orient_lit(arena, l);
        }
        cleaned.push_back(l);
    }

    // 3. Sort & deduplicate, checking complementary tautology `L ∨ ¬L`.
    std::sort(cleaned.begin(), cleaned.end(), lit_less_canon);
    cleaned.erase(std::unique(cleaned.begin(), cleaned.end()), cleaned.end());

    for (size_t i = 0; i < cleaned.size(); ++i) {
        for (size_t j = i + 1; j < cleaned.size(); ++j) {
            if (cleaned[i].is_eq == cleaned[j].is_eq &&
                cleaned[i].positive != cleaned[j].positive &&
                cleaned[i].lhs == cleaned[j].lhs &&
                cleaned[i].rhs == cleaned[j].rhs) {
                return true; // Complementary tautology
            }
        }
    }

    // 4. Cheap condensation (eliminates redundant factorable literals like `P(x) ∨ P(y)`).
    condense_clause_lits(arena, cleaned);

    // 5. Alpha-normalize variable indices to 0, 1, 2, ...
    FoSubst vmap;
    uint16_t next_idx = 0;
    for (FoLit& l : cleaned) {
        l.lhs = rename_term_vars(arena, l.lhs, vmap, next_idx);
        if (l.is_eq) {
            l.rhs = rename_term_vars(arena, l.rhs, vmap, next_idx);
            orient_lit(arena, l);
        }
    }
    std::sort(cleaned.begin(), cleaned.end(), lit_less_canon);
    cleaned.erase(std::unique(cleaned.begin(), cleaned.end()), cleaned.end());

    lits = std::move(cleaned);
    return false;
}

namespace {

void add_term_bloom(const FoTermArena& arena, FoTermId t, uint64_t& bloom) noexcept {
    if (is_var(t)) return;
    const FoSymId sym = arena.sym_of(t);
    bloom |= (1ULL << (((sym * 0x9e3779b9u) >> 26) & 63u));
    const uint32_t off = arena.node(t).args_offset;
    const uint16_t ar = arena.arity_of(t);
    for (uint16_t i = 0; i < ar; ++i) {
        add_term_bloom(arena, arena.arg_at(off, i), bloom);
    }
}

} // namespace

ClauseFV compute_clause_fv(const FoTermArena& arena, const std::vector<FoLit>& lits) noexcept {
    ClauseFV fv;
    fv.num_lits = static_cast<uint16_t>(lits.size());
    for (const FoLit& l : lits) {
        if (l.positive) ++fv.num_pos;
        else ++fv.num_neg;
        if (l.is_eq) ++fv.num_eq;
        else ++fv.num_pred;
        const bool gr = arena.is_ground(l.lhs) && (!l.is_eq || arena.is_ground(l.rhs));
        if (gr) ++fv.num_ground;
        add_term_bloom(arena, l.lhs, fv.sym_bloom);
        if (l.is_eq) add_term_bloom(arena, l.rhs, fv.sym_bloom);
    }
    return fv;
}

void finalize_clause_meta(const FoTermArena& arena,
                          FoClause& cl,
                          bool smart_selection,
                          const FoArithContext* arith,
                          bool shield_abstraction,
                          FoLitSelection sel_override) {
    uint32_t w = 0;
    for (const FoLit& l : cl.lits) {
        w += arena.weight_of(l.lhs);
        if (l.is_eq) w += arena.weight_of(l.rhs);
        w += 1;
    }
    cl.weight = w;
    cl.fv = compute_clause_fv(arena, cl.lits);

    cl.is_oriented_unit_eq = false;
    if (cl.lits.size() == 1 && cl.lits[0].is_eq && cl.lits[0].positive) {
        if (kbo_compare(arena, cl.lits[0].lhs, cl.lits[0].rhs) == KboOrd::GT) {
            cl.is_oriented_unit_eq = true;
        }
    }

    // Literal selection (all 4 modes are 100% refutationally complete):
    //   - SmartKBO: Vampire SelectMaxLComplexG-inspired (avoids KBO-dominated neg eq / all-var neg pred)
    //   - ClassicNeg: Classic negative selection (prefers negative predicates)
    //   - HeavyNegAll: Heaviest negative literal without +100 pred bias over neg equalities
    //   - PureMaximal: No negative selection; select all KBO/LPO-maximal literals
    cl.eligible_lits.clear();
    if (cl.lits.empty()) return;

    const FoLitSelection eff_sel =
        (sel_override == FoLitSelection::SmartKBO && !smart_selection)
            ? FoLitSelection::ClassicNeg
            : sel_override;

    auto is_all_var_args = [&](FoTermId atom) noexcept {
        if (is_var(atom)) return true;
        for (FoTermId a : arena.args(atom)) {
            if (!is_var(a)) return false;
        }
        return true;
    };

    if (eff_sel != FoLitSelection::PureMaximal) {
        int best_neg = -1;
        uint32_t best_neg_score = 0;
        for (size_t i = 0; i < cl.lits.size(); ++i) {
            const FoLit& l = cl.lits[i];
            if (!l.positive) {
                if (arith && shield_abstraction && arith->is_shielded_abstraction_lit(arena, cl.lits, i)) {
                    continue;
                }
                const bool ground = arena.is_ground(l.lhs) && (!l.is_eq || arena.is_ground(l.rhs));
                const bool check_dom =
                    (eff_sel == FoLitSelection::SmartKBO && !ground) ||
                    (eff_sel == FoLitSelection::HeavyNegAll && !ground && !l.is_eq && is_all_var_args(l.lhs));
                if (check_dom) {
                    bool dominated_by_pos = false;
                    for (size_t j = 0; j < cl.lits.size(); ++j) {
                        if (j != i && cl.lits[j].positive &&
                            lit_kbo_compare(arena, cl.lits[j], l) == KboOrd::GT) {
                            dominated_by_pos = true;
                            break;
                        }
                    }
                    if (dominated_by_pos) continue;
                }
                uint32_t sc = arena.weight_of(l.lhs) + (l.is_eq ? arena.weight_of(l.rhs) : 0u);
                if (!l.is_eq && eff_sel != FoLitSelection::HeavyNegAll) sc += 100u;
                if (ground) sc += 1000u;
                if (best_neg < 0 || sc > best_neg_score) {
                    best_neg = static_cast<int>(i);
                    best_neg_score = sc;
                }
            }
        }
        if (best_neg >= 0) {
            cl.eligible_lits.push_back(static_cast<uint32_t>(best_neg));
            return;
        }
    }

    // No negative literal selected: select all KBO-maximal literals (positive or negative).
    for (size_t i = 0; i < cl.lits.size(); ++i) {
        bool dominated = false;
        for (size_t j = 0; j < cl.lits.size(); ++j) {
            if (i == j) continue;
            if (lit_kbo_compare(arena, cl.lits[j], cl.lits[i]) == KboOrd::GT) {
                dominated = true;
                break;
            }
        }
        if (!dominated) {
            cl.eligible_lits.push_back(static_cast<uint32_t>(i));
        }
    }
    if (cl.eligible_lits.empty()) {
        cl.eligible_lits.push_back(0u);
    }
}

std::vector<uint32_t> merge_splits(const std::vector<uint32_t>& a, const std::vector<uint32_t>& b) {
    if (a.empty()) return b;
    if (b.empty()) return a;
    std::vector<uint32_t> out;
    out.reserve(a.size() + b.size());
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i] < b[j]) out.push_back(a[i++]);
        else if (b[j] < a[i]) out.push_back(b[j++]);
        else { out.push_back(a[i]); ++i; ++j; }
    }
    while (i < a.size()) out.push_back(a[i++]);
    while (j < b.size()) out.push_back(b[j++]);
    return out;
}

bool splits_subset(const std::vector<uint32_t>& sub, const std::vector<uint32_t>& sup) {
    if (sub.empty()) return true;
    if (sub.size() > sup.size()) return false;
    size_t i = 0, j = 0;
    while (i < sub.size() && j < sup.size()) {
        if (sub[i] == sup[j]) { ++i; ++j; }
        else if (sup[j] < sub[i]) { ++j; }
        else return false;
    }
    return i == sub.size();
}

bool is_extensionality_clause(const FoTermArena& arena, const FoClause& cl, uint32_t& out_eq_idx) noexcept {
    if (cl.lits.size() < 2 || cl.lits.size() > 4) return false;
    auto check_term_vars = [&](auto& self, FoTermId t, FoTermId vx, FoTermId vy,
                               bool& seen_x, bool& seen_y) noexcept -> bool {
        if (is_var(t)) {
            if (t == vx) { seen_x = true; return true; }
            if (t == vy) { seen_y = true; return true; }
            return false;
        }
        if (arena.is_ground(t)) return true;
        const uint32_t off = arena.node(t).args_offset;
        const uint16_t ar = arena.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            if (!self(self, arena.arg_at(off, i), vx, vy, seen_x, seen_y)) return false;
        }
        return true;
    };
    for (size_t i = 0; i < cl.lits.size(); ++i) {
        const FoLit& l = cl.lits[i];
        if (!l.is_eq || !l.positive || !is_var(l.lhs) || !is_var(l.rhs) || l.lhs == l.rhs) continue;
        // True extensionality (`X = Y ∨ C(X, Y)`): no extra free variables outside `{X, Y}`,
        // both `X` and `Y` occur in `C`, and `C` contains no positive equality (avoids firing
        // on array read-over-write `I = J ∨ select(store(A,I,E),J) = select(A,J)`!).
        bool seen_x = false;
        bool seen_y = false;
        bool ok = true;
        for (size_t j = 0; j < cl.lits.size(); ++j) {
            if (j == i) continue;
            const FoLit& ol = cl.lits[j];
            if (ol.is_eq && ol.positive) { ok = false; break; }
            if (!check_term_vars(check_term_vars, ol.lhs, l.lhs, l.rhs, seen_x, seen_y) ||
                (ol.is_eq && !check_term_vars(check_term_vars, ol.rhs, l.lhs, l.rhs, seen_x, seen_y))) {
                ok = false;
                break;
            }
        }
        if (ok && seen_x && seen_y) {
            out_eq_idx = static_cast<uint32_t>(i);
            return true;
        }
    }
    return false;
}

namespace {

bool match_lit_backtrack(const FoTermArena& arena,
                         const FoClause& pat,
                         const FoClause& tgt,
                         size_t pi,
                         FoSubst& subst,
                         uint32_t& steps) {
    if (pi == pat.lits.size()) return true;
    if (steps == 0) return false;
    --steps;

    const FoLit& pl = pat.lits[pi];
    const size_t saved = subst.size();
    for (const FoLit& tl : tgt.lits) {
        if (pl.positive != tl.positive || pl.is_eq != tl.is_eq) continue;
        if (!pl.is_eq) {
            if (fo_match(arena, pl.lhs, tl.lhs, subst)) {
                if (match_lit_backtrack(arena, pat, tgt, pi + 1, subst, steps)) return true;
            }
            subst.truncate(saved);
        } else {
            // Try direct orientation (lhs->lhs, rhs->rhs)
            if (fo_match(arena, pl.lhs, tl.lhs, subst) &&
                fo_match(arena, pl.rhs, tl.rhs, subst)) {
                if (match_lit_backtrack(arena, pat, tgt, pi + 1, subst, steps)) return true;
            }
            subst.truncate(saved);
            // Try swapped orientation (lhs->rhs, rhs->lhs)
            if (tl.lhs != tl.rhs) {
                if (fo_match(arena, pl.lhs, tl.rhs, subst) &&
                    fo_match(arena, pl.rhs, tl.lhs, subst)) {
                    if (match_lit_backtrack(arena, pat, tgt, pi + 1, subst, steps)) return true;
                }
                subst.truncate(saved);
            }
        }
    }
    return false;
}

} // namespace

bool clause_subsumes(const FoTermArena& arena, const FoClause& c1, const FoClause& c2) {
    if (c1.lits.size() > c2.lits.size()) return false;
    if (c1.lits.empty()) return true;
    uint32_t pos1 = 0, neg1 = 0, pos2 = 0, neg2 = 0;
    for (const auto& l : c1.lits) (l.positive ? pos1 : neg1)++;
    for (const auto& l : c2.lits) (l.positive ? pos2 : neg2)++;
    if (pos1 > pos2 || neg1 > neg2) return false;

    FoSubst subst;
    uint32_t steps = 256;
    return match_lit_backtrack(arena, c1, c2, 0, subst, steps);
}

std::vector<FoLit> apply_subst_lits(FoTermArena& arena, const std::vector<FoLit>& lits, const FoSubst& subst) {
    std::vector<FoLit> out;
    out.reserve(lits.size());
    for (const FoLit& l : lits) {
        FoLit nl = l;
        nl.lhs = fo_apply_subst(arena, l.lhs, subst);
        if (l.is_eq) nl.rhs = fo_apply_subst(arena, l.rhs, subst);
        out.push_back(nl);
    }
    return out;
}

std::string lit_to_string(const FoTermArena& arena, const FoLit& lit) {
    std::ostringstream os;
    if (!lit.is_eq) {
        if (!lit.positive) os << "~";
        os << arena.to_string(lit.lhs);
    } else {
        os << arena.to_string(lit.lhs) << (lit.positive ? " = " : " != ") << arena.to_string(lit.rhs);
    }
    return os.str();
}

std::string clause_to_string(const FoTermArena& arena, const FoClause& cl) {
    if (cl.lits.empty()) return "[]";
    std::ostringstream os;
    for (size_t i = 0; i < cl.lits.size(); ++i) {
        if (i > 0) os << " | ";
        os << lit_to_string(arena, cl.lits[i]);
    }
    if (!cl.splits.empty()) {
        os << " <- {";
        for (size_t i = 0; i < cl.splits.size(); ++i) {
            if (i > 0) os << ",";
            os << cl.splits[i];
        }
        os << "}";
    }
    return os.str();
}

} // namespace helix::fo
