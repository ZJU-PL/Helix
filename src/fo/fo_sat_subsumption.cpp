#include "fo/fo_sat_subsumption.hpp"

#include "sat/cadical_solver.hpp"

#include <algorithm>
#include <cstdint>
#include <utility>
#include <vector>

namespace helix::fo::detail {

namespace {

using SortedBindings = std::vector<std::pair<FoTermId, FoTermId>>;

struct MatchCand {
    uint32_t pat_idx = 0;
    uint32_t tgt_idx = 0;
    bool is_neg_match = false; // true iff matching pat[p] against ~tgt[t]
    SortedBindings bindings;
    int32_t sat_var = 0;
};

SortedBindings extract_sorted_bindings(const FoSubst& sub) {
    SortedBindings b;
    b.reserve(sub.size());
    sub.for_each([&](FoTermId v, FoTermId val) { b.emplace_back(v, val); });
    std::sort(b.begin(), b.end(), [](const auto& x, const auto& y) { return x.first < y.first; });
    return b;
}

// Matching treats variables of `tgt` as rigid constants, so two substitutions `a` and `b`
// are simultaneously compatible iff every shared pattern variable maps to the same term.
bool bindings_compatible(const SortedBindings& a, const SortedBindings& b) noexcept {
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i].first < b[j].first) {
            ++i;
        } else if (b[j].first < a[i].first) {
            ++j;
        } else {
            if (a[i].second != b[j].second) return false;
            ++i;
            ++j;
        }
    }
    return true;
}

bool lit_head_compatible(const FoTermArena& arena, const FoLit& pl, const FoLit& tl) noexcept {
    if (pl.is_eq != tl.is_eq) return false;
    if (!pl.is_eq) {
        return arena.sym_of(pl.lhs) == arena.sym_of(tl.lhs);
    }
    return true;
}

void collect_pair_matches(const FoTermArena& arena,
                          const FoLit& pl,
                          const FoLit& tl,
                          uint32_t pi,
                          uint32_t ti,
                          bool is_neg_match,
                          std::vector<MatchCand>& out,
                          size_t max_candidates,
                          bool& hit_cap) {
    if (!lit_head_compatible(arena, pl, tl)) return;
    if (!pl.is_eq) {
        FoSubst sub;
        if (fo_match(arena, pl.lhs, tl.lhs, sub)) {
            if (out.size() >= max_candidates) {
                hit_cap = true;
                return;
            }
            out.push_back(MatchCand{pi, ti, is_neg_match, extract_sorted_bindings(sub), 0});
        }
        return;
    }
    // Equality literal: try direct orientation, then swapped orientation when distinct.
    FoSubst sub1;
    if (fo_match(arena, pl.lhs, tl.lhs, sub1) && fo_match(arena, pl.rhs, tl.rhs, sub1)) {
        if (out.size() >= max_candidates) {
            hit_cap = true;
            return;
        }
        out.push_back(MatchCand{pi, ti, is_neg_match, extract_sorted_bindings(sub1), 0});
    }
    if (tl.lhs != tl.rhs) {
        FoSubst sub2;
        if (fo_match(arena, pl.lhs, tl.rhs, sub2) && fo_match(arena, pl.rhs, tl.lhs, sub2)) {
            if (out.size() >= max_candidates) {
                hit_cap = true;
                return;
            }
            out.push_back(MatchCand{pi, ti, is_neg_match, extract_sorted_bindings(sub2), 0});
        }
    }
}

void add_clause2(CadicalSolver& sat, int32_t a, int32_t b) {
    sat.add(a);
    sat.add(b);
    sat.add(0);
}

void add_clause_vec(CadicalSolver& sat, const std::vector<int32_t>& lits) {
    for (int32_t l : lits) sat.add(l);
    sat.add(0);
}

// Fast exact compatibility check when every pattern literal has exactly 1 candidate.
bool unique_cands_compatible(const std::vector<MatchCand>& cands) noexcept {
    for (size_t i = 0; i < cands.size(); ++i) {
        for (size_t j = i + 1; j < cands.size(); ++j) {
            if (!bindings_compatible(cands[i].bindings, cands[j].bindings)) return false;
        }
    }
    return true;
}

bool lit_can_match_target_shape(const FoTermArena& arena, const FoLit& a, const FoLit& b) noexcept {
    if (a.positive != b.positive || a.is_eq != b.is_eq) return false;
    if (!a.is_eq) return arena.sym_of(a.lhs) == arena.sym_of(b.lhs);
    return true;
}

} // namespace

bool fo_sat_subsumes(const FoTermArena& arena,
                     const std::vector<FoLit>& pat,
                     const std::vector<FoLit>& tgt,
                     size_t max_candidates,
                     bool* out_incomplete) {
    if (out_incomplete) *out_incomplete = false;
    if (pat.empty()) return true;
    if (tgt.empty()) return false;

    std::vector<MatchCand> cands;
    std::vector<std::vector<uint32_t>> by_pat(pat.size());
    bool hit_cap = false;

    for (uint32_t pi = 0; pi < pat.size(); ++pi) {
        const FoLit& pl = pat[pi];
        const size_t before = cands.size();
        for (uint32_t ti = 0; ti < tgt.size(); ++ti) {
            const FoLit& tl = tgt[ti];
            if (pl.positive != tl.positive || pl.is_eq != tl.is_eq) continue;
            collect_pair_matches(arena, pl, tl, pi, ti, /*is_neg_match=*/false,
                                 cands, max_candidates, hit_cap);
            if (hit_cap) {
                if (out_incomplete) *out_incomplete = true;
                return false;
            }
        }
        if (cands.size() == before) return false; // Unmatched pattern literal
        by_pat[pi].reserve(cands.size() - before);
        for (size_t k = before; k < cands.size(); ++k) {
            by_pat[pi].push_back(static_cast<uint32_t>(k));
        }
    }

    // Direct O(P^2 * V) fast path when every pattern literal has a unique match.
    if (cands.size() == pat.size()) {
        return unique_cands_compatible(cands);
    }

    // Encode into CaDiCaL:
    //   1. Coverage: for each pattern literal p, at least one candidate m_{p,*} is true.
    //   2. Consistency: pairwise conflict clauses for incompatible variable bindings across p1 != p2.
    CadicalSolver sat;
    sat.set_conflict_limit(2048);
    for (MatchCand& c : cands) c.sat_var = sat.new_var();

    std::vector<int32_t> cover;
    for (uint32_t pi = 0; pi < pat.size(); ++pi) {
        cover.clear();
        for (uint32_t ci : by_pat[pi]) cover.push_back(cands[ci].sat_var);
        add_clause_vec(sat, cover);
    }
    for (size_t i = 0; i < cands.size(); ++i) {
        if (cands[i].bindings.empty()) continue;
        for (size_t j = i + 1; j < cands.size(); ++j) {
            if (cands[i].pat_idx == cands[j].pat_idx) continue;
            if (cands[j].bindings.empty()) continue;
            if (!bindings_compatible(cands[i].bindings, cands[j].bindings)) {
                add_clause2(sat, -cands[i].sat_var, -cands[j].sat_var);
            }
        }
    }

    const int res = sat.solve();
    if (res == 10) return true;
    if (res == 0 && out_incomplete) *out_incomplete = true;
    return false;
}

bool fo_sat_subsumption_resolve(const FoTermArena& arena,
                                const std::vector<FoLit>& pat,
                                const std::vector<FoLit>& tgt,
                                size_t& out_removed_tgt_idx,
                                size_t max_candidates,
                                bool* out_incomplete) {
    if (out_incomplete) *out_incomplete = false;
    out_removed_tgt_idx = tgt.size();
    if (pat.size() < 2 || tgt.size() < 2 || pat.size() > tgt.size()) return false;

    std::vector<MatchCand> cands;
    std::vector<std::vector<uint32_t>> by_pat(pat.size());
    std::vector<uint32_t> neg_cands;
    bool hit_cap = false;

    for (uint32_t pi = 0; pi < pat.size(); ++pi) {
        const FoLit& pl = pat[pi];
        const size_t before = cands.size();
        for (uint32_t ti = 0; ti < tgt.size(); ++ti) {
            const FoLit& tl = tgt[ti];
            if (pl.is_eq != tl.is_eq) continue;
            const bool is_neg = (pl.positive != tl.positive);
            collect_pair_matches(arena, pl, tl, pi, ti, is_neg, cands, max_candidates, hit_cap);
            if (hit_cap) {
                if (out_incomplete) *out_incomplete = true;
                return false;
            }
        }
        if (cands.size() == before) return false; // Pattern literal cannot match positively OR negatively
        by_pat[pi].reserve(cands.size() - before);
        for (size_t k = before; k < cands.size(); ++k) {
            by_pat[pi].push_back(static_cast<uint32_t>(k));
            if (cands[k].is_neg_match) neg_cands.push_back(static_cast<uint32_t>(k));
        }
    }

    if (neg_cands.empty()) return false;

    // Encode into CaDiCaL:
    //   1. Coverage: every pat[p] matches at least one tgt[t] (positively or negatively).
    //   2. Resolution trigger: at least one negative match is selected.
    //   3. Single resolved target: all selected negative matches target the SAME tgt index t_res.
    //      (Sound even if multiple pat literals collapse onto ~tgt[t_res] under sigma!)
    //   4. Disjointness: no positive match may reuse the resolved target index t_res.
    //   5. Substitution consistency: incompatible variable bindings across p1 != p2 cannot coexist.
    CadicalSolver sat;
    sat.set_conflict_limit(2048);
    for (MatchCand& c : cands) c.sat_var = sat.new_var();

    std::vector<int32_t> cover;
    for (uint32_t pi = 0; pi < pat.size(); ++pi) {
        cover.clear();
        for (uint32_t ci : by_pat[pi]) cover.push_back(cands[ci].sat_var);
        add_clause_vec(sat, cover);
    }

    cover.clear();
    cover.reserve(neg_cands.size());
    for (uint32_t ni : neg_cands) cover.push_back(cands[ni].sat_var);
    add_clause_vec(sat, cover);

    // Pairwise constraints between negative matches on different targets.
    for (size_t a = 0; a < neg_cands.size(); ++a) {
        const MatchCand& ca = cands[neg_cands[a]];
        for (size_t b = a + 1; b < neg_cands.size(); ++b) {
            const MatchCand& cb = cands[neg_cands[b]];
            if (ca.tgt_idx != cb.tgt_idx) {
                add_clause2(sat, -ca.sat_var, -cb.sat_var);
            }
        }
    }

    // Disallow mixing a negative match on t and a positive match on the same t.
    for (uint32_t ni : neg_cands) {
        const MatchCand& cn = cands[ni];
        for (const MatchCand& cp : cands) {
            if (!cp.is_neg_match && cp.tgt_idx == cn.tgt_idx) {
                add_clause2(sat, -cn.sat_var, -cp.sat_var);
            }
        }
    }

    // Variable binding conflicts across distinct pattern literals.
    for (size_t i = 0; i < cands.size(); ++i) {
        if (cands[i].bindings.empty()) continue;
        for (size_t j = i + 1; j < cands.size(); ++j) {
            if (cands[i].pat_idx == cands[j].pat_idx) continue;
            if (cands[j].bindings.empty()) continue;
            if (!bindings_compatible(cands[i].bindings, cands[j].bindings)) {
                add_clause2(sat, -cands[i].sat_var, -cands[j].sat_var);
            }
        }
    }

    const int res = sat.solve();
    if (res == 10) {
        for (uint32_t ni : neg_cands) {
            if (sat.value(cands[ni].sat_var) > 0) {
                out_removed_tgt_idx = cands[ni].tgt_idx;
                return true;
            }
        }
        return false;
    }
    if (res == 0 && out_incomplete) *out_incomplete = true;
    return false;
}

bool fo_sat_condense(const FoTermArena& arena,
                     std::vector<FoLit>& lits,
                     size_t max_lits) {
    if (lits.size() < 2 || lits.size() > max_lits) return false;
    bool any_removed = false;
    bool progress = true;
    while (progress && lits.size() >= 2) {
        progress = false;
        std::vector<FoLit> sub_tgt;
        sub_tgt.reserve(lits.size() - 1);
        for (size_t i = 0; i < lits.size(); ++i) {
            // Skip unless another literal shares polarity/kind/head-symbol.
            bool has_partner = false;
            for (size_t j = 0; j < lits.size(); ++j) {
                if (i != j && lit_can_match_target_shape(arena, lits[i], lits[j])) {
                    has_partner = true;
                    break;
                }
            }
            if (!has_partner) continue;

            sub_tgt.clear();
            for (size_t k = 0; k < lits.size(); ++k) {
                if (k != i) sub_tgt.push_back(lits[k]);
            }
            if (fo_sat_subsumes(arena, lits, sub_tgt)) {
                lits = std::move(sub_tgt);
                any_removed = true;
                progress = true;
                break;
            }
        }
    }
    return any_removed;
}

} // namespace helix::fo::detail
