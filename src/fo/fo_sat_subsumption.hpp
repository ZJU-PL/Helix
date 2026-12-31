#pragma once

#include "fo/fo_clause.hpp"

#include <cstddef>
#include <vector>

namespace helix::fo::detail {

// Exact SAT-encoded first-order multi-literal subsumption (Vampire SATSubsumption style),
// backed by Helix's CadicalSolver.
//
// Checks whether there exists a substitution `sigma` mapping every literal of `pat`
// (respecting equality symmetry) into `tgt`.
//
// Sets `*out_incomplete = true` if candidate cap `max_candidates` was exceeded or
// SAT conflict limit tripped (always safely returns `false` when incomplete).
bool fo_sat_subsumes(const FoTermArena& arena,
                     const std::vector<FoLit>& pat,
                     const std::vector<FoLit>& tgt,
                     size_t max_candidates = 256,
                     bool* out_incomplete = nullptr);

// Exact SAT-encoded first-order multi-literal Subsumption Resolution (Vampire
// SATSubsumptionAndResolution style):
//
// Checks whether there exists a substitution `sigma`, a pattern literal index `p_res`,
// and a target literal index `t_res` such that:
//   - `pat[p_res] * sigma == negate(tgt[t_res])` (and any additional neg matches hit the
//     same `t_res`), AND
//   - every remaining literal `pat[p]` maps to some literal in `tgt \ {t_res}`.
//
// When returning `true`, `out_removed_tgt_idx` holds `t_res`, and `tgt \ {t_res}` is a
// 100% sound resolution consequence of `pat` and `tgt` (caller enforces AVATAR
// `splits_subset(pat.splits, tgt.splits)` and merges origins/proof_ids).
bool fo_sat_subsumption_resolve(const FoTermArena& arena,
                                const std::vector<FoLit>& pat,
                                const std::vector<FoLit>& tgt,
                                size_t& out_removed_tgt_idx,
                                size_t max_candidates = 256,
                                bool* out_incomplete = nullptr);

// Full multi-literal Condensation using exact SAT subsumption:
// Repeatedly checks whether some literal `i` sharing polarity/kind/head-symbol with
// another literal `j != i` can be dropped via `C * sigma <= C \ {i}`.
// Returns true iff at least one literal was removed.
bool fo_sat_condense(const FoTermArena& arena,
                     std::vector<FoLit>& lits,
                     size_t max_lits = 12);

} // namespace helix::fo::detail
