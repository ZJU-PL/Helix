#pragma once

#include "chc/chc_clause.hpp"
#include "chc/engines/spacer/chc_prop_solver.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <vector>

namespace helix::chc {

// Fast algebraic Farkas / IUC generalization helpers for ChcSpacer:
//  1) Split Int/Real equalities `(= a b)` in UNSAT cores into `(<= a b) /\ (>= a b)` before MIC
//     so MIC can generalize `x != c` into single half-spaces `x > c` or `x < c` in one step.
//  2) Re-merge surviving opposite half-spaces `(<= a b) /\ (>= a b)` back into `(= a b)`.
//  3) Synthesize Farkas linear-combination half-spaces (all-sum, variable-eliminating Fourier-Motzkin
//     pairs, and small positive pairs/triples) verified via persistent ChcPropSolver.
//  4) Weaken Int half-space bounds (`e <= rhs` -> `e <= rhs'`, rhs' > rhs) toward 0 / -1 / larger
//     inductive thresholds (exact inductive-gen weakening).

struct FarkasIucOutcome {
    std::vector<Term*> lits;
    uint32_t block_level = 0;
    bool improved = false;
    uint32_t farkas_hits = 0;
    uint32_t weaken_hits = 0;
};

// Expand Int/Real equalities `(= a b)` into `(<= a b)` and `(>= a b)` prior to MIC.
std::vector<Term*> split_arith_equalities_for_mic(Theory& th, const std::vector<Term*>& core_lits);

// Collapse any surviving matched `(<= a b)` and `(>= a b)` pairs back into `(= a b)`.
void remerge_arith_equalities_after_mic(Theory& th, std::vector<Term*>& lits);

// Collect sorted unique integer constants appearing in `prob` (capped at `max_consts`)
// to guide inductive bound weakening on state-machine / protocol CHCs (e.g. exact thresholds).
std::vector<BigInt> collect_problem_int_constants(const ChcProblem& prob, size_t max_consts = 256);

// Collect sorted unique Rational constants (Int + Real) appearing in `prob` (capped at `max_consts`)
// to guide full Spacer `expand_bnd` generalization over Int & Real inequalities.
std::vector<Rational> collect_problem_rational_constants(const ChcProblem& prob, size_t max_consts = 128);

// Attempt Farkas linear-combination compression and inductive bound weakening on MIC-reduced
// cube literals `mic_lits` blocked at `body_lvl` with current block level `cur_lvl`.
FarkasIucOutcome generalize_farkas_and_weaken(Theory& th,
                                              ChcPropSolver& prop,
                                              const ChcProblem& prob,
                                              uint32_t rel_id,
                                              uint32_t body_lvl,
                                              const std::vector<Term*>& mic_lits,
                                              uint32_t cur_lvl,
                                              const TimeoutHandler* timeout = nullptr,
                                              const std::vector<BigInt>* problem_consts = nullptr,
                                              bool enable_farkas = true,
                                              const std::vector<Rational>* expand_bnd_consts = nullptr,
                                              bool enable_expand_bnd = false);

} // namespace helix::chc
