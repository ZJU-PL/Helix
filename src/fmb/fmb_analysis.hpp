#pragma once

#include "fmb/fmb_problem.hpp"
#include "fmb/fmb_types.hpp"

namespace helix::fmb {

// Runs Vampire-style SortInference (Union-Find subsort splitting), Claessen SAT-based
// Monotonicity analysis (using CadicalSolver), and constant disequality clique lower bounds.
FmbSignature analyze_fmb_signature(const FmbProblem& prob, const FmbConfig& cfg, FmbStats& stats);

} // namespace helix::fmb
