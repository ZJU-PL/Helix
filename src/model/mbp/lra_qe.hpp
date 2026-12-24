#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <vector>

namespace helix::mbp {

struct LraQeBudget {
    size_t max_cubes = 64;
    size_t max_fm_constraints = 256;
    size_t max_nnf_nodes = 4096;
};

// Eliminates a subset of Real-sorted nullary constants from `exists elim_consts. body`
// using NNF conversion, equality substitution, and Fourier-Motzkin elimination.
//
// Variables that are not Real-sorted, appear nonlinearly / under opaque functions, or
// hit the work budget are left uneliminated in `out_remaining`.
// Guarantees equivalence: (exists out_remaining. result) <=> (exists elim_consts. body).
Term* eliminate_lra_exists_consts(Theory& th,
                                  Term* body,
                                  const std::vector<Term*>& elim_consts,
                                  std::vector<Term*>& out_remaining,
                                  const LraQeBudget& budget = {});

// Recursively eliminates linear real arithmetic quantifiers (ForAll and Exists,
// including nested/alternating blocks) inside-out on `formula`.
// Sets `out_changed = true` if any quantifier was eliminated or simplified.
Term* eliminate_lra_quantifiers(Theory& th,
                                Term* formula,
                                bool& out_changed,
                                const LraQeBudget& budget = {});

} // namespace helix::mbp
