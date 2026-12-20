#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <functional>
#include <span>
#include <vector>

namespace helix::mbp {

enum class GenMode : uint8_t {
    DEFAULT = 0,   // substitution for discrete vars, local MBP for arithmetic
    SUBST = 1,     // replace all elim_vars by model values
    PROJ_LOCAL = 2,// single model-true implicant cube + LRA/LIA MBP
    PROJ_WIDE = 3, // SAT-guided enumeration of model-true Boolean cubes + union of MBPs
};

using EvalFn = std::function<Term*(Term*)>;

// Projects a conjunction of LRA literals true under `eval_fn` by eliminating `elim_vars`
// using Gaussian elimination, cheap Fourier-Motzkin, and sound model-guided Virtual Term
// Substitution.
//
// Returns false if any literal contains unsupported nonlinear/non-arithmetic terms
// referencing `elim_vars`.
bool project_lra_cube(Theory& th,
                      const EvalFn& eval_fn,
                      const std::vector<Term*>& literals,
                      const std::vector<Term*>& elim_vars,
                      std::vector<Term*>& out_literals);

// Projects a conjunction of LIA / Presburger literals true under `eval_fn` by eliminating
// `elim_vars` using Cooper's algorithm with exact divisibility constraints.
//
// Supports =, !=, <=, <, >=, >, (_ divisible k), and (not (_ divisible k)).
// Returns false if any literal contains unsupported constructs referencing `elim_vars`.
bool project_lia_cube(Theory& th,
                      const EvalFn& eval_fn,
                      const std::vector<Term*>& literals,
                      const std::vector<Term*>& elim_vars,
                      std::vector<Term*>& out_literals);

// Extracts a single model-true implicant cube from `formulas`.
bool collect_implicant_cube(Theory& th,
                            const EvalFn& eval_fn,
                            std::span<Term* const> formulas,
                            std::vector<Term*>& out_literals);

// Model generalization: given `M |= /\_i formulas[i]`, produces a formula `G(x)` over
// non-eliminated variables such that:
//   (1) M |= G(x)
//   (2) G(x) => exists elim_vars. /\_i formulas[i]
Term* generalize_model(Theory& th,
                       const EvalFn& eval_fn,
                       std::span<Term* const> formulas,
                       std::span<Term* const> elim_vars,
                       GenMode mode = GenMode::DEFAULT,
                       uint32_t cube_budget = 16);

} // namespace helix::mbp
