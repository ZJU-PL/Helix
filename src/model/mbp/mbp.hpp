#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <functional>
#include <span>
#include <unordered_map>
#include <vector>

namespace helix::mbp {

enum class GenMode : uint8_t {
    DEFAULT = 0,   // multi-theory MBP (DT -> Array -> BV -> LRA/LIA)
    SUBST = 1,     // replace all elim_vars by model values
    PROJ_LOCAL = 2,// single model-true implicant cube + multi-theory MBP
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

// Projects a conjunction of literals true under `eval_fn` by eliminating Array variables
// in `elim_vars` via read-over-write normalization with model-guided index equality /
// disequality splits, store elimination, const-array evaluation, and Ackermann /
// index-equality projection.
//
// When `out_fresh_vars` and `out_fresh_vals` are non-null, fresh non-Array variables
// introduced during projection are returned there (with their model values) for downstream
// projection stages; otherwise they are eliminated internally before returning.
bool project_array_cube(
    Theory& th,
    const EvalFn& eval_fn,
    const std::vector<Term*>& literals,
    const std::vector<Term*>& elim_vars,
    std::vector<Term*>& out_literals,
    std::vector<Term*>* out_fresh_vars = nullptr,
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>* out_fresh_vals = nullptr);

// Projects a conjunction of literals true under `eval_fn` by eliminating Datatype variables
// in `elim_vars` via model-guided constructor expansion, tester & selector reduction, and
// recursive elimination of fresh non-keep fields.
//
// When `out_fresh_vars` and `out_fresh_vals` are non-null, fresh non-Datatype field
// variables introduced during expansion are returned there (with their model values) for
// downstream projection stages; otherwise they are eliminated internally before returning.
bool project_dt_cube(
    Theory& th,
    const EvalFn& eval_fn,
    const std::vector<Term*>& literals,
    const std::vector<Term*>& elim_vars,
    std::vector<Term*>& out_literals,
    std::vector<Term*>* out_fresh_vars = nullptr,
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>* out_fresh_vals = nullptr);

// Projects a conjunction of literals true under `eval_fn` by eliminating BitVec variables
// in `elim_vars` via word-level equality / bvadd / bvsub / bvnot / bvneg / bvxor / concat /
// extract inversion & substitution and unsigned/signed bound projection, with sound
// model-value fallback for nonlinear/bitwise ops.
bool project_bv_cube(
    Theory& th,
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
