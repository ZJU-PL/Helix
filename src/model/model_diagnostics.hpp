#pragma once

#include "logic/script.hpp"
#include "logic/term.hpp"
#include "option/option_map.hpp"

#include <memory>
#include <span>
#include <string>
#include <unordered_set>
#include <vector>

namespace helix {

class HelixSolver;

// Returns true iff `t` is a concrete closed SMT-LIB value term containing no
// internal model-domain elements (@k), free variables, or non-constructor
// uninterpreted function symbols.
bool is_closed_model_value(const Term* t);

// Build a blocking formula excluding the current model of `solver`.
// - BlockModelsMode::LITERALS: extracts a prime implicant of assertion literals
//   holding in the current model (excluding top-level unit literals and
//   substitution-implied redundant literals).
// - BlockModelsMode::VALUES: blocks concrete value assignments (and same-sort
//   equality/disequality arrangements for non-closed uninterpreted domain
//   elements) over `exprs_to_block` (or relevant symbols when empty).
Term* compute_model_blocker(HelixSolver& solver,
                            const std::vector<Term*>& assertions,
                            const std::vector<Term*>& assumptions,
                            BlockModelsMode mode,
                            std::span<Term* const> exprs_to_block = {});

// Compute a minimal set of declared uninterpreted function symbols whose model
// interpretations suffice to satisfy `assertions` (and `assumptions`).
// - ModelCoresMode::SIMPLE: substitution-minimization relevance core.
// - ModelCoresMode::NON_IMPLIED: SIMPLE + fixed-point implied-variable pruning.
std::unordered_set<FunctionSymbol*> compute_model_core_symbols(
    HelixSolver& solver,
    const std::vector<Term*>& assertions,
    const std::vector<Term*>& assumptions,
    ModelCoresMode mode);

// Format an SMT-LIB 2 model restricted to the computed model core.
std::string format_model_core_string(HelixSolver& solver,
                                     const std::vector<Term*>& assertions,
                                     const std::vector<Term*>& assumptions,
                                     ModelCoresMode mode);

// Model-guided hitting-set timeout core computation.
// Runs bounded sub-solvers under `:timeout-core-timeout` ms to isolate:
// - LBool::SAT (storing a model-providing sub-solver in `out_model_solver`),
// - LBool::UNSAT (minimal unsatisfiable subset in `result.core`), or
// - LBool::UNKNOWN with ReasonUnknown::TIMEOUT (minimal timeout-inducing subset).
TimeoutCoreResult compute_timeout_core(
    HelixSolver& solver,
    const std::vector<Term*>& assertions,
    const std::vector<std::string>& assertion_names,
    std::span<Term* const> assumptions,
    std::unique_ptr<HelixSolver>& out_model_solver);

// Clone a ground value term from another Theory instance into `dst_th`,
// preserving internal model-domain values (@k) as well as concrete constants.
Term* clone_value_term(Theory& dst_th, Term* src_val);

} // namespace helix
