#pragma once

#include "opt/maxsmt.hpp"
#include "opt/opt_value.hpp"
#include "smtlib2/helix_solver.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace helix::opt {

struct OptSmtResult {
    LBool status = LBool::UNKNOWN;
    OptValue lower = OptValue::neg_inf();
    OptValue upper = OptValue::pos_inf();
    std::string reason_unknown;
    bool have_model = false;
    std::vector<std::pair<FunctionSymbol*, Term*>> const_model;
    std::string model_string;
    std::vector<ModelBuilder::FuncInterpData> func_interps;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_universes;
    std::vector<ModelBuilder::DivZeroEntry> div_zero_interps;
    std::vector<ModelBuilder::FpPartialEntry> fp_partial_interps;
    std::vector<FunctionSymbol*> unmaterialized_strings;
};

struct OptSmtConfig {
    uint32_t bisect_rounds = 64;
    int64_t timeout_ms = 0; // Cumulative wall-clock budget for this optimization call (0 = unlimited)
    int64_t rlimit = 0;     // Reproducible resource limit mirrored from OptParams (0 = unlimited)
    std::string engine = "basic"; // "basic" | "symba"
    bool capture_models = true;   // When false (and on_model unset), skip model snapshot/stringification
    OptOnModelCallback on_model;
    OptDrainExtraHardCallback drain_extra_hard;
};

// Optimizes a single Int, Real, or BitVec objective term against `s` (which already
// holds all active hard constraints at its current scope; this function manages its own
// push/pop and leaves `s` restored, except when `commit_optimal` is true and an exact
// finite optimum was attained, in which case `obj == opt_val` is asserted).
OptSmtResult optimize_objective(HelixSolver& s,
                                Term* obj,
                                bool is_max,
                                const OptSmtConfig& cfg = {},
                                bool commit_optimal = false,
                                bool pure_linear_safe = false);

// Optimizes `obj` (`is_max`) lexicographically AFTER one or more earlier objectives
// `unbounded_objs` (each `{term, goes_to_pos_inf}`) were proven unbounded (+oo / -oo):
//   L = lim_{c -> +oo} opt { obj : F and forall (u_k, pos_k), (pos_k ? u_k : -u_k) > c }.
OptSmtResult optimize_lex_after_unbounded(HelixSolver& s,
                                          std::span<const std::pair<Term*, bool>> unbounded_objs,
                                          Term* obj,
                                          bool is_max,
                                          const OptSmtConfig& cfg = {},
                                          bool commit_optimal = false);

struct BoxObjectiveSpec {
    Term* term = nullptr;
    bool is_max = true;
    bool pure_linear_safe = false;
    // Optional pre-known bound in the objective's native direction (lower bound for
    // maximize, upper bound for minimize). Symba only searches strictly past this
    // bound and skips objectives already at +/-oo.
    std::optional<OptValue> initial_bound;
};

struct BoxObjectiveResult {
    LBool status = LBool::UNKNOWN;
    OptValue lower = OptValue::neg_inf();
    OptValue upper = OptValue::pos_inf();
    std::string reason_unknown;
    OptModelSnapshot model; // per-objective optimal witness model
};

struct SymbaBoxResult {
    LBool overall = LBool::SAT;
    std::string reason_unknown;
    std::vector<BoxObjectiveResult> results;
    uint64_t resource_used = 0;
    bool have_model = false;
    std::vector<std::pair<FunctionSymbol*, Term*>> const_model;
    std::string model_string;
    std::vector<ModelBuilder::FuncInterpData> func_interps;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_universes;
    std::vector<ModelBuilder::DivZeroEntry> div_zero_interps;
    std::vector<ModelBuilder::FpPartialEntry> fp_partial_interps;
    std::vector<FunctionSymbol*> unmaterialized_strings;
};

// Symba-style cooperative multi-objective box optimizer (Li et al., POPL 2014).
// Optimizes all arithmetic (Int/Real) objectives simultaneously on a single shared solver
// using advancing disjunctions and per-branch Simplex vertex/ray jumps, falling back to
// `optimize_objective` only for BV objectives or stagnant Int/nonlinear objectives.
SymbaBoxResult optimize_box_symba(HelixSolver& s,
                                  const std::vector<BoxObjectiveSpec>& specs,
                                  const OptSmtConfig& cfg = {});

// Helpers: check whether a term or batch of assertions + objective is pure linear arithmetic
// (safe to trust Simplex unboundedness rays and exact strict infinitesimal bounds).
bool is_pure_linear_term(const Term* root);
bool is_pure_linear_problem(const std::vector<Term*>& assertions, Term* obj);

} // namespace helix::opt
