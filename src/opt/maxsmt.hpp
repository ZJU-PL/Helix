#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/opt_value.hpp"
#include "smtlib2/helix_solver.hpp"

#include <cstdint>
#include <functional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace helix::opt {

struct OptModelSnapshot {
    bool available = false;
    std::vector<std::pair<FunctionSymbol*, Term*>> const_interps;
    std::string model_string;
    std::vector<ModelBuilder::FuncInterpData> func_interps;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_universes;
    std::vector<ModelBuilder::DivZeroEntry> div_zero_interps;
    std::vector<ModelBuilder::FpPartialEntry> fp_partial_interps;
    std::vector<FunctionSymbol*> unmaterialized_strings;
};

using OptOnModelCallback = std::function<void(const OptModelSnapshot&)>;
using OptDrainExtraHardCallback = std::function<std::vector<Term*>()>;

struct SoftConstraint {
    Term* formula = nullptr;
    Rational weight = Rational::one();
};

struct MaxSmtResult {
    LBool status = LBool::UNKNOWN;
    OptValue lower = OptValue::zero(); // proven minimum total penalty
    OptValue upper = OptValue::zero(); // best feasible total penalty
    std::string reason_unknown;
    // Snapshot of the optimal model values for all user-declared nullary constants
    // (plus full model builder string & raw term valuations copied from the winning solver).
    std::vector<std::pair<FunctionSymbol*, Term*>> const_model;
    std::string model_string;
    std::vector<ModelBuilder::FuncInterpData> func_interps;
    std::vector<std::pair<Sort*, std::vector<Term*>>> sort_universes;
    std::vector<ModelBuilder::DivZeroEntry> div_zero_interps;
    std::vector<ModelBuilder::FpPartialEntry> fp_partial_interps;
    std::vector<FunctionSymbol*> unmaterialized_strings;
};

struct MaxSmtConfig {
    bool maxlex_enable = true;
    bool enable_core_rotate = true;
    bool lp_relaxation = true;
    uint64_t lp_relaxation_rlimit = 1000000;
    bool elim_01 = true;
    bool enable_sat = true;
    bool enable_lns = false;
    uint32_t lns_conflicts = 1000;
    bool enable_sls = false;
    bool incremental = false;
    bool preserve_clauses = false; // Keep conservative aux definitions/clauses in base_solver (Z3 scoped_lex=false)
    std::string sat_solver = "auto";
    std::string sat_profile = "default";
    int64_t timeout_ms = 0;
    int64_t rlimit = 0;
    int64_t random_seed = 0;
    OptOnModelCallback on_model;
    OptDrainExtraHardCallback drain_extra_hard;
};

// Solves weighted partial MaxSMT on `base_solver` (assumed to already contain all hard
// constraints at its current scope; this function manages its own push/pop).
// `engine`: "maxres" (default stratified core-guided MaxRes with disjoint cores),
//           "rc2"    (stratified core-guided RC2 with lazy balanced Totalizers + core exhaustion),
//           "maxresw" (weighted MaxRes without weight splitting duplication),
//           "maxres-bin" (binary core encoding MaxRes),
//           "rc2bin" (hybrid binary MaxRes + Totalizer),
//           "pd-maxres" (primal-dual MaxRes with correction-set pivoting),
//        or "linear" (exact linear cost search).
// Evaluates violation cost on original `softs` so every reported model is verified.
MaxSmtResult solve_maxsmt(HelixSolver& base_solver,
                          const std::vector<SoftConstraint>& softs,
                          std::string_view engine = "maxres",
                          bool commit_optimal = false,
                          const OptValue* max_cost_bound = nullptr,
                          const MaxSmtConfig& cfg = {});

// Helper: snapshot model state from a satisfiable HelixSolver.
void capture_solver_model(HelixSolver& s,
                          std::vector<std::pair<FunctionSymbol*, Term*>>& out_consts,
                          std::string& out_model_str,
                          std::vector<ModelBuilder::FuncInterpData>& out_fis,
                          std::vector<std::pair<Sort*, std::vector<Term*>>>& out_univs,
                          std::vector<ModelBuilder::DivZeroEntry>& out_dz,
                          std::vector<ModelBuilder::FpPartialEntry>& out_fp_partials,
                          std::vector<FunctionSymbol*>& out_unmat_strings);

OptModelSnapshot capture_solver_model_snapshot(HelixSolver& s);

// Returns true if `root` mentions any FloatingPoint/RoundingMode sort or FP operator.
bool term_contains_fp(const Term* root);

// Returns true if the assertions + softs are pure BV/FP/Bool (so BitVec cost encoding
// keeps solving inside BvTheory instead of introducing Int/Real and kicking out to DPLLEngine).
bool terms_use_bv_cost(const Theory& th,
                       std::span<Term* const> assertions,
                       const std::vector<SoftConstraint>& softs);

// Build an exact BitVec-encoded Boolean constraint equivalent to
//   `sum_{i: !softs[i].formula} softs[i].weight <= bound` (if `!strict`)
//   or `< bound` (if `strict`), avoiding Int/Real sorts for BV/FP compatibility.
Term* build_bv_cost_bound(Theory& th,
                          const std::vector<SoftConstraint>& softs,
                          const Rational& bound,
                          bool strict);

} // namespace helix::opt
