#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/opt_value.hpp"
#include "smtlib2/helix_solver.hpp"

#include <string>
#include <vector>

namespace helix::opt {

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
};

struct MaxSmtConfig {
    bool maxlex_enable = true;
    bool enable_core_rotate = true;
    bool lp_relaxation = true;
    bool elim_01 = true;
};

// Solves weighted partial MaxSMT on `base_solver` (assumed to already contain all hard
// constraints at its current scope; this function manages its own push/pop).
// `engine`: "maxres" (default stratified core-guided MaxRes with disjoint cores),
//           "rc2"    (stratified core-guided RC2 with lazy balanced Totalizers),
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
                          std::vector<ModelBuilder::FpPartialEntry>& out_fp_partials);

// Returns true if `root` mentions any FloatingPoint/RoundingMode sort or FP operator.
bool term_contains_fp(const Term* root);

// Build an exact BitVec-encoded Boolean constraint equivalent to
//   `sum_{i: !softs[i].formula} softs[i].weight <= bound` (if `!strict`)
//   or `< bound` (if `strict`), avoiding Int/Real sorts for FP/BV compatibility.
Term* build_bv_cost_bound(Theory& th,
                          const std::vector<SoftConstraint>& softs,
                          const Rational& bound,
                          bool strict);

} // namespace helix::opt
