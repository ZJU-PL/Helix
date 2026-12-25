#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/maxsmt.hpp"

#include <span>
#include <vector>

namespace helix::opt {

// Returns true iff all hard assertions and soft constraints are purely propositional
// (Bool-sorted formulas using standard Boolean connectives and PB operators
// at-most / at-least / pble / pbge / pbeq, with no arithmetic/BV/FP/UF/Array/DT/quantifiers).
bool is_pure_propositional_problem(std::span<Term* const> hard_constraints,
                                   const std::vector<SoftConstraint>& softs);

// Solves a pure propositional / PB weighted partial MaxSAT problem directly on
// Helix's external SAT backend (CaDiCaL / Kissat / CryptoMiniSat) with:
//   - native Tseitin & PB-to-SAT encoding (Totalizers + exact BigInt binary adders)
//   - elim-01, primal & dual mutex preprocessing, generalized LP relaxation + rounding seed
//   - hardening, disjoint-core batching, RC2 core exhaustion, real core rotation
//   - engines: maxres, rc2, maxresw, maxres-bin, rc2bin, pd-maxres, linear
//   - optional LNS (with CaDiCaL phase saving & conflict limits) and SLS local search
//   - incremental on_model callbacks (setting `out_fallback_to_smt = true` if a callback
//     injects a non-propositional constraint)
MaxSmtResult solve_sat_maxsmt(Theory& th,
                              std::span<Term* const> hard_constraints,
                              const std::vector<SoftConstraint>& raw_softs,
                              std::string_view engine,
                              const MaxSmtConfig& cfg,
                              bool& out_fallback_to_smt,
                              std::vector<Term*>& out_extra_hard);

// Pure propositional / PB feasibility check (with optional assumptions and UNSAT core extraction)
// directly on Helix's external SAT backend.
struct SatFeasibilityResult {
    LBool status = LBool::UNKNOWN;
    std::string reason_unknown;
    OptModelSnapshot model;
    std::vector<Term*> unsat_assumptions;
};

SatFeasibilityResult solve_sat_feasibility(Theory& th,
                                           std::span<Term* const> hard_constraints,
                                           std::span<Term* const> assumptions,
                                           std::string_view sat_solver,
                                           std::string_view sat_profile,
                                           int64_t timeout_ms);

} // namespace helix::opt
