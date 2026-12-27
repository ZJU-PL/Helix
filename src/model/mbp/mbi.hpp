#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "model/mbp/mbp.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <vector>

namespace helix::mbp {

enum class MbiStatus : uint8_t {
    INTERPOLATED = 0, // Found sound Craig interpolant I: A => I, I /\ B => false, vars(I) <= shared
    SAT          = 1, // A /\ B is satisfiable (no interpolant exists)
    UNKNOWN      = 2, // Iteration/timeout/theory limit reached
};

struct MbiConfig {
    uint32_t max_iters = 24;
    uint32_t max_disjuncts = 12;
    uint32_t max_core_minimize_lits = 10;
    bool use_dual_implicant = true;  // Shrink model implicant via dual solver on !A before MBP
    bool reverse_polarity = false;   // Interpolate (B, A) and negate -> CNF clause conjunction
    bool verify_interpolant = false; // Optional extra SMT check of A => I and I /\ B => false
    std::string sat_solver = "auto";
};

struct MbiResult {
    MbiStatus status = MbiStatus::UNKNOWN;
    Term* interpolant = nullptr;
    uint32_t iterations = 0;
};

// Theory-agnostic Model-Based Interpolation (MBI) over Helix's multi-theory MBP
// (LIA, LRA, BV, Array, Datatype, Bool).
//
// Shared vocabulary is specified via `shared_vars` (TermVariable* interface, e.g., CHC/QE)
// and/or `shared_consts` (0-ary uninterpreted ground Term* constants, e.g., general SMT).
// If both are empty, the shared vocabulary is computed automatically as the intersection of
// free TermVariables and 0-ary uninterpreted constants occurring in both `formula_a` and `formula_b`.
//
// Guarantee on MbiStatus::INTERPOLATED:
//   (1) formula_a => result.interpolant
//   (2) result.interpolant /\ formula_b is UNSAT
//   (3) result.interpolant only mentions symbols in the shared vocabulary (+ interpreted symbols).
MbiResult compute_mbi_interpolant(Theory& th,
                                  Term* formula_a,
                                  Term* formula_b,
                                  std::span<TermVariable* const> shared_vars = {},
                                  std::span<Term* const> shared_consts = {},
                                  const MbiConfig& cfg = {},
                                  const TimeoutHandler* timeout = nullptr);

} // namespace helix::mbp
