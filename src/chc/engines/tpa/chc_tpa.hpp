#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>

namespace helix::chc {

// =========================================================================
// Binary Transition Power Abstraction (TPA) Engine
// =========================================================================

struct TpaConfig {
    uint32_t max_level = 60u;           // Covers transition depths up to 2^max_level
    uint32_t max_refinements = 0u;      // Cap total abstraction refinements (0 = unlimited)
    uint32_t max_lemmas_per_level = 96; // Cap learned conjuncts per level
    uint32_t max_cex_steps = 4094;      // Max concrete CEX steps (within verifier node cap)
    bool inline_chains = true;          // Prune dead relations and inline acyclic helpers / linear chains
    bool use_karr_invariants = true;    // Seed Houdini-verified affine/interval invariants
    bool use_mbp = true;                // Generalize intermediate states via MBP
    bool verify_solution = true;        // Independently verify SAT/UNSAT via ChcVerifier
    std::string sat_solver = "auto";
};

struct TpaResult {
    LBool status = LBool::UNKNOWN; // SAT = safe (verified invariant), UNSAT = verified CEX
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t max_level_reached = 0;
    uint32_t refinements = 0;
    uint32_t power_lemmas = 0;
    std::string reason_unknown;
};

// Binary Transition Power Abstraction engine for linear transition-system CHCs over
// LRA, LIA, and Bool. Lazily computes over-approximations R_k(x, x') >= T^{<= 2^k}(x, x')
// using Craig interpolation and MBP midpoint generalization, jumping exponentially across
// deep state spaces and extracting verified 1-inductive invariants upon fixedpoint.
class ChcTpa {
public:
    static TpaResult solve(const ChcProblem& prob,
                           const TpaConfig& cfg = {},
                           const TimeoutHandler* timeout = nullptr);
};

// Persistent, resumable Split-TPA session preserving LinearTS lowering, Houdini auxiliary
// invariants, unary/binary power abstractions (U_k / E_k), and incremental solvers across slices.
class ChcTpaSession {
public:
    ChcTpaSession(const ChcProblem& prob, const TpaConfig& cfg = {});
    ~ChcTpaSession();

    ChcTpaSession(const ChcTpaSession&) = delete;
    ChcTpaSession& operator=(const ChcTpaSession&) = delete;

    // Run or resume Split-TPA up to `max_level` and `max_refinements` under `timeout`.
    TpaResult run(uint32_t max_level,
                  uint32_t max_refinements,
                  const TimeoutHandler* timeout = nullptr);

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace helix::chc
