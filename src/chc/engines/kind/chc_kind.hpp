#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>

namespace helix::chc {

// =========================================================================
// k-Induction Engine for Linear Transition-System CHCs
// =========================================================================

struct KindConfig {
    uint32_t max_k = 1000000u;
    bool use_karr_invariants = true;
    bool use_interval_bounds = true;
    bool use_simple_path = false;
    bool use_inductive_strengthening = true;
    bool use_cti_strengthening = true; // Incremental CTI 1-step relative-induction lemmas (PD-KIND)
    bool use_mbp_synthesis = true;     // MBP/QE-assisted k-step 1-inductive invariant synthesis
    bool inline_chains = true;         // Prune dead relations and inline acyclic helpers / linear chains
    bool verify_solution = true;
    std::string sat_solver = "auto";
};

struct KindResult {
    LBool status = LBool::UNKNOWN; // SAT = safe (verified invariant), UNSAT = verified CEX
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t k_reached = 0;
    uint32_t aux_invariants_used = 0;
    std::string reason_unknown;
};

// Incremental k-induction engine for linear transition-system CHCs (1-relation self-loops
// and linear multi-relation chains/cycles over LRA, LIA, BV, and Bool), optionally
// strengthened with Houdini-verified Karr affine invariants and interval bounds.
// Synthesizes genuine 1-inductive invariants for both k == 1 and k > 1 and independently
// verifies every SAT solution and UNSAT counterexample via ChcVerifier.
class ChcKind {
public:
    static KindResult solve(const ChcProblem& prob,
                            const KindConfig& cfg = {},
                            const TimeoutHandler* timeout = nullptr);
};

// Persistent, resumable k-induction session preserving LinearTS lowering, Houdini auxiliary
// invariants, incrementally unrolled BMC/Induction solvers, and PD-KIND frames across slices.
class ChcKindSession {
public:
    ChcKindSession(const ChcProblem& prob, const KindConfig& cfg = {});
    ~ChcKindSession();

    ChcKindSession(const ChcKindSession&) = delete;
    ChcKindSession& operator=(const ChcKindSession&) = delete;

    // Run or resume k-induction up to depth `max_k` under `timeout`.
    KindResult run(uint32_t max_k, const TimeoutHandler* timeout = nullptr);

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace helix::chc
