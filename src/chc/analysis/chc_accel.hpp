#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::chc {

struct AccelConfig {
    bool accelerate_self_loops = true;
    bool accelerate_short_cycles = true;
    uint32_t max_cycle_len = 3;           // compose simple linear cycles up to this length
    uint32_t max_accel_clauses = 32;      // cap total derived shortcut clauses added
    uint32_t max_dnf_branches = 4;        // split small top-level disjunctions when accelerating
    uint32_t max_cex_expand_nodes = 3500; // safety cap for expanding accelerated CEX nodes
    std::string sat_solver = "auto";
};

struct AccelClauseOrigin {
    uint32_t accel_clause_id = 0;         // clause ID in AccelResult::problem
    std::vector<uint32_t> cycle_clauses;  // original clause IDs in execution order
    TermVariable* iter_var = nullptr;     // positive Int step counter k >= 1 in accel clause
};

struct AccelResult {
    std::unique_ptr<ChcProblem> problem;  // copy of original problem + sound shortcut clauses
    uint32_t num_orig_clauses = 0;
    uint32_t num_accelerated = 0;
    std::vector<AccelClauseOrigin> origins;
    std::unordered_map<uint32_t, size_t> clause_to_origin; // accel_clause_id -> index in origins
};

// Sound closed-form transitive-closure acceleration for linear self-loop CHC clauses
// and short linear cycles.
//
// For constant-step linear transitions x' = x + c under convex linear guards G(x),
// emits derived shortcut clauses:
//   P(x) /\ k >= 1 /\ G(x^(0)) /\ G(x^(k-1)) => P(x + k*c)
// (strengthened to k >= 2 with step-0/step-1/step-(k-1) checks when reset variables appear
// in guards). Because every added clause is logically implied by the original clauses,
// exact satisfiability is preserved and synthesized SAT solutions require no back-translation.
class ChcAccelerator {
public:
    static AccelResult accelerate(const ChcProblem& prob,
                                  const AccelConfig& cfg = {},
                                  const TimeoutHandler* timeout = nullptr);

    // Try to accelerate a single linear self-loop Horn clause `P(b) /\ phi => P(h)`.
    // Returns 0 or more pairs of (derived shortcut clause, positive Int iteration counter k).
    static std::vector<std::pair<HornClause, TermVariable*>> accelerate_self_loop(
        const ChcProblem& prob,
        const HornClause& clause,
        const AccelConfig& cfg = {});

    // Check whether `cex` references any accelerated shortcut clause from `accel`.
    static bool cex_uses_accelerated(const AccelResult& accel,
                                     const ChcCounterexample& cex) noexcept;

    // Expand a counterexample `accel_cex` derived on `accel.problem` back into a genuine
    // counterexample using ONLY original clauses of `orig_prob`, unrolling each accelerated
    // node `k` times according to a feasible (preferably minimal) SAT assignment for `iter_var`.
    static bool expand_cex(const ChcProblem& orig_prob,
                           const AccelResult& accel,
                           const ChcCounterexample& accel_cex,
                           ChcCounterexample& out_orig_cex,
                           const TimeoutHandler* timeout = nullptr,
                           const std::string& sat_solver = "auto",
                           uint32_t max_nodes = 3500);
};

} // namespace helix::chc
