#pragma once

#include "chc/chc_clause.hpp"
#include "chc/analysis/chc_pred_store.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct RelAffineInvariant;

struct CegarConfig {
    bool use_template_interp = true;
    bool use_interval_mining = true;
    bool use_incremental_arg = true;           // Incremental local ARG invalidation on refinement
    bool use_multi_cex_refinement = true;      // Joint multi-CEX refinement on alternating paths
    bool use_disjunctive_abstraction = true;   // Bounded disjunctive abstract states on stall/oscillation
    bool force_disjunctive_abstraction = false;// Enable bounded disjunctive states from round 0
    bool use_loop_acceleration = true;         // Sound closed-form linear loop acceleration
    uint32_t max_disjuncts_per_post = 8;       // Max disjunctive cubes per post# call
    uint32_t max_disj_split_preds = 10;        // Max indeterminate predicates split per post#
    uint32_t max_multi_cex_batch = 4;          // Max CEX DAGs jointly refined in one round
    uint32_t max_iterations = 0;               // 0 = unlimited (timeout-bound)
    uint32_t max_abstract_states = 0;          // 0 = unlimited (timeout-bound)
    uint32_t max_states_per_rel = 256;
    std::string sat_solver = "auto";
    std::unordered_map<uint32_t, std::vector<Term*>> initial_preds;
    // Optional precomputed Karr affine invariants (avoids recomputing across portfolio engines)
    const std::vector<RelAffineInvariant>* precomputed_karr = nullptr;
};

struct CegarResult {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t refinements = 0;
    uint32_t total_preds = 0;
    uint32_t states_explored = 0;
    uint32_t incremental_invalidations = 0;
    uint32_t states_preserved = 0;
    uint32_t disjunctive_splits = 0;
    uint32_t multi_cex_refinements = 0;
    uint32_t accel_clauses_added = 0;
    std::string reason_unknown;
    // Compact newly-refined predicates discovered during CEGAR (for cross-engine sharing)
    std::unordered_map<uint32_t, std::vector<Term*>> discovered_preds;
};

class ChcCegar {
public:
    static CegarResult solve(const ChcProblem& prob,
                             const CegarConfig& cfg = {},
                             const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
