#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct SpacerConfig {
    uint32_t max_level = 1000000u;
    uint32_t max_pobs = 0u;             // 0 = unlimited per frontier level
    bool use_mbp = true;
    bool use_interp_gen = true;
    bool use_ctg = true;
    uint32_t max_ctg_depth = 2;
    bool use_drift_widening = true;
    bool use_global_guidance = true;
    uint32_t gg_cluster_threshold = 3;
    uint32_t gg_max_clusters_per_rel = 64;
    uint32_t gg_max_may_pobs = 48;
    bool use_karr_invariants = true;
    std::string sat_solver = "auto";
    // Optional pre-seeded cover lemmas (rel_id -> list of lemmas over canonical_params)
    std::unordered_map<uint32_t, std::vector<Term*>> initial_lemmas;
};

struct SpacerResult {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    // Final frame lemmas per relation per level (for Fixedpoint get_num_levels / get_cover_delta)
    std::vector<std::vector<std::vector<Term*>>> frames;
    uint32_t max_level_reached = 0;
    uint32_t lemmas_learned = 0;
    std::string reason_unknown;
};

// Spacer-style Property Directed Reachability (PDR) engine over the shared ChcProblem IR,
// using persistent incremental ChcPropSolver, MIC+CTG+IUC+drift-widening generalization,
// and linear + multi-body nonlinear Model-Based Projection (helix::mbp).
class ChcSpacer {
public:
    static SpacerResult solve(const ChcProblem& prob,
                              const SpacerConfig& cfg = {},
                              const TimeoutHandler* timeout = nullptr);
};

// Persistent, resumable Spacer-PDR session preserving frames, persistent POBs,
// ReachFacts, Global Guidance clusters, and incremental SMT solvers across time slices.
class ChcSpacerSession {
public:
    ChcSpacerSession(const ChcProblem& prob, const SpacerConfig& cfg = {});
    ~ChcSpacerSession();

    ChcSpacerSession(const ChcSpacerSession&) = delete;
    ChcSpacerSession& operator=(const ChcSpacerSession&) = delete;

    // Seed additional verified cover lemmas into the live session between slices.
    // When `inductive_only` is true (default), only lemmas proven globally 1-inductive
    // modulo F[INF_LEVEL] are accepted, preventing non-inductive F[1] frame pollution.
    void add_hints(const std::unordered_map<uint32_t, std::vector<Term*>>& lemmas,
                   const TimeoutHandler* timeout = nullptr,
                   bool inductive_only = true);

    // Run or resume Spacer up to `max_level` and `max_pobs` per frontier level under `timeout`.
    SpacerResult run(uint32_t max_level,
                     uint32_t max_pobs,
                     const TimeoutHandler* timeout = nullptr);

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace helix::chc
