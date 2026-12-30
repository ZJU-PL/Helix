#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>

namespace helix::chc {

struct SymexConfig {
    uint32_t max_depth = 0;             // 0 = unlimited
    uint32_t max_states = 0;            // 0 = unlimited
    uint32_t max_states_per_rel = 0;    // 0 = unlimited
    int64_t timeout_ms = 0;             // 0 = governed by parent_timeout
    bool use_dfs = false;
    bool enable_subsumption = true;
    bool use_loop_acceleration = false; // Sound closed-form linear loop acceleration (with CEX back-expansion)
    std::string sat_solver = "auto";
};

struct SymexResult {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t states_explored = 0;
    uint32_t max_depth_reached = 0;
    uint32_t accel_clauses_added = 0;
};

class ChcSymex {
public:
    static SymexResult solve(const ChcProblem& prob,
                             const SymexConfig& cfg = {},
                             const TimeoutHandler* parent_timeout = nullptr);
};

} // namespace helix::chc
