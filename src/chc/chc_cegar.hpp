#pragma once

#include "chc/chc_clause.hpp"
#include "chc/chc_pred_store.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct CegarConfig {
    bool use_template_interp = true;
    bool use_interval_mining = true;
    uint32_t max_iterations = 0;        // 0 = unlimited (timeout-bound)
    uint32_t max_abstract_states = 4096;
    uint32_t max_states_per_rel = 256;
    std::string sat_solver = "auto";
    std::unordered_map<uint32_t, std::vector<Term*>> initial_preds;
};

struct CegarResult {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t refinements = 0;
    uint32_t total_preds = 0;
    uint32_t states_explored = 0;
    std::string reason_unknown;
};

class ChcCegar {
public:
    static CegarResult solve(const ChcProblem& prob,
                             const CegarConfig& cfg = {},
                             const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
