#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct SpacerConfig {
    uint32_t max_level = 64;
    uint32_t max_pobs = 2000;
    bool use_mbp = true;
    bool use_interp_gen = true;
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
// reusing Helix's LRA/LIA Model-Based Projection (helix::mbp) and Craig interpolation.
class ChcSpacer {
public:
    static SpacerResult solve(const ChcProblem& prob,
                              const SpacerConfig& cfg = {},
                              const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
