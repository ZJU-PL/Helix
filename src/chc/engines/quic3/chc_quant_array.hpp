#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::chc {

struct QuantArrayConfig {
    uint32_t max_level = 1000000u;
    uint32_t max_pobs = 0u;             // 0 = unlimited
    uint32_t max_quant_lemmas_per_rel = 64;
    uint32_t max_inst_per_quant = 32;
    bool use_quant_gen = true;
    bool use_two_var_quant = true;
    bool use_range_widening = true;
    bool use_incremental_solvers = true;
    bool verify_final = true;
    std::string sat_solver = "auto";
};

struct QuantArrayResult {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t max_level_reached = 0;
    uint32_t ground_lemmas_learned = 0;
    uint32_t quant_lemmas_learned = 0;
    std::string reason_unknown;
};

// Quic3-style Property Directed Reachability engine with Quantified Array Invariant
// Synthesis for Array+LIA (and mixed Array+DT+LIA) Constrained Horn Clauses.
class ChcQuantArray {
public:
    static QuantArrayResult solve(const ChcProblem& prob,
                                  const QuantArrayConfig& cfg = {},
                                  const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
