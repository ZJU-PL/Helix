#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::chc {

struct BitIc3Config {
    uint32_t max_state_bits = 2048;       // Max bit-width of any single relation
    uint32_t max_total_state_bits = 4096; // Max total state bits summed across all relations
    uint32_t max_aig_nodes = 2000000;     // Guard against AIG blowup on wide nonlinear BV ops
    uint32_t max_level = 256;             // Max IC3 frame depth
    uint32_t max_pobs = 25000;            // Max proof obligations processed
    uint32_t max_ctg_depth = 2;           // Max recursion depth for CTG strengthening in MIC
    uint32_t max_ctgs = 5;                // Max CTGs attempted per literal in MIC
    uint32_t max_mic_attempts = 6;        // Max consecutive failed drops in inner MIC (0 = full scan)
    uint32_t max_or_branches = 128;       // Max disjunctive branches split per Horn clause
    bool use_unit_houdini = true;         // Pre-seed F_inf with bit-level Houdini unit invariants
    bool use_ternary_sim = true;          // Justification + 3-valued ternary predecessor reduction
    bool use_ctg = true;                  // Counterexample-To-Generalization during MIC
    bool verify_result = true;            // Cross-verify final invariant / CEX with ChcVerifier
    std::string sat_solver = "auto";      // SAT backend ("cadical" / "auto")
};

struct BitIc3Result {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t max_level_reached = 0;
    uint32_t lemmas_learned = 0;
    uint32_t total_state_bits = 0;
    uint64_t sat_calls = 0;
    uint64_t aig_nodes = 0;
    std::string reason_unknown;
};

// Native bit-level IC3/PDR engine operating directly over Helix's AIG bit-blaster
// and persistent incremental CaDiCaL SAT backend for pure BV/Bool linear CHC systems
// (single-relation transition systems and linear multi-relation transition graphs).
class ChcBitIc3 {
public:
    // Fast eligibility check: pure BV/Bool linear CHC within configured state-bit bounds,
    // no global uninterpreted background functions, no quantifiers inside constraints.
    static bool is_applicable(const ChcProblem& prob,
                              const BitIc3Config& cfg = {},
                              std::string* reason = nullptr);

    static BitIc3Result solve(const ChcProblem& prob,
                              const BitIc3Config& cfg = {},
                              const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
