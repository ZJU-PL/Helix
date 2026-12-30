#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::chc {

struct BitIc3Config {
    uint32_t max_state_bits = 4096;       // Max live bit-width of any single relation
    uint32_t max_total_state_bits = 8192; // Max total live state bits summed across all relations
    uint32_t max_aig_nodes = 2000000;     // Guard against AIG blowup on wide nonlinear BV ops
    uint32_t max_level = 1000000u;        // Max IC3 frame depth
    uint32_t max_pobs = 0u;               // Max proof obligations processed (0 = unlimited)
    uint32_t max_ctg_depth = 2;           // Max recursion depth for CTG strengthening in MIC
    uint32_t max_ctgs = 5;                // Max CTGs attempted per literal in MIC
    uint32_t max_mic_attempts = 6;        // Max consecutive failed drops in inner MIC (0 = full scan)
    uint32_t max_or_branches = 128;       // Max disjunctive branches split per Horn clause
    uint32_t max_sweep_sat_calls = 400;   // Bounded SAT sweeping budget on clause AIGs
    uint32_t max_sweep_conflicts = 48;    // Conflict limit per SAT sweeping query
    bool use_coi_pruning = true;          // Cone-of-influence dead state-bit pruning before CNF
    bool use_aig_sweep = true;            // Random simulation + bounded SAT sweeping (fraiging)
    bool use_unit_houdini = true;         // Pre-seed F_inf with bit-level Houdini unit invariants
    bool use_word_houdini = true;         // Relational 2-bit & word-level equality/bound Houdini
    bool use_ternary_sim = true;          // Justification + 3-valued ternary predecessor reduction
    bool use_ctg = true;                  // Counterexample-To-Generalization during MIC
    bool use_clause_simplify = true;      // Simplify bit-level invariants & detect word equalities
    bool verify_result = true;            // Cross-verify final invariant / CEX with ChcVerifier
    std::string sat_solver = "auto";      // SAT backend ("cadical" / "auto")
};

struct BitIc3Result {
    LBool status = LBool::UNKNOWN;
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t max_level_reached = 0;
    uint32_t lemmas_learned = 0;
    uint32_t word_lemmas_learned = 0;
    uint32_t total_state_bits = 0;
    uint32_t pruned_state_bits = 0;
    uint32_t aig_nodes_merged = 0;
    uint64_t sat_calls = 0;
    uint64_t aig_nodes = 0;
    std::string reason_unknown;
};

// Native bit-level IC3/PDR engine operating directly over Helix's AIG bit-blaster
// and persistent incremental CaDiCaL SAT backend for pure BV/Bool CHC systems
// (both linear and nonlinear multi-body Horn clause systems).
class ChcBitIc3 {
public:
    // Fast eligibility check: pure BV/Bool CHC within configured live state-bit bounds,
    // no global uninterpreted background functions, no quantifiers inside constraints.
    static bool is_applicable(const ChcProblem& prob,
                              const BitIc3Config& cfg = {},
                              std::string* reason = nullptr);

    static BitIc3Result solve(const ChcProblem& prob,
                              const BitIc3Config& cfg = {},
                              const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
