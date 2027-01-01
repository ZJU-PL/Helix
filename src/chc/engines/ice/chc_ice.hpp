#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct RelAffineInvariant;

struct IceConfig {
    uint32_t max_iterations = 0;        // 0 = unlimited (timeout-bound)
    uint32_t max_samples = 0;           // 0 = unlimited (timeout-bound)
    uint32_t max_tree_depth = 24;       // Guard against degenerate decision trees
    bool mine_qualifiers = true;        // Mine qualifiers from signatures, clauses, Karr, intervals
    bool mine_conjunctions = true;      // Mine conjunctions of clause atoms (HoIce mine_conjs)
    bool synthesize_qualifiers = true;  // Sample-driven Int/Real/ADT qualifier synthesis
    bool add_synth_qualifiers = true;   // Retain high-gain synthesized qualifiers
    bool use_cex_bias = true;           // Bias Teacher implication CEXs toward known pos/neg samples
    bool use_assistant = true;          // Break implication constraints via fact/query clauses
    bool use_karr_invariants = true;    // Seed Karr affine invariants as initial qualifiers
    bool use_interval_mining = true;    // Seed interval bounds as initial qualifiers
    bool verify_solution = true;        // Independently verify SAT/UNSAT via ChcVerifier
    // CHC(Strings) V2 controls (3-way ablation switches)
    bool enable_sfa_learning = true;        // Symbolic DFA learning inside ICE-DT(Strings)
    bool enable_sfa_joint = true;           // Joint multi-predicate minimal-K SFA synthesis
    bool enable_str_exact_teacher = true;   // Exact SFT/concat/rewrite automata teacher
    uint32_t sfa_max_states_per_rel = 6;
    uint32_t sfa_max_total_states = 12;
    uint32_t sfa_max_minterms = 16;
    uint32_t sfa_max_re_nodes = 96;
    uint32_t sfa_conflict_limit = 80000;
    uint32_t str_exact_max_product_states = 4096;
    double simple_gain_ratio = 0.20;    // Fraction of rounds using simple pos/neg Shannon gain
    double sort_preds_ratio = 0.40;     // Fraction of rounds sorting predicates by data metrics
    double gain_pivot = 0.10;           // Minimum gain to accept a mined qualifier without synthesis
    double gain_pivot_synth = 0.10;     // Early-stop gain threshold during qualifier synthesis
    uint32_t rng_seed = 42;             // Deterministic PRNG seed
    std::string sat_solver = "auto";
    // Optional seed qualifiers/predicates per relation (from Preprocessor/Karr/Spacer/CEGAR)
    std::unordered_map<uint32_t, std::vector<Term*>> initial_quals;
    // Optional precomputed Karr affine invariants (avoids redundant analysis in portfolio)
    const std::vector<RelAffineInvariant>* precomputed_karr = nullptr;
};

struct IceResult {
    LBool status = LBool::UNKNOWN;      // SAT = verified invariant, UNSAT = verified CEX
    ChcSolution solution;
    ChcCounterexample cex;
    uint32_t iterations = 0;
    uint32_t pos_samples = 0;
    uint32_t neg_samples = 0;
    uint32_t constraints_added = 0;
    uint32_t quals_mined = 0;
    uint32_t quals_synthesized = 0;
    std::string reason_unknown;
    // Compact high-value qualifiers / learned atoms (for cross-engine portfolio sharing)
    std::unordered_map<uint32_t, std::vector<Term*>> discovered_quals;
};

// HoIce-style ICE-DT (Implication CounterExample Decision-Tree) learning engine for
// linear and non-linear multi-predicate CHCs over Int, Real, Bool, and ADTs.
// Combines a CEX-biasing SMT Teacher, implication-breaking Assistant, exact in-process
// Horn-SAT legality checker, modified ICE entropy decision-tree learner, and
// sample-driven theory qualifier synthesis.
class ChcIce {
public:
    static bool is_applicable(const ChcProblem& prob, std::string* out_reason = nullptr);

    static IceResult solve(const ChcProblem& prob,
                           const IceConfig& cfg = {},
                           const TimeoutHandler* timeout = nullptr);
};

// Persistent, resumable ICE-DT session preserving samples, implication constraints,
// mined/synthesized qualifiers, candidate invariants, and incremental Teacher solvers across slices.
class ChcIceSession {
public:
    ChcIceSession(const ChcProblem& prob, const IceConfig& cfg = {});
    ~ChcIceSession();

    ChcIceSession(const ChcIceSession&) = delete;
    ChcIceSession& operator=(const ChcIceSession&) = delete;

    // Inject newly discovered qualifiers from other engines between slices.
    void add_qualifiers(const std::unordered_map<uint32_t, std::vector<Term*>>& quals);

    // Run or resume ICE-DT up to cumulative `max_iterations` and `max_samples` under `timeout`.
    IceResult run(uint32_t max_iterations,
                  uint32_t max_samples,
                  const TimeoutHandler* timeout = nullptr);

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace helix::chc
