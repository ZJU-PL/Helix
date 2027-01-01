#pragma once

#include "chc/chc_clause.hpp"
#include "chc/engines/ice/chc_ice_internal.hpp"
#include "theory/strings/automata_elim.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

// Result of a unary or joint multi-predicate symbolic DFA learning query.
struct SfaLearnResult {
    enum class Status : uint8_t {
        Found = 0,       // Satisfying DFA(s) found and extracted as regexes
        Unsat = 1,       // No DFA tuple within budget matches the samples/constraints
        BudgetLimit = 2, // SAT conflict limit or timeout reached
        Inapplicable = 3,
    };

    enum class Attribution : uint8_t {
        None = 0,
        AlphabetCollision = 1,     // Concrete words collided under minterms (refined if possible)
        StateBudgetExhausted = 2,  // Reached k_max / K_max without finding a consistent DFA
        NonStringColumn = 3,       // Identical concrete string has both + and - labels
        SuspectedNonRegular = 4,   // Growing CFL-like pattern failed up to k_max (future SVPA hook)
    };

    Status status = Status::Unsat;
    Attribution attribution = Attribution::None;

    // Learned symbolic DFAs, extracted ReIds, and SMT-LIB2 `(str.in_re p R)` qualifiers per rel_id.
    std::unordered_map<uint32_t, strings::SymNfa> rel_nfas;
    std::unordered_map<uint32_t, strings::ReId> rel_regexes;
    std::unordered_map<uint32_t, Term*> rel_quals;

    uint32_t total_states = 0;
    uint32_t minterm_count = 0;
    uint32_t minterm_splits = 0;
    uint32_t sat_calls = 0;
    std::string note;
};

struct SfaLearnerConfig {
    uint32_t max_states_per_rel = 6;
    uint32_t max_total_states = 12;
    uint32_t max_minterms = 16;
    uint32_t max_re_nodes = 96;
    uint32_t conflict_limit = 80000;
    bool use_bfs_symmetry_breaking = true;
    bool use_dontcare_selfloop_hints = true;
};

// Joint multi-predicate minimal-K symbolic DFA learner using CaDiCaL, adaptive
// CharSet minterm refinement, per-automaton BFS canonical symmetry breaking,
// don't-care generalization phase hints, and Arden state elimination.
//
// Supports:
//   - solve_joint(): simultaneous synthesis of (A_1, ..., A_m) under arbitrary
//     non-linear multi-predicate Horn implications A_{p1}(w1) /\ ... => A_q(w').
//   - solve_column(): per-column fallback for multi-arg / mixed String+Int relations
//     with regime-aware attribution (NonStringColumn / SuspectedNonRegular).
class JointSfaIceLearner {
public:
    // Collect seed CharSets (singletons for literal chars + regex CharClasses) from `prob`.
    static std::vector<strings::CharSet> collect_seed_charsets(const ChcProblem& prob);

    // Joint multi-predicate synthesis over a set of unary String relations.
    static SfaLearnResult solve_joint(
        const ChcProblem& prob,
        const ice_detail::IceData& data,
        const std::vector<uint32_t>& rel_ids,
        const std::vector<strings::CharSet>& seed_charsets,
        strings::SymbolicDerive& derive,
        const SfaLearnerConfig& cfg = {},
        const TimeoutHandler* timeout = nullptr);

    // Single-column DFA synthesis for a relation column `col` (used both for unary
    // ablation mode when enable_sfa_joint=false and for mixed String+Int relations).
    static SfaLearnResult solve_column(
        const ChcProblem& prob,
        const ice_detail::IceData& data,
        const ice_detail::IceCData& cdata,
        uint32_t rel_id,
        uint32_t col,
        const std::vector<strings::CharSet>& seed_charsets,
        strings::SymbolicDerive& derive,
        const SfaLearnerConfig& cfg = {},
        const TimeoutHandler* timeout = nullptr);

    // Semantic deduplication helper: returns true iff `cand` is provably equivalent
    // to any regex already in `existing` (within `state_budget`).
    static bool is_semantically_redundant(
        strings::SymbolicDerive& derive,
        const std::vector<strings::ReId>& existing,
        strings::ReId cand,
        uint32_t state_budget = 1024);
};

} // namespace helix::chc
