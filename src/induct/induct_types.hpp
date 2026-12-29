#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <limits>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::induct {

enum class InductionKind : uint8_t {
    AdtStructural = 0,
    IntUpward = 1,
    IntDownward = 2,
    IntBidirectional = 3,
    Functional = 4,
};

struct InductConfig {
    int64_t subgoal_timeout_ms = 250;       // Per-subgoal grind timeout (fast pass)
    int64_t deep_subgoal_timeout_ms = 650;  // Per-subgoal grind timeout (deep pass if time allows)
    uint32_t max_depth = 2;                 // Max nested induction depth (1 = single, 2 = double)
    uint32_t max_candidates = 16;           // Max (goal, target, gen) attempts per solve
    uint32_t max_subgoal_calls = 140;       // Total black-box HelixSolver calls cap
    uint32_t max_unfold_instances = 24;     // Max 1-step ground rec-fun unfold hints per subgoal
    bool enable_skolem_gen = true;          // Vampire squashSkolems generalization
    bool enable_subterm_ind = true;         // Complex-subterm generalization & induction
    bool enable_int_induction = true;       // Upward / downward / bidirectional / strong Int induction
    bool enable_adt_induction = true;       // Algebraic datatype structural induction
    bool enable_functional_induction = true;// Recursive definition / branch-guided functional induction
    bool enable_quickcheck = true;          // Bounded ground QuickCheck filter for lemma discovery
};

struct InductStats {
    uint64_t candidates_tried = 0;
    uint64_t subgoal_calls = 0;
    uint64_t subgoals_unsat = 0;
    uint64_t nested_attempts = 0;
    uint64_t strong_int_attempts = 0;
    uint64_t functional_attempts = 0;
    uint64_t quickcheck_tested = 0;
    uint64_t quickcheck_rejected = 0;
    uint64_t soundness_checks = 0;
    bool proved = false;
};

struct IntBoundHint {
    Term* target = nullptr;
    Term* bound_term = nullptr; // Constant numeral OR symbolic Int term (must not contain target)
    bool is_lower = true;       // true: target >= bound_term, false: target <= bound_term
};

// Represents one candidate conjecture `∀(quant_vars). goal_body` to prove from `axioms`.
// When proved, `orig_negated_assertions` should become UNSAT under `axioms ∧ lemma`.
// `axiom_indices` and `orig_negated_indices` store 0-based indices into the input `assertions` span.
struct GoalProblem {
    std::vector<Term*> axioms;
    std::vector<uint32_t> axiom_indices;
    std::vector<Term*> orig_negated_assertions;
    std::vector<uint32_t> orig_negated_indices;
    std::vector<TermVariable*> universal_vars;
    Term* conjecture_body = nullptr;
    std::vector<Term*> skolem_consts;
    std::vector<IntBoundHint> int_bounds;
    bool from_explicit_quant = false;
};

struct InductionTarget {
    Term* term = nullptr;       // TermVariable (from universal_vars), ground Skolem, or ground compound subterm
    Sort* sort = nullptr;
    int score = 0;
    bool is_active_pos = false;
    bool is_var = false;
    bool is_subterm = false;    // True if compound ground subterm (not a variable or nullary constant)
};

// One exhaustive execution branch of a recursive function definition for functional induction.
struct FunctionalBranch {
    std::vector<TermVariable*> branch_vars;    // Pattern / branch variables
    std::vector<Term*> param_patterns;         // Length == scheme.params.size(): σ_i(p_0..p_{k-1})
    std::vector<Term*> path_conds;             // Branch path condition conjuncts C_i
    std::vector<std::vector<Term*>> rec_calls; // Recursive call argument tuples R_i
};

struct FunctionalScheme {
    FunctionSymbol* fn = nullptr;
    std::vector<TermVariable*> params;
    std::vector<FunctionalBranch> branches;
    std::vector<uint32_t> source_indices;      // Originating input assertion indices (for core provenance)
};

// Records one black-box subgoal discharge for exact post-proof UNSAT core extraction.
struct SubgoalRecord {
    static constexpr uint32_t kSyntheticIdx = std::numeric_limits<uint32_t>::max();

    std::vector<Term*> axioms;
    std::vector<uint32_t> axiom_indices;   // Parallel to axioms (kSyntheticIdx if lemma/synthetic)
    std::vector<int32_t> axiom_lemma_ids;  // Parallel to axioms (>= 0 if proved_lemmas[id])
    std::vector<Term*> extra_asserts;
    std::vector<uint32_t> extra_indices;   // Parallel to extra_asserts (kSyntheticIdx if synthetic)
    std::vector<int32_t> extra_lemma_ids;  // Parallel to extra_asserts (>= 0 if proved_lemmas[id])
    bool emit_unfold_hints = true;
};

} // namespace helix::induct
