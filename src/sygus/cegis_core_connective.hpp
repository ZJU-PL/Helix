#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "util/timeout.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::sygus {

struct CoreConnectiveOptions {
    bool allow_empty_conj = true;            // Permit empty conjunction (`true`) as solution
    bool prune_supersets_of_blocked = true;  // True under STRONG filter (supersets are stronger)
    bool use_core_minimize = true;           // Minimize unsat cores to subset-minimal MUS
    bool min_grammar = true;                 // :sygus-min-grammar
    bool preserve_syntax = false;            // Preserve raw grammar syntax (use rewriter only for dedup)
    RewriteLevel rewriter_level = RewriteLevel::EXTENDED;
    uint32_t max_size = 0;                   // Enumerator max AST size (0 = unlimited)
    uint64_t max_candidates = 4000;          // Max enumerated atoms per solve/next call
    size_t max_batch_assumptions = 64;       // Cap simultaneous assumptions in greedy enrichment
    int64_t verify_timeout_ms = 1000;        // Per-SMT-check timeout in worker HelixSolvers
    const TimeoutHandler* timeout = nullptr;
};

struct CoreConnectiveStats {
    uint64_t atoms_enumerated = 0;
    uint64_t atoms_pooled = 0;
    uint64_t entail_checks = 0;
    uint64_t consist_checks = 0;
    uint64_t false_cores_learned = 0;
    uint64_t ce_points_added = 0;
    uint64_t solutions_found = 0;
};

// Prefix trie storing minimal forbidden sorted sets of pool atom IDs
// (used for side-condition-inconsistent `falseCores` and superset-pruned blocked solutions).
class CoreIndexTrie {
public:
    CoreIndexTrie() { nodes_.emplace_back(); }

    void clear() {
        nodes_.clear();
        nodes_.emplace_back();
        cores_.clear();
    }

    // Inserts `sorted_core` if not already subsumed by an existing stored core.
    // Returns true if inserted.
    bool insert(std::vector<uint32_t> sorted_core);

    // Returns true iff some stored core W satisfies W <= sorted_set.
    bool contains_subset_of(const std::vector<uint32_t>& sorted_set) const;

    // Returns true iff inserting `cand_id` into `sorted_set` would create a superset
    // of some stored core W.
    bool would_trigger(const std::vector<uint32_t>& sorted_set, uint32_t cand_id) const;

    size_t size() const noexcept { return cores_.size(); }
    bool empty() const noexcept { return cores_.empty(); }

private:
    struct Node {
        bool is_terminal = false;
        std::vector<std::pair<uint32_t, uint32_t>> children; // sorted by key
    };

    bool dfs_subset(uint32_t node_id, const std::vector<uint32_t>& sorted_set, size_t pos) const;
    void insert_into_trie(const std::vector<uint32_t>& core);
    void rebuild_trie();

    std::vector<Node> nodes_;
    std::vector<std::vector<uint32_t>> cores_;
};

// Unsat-core Boolean connective synthesis engine (Variant #2):
//   Finds conjunctions `C = e_1 /\ ... /\ e_m` of predicates enumerated from a Bool grammar
//   such that:
//     (1) `side_cond /\ C` is SAT  (side condition consistency),
//     (2) `side_cond /\ antecedent /\ C /\ ~target` is UNSAT  (entailment of target),
//     (3) `accept_fn(C)` returns true (optional external filter such as SolutionFilterStrength).
//
// Maintains two persistent incremental HelixSolver workers (via TermTranslator + activation
// literals `act_i => e_i`):
//   - `entail_solver_`: holds `side_cond /\ antecedent /\ ~target`
//   - `consist_solver_`: holds `side_cond`
// Learns counterexample points `pts(B)` (models of `D /\ ~target`) and minimal inconsistent
// `falseCores` (`side_cond /\ W` UNSAT) in a CoreIndexTrie, greedily builds covering
// conjunctions `D`, minimizes unsat cores `U <= D`, and backtracks on side-condition conflicts.
class CegisCoreConnective {
public:
    using AcceptFn = std::function<bool(Term*)>;

    CegisCoreConnective(Theory& th, CoreConnectiveOptions opts = {});
    ~CegisCoreConnective();

    CegisCoreConnective(const CegisCoreConnective&) = delete;
    CegisCoreConnective& operator=(const CegisCoreConnective&) = delete;

    // Initialize a synthesis problem:
    //   - `atom_grammar`: Bool grammar producing predicates over `atom_grammar.formal_params`
    //   - `param_to_orig`: maps formal params back to original SMT constants in `th` (may be empty)
    //   - `side_assertions`: side condition S (e.g., abduction axioms A)
    //   - `target`: goal formula B
    //   - `antecedent`: optional extra antecedent (default nullptr == true)
    //   - `priority_seeds`: optional seed atoms in original-symbol space (only when unrestricted)
    void init(const SygusGrammar& atom_grammar,
              const std::unordered_map<TermVariable*, Term*>& param_to_orig,
              std::span<Term* const> side_assertions,
              Term* target,
              Term* antecedent = nullptr,
              std::span<Term* const> priority_seeds = {});

    void set_accept_filter(AcceptFn fn) { accept_fn_ = std::move(fn); }

    // Notify core connective of an already-accepted solution (in original-symbol space) so
    // model-guided sampling seeks witness models of `S /\ target /\ ~(\/_i sol_i)` under
    // STRONG filtering (and immediately detects exhaustion when `S /\ target /\ ~(\/_i sol_i)`
    // becomes UNSAT!).
    void add_blocked_solution_formula(Term* sol_orig);

    // Find the next valid conjunction solution (returns `{SAT, conj}`, `{UNSAT, nullptr}` if
    // grammar exhausted with no incomplete steps, or `{UNKNOWN, nullptr}` on budget/timeout).
    std::pair<LBool, Term*> next_solution();

    void reset();

    const CoreConnectiveStats& stats() const noexcept { return stats_; }
    bool is_initialized() const noexcept { return initialized_; }

private:
    struct PoolAtom {
        uint32_t id = 0;
        Term* var_term = nullptr;   // Term over grammar.formal_params (for fast concrete eval)
        Term* orig_term = nullptr;  // Term in parent Theory (original declared symbols)
        Term* key_orig = nullptr;   // Rewritten canonical key for dedup/neg-clash detection
        Term* entail_act = nullptr; // Activation literal in entail_solver_
        Term* consist_act = nullptr;// Activation literal in consist_solver_
        bool disabled = false;      // True if unit false core (`S /\ atom` UNSAT)
        std::vector<int8_t> ce_eval;// Evaluation over ce_points_: 0=false, 1=true, -1=unknown
    };

    struct SolverContext;

    bool is_timed_out() const noexcept;
    bool detect_non_incremental_theory() const;
    std::unique_ptr<SolverContext> create_worker(int role, bool need_models, bool need_cores) const;
    void setup_workers();
    bool add_atom_to_pool(Term* var_term, Term* orig_term);
    bool enumerate_more_atoms(size_t target_new, uint64_t& budget_used);
    void eval_atom_on_all_points(PoolAtom& atom);
    bool record_ce_point(SamplePoint pt);
    bool record_counterexample_from_entail_model();

    LBool check_fresh_entail(const std::vector<uint32_t>& ids,
                             std::vector<uint32_t>* out_core,
                             SamplePoint* out_ce);
    LBool check_fresh_consist(const std::vector<uint32_t>& ids,
                              std::vector<uint32_t>* out_core);
    std::vector<uint32_t> minimize_core_fresh(bool is_entail, std::vector<uint32_t> core);

    std::vector<uint32_t> build_greedy_cover(const std::unordered_set<uint32_t>& extra_forbid) const;
    std::vector<uint32_t> build_model_guided_cover(const SamplePoint& witness_pt);
    LBool find_positive_witness_model(SamplePoint& out_pt);
    std::vector<uint32_t> extract_and_minimize_core(SolverContext& ctx,
                                                    const std::vector<uint32_t>& active_ids);
    Term* build_conjunction(const std::vector<uint32_t>& ids) const;
    bool is_exact_blocked(const std::vector<uint32_t>& sorted_ids) const;
    void mark_exact_blocked(const std::vector<uint32_t>& sorted_ids);

    Theory& th_;
    CoreConnectiveOptions opts_;
    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    CoreConnectiveStats stats_;
    AcceptFn accept_fn_;

    bool initialized_ = false;
    bool exhausted_ = false;
    bool saw_incomplete_ = false;
    bool tried_empty_conj_ = false;
    bool use_fresh_solvers_ = false;
    std::string worker_logic_ = "QF_ALL";

    SygusGrammar grammar_;
    std::unordered_map<TermVariable*, Term*> param_to_orig_;
    std::unordered_map<Term*, TermVariable*> orig_to_param_;
    std::vector<Term*> side_assertions_;
    Term* target_ = nullptr;
    Term* antecedent_ = nullptr;

    std::unique_ptr<SygusEnumerator> enumerator_;
    std::unique_ptr<SolverContext> entail_ctx_;
    std::unique_ptr<SolverContext> consist_ctx_;
    std::unique_ptr<SolverContext> witness_ctx_;
    std::vector<Term*> blocked_sol_formulas_;
    std::vector<Term*> deferred_seeds_;
    bool deferred_seeds_loaded_ = false;

    std::vector<PoolAtom> pool_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_orig_atoms_;
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> enum_rw_seen_per_nt_;
    SampleTable ce_points_;
    std::unordered_set<SamplePoint, EvalSignatureHash> ce_point_set_;
    CoreIndexTrie false_cores_;
    CoreIndexTrie blocked_supersets_;
    std::vector<std::vector<uint32_t>> exact_blocked_;
    // Pending hitting-set exclusion masks when `!prune_supersets_of_blocked` (WEAK/NONE modes).
    std::vector<std::vector<uint32_t>> exclusion_worklist_;
    std::vector<std::pair<std::vector<uint32_t>, size_t>> strengthen_worklist_;
};

} // namespace helix::sygus
