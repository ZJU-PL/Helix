#pragma once

#include "dpll/atom_queue.hpp"
#include "dpll/dpll_atom.hpp"
#include "dpll/i_theory.hpp"
#include "util/arena.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <deque>
#include <functional>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

class DPLLEngine {
public:
    static constexpr int COMPLETE = 0;
    static constexpr int INCOMPLETE_QUANTIFIER = 1;
    static constexpr int INCOMPLETE_THEORY = 2;
    static constexpr int INCOMPLETE_CHECK = 3;
    static constexpr int INCOMPLETE_TIMEOUT = 4;
    static constexpr int INCOMPLETE_MEMOUT = 5;
    static constexpr int INCOMPLETE_CANCELLED = 6;
    static constexpr int INCOMPLETE_UNKNOWN = 7;

    static constexpr double ACTIVITY_LIMIT = 1e250;
    static constexpr double ATOM_ACTIVITY_FACTOR = 1.1;
    static constexpr double CLS_ACTIVITY_FACTOR = 1.01;
    static constexpr double CLAUSE_UNLEARN_ACTIVITY = 1e-150;
    static constexpr int RESTART_FACTOR = 100;

    explicit DPLLEngine(Theory& smt_theory, LogProxy& logger,
                        TerminationRequest* term_req = nullptr);
    ~DPLLEngine();

    DPLLEngine(const DPLLEngine&) = delete;
    DPLLEngine& operator=(const DPLLEngine&) = delete;

    static constexpr uint8_t CHECK_FULL = 0;
    static constexpr uint8_t CHECK_PROPAGATION = 1;
    static constexpr uint8_t CHECK_QUICK = 2;

    void set_produce_proofs(bool p) noexcept { produce_proofs_ = p; }
    bool is_proof_generation_enabled() const noexcept { return produce_proofs_; }
    void set_record_la_annots(bool e) noexcept {
        record_la_annots_ = e;
        if (e) conflict_la_annots_.clear();
    }
    bool is_record_la_annots() const noexcept { return record_la_annots_; }
    const std::vector<const IAnnotation*>& conflict_la_annots() const noexcept {
        return conflict_la_annots_;
    }
    void set_produce_unsat_cores(bool c) noexcept { produce_unsat_cores_ = c; }
    bool is_unsat_core_enabled() const noexcept { return produce_unsat_cores_; }
    void set_check_type(uint8_t ct) noexcept { check_type_ = ct; }
    uint8_t check_type() const noexcept { return check_type_; }
    void set_simplify_check_type(uint8_t ct) noexcept { simplify_check_type_ = ct; }
    uint8_t simplify_check_type() const noexcept { return simplify_check_type_; }
    void set_partial_restarts(bool enabled) noexcept { partial_restarts_ = enabled; }
    bool partial_restarts() const noexcept { return partial_restarts_; }
    void set_theory_aware_branching(bool enabled) noexcept { theory_aware_branching_ = enabled; }
    bool theory_aware_branching() const noexcept { return theory_aware_branching_; }
    std::vector<std::string> get_unsat_core_names() const;
    using OnClauseCallback = std::function<void(std::span<const Literal>, std::span<const uint32_t>)>;
    void set_on_clause_callback(OnClauseCallback cb) { on_clause_cb_ = std::move(cb); }
    void set_random_seed(uint64_t seed) noexcept { rng_state_ = seed; }
    void set_resource_limit(uint64_t limit) noexcept { resource_limit_ = limit; }
    uint64_t resource_used() const noexcept { return resource_used_; }
    void reset_resource_used() noexcept { resource_used_ = 0; }
    void charge_resource(uint64_t n = 1) noexcept { resource_used_ += n; }
    void set_termination_request(TerminationRequest* tr) noexcept { term_req_ = tr; }

    void add_theory(ITheory* th) { theories_.push_back(th); }
    const std::vector<ITheory*>& theories() const noexcept { return theories_; }

    // Atom management
    void add_atom(DPLLAtom* atom);
    BooleanVarAtom* create_bool_var(Term* term = nullptr);
    const std::vector<DPLLAtom*>& all_atoms() const noexcept { return atoms_; }

    // Clause addition
    Clause* add_formula_clause(std::vector<Literal> lits, const IAnnotation* annot = nullptr,
                               const SourceAnnotation* source = nullptr,
                               Term* proof_term = nullptr);
    Clause* add_formula_clause(std::vector<Literal> lits, const ProofNode* proof);
    Clause* make_theory_clause(std::vector<Literal> lits, const IAnnotation* annot = nullptr);
    Clause* make_temp_clause(std::vector<Literal> lits, const ProofNode* proof = nullptr);
    LeafNode* make_leaf(int leaf_kind, const IAnnotation* annot, std::vector<Literal> lits = {});
    ResolutionNode* make_resolution(Clause* primary, std::vector<ResolutionStep> steps);
    template <typename T, typename... Args>
    T* own_annotation(Args&&... args) {
        auto p = std::make_unique<T>(std::forward<Args>(args)...);
        T* raw = p.get();
        annotations_.push_back(std::move(p));
        return raw;
    }

    // Assumptions (check-sat-assuming)
    void set_assumptions(std::vector<Literal> assumptions);
    void clear_assumptions();
    const std::vector<Literal>& get_assumptions() const noexcept { return assumptions_; }
    std::vector<Literal> get_unsat_assumptions() const;

    // Incremental push / pop
    void push();
    void pop(uint32_t levels = 1);
    uint32_t stack_level() const noexcept { return stack_level_; }

    // Solving
    bool solve();     // returns true if sat (or unknown), false if unsat
    bool propagate(); // returns true if no conflict found
    void stop() noexcept { stop_requested_ = true; }
    bool is_termination_requested() const;

    // Z3-style white-box consequence finding (src/dpll/dpll_consequences.cpp)
    struct ConsequenceCandidate {
        Term* canon_var = nullptr;
        Term* orig_var = nullptr;
        Term* ref_val = nullptr;
        bool is_bool = false;
        Literal bool_lit;
        Literal diseq_lit; // asserts (var != ref_val); lazily materialized for non-Bool
    };

    struct FixedConsequence {
        Term* orig_var = nullptr;
        Term* ref_val = nullptr;
        bool is_bool = false;
        std::vector<uint32_t> assump_indices; // minimal subset of assumption indices
    };

    struct ConsequenceCallbacks {
        // Lazily internalize (= var val) and return its negation (var != val).
        // Sets out_always_true=true if (= var val) simplified to syntactic true.
        std::function<Literal(Term* var, Term* val, bool& out_always_true)> mk_diseq_lit;
        // Returns true iff var and val are congruent in CC, populating true reason literals.
        std::function<bool(Term* var, Term* val, std::vector<Literal>& out_reasons)> cc_check_and_explain_eq;
        // Fast check iff var is already provably distinct from val in CC.
        std::function<bool(Term* var, Term* val)> cc_is_definitely_diseq;
        // Optional batch model check on current SAT trail: fills out_changed[i]=true
        // for every non-Bool candidate whose value in the new SAT model differs from ref_val.
        std::function<void(std::span<const std::pair<Term*, Term*>> pairs,
                           std::vector<uint8_t>& out_changed)> prune_unfixed_via_model;
        // Optional semantic value equality (e.g. ConstantTerm(-10) vs (- 10)).
        std::function<bool(Term* a, Term* b)> values_equal;
    };

    enum class ConsequenceStatus : uint8_t {
        Done = 0,
        Unknown = 1,
    };

    // Must be called immediately after a SAT `solve()` with `assumptions_` still set.
    ConsequenceStatus run_consequences(std::vector<ConsequenceCandidate>& candidates,
                                       const ConsequenceCallbacks& callbacks,
                                       std::vector<FixedConsequence>& out_fixed,
                                       uint32_t chunk_size = 100);

    // Z3-style white-box lookahead cubing (src/dpll/dpll_lookahead.cpp)
    Literal lookahead_choose(std::span<const Literal> candidate_lits,
                             uint32_t budget,
                             bool& out_unsat);
    bool run_lookahead_cubes(std::span<const Literal> candidate_lits,
                             uint32_t max_depth,
                             uint32_t budget,
                             std::vector<std::vector<Literal>>& out_cubes);

    // State queries
    bool is_unsat() const noexcept { return unsat_; }
    Clause* get_proof() const noexcept { return unsat_clause_; }
    int get_completeness() const noexcept { return completeness_; }
    void set_completeness(int c) noexcept { completeness_ = c; }
    int get_decide_level() const noexcept { return decide_level_; }
    int get_base_level() const noexcept { return base_level_; }
    int get_num_solved_atoms() const noexcept { return num_solved_atoms_; }
    bool has_conflict() const noexcept { return conflict_clause_ != nullptr; }
    bool has_quantifiers() const noexcept { return has_quantifiers_; }
    void set_has_quantifiers() noexcept { has_quantifiers_ = true; }
    bool has_strings() const noexcept { return has_strings_; }
    void set_has_strings() noexcept { has_strings_ = true; }
    const std::vector<Literal>& trail() const noexcept { return trail_; }
    const std::vector<Clause*>& clauses() const noexcept { return clauses_; }
    const std::vector<Clause*>& learnts() const noexcept { return learnts_; }
    Theory& smt_theory() noexcept { return smt_theory_; }
    LogProxy& logger() noexcept { return logger_; }

    // Direct propagation/conflict helpers for theories
    void backtrack_all();
    bool is_true(Literal lit) const noexcept { return lit.get_atom()->is_true(lit); }
    bool is_false(Literal lit) const noexcept { return lit.get_atom()->is_false(lit); }
    bool is_undecided(Literal lit) const noexcept { return lit.get_atom()->is_undecided(); }
    void set_preferred_sign(DPLLAtom* a, bool neg) noexcept { a->preferred_sign = neg; }
    void set_preferred_literals(std::vector<Literal> lits);
    void clear_preferred_literals() noexcept;
    void bump_atom_activity(DPLLAtom* a);

    // Statistics
    uint64_t num_decisions() const noexcept { return num_decisions_; }
    uint64_t num_conflicts() const noexcept { return num_conflicts_; }
    uint64_t num_propagations() const noexcept { return num_propagations_; }
    uint64_t num_restarts() const noexcept { return num_restarts_; }
    uint64_t num_partial_restarts() const noexcept { return num_partial_restarts_; }
    uint64_t num_theory_conflicts() const noexcept { return num_theory_conflicts_; }
    uint64_t num_theory_props() const noexcept { return num_theory_props_; }
    uint64_t num_learnt_clauses() const noexcept { return learnts_.size(); }

private:
    struct BinWatch {
        Literal other;
        Clause* cls;
    };
    struct Watch {
        Literal blocker;
        Clause* cls;
    };
    struct StringHash {
        using is_transparent = void;
        size_t operator()(std::string_view sv) const noexcept {
            return std::hash<std::string_view>{}(sv);
        }
    };
    struct MinFrame {
        DPLLAtom* atom;
        size_t next_idx;
        size_t l0_begin;
    };

    static uint32_t lit_watch_idx(Literal lit) noexcept {
        return (static_cast<uint32_t>(lit.get_atom()->index_in_engine) << 1) |
               static_cast<uint32_t>(lit.raw() & 1ULL);
    }

    Clause* alloc_clause(std::span<const Literal> lits, uint32_t stack_level,
                         bool is_learnt = false, const ProofNode* proof = nullptr);
    bool dedup_and_register_lits(std::vector<Literal>& lits);
    Clause* add_formula_clause_deduped(std::span<const Literal> lits, const ProofNode* proof);

    static bool has_explanation(const DPLLAtom* a) noexcept {
        return a->explanation != nullptr || a->lazy_theory != nullptr;
    }
    Clause* resolve_explanation(DPLLAtom* a);

    void assign_undecided_unchecked(Literal lit, DPLLAtom* atom, Clause* reason,
                                    ITheory* lazy_th = nullptr) noexcept;
    bool set_literal_internal(Literal lit, Clause* reason, ITheory* lazy_th = nullptr);
    Clause* propagate_all();
    Clause* propagate_unit_watches(Literal false_lit);
    Clause* query_theories_for_propagations();
    Clause* check_theories_checkpoint();
    Clause* check_theories_final();

    void decide(Literal lit);
    void backtrack_to(int target_level);
    void backtrack_one_literal();

    // Conflict analysis (1-UIP + clause minimization + proof resolution DAG)
    Clause* analyze_conflict(Clause* conflict, int& out_bt_level);
    void bump_clause_activity(Clause* cls);
    void decay_activities();
    void rescale_atom_activities();
    void rescale_clause_activities();
    void attach_clause(Clause* cls);
    void detach_clause(Clause* cls);
    void sweep_deleted_watches();
    void reduce_learnts();
    void partial_restart();
    void handle_unsat_clause(Clause* cls);
    bool apply_assumptions();
    Literal pick_branch_literal();
    static uint32_t luby(uint32_t i) noexcept;

    uint32_t next_mark() noexcept;
    uint32_t next_dedup_mark() noexcept;
    uint32_t next_level_mark();
    uint32_t next_min_mark();
    uint32_t next_core_mark();
    uint32_t mark_assumptions_in_dedup() noexcept;

    std::span<const uint32_t> core_ids_of(const Clause* c) const noexcept;
    void set_core_ids(Clause* c, std::span<const uint32_t> ids);
    void reset_core_acc();
    void acc_core_ids(std::span<const uint32_t> ids);
    void finalize_core_ids(Clause* c);

    void record_clause_la(const Clause* c) {
        if (record_la_annots_ && c && c->annotation && c->annotation->is_la() &&
            conflict_la_annots_.size() < 64u) {
            conflict_la_annots_.push_back(c->annotation);
        }
    }

    Theory& smt_theory_;
    LogProxy& logger_;
    TerminationRequest* term_req_ = nullptr;
    bool produce_proofs_ = false;
    bool produce_unsat_cores_ = false;
    bool record_la_annots_ = false;
    std::vector<const IAnnotation*> conflict_la_annots_;
    uint8_t check_type_ = CHECK_FULL;
    uint8_t simplify_check_type_ = CHECK_QUICK;
    bool stop_requested_ = false;
    bool unsat_ = false;
    bool unsat_from_assumptions_ = false;
    bool pending_units_needs_sync_ = false;
    bool has_quantifiers_ = false;
    bool has_strings_ = false;
    int completeness_ = COMPLETE;

    std::vector<ITheory*> theories_;
    std::vector<DPLLAtom*> atoms_;
    std::deque<BooleanVarAtom> owned_bool_vars_;
    ChunkedArena clause_arena_{64 * 1024};
    std::vector<std::unique_ptr<ProofNode>> owned_proofs_;
    std::vector<std::unique_ptr<IAnnotation>> annotations_;

    // Flat SoA watch lists indexed by (atom_idx << 1) | negated
    std::vector<std::vector<BinWatch>> bin_watches_;
    std::vector<std::vector<Watch>> watches_;
    size_t deleted_non_bin_watches_ = 0;

    std::vector<Clause*> clauses_;
    std::vector<Clause*> learnts_;
    std::vector<Clause*> pending_units_; // unit and effective-L0-unit clauses
    // Dynamically added asserting clauses with 0 < hi_lv < decide_level_;
    // promoted strictly when decide_level_ == hi_lv (exact implication level, preserving 1UIP backjumps).
    std::vector<std::pair<int, Clause*>> deferred_asserting_;
    Clause* conflict_clause_ = nullptr;
    Clause* unsat_clause_ = nullptr;

    // Trail & decision levels
    std::vector<Literal> trail_;
    std::vector<size_t> level_limits_; // trail size before decision level i+1
    int decide_level_ = 0;
    int base_level_ = 0;
    int num_solved_atoms_ = 0;
    size_t prop_head_ = 0;             // next trail index to propagate to watches
    size_t theory_prop_head_ = 0;      // next trail index to send to theories

    // Assumptions
    std::vector<Literal> assumptions_;
    std::vector<Literal> unsat_assumptions_;

    // Ordered soft preference literals (for `(prefer ...)` and `(set-initial-value ...)`)
    std::vector<Literal> preferred_lits_;
    size_t pref_head_ = 0;
    std::vector<size_t> pref_head_marks_;

    std::vector<std::string> core_id_to_name_;
    std::unordered_map<std::string, uint32_t, StringHash, std::equal_to<>> core_name_to_id_;
    std::unordered_map<const Clause*, std::span<const uint32_t>> clause_core_ids_;
    std::vector<uint32_t> core_seen_;
    std::vector<uint32_t> core_buf_;
    uint32_t core_mark_ctr_ = 1;
    uint32_t intern_core_name(std::string_view name);

    // Reusable scratch buffers for conflict analysis, minimization, LBD, and DAG walks
    std::vector<Literal> learnt_buf_;
    std::vector<ResolutionStep> steps_buf_;
    std::vector<uint32_t> level_seen_;
    uint32_t level_mark_ctr_ = 1;
    std::vector<MinFrame> min_dfs_buf_;
    std::vector<uint32_t> min_state_;
    uint32_t min_mark_ctr_ = 1;
    std::vector<DPLLAtom*> min_local_l0_buf_;
    std::vector<DPLLAtom*> min_extra_l0_buf_;
    std::vector<uint32_t> min_extra_core_buf_;
    std::unordered_set<const Clause*> visited_clauses_buf_;
    std::vector<const Clause*> clause_stack_buf_;

    // Push/pop stack
    uint32_t stack_level_ = 0;
    std::vector<size_t> atom_marks_;
    std::vector<size_t> clause_marks_;
    std::vector<size_t> learnt_marks_;
    std::vector<size_t> pending_unit_marks_;
    std::vector<Clause*> saved_unsat_clause_;
    std::vector<bool> saved_unsat_flag_;

    // Branching heuristic
    AtomQueue atom_queue_;
    double atom_inc_ = 1.0;
    double cls_inc_ = 1.0;
    uint32_t mark_ctr_ = 1;
    uint32_t dedup_mark_ctr_ = 1;
    uint32_t next_bool_id_ = 0;
    uint64_t rng_state_{11350294ULL};

    // Restarts & GC
    bool partial_restarts_ = true;
    bool theory_aware_branching_ = false;
    uint32_t restart_idx_ = 1;
    uint64_t next_restart_ = RESTART_FACTOR;
    uint64_t max_learnts_ = 2000;

    // Stats & deterministic resource limit
    uint64_t resource_limit_ = 0;
    uint64_t resource_used_ = 0;
    uint64_t num_decisions_ = 0;
    uint64_t num_conflicts_ = 0;
    uint64_t num_propagations_ = 0;
    uint64_t num_restarts_ = 0;
    uint64_t num_partial_restarts_ = 0;
    uint64_t num_theory_conflicts_ = 0;
    uint64_t num_theory_props_ = 0;
    OnClauseCallback on_clause_cb_;
};

} // namespace helix
