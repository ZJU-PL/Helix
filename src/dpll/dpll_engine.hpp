#pragma once

#include "dpll/atom_queue.hpp"
#include "dpll/dpll_atom.hpp"
#include "dpll/i_theory.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <deque>
#include <memory>
#include <random>
#include <string>
#include <unordered_map>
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
    void set_produce_unsat_cores(bool c) noexcept { produce_unsat_cores_ = c; }
    bool is_unsat_core_enabled() const noexcept { return produce_unsat_cores_; }
    void set_check_type(uint8_t ct) noexcept { check_type_ = ct; }
    uint8_t check_type() const noexcept { return check_type_; }
    void set_simplify_check_type(uint8_t ct) noexcept { simplify_check_type_ = ct; }
    uint8_t simplify_check_type() const noexcept { return simplify_check_type_; }
    void set_partial_restarts(bool enabled) noexcept { partial_restarts_ = enabled; }
    bool partial_restarts() const noexcept { return partial_restarts_; }
    std::vector<std::string> get_unsat_core_names() const;
    void set_random_seed(uint64_t seed) { rng_.seed(seed); }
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

    // State queries
    bool is_unsat() const noexcept { return unsat_; }
    Clause* get_proof() const noexcept { return unsat_clause_; }
    int get_completeness() const noexcept { return completeness_; }
    void set_completeness(int c) noexcept { completeness_ = c; }
    int get_decide_level() const noexcept { return decide_level_; }
    int get_base_level() const noexcept { return base_level_; }
    int get_num_solved_atoms() const noexcept { return num_solved_atoms_; }
    bool has_conflict() const noexcept { return conflict_clause_ != nullptr; }
    const std::vector<Literal>& trail() const noexcept { return trail_; }
    const std::vector<Clause*>& clauses() const noexcept { return clauses_; }
    const std::vector<Clause*>& learnts() const noexcept { return learnts_; }
    Theory& smt_theory() noexcept { return smt_theory_; }
    LogProxy& logger() noexcept { return logger_; }

    // Direct propagation/conflict helpers for theories
    bool is_true(Literal lit) const noexcept { return lit.get_atom()->is_true(lit); }
    bool is_false(Literal lit) const noexcept { return lit.get_atom()->is_false(lit); }
    bool is_undecided(Literal lit) const noexcept { return lit.get_atom()->is_undecided(); }
    void set_preferred_sign(DPLLAtom* a, bool neg) noexcept { a->preferred_sign = neg; }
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
    bool set_literal_internal(Literal lit, Clause* reason);
    Clause* propagate_all();
    Clause* propagate_unit_watches(Literal false_lit);
    Clause* query_theories_for_propagations();
    Clause* check_theories_checkpoint();
    Clause* check_theories_final();

    void decide(Literal lit);
    void backtrack_to(int target_level);
    void backtrack_all();
    void backtrack_one_literal();

    // Conflict analysis (1-UIP + clause minimization + proof resolution DAG)
    Clause* analyze_conflict(Clause* conflict, int& out_bt_level);
    void bump_clause_activity(Clause* cls);
    void decay_activities();
    void rescale_atom_activities();
    void rescale_clause_activities();
    void attach_clause(Clause* cls);
    void detach_clause(Clause* cls);
    void reduce_learnts();
    void partial_restart();
    void handle_unsat_clause(Clause* cls);
    bool apply_assumptions();
    Literal pick_branch_literal();
    void record_propagation_count();
    static uint32_t luby(uint32_t i) noexcept;

    Theory& smt_theory_;
    LogProxy& logger_;
    TerminationRequest* term_req_ = nullptr;
    bool produce_proofs_ = false;
    bool produce_unsat_cores_ = false;
    uint8_t check_type_ = CHECK_FULL;
    uint8_t simplify_check_type_ = CHECK_QUICK;
    bool stop_requested_ = false;
    bool unsat_ = false;
    bool unsat_from_assumptions_ = false;
    int completeness_ = COMPLETE;

    std::vector<ITheory*> theories_;
    std::vector<DPLLAtom*> atoms_;
    std::vector<std::unique_ptr<BooleanVarAtom>> owned_bool_vars_;
    std::vector<std::unique_ptr<Clause>> owned_clauses_;
    std::vector<std::unique_ptr<ProofNode>> owned_proofs_;
    std::vector<std::unique_ptr<IAnnotation>> annotations_;

    std::vector<Clause*> clauses_;
    std::vector<Clause*> learnts_;
    std::vector<Clause*> pending_units_; // unit clauses added before solve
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

    std::vector<std::string> core_id_to_name_;
    std::unordered_map<std::string, uint32_t> core_name_to_id_;
    uint32_t intern_core_name(std::string_view name);
    static void merge_core_ids(std::vector<uint32_t>& dst, const std::vector<uint32_t>& src);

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
    std::mt19937_64 rng_{11350294ULL};

    // Restarts & GC
    bool partial_restarts_ = true;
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
};

} // namespace helix
