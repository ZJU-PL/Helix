#pragma once

#include "mcsat/lp_raii.hpp"
#include "mcsat/na_feasible_set_db.hpp"
#include "mcsat/plugin.hpp"
#include "mcsat/watch_list_manager.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

// Nonlinear Arithmetic plugin for QF_NRA, QF_NIA, and QF_NIRA.
//
// Features:
//   - LibPoly multivariate polynomials with dynamic trail-driven variable ordering.
//   - 2-watched-variable constraint propagation & timestamped evaluation/feasible-set caches.
//   - Base-level interval bound inference, interval constraint learning, and unit-lemma tightening.
//   - Exact real conflict explanation via single-cell CAD projection (reductum, square-free
//     factorization, zero-GCD simplification, root isolation, root atoms, PSC / optional MGCD).
//   - Exact integer conflict explanation via floor/ceiling speculation without polluting VariableDB.
//   - Root-atom simplification via Thom derivative sign conditions.
class NaPlugin final : public Plugin {
public:
    NaPlugin() = default;
    ~NaPlugin() override = default;

    NaPlugin(const NaPlugin&) = delete;
    NaPlugin& operator=(const NaPlugin&) = delete;

    const char* name() const noexcept override { return "na"; }
    void construct(PluginContext* ctx) override;

    void new_term_notify(TermId pos_term, TrailToken& prop) override;
    void new_lemma_notify(const std::vector<TermId>& lemma, TrailToken& prop) override;
    void event_notify(PluginEvent ev) override;

    void propagate(TrailToken& prop) override;
    void learn(TrailToken& prop) override;
    void decide(VariableId x, TrailToken& decide_token, bool must) override;
    void decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) override;

    void get_conflict(std::vector<TermId>& out_conflict) override;
    TermId explain_propagation(VariableId var, std::vector<TermId>& out_reasons) override;
    bool explain_evaluation(TermId t, const McsatValue& expected,
                            std::vector<VariableId>& out_vars) const override;
    bool simplify_conflict_literal(TermId lit, std::vector<TermId>& out_lits) override;
    bool eliminate_var_in_root_atom(TermId true_lit, TermId pos_var, TermId subst,
                                    std::vector<TermId>& out_true_lits);

    void push() override;
    void pop() override;
    void gc_mark(GcInfo& gc) override;
    void gc_sweep(const GcInfo& gc) override;

    uint64_t num_propagations() const noexcept { return stat_propagations_; }
    uint64_t num_conflicts() const noexcept { return stat_conflicts_; }
    uint64_t num_int_conflicts() const noexcept { return stat_int_conflicts_; }
    uint64_t num_fm_resolutions() const noexcept { return stat_fm_resolutions_; }
    uint64_t num_icp_contractions() const noexcept { return stat_icp_contractions_; }

    // Exposes LibPoly assignment & current feasible sets for external hints (e.g. L2O).
    const lp_assignment_t* lp_assignment() const noexcept { return lp_assignment_.get(); }
    const lp_feasibility_set_t* get_feasible_set_for_term(TermId pos_term) const noexcept;
    TermId global_bound_term() const noexcept { return global_bound_term_; }
    void on_l2o_hints_applied() noexcept { restarts_since_l2o_ = 0; }

private:
    struct PolyConstraint {
        LpPolyPtr poly;
        lp_sign_condition_t sgn = LP_SGN_EQ_0;
        lp_variable_t root_var = lp_variable_null;
        uint32_t root_index = 0;
        bool is_root = false;
    };

    struct SpeculatedBound {
        LpPolyPtr poly;
        lp_sign_condition_t sgn = LP_SGN_GE_0;
    };

    struct EvalCacheEntry {
        uint32_t timestamp = 0;
        bool valid = false;
        bool value = false;
    };

    struct FeasibleCacheEntry {
        VariableId top_var = kNullVar;
        uint32_t timestamp = 0;
        LpFeasibleSetPtr set;
    };

    struct ScopeEntry {
        uint32_t trail_i = 0;
        size_t processed_vars_size = 0;
        size_t lp_var_order_size = 0;
    };

    bool has_processed_assignment(VariableId x) const noexcept;
    lp_variable_t get_or_add_lp_var(TermId pos_term);
    lp_variable_t find_lp_var(TermId pos_term) const noexcept;
    TermId lp_var_to_term(lp_variable_t v) const noexcept;

    [[nodiscard]] LpPolyPtr canonical_poly_to_lp(const CanonicalPoly& p);
    CanonicalPoly lp_to_canonical_poly(const lp_polynomial_t* p) const;

    bool poly_constraint_is_valid(const PolyConstraint& c) const noexcept;
    bool poly_constraint_is_unit(const PolyConstraint& c) const;
    bool poly_constraint_evaluate(const PolyConstraint& c, bool& out_val) const;
    [[nodiscard]] LpFeasibleSetPtr poly_constraint_feasible_set(const PolyConstraint& c, bool negated) const;

    void add_poly_constraint(VariableId cstr_var);
    [[nodiscard]] LpFeasibleSetPtr get_feasible_set(VariableId cstr_var, VariableId top_var, bool negated);
    bool evaluate_constraint_cached(VariableId cstr_var, bool& out_val, uint32_t& out_level);

    void process_fully_assigned_constraint(VariableId cstr_var, TrailToken& prop);
    void process_unit_constraint(VariableId cstr_var, TrailToken& prop);
    void process_variable_assignment(VariableId var, TrailToken& prop);
    void infer_bounds_from_constraint(VariableId cstr_var, TrailToken& prop);

    void note_int_conflict(VariableId x);
    void report_real_conflict(TrailToken& prop, VariableId x);
    void report_int_conflict(TrailToken& prop, VariableId x);
    void report_eval_conflict(TrailToken& prop, VariableId cstr_var);
    void report_assumption_conflict(TrailToken& prop, VariableId x, const lp_value_t& val);

    bool explain_real_conflict(VariableId x, std::vector<TermId>& out_conflict);
    void explain_int_conflict(VariableId x, std::vector<TermId>& out_conflict);
    void explain_assumption_conflict(VariableId x, std::vector<TermId>& out_conflict);
    bool try_explain_fm(VariableId conflict_var,
                        int32_t r0,
                        int32_t r1,
                        std::vector<TermId>& out_conflict);
    bool explain_conflict_core(VariableId conflict_var,
                               const std::vector<int32_t>& core,
                               const std::vector<int32_t>& lemma_reasons,
                               std::vector<TermId>& out_conflict);

    NaFeasibleSetDB::Priority reason_priority(const std::vector<int32_t>& reasons) const;

    const PolyConstraint* find_constraint(VariableId cstr_var) const noexcept {
        if (cstr_var < 0) return nullptr;
        const size_t idx = static_cast<size_t>(cstr_var);
        return (idx < constraints_.size() && constraints_[idx].poly != nullptr) ? &constraints_[idx]
                                                                                : nullptr;
    }

    void collect_constraint_vars(TermId t, std::vector<VariableId>& out_vars,
                                 std::vector<uint32_t>* out_degs = nullptr);
    void initialize_brown_var_order();
    void clear_caches();

    PluginContext* ctx_ = nullptr;

    // LibPoly context & dynamic order (declared first so destroyed last)
    LpVarDbPtr lp_var_db_;
    LpVarOrderPtr lp_var_order_;
    LpPolyCtxPtr lp_ctx_;
    LpAssignPtr lp_assignment_;
    LpIntervalAssignPtr lp_interval_assignment_;
    size_t lp_var_order_size_ = 0;

    std::vector<lp_variable_t> term_to_lp_var_; // indexed by term_index(pos_term), lp_variable_null if absent
    std::vector<TermId> lp_var_to_term_;        // indexed by lp_variable_t, kNullTerm if absent

    // Constraints & watches
    std::vector<PolyConstraint> constraints_;   // indexed by VariableId, poly == nullptr if absent
    std::vector<VariableId> all_constraint_vars_;
    std::vector<VariableId> arith_const_vars_;
    WatchListManager wlm_;
    ConstraintUnitInfo unit_info_;
    NaFeasibleSetDB feasible_set_db_;

    // Temporary speculated bounds active only during explain_int_conflict
    std::vector<SpeculatedBound> speculated_bounds_;

    // Trail progress & scoping
    uint32_t trail_i_ = 0;
    std::vector<VariableId> processed_variables_;
    std::vector<ScopeEntry> scopes_;

    // Conflict state
    VariableId conflict_var_ = kNullVar;
    VariableId conflict_var_int_ = kNullVar;
    VariableId conflict_eval_var_ = kNullVar;
    VariableId conflict_var_assumption_ = kNullVar;
    LpValue conflict_assumption_value_;

    // Timestamp-keyed caches (indexed by VariableId)
    std::vector<EvalCacheEntry> eval_cache_;
    std::vector<FeasibleCacheEntry> fs_cache_[2];

    // Global search bound variable (__mcsat_B) when options.na_bound is enabled.
    TermId global_bound_term_ = kNullTerm;

    // Stats & deterministic RNG for post-restart integer diversification
    bool brown_order_initialized_ = false;
    uint64_t stat_propagations_ = 0;
    uint64_t stat_conflicts_ = 0;
    uint64_t stat_int_conflicts_ = 0;
    uint64_t stat_fm_resolutions_ = 0;
    uint64_t stat_icp_contractions_ = 0;
    uint64_t restarts_ = 0;
    uint64_t restarts_since_l2o_ = 0;
    uint64_t rng_state_ = 0x9e3779b97f4a7c15ULL;

    uint64_t next_rng() noexcept {
        uint64_t x = rng_state_;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        rng_state_ = x;
        return x * 0x2545F4914F6CDD1DULL;
    }
};

} // namespace helix::mcsat
