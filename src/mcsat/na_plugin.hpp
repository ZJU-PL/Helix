#pragma once

#include "mcsat/na_feasible_set_db.hpp"
#include "mcsat/plugin.hpp"
#include "mcsat/watch_list_manager.hpp"

#include <poly/assignment.h>
#include <poly/feasibility_set.h>
#include <poly/interval.h>
#include <poly/polynomial.h>
#include <poly/polynomial_context.h>
#include <poly/variable_db.h>
#include <poly/variable_order.h>

#include <cstdint>
#include <unordered_map>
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
    NaPlugin();
    ~NaPlugin() override;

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

    uint64_t num_propagations() const noexcept { return stat_propagations_; }
    uint64_t num_conflicts() const noexcept { return stat_conflicts_; }
    uint64_t num_int_conflicts() const noexcept { return stat_int_conflicts_; }

    // Exposes LibPoly assignment & current feasible sets for external hints (e.g. L2O).
    const lp_assignment_t* lp_assignment() const noexcept { return lp_assignment_; }
    const lp_feasibility_set_t* get_feasible_set_for_term(TermId pos_term) const noexcept;
    TermId global_bound_term() const noexcept { return global_bound_term_; }
    void on_l2o_hints_applied() noexcept { restarts_since_l2o_ = 0; }

private:
    struct PolyConstraint {
        lp_polynomial_t* poly = nullptr;
        lp_sign_condition_t sgn = LP_SGN_EQ_0;
        lp_variable_t root_var = lp_variable_null;
        uint32_t root_index = 0;
        bool is_root = false;

        ~PolyConstraint();
        PolyConstraint() = default;
        PolyConstraint(const PolyConstraint&) = delete;
        PolyConstraint& operator=(const PolyConstraint&) = delete;
        PolyConstraint(PolyConstraint&& o) noexcept;
        PolyConstraint& operator=(PolyConstraint&& o) noexcept;
    };

    struct SpeculatedBound {
        lp_polynomial_t* poly = nullptr;
        lp_sign_condition_t sgn = LP_SGN_GE_0;
        ~SpeculatedBound() {
            if (poly) lp_polynomial_delete(poly);
        }
        SpeculatedBound() = default;
        SpeculatedBound(const SpeculatedBound&) = delete;
        SpeculatedBound& operator=(const SpeculatedBound&) = delete;
        SpeculatedBound(SpeculatedBound&& o) noexcept : poly(o.poly), sgn(o.sgn) {
            o.poly = nullptr;
        }
    };

    struct EvalCacheEntry {
        uint32_t timestamp = 0;
        bool value = false;
    };

    struct FeasibleCacheEntry {
        VariableId top_var = kNullVar;
        uint32_t timestamp = 0;
        lp_feasibility_set_t* set = nullptr;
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

    lp_polynomial_t* canonical_poly_to_lp(const CanonicalPoly& p);
    CanonicalPoly lp_to_canonical_poly(const lp_polynomial_t* p) const;

    bool poly_constraint_is_valid(const PolyConstraint& c) const noexcept;
    bool poly_constraint_is_unit(const PolyConstraint& c) const;
    bool poly_constraint_evaluate(const PolyConstraint& c, bool& out_val) const;
    lp_feasibility_set_t* poly_constraint_feasible_set(const PolyConstraint& c, bool negated) const;

    void add_poly_constraint(VariableId cstr_var);
    lp_feasibility_set_t* get_feasible_set(VariableId cstr_var, VariableId top_var, bool negated);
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

    void explain_real_conflict(VariableId x, std::vector<TermId>& out_conflict);
    void explain_int_conflict(VariableId x, std::vector<TermId>& out_conflict);
    void explain_assumption_conflict(VariableId x, std::vector<TermId>& out_conflict);
    void explain_conflict_core(VariableId conflict_var,
                               const std::vector<int32_t>& core,
                               const std::vector<int32_t>& lemma_reasons,
                               std::vector<TermId>& out_conflict);

    NaFeasibleSetDB::Priority reason_priority(const std::vector<int32_t>& reasons) const;

    void collect_constraint_vars(TermId t, std::vector<VariableId>& out_vars,
                                 std::vector<uint32_t>* out_degs = nullptr) const;
    void clear_caches();

    PluginContext* ctx_ = nullptr;

    // LibPoly context & dynamic order
    lp_variable_db_t* lp_var_db_ = nullptr;
    lp_variable_order_t* lp_var_order_ = nullptr;
    lp_polynomial_context_t* lp_ctx_ = nullptr;
    lp_assignment_t* lp_assignment_ = nullptr;
    lp_interval_assignment_t* lp_interval_assignment_ = nullptr;
    size_t lp_var_order_size_ = 0;

    std::unordered_map<TermId, lp_variable_t> term_to_lp_var_;
    std::unordered_map<lp_variable_t, TermId> lp_var_to_term_;

    // Constraints & watches
    std::unordered_map<VariableId, PolyConstraint> constraints_;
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
    lp_value_t conflict_assumption_value_{};

    // Timestamp-keyed caches
    std::unordered_map<VariableId, EvalCacheEntry> eval_cache_;
    std::unordered_map<VariableId, FeasibleCacheEntry> fs_cache_[2];

    // Global search bound variable (__mcsat_B) when options.na_bound is enabled.
    TermId global_bound_term_ = kNullTerm;

    // Stats & deterministic RNG for post-restart integer diversification
    uint64_t stat_propagations_ = 0;
    uint64_t stat_conflicts_ = 0;
    uint64_t stat_int_conflicts_ = 0;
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
