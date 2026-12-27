#pragma once

#include "mcsat/ff_feasible_set_db.hpp"
#include "mcsat/ff_poly.hpp"
#include "mcsat/plugin.hpp"
#include "mcsat/watch_list_manager.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

// Finite Field (QF_FF) MCSAT plugin supporting arbitrary prime fields F_p (including
// multiple distinct prime moduli in the same formula and UF/Array/ITE combinations).
//
// Features:
//   - Zero-overhead dormant bypass when no FF terms exist.
//   - 2-watched-variable constraint tracking (`WatchListManager` + `ConstraintUnitInfo`).
//   - Exact univariate root-finding in F_p[x] via Cantor-Zassenhaus (small-prime fast path +
//     arbitrary-precision GMP primes).
//   - Scoped discrete feasible-set database (`FfFeasibleSetDB`) with QuickXplain core minimization.
//   - Model-guided RegSer / Euclidean pseudo-division algebraic conflict explanation.
//   - Full cross-plugin mark-and-sweep GC integration (`gc_mark` / `gc_sweep`).
class FfPlugin final : public Plugin {
public:
    FfPlugin() = default;
    ~FfPlugin() override = default;

    FfPlugin(const FfPlugin&) = delete;
    FfPlugin& operator=(const FfPlugin&) = delete;

    const char* name() const noexcept override { return "ff"; }
    void construct(PluginContext* ctx) override;

    void new_term_notify(TermId pos_term, TrailToken& prop) override;
    void propagate(TrailToken& prop) override;
    void decide(VariableId x, TrailToken& decide_token, bool must) override;
    void decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) override;

    void get_conflict(std::vector<TermId>& out_conflict) override;
    TermId explain_propagation(VariableId var, std::vector<TermId>& out_reasons) override;
    bool explain_evaluation(TermId t, const McsatValue& expected,
                            std::vector<VariableId>& out_vars) const override;

    void push() override;
    void pop() override;
    void gc_mark(GcInfo& gc) override;
    void gc_sweep(const GcInfo& gc) override;

    bool is_active() const noexcept { return active_; }
    uint64_t num_propagations() const noexcept { return stat_propagations_; }
    uint64_t num_conflicts() const noexcept { return stat_conflicts_; }

private:
    struct ScopeEntry {
        uint32_t trail_i = 0;
        size_t processed_vars_size = 0;
    };

    void activate();
    bool has_processed_assignment(VariableId x) const noexcept;
    bool evaluate_constraint(VariableId cstr_var, bool& out_val, uint32_t& out_level) const;

    void process_fully_assigned_constraint(VariableId cstr_var, TrailToken& prop);
    void process_unit_constraint(VariableId cstr_var, TrailToken& prop);
    void process_variable_assignment(VariableId var, TrailToken& prop);

    void report_ff_conflict(TrailToken& prop, VariableId x);
    void report_eval_conflict(TrailToken& prop, VariableId cstr_var);
    void explain_ff_conflict(VariableId x, std::vector<TermId>& out_conflict);

    PluginContext* ctx_ = nullptr;
    bool active_ = false;
    uint32_t dormant_scopes_ = 0;

    WatchListManager wlm_;
    ConstraintUnitInfo unit_info_;
    FfFeasibleSetDB feasible_set_db_;

    std::vector<VariableId> ff_const_vars_;
    uint32_t trail_i_ = 0;
    std::vector<VariableId> processed_variables_;
    std::vector<ScopeEntry> scopes_;

    VariableId conflict_var_ = kNullVar;
    VariableId conflict_eval_var_ = kNullVar;

    uint64_t stat_propagations_ = 0;
    uint64_t stat_conflicts_ = 0;
    uint64_t rng_state_ = 0x517cc1b727220a95ULL;
};

} // namespace helix::mcsat
