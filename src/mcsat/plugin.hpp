#pragma once

#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/trail.hpp"
#include "mcsat/variable_db.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

enum class PluginEvent : uint8_t {
    SOLVER_START = 0,
    SOLVER_RESTART = 1,
    SOLVER_CONFLICT = 2,
    SOLVER_POP = 3,
};

struct McsatOptions {
    bool na_mgcd = false;
    bool na_nlsat = false;
    bool na_bound = false;
    int32_t na_bound_min = -1;
    int32_t na_bound_max = -1;
    bool l2o = false;
    bool partial_restart = true;
    uint32_t restart_interval = 10;
    uint64_t random_seed = 11350294ULL;
    double random_decision_freq = 0.0;
    uint64_t resource_limit = 0; // 0 = unlimited (conflicts/decisions budget)
};

// Abstract evaluator used by Conflict to inspect evaluation frontiers of terms.
class Evaluator {
public:
    virtual ~Evaluator() = default;
    // Checks whether `t` evaluates to `expected` under current trail and appends
    // the frontier variables (VariableIds) to `out_vars`.
    virtual bool evaluates(TermId t, const McsatValue& expected, std::vector<VariableId>& out_vars) const = 0;
};

// Cross-plugin mark-and-sweep GC state over MCSAT VariableIds.
class GcInfo {
public:
    GcInfo(uint32_t num_vars, size_t num_terms)
        : marked_(num_vars, 0), marked_terms_(num_terms, 0) {}

    void mark(VariableId v) {
        if (v < 0) return;
        const size_t idx = static_cast<size_t>(v);
        if (idx < marked_.size() && !marked_[idx]) {
            marked_[idx] = 1;
            queue_.push_back(v);
        }
    }

    bool is_marked(VariableId v) const noexcept {
        if (v < 0) return false;
        const size_t idx = static_cast<size_t>(v);
        return idx < marked_.size() && marked_[idx] != 0;
    }

    void mark_term_vars(TermId root, const McsatTermTable& terms, const VariableDB& vdb) {
        if (root == kNullTerm) return;
        std::vector<TermId> stk;
        stk.push_back(unsigned_term(root));
        while (!stk.empty()) {
            const TermId pos = unsigned_term(stk.back());
            stk.pop_back();
            if (pos == kNullTerm || pos == kTrueTerm || pos == kFalseTerm) continue;
            const size_t tidx = term_index(pos);
            if (tidx >= marked_terms_.size()) marked_terms_.resize(tidx + 1, 0);
            if (marked_terms_[tidx]) continue;
            marked_terms_[tidx] = 1;

            const VariableId v = vdb.find_var(pos);
            if (v != kNullVar) mark(v);

            const TermNode& n = terms.node(pos);
            for (TermId c : n.children) stk.push_back(c);
            for (const auto& m : n.poly.terms) {
                for (const auto& [vt, _] : m.vars) stk.push_back(vt);
            }
            if (n.kind == TermKind::ROOT_ATOM && n.root_var != kNullTerm) {
                stk.push_back(n.root_var);
            } else if (n.kind == TermKind::ARITH_ITE) {
                for (const auto& m : n.ite_then.num.terms) {
                    for (const auto& [vt, _] : m.vars) stk.push_back(vt);
                }
                for (const auto& m : n.ite_else.num.terms) {
                    for (const auto& [vt, _] : m.vars) stk.push_back(vt);
                }
            }
        }
    }

    bool has_queued() const noexcept { return queue_pos_ < queue_.size(); }
    VariableId pop_queued() noexcept { return queue_[queue_pos_++]; }
    uint32_t num_vars() const noexcept { return static_cast<uint32_t>(marked_.size()); }
    uint32_t num_marked() const noexcept { return static_cast<uint32_t>(queue_.size()); }

private:
    std::vector<uint8_t> marked_;
    std::vector<uint8_t> marked_terms_;
    std::vector<VariableId> queue_;
    size_t queue_pos_ = 0;
};

// Token passed to plugins for adding propagations/decisions/conflicts/lemmas to the solver.
class TrailToken {
public:
    virtual ~TrailToken() = default;

    virtual bool add(VariableId x, const McsatValue& value) = 0;
    virtual bool add_at_level(VariableId x, const McsatValue& value, uint32_t level) = 0;
    virtual void conflict() = 0;
    virtual void lemma(TermId lemma_term) = 0;
    virtual void definition_lemma(TermId lemma_term, TermId def_term) = 0;
    virtual bool used() const noexcept = 0;
};

// Context exposed by McsatSolver to each plugin.
class PluginContext {
public:
    virtual ~PluginContext() = default;

    virtual uint32_t plugin_id() const noexcept = 0;
    virtual McsatTermTable& terms() noexcept = 0;
    virtual const McsatTermTable& terms() const noexcept = 0;
    virtual VariableDB& var_db() noexcept = 0;
    virtual const VariableDB& var_db() const noexcept = 0;
    virtual const Trail& trail() const noexcept = 0;
    virtual const McsatOptions& options() const noexcept = 0;
    virtual const Evaluator* evaluator() const noexcept { return nullptr; }

    virtual void bump_variable(VariableId x, uint32_t n = 1) = 0;
    virtual double variable_activity(VariableId x) const noexcept {
        (void)x;
        return 0.0;
    }
    virtual void set_variable_activity(VariableId x, double act) {
        (void)x;
        (void)act;
    }
    virtual void request_top_decision(VariableId x) = 0;
    virtual void hint_next_decision(VariableId x) = 0;
    virtual void hint_value(VariableId x, const McsatValue& val) = 0;
    virtual void request_restart() = 0;
    virtual void request_gc() = 0;
    virtual bool is_termination_requested() const noexcept { return false; }
    virtual bool type_is_equality_sensitive(McsatSortId sort_id) {
        (void)sort_id;
        return true;
    }
};

// Base interface for MCSAT theory plugins (Bool, ITE, Nonlinear Arithmetic).
class Plugin {
public:
    virtual ~Plugin() = default;

    virtual const char* name() const noexcept = 0;
    virtual void construct(PluginContext* ctx) = 0;

    virtual void new_term_notify(TermId pos_term, TrailToken& prop) {
        (void)pos_term;
        (void)prop;
    }
    virtual void new_lemma_notify(const std::vector<TermId>& lemma, TrailToken& prop) {
        (void)lemma;
        (void)prop;
    }
    virtual void event_notify(PluginEvent ev) { (void)ev; }

    virtual void propagate(TrailToken& prop) { (void)prop; }
    virtual void learn(TrailToken& prop) { (void)prop; }

    virtual void decide(VariableId x, TrailToken& decide_token, bool must) {
        (void)x;
        (void)decide_token;
        (void)must;
    }
    virtual void decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) {
        (void)x;
        (void)value;
        (void)decide_token;
    }

    // Populates `out_conflict` with literals that evaluate to TRUE on current trail
    // and whose conjunction is unsatisfiable.
    virtual void get_conflict(std::vector<TermId>& out_conflict) { (void)out_conflict; }

    // Explains a propagation `var -> v` by returning a substitution term `subst` and
    // pushing true reason literals into `out_reasons` such that `(and reasons) => var = subst`.
    virtual TermId explain_propagation(VariableId var, std::vector<TermId>& out_reasons) {
        (void)var;
        (void)out_reasons;
        return kNullTerm;
    }

    // Checks if `t` evaluates to `expected` in current trail and appends frontier variables to `out_vars`.
    virtual bool explain_evaluation(TermId t, const McsatValue& expected,
                                    std::vector<VariableId>& out_vars) const {
        (void)t;
        (void)expected;
        (void)out_vars;
        return false;
    }

    // Simplifies internal conflict literals (e.g. ROOT_ATOM) into external polynomial literals.
    virtual bool simplify_conflict_literal(TermId lit, std::vector<TermId>& out_lits) {
        (void)lit;
        (void)out_lits;
        return false;
    }

    virtual void push() {}
    virtual void pop() {}
    virtual void on_user_pop(uint32_t new_base_level) { (void)new_base_level; }
    virtual void reduce_db() {}
    virtual void gc_mark(GcInfo& gc) { (void)gc; }
    virtual void gc_sweep(const GcInfo& gc) { (void)gc; }
};

} // namespace helix::mcsat
