#pragma once

#include "mcsat/eq_graph.hpp"
#include "mcsat/plugin.hpp"
#include "mcsat/weak_eq_graph.hpp"

#include <cstdint>
#include <memory>
#include <unordered_map>
#include <vector>

namespace helix::mcsat {

// Combined EUF + Extensional Theory-of-Arrays MCSAT plugin.
//
// Owns:
//   - EqGraph: scoped proof-producing congruence closure & equality propagation
//   - WeakEqGraph: extensional theory of arrays (ROW1/ROW2/ROW_CONST/EXT/EXT_CONST/EXT_BOOL)
//
// Zero-overhead bypass: remains dormant (`active_ == false`) when no UF, Array,
// Uninterp, TERM_EQ, or TERM_ITE terms exist (pure QF_NRA / QF_NIA).
class UfPlugin final : public Plugin {
public:
    UfPlugin() = default;
    ~UfPlugin() override = default;

    const char* name() const noexcept override { return "uf"; }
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
    void on_user_pop(uint32_t new_base_level) override;
    void event_notify(PluginEvent ev) override;
    void gc_mark(GcInfo& gc) override;
    void gc_sweep(const GcInfo& gc) override;

    bool is_active() const noexcept { return active_; }
    uint64_t num_ext_skipped() const noexcept {
        return weq_graph_ ? weq_graph_->num_ext_skipped() : 0ULL;
    }

private:
    void activate();
    void register_child_var(TermId c);
    bool extract_var_eq_poly(TermId pos_poly_eq0, TermId& out_lhs, TermId& out_rhs) const;
    void register_eq_atom_now(TermId pos_eq_atom);

    PluginContext* ctx_ = nullptr;
    std::unique_ptr<EqGraph> eq_graph_;
    std::unique_ptr<WeakEqGraph> weq_graph_;

    bool active_ = false;
    uint32_t dormant_scopes_ = 0;
    std::vector<TermId> deferred_eq_atoms_;

    // Maps VariableId propagated by UfPlugin -> EqNodeId that triggered the propagation.
    std::unordered_map<VariableId, EqNodeId> prop_node_map_;

    // Current conflict source (EqGraph vs WeakEqGraph).
    bool conflict_from_weq_ = false;
    std::vector<TermId> weq_conflict_;

    // Fresh abstract ID counter for ARRAY decisions (keeps distinct arrays separate by default).
    int64_t next_array_abstract_id_ = 0;
};

} // namespace helix::mcsat
