#pragma once

#include "mcsat/function_ref.hpp"
#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/plugin.hpp"
#include "mcsat/trail.hpp"
#include "mcsat/variable_db.hpp"

#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

// MCSAT conflict clause: a disjunction (D_1 \/ ... \/ D_k) evaluating to FALSE in the trail.
// Tracks each disjunct's top variable (highest trail level, breaking ties by highest trail index)
// and resolves propagated variables via substitution + reason addition.
class Conflict {
public:
    Conflict(const std::vector<TermId>& conflict_lits,
             bool check_false,
             const Evaluator& evaluator,
             const VariableDB& var_db,
             Trail& trail,
             McsatTermTable& terms);

    uint32_t level() const noexcept { return level_; }
    uint32_t top_level_vars_count() const noexcept { return top_level_vars_count_; }
    VariableId get_single_top_level_var() const;

    bool contains_top_var(VariableId var) const noexcept;
    bool contains_at_conflict_level(VariableId var) const noexcept;
    uint32_t literal_count_of(VariableId var) const noexcept;
    bool single_literal_has_complement(VariableId var) const noexcept {
        auto it = var_to_disjuncts_.find(var);
        if (it == var_to_disjuncts_.end() || it->second.size() != 1) return false;
        return disjunct_set_.count(negate_term(it->second[0])) > 0;
    }

    void set_check_false(bool v) noexcept { check_false_ = v; }
    void remove_decision_var(VariableId var);
    void recompute_level_info();

    // Optional callback to eliminate `pos_var = subst` inside a ROOT_ATOM literal via CAD projection.
    using RootAtomElimFn = FunctionRef<bool(TermId true_lit, TermId pos_var, TermId subst,
                                            std::vector<TermId>& out_true_lits)>;

    // Resolves top propagation `var` using `(and reasons) => (var = substitution)`
    // and pops `var` from the trail.
    void resolve_propagation(VariableId var, TermId substitution, const std::vector<TermId>& reasons,
                             RootAtomElimFn root_atom_elim = {});

    const std::vector<TermId>& disjuncts() const noexcept { return disjunct_list_; }
    const std::unordered_map<VariableId, uint32_t>& all_vars() const noexcept { return vars_all_; }

private:
    bool add_disjunct(TermId disjunct);
    void remove_disjunct(TermId disjunct);
    void disjunct_get_variables(TermId disjunct, std::vector<VariableId>& out_vars) const;
    TermId disjunct_substitute(TermId disjunct, VariableId var, TermId substitution) const;
    void add_variable_count(VariableId var);
    void remove_variable_count(VariableId var);

    const Evaluator& evaluator_;
    const VariableDB& var_db_;
    Trail& trail_;
    McsatTermTable& terms_;
    [[maybe_unused]] bool check_false_;

    uint32_t level_ = 0;
    uint32_t top_level_vars_count_ = 0;

    std::unordered_map<VariableId, std::vector<TermId>> var_to_disjuncts_;
    std::unordered_map<VariableId, uint32_t> top_level_var_counts_;
    std::unordered_map<VariableId, uint32_t> vars_all_;
    std::unordered_set<TermId> disjunct_set_;
    std::vector<TermId> disjunct_list_;
};

} // namespace helix::mcsat
