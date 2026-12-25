#include "mcsat/conflict.hpp"

#include <algorithm>
#include <cassert>

namespace helix::mcsat {

Conflict::Conflict(const std::vector<TermId>& conflict_lits,
                   bool check_false,
                   const Evaluator& evaluator,
                   const VariableDB& var_db,
                   Trail& trail,
                   McsatTermTable& terms)
    : evaluator_(evaluator),
      var_db_(var_db),
      trail_(trail),
      terms_(terms),
      check_false_(check_false) {
    for (TermId lit : conflict_lits) {
        add_disjunct(negate_term(lit));
    }
}

void Conflict::add_variable_count(VariableId var) {
    assert(trail_.has_value(var));
    const uint32_t lvl = trail_.get_level(var);
    if (lvl > level_) {
        level_ = lvl;
        top_level_vars_count_ = 0;
        top_level_var_counts_.clear();
    }
    if (lvl == level_) {
        uint32_t& cnt = top_level_var_counts_[var];
        if (cnt == 0) ++top_level_vars_count_;
        ++cnt;
    }
    ++vars_all_[var];
}

void Conflict::remove_variable_count(VariableId var) {
    assert(trail_.has_value(var));
    const uint32_t lvl = trail_.get_level(var);
    if (lvl == level_) {
        auto it = top_level_var_counts_.find(var);
        if (it != top_level_var_counts_.end()) {
            assert(it->second > 0);
            --it->second;
            if (it->second == 0) {
                top_level_var_counts_.erase(it);
                --top_level_vars_count_;
            }
        }
    }
}

void Conflict::disjunct_get_variables(TermId disjunct, std::vector<VariableId>& out_vars) const {
    const TermId pos = unsigned_term(disjunct);
    const bool neg = is_neg_term(disjunct);

    // Case 1: disjunct is FALSE via direct Boolean assignment on the trail.
    const VariableId pos_var = var_db_.find_var(pos);
    if (pos_var != kNullVar && trail_.has_value(pos_var)) {
        bool val = trail_.get_bool_value(pos_var);
        if (neg) val = !val;
        if (!val) {
            out_vars.push_back(pos_var);
            return;
        }
    }

    // Case 2: disjunct evaluates to FALSE via its sub-variables.
    const McsatValue expected = McsatValue::from_bool(neg);
    bool ok = evaluator_.evaluates(pos, expected, out_vars);
    (void)ok;
    assert(!check_false_ || ok);

    // Deduplicate frontier variables so reference counts match accurately.
    std::sort(out_vars.begin(), out_vars.end());
    out_vars.erase(std::unique(out_vars.begin(), out_vars.end()), out_vars.end());
}

TermId Conflict::disjunct_substitute(TermId disjunct, VariableId var, TermId substitution) const {
    const TermId pos = unsigned_term(disjunct);
    const bool neg = is_neg_term(disjunct);
    const TermId var_term = var_db_.get_term(var);

    if (pos == var_term) {
        return neg ? negate_term(substitution) : substitution;
    }

    // If disjunct is itself already FALSE via a different assigned trail variable, keep it intact.
    const VariableId pos_var = var_db_.find_var(pos);
    if (pos_var != kNullVar && pos_var != var && trail_.has_value(pos_var)) {
        bool val = trail_.get_bool_value(pos_var);
        if (neg) val = !val;
        if (!val) {
            return disjunct;
        }
    }

    // Frontier-aware substitution: stop descending at proper subterms already assigned
    // on the trail (other than `var`), matching BoolPlugin::explain_evaluation's frontier.
    return terms_.substitute_frontier(disjunct, var_term, substitution, [&](TermId sub_pos) {
        const VariableId sv = var_db_.find_var(sub_pos);
        return sv != kNullVar && sv != var && trail_.has_value(sv);
    });
}

bool Conflict::add_disjunct(TermId disjunct) {
    assert(disjunct != kNullTerm);
    if (disjunct == kFalseTerm) return false;
    if (disjunct_set_.find(disjunct) != disjunct_set_.end()) return false;

    std::vector<VariableId> vars;
    disjunct_get_variables(disjunct, vars);

    VariableId top_var = kNullVar;
    uint32_t top_level = 0;
    uint32_t top_index = 0;
    for (VariableId v : vars) {
        if (!trail_.has_value(v)) continue;
        add_variable_count(v);
        const uint32_t vl = trail_.get_level(v);
        const uint32_t vi = trail_.get_index(v);
        if (top_var == kNullVar || vl > top_level || (vl == top_level && vi > top_index)) {
            top_var = v;
            top_level = vl;
            top_index = vi;
        }
    }

    if (top_var == kNullVar && vars.empty()) {
        return false;
    }

    if (top_var != kNullVar) {
        var_to_disjuncts_[top_var].push_back(disjunct);
    }
    disjunct_set_.insert(disjunct);
    disjunct_list_.push_back(disjunct);
    return true;
}

void Conflict::remove_disjunct(TermId disjunct) {
    assert(disjunct_set_.count(disjunct) > 0);
    std::vector<VariableId> vars;
    disjunct_get_variables(disjunct, vars);
    for (VariableId v : vars) {
        if (trail_.has_value(v)) {
            remove_variable_count(v);
        }
    }
    disjunct_set_.erase(disjunct);
    auto it = std::find(disjunct_list_.begin(), disjunct_list_.end(), disjunct);
    if (it != disjunct_list_.end()) {
        *it = disjunct_list_.back();
        disjunct_list_.pop_back();
    }
}

bool Conflict::contains_top_var(VariableId var) const noexcept {
    auto it = var_to_disjuncts_.find(var);
    return it != var_to_disjuncts_.end() && !it->second.empty();
}

bool Conflict::contains_at_conflict_level(VariableId var) const noexcept {
    auto it = top_level_var_counts_.find(var);
    return it != top_level_var_counts_.end() && it->second > 0;
}

VariableId Conflict::get_single_top_level_var() const {
    assert(top_level_vars_count_ == 1);
    for (const auto& [v, cnt] : top_level_var_counts_) {
        if (cnt > 0) return v;
    }
    return kNullVar;
}

uint32_t Conflict::literal_count_of(VariableId var) const noexcept {
    auto it = var_to_disjuncts_.find(var);
    return it == var_to_disjuncts_.end() ? 0u : static_cast<uint32_t>(it->second.size());
}

void Conflict::remove_decision_var(VariableId var) {
    auto it = var_to_disjuncts_.find(var);
    if (it != var_to_disjuncts_.end()) {
        std::vector<TermId> ds = std::move(it->second);
        var_to_disjuncts_.erase(it);
        const TermId var_term = var_db_.get_term(var);
        TermId subst = kNullTerm;
        if (trail_.has_value(var) && trail_.get_value(var).is_bool()) {
            subst = trail_.get_bool_value(var) ? kTrueTerm : kFalseTerm;
        }
        std::vector<TermId> simplified;
        for (TermId d : ds) {
            remove_disjunct(d);
            if (unsigned_term(d) != var_term && subst != kNullTerm) {
                TermId sd = disjunct_substitute(d, var, subst);
                if (sd != kFalseTerm && sd != kTrueTerm && sd != d) {
                    simplified.push_back(sd);
                }
            }
        }
        for (TermId sd : simplified) {
            add_disjunct(sd);
        }
    }
}

void Conflict::recompute_level_info() {
    std::vector<TermId> saved_disjuncts = disjunct_list_;
    auto saved_vars_all = vars_all_;

    level_ = 0;
    top_level_vars_count_ = 0;
    var_to_disjuncts_.clear();
    top_level_var_counts_.clear();
    disjunct_set_.clear();
    disjunct_list_.clear();
    vars_all_.clear();

    for (TermId d : saved_disjuncts) {
        add_disjunct(d);
    }
    for (const auto& [v, cnt] : saved_vars_all) {
        auto& dst = vars_all_[v];
        if (dst < cnt) dst = cnt;
    }
}

void Conflict::resolve_propagation(VariableId var, TermId substitution,
                                   const std::vector<TermId>& reasons,
                                   const RootAtomElimFn& root_atom_elim) {
    assert(trail_.back() == var);
    assert(trail_.get_assignment_type(var) == AssignmentType::PROPAGATION);

    auto it = var_to_disjuncts_.find(var);
    assert(it != var_to_disjuncts_.end());
    std::vector<TermId> ds = std::move(it->second);
    var_to_disjuncts_.erase(it);

    const TermId var_term = var_db_.get_term(var);
    std::vector<TermId> new_disjuncts;
    new_disjuncts.reserve(ds.size());

    for (TermId d : ds) {
        remove_disjunct(d);
        const TermId d_pos = unsigned_term(d);
        if (terms_.kind(d_pos) == TermKind::ROOT_ATOM && var_db_.is_arith(var)) {
            const TermNode& rn = terms_.node(d_pos);
            const bool subst_is_const = (terms_.kind(substitution) == TermKind::ARITH_CONST);
            bool direct_ok = false;
            TermId direct_res = kNullTerm;

            if (!subst_is_const && terms_.is_arith(substitution)) {
                const TermId new_v = unsigned_term(substitution);
                bool poly_has_new = false;
                for (const auto& m : rn.poly.terms) {
                    for (const auto& [v, _] : m.vars) {
                        if (v == new_v) { poly_has_new = true; break; }
                    }
                    if (poly_has_new) break;
                }
                if (rn.root_var == var_term && !poly_has_new) {
                    CanonicalPoly new_p = rn.poly.substitute_var(var_term, new_v);
                    TermId atom = terms_.mk_root_atom(new_v, rn.root_index, std::move(new_p), rn.root_rel);
                    direct_res = is_neg_term(d) ? negate_term(atom) : atom;
                    direct_ok = true;
                }
            } else if (subst_is_const && rn.root_var != var_term) {
                direct_res = disjunct_substitute(d, var, substitution);
                if (direct_res != d) direct_ok = true;
            }

            if (direct_ok) {
                new_disjuncts.push_back(direct_res);
            } else if (root_atom_elim) {
                std::vector<TermId> elim_true_lits;
                if (root_atom_elim(negate_term(d), var_term, substitution, elim_true_lits)) {
                    for (TermId tl : elim_true_lits) {
                        new_disjuncts.push_back(negate_term(tl));
                    }
                } else {
                    new_disjuncts.push_back(disjunct_substitute(d, var, substitution));
                }
            } else {
                new_disjuncts.push_back(disjunct_substitute(d, var, substitution));
            }
        } else {
            new_disjuncts.push_back(disjunct_substitute(d, var, substitution));
        }
    }

    // Pop `var` from trail before re-adding substituted disjuncts and reasons.
    trail_.pop_propagation();

    for (TermId d : new_disjuncts) {
        add_disjunct(d);
    }
    for (TermId r : reasons) {
        add_disjunct(negate_term(r));
    }
}

} // namespace helix::mcsat
