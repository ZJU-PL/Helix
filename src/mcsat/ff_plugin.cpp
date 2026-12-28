#include "mcsat/ff_plugin.hpp"

#include <algorithm>
#include <cassert>

namespace helix::mcsat {

void FfPlugin::construct(PluginContext* ctx) {
    ctx_ = ctx;
    active_ = false;
    dormant_scopes_ = 0;
    wlm_.clear();
    unit_info_.clear();
    feasible_set_db_.clear();
    ff_const_vars_.clear();
    trail_i_ = 0;
    processed_variables_.clear();
    scopes_.clear();
    conflict_var_ = kNullVar;
    conflict_eval_var_ = kNullVar;
    stat_propagations_ = 0;
    stat_conflicts_ = 0;
    rng_state_ = 0x517cc1b727220a95ULL;
}

void FfPlugin::activate() {
    if (active_) return;
    active_ = true;
    for (uint32_t i = 0; i < dormant_scopes_; ++i) {
        scopes_.push_back(ScopeEntry{trail_i_, processed_variables_.size()});
        feasible_set_db_.push();
    }
    dormant_scopes_ = 0;
}

bool FfPlugin::has_processed_assignment(VariableId x) const noexcept {
    const Trail& trail = ctx_->trail();
    return trail.has_value(x) && trail.get_index(x) < trail_i_;
}

bool FfPlugin::evaluate_constraint(VariableId cstr_var, bool& out_val, uint32_t& out_level) const {
    const TermId pos = ctx_->var_db().get_term(cstr_var);
    const TermNode& n = ctx_->terms().node(pos);
    if (n.kind != TermKind::FF_POLY_EQ0) return false;
    const BigInt& p = ctx_->terms().sort_info(n.ff_sort_id).ff_order;

    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();
    uint32_t max_lvl = trail.decision_level_base();

    // Compute max_lvl across ALL variables of the polynomial (not only those visited before
    // a zero factor short-circuits ff_poly_eval_full), so explain_evaluation always sees
    // every polynomial variable assigned on the trail at the propagated level.
    if (wlm_.has_constraint(cstr_var)) {
        for (VariableId vid : wlm_.get_list(wlm_.get_list_ref(cstr_var)).vars) {
            if (!has_processed_assignment(vid)) return false;
            const McsatValue& mv = trail.get_value(vid);
            if (!mv.is_integer()) return false;
            const uint32_t lv = trail.get_level(vid);
            if (lv > max_lvl) max_lvl = lv;
        }
    } else {
        for (const auto& m : n.poly.terms) {
            for (const auto& [vt, _] : m.vars) {
                const VariableId vid = vdb.find_var(vt);
                if (vid == kNullVar || !has_processed_assignment(vid)) return false;
                const McsatValue& mv = trail.get_value(vid);
                if (!mv.is_integer()) return false;
                const uint32_t lv = trail.get_level(vid);
                if (lv > max_lvl) max_lvl = lv;
            }
        }
    }

    auto get_var = [&](TermId vt, BigInt& out_v) -> bool {
        const VariableId vid = vdb.find_var(vt);
        if (vid == kNullVar || !has_processed_assignment(vid)) return false;
        const McsatValue& mv = trail.get_value(vid);
        if (!mv.is_integer()) return false;
        out_v = ff_norm(mv.to_bigint(), p);
        return true;
    };

    BigInt val;
    if (!ff_poly_eval_full(n.poly, p, get_var, val)) return false;
    out_val = val.is_zero();
    out_level = max_lvl;
    return true;
}

void FfPlugin::process_fully_assigned_constraint(VariableId cstr_var, TrailToken& prop) {
    assert(!ctx_->trail().has_value(cstr_var));
    bool val = false;
    uint32_t lvl = 0;
    if (evaluate_constraint(cstr_var, val, lvl)) {
        ++stat_propagations_;
        prop.add_at_level(cstr_var, McsatValue::from_bool(val), lvl);
    }
}

void FfPlugin::new_term_notify(TermId pos_term, TrailToken& prop) {
    pos_term = unsigned_term(pos_term);
    const McsatTermTable& terms = ctx_->terms();
    const TermKind k = terms.kind(pos_term);

    if (k == TermKind::FF_CONST) {
        activate();
        const VariableId v = ctx_->var_db().get_or_create_var(pos_term);
        if (std::find(ff_const_vars_.begin(), ff_const_vars_.end(), v) == ff_const_vars_.end()) {
            ff_const_vars_.push_back(v);
        }
        if (!ctx_->trail().has_value(v)) {
            const BigInt& p = terms.sort_info(terms.sort_of(pos_term)).ff_order;
            const BigInt cv = ff_norm(terms.node(pos_term).const_val.numerator(), p);
            prop.add_at_level(v, McsatValue::from_bigint(cv), ctx_->trail().decision_level_base());
        }
        return;
    }

    if (k == TermKind::FF_VAR ||
        ((k == TermKind::UF_APP || k == TermKind::SELECT || k == TermKind::TERM_ITE) &&
         terms.is_ff(pos_term))) {
        activate();
        return;
    }

    if (k != TermKind::FF_POLY_EQ0) return;

    activate();
    const VariableId cstr_var = ctx_->var_db().get_or_create_var(pos_term);
    if (wlm_.has_constraint(cstr_var)) return;

    const TermNode& n = terms.node(pos_term);
    std::vector<std::pair<TermId, uint32_t>> var_degs;
    n.poly.collect_vars_with_max_deg(var_degs);
    if (var_degs.empty()) return;

    std::vector<VariableId> vars;
    vars.reserve(var_degs.size());
    for (const auto& [vt, deg] : var_degs) {
        const VariableId vid = ctx_->var_db().get_or_create_var(vt);
        vars.push_back(vid);
        ctx_->bump_variable(vid, deg);
    }

    // Sort: unprocessed first, then processed in decreasing trail index.
    const Trail& trail = ctx_->trail();
    std::sort(vars.begin(), vars.end(), [&](VariableId a, VariableId b) {
        const bool ah = has_processed_assignment(a);
        const bool bh = has_processed_assignment(b);
        if (!ah && !bh) return a < b;
        if (!ah) return true;
        if (!bh) return false;
        const uint32_t ai = trail.get_index(a);
        const uint32_t bi = trail.get_index(b);
        if (ai != bi) return ai > bi;
        return a < b;
    });

    const VariableId top_var = vars[0];
    ConstraintUnitState status = ConstraintUnitState::UNKNOWN;
    if (has_processed_assignment(top_var)) {
        status = ConstraintUnitState::FULLY_ASSIGNED;
    } else if (vars.size() == 1 || has_processed_assignment(vars[1])) {
        status = ConstraintUnitState::UNIT;
    }

    const uint32_t list_ref = wlm_.new_list(cstr_var, std::move(vars));
    const auto& stored = wlm_.get_list(list_ref).vars;
    wlm_.add_watch(stored[0], list_ref);
    if (stored.size() > 1) {
        wlm_.add_watch(stored[1], list_ref);
    }

    unit_info_.set(cstr_var, status == ConstraintUnitState::UNIT ? top_var : kNullVar, status);

    if (status == ConstraintUnitState::FULLY_ASSIGNED && !trail.has_value(cstr_var)) {
        process_fully_assigned_constraint(cstr_var, prop);
    }
}

void FfPlugin::report_ff_conflict(TrailToken& prop, VariableId x) {
    conflict_var_ = x;
    prop.conflict();
    ++stat_conflicts_;
}

void FfPlugin::report_eval_conflict(TrailToken& prop, VariableId cstr_var) {
    conflict_eval_var_ = cstr_var;
    prop.conflict();
    ++stat_conflicts_;
}

void FfPlugin::process_unit_constraint(VariableId cstr_var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    assert(trail.has_value(cstr_var));
    assert(unit_info_.get_state(cstr_var) == ConstraintUnitState::UNIT);

    const VariableId x = unit_info_.get_unit_var(cstr_var);
    if (x == kNullVar || trail.has_value(x)) return;

    const TermId cstr_term = ctx_->var_db().get_term(cstr_var);
    const TermId x_term = ctx_->var_db().get_term(x);
    const TermNode& n = ctx_->terms().node(cstr_term);
    assert(n.kind == TermKind::FF_POLY_EQ0);
    const BigInt& p = ctx_->terms().sort_info(n.ff_sort_id).ff_order;
    const bool is_eq = trail.get_bool_value(cstr_var);

    const VariableDB& vdb = ctx_->var_db();
    auto get_var = [&](TermId vt, BigInt& out_v) -> bool {
        const VariableId vid = vdb.find_var(vt);
        if (vid == kNullVar || !has_processed_assignment(vid)) return false;
        const McsatValue& mv = trail.get_value(vid);
        if (!mv.is_integer()) return false;
        out_v = ff_norm(mv.to_bigint(), p);
        return true;
    };

    FfUPoly up;
    if (!ff_poly_to_univariate(n.poly, x_term, p, get_var, up)) return;

    FfFeasibleSet fs;
    if (up.is_zero()) {
        // 0 == 0 is full; 0 != 0 is empty!
        fs = is_eq ? FfFeasibleSet::full() : FfFeasibleSet::empty();
    } else if (up.is_constant()) {
        // c == 0 (c != 0) is empty; c != 0 is full!
        fs = is_eq ? FfFeasibleSet::empty() : FfFeasibleSet::full();
    } else {
        std::vector<BigInt> roots;
        FfUPoly::find_roots(up, p, roots, rng_state_);
        fs = FfFeasibleSet::from_roots(std::move(roots), is_eq);
    }

    const bool ok = feasible_set_db_.update(x, p, std::move(fs), cstr_var);
    if (!ok) {
        report_ff_conflict(prop, x);
        return;
    }

    const FfFeasibleSet* cur_fs = feasible_set_db_.get(x);
    BigInt pt_val;
    if (cur_fs && cur_fs->is_point(p, pt_val)) {
        if (trail.is_at_base_level()) {
            ++stat_propagations_;
            prop.add_at_level(x, McsatValue::from_bigint(pt_val), trail.decision_level_base());
        } else {
            ctx_->hint_next_decision(x);
        }
    }
}

void FfPlugin::process_variable_assignment(VariableId var, TrailToken& prop) {
    const Trail& trail = ctx_->trail();
    assert(has_processed_assignment(var));
    processed_variables_.push_back(var);

    // Move watch list locally since we may re-register constraints onto other variables.
    std::vector<uint32_t> wlist;
    wlist.swap(wlm_.watch_list(var));
    std::vector<uint32_t> kept;
    kept.reserve(wlist.size());

    for (size_t idx = 0; idx < wlist.size(); ++idx) {
        const uint32_t list_ref = wlist[idx];
        auto& vl = wlm_.get_list(list_ref);
        const VariableId cstr_var = vl.constraint;
        if (cstr_var == kNullVar) continue;

        auto& vars = vl.vars;
        assert(vars[0] == var || (vars.size() > 1 && vars[1] == var));

        if (!trail.is_consistent()) {
            kept.push_back(list_ref);
            continue;
        }

        if (vars.size() == 1) {
            // Single-variable constraint is now FULLY_ASSIGNED.
            kept.push_back(list_ref);
            unit_info_.set(cstr_var, kNullVar, ConstraintUnitState::FULLY_ASSIGNED);
            if (!trail.has_value(cstr_var)) {
                process_fully_assigned_constraint(cstr_var, prop);
            } else {
                bool eval_v = false;
                uint32_t lvl = 0;
                if (evaluate_constraint(cstr_var, eval_v, lvl) &&
                    eval_v != trail.get_bool_value(cstr_var)) {
                    report_eval_conflict(prop, cstr_var);
                }
            }
            continue;
        }

        // Ensure `var` is at index 1 so vars[0] is the other watched variable.
        if (vars[0] == var) std::swap(vars[0], vars[1]);

        // Try to find an unprocessed replacement watch in vars[2..].
        size_t repl = 2;
        while (repl < vars.size() && has_processed_assignment(vars[repl])) {
            ++repl;
        }

        if (repl < vars.size()) {
            // Found another unassigned variable -> move watch there!
            std::swap(vars[1], vars[repl]);
            wlm_.add_watch(vars[1], list_ref);
            continue;
        }

        // No replacement found: keep watch on `var`.
        kept.push_back(list_ref);

        if (has_processed_assignment(vars[0])) {
            // Both watched vars (and all others) are processed -> FULLY_ASSIGNED!
            unit_info_.set(cstr_var, kNullVar, ConstraintUnitState::FULLY_ASSIGNED);
            if (!trail.has_value(cstr_var)) {
                process_fully_assigned_constraint(cstr_var, prop);
            } else {
                bool eval_v = false;
                uint32_t lvl = 0;
                if (evaluate_constraint(cstr_var, eval_v, lvl) &&
                    eval_v != trail.get_bool_value(cstr_var)) {
                    report_eval_conflict(prop, cstr_var);
                }
            }
        } else {
            // vars[0] is the sole unassigned variable -> UNIT(vars[0])!
            unit_info_.set(cstr_var, vars[0], ConstraintUnitState::UNIT);
            if (trail.has_value(cstr_var)) {
                process_unit_constraint(cstr_var, prop);
            }
        }
    }

    auto& dst = wlm_.watch_list(var);
    if (dst.empty()) {
        dst = std::move(kept);
    } else {
        dst.insert(dst.end(), kept.begin(), kept.end());
    }
}

void FfPlugin::propagate(TrailToken& prop) {
    if (!active_) return;

    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();

    while (trail.is_consistent() && trail_i_ < trail.size()) {
        const VariableId v = trail.at(trail_i_);
        ++trail_i_;

        if (vdb.is_ff(v)) {
            process_variable_assignment(v, prop);
        } else if (vdb.is_bool(v) && wlm_.has_constraint(v)) {
            const ConstraintUnitState st = unit_info_.get_state(v);
            if (st == ConstraintUnitState::UNIT) {
                process_unit_constraint(v, prop);
            } else if (st == ConstraintUnitState::FULLY_ASSIGNED) {
                bool eval_v = false;
                uint32_t lvl = 0;
                if (evaluate_constraint(v, eval_v, lvl) &&
                    eval_v != trail.get_bool_value(v)) {
                    report_eval_conflict(prop, v);
                }
            }
        }
    }
}

void FfPlugin::decide(VariableId x, TrailToken& decide_token, bool must) {
    (void)must;
    assert(ctx_->var_db().is_ff(x));
    const TermId pos_t = ctx_->var_db().get_term(x);
    const BigInt& p = ctx_->terms().sort_info(ctx_->terms().sort_of(pos_t)).ff_order;

    const FfFeasibleSet* fs = feasible_set_db_.get(x);

    // Check cached values first (target / last-model cache).
    BigInt pref;
    const BigInt* pref_ptr = nullptr;
    const McsatValue* cands[2] = {nullptr, nullptr};
    const uint32_t ncands = ctx_->trail().get_cached_candidates(x, cands);
    for (uint32_t i = 0; i < ncands; ++i) {
        if (cands[i] && cands[i]->is_integer()) {
            BigInt cv = ff_norm(cands[i]->to_bigint(), p);
            if (!fs || fs->contains(cv)) {
                pref = std::move(cv);
                pref_ptr = &pref;
                break;
            }
        }
    }

    BigInt chosen = BigInt::zero();
    if (fs) {
        const bool ok = fs->pick_value(p, chosen, pref_ptr);
        assert(ok);
        (void)ok;
    } else if (pref_ptr) {
        chosen = *pref_ptr;
    }

    decide_token.add(x, McsatValue::from_bigint(chosen));
}

void FfPlugin::decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) {
    decide_token.add(x, value);
}

void FfPlugin::explain_ff_conflict(VariableId x, std::vector<TermId>& out_conflict) {
    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();
    McsatTermTable& terms = ctx_->terms();

    const TermId x_term = vdb.get_term(x);
    const McsatSortId sort_id = terms.sort_of(x_term);
    const BigInt& p = terms.sort_info(sort_id).ff_order;

    auto prio_fn = [&](VariableId cstr_var) -> FfFeasibleSetDB::Priority {
        FfFeasibleSetDB::Priority pr;
        const TermNode& n = terms.node(vdb.get_term(cstr_var));
        pr.max_degree = n.poly.total_degree();
        pr.max_level = trail.has_value(cstr_var) ? trail.get_level(cstr_var) : 0u;
        return pr;
    };

    std::vector<VariableId> core;
    feasible_set_db_.get_conflict_reasons(x, p, nullptr, prio_fn, core);
    assert(!core.empty());

    std::vector<CanonicalPoly> eq_polys;
    std::vector<CanonicalPoly> ne_polys;
    for (VariableId cv : core) {
        assert(trail.has_value(cv));
        const TermNode& n = terms.node(vdb.get_term(cv));
        assert(n.kind == TermKind::FF_POLY_EQ0);
        if (trail.get_bool_value(cv)) {
            eq_polys.push_back(n.poly);
        } else {
            ne_polys.push_back(n.poly);
        }
    }

    auto get_var = [&](TermId vt, BigInt& out_v) -> bool {
        const VariableId vid = vdb.find_var(vt);
        if (vid == kNullVar || !trail.has_value(vid)) return false;
        const McsatValue& mv = trail.get_value(vid);
        if (!mv.is_integer()) return false;
        out_v = ff_norm(mv.to_bigint(), p);
        return true;
    };

    std::vector<CanonicalPoly> e_eq;
    std::vector<CanonicalPoly> e_ne;
    ff_explain_conflict_polys(x_term, p, eq_polys, ne_polys, get_var, e_eq, e_ne);

    // Emit lower-variable explanation literals (all evaluate to TRUE under current trail!).
    for (CanonicalPoly& ep : e_eq) {
        const TermId atom = terms.mk_ff_poly_eq0(std::move(ep), sort_id);
        if (atom != kTrueTerm) {
            out_conflict.push_back(atom);
        }
    }
    for (CanonicalPoly& np : e_ne) {
        const TermId atom = terms.mk_ff_poly_eq0(std::move(np), sort_id);
        const TermId lit = negate_term(atom);
        if (lit != kTrueTerm) {
            out_conflict.push_back(lit);
        }
    }

    // Emit conflicting core constraint literals (with their current trail polarity).
    for (VariableId cv : core) {
        const TermId t = vdb.get_term(cv);
        out_conflict.push_back(trail.get_bool_value(cv) ? t : negate_term(t));
    }
}

void FfPlugin::get_conflict(std::vector<TermId>& out_conflict) {
    if (conflict_eval_var_ != kNullVar) {
        const TermId t = ctx_->var_db().get_term(conflict_eval_var_);
        const bool v = ctx_->trail().get_bool_value(conflict_eval_var_);
        const TermId lit = v ? t : negate_term(t);
        out_conflict.push_back(lit);
        out_conflict.push_back(negate_term(lit));
        return;
    }
    if (conflict_var_ != kNullVar) {
        explain_ff_conflict(conflict_var_, out_conflict);
    }
}

TermId FfPlugin::explain_propagation(VariableId var, std::vector<TermId>& out_reasons) {
    const TermId atom = ctx_->var_db().get_term(var);
    const McsatValue& val = ctx_->trail().get_value(var);

    if (val.is_bool()) {
        if (val.bool_value()) {
            out_reasons.push_back(atom);
            return kTrueTerm;
        }
        out_reasons.push_back(negate_term(atom));
        return kFalseTerm;
    }

    // Base-level FF constant / point propagation: true => var = FF_CONST(val).
    assert(ctx_->trail().get_level(var) <= ctx_->trail().decision_level_base());
    assert(val.is_integer());
    const McsatSortId sid = ctx_->terms().sort_of(atom);
    return ctx_->terms().mk_ff_const(val.to_bigint(), sid);
}

bool FfPlugin::explain_evaluation(TermId t, const McsatValue& expected,
                                  std::vector<VariableId>& out_vars) const {
    if (!expected.is_bool() || t == kNullTerm) return false;
    const TermId pos = unsigned_term(t);
    const bool neg = is_neg_term(t);
    const TermNode& n = ctx_->terms().node(pos);
    if (n.kind != TermKind::FF_POLY_EQ0) return false;

    const BigInt& p = ctx_->terms().sort_info(n.ff_sort_id).ff_order;
    std::vector<TermId> term_vars;
    n.poly.collect_vars(term_vars);

    const Trail& trail = ctx_->trail();
    const VariableDB& vdb = ctx_->var_db();
    std::vector<VariableId> vars;
    vars.reserve(term_vars.size());
    for (TermId vt : term_vars) {
        const VariableId vid = vdb.find_var(vt);
        if (vid == kNullVar || !trail.has_value(vid) || !trail.get_value(vid).is_integer()) {
            return false;
        }
        vars.push_back(vid);
    }

    auto get_var = [&](TermId vt, BigInt& out_v) -> bool {
        const VariableId vid = vdb.find_var(vt);
        if (vid == kNullVar || !trail.has_value(vid)) return false;
        out_v = ff_norm(trail.get_value(vid).to_bigint(), p);
        return true;
    };

    BigInt val;
    if (!ff_poly_eval_full(n.poly, p, get_var, val)) return false;
    bool actual = val.is_zero();
    if (neg) actual = !actual;
    if (actual != expected.bool_value()) return false;

    for (VariableId vid : vars) out_vars.push_back(vid);
    return true;
}

void FfPlugin::push() {
    if (!active_) {
        ++dormant_scopes_;
        return;
    }
    scopes_.push_back(ScopeEntry{trail_i_, processed_variables_.size()});
    feasible_set_db_.push();
}

void FfPlugin::pop() {
    conflict_var_ = kNullVar;
    conflict_eval_var_ = kNullVar;
    if (!active_) {
        assert(dormant_scopes_ > 0);
        --dormant_scopes_;
        return;
    }
    assert(!scopes_.empty());
    const ScopeEntry s = scopes_.back();
    scopes_.pop_back();

    trail_i_ = s.trail_i;
    while (processed_variables_.size() > s.processed_vars_size) {
        const VariableId x = processed_variables_.back();
        processed_variables_.pop_back();
        auto& wlist = wlm_.watch_list(x);
        for (uint32_t list_ref : wlist) {
            const VariableId cstr_var = wlm_.get_list(list_ref).constraint;
            if (cstr_var != kNullVar) {
                unit_info_.demote(cstr_var, x);
            }
        }
    }
    feasible_set_db_.pop();
}

void FfPlugin::gc_mark(GcInfo& gc) {
    if (!active_) return;
    feasible_set_db_.for_each_active_reason([&](VariableId x, VariableId r) {
        gc.mark(x);
        if (r != kNullVar) gc.mark(r);
    });
    for (VariableId cv : ff_const_vars_) {
        gc.mark(cv);
    }
}

void FfPlugin::gc_sweep(const GcInfo& gc) {
    if (!active_) return;
    bool any_removed = false;
    for (uint32_t vi = 0; vi < gc.num_vars(); ++vi) {
        const VariableId v = static_cast<VariableId>(vi);
        if (gc.is_marked(v)) continue;
        if (wlm_.has_constraint(v)) {
            wlm_.remove_constraint(v);
            any_removed = true;
        }
        unit_info_.erase(v);
    }
    if (any_removed) {
        wlm_.scrub_deleted_watches();
    }
}

} // namespace helix::mcsat
