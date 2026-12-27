#include "mcsat/uf_plugin.hpp"

#include <cassert>
#include <unordered_set>

namespace helix::mcsat {

void UfPlugin::construct(PluginContext* ctx) {
    ctx_ = ctx;
    eq_graph_ = std::make_unique<EqGraph>(ctx_->terms(), ctx_->var_db(), ctx_->trail());
    weq_graph_ = std::make_unique<WeakEqGraph>(ctx_->terms(), *eq_graph_);
    active_ = false;
    dormant_scopes_ = 0;
    deferred_eq_atoms_.clear();
    prop_node_map_.clear();
    conflict_from_weq_ = false;
    weq_conflict_.clear();
    next_array_abstract_id_ = 0;
}

void UfPlugin::activate() {
    if (active_) return;
    active_ = true;

    // Replay any push() scopes that occurred while dormant so EqGraph's scope stack matches.
    for (uint32_t i = 0; i < dormant_scopes_; ++i) {
        eq_graph_->push();
    }
    dormant_scopes_ = 0;

    // Register any BOOL_EQ / 2-var POLY_EQ0 atoms seen before UF/Array terms appeared.
    std::vector<TermId> deferred;
    deferred.swap(deferred_eq_atoms_);
    for (TermId eq_t : deferred) {
        register_eq_atom_now(eq_t);
    }
}

void UfPlugin::register_child_var(TermId c) {
    if (c == kNullTerm || c == kTrueTerm || c == kFalseTerm) return;
    ctx_->var_db().get_or_create_var(unsigned_term(c));
}

bool UfPlugin::extract_var_eq_poly(TermId pos_poly_eq0, TermId& out_lhs, TermId& out_rhs) const {
    const TermNode& n = ctx_->terms().node(pos_poly_eq0);
    if (n.kind != TermKind::POLY_EQ0 && n.kind != TermKind::FF_POLY_EQ0) return false;
    const CanonicalPoly& p = n.poly;
    if (p.terms.size() != 2) return false;
    const Monomial& m0 = p.terms[0];
    const Monomial& m1 = p.terms[1];
    if (m0.vars.size() != 1 || m1.vars.size() != 1) return false;
    if (m0.vars[0].second != 1 || m1.vars[0].second != 1) return false;
    if (n.kind == TermKind::POLY_EQ0) {
        if (m0.coeff == BigInt(1) && m1.coeff == BigInt(-1)) {
            out_lhs = m0.vars[0].first;
            out_rhs = m1.vars[0].first;
            return true;
        }
    } else {
        const BigInt& mod_p = ctx_->terms().sort_info(n.ff_sort_id).ff_order;
        if (m0.coeff == BigInt(1) && m1.coeff == mod_p - BigInt(1)) {
            out_lhs = m0.vars[0].first;
            out_rhs = m1.vars[0].first;
            return true;
        }
    }
    return false;
}

void UfPlugin::register_eq_atom_now(TermId pos_eq_atom) {
    const TermNode& n = ctx_->terms().node(pos_eq_atom);
    if (n.kind == TermKind::TERM_EQ || n.kind == TermKind::BOOL_EQ) {
        assert(n.children.size() == 2);
        register_child_var(n.children[0]);
        register_child_var(n.children[1]);
        eq_graph_->add_eq_atom(pos_eq_atom, n.children[0], n.children[1]);
    } else if (n.kind == TermKind::POLY_EQ0 || n.kind == TermKind::FF_POLY_EQ0) {
        TermId lhs = kNullTerm;
        TermId rhs = kNullTerm;
        if (extract_var_eq_poly(pos_eq_atom, lhs, rhs)) {
            register_child_var(lhs);
            register_child_var(rhs);
            eq_graph_->add_eq_atom(pos_eq_atom, lhs, rhs);
        }
    }
}

void UfPlugin::new_term_notify(TermId pos_term, TrailToken& prop) {
    pos_term = unsigned_term(pos_term);
    McsatTermTable& terms = ctx_->terms();
    const TermKind k = terms.kind(pos_term);

    if (k == TermKind::BOOL_EQ) {
        if (!active_) {
            deferred_eq_atoms_.push_back(pos_term);
        } else {
            register_eq_atom_now(pos_term);
        }
        return;
    }

    if (k == TermKind::POLY_EQ0 || k == TermKind::FF_POLY_EQ0) {
        TermId lhs = kNullTerm, rhs = kNullTerm;
        if (extract_var_eq_poly(pos_term, lhs, rhs)) {
            if (!active_) {
                deferred_eq_atoms_.push_back(pos_term);
            } else {
                register_eq_atom_now(pos_term);
            }
        }
        return;
    }

    switch (k) {
        case TermKind::UNINTERP_VAR: {
            activate();
            eq_graph_->add_term(pos_term);
            if (terms.is_array(pos_term)) {
                weq_graph_->add_array_term(pos_term);
            }
            break;
        }
        case TermKind::UF_APP: {
            activate();
            const std::vector<TermId> ch = terms.node(pos_term).children;
            for (TermId c : ch) register_child_var(c);
            eq_graph_->add_uf_app(pos_term);
            if (terms.is_array(pos_term)) {
                weq_graph_->add_array_term(pos_term);
            }
            break;
        }
        case TermKind::SELECT: {
            activate();
            const std::vector<TermId> ch = terms.node(pos_term).children;
            assert(ch.size() == 2);
            register_child_var(ch[0]);
            register_child_var(ch[1]);
            eq_graph_->add_select(pos_term);
            weq_graph_->add_select_term(pos_term);
            break;
        }
        case TermKind::STORE: {
            activate();
            const std::vector<TermId> ch = terms.node(pos_term).children;
            assert(ch.size() == 3);
            register_child_var(ch[0]);
            register_child_var(ch[1]);
            register_child_var(ch[2]);
            eq_graph_->add_term(pos_term);
            eq_graph_->add_term(ch[0]);
            eq_graph_->add_term(ch[1]);
            eq_graph_->add_term(ch[2]);
            weq_graph_->add_store_term(pos_term);

            // Eager ROW1 definition lemma: (= (select (store a i v) i) v).
            const TermId sel = terms.mk_select(pos_term, ch[1]);
            const TermId row1 = terms.mk_any_eq(sel, ch[2]);
            if (row1 != kTrueTerm) {
                prop.definition_lemma(row1, pos_term);
            }
            // For Bool-valued arrays (finite 2-element codomain), also register (select a i)
            // so extensionality pigeonhole (e.g. distinct a, store(a,i,x), store(a,i,y)) is complete.
            if (terms.sort_info(terms.sort_of(pos_term)).elem_sort == kBoolSort) {
                const TermId base_sel = terms.mk_select(ch[0], ch[1]);
                ctx_->var_db().get_or_create_var(base_sel);
            }
            break;
        }
        case TermKind::CONST_ARRAY: {
            activate();
            const std::vector<TermId> ch = terms.node(pos_term).children;
            assert(ch.size() == 1);
            register_child_var(ch[0]);
            eq_graph_->add_term(pos_term);
            eq_graph_->add_term(ch[0]);
            weq_graph_->add_const_array_term(pos_term);
            break;
        }
        case TermKind::TERM_EQ: {
            activate();
            register_eq_atom_now(pos_term);
            break;
        }
        case TermKind::TERM_ITE: {
            activate();
            const std::vector<TermId> ch = terms.node(pos_term).children;
            assert(ch.size() == 3);
            register_child_var(ch[0]);
            register_child_var(ch[1]);
            register_child_var(ch[2]);
            eq_graph_->add_term(pos_term);
            if (terms.is_array(pos_term)) {
                weq_graph_->add_array_term(pos_term);
            }
            break;
        }
        default:
            break;
    }
}

void UfPlugin::propagate(TrailToken& prop) {
    if (!active_) return;

    conflict_from_weq_ = false;
    weq_conflict_.clear();

    eq_graph_->propagate_trail();
    if (eq_graph_->in_conflict()) {
        prop.conflict();
        return;
    }

    if (eq_graph_->has_propagated_terms()) {
        std::vector<EqGraph::PropagatedEntry> entries;
        eq_graph_->drain_propagated_terms(entries);

        const Trail& trail = ctx_->trail();
        const VariableDB& vdb = ctx_->var_db();
        const McsatTermTable& terms = ctx_->terms();

        for (const auto& e : entries) {
            if (!trail.is_consistent()) return;
            const TermId t = e.term;
            if (t == kTrueTerm || t == kFalseTerm) continue;

            const bool is_neg = terms.is_bool(t) && is_neg_term(t);
            const TermId pos_t = unsigned_term(t);
            const VariableId v = vdb.find_var(pos_t);
            if (v == kNullVar) continue;

            McsatValue pval = is_neg ? McsatValue::from_bool(!e.value.bool_value()) : e.value;

            // Never propagate a non-integer LibPoly value onto an Int-sorted variable
            // (in mixed Int/Real QF_UFNIRA, let NaPlugin report the integer infeasibility).
            if (vdb.is_int(v) && !pval.is_integer()) {
                continue;
            }

            if (trail.has_value(v)) {
                if (trail.get_value(v) != pval) {
                    // Consume any newly-added trail values so EqGraph records the conflict cleanly.
                    eq_graph_->propagate_trail();
                    if (eq_graph_->in_conflict()) {
                        prop.conflict();
                        return;
                    }
                }
                continue;
            }

            prop_node_map_[v] = e.node;
            if (!prop.add(v, pval)) {
                return;
            }
        }
    }

    // Run WeakEqGraph array axioms once EqGraph propagation has settled and all array terms are assigned.
    if (!prop.used() && weq_graph_->has_arrays() && weq_graph_->is_all_assigned()) {
        if (weq_graph_->check_array_conflict(weq_conflict_, prop, ctx_)) {
            conflict_from_weq_ = true;
            prop.conflict();
        }
    }
}

void UfPlugin::decide(VariableId x, TrailToken& decide_token, bool must) {
    (void)must;
    assert(ctx_->var_db().is_uf_sort(x));
    const TermId pos_t = ctx_->var_db().get_term(x);

    std::unordered_set<int64_t> forbidden;
    if (active_) {
        eq_graph_->get_forbidden_abstract_ids(pos_t, forbidden);
    }

    // Try cached values first (target / last-model caches).
    const McsatValue* cands[2] = {nullptr, nullptr};
    const uint32_t ncands = ctx_->trail().get_cached_candidates(x, cands);
    for (uint32_t i = 0; i < ncands; ++i) {
        if (cands[i] && cands[i]->is_abstract() &&
            forbidden.count(cands[i]->abstract_value()) == 0) {
            decide_token.add(x, *cands[i]);
            return;
        }
    }

    int64_t chosen = 0;
    if (ctx_->var_db().is_array(x)) {
        // Fresh ID by default so distinct arrays stay separate unless equated.
        chosen = next_array_abstract_id_++;
        while (forbidden.count(chosen) > 0) {
            chosen = next_array_abstract_id_++;
        }
    } else {
        // Smallest non-forbidden ID for uninterpreted sorts (compact models).
        while (forbidden.count(chosen) > 0) {
            ++chosen;
        }
    }

    decide_token.add(x, McsatValue::from_abstract(chosen));
}

void UfPlugin::decide_assignment(VariableId x, const McsatValue& value, TrailToken& decide_token) {
    decide_token.add(x, value);
}

void UfPlugin::get_conflict(std::vector<TermId>& out_conflict) {
    if (conflict_from_weq_) {
        out_conflict.insert(out_conflict.end(), weq_conflict_.begin(), weq_conflict_.end());
        return;
    }
    assert(eq_graph_->in_conflict());
    eq_graph_->get_conflict(out_conflict);
}

TermId UfPlugin::explain_propagation(VariableId var, std::vector<TermId>& out_reasons) {
    auto it = prop_node_map_.find(var);
    assert(it != prop_node_map_.end());
    const EqNodeId node = it->second;
    TermId subst = eq_graph_->explain_term_propagation(node, out_reasons);

    const TermId nt = eq_graph_->term_of(node);
    if (ctx_->terms().is_bool(nt) && is_neg_term(nt)) {
        subst = negate_term(subst);
    }
    return subst;
}

bool UfPlugin::explain_evaluation(TermId t, const McsatValue& expected,
                                  std::vector<VariableId>& out_vars) const {
    if (!expected.is_bool() || t == kNullTerm) return false;
    const TermId pos = unsigned_term(t);
    const McsatTermTable& terms = ctx_->terms();
    if (terms.kind(pos) != TermKind::TERM_EQ) return false;

    const auto& ch = terms.node(pos).children;
    assert(ch.size() == 2);
    const VariableDB& vdb = ctx_->var_db();
    const Trail& trail = ctx_->trail();

    const VariableId va = vdb.find_var(ch[0]);
    const VariableId vb = vdb.find_var(ch[1]);
    if (va == kNullVar || vb == kNullVar || !trail.has_value(va) || !trail.has_value(vb)) {
        return false;
    }

    bool actual = (trail.get_value(va) == trail.get_value(vb));
    if (is_neg_term(t)) actual = !actual;
    if (actual != expected.bool_value()) return false;

    out_vars.push_back(va);
    if (vb != va) out_vars.push_back(vb);
    return true;
}

void UfPlugin::push() {
    if (!active_) {
        ++dormant_scopes_;
        return;
    }
    eq_graph_->push();
}

void UfPlugin::pop() {
    conflict_from_weq_ = false;
    weq_conflict_.clear();
    if (!active_) {
        assert(dormant_scopes_ > 0);
        --dormant_scopes_;
        return;
    }
    eq_graph_->pop();
}

void UfPlugin::on_user_pop(uint32_t new_base_level) {
    (void)new_base_level;
    conflict_from_weq_ = false;
    weq_conflict_.clear();
    if (weq_graph_) weq_graph_->invalidate_cache();
}

void UfPlugin::event_notify(PluginEvent ev) {
    if (ev == PluginEvent::SOLVER_START || ev == PluginEvent::SOLVER_POP) {
        if (weq_graph_) weq_graph_->invalidate_cache();
    }
}

void UfPlugin::gc_mark(GcInfo& gc) {
    const McsatTermTable& terms = ctx_->terms();
    const VariableDB& vdb = ctx_->var_db();
    for (TermId eq_t : deferred_eq_atoms_) {
        gc.mark_term_vars(eq_t, terms, vdb);
    }
    if (!active_) return;
    if (eq_graph_) {
        eq_graph_->for_each_registered_term([&](TermId t) {
            gc.mark_term_vars(t, terms, vdb);
        });
    }
    if (weq_graph_) {
        weq_graph_->for_each_registered_term([&](TermId t) {
            gc.mark_term_vars(t, terms, vdb);
        });
    }
}

void UfPlugin::gc_sweep(const GcInfo& gc) {
    for (auto it = prop_node_map_.begin(); it != prop_node_map_.end();) {
        if (!gc.is_marked(it->first)) {
            it = prop_node_map_.erase(it);
        } else {
            ++it;
        }
    }
}

} // namespace helix::mcsat
