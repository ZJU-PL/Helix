#include "chc/engines/quic3/chc_quant_array_internal.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::quant_detail {

namespace {

// Exact LIA simplification: `(div (c * expr) c) -> expr` for any nonzero constant integer `c`.
Term* simplify_div_mul_cancel(Theory& th, Term* root) {
    if (!root) return root;
    Sort* is = th.int_sort();
    return transform_term(th, root, [&](Term* t) -> Term* {
        if (!t || !t->is_application()) return t;
        auto* app = t->as_app();
        if (app->function()->name() != smtlib::DIV || app->num_params() != 2) return t;
        Term* d = strip_annotations(app->param(1));
        if (!d->is_constant() || !d->as_const()->is_numeral()) return t;
        BigInt c = d->as_const()->as_bigint();
        if (c.is_zero() || c.is_one()) return c.is_one() ? app->param(0) : t;
        BigInt abs_c = c.abs();
        SMTAffineTerm aff = SMTAffineTerm::from_term(app->param(0));
        if (!aff.constant().is_integral() || !BigInt::smt_mod(aff.constant().numerator(), abs_c).is_zero()) {
            return t;
        }
        for (const auto& se : aff.summands()) {
            if (!se.value.is_integral() || !BigInt::smt_mod(se.value.numerator(), abs_c).is_zero()) {
                return t;
            }
        }
        aff.mul(Rational::value_of(BigInt(1), c));
        return simplify_chc_term(th, aff.to_term(th, is));
    });
}

// Lightweight Boolean-unit propagator over clause constraints to recover implied
// scalar exit conditions (like `(not (= flag 0))`, `(= flag 0)`) from SeaHorn-style control flags.
void extract_implied_exit_conds(Theory& th,
                                Term* constraint,
                                const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                                const std::unordered_set<TermVariable*>& body_arg_vars,
                                const std::unordered_map<TermVariable*, Term*>& bvar_to_canon,
                                std::vector<Term*>& out_conds) {
    if (!constraint) return;
    std::vector<Term*> conjs;
    flatten_conjunction(constraint, conjs);

    std::unordered_map<TermVariable*, bool> bvals;
    std::vector<Term*> implied_atoms;
    TermSet seen_atom;

    auto record_bool_val = [&](TermVariable* v, bool val) -> bool {
        auto it = bvals.find(v);
        if (it == bvals.end()) { bvals[v] = val; return true; }
        return false;
    };

    auto eval_lit = [&](Term* t, int& out_val) {
        t = strip_annotations(t);
        bool neg = false;
        while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
               t->as_app()->num_params() == 1) {
            neg = !neg;
            t = strip_annotations(t->as_app()->param(0));
        }
        if (t == th.true_term()) { out_val = neg ? 0 : 1; return; }
        if (t == th.false_term()) { out_val = neg ? 1 : 0; return; }
        if (t->is_variable()) {
            auto it = bvals.find(t->as_var());
            if (it != bvals.end()) {
                out_val = (it->second ^ neg) ? 1 : 0;
                return;
            }
        }
        out_val = -1;
    };

    auto assert_unit = [&](Term* t) -> bool {
        bool changed = false;
        std::vector<Term*> flat;
        flatten_conjunction(t, flat);
        for (Term* u : flat) {
            u = strip_annotations(u);
            if (!u) continue;
            if (u->is_variable() && u->sort()->is_bool_sort()) {
                if (record_bool_val(u->as_var(), true)) changed = true;
            } else if (u->is_application() && u->as_app()->function()->name() == smtlib::NOT &&
                       u->as_app()->num_params() == 1) {
                Term* sub = strip_annotations(u->as_app()->param(0));
                if (sub->is_variable() && sub->sort()->is_bool_sort()) {
                    if (record_bool_val(sub->as_var(), false)) changed = true;
                } else if (seen_atom.insert(u).second) {
                    implied_atoms.push_back(u);
                }
            } else if (u->is_application() && u->as_app()->function()->name() == smtlib::EQUALS &&
                       u->as_app()->num_params() == 2) {
                Term* a = strip_annotations(u->as_app()->param(0));
                Term* b = strip_annotations(u->as_app()->param(1));
                if (a->is_variable() && b == th.true_term()) {
                    if (record_bool_val(a->as_var(), true)) changed = true;
                } else if (a->is_variable() && b == th.false_term()) {
                    if (record_bool_val(a->as_var(), false)) changed = true;
                } else if (b->is_variable() && a == th.true_term()) {
                    if (record_bool_val(b->as_var(), true)) changed = true;
                } else if (b->is_variable() && a == th.false_term()) {
                    if (record_bool_val(b->as_var(), false)) changed = true;
                } else if (a->is_variable() && a->sort()->is_bool_sort() && b->sort()->is_bool_sort()) {
                    if (auto it = bvals.find(a->as_var()); it != bvals.end()) {
                        Term* eff = it->second ? b : th.mk_not(b);
                        if (seen_atom.insert(eff).second) implied_atoms.push_back(eff);
                    }
                } else if (b->is_variable() && b->sort()->is_bool_sort() && a->sort()->is_bool_sort()) {
                    if (auto it = bvals.find(b->as_var()); it != bvals.end()) {
                        Term* eff = it->second ? a : th.mk_not(a);
                        if (seen_atom.insert(eff).second) implied_atoms.push_back(eff);
                    }
                } else if (seen_atom.insert(u).second) {
                    implied_atoms.push_back(u);
                }
            } else if (seen_atom.insert(u).second) {
                implied_atoms.push_back(u);
            }
        }
        return changed;
    };

    for (int pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (Term* c : conjs) {
            c = strip_annotations(c);
            if (!c->is_application()) {
                if (assert_unit(c)) changed = true;
                continue;
            }
            auto* app = c->as_app();
            if (app->function()->name() != smtlib::OR) {
                if (assert_unit(c)) changed = true;
                continue;
            }
            Term* open_lit = nullptr;
            int open_cnt = 0;
            bool satisfied = false;
            for (Term* d : app->parameters()) {
                int v = -1;
                eval_lit(d, v);
                if (v == 1) { satisfied = true; break; }
                if (v == -1) { open_lit = d; ++open_cnt; }
            }
            if (!satisfied && open_cnt == 1 && open_lit) {
                if (assert_unit(open_lit)) changed = true;
            }
        }
        if (!changed) break;
    }

    // Collect pure canonical scalar conditions (e.g. `(= flag 0)`, `(not (= flag 0))`).
    TermSet seen_out;
    for (Term* a : implied_atoms) {
        a = simplify_chc_term(th, a);
        if (!a || a == th.true_term() || a == th.false_term()) continue;
        // Look for `(= x c)` or `(not (= x c))` over Int
        bool neg = false;
        Term* core = strip_annotations(a);
        while (core && core->is_application() && core->as_app()->function()->name() == smtlib::NOT &&
               core->as_app()->num_params() == 1) {
            neg = !neg;
            core = strip_annotations(core->as_app()->param(0));
        }
        if (!core || !core->is_application() || core->as_app()->num_params() != 2) continue;
        std::string_view nm = core->as_app()->function()->name();
        if (nm != smtlib::EQUALS) continue;
        if (!core->as_app()->param(0)->sort()->real_sort()->is_int_sort()) continue;

        Term* r0 = simplify_div_mul_cancel(th, resolve_local_def(th, core->as_app()->param(0), defs, body_arg_vars));
        Term* r1 = simplify_div_mul_cancel(th, resolve_local_def(th, core->as_app()->param(1), defs, body_arg_vars));
        Term* m0 = simplify_chc_term(th, substitute_term(th, r0, bvar_to_canon));
        Term* m1 = simplify_chc_term(th, substitute_term(th, r1, bvar_to_canon));
        if (!m0 || !m1 || m0 == m1) continue;
        bool pure = true;
        auto check_pure = [&](Term* mt) {
            for (TermVariable* fv : mt->free_vars()) {
                bool in_canon = false;
                for (const auto& [_, cv] : bvar_to_canon) {
                    if (cv == fv) { in_canon = true; break; }
                }
                if (!in_canon) { pure = false; break; }
            }
        };
        check_pure(m0);
        check_pure(m1);
        if (!pure) continue;
        // Only keep informative scalar conditions (at least one variable, and constant or variable on other side)
        if (m0->free_vars().empty() && m1->free_vars().empty()) continue;
        Term* eq = th.mk_eq(m0, m1);
        Term* cond = simplify_chc_term(th, neg ? th.mk_not(eq) : eq);
        if (cond && cond != th.true_term() && cond != th.false_term() && seen_out.insert(cond).second) {
            out_conds.push_back(cond);
        }
    }
}

// Extract equality definitions `var = rhs` from a clause constraint, including inside

// Resolve a local variable chain `v -> v1 -> ... -> expr` through `defs` using cycle-free DFS
// with a visited set, stopping at any variable in `stop_vars` (relation body-arg variables).
Term* resolve_local_def_rec(Theory& th,
                        Term* t,
                        const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                        const std::unordered_set<TermVariable*>& stop_vars,
                        std::unordered_set<TermVariable*>& visiting,
                        int depth = 0) {
    t = strip_annotations(t);
    if (!t || depth > 12) return t;
    if (t->is_variable()) {
        TermVariable* tv = t->as_var();
        if (stop_vars.count(tv) || !visiting.insert(tv).second) return t;
        auto it = defs.find(tv);
        Term* best = t;
        if (it != defs.end()) {
            // Priority 1: direct stop_var
            for (Term* cand : it->second) {
                if (cand->is_variable() && stop_vars.count(cand->as_var())) {
                    visiting.erase(tv);
                    return cand;
                }
            }
            // Priority 2: non-variable compound expression (e.g. (+ 1 E), (store C D O), (+ L E))
            for (Term* cand : it->second) {
                if (cand->is_application() || cand->is_constant()) {
                    Term* r = resolve_local_def_rec(th, cand, defs, stop_vars, visiting, depth + 1);
                    visiting.erase(tv);
                    return r;
                }
            }
            // Priority 3: follow another unvisited variable (avoiding ping-pong cycles!)
            for (Term* cand : it->second) {
                if (cand->is_variable() && !visiting.count(cand->as_var())) {
                    Term* r = resolve_local_def_rec(th, cand, defs, stop_vars, visiting, depth + 1);
                    if (r != cand) {
                        best = r;
                        break;
                    }
                    if (r->is_variable() && stop_vars.count(r->as_var())) {
                        best = r;
                        break;
                    }
                }
            }
        }
        visiting.erase(tv);
        return best;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        bool ch = false;
        for (Term* p : app->parameters()) {
            Term* np = resolve_local_def_rec(th, p, defs, stop_vars, visiting, depth + 1);
            if (np != p) ch = true;
            nps.push_back(np);
        }
        return ch ? th.term(app->function(), nps) : t;
    }
    return t;
}

} // namespace

bool is_clean_ground_val(const Term* t) {
    return t && t->free_vars().empty() && !term_has_leaked_aux_symbol(t);
}

Term* unwrap_store_base(Term* arr) {
    Term* cur = strip_annotations(arr);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        cur = strip_annotations(cur->as_app()->param(0));
    }
    return cur;
}

// Collect all `select` and `store` index terms appearing in `root`, grouped by base array,
// plus array equality/store-chain aliases for precise array-scoped E-matching.
void collect_index_pool(Term* root, IndexPool& pool) {
    if (!root) return;
    TermSet vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if ((nm == smtlib::SELECT && app->num_params() == 2) ||
                (nm == smtlib::STORE && app->num_params() == 3)) {
                Term* base_arr = unwrap_store_base(app->param(0));
                Term* idx = strip_annotations(app->param(1));
                pool.add_for_arr(base_arr, idx);
            } else if (nm == smtlib::EQUALS && app->num_params() == 2 &&
                       app->param(0)->sort()->real_sort()->is_array_sort()) {
                Term* a0 = strip_annotations(app->param(0));
                Term* a1 = strip_annotations(app->param(1));
                Term* b0 = unwrap_store_base(a0);
                Term* b1 = unwrap_store_base(a1);
                if (b0->is_variable() && b1->is_variable() && b0 != b1) {
                    pool.add_alias(b0, b1);
                }
                auto bind_store_lhs = [&](Term* lhs, Term* rhs) {
                    if (!lhs->is_variable()) return;
                    Term* cur = rhs;
                    while (cur && cur->is_application() &&
                           cur->as_app()->function()->name() == smtlib::STORE &&
                           cur->as_app()->num_params() == 3) {
                        pool.add_for_arr(lhs, strip_annotations(cur->as_app()->param(1)));
                        cur = strip_annotations(cur->as_app()->param(0));
                    }
                };
                bind_store_lhs(a0, a1);
                bind_store_lhs(a1, a0);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
}

void sync_clause_array_aliases(const HornClause& c, IndexPool& pool) {
    if (c.head.has_value() && c.body.size() == 1 && c.body[0].rel_id == c.head->rel_id) {
        size_t n = std::min(c.head->args.size(), c.body[0].args.size());
        for (size_t i = 0; i < n; ++i) {
            Term* ha = strip_annotations(c.head->args[i]);
            Term* ba = strip_annotations(c.body[0].args[i]);
            if (ha != ba && ha->sort()->real_sort()->is_array_sort() &&
                ha->is_variable() && ba->is_variable()) {
                pool.add_alias(ha, ba);
            }
        }
    }
    pool.propagate_aliases();
}

void collect_quant_select_idx_pats(Term* body,
                                   TermVariable* qv,
                                   std::vector<std::pair<Term*, Term*>>& out) {
    TermSet vis;
    std::vector<Term*> stk{body};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2) {
                Term* arr = unwrap_store_base(app->param(0));
                Term* idx = strip_annotations(app->param(1));
                if (idx && term_contains_var(idx, qv)) {
                    bool dup = false;
                    for (const auto& [ea, ei] : out) {
                        if (ea == arr && ei == idx) { dup = true; break; }
                    }
                    if (!dup) out.emplace_back(arr, idx);
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

void collect_store_keys_from_val(Term* val, std::vector<Term*>& out_keys) {
    Term* cur = strip_annotations(val);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        out_keys.push_back(strip_annotations(cur->as_app()->param(1)));
        cur = strip_annotations(cur->as_app()->param(0));
    }
}

void collect_select_terms(Term* root, std::vector<ApplicationTerm*>& out) {
    TermSet vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2) {
                out.push_back(app);
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
}

// Negate a lemma cleanly into a conjunction of cube literals.
void negate_lemma_to_cube(Theory& th, Term* lemma, std::vector<Term*>& out_lits) {
    out_lits.clear();
    if (!lemma || lemma == th.true_term()) {
        out_lits.push_back(th.false_term());
        return;
    }
    if (lemma == th.false_term()) return;
    Term* t = strip_annotations(lemma);
    if (t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
        t->as_app()->num_params() == 1) {
        flatten_conjunction(t->as_app()->param(0), out_lits);
        return;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : t->as_app()->parameters()) {
            out_lits.push_back(simplify_chc_term(th, th.mk_not(p)));
        }
        return;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::IMPLIES &&
        t->as_app()->num_params() == 2) {
        flatten_conjunction(t->as_app()->param(0), out_lits);
        out_lits.push_back(simplify_chc_term(th, th.mk_not(t->as_app()->param(1))));
        return;
    }
    out_lits.push_back(simplify_chc_term(th, th.mk_not(t)));
}

Term* negate_cube_to_lemma(Theory& th, std::span<Term* const> cube_lits) {
    if (cube_lits.empty()) return th.false_term();
    std::vector<Term*> disjs;
    disjs.reserve(cube_lits.size());
    for (Term* l : cube_lits) {
        disjs.push_back(simplify_chc_term(th, th.mk_not(l)));
    }
    return simplify_chc_term(th, mk_disj(th, disjs));
}

Term* subst_rel_params(Theory& th,
                       const std::vector<TermVariable*>& params,
                       std::span<Term* const> args,
                       Term* formula) {
    if (!formula || params.empty() || args.empty()) return formula;
    std::unordered_map<TermVariable*, Term*> sub;
    size_t n = std::min(params.size(), args.size());
    sub.reserve(n * 2 + 1);
    for (size_t i = 0; i < n; ++i) sub[params[i]] = args[i];
    return substitute_term(th, formula, sub);
}

size_t bounded_ast_size(Term* root, size_t limit) {
    if (!root) return 0;
    size_t cnt = 0;
    std::vector<Term*> stk{root};
    while (!stk.empty() && cnt <= limit) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t) continue;
        ++cnt;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return cnt;
}

// Soundly simplify a Horn clause constraint ONCE (unletting `(let ...)`, running Boolean unit
// propagation on SeaHorn-style control flags, and exact existential elimination of pure local
// variables defined by top-level `(= v rhs)` while keeping all head/body argument vars intact).
Term* simplify_clause_constraint(Theory& th, const HornClause& c) {
    if (!c.constraint) return th.true_term();
    Term* cur = simplify_chc_term(th, formula_unlet(c.constraint));
    if (!cur || cur == th.true_term() || cur == th.false_term()) return cur;
    if (term_contains_quantifier(cur)) return cur;

    std::unordered_set<TermVariable*> protected_vars;
    auto mark_protected = [&](Term* t) {
        if (!t) return;
        for (TermVariable* fv : t->free_vars()) protected_vars.insert(fv);
    };
    if (c.head.has_value()) {
        for (Term* a : c.head->args) mark_protected(a);
    }
    for (const RelApp& b : c.body) {
        for (Term* a : b.args) mark_protected(a);
    }

    for (int pass = 0; pass < 14; ++pass) {
        std::vector<Term*> conjs;
        flatten_conjunction(cur, conjs);
        if (conjs.empty()) return th.true_term();

        // Phase 1: Boolean unit propagation (keeps protected Bool vars as unit facts!).
        std::unordered_map<TermVariable*, Term*> bsub;
        std::vector<Term*> kept_protected_units;
        for (Term* cj : conjs) {
            Term* s = strip_annotations(cj);
            if (!s) continue;
            if (s == th.false_term()) return th.false_term();
            if (s->is_variable() && s->sort()->is_bool_sort()) {
                TermVariable* v = s->as_var();
                auto it = bsub.find(v);
                if (it != bsub.end()) {
                    if (it->second == th.false_term()) return th.false_term();
                } else {
                    bsub[v] = th.true_term();
                    if (protected_vars.count(v)) kept_protected_units.push_back(v);
                }
            } else if (s->is_application() && s->as_app()->function()->name() == smtlib::NOT &&
                       s->as_app()->num_params() == 1) {
                Term* inner = strip_annotations(s->as_app()->param(0));
                if (inner->is_variable() && inner->sort()->is_bool_sort()) {
                    TermVariable* v = inner->as_var();
                    auto it = bsub.find(v);
                    if (it != bsub.end()) {
                        if (it->second == th.true_term()) return th.false_term();
                    } else {
                        bsub[v] = th.false_term();
                        if (protected_vars.count(v)) kept_protected_units.push_back(th.mk_not(v));
                    }
                }
            } else if (s->is_application() && s->as_app()->function()->name() == smtlib::EQUALS &&
                       s->as_app()->num_params() == 2) {
                Term* a = strip_annotations(s->as_app()->param(0));
                Term* b = strip_annotations(s->as_app()->param(1));
                if (a->is_variable() && (b == th.true_term() || b == th.false_term())) {
                    TermVariable* v = a->as_var();
                    auto it = bsub.find(v);
                    if (it != bsub.end()) {
                        if (it->second != b) return th.false_term();
                    } else {
                        bsub[v] = b;
                        if (protected_vars.count(v)) {
                            kept_protected_units.push_back(b == th.true_term() ? static_cast<Term*>(v) : th.mk_not(v));
                        }
                    }
                } else if (b->is_variable() && (a == th.true_term() || a == th.false_term())) {
                    TermVariable* v = b->as_var();
                    auto it = bsub.find(v);
                    if (it != bsub.end()) {
                        if (it->second != a) return th.false_term();
                    } else {
                        bsub[v] = a;
                        if (protected_vars.count(v)) {
                            kept_protected_units.push_back(a == th.true_term() ? static_cast<Term*>(v) : th.mk_not(v));
                        }
                    }
                }
            }
        }

        if (!bsub.empty()) {
            std::vector<Term*> next_conjs;
            next_conjs.reserve(conjs.size() + kept_protected_units.size());
            for (Term* u : kept_protected_units) next_conjs.push_back(u);
            for (Term* cj : conjs) {
                Term* nc = simplify_chc_term(th, substitute_term(th, cj, bsub));
                if (nc == th.false_term()) return th.false_term();
                if (nc != th.true_term()) next_conjs.push_back(nc);
            }
            Term* next = simplify_chc_term(th, mk_conj(th, next_conjs));
            if (next != cur) {
                cur = next;
                if (cur == th.true_term() || cur == th.false_term()) return cur;
                continue;
            }
        }

        // Phase 2: Exact existential elimination of pure clause-local equalities `(= v rhs)`.
        std::unordered_map<TermVariable*, uint32_t> occ_cnt;
        for (Term* cj : conjs) {
            for (TermVariable* fv : cj->free_vars()) ++occ_cnt[fv];
        }

        std::unordered_map<TermVariable*, Term*> lsub;
        std::unordered_set<TermVariable*> rhs_vars;
        std::unordered_set<size_t> drop_idx;
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* s = strip_annotations(conjs[i]);
            if (!s || !s->is_application() || s->as_app()->function()->name() != smtlib::EQUALS ||
                s->as_app()->num_params() != 2) {
                continue;
            }
            Term* a = strip_annotations(s->as_app()->param(0));
            Term* b = strip_annotations(s->as_app()->param(1));
            if (!a->sort()->equals_sort(b->sort())) continue;
            auto try_elim = [&](Term* lhs, Term* rhs) -> bool {
                if (!lhs->is_variable()) return false;
                TermVariable* v = lhs->as_var();
                if (protected_vars.count(v) || lsub.count(v) || rhs_vars.count(v)) return false;
                if (term_contains_var(rhs, v) || term_contains_quantifier(rhs)) return false;
                // Avoid cyclic chains inside the same batch
                for (TermVariable* rfv : rhs->free_vars()) {
                    if (lsub.count(rfv)) return false;
                }
                uint32_t other_occ = (occ_cnt[v] > 0) ? (occ_cnt[v] - 1) : 0;
                bool simple_rhs = rhs->is_variable() || rhs->is_constant();
                if (!simple_rhs && !(other_occ <= 2 && bounded_ast_size(rhs, 28) <= 28)) return false;
                lsub[v] = rhs;
                for (TermVariable* rfv : rhs->free_vars()) rhs_vars.insert(rfv);
                drop_idx.insert(i);
                return true;
            };
            if (!try_elim(a, b)) try_elim(b, a);
        }

        if (lsub.empty()) break;
        std::vector<Term*> next_conjs;
        next_conjs.reserve(conjs.size());
        for (size_t i = 0; i < conjs.size(); ++i) {
            if (drop_idx.count(i)) continue;
            Term* nc = simplify_chc_term(th, substitute_term(th, conjs[i], lsub));
            if (nc == th.false_term()) return th.false_term();
            if (nc != th.true_term()) next_conjs.push_back(nc);
        }
        Term* next = simplify_chc_term(th, mk_conj(th, next_conjs));
        if (next == cur) break;
        cur = next;
        if (cur == th.true_term() || cur == th.false_term()) return cur;
    }
    return cur;
}

void extract_guarded_eqs(Term* constraint,
                         std::unordered_map<TermVariable*, std::vector<Term*>>& out_defs) {
    if (!constraint) return;
    std::vector<Term*> conjs;
    flatten_conjunction(constraint, conjs);

    auto record_eq = [&](Term* a, Term* b) {
        a = strip_annotations(a);
        b = strip_annotations(b);
        if (a->is_variable() && !term_contains_var(b, a->as_var())) {
            out_defs[a->as_var()].push_back(b);
        }
        if (b->is_variable() && !term_contains_var(a, b->as_var())) {
            out_defs[b->as_var()].push_back(a);
        }
    };

    for (Term* c : conjs) {
        c = strip_annotations(c);
        if (!c->is_application()) continue;
        auto* app = c->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::EQUALS && app->num_params() == 2) {
            record_eq(app->param(0), app->param(1));
        } else if (nm == smtlib::OR) {
            // Check `(or (not flag) ... (= var rhs))`
            for (Term* d : app->parameters()) {
                d = strip_annotations(d);
                if (d->is_application() && d->as_app()->function()->name() == smtlib::EQUALS &&
                    d->as_app()->num_params() == 2) {
                    record_eq(d->as_app()->param(0), d->as_app()->param(1));
                }
            }
        }
    }
}

Term* resolve_local_def(Theory& th,
                        Term* t,
                        const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                        const std::unordered_set<TermVariable*>& stop_vars) {
    std::unordered_set<TermVariable*> visiting;
    return simplify_div_mul_cancel(th, resolve_local_def_rec(th, t, defs, stop_vars, visiting, 0));
}

std::vector<RelArrayMeta> analyze_relations(Theory& th,
                                            const ChcProblem& prob,
                                            const std::vector<Term*>& simp_constraints) {
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelArrayMeta> metas(num_rels);
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    FunctionSymbol* leq_f = th.get_function(smtlib::LEQ, i2);
    FunctionSymbol* lt_f = th.get_function(smtlib::LT, i2);
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
    FunctionSymbol* minus_f = th.get_function(smtlib::MINUS, i2);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, i2);
    FunctionSymbol* mod_f = th.get_function(smtlib::MOD, i2);

    auto get_cc = [&](const HornClause& c) -> Term* {
        return (c.id < simp_constraints.size() && simp_constraints[c.id]) ? simp_constraints[c.id] : c.constraint;
    };

    for (uint32_t r = 0; r < num_rels; ++r) {
        const auto& rel = prob.rels[r];
        for (uint32_t i = 0; i < rel.arity(); ++i) {
            Sort* rs = rel.arg_sorts[i]->real_sort();
            if (rs->is_array_sort()) metas[r].arr_params.push_back(i);
            else if (rs->is_int_sort()) metas[r].int_params.push_back(i);
        }
    }

    // Analyze each clause for self-loop counters, store/select index patterns, and inter-rel maps.
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value() || c.body.size() != 1) continue;
        uint32_t hr = c.head->rel_id;
        uint32_t br = c.body[0].rel_id;
        const auto& hparams = prob.rels[hr].canonical_params;
        const auto& bparams = prob.rels[br].canonical_params;
        Term* cc = get_cc(c);

        std::unordered_map<TermVariable*, std::vector<Term*>> defs;
        extract_guarded_eqs(cc, defs);

        std::unordered_set<TermVariable*> body_arg_vars;
        std::unordered_map<TermVariable*, Term*> bvar_to_canon;
        for (size_t i = 0; i < c.body[0].args.size() && i < bparams.size(); ++i) {
            Term* ba = strip_annotations(c.body[0].args[i]);
            if (ba->is_variable()) {
                body_arg_vars.insert(ba->as_var());
                bvar_to_canon[ba->as_var()] = bparams[i];
            }
        }

        if (hr != br) {
            // Inter-relation transition: record head_param -> body_param mapping.
            RelArrayMeta::IncomingMap imap;
            imap.clause_id = c.id;
            imap.body_rel = br;
            for (size_t i = 0; i < c.head->args.size() && i < hparams.size(); ++i) {
                Term* res = resolve_local_def(th, c.head->args[i], defs, body_arg_vars);
                Term* mapped = substitute_term(th, res, bvar_to_canon);
                imap.head_to_body_arg[hparams[i]] = simplify_chc_term(th, mapped);
            }
            // Extract implied scalar exit conditions (e.g. `flag != 0`, `flag = 0`).
            extract_implied_exit_conds(th, cc, defs, body_arg_vars, bvar_to_canon, imap.exit_conds);

            std::unordered_set<TermVariable*> bcanon_set(bparams.begin(), bparams.end());
            auto is_pure_bterm = [&](Term* mt) -> bool {
                if (!mt) return false;
                for (TermVariable* fv : mt->free_vars()) {
                    if (!bcanon_set.count(fv)) return false;
                }
                return true;
            };
            auto is_good_bound_expr = [&](Term* mt) -> bool {
                if (!is_pure_bterm(mt)) return false;
                if (mt->is_variable()) return true;
                if (mt->is_constant() && mt->as_const()->is_numeral()) {
                    return mt->as_const()->as_bigint() > BigInt(0);
                }
                if (mt->is_application() && mt->as_app()->function()->name() == smtlib::DIV &&
                    mt->as_app()->num_params() == 2) {
                    return true;
                }
                return false;
            };

            // Scan exit comparisons like `(<= bound counter)` in constraint (resolving `(div (* c x) c)`!)
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> stk{cc};
            while (!stk.empty()) {
                Term* t = strip_annotations(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second || !t->is_application()) continue;
                auto* app = t->as_app();
                std::string_view nm = app->function()->name();
                if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT ||
                     nm == smtlib::EQUALS) && app->num_params() == 2 &&
                    app->param(0)->sort()->real_sort()->is_int_sort()) {
                    Term* a0 = simplify_chc_term(
                        th, substitute_term(th, resolve_local_def(th, app->param(0), defs, body_arg_vars), bvar_to_canon));
                    Term* a1 = simplify_chc_term(
                        th, substitute_term(th, resolve_local_def(th, app->param(1), defs, body_arg_vars), bvar_to_canon));
                    if (a0 != a1) {
                        if (a0->is_variable() && bcanon_set.count(a0->as_var()) && is_good_bound_expr(a1)) {
                            imap.exit_bound_pairs.emplace_back(a0->as_var(), a1);
                        }
                        if (a1->is_variable() && bcanon_set.count(a1->as_var()) && is_good_bound_expr(a0)) {
                            imap.exit_bound_pairs.emplace_back(a1->as_var(), a0);
                        }
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
            metas[hr].incoming_maps.push_back(std::move(imap));
            continue;
        }

        // Self-loop on relation `hr`!
        RelArrayMeta& meta = metas[hr];
        auto push_unique_var = [](std::vector<TermVariable*>& vec, TermVariable* v) {
            if (v && std::find(vec.begin(), vec.end(), v) == vec.end()) vec.push_back(v);
        };
        auto push_unique_term = [](std::vector<Term*>& vec, Term* t) {
            if (t && std::find(vec.begin(), vec.end(), t) == vec.end()) vec.push_back(t);
        };
        std::unordered_set<TermVariable*> hcanon_set(hparams.begin(), hparams.end());
        auto is_good_self_bound = [&](Term* mt) -> bool {
            if (!mt) return false;
            for (TermVariable* fv : mt->free_vars()) {
                if (!hcanon_set.count(fv)) return false;
            }
            if (mt->is_variable()) return true;
            if (mt->is_constant() && mt->as_const()->is_numeral()) {
                return mt->as_const()->as_bigint() > BigInt(0);
            }
            if (mt->is_application() && mt->as_app()->function()->name() == smtlib::DIV &&
                mt->as_app()->num_params() == 2) {
                return true;
            }
            return false;
        };

        // 1. Detect counters: head_arg[i] resolves to `body_arg[i] + c` (c != 0)
        for (uint32_t pi : meta.int_params) {
            Term* ha = resolve_local_def(th, c.head->args[pi], defs, body_arg_vars);
            Term* hc = simplify_chc_term(th, substitute_term(th, ha, bvar_to_canon));
            SMTAffineTerm aff = SMTAffineTerm::from_term(hc);
            if (aff.num_summands() == 1 && !aff.constant().is_zero() && aff.constant().is_integral()) {
                for (const auto& se : aff.summands()) {
                    if (se.key == hparams[pi] && se.value == Rational::one()) {
                        push_unique_var(meta.counters, hparams[pi]);
                        BigInt step_abs = aff.constant().numerator().abs();
                        if (step_abs > BigInt(1) && step_abs <= BigInt(64)) {
                            int64_t st = step_abs.to_i64();
                            if (std::find(meta.strides.begin(), meta.strides.end(), st) == meta.strides.end()) {
                                meta.strides.push_back(st);
                            }
                            meta.counter_steps.emplace_back(hparams[pi], st);
                        }
                    }
                }
            }
        }

        // 2. Detect base pointers, strides, bounds, and paired-array writes from store/select in constraint.
        struct WriteInfo {
            TermVariable* arr = nullptr;
            Term* idx_canon = nullptr;
        };
        std::vector<WriteInfo> writes;

        TermSet vis;
        std::vector<Term*> stk{cc};
        for (Term* ha : c.head->args) stk.push_back(ha);
        while (!stk.empty()) {
            Term* t = strip_annotations(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second || !t->is_application()) continue;
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if ((nm == smtlib::STORE && app->num_params() == 3) ||
                (nm == smtlib::SELECT && app->num_params() == 2)) {
                Term* arr_res = resolve_local_def(th, app->param(0), defs, body_arg_vars);
                Term* idx_res = resolve_local_def(th, app->param(1), defs, body_arg_vars);
                Term* arr_c = substitute_term(th, arr_res, bvar_to_canon);
                Term* idx_c = simplify_chc_term(th, substitute_term(th, idx_res, bvar_to_canon));

                if (nm == smtlib::STORE && arr_c->is_variable() &&
                    arr_c->sort()->real_sort()->is_array_sort() && hcanon_set.count(arr_c->as_var())) {
                    push_unique_var(meta.written_arrs, arr_c->as_var());
                }

                if (idx_c->sort()->real_sort()->is_int_sort()) {
                    SMTAffineTerm iaff = SMTAffineTerm::from_term(idx_c);
                    for (const auto& se : iaff.summands()) {
                        if (!se.key->is_variable()) continue;
                        TermVariable* tv = se.key->as_var();
                        bool is_ctr = std::find(meta.counters.begin(), meta.counters.end(), tv) != meta.counters.end();
                        if (is_ctr && se.value.is_integral()) {
                            BigInt av = se.value.numerator().abs();
                            if (av > BigInt(1) && av <= BigInt(64)) {
                                int64_t st = av.to_i64();
                                if (std::find(meta.strides.begin(), meta.strides.end(), st) == meta.strides.end()) {
                                    meta.strides.push_back(st);
                                }
                            }
                        } else if (!is_ctr && se.value == Rational::one() && hcanon_set.count(tv)) {
                            push_unique_var(meta.base_ptrs, tv);
                        }
                    }
                    if (arr_c->is_variable() && arr_c->sort()->real_sort()->is_array_sort()) {
                        writes.push_back(WriteInfo{arr_c->as_var(), idx_c});
                    }
                }
            } else if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
                       app->num_params() == 2 && app->param(0)->sort()->real_sort()->is_int_sort()) {
                Term* a0 = simplify_chc_term(
                    th, substitute_term(th, resolve_local_def(th, app->param(0), defs, body_arg_vars), bvar_to_canon));
                Term* a1 = simplify_chc_term(
                    th, substitute_term(th, resolve_local_def(th, app->param(1), defs, body_arg_vars), bvar_to_canon));
                if (a0 != a1) {
                    bool c0 = a0->is_variable() &&
                              std::find(meta.counters.begin(), meta.counters.end(), a0->as_var()) != meta.counters.end();
                    bool c1 = a1->is_variable() &&
                              std::find(meta.counters.begin(), meta.counters.end(), a1->as_var()) != meta.counters.end();
                    if (c0 && !c1 && is_good_self_bound(a1)) push_unique_term(meta.bounds, a1);
                    if (c1 && !c0 && is_good_self_bound(a0)) push_unique_term(meta.bounds, a0);
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }

        // 3. Detect paired array index relations (shift or reverse) from writes/reads in the same loop.
        for (size_t i = 0; i < writes.size(); ++i) {
            for (size_t j = i + 1; j < writes.size(); ++j) {
                if (writes[i].arr == writes[j].arr) continue;
                SMTAffineTerm d = SMTAffineTerm::from_term(writes[j].idx_canon);
                d.add(Rational::mone(), SMTAffineTerm::from_term(writes[i].idx_canon));
                bool mentions_ctr = false;
                for (TermVariable* ctr : meta.counters) {
                    for (const auto& se : d.summands()) {
                        if (se.key == ctr) mentions_ctr = true;
                    }
                }
                if (!mentions_ctr) {
                    meta.paired_arrays.push_back(PairedArrayRelation{
                        writes[i].arr, writes[j].arr, false, simplify_chc_term(th, d.to_term(th, is))});
                    continue;
                }
                SMTAffineTerm s = SMTAffineTerm::from_term(writes[j].idx_canon);
                s.add(Rational::one(), SMTAffineTerm::from_term(writes[i].idx_canon));
                bool sum_mentions_ctr = false;
                for (TermVariable* ctr : meta.counters) {
                    for (const auto& se : s.summands()) {
                        if (se.key == ctr) sum_mentions_ctr = true;
                    }
                }
                if (!sum_mentions_ctr) {
                    meta.paired_arrays.push_back(PairedArrayRelation{
                        writes[i].arr, writes[j].arr, true, simplify_chc_term(th, s.to_term(th, is))});
                }
            }
        }
    }

    // Build candidate RangeGuards per relation (also propagating base/bounds from incoming relations).
    for (uint32_t r = 0; r < num_rels; ++r) {
        RelArrayMeta& meta = metas[r];
        if (meta.arr_params.empty()) continue;

        // Also scan all clauses touching `r` for `(+ base var)` patterns in select/store.
        std::unordered_set<TermVariable*> rcanon_set(
            prob.rels[r].canonical_params.begin(), prob.rels[r].canonical_params.end());
        for (const HornClause& c : prob.clauses) {
            Term* cc = get_cc(c);
            for (const RelApp& b : c.body) {
                if (b.rel_id != r) continue;
                std::unordered_map<TermVariable*, std::vector<Term*>> defs;
                extract_guarded_eqs(cc, defs);
                std::unordered_set<TermVariable*> bvars;
                std::unordered_map<TermVariable*, Term*> b2c;
                for (size_t i = 0; i < b.args.size() && i < prob.rels[r].canonical_params.size(); ++i) {
                    Term* ba = strip_annotations(b.args[i]);
                    if (ba->is_variable()) {
                        bvars.insert(ba->as_var());
                        b2c[ba->as_var()] = prob.rels[r].canonical_params[i];
                    }
                }
                TermSet vis;
                std::vector<Term*> stk{cc};
                while (!stk.empty()) {
                    Term* t = strip_annotations(stk.back());
                    stk.pop_back();
                    if (!t || !vis.insert(t).second || !t->is_application()) continue;
                    auto* app = t->as_app();
                    if ((app->function()->name() == smtlib::SELECT && app->num_params() == 2) ||
                        (app->function()->name() == smtlib::STORE && app->num_params() == 3)) {
                        Term* ir = resolve_local_def(th, app->param(1), defs, bvars);
                        Term* ic = simplify_chc_term(th, substitute_term(th, ir, b2c));
                        if (ic->sort()->real_sort()->is_int_sort()) {
                            SMTAffineTerm iaff = SMTAffineTerm::from_term(ic);
                            for (const auto& se : iaff.summands()) {
                                if (!se.key->is_variable()) continue;
                                TermVariable* tv = se.key->as_var();
                                if (!rcanon_set.count(tv)) continue;
                                bool is_c = std::find(meta.counters.begin(), meta.counters.end(), tv) != meta.counters.end();
                                if (!is_c && se.value == Rational::one()) {
                                    if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), tv) == meta.base_ptrs.end()) {
                                        meta.base_ptrs.push_back(tv);
                                    }
                                }
                            }
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                }
            }
        }

        // Deduplicate & construct candidate guards.
        TermVariable* qv = th.create_fresh_term_variable("q", is);
        TermSet seen_g;
        auto add_rg = [&](Term* g, Term* base, Term* upper, int64_t stride = 1) {
            g = simplify_chc_term(th, g);
            if (!g || !seen_g.insert(g).second) return;
            if (meta.range_guards.size() >= 64) return;
            meta.range_guards.push_back(RangeGuard{qv, g, base, upper, stride});
        };

        Term* zero = th.numeral(0, is);
        // Priority 1: Base-pointer + bound/counter half-open intervals `[base, base + hi)`
        // Put bounds (`P`/`N`/`100000`/`(div N 2)`) BEFORE counters (`E`/`G`) so full-range
        // invariants are tested before partial-checked-prefix invariants on checking loops!
        std::vector<Term*> uppers;
        for (Term* b : meta.bounds) uppers.push_back(b);
        for (TermVariable* c : meta.counters) {
            if (std::find(uppers.begin(), uppers.end(), static_cast<Term*>(c)) == uppers.end()) {
                uppers.push_back(c);
            }
        }
        // Include remaining Int params as fallback bounds (up to 4) if bounds is empty
        if (uppers.size() < 4) {
            for (uint32_t pi : meta.int_params) {
                TermVariable* p = prob.rels[r].canonical_params[pi];
                if (std::find(meta.base_ptrs.begin(), meta.base_ptrs.end(), p) != meta.base_ptrs.end()) continue;
                if (std::find(uppers.begin(), uppers.end(), static_cast<Term*>(p)) == uppers.end()) {
                    uppers.push_back(p);
                    if (uppers.size() >= 5) break;
                }
            }
        }

        for (TermVariable* base : meta.base_ptrs) {
            for (Term* hi : uppers) {
                if (static_cast<Term*>(base) == hi) continue;
                Term* hi_end = th.term(plus_f, base, hi);
                add_rg(th.mk_and(th.term(leq_f, base, qv), th.term(lt_f, qv, hi_end)), base, hi, 1);
                for (int64_t st : meta.strides) {
                    if (st <= 1) continue;
                    Term* st_t = th.numeral(st, is);
                    Term* mod_eq = th.mk_eq(th.term(mod_f, th.term(minus_f, qv, base), st_t), zero);
                    // Both counter-stepped `[base, base + hi)` AND scaled `[base, base + st * hi)`!
                    add_rg(th.mk_and(std::array<Term*, 3>{
                               th.term(leq_f, base, qv), th.term(lt_f, qv, hi_end), mod_eq}),
                           base, hi, st);
                    Term* hi_st = th.term(plus_f, base, th.term(mul_f, st_t, hi));
                    add_rg(th.mk_and(std::array<Term*, 3>{
                               th.term(leq_f, base, qv), th.term(lt_f, qv, hi_st), mod_eq}),
                           base, hi, st);
                }
            }
        }
        // Priority 2: Direct `[0, hi)` and `[0, hi]` intervals
        for (Term* hi : uppers) {
            add_rg(th.mk_and(th.term(leq_f, zero, qv), th.term(lt_f, qv, hi)), nullptr, hi, 1);
            for (int64_t st : meta.strides) {
                if (st <= 1) continue;
                Term* st_t = th.numeral(st, is);
                Term* mod_eq = th.mk_eq(th.term(mod_f, qv, st_t), zero);
                add_rg(th.mk_and(std::array<Term*, 3>{
                           th.term(leq_f, zero, qv), th.term(lt_f, qv, hi), mod_eq}),
                       nullptr, hi, st);
            }
        }
        for (TermVariable* base : meta.base_ptrs) {
            for (Term* hi : uppers) {
                if (static_cast<Term*>(base) == hi) continue;
                Term* hi_end = th.term(plus_f, base, hi);
                add_rg(th.mk_and(th.term(leq_f, base, qv), th.term(leq_f, qv, hi_end)), base, hi, 1);
            }
        }
        // Priority 3: Tail intervals `[base + ctr, base + bound)` (for decrementing / in-place loops)
        for (TermVariable* base : meta.base_ptrs) {
            for (TermVariable* ctr : meta.counters) {
                for (Term* bnd : meta.bounds) {
                    if (static_cast<Term*>(ctr) == bnd || static_cast<Term*>(base) == bnd || base == ctr) continue;
                    add_rg(th.mk_and(th.term(leq_f, th.term(plus_f, base, ctr), qv),
                                     th.term(lt_f, qv, th.term(plus_f, base, bnd))),
                           base, bnd, 1);
                }
            }
        }
    }

    return metas;
}

// =========================================================================
// 1-Var / 2-Var Quantifier Instantiation & MBQI Model Refinement
// =========================================================================

// Collect ground instantiation candidates for `qv` (excluding patterns mentioning `other_qv`)
// via strict array-scoped E-matching + affine select-pattern matching.
void collect_affine_q_cands(Theory& th,
                            QuantifiedFormula* q,
                            TermVariable* qv,
                            TermVariable* other_qv,
                            const std::vector<Term*>& ground_indices,
                            size_t max_cands,
                            std::vector<Term*>& out_cands,
                            const IndexPool* pool) {
    Sort* qs = qv->sort()->real_sort();
    TermSet seen_c;
    auto push_c = [&](Term* t) {
        if (!t || !t->sort()->real_sort()->equals_sort(qs)) return;
        if (out_cands.size() >= max_cands) return;
        if (seen_c.insert(t).second) out_cands.push_back(t);
    };

    std::vector<std::pair<Term*, Term*>> pats;
    collect_quant_select_idx_pats(q->subformula(), qv, pats);

    if (!pool) {
        for (Term* gi : ground_indices) push_c(gi);
    } else if (pats.empty()) {
        // Pure non-array quantifier: match against all known indices.
        for (Term* gi : pool->all) push_c(gi);
        return;
    }

    for (const auto& [pat_arr, pat] : pats) {
        if (other_qv && term_contains_var(pat, other_qv)) continue;
        auto get_src = [&]() -> const std::vector<Term*>* {
            if (!pool) return &ground_indices;
            if (!pat_arr->is_variable()) return &pool->all;
            auto it = pool->by_arr.find(pat_arr);
            if (it != pool->by_arr.end() && !it->second.empty()) return &it->second;
            return nullptr; // Array not touched in this clause/head -> no cross-array garbage!
        };
        const std::vector<Term*>* src = get_src();
        if (!src || src->empty()) continue;

        if (!qs->is_int_sort()) {
            if (pat == qv) {
                for (Term* gi : *src) push_c(gi);
            }
            continue;
        }

        SMTAffineTerm paff = SMTAffineTerm::from_term(pat);
        Rational cq = Rational::zero();
        for (const auto& se : paff.summands()) {
            if (se.key == qv) { cq = se.value; break; }
        }
        if (cq.is_zero() || !cq.is_integral()) continue;
        bool nested = false;
        for (const auto& se : paff.summands()) {
            if (se.key != qv && term_contains_var(se.key, qv)) { nested = true; break; }
        }
        if (nested) continue;
        SMTAffineTerm rest = paff;
        rest.add(cq.negate(), qv);
        BigInt ci = cq.numerator();

        for (Term* gi : *src) {
            if (!gi->sort()->real_sort()->is_int_sort()) continue;
            SMTAffineTerm diff = SMTAffineTerm::from_term(gi);
            diff.add(Rational::mone(), rest);
            if (ci == BigInt(1)) {
                push_c(simplify_chc_term(th, diff.to_term(th, th.int_sort())));
            } else if (ci == BigInt(-1)) {
                diff.negate();
                push_c(simplify_chc_term(th, diff.to_term(th, th.int_sort())));
            } else {
                BigInt abs_c = ci.abs();
                bool all_div = diff.constant().is_integral() &&
                               BigInt::smt_mod(diff.constant().numerator(), abs_c).is_zero();
                for (const auto& se : diff.summands()) {
                    if (!se.value.is_integral() ||
                        !BigInt::smt_mod(se.value.numerator(), abs_c).is_zero()) {
                        all_div = false;
                        break;
                    }
                }
                if (all_div) {
                    diff.mul(Rational::one().div(cq));
                    push_c(simplify_chc_term(th, diff.to_term(th, th.int_sort())));
                }
            }
        }
    }
}

// Build sound ground instantiations of a positive 1-var or 2-var universal formula
// using array-scoped `IndexPool` (or raw `ground_indices`) + affine select-pattern matching.
void instantiate_quant_into(Theory& th,
                            uint32_t max_inst_per_quant,
                            QuantifiedFormula* q,
                            const std::vector<Term*>& ground_indices,
                            std::vector<Term*>& out_insts,
                            TermSet& seen_inst,
                            const IndexPool* pool) {
    if (!q || !q->is_forall()) return;
    const size_t nv = q->variables().size();
    if (nv == 1) {
        TermVariable* qv = q->variables()[0];
        std::vector<Term*> cands;
        collect_affine_q_cands(th, q, qv, nullptr, ground_indices, max_inst_per_quant, cands, pool);
        for (Term* cand : cands) {
            std::unordered_map<TermVariable*, Term*> sub{{qv, cand}};
            Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
            if (inst && inst != th.true_term() && seen_inst.insert(inst).second) {
                out_insts.push_back(inst);
            }
        }
    } else if (nv == 2) {
        TermVariable* q0 = q->variables()[0];
        TermVariable* q1 = q->variables()[1];
        std::vector<Term*> c0, c1;
        const size_t side_cap = std::min<size_t>(12, max_inst_per_quant);
        collect_affine_q_cands(th, q, q0, q1, ground_indices, side_cap, c0, pool);
        collect_affine_q_cands(th, q, q1, q0, ground_indices, side_cap, c1, pool);
        const size_t pair_cap = max_inst_per_quant * 2;
        size_t emitted = 0;
        for (Term* a : c0) {
            for (Term* b : c1) {
                if (emitted >= pair_cap) return;
                std::unordered_map<TermVariable*, Term*> sub{{q0, a}, {q1, b}};
                Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
                if (inst && inst != th.true_term() && seen_inst.insert(inst).second) {
                    out_insts.push_back(inst);
                    ++emitted;
                }
            }
        }
    }
}

// Check whether a ground quantifier instantiation is ACTUALLY violated in `worker`'s current SAT model.
bool is_inst_violated_in_model(Theory& th, ChcWorkerSolver& worker, Term* inst) {
    if (!inst || inst == th.true_term()) return false;
    Term* s = strip_annotations(inst);
    if (s->is_application() && s->as_app()->function()->name() == smtlib::IMPLIES &&
        s->as_app()->num_params() == 2) {
        Term* gev = worker.eval(s->as_app()->param(0));
        if (gev == th.false_term()) return false; // Vacuously satisfied!
        Term* pev = worker.eval(s->as_app()->param(1));
        return pev != th.true_term();
    }
    Term* ev = worker.eval(inst);
    return ev != th.true_term();
}

// Perform up to 3 TRUE MBQI refinement rounds on a SAT model of `worker`: ONLY assert
// instantiations that are ACTUALLY VIOLATED in the current SAT model (avoiding spurious
// Nelson-Oppen shared-term explosion on genuine SAT countermodels!).
LBool refine_quant_sat_model(Theory& th,
                             const TimeoutHandler* timeout,
                             ChcWorkerSolver& worker,
                             const std::vector<QuantifiedFormula*>& active_quants,
                             const std::vector<Term*>& extra_ref_terms,
                             const std::vector<Term*>& worker_assumps,
                             TermSet& seen_inst) {
    if (active_quants.empty()) return LBool::SAT;

    // Collect array variables referenced by active_quants so we can inspect model store keys.
    std::vector<Term*> q_arrays;
    TermSet seen_arr;
    for (QuantifiedFormula* q : active_quants) {
        TermSet vis;
        std::vector<Term*> stk{q->subformula()};
        while (!stk.empty()) {
            Term* t = strip_annotations(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->sort()->real_sort()->is_array_sort() && t->is_variable()) {
                if (seen_arr.insert(t).second) q_arrays.push_back(t);
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
    }

    std::vector<Term*> all_known = extra_ref_terms;
    TermSet seen_known(all_known.begin(), all_known.end());
    LBool st = LBool::SAT;
    for (int round = 0; round < 3 && st == LBool::SAT; ++round) {
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        std::vector<Term*> model_indices;
        TermSet seen_mi;
        auto push_mi = [&](Term* t) {
            if (t && is_clean_ground_val(t)) {
                if (seen_mi.insert(t).second) model_indices.push_back(t);
                if (seen_known.insert(t).second) all_known.push_back(t);
            }
        };
        for (Term* rt : extra_ref_terms) {
            if (Term* ev = worker.eval(rt)) push_mi(ev);
        }
        for (Term* arr : q_arrays) {
            if (Term* av = worker.eval(arr)) {
                std::vector<Term*> keys;
                collect_store_keys_from_val(av, keys);
                for (Term* k : keys) push_mi(k);
            }
        }

        std::vector<Term*> new_insts;
        constexpr size_t kMaxViolPerRound = 16;
        for (QuantifiedFormula* q : active_quants) {
            if (new_insts.size() >= kMaxViolPerRound) break;
            if (q->variables().size() == 1) {
                TermVariable* qv = q->variables()[0];
                std::vector<Term*> cands;
                collect_affine_q_cands(th, q, qv, nullptr, (round == 0 ? all_known : model_indices), 16, cands);
                for (Term* cand : cands) {
                    if (new_insts.size() >= kMaxViolPerRound) break;
                    std::unordered_map<TermVariable*, Term*> sub{{qv, cand}};
                    Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
                    if (inst && inst != th.true_term() && !seen_inst.count(inst) &&
                        is_inst_violated_in_model(th, worker, inst)) {
                        seen_inst.insert(inst);
                        new_insts.push_back(inst);
                    }
                }
            } else if (q->variables().size() == 2) {
                TermVariable* q0 = q->variables()[0];
                TermVariable* q1 = q->variables()[1];
                std::vector<Term*> mc0, mc1, ac0, ac1;
                collect_affine_q_cands(th, q, q0, q1, model_indices, 8, mc0);
                collect_affine_q_cands(th, q, q1, q0, model_indices, 8, mc1);
                collect_affine_q_cands(th, q, q0, q1, all_known, 12, ac0);
                collect_affine_q_cands(th, q, q1, q0, all_known, 12, ac1);
                auto try_pair = [&](Term* a, Term* b) {
                    if (new_insts.size() >= kMaxViolPerRound) return;
                    std::unordered_map<TermVariable*, Term*> sub{{q0, a}, {q1, b}};
                    Term* inst = simplify_chc_term(th, substitute_term(th, q->subformula(), sub));
                    if (inst && inst != th.true_term() && !seen_inst.count(inst) &&
                        is_inst_violated_in_model(th, worker, inst)) {
                        seen_inst.insert(inst);
                        new_insts.push_back(inst);
                    }
                };
                for (Term* a : mc0) for (Term* b : ac1) try_pair(a, b);
                for (Term* a : ac0) for (Term* b : mc1) try_pair(a, b);
            }
        }
        if (new_insts.empty()) break;
        for (Term* ni : new_insts) worker.assert_formula(ni);
        st = worker_assumps.empty() ? worker.check_sat()
                                    : worker.check_sat_assuming_worker(worker_assumps);
    }
    return st;
}

} // namespace helix::chc::quant_detail
