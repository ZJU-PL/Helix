#include "fo/fo_clausifier_internal.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo::detail {

bool FoClausifier::clausify_top(Term* f, bool pol,
                  std::vector<FoTermId>& univ_vars,
                  uint16_t& next_var_idx,
                  std::unordered_map<TermVariable*, FoTermId>& env,
                  uint32_t split_depth) {
    f = unwrap_annot(f);
    if (!f || is_expired() || clause_limit_hit_) return false;
    if (f == th_.true_term()) {
        if (!pol) mark_trivial_unsat();
        return true;
    }
    if (f == th_.false_term()) {
        if (pol) mark_trivial_unsat();
        return true;
    }
    if (f->is_application()) {
        auto* app = f->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            return clausify_top(app->parameters()[0], !pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (pol && nm == smtlib::AND) {
            for (Term* p : app->parameters()) {
                if (!clausify_top(p, true, univ_vars, next_var_idx, env, split_depth)) return false;
                if (res_.trivially_unsat) return true;
            }
            return true;
        }
        if (!pol && nm == smtlib::OR) {
            for (Term* p : app->parameters()) {
                if (!clausify_top(p, false, univ_vars, next_var_idx, env, split_depth)) return false;
                if (res_.trivially_unsat) return true;
            }
            return true;
        }
        // Small CNF distribution for `(or (and A B) (and C D))` (avoids Tseitin overhead on biconditionals!).
        // Strictly size-bounded so large Boogie/Why3 VCs go through linear Plaisted-Greenbaum Tseitin!
        if (((pol && nm == smtlib::OR) || (!pol && nm == smtlib::AND)) &&
            app->num_params() >= 2 && split_depth < 4 && term_size_le(f, 80)) {
            size_t prod = 1;
            int split_idx = -1;
            std::vector<Term*> best_conjs;
            for (size_t i = 0; i < app->num_params(); ++i) {
                std::vector<Term*> cjs;
                if (extract_top_conjuncts(app->parameters()[i], pol, cjs)) {
                    prod = std::min<size_t>(prod * cjs.size(), 100);
                    if (split_idx < 0) {
                        split_idx = static_cast<int>(i);
                        best_conjs = std::move(cjs);
                    }
                }
            }
            if (split_idx >= 0 && prod <= 8 && best_conjs.size() <= 4) {
                bool siblings_small = true;
                for (size_t i = 0; i < app->num_params(); ++i) {
                    if (static_cast<int>(i) == split_idx) continue;
                    if (!term_size_le(app->parameters()[i], 20)) {
                        siblings_small = false;
                        break;
                    }
                }
                if (siblings_small) {
                    std::vector<Term*> new_args(app->parameters().begin(), app->parameters().end());
                    for (Term* cj : best_conjs) {
                        new_args[static_cast<size_t>(split_idx)] = cj;
                        Term* next_f = pol ? static_cast<Term*>(th_.mk_or(new_args))
                                           : static_cast<Term*>(th_.mk_and(new_args));
                        if (!clausify_top(next_f, pol, univ_vars, next_var_idx, env, split_depth + 1)) {
                            return false;
                        }
                        if (res_.trivially_unsat) return true;
                    }
                    return true;
                }
            }
        }
        if (nm == smtlib::IMPLIES && app->num_params() > 2) {
            return clausify_top(binarize_implies(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            // Constant simplification (kills Isabelle's `(=> A false)` double-negation encoding!):
            if (b == th_.false_term()) return clausify_top(a, !pol, univ_vars, next_var_idx, env, split_depth);
            if (a == th_.true_term()) return clausify_top(b, pol, univ_vars, next_var_idx, env, split_depth);
            if (a == th_.false_term() || b == th_.true_term()) {
                if (!pol) mark_trivial_unsat();
                return true;
            }
            if (!pol) {
                if (!clausify_top(a, true, univ_vars, next_var_idx, env, split_depth)) return false;
                if (res_.trivially_unsat) return true;
                return clausify_top(b, false, univ_vars, next_var_idx, env, split_depth);
            }
            // `pol == true`: split curried `(=> H1 (=> H2 ... C))` when `C` is conjunctive or `false`!
            if (split_depth < 4) {
                std::vector<Term*> hyps{a};
                Term* cons = b;
                while (cons && cons->is_application() &&
                       cons->as_app()->function()->name() == smtlib::IMPLIES &&
                       cons->as_app()->num_params() == 2) {
                    hyps.push_back(unwrap_annot(cons->as_app()->parameters()[0]));
                    cons = unwrap_annot(cons->as_app()->parameters()[1]);
                }
                if (cons == th_.true_term()) return true;
                if (cons == th_.false_term() && hyps.size() == 1) {
                    return clausify_top(hyps[0], false, univ_vars, next_var_idx, env, split_depth);
                }
                if (cons && cons->is_application() &&
                    cons->as_app()->function()->name() == smtlib::AND &&
                    hyps.size() <= 8) {
                    bool hyps_small = true;
                    for (Term* h : hyps) {
                        if (!term_size_le(h, 24)) { hyps_small = false; break; }
                    }
                    if (hyps_small) {
                        Term* h_all = hyps.size() == 1 ? hyps[0] : static_cast<Term*>(th_.mk_and(hyps));
                        for (Term* cp : cons->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(h_all, cp), true, univ_vars, next_var_idx, env, split_depth + 1))
                                return false;
                            if (res_.trivially_unsat) return true;
                        }
                        return true;
                    }
                }
                // `(=> (or a1 a2) b)` -> `(=> a1 b) ∧ (=> a2 b)` (when small)
                if (hyps.size() == 1 && a->is_application() &&
                    a->as_app()->function()->name() == smtlib::OR &&
                    a->as_app()->num_params() <= 4 && term_size_le(b, 24)) {
                    for (Term* ap : a->as_app()->parameters()) {
                        if (!clausify_top(th_.mk_implies(ap, b), true, univ_vars, next_var_idx, env, split_depth + 1))
                            return false;
                        if (res_.trivially_unsat) return true;
                    }
                    return true;
                }
            }
        }
        if (app->function()->is_chainable() && app->num_params() > 2 && nm != smtlib::EQUALS) {
            return clausify_top(binarize_chainable(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (nm == smtlib::EQUALS && app->num_params() > 2) {
            return clausify_top(binarize_eq_chain(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (nm == smtlib::XOR && app->num_params() > 2) {
            return clausify_top(binarize_xor(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        // Direct top-level `ite` splitting on non-Bool equalities (`(= (ite c t1 t2) rhs)` ->
        // `(c => t1 = rhs) ∧ (¬c => t2 = rhs)`), avoiding `@fo_sk` indirection!
        if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
            !app->parameters()[0]->sort()->real_sort()->is_bool_sort() && split_depth < 3) {
            Term* lhs = unwrap_annot(app->parameters()[0]);
            Term* rhs = unwrap_annot(app->parameters()[1]);
            const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
            auto is_ite_app = [](Term* x) noexcept {
                return x && x->is_application() && x->as_app()->function()->is_intern() &&
                       x->as_app()->function()->name() == smtlib::ITE &&
                       x->as_app()->num_params() == 3;
            };
            if (is_ite_app(lhs) || is_ite_app(rhs)) {
                const bool lhs_ite = is_ite_app(lhs);
                auto* iapp = (lhs_ite ? lhs : rhs)->as_app();
                Term* other = lhs_ite ? rhs : lhs;
                Term* c = iapp->parameters()[0];
                if (term_size_le(other, 24) && term_size_le(c, 32)) {
                    Term* t1 = iapp->parameters()[1];
                    Term* t2 = iapp->parameters()[2];
                    Term* eq1 = th_.mk_eq(lhs_ite ? t1 : other, lhs_ite ? other : t1);
                    Term* eq2 = th_.mk_eq(lhs_ite ? t2 : other, lhs_ite ? other : t2);
                    if (!want_eq) {
                        eq1 = th_.mk_not(eq1);
                        eq2 = th_.mk_not(eq2);
                    }
                    if (!clausify_top(th_.mk_implies(c, eq1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(th_.mk_not(c), eq2), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
        }
        if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
            app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
            if (a == th_.true_term()) return clausify_top(b, want_eq, univ_vars, next_var_idx, env, split_depth);
            if (b == th_.true_term()) return clausify_top(a, want_eq, univ_vars, next_var_idx, env, split_depth);
            if (a == th_.false_term()) return clausify_top(b, !want_eq, univ_vars, next_var_idx, env, split_depth);
            if (b == th_.false_term()) return clausify_top(a, !want_eq, univ_vars, next_var_idx, env, split_depth);
            if (split_depth < 3 && term_size_le(a, 24) && term_size_le(b, 24)) {
                if (want_eq) {
                    if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
                } else {
                    if (!clausify_top(th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    if (res_.trivially_unsat) return true;
                    return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
        }
        if (nm == smtlib::XOR && app->num_params() == 2 && split_depth < 3 &&
            term_size_le(app->parameters()[0], 24) && term_size_le(app->parameters()[1], 24)) {
            Term* a = app->parameters()[0];
            Term* b = app->parameters()[1];
            if (pol) {
                if (!clausify_top(th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                if (res_.trivially_unsat) return true;
                return clausify_top(th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
            } else {
                if (!clausify_top(th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                if (res_.trivially_unsat) return true;
                return clausify_top(th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
            }
        }
        if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 3 &&
            term_size_le(app->parameters()[0], 24)) {
            Term* c = app->parameters()[0];
            Term* t1 = app->parameters()[1];
            Term* t2 = app->parameters()[2];
            if (pol) {
                if (!clausify_top(th_.mk_implies(c, t1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                if (res_.trivially_unsat) return true;
                return clausify_top(th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, next_var_idx, env, split_depth + 1);
            } else {
                if (!clausify_top(th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                if (res_.trivially_unsat) return true;
                return clausify_top(th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, next_var_idx, env, split_depth + 1);
            }
        }
        if (pol && nm == smtlib::DISTINCT && app->num_params() >= 2 &&
            !app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
            if (app->num_params() > 24) {
                std::vector<FoTermId> items;
                items.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    FoTermId ft = kNullTerm;
                    if (!translate_term(p, univ_vars, next_var_idx, env, ft)) return false;
                    items.push_back(ft);
                }
                auto deps = collect_dep_vars(app, univ_vars, env);
                if (emit_distinct_linear_int(items, deps)) return true;
            }
            for (size_t i = 0; i < app->num_params(); ++i) {
                for (size_t j = i + 1; j < app->num_params(); ++j) {
                    if (!clausify_top(th_.mk_eq(app->parameters()[i], app->parameters()[j]),
                                      false, univ_vars, next_var_idx, env, split_depth))
                        return false;
                }
            }
            return true;
        }
    }
    if (f->is_quantified()) {
        auto* q = f->as_quant();
        if (should_expand_bool_quant(q)) {
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    --bool_expand_budget_;
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j)
                        if (j != vi) rest.push_back(q->variables()[j]);
                    auto sub_fn = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* exp = q->is_forall() ? th_.mk_and(sub_fn(th_.true_term()), sub_fn(th_.false_term()))
                                               : th_.mk_or(sub_fn(th_.true_term()), sub_fn(th_.false_term()));
                    return clausify_top(exp, pol, univ_vars, next_var_idx, env, split_depth);
                }
            }
        }
        const bool is_univ = (q->is_forall() == pol);
        size_t saved_n = univ_vars.size();
        std::vector<std::pair<TermVariable*, std::pair<bool, FoTermId>>> saved;
        std::vector<FoTermId> sk_deps;
        if (!is_univ) {
            sk_deps = collect_dep_vars(q, univ_vars, env);
        }
        for (TermVariable* v : q->variables()) {
            FoSortId sid = get_or_add_sort(v->sort(), true);
            FoTermId mapped = kNullTerm;
            if (is_univ) {
                mapped = make_var(sid, next_var_idx++);
                univ_vars.push_back(mapped);
            } else {
                FoSymId sk = make_skolem(sk_deps, sid);
                mapped = arena_.mk_app(sk, sk_deps);
            }
            auto it = env.find(v);
            saved.emplace_back(v, it == env.end() ? std::make_pair(false, kNullTerm)
                                                  : std::make_pair(true, it->second));
            env[v] = mapped;
        }
        bool ok = clausify_top(q->subformula(), pol, univ_vars, next_var_idx, env, split_depth);
        univ_vars.resize(saved_n);
        for (const auto& [k, pr] : saved) {
            if (pr.first) env[k] = pr.second;
            else env.erase(k);
        }
        return ok;
    }

    std::vector<FoLit> lits;
    bool taut = false;
    if (!collect_disj(f, pol, lits, univ_vars, next_var_idx, env, taut)) return false;
    if (!taut) emit_clause(std::move(lits));
    return true;
}


bool FoClausifier::introduce_tseitin(Term* f, bool pol,
                       std::vector<FoLit>& out_lits,
                       std::vector<FoTermId>& univ_vars,
                       uint16_t& next_var_idx,
                       std::unordered_map<TermVariable*, FoTermId>& env) {
    auto deps = collect_dep_vars(f, univ_vars, env);
    FoSymId pid = make_aux_pred(deps);
    FoTermId patom = arena_.mk_app(pid, deps);
    out_lits.push_back(FoLit{true, false, patom, kNullTerm});
    FoLit guard{false, false, patom, kNullTerm};
    return clausify_guarded(guard, f, pol, univ_vars, next_var_idx, env, /*split_depth=*/0);
}


bool FoClausifier::clausify_guarded(const FoLit& guard, Term* f, bool pol,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      uint32_t split_depth) {
    f = unwrap_annot(f);
    if (!f || is_expired() || clause_limit_hit_) return false;
    if (f == th_.true_term()) {
        if (!pol) emit_clause({guard});
        return true;
    }
    if (f == th_.false_term()) {
        if (pol) emit_clause({guard});
        return true;
    }
    if (f->is_application()) {
        auto* app = f->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            return clausify_guarded(guard, app->parameters()[0], !pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (pol && nm == smtlib::AND) {
            for (Term* p : app->parameters())
                if (!clausify_guarded(guard, p, true, univ_vars, next_var_idx, env, split_depth)) return false;
            return true;
        }
        if (!pol && nm == smtlib::OR) {
            for (Term* p : app->parameters())
                if (!clausify_guarded(guard, p, false, univ_vars, next_var_idx, env, split_depth)) return false;
            return true;
        }
        // Small CNF distribution inside guarded formulas (strictly size-bounded!).
        if (((pol && nm == smtlib::OR) || (!pol && nm == smtlib::AND)) &&
            app->num_params() >= 2 && split_depth < 2 && term_size_le(f, 40)) {
            size_t prod = 1;
            int split_idx = -1;
            std::vector<Term*> best_conjs;
            for (size_t i = 0; i < app->num_params(); ++i) {
                std::vector<Term*> cjs;
                if (extract_top_conjuncts(app->parameters()[i], pol, cjs)) {
                    prod = std::min<size_t>(prod * cjs.size(), 100);
                    if (split_idx < 0) {
                        split_idx = static_cast<int>(i);
                        best_conjs = std::move(cjs);
                    }
                }
            }
            if (split_idx >= 0 && prod <= 4 && best_conjs.size() <= 4) {
                std::vector<Term*> new_args(app->parameters().begin(), app->parameters().end());
                for (Term* cj : best_conjs) {
                    new_args[static_cast<size_t>(split_idx)] = cj;
                    Term* next_f = pol ? static_cast<Term*>(th_.mk_or(new_args))
                                       : static_cast<Term*>(th_.mk_and(new_args));
                    if (!clausify_guarded(guard, next_f, pol, univ_vars, next_var_idx, env, split_depth + 1)) {
                        return false;
                    }
                    if (res_.trivially_unsat) return true;
                }
                return true;
            }
        }
        if (nm == smtlib::IMPLIES && app->num_params() > 2) {
            return clausify_guarded(guard, binarize_implies(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            if (b == th_.false_term()) return clausify_guarded(guard, a, !pol, univ_vars, next_var_idx, env, split_depth);
            if (a == th_.true_term()) return clausify_guarded(guard, b, pol, univ_vars, next_var_idx, env, split_depth);
            if (a == th_.false_term() || b == th_.true_term()) {
                if (!pol) emit_clause({guard});
                return true;
            }
            if (!pol) {
                if (!clausify_guarded(guard, a, true, univ_vars, next_var_idx, env, split_depth)) return false;
                return clausify_guarded(guard, b, false, univ_vars, next_var_idx, env, split_depth);
            }
            if (split_depth < 2 && b->is_application() && b->as_app()->function()->name() == smtlib::AND &&
                term_size_le(a, 20)) {
                for (Term* bp : b->as_app()->parameters()) {
                    if (!clausify_guarded(guard, th_.mk_implies(a, bp), true, univ_vars, next_var_idx, env, split_depth + 1))
                        return false;
                }
                return true;
            }
        }
        if (app->function()->is_chainable() && app->num_params() > 2 && nm != smtlib::EQUALS) {
            return clausify_guarded(guard, binarize_chainable(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (nm == smtlib::EQUALS && app->num_params() > 2) {
            return clausify_guarded(guard, binarize_eq_chain(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if (nm == smtlib::XOR && app->num_params() > 2) {
            return clausify_guarded(guard, binarize_xor(app), pol, univ_vars, next_var_idx, env, split_depth);
        }
        if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
            !app->parameters()[0]->sort()->real_sort()->is_bool_sort() && split_depth < 2) {
            Term* lhs = unwrap_annot(app->parameters()[0]);
            Term* rhs = unwrap_annot(app->parameters()[1]);
            const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
            auto is_ite_app = [](Term* x) noexcept {
                return x && x->is_application() && x->as_app()->function()->is_intern() &&
                       x->as_app()->function()->name() == smtlib::ITE &&
                       x->as_app()->num_params() == 3;
            };
            if (is_ite_app(lhs) || is_ite_app(rhs)) {
                const bool lhs_ite = is_ite_app(lhs);
                auto* iapp = (lhs_ite ? lhs : rhs)->as_app();
                Term* other = lhs_ite ? rhs : lhs;
                Term* c = iapp->parameters()[0];
                if (term_size_le(other, 20) && term_size_le(c, 24)) {
                    Term* t1 = iapp->parameters()[1];
                    Term* t2 = iapp->parameters()[2];
                    Term* eq1 = th_.mk_eq(lhs_ite ? t1 : other, lhs_ite ? other : t1);
                    Term* eq2 = th_.mk_eq(lhs_ite ? t2 : other, lhs_ite ? other : t2);
                    if (!want_eq) {
                        eq1 = th_.mk_not(eq1);
                        eq2 = th_.mk_not(eq2);
                    }
                    if (!clausify_guarded(guard, th_.mk_implies(c, eq1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    return clausify_guarded(guard, th_.mk_implies(th_.mk_not(c), eq2), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
        }
        if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2 &&
            app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
            if (a == th_.true_term()) return clausify_guarded(guard, b, want_eq, univ_vars, next_var_idx, env, split_depth);
            if (b == th_.true_term()) return clausify_guarded(guard, a, want_eq, univ_vars, next_var_idx, env, split_depth);
            if (a == th_.false_term()) return clausify_guarded(guard, b, !want_eq, univ_vars, next_var_idx, env, split_depth);
            if (b == th_.false_term()) return clausify_guarded(guard, a, !want_eq, univ_vars, next_var_idx, env, split_depth);
            if (split_depth < 2 && term_size_le(a, 20) && term_size_le(b, 20)) {
                if (want_eq) {
                    if (!clausify_guarded(guard, th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    return clausify_guarded(guard, th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
                } else {
                    if (!clausify_guarded(guard, th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                    return clausify_guarded(guard, th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
                }
            }
        }
        if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 2 &&
            term_size_le(app->parameters()[0], 20)) {
            Term* c = app->parameters()[0];
            Term* t1 = app->parameters()[1];
            Term* t2 = app->parameters()[2];
            if (pol) {
                if (!clausify_guarded(guard, th_.mk_implies(c, t1), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                return clausify_guarded(guard, th_.mk_implies(th_.mk_not(c), t2), true, univ_vars, next_var_idx, env, split_depth + 1);
            } else {
                if (!clausify_guarded(guard, th_.mk_implies(c, th_.mk_not(t1)), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                return clausify_guarded(guard, th_.mk_implies(th_.mk_not(c), th_.mk_not(t2)), true, univ_vars, next_var_idx, env, split_depth + 1);
            }
        }
    }
    if (f->is_quantified()) {
        auto* q = f->as_quant();
        if (should_expand_bool_quant(q)) {
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    --bool_expand_budget_;
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j)
                        if (j != vi) rest.push_back(q->variables()[j]);
                    auto sub_fn = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* exp = q->is_forall() ? th_.mk_and(sub_fn(th_.true_term()), sub_fn(th_.false_term()))
                                               : th_.mk_or(sub_fn(th_.true_term()), sub_fn(th_.false_term()));
                    return clausify_guarded(guard, exp, pol, univ_vars, next_var_idx, env, split_depth);
                }
            }
        }
        const bool is_univ = (q->is_forall() == pol);
        size_t saved_n = univ_vars.size();
        std::vector<std::pair<TermVariable*, std::pair<bool, FoTermId>>> saved;
        std::vector<FoTermId> sk_deps;
        if (!is_univ) {
            sk_deps = collect_dep_vars(q, univ_vars, env);
        }
        for (TermVariable* v : q->variables()) {
            FoSortId sid = get_or_add_sort(v->sort(), true);
            FoTermId mapped = kNullTerm;
            if (is_univ) {
                mapped = make_var(sid, next_var_idx++);
                univ_vars.push_back(mapped);
            } else {
                FoSymId sk = make_skolem(sk_deps, sid);
                mapped = arena_.mk_app(sk, sk_deps);
            }
            auto it = env.find(v);
            saved.emplace_back(v, it == env.end() ? std::make_pair(false, kNullTerm)
                                                  : std::make_pair(true, it->second));
            env[v] = mapped;
        }
        bool ok = clausify_guarded(guard, q->subformula(), pol, univ_vars, next_var_idx, env, split_depth);
        univ_vars.resize(saved_n);
        for (const auto& [k, pr] : saved) {
            if (pr.first) env[k] = pr.second;
            else env.erase(k);
        }
        return ok;
    }

    std::vector<FoLit> lits{guard};
    bool taut = false;
    if (!collect_disj(f, pol, lits, univ_vars, next_var_idx, env, taut)) return false;
    if (!taut) emit_clause(std::move(lits));
    return true;
}


bool FoClausifier::collect_disj(Term* f, bool pol,
                  std::vector<FoLit>& lits,
                  std::vector<FoTermId>& univ_vars,
                  uint16_t& next_var_idx,
                  std::unordered_map<TermVariable*, FoTermId>& env,
                  bool& taut) {
    f = unwrap_annot(f);
    if (!f || is_expired() || clause_limit_hit_) return false;
    if (f == th_.true_term()) { if (pol) taut = true; return true; }
    if (f == th_.false_term()) { if (!pol) taut = true; return true; }
    if (f->is_application()) {
        auto* app = f->as_app();
        FunctionSymbol* fn = app->function();
        const std::string_view nm = fn->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            return collect_disj(app->parameters()[0], !pol, lits, univ_vars, next_var_idx, env, taut);
        }
        if (pol && nm == smtlib::OR) {
            for (Term* p : app->parameters()) {
                if (!collect_disj(p, true, lits, univ_vars, next_var_idx, env, taut)) return false;
                if (taut) return true;
            }
            return true;
        }
        if (!pol && nm == smtlib::AND) {
            for (Term* p : app->parameters()) {
                if (!collect_disj(p, false, lits, univ_vars, next_var_idx, env, taut)) return false;
                if (taut) return true;
            }
            return true;
        }
        if (nm == smtlib::IMPLIES && app->num_params() > 2) {
            return collect_disj(binarize_implies(app), pol, lits, univ_vars, next_var_idx, env, taut);
        }
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            if (b == th_.false_term()) {
                return collect_disj(a, !pol, lits, univ_vars, next_var_idx, env, taut);
            }
            if (a == th_.true_term()) {
                return collect_disj(b, pol, lits, univ_vars, next_var_idx, env, taut);
            }
            if (a == th_.false_term() || b == th_.true_term()) {
                if (pol) taut = true;
                return true;
            }
            if (pol) {
                if (!collect_disj(a, false, lits, univ_vars, next_var_idx, env, taut)) return false;
                if (taut) return true;
                return collect_disj(b, true, lits, univ_vars, next_var_idx, env, taut);
            }
            return introduce_tseitin(f, pol, lits, univ_vars, next_var_idx, env);
        }
        if (fn->is_chainable() && app->num_params() > 2 && nm != smtlib::EQUALS) {
            return collect_disj(binarize_chainable(app), pol, lits, univ_vars, next_var_idx, env, taut);
        }
        {
            Term* norm_t = nullptr;
            bool norm_pol = pol;
            if (normalize_order_atom(app, pol, norm_t, norm_pol)) {
                return collect_disj(norm_t, norm_pol, lits, univ_vars, next_var_idx, env, taut);
            }
        }
        if (nm == smtlib::EQUALS && app->num_params() > 2) {
            return collect_disj(binarize_eq_chain(app), pol, lits, univ_vars, next_var_idx, env, taut);
        }
        if (nm == smtlib::XOR && app->num_params() > 2) {
            return collect_disj(binarize_xor(app), pol, lits, univ_vars, next_var_idx, env, taut);
        }
        if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && app->num_params() == 2) {
            if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                Term* a = unwrap_annot(app->parameters()[0]);
                Term* b = unwrap_annot(app->parameters()[1]);
                const bool want_eq = (nm == smtlib::EQUALS) ? pol : !pol;
                if (a == th_.true_term()) return collect_disj(b, want_eq, lits, univ_vars, next_var_idx, env, taut);
                if (b == th_.true_term()) return collect_disj(a, want_eq, lits, univ_vars, next_var_idx, env, taut);
                if (a == th_.false_term()) return collect_disj(b, !want_eq, lits, univ_vars, next_var_idx, env, taut);
                if (b == th_.false_term()) return collect_disj(a, !want_eq, lits, univ_vars, next_var_idx, env, taut);
                Term* exp = want_eq ? th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a))
                                    : th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)));
                return introduce_tseitin(exp, true, lits, univ_vars, next_var_idx, env);
            }
            FoTermId lt = kNullTerm, rt = kNullTerm;
            if (!translate_term(app->parameters()[0], univ_vars, next_var_idx, env, lt)) return false;
            if (!translate_term(app->parameters()[1], univ_vars, next_var_idx, env, rt)) return false;
            lits.push_back(FoLit{(nm == smtlib::EQUALS) ? pol : !pol, true, lt, rt});
            return true;
        }
        if (nm == smtlib::DISTINCT && app->num_params() > 2) {
            if (app->parameters()[0]->sort()->real_sort()->is_bool_sort()) {
                if (!pol) taut = true;
                return true;
            }
            if (!pol) {
                for (size_t i = 0; i < app->num_params(); ++i) {
                    for (size_t j = i + 1; j < app->num_params(); ++j) {
                        FoTermId lt = kNullTerm, rt = kNullTerm;
                        if (!translate_term(app->parameters()[i], univ_vars, next_var_idx, env, lt)) return false;
                        if (!translate_term(app->parameters()[j], univ_vars, next_var_idx, env, rt)) return false;
                        lits.push_back(FoLit{true, true, lt, rt});
                    }
                }
                return true;
            }
            std::vector<Term*> pairs;
            for (size_t i = 0; i < app->num_params(); ++i)
                for (size_t j = i + 1; j < app->num_params(); ++j)
                    pairs.push_back(th_.mk_not(th_.mk_eq(app->parameters()[i], app->parameters()[j])));
            return introduce_tseitin(th_.mk_and(pairs), true, lits, univ_vars, next_var_idx, env);
        }
        if (nm == smtlib::XOR && app->num_params() == 2) {
            Term* a = app->parameters()[0];
            Term* b = app->parameters()[1];
            Term* exp = pol ? th_.mk_and(th_.mk_or(a, b), th_.mk_or(th_.mk_not(a), th_.mk_not(b)))
                            : th_.mk_and(th_.mk_implies(a, b), th_.mk_implies(b, a));
            return introduce_tseitin(exp, true, lits, univ_vars, next_var_idx, env);
        }
        if (nm == smtlib::ITE && app->num_params() == 3) {
            Term* c = app->parameters()[0];
            Term* t1 = app->parameters()[1];
            Term* t2 = app->parameters()[2];
            Term* exp = th_.mk_and(th_.mk_implies(c, t1), th_.mk_implies(th_.mk_not(c), t2));
            return introduce_tseitin(exp, pol, lits, univ_vars, next_var_idx, env);
        }
        if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES) {
            return introduce_tseitin(f, pol, lits, univ_vars, next_var_idx, env);
        }
        if (!fn->is_intern() || fn->is_tester() || fn->is_selector() ||
            (fn->is_intern() && app->num_params() == fn->num_params() &&
             nm != "true" && nm != "false" && nm != smtlib::NOT &&
             nm != smtlib::AND && nm != smtlib::OR && nm != smtlib::IMPLIES &&
             nm != smtlib::XOR && nm != smtlib::EQUALS && nm != smtlib::DISTINCT &&
             nm != smtlib::ITE)) {
            FoSymId pid = get_or_add_sym(fn, /*is_pred=*/true);
            std::vector<FoTermId> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                FoTermId a = kNullTerm;
                if (!translate_term(p, univ_vars, next_var_idx, env, a)) return false;
                args.push_back(a);
            }
            lits.push_back(FoLit{pol, false, arena_.mk_app(pid, args), kNullTerm});
            return true;
        }
        return false;
    }
    if (f->is_variable() && f->sort()->real_sort()->is_bool_sort()) {
        auto it = env.find(f->as_var());
        if (it == env.end()) return false;
        get_bool_proxy_sort();
        FoTermId tt = arena_.mk_const(bool_true_sym_);
        lits.push_back(FoLit{pol, true, it->second, tt});
        return true;
    }
    if (f->is_quantified()) {
        // Pull quantifiers directly out of disjunctions (eliminating unnecessary Tseitin defs!):
        //   - `P ∨ (∀x. Q(x))`  <=> `∀x. (P ∨ Q(x))` (fresh `x` via monotonic `next_var_idx`)
        //   - `P ∨ (∃x. Q(x))`  <=> `∃x. (P ∨ Q(x))` (Skolemized on minimal free `univ_vars`)
        auto* q = f->as_quant();
        if (should_expand_bool_quant(q)) {
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
                    --bool_expand_budget_;
                    TermVariable* bv = q->variables()[vi];
                    std::vector<TermVariable*> rest;
                    for (size_t j = 0; j < q->variables().size(); ++j)
                        if (j != vi) rest.push_back(q->variables()[j]);
                    auto sub_fn = [&](Term* val) -> Term* {
                        std::unordered_map<TermVariable*, Term*> sm{{bv, val}};
                        Term* sub = substitute_term(th_, q->subformula(), sm);
                        return rest.empty() ? sub : static_cast<Term*>(th_.quantified_formula(q->quantifier(), rest, sub));
                    };
                    Term* exp = q->is_forall() ? th_.mk_and(sub_fn(th_.true_term()), sub_fn(th_.false_term()))
                                               : th_.mk_or(sub_fn(th_.true_term()), sub_fn(th_.false_term()));
                    return collect_disj(exp, pol, lits, univ_vars, next_var_idx, env, taut);
                }
            }
        }
        const bool is_univ = (q->is_forall() == pol);
        size_t saved_n = univ_vars.size();
        std::vector<std::pair<TermVariable*, std::pair<bool, FoTermId>>> saved;
        std::vector<FoTermId> sk_deps;
        if (!is_univ) {
            sk_deps = collect_dep_vars(q, univ_vars, env);
        }
        for (TermVariable* v : q->variables()) {
            FoSortId sid = get_or_add_sort(v->sort(), true);
            FoTermId mapped = kNullTerm;
            if (is_univ) {
                mapped = make_var(sid, next_var_idx++);
                univ_vars.push_back(mapped);
            } else {
                FoSymId sk = make_skolem(sk_deps, sid);
                mapped = arena_.mk_app(sk, sk_deps);
            }
            auto it = env.find(v);
            saved.emplace_back(v, it == env.end() ? std::make_pair(false, kNullTerm)
                                                  : std::make_pair(true, it->second));
            env[v] = mapped;
        }
        bool ok = collect_disj(q->subformula(), pol, lits, univ_vars, next_var_idx, env, taut);
        univ_vars.resize(saved_n);
        for (const auto& [k, pr] : saved) {
            if (pr.first) env[k] = pr.second;
            else env.erase(k);
        }
        return ok;
    }
    return false;
}


} // namespace helix::fo::detail
