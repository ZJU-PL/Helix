#include "induct/induct_oracle.hpp"

#include "fo/fo_solver.hpp"
#include "induct/induct_term_clone.hpp"
#include "logic/exceptions.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::induct {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

std::string_view tester_ctor_name(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_tester()) return {};
    if (!fn->indices().empty()) return fn->indices()[0];
    std::string_view nm = fn->name();
    if (nm.size() > 3 && nm.substr(0, 3) == "is-") return nm.substr(3);
    return {};
}

// Exact reduction of MatchTerm, DT testers/selectors, constructor equalities, and Boolean constants
// when applied to concrete constructor applications (iterated up to 3 fixpoint steps).
Term* simplify_dt_one_step(Theory& th, Term* root) {
    if (!root) return nullptr;
    Term* cur = root;
    for (int iter = 0; iter < 3; ++iter) {
        Term* next = transform_term(th, cur, [&](Term* t) -> Term* {
            if (!t) return t;
            if (t->is_match()) {
                const auto* m = t->as_match();
                Term* dt = unwrap_annot(m->data_term());
                if (dt && dt->is_application() && dt->as_app()->function()->is_constructor()) {
                    FunctionSymbol* ctor = dt->as_app()->function();
                    auto ctor_args = dt->as_app()->parameters();
                    for (const auto& mc : m->cases()) {
                        if (mc.constructor == ctor && mc.vars.size() == ctor_args.size()) {
                            std::unordered_map<TermVariable*, Term*> subst;
                            subst.reserve(mc.vars.size() * 2 + 1);
                            for (size_t i = 0; i < mc.vars.size(); ++i) {
                                subst[mc.vars[i]] = ctor_args[i];
                            }
                            return substitute_term(th, mc.body, subst);
                        }
                        if (mc.constructor == nullptr) {
                            if (mc.vars.size() == 1) {
                                std::unordered_map<TermVariable*, Term*> subst;
                                subst[mc.vars[0]] = dt;
                                return substitute_term(th, mc.body, subst);
                            }
                            if (mc.vars.empty()) {
                                return mc.body;
                            }
                        }
                    }
                }
            } else if (t->is_application()) {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();
                if (fn->is_tester() && app->num_params() == 1) {
                    Term* arg = unwrap_annot(app->parameters()[0]);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        std::string_view expected = tester_ctor_name(fn);
                        if (!expected.empty()) {
                            return (arg->as_app()->function()->name() == expected)
                                       ? static_cast<Term*>(th.true_term())
                                       : static_cast<Term*>(th.false_term());
                        }
                    }
                } else if (fn->is_selector() && app->num_params() == 1) {
                    Term* arg = unwrap_annot(app->parameters()[0]);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        Sort* rs = arg->sort()->real_sort();
                        if (rs->is_datatype_sort()) {
                            const auto& ctors = rs->symbol()->dt_constructors();
                            for (const auto& c : ctors) {
                                if (c.name == arg->as_app()->function()->name()) {
                                    for (size_t si = 0; si < c.selectors.size(); ++si) {
                                        if (c.selectors[si] == fn->name() && si < arg->as_app()->num_params()) {
                                            return arg->as_app()->parameters()[si];
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if (nm == smtlib::EQUALS && app->num_params() == 2) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    if (a == b) return th.true_term();
                    if (a && b && a->is_application() && b->is_application() &&
                        a->as_app()->function()->is_constructor() &&
                        b->as_app()->function()->is_constructor()) {
                        if (a->as_app()->function() != b->as_app()->function()) {
                            return th.false_term();
                        }
                        if (a->as_app()->num_params() == 0) return th.true_term();
                        std::vector<Term*> eqs;
                        eqs.reserve(a->as_app()->num_params());
                        for (size_t i = 0; i < a->as_app()->num_params(); ++i) {
                            eqs.push_back(th.mk_eq(a->as_app()->parameters()[i], b->as_app()->parameters()[i]));
                        }
                        return eqs.size() == 1 ? eqs[0] : static_cast<Term*>(th.mk_and(eqs));
                    }
                } else if (nm == smtlib::ITE && app->num_params() == 3) {
                    Term* cond = unwrap_annot(app->parameters()[0]);
                    if (cond == th.true_term()) return app->parameters()[1];
                    if (cond == th.false_term()) return app->parameters()[2];
                    if (app->parameters()[1] == app->parameters()[2]) return app->parameters()[1];
                } else if (nm == smtlib::NOT && app->num_params() == 1) {
                    Term* p = unwrap_annot(app->parameters()[0]);
                    if (p == th.true_term()) return th.false_term();
                    if (p == th.false_term()) return th.true_term();
                } else if (nm == smtlib::AND) {
                    std::vector<Term*> kept;
                    bool changed = false;
                    for (Term* p : app->parameters()) {
                        Term* sp = unwrap_annot(p);
                        if (sp == th.false_term()) return th.false_term();
                        if (sp == th.true_term()) { changed = true; continue; }
                        kept.push_back(p);
                    }
                    if (changed) {
                        if (kept.empty()) return th.true_term();
                        if (kept.size() == 1) return kept[0];
                        return th.mk_and(kept);
                    }
                } else if (nm == smtlib::OR) {
                    std::vector<Term*> kept;
                    bool changed = false;
                    for (Term* p : app->parameters()) {
                        Term* sp = unwrap_annot(p);
                        if (sp == th.true_term()) return th.true_term();
                        if (sp == th.false_term()) { changed = true; continue; }
                        kept.push_back(p);
                    }
                    if (changed) {
                        if (kept.empty()) return th.false_term();
                        if (kept.size() == 1) return kept[0];
                        return th.mk_or(kept);
                    }
                } else if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    if (a == th.false_term() || b == th.true_term()) return th.true_term();
                    if (a == th.true_term()) return b;
                }
            }
            return t;
        });
        if (!next || next == cur) break;
        cur = next;
    }
    return cur;
}

bool arg_is_unfold_trigger(const Term* arg) {
    if (!arg) return false;
    arg = unwrap_annot(const_cast<Term*>(arg));
    if (arg->is_constant()) return true;
    if (arg->is_application()) {
        const auto* app = arg->as_app();
        if (app->function()->is_constructor()) return true;
        if ((app->function()->name() == smtlib::PLUS ||
             app->function()->name() == smtlib::MINUS) &&
            app->num_params() == 2) {
            return true;
        }
    }
    return false;
}

// Find a TermVariable* in `candidates` that is directly tested by `((_ is C) v)`, `(not ((_ is C) v))`,
// `(= v ctor0)`, or `(not (= v ctor0))` inside `cond`.
TermVariable* find_tested_dt_var(Term* cond, std::span<TermVariable* const> candidates) {
    cond = unwrap_annot(cond);
    while (cond && cond->is_application() &&
           cond->as_app()->function()->name() == smtlib::NOT &&
           cond->as_app()->num_params() == 1) {
        cond = unwrap_annot(cond->as_app()->parameters()[0]);
    }
    if (!cond || !cond->is_application()) return nullptr;
    auto* app = cond->as_app();
    FunctionSymbol* fn = app->function();
    if (fn->is_tester() && app->num_params() == 1) {
        Term* arg = unwrap_annot(app->parameters()[0]);
        for (TermVariable* v : candidates) {
            if (arg == v && v->sort()->real_sort()->is_datatype_sort()) return v;
        }
    } else if (fn->name() == smtlib::EQUALS && app->num_params() == 2) {
        Term* a = unwrap_annot(app->parameters()[0]);
        Term* b = unwrap_annot(app->parameters()[1]);
        for (TermVariable* v : candidates) {
            if (!v->sort()->real_sort()->is_datatype_sort()) continue;
            if ((a == v && b->is_application() && b->as_app()->function()->is_constructor() && b->as_app()->num_params() == 0) ||
                (b == v && a->is_application() && a->as_app()->function()->is_constructor() && a->as_app()->num_params() == 0)) {
                return v;
            }
        }
    }
    return nullptr;
}

} // namespace

void InductOracle::collect_rec_unfold_hints(Theory& th,
                                            std::span<Term* const> roots,
                                            std::vector<Term*>& out_hints) const {
    if (rec_defs_.empty() || cfg_.max_unfold_instances == 0) return;

    std::unordered_map<const FunctionSymbol*, const RecFunDef*> def_map;
    def_map.reserve(rec_defs_.size() * 2 + 1);
    for (const RecFunDef& d : rec_defs_) {
        if (d.fn && d.body) def_map[d.fn] = &d;
    }

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_apps;
    std::vector<Term*> frontier(roots.begin(), roots.end());

    for (int round = 0; round < 2 && out_hints.size() < cfg_.max_unfold_instances; ++round) {
        std::vector<Term*> next_frontier;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk(frontier.begin(), frontier.end());
        while (!stk.empty() && out_hints.size() < cfg_.max_unfold_instances) {
            const Term* cur = stk.back();
            stk.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            switch (cur->kind()) {
                case TermKind::Application: {
                    auto* app = const_cast<ApplicationTerm*>(cur->as_app());
                    for (Term* p : app->parameters()) stk.push_back(p);

                    auto dit = def_map.find(app->function());
                    if (dit == def_map.end()) break;
                    const RecFunDef* def = dit->second;
                    if (def->params.size() != app->num_params()) break;
                    if (!seen_apps.insert(app).second) break;

                    compute_free_vars(app);
                    if (!is_closed(app)) break;
                    bool has_trigger = false;
                    for (Term* p : app->parameters()) {
                        if (arg_is_unfold_trigger(p)) {
                            has_trigger = true;
                            break;
                        }
                    }
                    if (!has_trigger) break;

                    std::unordered_map<TermVariable*, Term*> subst;
                    subst.reserve(def->params.size() * 2 + 1);
                    for (size_t i = 0; i < def->params.size(); ++i) {
                        subst[def->params[i]] = app->parameters()[i];
                    }
                    Term* inst_body = substitute_term(th, def->body, subst);
                    Term* simp_body = simplify_dt_one_step(th, inst_body);
                    if (simp_body) {
                        Term* eq = th.mk_eq(app, simp_body);
                        out_hints.push_back(eq);
                        next_frontier.push_back(simp_body);
                    }
                    break;
                }
                case TermKind::Annotated:
                    stk.push_back(cur->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : cur->as_let()->values()) stk.push_back(v);
                    stk.push_back(cur->as_let()->subterm());
                    break;
                case TermKind::Match:
                    stk.push_back(cur->as_match()->data_term());
                    for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
                    break;
                default:
                    break;
            }
        }
        if (next_frontier.empty()) break;
        frontier = std::move(next_frontier);
    }
}

void InductOracle::collect_rec_ctor_axioms(Theory& th, std::vector<Term*>& out_axioms) const {
    for (const RecFunDef& def : rec_defs_) {
        if (!def.fn || !def.body || def.params.empty()) continue;
        Term* body = formula_unlet(strip_annotations(def.body));
        if (!body) continue;

        auto emit_for_param = [&](int match_param) {
            Sort* rs = def.params[match_param]->sort()->real_sort();
            if (!rs->is_datatype_sort()) return;
            SortSymbol* sym = rs->symbol();
            auto dt_args = rs->args();
            const auto& ctors = sym->dt_constructors();
            if (ctors.size() > 8) return;
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
                std::vector<TermVariable*> qvars;
                std::vector<Term*> call_args;
                call_args.reserve(def.params.size());
                std::unordered_map<TermVariable*, Term*> subst;

                std::vector<Term*> ctor_args;
                ctor_args.reserve(ctors[ci].selector_sorts.size());
                for (size_t si = 0; si < ctors[ci].selector_sorts.size(); ++si) {
                    Sort* ss = ctors[ci].selector_sorts[si];
                    Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                    TermVariable* cv = th.create_fresh_term_variable("mc", inst_s);
                    qvars.push_back(cv);
                    ctor_args.push_back(cv);
                }
                Term* ctor_app = ctor_args.empty() ? static_cast<Term*>(th.term(cfn))
                                                   : static_cast<Term*>(th.term(cfn, ctor_args));
                for (size_t pi = 0; pi < def.params.size(); ++pi) {
                    if (static_cast<int>(pi) == match_param) {
                        call_args.push_back(ctor_app);
                        subst[def.params[pi]] = ctor_app;
                    } else {
                        qvars.push_back(def.params[pi]);
                        call_args.push_back(def.params[pi]);
                    }
                }
                Term* inst_body = substitute_term(th, body, subst);
                Term* simp_body = simplify_dt_one_step(th, inst_body);
                if (!simp_body) continue;
                Term* lhs = th.term(def.fn, call_args);
                Term* eq = th.mk_eq(lhs, simp_body);
                out_axioms.push_back(qvars.empty() ? eq : static_cast<Term*>(th.forall(qvars, eq)));
            }
        };

        if (body->is_match()) {
            Term* scrut = unwrap_annot(body->as_match()->data_term());
            for (size_t i = 0; i < def.params.size(); ++i) {
                if (def.params[i] == scrut) {
                    emit_for_param(static_cast<int>(i));
                    break;
                }
            }
            continue;
        }

        if (body->is_application() && body->as_app()->function()->name() == smtlib::ITE &&
            body->as_app()->num_params() == 3) {
            if (TermVariable* tv = find_tested_dt_var(body->as_app()->parameters()[0], def.params)) {
                for (size_t i = 0; i < def.params.size(); ++i) {
                    if (def.params[i] == tv) {
                        emit_for_param(static_cast<int>(i));
                        break;
                    }
                }
            }
        }
    }
}

void InductOracle::collect_quant_ctor_axioms(Theory& th,
                                             std::span<Term* const> axioms,
                                             std::vector<Term*>& out_axioms) const {
    // Sound universal instantiation for quantified axioms testing a DT variable via
    // `((_ is C) v)` or `(= v nullary_ctor)` inside:
    //   - `∀vs. (= (ite cond ...) ...)` / `∀vs. (= (and ... cond ...) ...)`
    //   - `∀vs. (=> cond body)` / `∀vs. (=> (and ... cond ...) body)`
    //   - `∀vs. (ite cond t1 t2)`
    // Cap total emitted specialized axioms so large Sledgehammer benchmarks stay fast!
    constexpr size_t kMaxQuantCtorHints = 32;
    size_t added = 0;

    auto find_var_in_cond = [](Term* cond, std::span<TermVariable* const> qvars) -> TermVariable* {
        if (!cond) return nullptr;
        if (TermVariable* v = find_tested_dt_var(cond, qvars)) return v;
        cond = unwrap_annot(cond);
        if (cond->is_application() && cond->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : cond->as_app()->parameters()) {
                if (TermVariable* v = find_tested_dt_var(p, qvars)) return v;
            }
        }
        return nullptr;
    };

    for (Term* raw_ax : axioms) {
        if (added >= kMaxQuantCtorHints) break;
        Term* cur = unwrap_annot(raw_ax);
        if (!cur || !cur->is_quantified() || !cur->as_quant()->is_forall()) continue;

        std::vector<TermVariable*> qvars;
        while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
            for (TermVariable* v : cur->as_quant()->variables()) qvars.push_back(v);
            cur = unwrap_annot(cur->as_quant()->subformula());
        }
        if (!cur || !cur->is_application() || qvars.size() > 6) continue;
        auto* app = cur->as_app();
        const std::string_view nm = app->function()->name();

        TermVariable* target_v = nullptr;
        auto scan_side = [&](Term* side) {
            if (!side || !side->is_application() || target_v) return;
            auto* sapp = side->as_app();
            if (sapp->function()->name() == smtlib::ITE && sapp->num_params() == 3) {
                target_v = find_var_in_cond(sapp->parameters()[0], qvars);
            } else if (sapp->function()->name() == smtlib::AND) {
                target_v = find_var_in_cond(side, qvars);
            }
        };

        if (nm == smtlib::EQUALS && app->num_params() == 2) {
            scan_side(unwrap_annot(app->parameters()[0]));
            scan_side(unwrap_annot(app->parameters()[1]));
        } else if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            target_v = find_var_in_cond(unwrap_annot(app->parameters()[0]), qvars);
            if (!target_v) {
                scan_side(unwrap_annot(app->parameters()[1]));
            }
        } else if (nm == smtlib::ITE && app->num_params() == 3) {
            target_v = find_var_in_cond(unwrap_annot(app->parameters()[0]), qvars);
        } else {
            continue;
        }
        if (!target_v) continue;

        Sort* rs = target_v->sort()->real_sort();
        if (!rs->is_datatype_sort()) continue;
        SortSymbol* sym = rs->symbol();
        auto dt_args = rs->args();
        const auto& ctors = sym->dt_constructors();
        if (ctors.size() < 2 || ctors.size() > 4) continue;

        for (size_t ci = 0; ci < ctors.size() && added < kMaxQuantCtorHints; ++ci) {
            FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
            std::vector<TermVariable*> nvars;
            std::vector<Term*> cargs;
            for (size_t si = 0; si < ctors[ci].selector_sorts.size(); ++si) {
                Sort* ss = ctors[ci].selector_sorts[si];
                Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                TermVariable* cv = th.create_fresh_term_variable("qc", inst_s);
                nvars.push_back(cv);
                cargs.push_back(cv);
            }
            for (TermVariable* ov : qvars) {
                if (ov != target_v) nvars.push_back(ov);
            }
            Term* ctor_app = cargs.empty() ? static_cast<Term*>(th.term(cfn))
                                           : static_cast<Term*>(th.term(cfn, cargs));
            std::unordered_map<TermVariable*, Term*> subst{{target_v, ctor_app}};
            Term* inst = substitute_term(th, cur, subst);
            Term* simp = simplify_dt_one_step(th, inst);
            if (simp && simp != th.true_term()) {
                out_axioms.push_back(nvars.empty() ? simp : static_cast<Term*>(th.forall(nvars, simp)));
                ++added;
            }
        }
    }
}

LBool InductOracle::check_unsat(std::span<Term* const> axioms,
                                std::span<Term* const> extra_asserts,
                                int64_t timeout_ms,
                                bool emit_unfold_hints) {
    if (budget_exhausted()) return LBool::UNKNOWN;

    int64_t eff_timeout = std::max<int64_t>(20, timeout_ms);
    if (parent_timeout_ && parent_timeout_->has_timeout()) {
        int64_t rem = parent_timeout_->remaining_ms();
        if (rem <= 5) return LBool::UNKNOWN;
        eff_timeout = std::min<int64_t>(eff_timeout, rem);
    }

    ++stats_.subgoal_calls;

    try {
        std::vector<Term*> unfold_hints;
        if (emit_unfold_hints) {
            if (!rec_defs_.empty()) {
                collect_rec_ctor_axioms(parent_.theory(), unfold_hints);
                collect_rec_unfold_hints(parent_.theory(), extra_asserts, unfold_hints);
            }
            if (axioms.size() <= 64) {
                collect_quant_ctor_axioms(parent_.theory(), axioms, unfold_hints);
            }
        }

        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        opts.set(smtlib::PRODUCE_MODELS, false);
        opts.set(smtlib::PRODUCE_PROOFS, false);
        opts.set(smtlib::PRODUCE_UNSAT_CORES, false);
        opts.set(smtlib::PRODUCE_INTERPOLANTS, false);
        opts.set(smtlib::MODEL_CHECK_MODE, false);
        opts.set(smtlib::STRICT_LOGIC_CHECK, false);
        opts.set(smtlib::SYGUS_INFERENCE, std::string("off"));
        opts.set(smtlib::INDUCT_MODE, std::string("off"));
        opts.set(smtlib::FMB_MODE, std::string("off"));
        opts.set(smtlib::FO_SUP_MODE, std::string("off"));
        opts.set(smtlib::TIMEOUT, eff_timeout);

        HelixSolver worker(opts);
        parent_.clone_declarations_to(worker);

        TermCloner cloner(worker.theory());

        auto flatten_curried_forall = [&](Term* t) -> Term* {
            if (!t) return t;
            Term* s = unwrap_annot(t);
            if (!s || !s->is_quantified() || !s->as_quant()->is_forall()) return t;
            Term* inner = unwrap_annot(s->as_quant()->subformula());
            if (!inner || !inner->is_quantified() || !inner->as_quant()->is_forall()) return t;
            std::vector<TermVariable*> vars;
            Term* cur = s;
            while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
                for (TermVariable* v : cur->as_quant()->variables()) vars.push_back(v);
                cur = unwrap_annot(cur->as_quant()->subformula());
            }
            return (cur && !vars.empty()) ? static_cast<Term*>(worker.theory().forall(vars, cur)) : t;
        };

        std::vector<Term*> all_cloned;
        all_cloned.reserve(axioms.size() + unfold_hints.size() + extra_asserts.size());

        for (Term* ax : axioms) {
            if (!ax) continue;
            if (is_parent_expired()) return LBool::UNKNOWN;
            Term* cax = flatten_curried_forall(cloner.clone_term(ax));
            if (cax) {
                all_cloned.push_back(cax);
                if (worker.assert_term(cax) == LBool::UNSAT) {
                    ++stats_.subgoals_unsat;
                    return LBool::UNSAT;
                }
            }
        }
        for (Term* hint : unfold_hints) {
            if (!hint) continue;
            if (is_parent_expired()) return LBool::UNKNOWN;
            Term* ch = flatten_curried_forall(cloner.clone_term(hint));
            if (ch) {
                all_cloned.push_back(ch);
                if (worker.assert_term(ch) == LBool::UNSAT) {
                    ++stats_.subgoals_unsat;
                    return LBool::UNSAT;
                }
            }
        }
        for (Term* ea : extra_asserts) {
            if (!ea) continue;
            if (is_parent_expired()) return LBool::UNKNOWN;
            Term* cea = flatten_curried_forall(cloner.clone_term(ea));
            if (cea) {
                all_cloned.push_back(cea);
                if (worker.assert_term(cea) == LBool::UNSAT) {
                    ++stats_.subgoals_unsat;
                    return LBool::UNSAT;
                }
            }
        }

        if (is_parent_expired()) return LBool::UNKNOWN;
        LBool res = worker.check_sat();
        if (res == LBool::UNSAT) {
            ++stats_.subgoals_unsat;
            return LBool::UNSAT;
        }
        // Induct + FO Superposition synergy: on pure UF/UFDT subgoals where CDCL(T)+E-matching
        // returns UNKNOWN, run a short standalone FoSolver pass (demodulation + superposition)!
        if (res == LBool::UNKNOWN && axioms.size() <= 48 && !all_cloned.empty() &&
            !is_parent_expired() && parent_remaining_ms() > 150) {
            int64_t fo_ms = std::min<int64_t>(std::max<int64_t>(40, eff_timeout / 2), 120);
            if (parent_timeout_ && parent_timeout_->has_timeout()) {
                fo_ms = std::min<int64_t>(fo_ms, std::max<int64_t>(20, parent_timeout_->remaining_ms() / 2));
            }
            TimeoutHandler fo_to;
            fo_to.set_timeout_ms(fo_ms);
            fo::FoConfig fcfg;
            fcfg.max_given_clauses = 4000;
            fcfg.max_generated_clauses = 30000;
            fo::FoSolver fo_solver(fcfg);
            if (fo_solver.solve(worker.theory(), all_cloned, /*enable_sine=*/false, &fo_to) == LBool::UNSAT) {
                ++stats_.subgoals_unsat;
                return LBool::UNSAT;
            }
        }
        return res;
    } catch (const std::exception&) {
        return LBool::UNKNOWN;
    }
}

} // namespace helix::induct
