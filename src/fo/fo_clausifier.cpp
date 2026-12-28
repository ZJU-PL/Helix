#include "fo/fo_clausifier.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_fo_sort_supported(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return true;
    if (rs->is_datatype_sort()) return true;
    if (rs->is_numeric_sort() || rs->is_array_sort() || rs->is_bitvec_sort() ||
        rs->is_fp_sort() || rs->is_rm_sort() || rs->is_finite_field_sort() ||
        rs->is_string_sort() || rs->is_reglan_sort()) {
        return false;
    }
    return !rs->is_internal();
}

bool is_negated_conjecture_assertion(Theory& th, const Term* t) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (!term_contains_quantifier(t)) return true;
    if (t->is_quantified() && t->as_quant()->is_exists()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::NOT && app->num_params() == 1) {
            Term* inner = unwrap_annot(app->parameters()[0]);
            if (inner && inner->is_quantified() && inner->as_quant()->is_forall()) return true;
        }
        // Isabelle/Sledgehammer encodes `(not F)` as `(=> F false)`!
        if (nm == smtlib::IMPLIES && app->num_params() == 2 &&
            unwrap_annot(app->parameters()[1]) == th.false_term()) {
            return true;
        }
    }
    return false;
}

class FoClausifier {
public:
    FoClausifier(Theory& th, FoTermArena& arena, FoClausifyResult& res)
        : th_(th), arena_(arena), res_(res) {}

    bool run(std::span<Term* const> assertions) {
        std::vector<Term*> clean;
        clean.reserve(assertions.size());
        for (Term* a : assertions) {
            if (!a) continue;
            Term* t = expand_definitions(th_, formula_unlet(strip_annotations(a)));
            if (!t || !check_eligible(t)) return false;
            t = desugar_matches(t);
            if (!t) return false;
            t = miniscope(t, /*pol=*/true, /*depth=*/0);
            if (!t) return false;
            clean.push_back(t);
        }

        for (Term* a : clean) {
            const size_t before = res_.clauses.size();
            const bool is_seed = is_negated_conjecture_assertion(th_, a);
            std::vector<FoTermId> univ_vars;
            std::unordered_map<TermVariable*, FoTermId> env;
            uint16_t next_var_idx = 0;
            if (!clausify_top(a, true, univ_vars, next_var_idx, env, /*split_depth=*/0)) return false;
            if (res_.trivially_unsat) {
                res_.eligible = true;
                return true;
            }
            if (is_seed) {
                for (size_t ci = before; ci < res_.clauses.size(); ++ci) {
                    res_.seed_clauses.push_back(static_cast<uint32_t>(ci));
                }
            }
        }

        // Emit DT axioms BEFORE Bool proxy axioms because Bool-field DT constructors
        // (e.g. `box : Bool -> Box`) may lazily trigger Bool proxy sort creation!
        emit_dt_axioms();
        emit_bool_proxy_axioms();

        // Clausifier-level preprocessing: duplicate removal, ground constant-equality
        // propagation, ground unit subsumption/resolution, and pure predicate elimination.
        preprocess_clauses();
        if (res_.trivially_unsat) {
            res_.eligible = true;
            return true;
        }

        for (const auto& cl : res_.clauses) {
            std::vector<FoSymId> syms;
            for (const FoLit& l : cl) {
                arena_.collect_syms(l.lhs, syms);
                if (l.is_eq) arena_.collect_syms(l.rhs, syms);
            }
            for (FoSymId s : syms) ++arena_.sym_info_mut(s).freq;
        }
        arena_.assign_kbo_precedences();

        res_.eligible = true;
        return true;
    }

private:
    FoSortId get_bool_proxy_sort() {
        if (!has_bool_proxy_) {
            has_bool_proxy_ = true;
            bool_proxy_sort_ = arena_.add_sort("@fo_bool");
            bool_true_sym_ = arena_.add_sym("@fo_true", {}, bool_proxy_sort_, false, false, true);
            bool_false_sym_ = arena_.add_sym("@fo_false", {}, bool_proxy_sort_, false, false, true);
        }
        return bool_proxy_sort_;
    }

    void emit_bool_proxy_axioms() {
        if (!has_bool_proxy_) return;
        FoTermId tt = arena_.mk_const(bool_true_sym_);
        FoTermId ff = arena_.mk_const(bool_false_sym_);
        emit_clause({FoLit{false, true, tt, ff}});
        FoTermId x = make_var(bool_proxy_sort_, 0);
        emit_clause({FoLit{true, true, x, tt}, FoLit{true, true, x, ff}});
    }

    FoSortId get_or_add_sort(Sort* s, bool as_arg_sort = false) {
        Sort* rs = s->real_sort();
        if (rs->is_bool_sort()) {
            return as_arg_sort ? get_bool_proxy_sort() : kBoolSortId;
        }
        if (auto it = sort_map_.find(rs); it != sort_map_.end()) return it->second;
        FoSortId id = arena_.add_sort(rs->to_string());
        sort_map_[rs] = id;
        if (rs->is_datatype_sort()) {
            seen_dt_sorts_.push_back(rs);
        }
        return id;
    }

    FoSymId get_or_add_sym(FunctionSymbol* fn, bool is_pred) {
        if (auto it = sym_map_.find(fn); it != sym_map_.end()) return it->second;
        std::vector<FoSortId> arg_s;
        arg_s.reserve(fn->num_params());
        for (Sort* ps : fn->param_sorts()) {
            arg_s.push_back(get_or_add_sort(ps, /*as_arg_sort=*/true));
        }
        FoSortId ret_s = is_pred ? kBoolSortId : get_or_add_sort(fn->return_sort(), /*as_arg_sort=*/true);
        std::string nm = fn->indexed_name();
        FoSymId id = arena_.add_sym(std::move(nm), std::move(arg_s), ret_s,
                                    is_pred, /*is_skolem=*/false, fn->is_constructor());
        sym_map_[fn] = id;
        return id;
    }

    std::vector<FoTermId> collect_dep_vars(
        const Term* root,
        const std::vector<FoTermId>& univ_vars,
        const std::unordered_map<TermVariable*, FoTermId>& env) const {
        if (univ_vars.empty() || !root) return {};
        std::vector<FoTermId> found;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            switch (t->kind()) {
                case TermKind::Variable: {
                    auto it = env.find(const_cast<TermVariable*>(t->as_var()));
                    if (it != env.end()) {
                        arena_.collect_vars(it->second, found);
                    }
                    break;
                }
                case TermKind::Application:
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    break;
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Quantified:
                    stk.push_back(t->as_quant()->subformula());
                    break;
                case TermKind::Match:
                    stk.push_back(t->as_match()->data_term());
                    for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                    break;
                default:
                    break;
            }
        }
        std::vector<FoTermId> deps;
        for (FoTermId uv : univ_vars) {
            if (std::find(found.begin(), found.end(), uv) != found.end()) {
                deps.push_back(uv);
            }
        }
        return deps;
    }

    FoSymId make_skolem(const std::vector<FoTermId>& dep_vars, FoSortId ret_sort) {
        std::vector<FoSortId> arg_s;
        arg_s.reserve(dep_vars.size());
        for (FoTermId v : dep_vars) arg_s.push_back(var_sort(v));
        return arena_.add_sym("@fo_sk_" + std::to_string(sk_ctr_++),
                              std::move(arg_s), ret_sort, false, true, false);
    }

    FoSymId make_aux_pred(const std::vector<FoTermId>& dep_vars) {
        std::vector<FoSortId> arg_s;
        arg_s.reserve(dep_vars.size());
        for (FoTermId v : dep_vars) arg_s.push_back(var_sort(v));
        return arena_.add_sym("@fo_def_" + std::to_string(def_ctr_++),
                              std::move(arg_s), kBoolSortId, true, false, false);
    }

    // Sound Miniscoping (Vampire-style quantifier scope reduction):
    // Drops vacuous quantifier variables, distributes ∀ over ∧ / ∃ over ∨, and pulls
    // variable-independent conjuncts/disjuncts out of quantifiers to minimize Skolem arities!
    Term* miniscope(Term* f, bool pol, uint32_t depth) {
        f = unwrap_annot(f);
        if (!f || depth >= 12) return f;

        if (f->is_application()) {
            auto* app = f->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::NOT && app->num_params() == 1) {
                Term* sub = miniscope(app->parameters()[0], !pol, depth + 1);
                return (sub == app->parameters()[0]) ? f : static_cast<Term*>(th_.mk_not(sub));
            }
            if (nm == smtlib::AND || nm == smtlib::OR) {
                std::vector<Term*> args;
                args.reserve(app->num_params());
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = miniscope(p, pol, depth + 1);
                    if (np != p) ch = true;
                    args.push_back(np);
                }
                if (!ch) return f;
                return (nm == smtlib::AND) ? static_cast<Term*>(th_.mk_and(args))
                                           : static_cast<Term*>(th_.mk_or(args));
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                Term* na = miniscope(app->parameters()[0], !pol, depth + 1);
                Term* nb = miniscope(app->parameters()[1], pol, depth + 1);
                if (na == app->parameters()[0] && nb == app->parameters()[1]) return f;
                return th_.mk_implies(na, nb);
            }
            return f;
        }

        if (!f->is_quantified()) return f;

        auto* q = f->as_quant();
        const bool is_forall = q->is_forall();
        Term* body = miniscope(q->subformula(), pol, depth + 1);
        if (!body) return f;

        auto filter_vars_for = [](std::span<TermVariable* const> vars, Term* sub) {
            compute_free_vars(sub);
            const auto& fvs = sub->free_vars();
            std::vector<TermVariable*> used;
            for (TermVariable* v : vars) {
                if (std::find(fvs.begin(), fvs.end(), v) != fvs.end()) {
                    used.push_back(v);
                }
            }
            return used;
        };

        auto wrap_q = [&](const std::vector<TermVariable*>& vs, Term* sub) -> Term* {
            if (vs.empty()) return sub;
            return th_.quantified_formula(q->quantifier(), vs, sub);
        };

        // 1. Drop vacuous quantified variables.
        std::vector<TermVariable*> active_vars = filter_vars_for(q->variables(), body);
        if (active_vars.empty()) return body;

        // 2. Push quantifier inside matching associative connective (∀ into ∧, ∃ into ∨).
        if (body->is_application()) {
            auto* bapp = body->as_app();
            const std::string_view bnm = bapp->function()->name();
            if ((is_forall && bnm == smtlib::AND) || (!is_forall && bnm == smtlib::OR)) {
                std::vector<Term*> pushed;
                pushed.reserve(bapp->num_params());
                for (Term* p : bapp->parameters()) {
                    auto pvars = filter_vars_for(active_vars, p);
                    Term* qp = wrap_q(pvars, p);
                    pushed.push_back(miniscope(qp, pol, depth + 1));
                }
                return is_forall ? static_cast<Term*>(th_.mk_and(pushed))
                                 : static_cast<Term*>(th_.mk_or(pushed));
            }

            // 3. Pull variable-independent siblings out of dual connective (∀ over ∨, ∃ over ∧).
            if ((is_forall && bnm == smtlib::OR) || (!is_forall && bnm == smtlib::AND)) {
                std::vector<Term*> indep;
                std::vector<Term*> dep;
                for (Term* p : bapp->parameters()) {
                    auto pvars = filter_vars_for(active_vars, p);
                    if (pvars.empty()) indep.push_back(p);
                    else dep.push_back(p);
                }
                if (!indep.empty()) {
                    if (dep.empty()) return body;
                    Term* dep_comb = (dep.size() == 1)
                                         ? dep[0]
                                         : (is_forall ? static_cast<Term*>(th_.mk_or(dep))
                                                      : static_cast<Term*>(th_.mk_and(dep)));
                    Term* qdep = miniscope(wrap_q(active_vars, dep_comb), pol, depth + 1);
                    indep.push_back(qdep);
                    return is_forall ? static_cast<Term*>(th_.mk_or(indep))
                                     : static_cast<Term*>(th_.mk_and(indep));
                }
            }

            // 4. Pull quantifier-independent premise out of `∀vs. (A => B)`!
            if (is_forall && bnm == smtlib::IMPLIES && bapp->num_params() == 2) {
                Term* a = bapp->parameters()[0];
                Term* b = bapp->parameters()[1];
                auto avars = filter_vars_for(active_vars, a);
                auto bvars = filter_vars_for(active_vars, b);
                if (avars.empty()) {
                    Term* qb = miniscope(wrap_q(bvars, b), pol, depth + 1);
                    return th_.mk_implies(a, qb);
                }
            }
        }

        if (active_vars.size() == q->variables().size() && body == q->subformula()) {
            return f;
        }
        return wrap_q(active_vars, body);
    }

    Term* desugar_matches(Term* root) {
        if (!root) return nullptr;
        return transform_term(th_, root, [&](Term* t) -> Term* {
            if (!t || !t->is_match()) return t;
            const auto* m = t->as_match();
            Term* data = m->data_term();
            Sort* rs = data->sort()->real_sort();
            if (!rs->is_datatype_sort()) return t;
            SortSymbol* sym = rs->symbol();
            auto dt_args = rs->args();
            const auto& cases = m->cases();
            if (cases.empty()) return t;

            Term* acc = nullptr;
            for (size_t idx = cases.size(); idx > 0; --idx) {
                const auto& mc = cases[idx - 1];
                Term* body = mc.body;
                if (mc.constructor == nullptr) {
                    if (mc.vars.size() == 1) {
                        std::unordered_map<TermVariable*, Term*> sm{{mc.vars[0], data}};
                        body = substitute_term(th_, body, sm);
                    }
                    acc = body;
                } else {
                    const auto& ctors = sym->dt_constructors();
                    size_t ci = ctors.size();
                    for (size_t k = 0; k < ctors.size(); ++k) {
                        if (ctors[k].name == mc.constructor->name()) {
                            ci = k;
                            break;
                        }
                    }
                    if (ci >= ctors.size()) return t;
                    if (!mc.vars.empty()) {
                        std::unordered_map<TermVariable*, Term*> sm;
                        for (size_t vi = 0; vi < mc.vars.size() && vi < ctors[ci].selectors.size(); ++vi) {
                            FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, ci, vi, dt_args);
                            sm[mc.vars[vi]] = th_.term(sfn, data);
                        }
                        body = substitute_term(th_, body, sm);
                    }
                    if (!acc) {
                        acc = body;
                    } else {
                        FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[ci].name, rs);
                        Term* cond = th_.term(tfn, data);
                        acc = th_.term(smtlib::ITE, std::array<Term*, 3>{cond, body, acc});
                    }
                }
            }
            return acc ? acc : t;
        });
    }

    bool check_eligible(const Term* root) {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (!is_fo_sort_supported(t->sort())) return false;
            switch (t->kind()) {
                case TermKind::Constant:
                case TermKind::Lambda:
                    return false;
                case TermKind::Variable:
                    break;
                case TermKind::Annotated:
                    stk.push_back(t->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : t->as_let()->values()) stk.push_back(v);
                    stk.push_back(t->as_let()->subterm());
                    break;
                case TermKind::Match:
                    stk.push_back(t->as_match()->data_term());
                    for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                    break;
                case TermKind::Quantified:
                    for (TermVariable* v : t->as_quant()->variables()) {
                        if (!is_fo_sort_supported(v->sort())) return false;
                    }
                    stk.push_back(t->as_quant()->subformula());
                    break;
                case TermKind::Application: {
                    const auto* app = t->as_app();
                    const FunctionSymbol* fn = app->function();
                    const std::string_view nm = fn->name();
                    if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                        // Supported
                    } else if (fn->is_intern()) {
                        if (nm == "true" || nm == "false" || nm == smtlib::NOT ||
                            nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES ||
                            nm == smtlib::XOR || nm == smtlib::EQUALS || nm == smtlib::DISTINCT ||
                            nm == smtlib::ITE) {
                            // Supported
                        } else {
                            return false;
                        }
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                    break;
                }
            }
        }
        return true;
    }

    Term* binarize_implies(const ApplicationTerm* app) {
        const size_t n = app->num_params();
        Term* cur = app->parameters()[n - 1];
        for (size_t i = n - 1; i > 0; --i) {
            cur = th_.mk_implies(app->parameters()[i - 1], cur);
        }
        return cur;
    }

    Term* binarize_eq_chain(const ApplicationTerm* app) {
        std::vector<Term*> conj;
        conj.reserve(app->num_params() - 1);
        for (size_t i = 0; i + 1 < app->num_params(); ++i) {
            conj.push_back(th_.mk_eq(app->parameters()[i], app->parameters()[i + 1]));
        }
        return th_.mk_and(conj);
    }

    Term* binarize_xor(const ApplicationTerm* app) {
        Term* cur = app->parameters()[0];
        for (size_t i = 1; i < app->num_params(); ++i) {
            cur = th_.term(smtlib::XOR, std::array<Term*, 2>{cur, app->parameters()[i]});
        }
        return cur;
    }

    bool translate_term(Term* t,
                        std::vector<FoTermId>& univ_vars,
                        uint16_t& next_var_idx,
                        std::unordered_map<TermVariable*, FoTermId>& env,
                        FoTermId& out) {
        t = unwrap_annot(t);
        if (!t) return false;

        if (t->sort()->real_sort()->is_bool_sort()) {
            FoSortId bs = get_bool_proxy_sort();
            if (t == th_.true_term()) {
                out = arena_.mk_const(bool_true_sym_);
                return true;
            }
            if (t == th_.false_term()) {
                out = arena_.mk_const(bool_false_sym_);
                return true;
            }
            if (t->is_variable()) {
                auto it = env.find(t->as_var());
                if (it != env.end()) {
                    out = it->second;
                    return true;
                }
                return false;
            }
            auto deps = collect_dep_vars(t, univ_vars, env);
            FoSymId bsym = make_skolem(deps, bs);
            FoTermId bterm = arena_.mk_app(bsym, deps);
            FoTermId tt = arena_.mk_const(bool_true_sym_);
            FoTermId ff = arena_.mk_const(bool_false_sym_);
            if (!clausify_guarded(FoLit{true, true, bterm, tt}, t, false, univ_vars, next_var_idx, env, 0)) return false;
            if (!clausify_guarded(FoLit{true, true, bterm, ff}, t, true, univ_vars, next_var_idx, env, 0)) return false;
            out = bterm;
            return true;
        }

        if (t->is_variable()) {
            auto it = env.find(t->as_var());
            if (it == env.end()) return false;
            out = it->second;
            return true;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_intern() && fn->name() == smtlib::ITE && app->num_params() == 3) {
                FoSortId ret_s = get_or_add_sort(app->sort(), true);
                auto deps = collect_dep_vars(app, univ_vars, env);
                FoSymId ite_sym = make_skolem(deps, ret_s);
                FoTermId ite_term = arena_.mk_app(ite_sym, deps);
                FoTermId t_then = kNullTerm, t_else = kNullTerm;
                if (!translate_term(app->parameters()[1], univ_vars, next_var_idx, env, t_then)) return false;
                if (!translate_term(app->parameters()[2], univ_vars, next_var_idx, env, t_else)) return false;

                FoLit eq_then{true, true, ite_term, t_then};
                FoLit eq_else{true, true, ite_term, t_else};
                if (!clausify_guarded(eq_then, app->parameters()[0], false, univ_vars, next_var_idx, env, 0)) return false;
                if (!clausify_guarded(eq_else, app->parameters()[0], true, univ_vars, next_var_idx, env, 0)) return false;
                out = ite_term;
                return true;
            }
            if (fn->is_intern() && !fn->is_constructor() && !fn->is_selector()) {
                return false;
            }
            FoSymId sid = get_or_add_sym(fn, /*is_pred=*/false);
            std::vector<FoTermId> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                FoTermId a = kNullTerm;
                if (!translate_term(p, univ_vars, next_var_idx, env, a)) return false;
                args.push_back(a);
            }
            out = arena_.mk_app(sid, args);
            return true;
        }
        return false;
    }

    void emit_clause(std::vector<FoLit> lits) {
        if (normalize_clause_lits(arena_, lits)) return;
        if (lits.empty()) {
            res_.trivially_unsat = true;
            return;
        }
        res_.clauses.push_back(std::move(lits));
    }

    // If `t` at polarity `pol` is a top-level conjunction, extract its conjuncts (preserving `pol`).
    bool extract_top_conjuncts(Term* t, bool pol, std::vector<Term*>& out) {
        t = unwrap_annot(t);
        if (!t || !t->is_application()) return false;
        auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        if (pol) {
            if (nm == smtlib::AND && app->num_params() >= 2) {
                out.assign(app->parameters().begin(), app->parameters().end());
                return true;
            }
            if (nm == smtlib::NOT && app->num_params() == 1) {
                Term* inner = unwrap_annot(app->parameters()[0]);
                if (inner && inner->is_application()) {
                    auto* iapp = inner->as_app();
                    const std::string_view inm = iapp->function()->name();
                    if (inm == smtlib::OR && iapp->num_params() >= 2) {
                        out.reserve(iapp->num_params());
                        for (Term* p : iapp->parameters()) out.push_back(th_.mk_not(p));
                        return true;
                    }
                    if (inm == smtlib::IMPLIES && iapp->num_params() == 2) {
                        out.push_back(iapp->parameters()[0]);
                        out.push_back(th_.mk_not(iapp->parameters()[1]));
                        return true;
                    }
                }
            }
        } else {
            if (nm == smtlib::OR && app->num_params() >= 2) {
                out.assign(app->parameters().begin(), app->parameters().end());
                return true;
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                out.push_back(th_.mk_not(app->parameters()[0]));
                out.push_back(app->parameters()[1]);
                return true;
            }
            if (nm == smtlib::NOT && app->num_params() == 1) {
                Term* inner = unwrap_annot(app->parameters()[0]);
                if (inner && inner->is_application() &&
                    inner->as_app()->function()->name() == smtlib::AND &&
                    inner->as_app()->num_params() >= 2) {
                    out.reserve(inner->as_app()->num_params());
                    for (Term* p : inner->as_app()->parameters()) out.push_back(th_.mk_not(p));
                    return true;
                }
            }
        }
        return false;
    }

    bool clausify_top(Term* f, bool pol,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      uint32_t split_depth) {
        f = unwrap_annot(f);
        if (!f) return false;
        if (f == th_.true_term()) {
            if (!pol) res_.trivially_unsat = true;
            return true;
        }
        if (f == th_.false_term()) {
            if (pol) res_.trivially_unsat = true;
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
            if (((pol && nm == smtlib::OR) || (!pol && nm == smtlib::AND)) &&
                app->num_params() >= 2 && split_depth < 5) {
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
                if (split_idx >= 0 && prod <= 12) {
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
                    if (!pol) res_.trivially_unsat = true;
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
                        cons->as_app()->function()->name() == smtlib::AND) {
                        Term* h_all = hyps.size() == 1 ? hyps[0] : static_cast<Term*>(th_.mk_and(hyps));
                        for (Term* cp : cons->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(h_all, cp), true, univ_vars, next_var_idx, env, split_depth + 1))
                                return false;
                            if (res_.trivially_unsat) return true;
                        }
                        return true;
                    }
                    // `(=> (or a1 a2) b)` -> `(=> a1 b) ∧ (=> a2 b)` (when small)
                    if (hyps.size() == 1 && a->is_application() &&
                        a->as_app()->function()->name() == smtlib::OR &&
                        a->as_app()->num_params() <= 4) {
                        for (Term* ap : a->as_app()->parameters()) {
                            if (!clausify_top(th_.mk_implies(ap, b), true, univ_vars, next_var_idx, env, split_depth + 1))
                                return false;
                            if (res_.trivially_unsat) return true;
                        }
                        return true;
                    }
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_top(binarize_eq_chain(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_top(binarize_xor(app), pol, univ_vars, next_var_idx, env, split_depth);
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
                if (split_depth < 3) {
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
            if (nm == smtlib::XOR && app->num_params() == 2 && split_depth < 3) {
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
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 3) {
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
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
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

    bool introduce_tseitin(Term* f, bool pol,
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

    bool clausify_guarded(const FoLit& guard, Term* f, bool pol,
                          std::vector<FoTermId>& univ_vars,
                          uint16_t& next_var_idx,
                          std::unordered_map<TermVariable*, FoTermId>& env,
                          uint32_t split_depth) {
        f = unwrap_annot(f);
        if (!f) return false;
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
            // Small CNF distribution inside guarded formulas (eliminates cascading `@fo_def_k` defs!).
            if (((pol && nm == smtlib::OR) || (!pol && nm == smtlib::AND)) &&
                app->num_params() >= 2 && split_depth < 3) {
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
                if (split_idx >= 0 && prod <= 8) {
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
                if (split_depth < 2 && b->is_application() && b->as_app()->function()->name() == smtlib::AND) {
                    for (Term* bp : b->as_app()->parameters()) {
                        if (!clausify_guarded(guard, th_.mk_implies(a, bp), true, univ_vars, next_var_idx, env, split_depth + 1))
                            return false;
                    }
                    return true;
                }
            }
            if (nm == smtlib::EQUALS && app->num_params() > 2) {
                return clausify_guarded(guard, binarize_eq_chain(app), pol, univ_vars, next_var_idx, env, split_depth);
            }
            if (nm == smtlib::XOR && app->num_params() > 2) {
                return clausify_guarded(guard, binarize_xor(app), pol, univ_vars, next_var_idx, env, split_depth);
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
                if (split_depth < 2) {
                    if (want_eq) {
                        if (!clausify_guarded(guard, th_.mk_implies(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        return clausify_guarded(guard, th_.mk_implies(b, a), true, univ_vars, next_var_idx, env, split_depth + 1);
                    } else {
                        if (!clausify_guarded(guard, th_.mk_or(a, b), true, univ_vars, next_var_idx, env, split_depth + 1)) return false;
                        return clausify_guarded(guard, th_.mk_or(th_.mk_not(a), th_.mk_not(b)), true, univ_vars, next_var_idx, env, split_depth + 1);
                    }
                }
            }
            if (nm == smtlib::ITE && app->num_params() == 3 && split_depth < 2) {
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
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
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

    bool collect_disj(Term* f, bool pol,
                      std::vector<FoLit>& lits,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      bool& taut) {
        f = unwrap_annot(f);
        if (!f) return false;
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
            if (!fn->is_intern() || fn->is_tester() || fn->is_selector()) {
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
        if (f->is_quantified()) {
            // Pull quantifiers directly out of disjunctions (eliminating unnecessary Tseitin defs!):
            //   - `P ∨ (∀x. Q(x))`  <=> `∀x. (P ∨ Q(x))` (fresh `x` via monotonic `next_var_idx`)
            //   - `P ∨ (∃x. Q(x))`  <=> `∃x. (P ∨ Q(x))` (Skolemized on minimal free `univ_vars`)
            auto* q = f->as_quant();
            for (size_t vi = 0; vi < q->variables().size(); ++vi) {
                if (q->variables()[vi]->sort()->real_sort()->is_bool_sort()) {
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

    void emit_dt_axioms() {
        std::unordered_set<Sort*> done;
        const bool small_problem = (res_.clauses.size() < 120);
        for (size_t dti = 0; dti < seen_dt_sorts_.size(); ++dti) {
            Sort* rs = seen_dt_sorts_[dti];
            if (!done.insert(rs).second) continue;
            SortSymbol* sym = rs->symbol();
            auto dt_args = rs->args();
            const auto& ctors = sym->dt_constructors();
            const size_t nc = ctors.size();
            if (nc == 0 || nc > 16) continue;

            const FoSortId dt_sort_id = get_or_add_sort(rs, true);
            std::vector<FoSymId> ctor_syms(nc);
            std::vector<std::vector<FoSortId>> ctor_arg_sorts(nc);
            bool all_ok = true;
            for (size_t ci = 0; ci < nc; ++ci) {
                FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, ci, dt_args);
                for (Sort* ps : cfn->param_sorts()) {
                    if (!is_fo_sort_supported(ps)) {
                        all_ok = false;
                        break;
                    }
                }
                if (!all_ok) break;
                ctor_syms[ci] = get_or_add_sym(cfn, false);
                ctor_arg_sorts[ci] = arena_.sym_info(ctor_syms[ci]).arg_sorts;
            }
            if (!all_ok) continue;

            // 1. Constructor distinctness: `C_i(x) != C_j(y)` for i < j
            for (size_t i = 0; i < nc; ++i) {
                for (size_t j = i + 1; j < nc; ++j) {
                    uint16_t vc = 0;
                    std::vector<FoTermId> xi, xj;
                    for (FoSortId s : ctor_arg_sorts[i]) xi.push_back(make_var(s, vc++));
                    for (FoSortId s : ctor_arg_sorts[j]) xj.push_back(make_var(s, vc++));
                    FoTermId ti = arena_.mk_app(ctor_syms[i], xi);
                    FoTermId tj = arena_.mk_app(ctor_syms[j], xj);
                    emit_clause({FoLit{false, true, ti, tj}});
                }
            }

            // 2. Constructor injectivity & 1-step acyclicity
            for (size_t i = 0; i < nc; ++i) {
                const size_t ar = ctor_arg_sorts[i].size();
                if (ar == 0) continue;
                uint16_t vc = 0;
                std::vector<FoTermId> x, y;
                for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                for (FoSortId s : ctor_arg_sorts[i]) y.push_back(make_var(s, vc++));
                FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                FoTermId ty = arena_.mk_app(ctor_syms[i], y);
                for (size_t m = 0; m < ar; ++m) {
                    emit_clause({FoLit{false, true, tx, ty}, FoLit{true, true, x[m], y[m]}});
                }
                for (size_t m = 0; m < ar; ++m) {
                    if (ctor_arg_sorts[i][m] == dt_sort_id) {
                        emit_clause({FoLit{false, true, x[m], tx}});
                    }
                }
            }

            // 3. Selector & tester laws for symbols referenced in the problem.
            bool any_tester_used = false;
            std::vector<FoSymId> tester_syms(nc, UINT32_MAX);
            for (size_t i = 0; i < nc; ++i) {
                uint16_t vc = 0;
                std::vector<FoTermId> x;
                for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                FoTermId tx = arena_.mk_app(ctor_syms[i], x);

                for (size_t m = 0; m < ctors[i].selectors.size(); ++m) {
                    FunctionSymbol* sfn = th_.instantiate_dt_selector(sym, i, m, dt_args);
                    auto sit = sym_map_.find(sfn);
                    if (sit != sym_map_.end()) {
                        if (arena_.sym_info(sit->second).is_pred) {
                            FoTermId sel_atom = arena_.mk_app(sit->second, std::array<FoTermId, 1>{tx});
                            FoTermId tt = arena_.mk_const(bool_true_sym_);
                            FoTermId ff = arena_.mk_const(bool_false_sym_);
                            emit_clause({FoLit{false, false, sel_atom, kNullTerm}, FoLit{true, true, x[m], tt}});
                            emit_clause({FoLit{true, false, sel_atom, kNullTerm}, FoLit{true, true, x[m], ff}});
                        } else {
                            FoTermId sel_app = arena_.mk_app(sit->second, std::array<FoTermId, 1>{tx});
                            emit_clause({FoLit{true, true, sel_app, x[m]}});
                        }
                    }
                }
                FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[i].name, rs);
                auto tit = sym_map_.find(tfn);
                if (tit != sym_map_.end()) {
                    any_tester_used = true;
                    tester_syms[i] = tit->second;
                    emit_clause({FoLit{true, false, arena_.mk_app(tit->second, std::array<FoTermId, 1>{tx}), kNullTerm}});
                    for (size_t j = 0; j < nc; ++j) {
                        if (j == i) continue;
                        uint16_t v2 = 0;
                        std::vector<FoTermId> y;
                        for (FoSortId s : ctor_arg_sorts[j]) y.push_back(make_var(s, v2++));
                        FoTermId ty = arena_.mk_app(ctor_syms[j], y);
                        emit_clause({FoLit{false, false, arena_.mk_app(tit->second, std::array<FoTermId, 1>{ty}), kNullTerm}});
                    }
                }
            }

            // 4. Tester exhaustiveness only on small problems with small DT (avoids flooding Sledgehammer!)
            if (small_problem && any_tester_used && nc <= 4) {
                FoTermId xv = make_var(dt_sort_id, 0);
                std::vector<FoLit> exh;
                exh.reserve(nc);
                for (size_t i = 0; i < nc; ++i) {
                    if (tester_syms[i] == UINT32_MAX) {
                        FunctionSymbol* tfn = th_.instantiate_dt_tester(sym, ctors[i].name, rs);
                        tester_syms[i] = get_or_add_sym(tfn, true);
                        uint16_t vc = 0;
                        std::vector<FoTermId> x;
                        for (FoSortId s : ctor_arg_sorts[i]) x.push_back(make_var(s, vc++));
                        FoTermId tx = arena_.mk_app(ctor_syms[i], x);
                        emit_clause({FoLit{true, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{tx}), kNullTerm}});
                        for (size_t j = 0; j < nc; ++j) {
                            if (j == i) continue;
                            uint16_t v2 = 0;
                            std::vector<FoTermId> y;
                            for (FoSortId s : ctor_arg_sorts[j]) y.push_back(make_var(s, v2++));
                            FoTermId ty = arena_.mk_app(ctor_syms[j], y);
                            emit_clause({FoLit{false, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{ty}), kNullTerm}});
                        }
                    }
                    exh.push_back(FoLit{true, false, arena_.mk_app(tester_syms[i], std::array<FoTermId, 1>{xv}), kNullTerm});
                }
                emit_clause(std::move(exh));
            }
        }
    }

    FoTermId rewrite_consts(FoTermId t, const std::unordered_map<FoTermId, FoTermId>& rep_map) {
        if (is_var(t)) return t;
        const uint16_t ar = arena_.arity_of(t);
        if (ar == 0) {
            auto it = rep_map.find(t);
            return it != rep_map.end() ? it->second : t;
        }
        const FoSymId sym = arena_.sym_of(t);
        const uint32_t off = arena_.node(t).args_offset;
        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool changed = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            FoTermId na = rewrite_consts(a, rep_map);
            if (na != a) changed = true;
            dst[i] = na;
        }
        return changed ? arena_.mk_app(sym, std::span<const FoTermId>(dst, ar)) : t;
    }

    void mark_term_syms_impure(FoTermId t, std::vector<uint8_t>& impure) const {
        if (is_var(t)) return;
        const FoSymId sym = arena_.sym_of(t);
        if (sym < impure.size()) impure[sym] = 1;
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            mark_term_syms_impure(arena_.arg_at(off, i), impure);
        }
    }

    struct GroundAtomKey {
        bool is_eq = false;
        FoTermId lhs = kNullTerm;
        FoTermId rhs = kNullTerm;
        bool operator==(const GroundAtomKey& o) const noexcept {
            return is_eq == o.is_eq && lhs == o.lhs && rhs == o.rhs;
        }
    };

    struct GroundAtomHash {
        size_t operator()(const GroundAtomKey& k) const noexcept {
            uint64_t h = (static_cast<uint64_t>(k.lhs) << 32) ^ static_cast<uint64_t>(k.rhs);
            if (k.is_eq) h ^= 0xAAAAAAAAAAAAAAAAULL;
            return static_cast<size_t>(h ^ (h >> 33));
        }
    };

    void preprocess_clauses() {
        if (res_.trivially_unsat || res_.clauses.empty()) return;

        std::vector<uint8_t> is_seed(res_.clauses.size(), 0);
        for (uint32_t sci : res_.seed_clauses) {
            if (sci < is_seed.size()) is_seed[sci] = 1;
        }

        for (int round = 0; round < 4; ++round) {
            bool changed = false;

            // 1. Exact duplicate clause elimination (preserving seed flag).
            {
                std::unordered_map<uint64_t, std::vector<size_t>> seen;
                seen.reserve(res_.clauses.size());
                std::vector<std::vector<FoLit>> next_cl;
                std::vector<uint8_t> next_seed;
                next_cl.reserve(res_.clauses.size());
                next_seed.reserve(res_.clauses.size());
                for (size_t i = 0; i < res_.clauses.size(); ++i) {
                    const uint64_t h = hash_clause_lits(res_.clauses[i]);
                    bool dup = false;
                    auto& bucket = seen[h];
                    for (size_t idx : bucket) {
                        if (next_cl[idx] == res_.clauses[i]) {
                            next_seed[idx] |= is_seed[i];
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        bucket.push_back(next_cl.size());
                        next_cl.push_back(std::move(res_.clauses[i]));
                        next_seed.push_back(is_seed[i]);
                    }
                }
                res_.clauses = std::move(next_cl);
                is_seed = std::move(next_seed);
            }

            // 2. Ground constant-equality union-find propagation (`c1 = c2` for 0-ary constants).
            {
                std::unordered_map<FoTermId, FoTermId> uf;
                auto find_rep = [&](FoTermId x) {
                    FoTermId r = x;
                    while (true) {
                        auto it = uf.find(r);
                        if (it == uf.end() || it->second == r) break;
                        r = it->second;
                    }
                    FoTermId cur = x;
                    while (cur != r) {
                        FoTermId nxt = uf[cur];
                        uf[cur] = r;
                        cur = nxt;
                    }
                    return r;
                };
                for (const auto& cl : res_.clauses) {
                    if (cl.size() != 1 || !cl[0].is_eq || !cl[0].positive) continue;
                    FoTermId a = cl[0].lhs;
                    FoTermId b = cl[0].rhs;
                    if (is_var(a) || is_var(b) || a == b) continue;
                    if (arena_.arity_of(a) != 0 || arena_.arity_of(b) != 0) continue;
                    if (!uf.count(a)) uf[a] = a;
                    if (!uf.count(b)) uf[b] = b;
                    FoTermId ra = find_rep(a);
                    FoTermId rb = find_rep(b);
                    if (ra != rb) {
                        if (ra < rb) uf[rb] = ra;
                        else uf[ra] = rb;
                    }
                }
                std::unordered_map<FoTermId, FoTermId> rep_map;
                for (const auto& [k, _] : uf) {
                    FoTermId r = find_rep(k);
                    if (r != k) rep_map[k] = r;
                }
                if (!rep_map.empty()) {
                    changed = true;
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        auto& cl = res_.clauses[i];
                        bool cl_mod = false;
                        for (FoLit& l : cl) {
                            FoTermId nl = rewrite_consts(l.lhs, rep_map);
                            if (nl != l.lhs) { l.lhs = nl; cl_mod = true; }
                            if (l.is_eq) {
                                FoTermId nr = rewrite_consts(l.rhs, rep_map);
                                if (nr != l.rhs) { l.rhs = nr; cl_mod = true; }
                            }
                        }
                        if (cl_mod) {
                            if (normalize_clause_lits(arena_, cl)) continue; // tautology
                            if (cl.empty()) {
                                res_.trivially_unsat = true;
                                return;
                            }
                        }
                        next_cl.push_back(std::move(cl));
                        next_seed.push_back(is_seed[i]);
                    }
                    res_.clauses = std::move(next_cl);
                    is_seed = std::move(next_seed);
                }
            }

            // 3. Ground unit literal subsumption & unit resolution.
            {
                std::unordered_map<GroundAtomKey, uint8_t, GroundAtomHash> g_units;
                for (const auto& cl : res_.clauses) {
                    if (cl.size() != 1) continue;
                    const FoLit& l = cl[0];
                    if (!arena_.is_ground(l.lhs)) continue;
                    if (l.is_eq && !arena_.is_ground(l.rhs)) continue;
                    GroundAtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
                    uint8_t& mask = g_units[key];
                    mask |= (l.positive ? 1u : 2u);
                    if (mask == 3u) {
                        res_.trivially_unsat = true;
                        return;
                    }
                }
                if (!g_units.empty()) {
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        auto& cl = res_.clauses[i];
                        if (cl.size() <= 1) {
                            next_cl.push_back(std::move(cl));
                            next_seed.push_back(is_seed[i]);
                            continue;
                        }
                        bool subsumed = false;
                        bool shrunk = false;
                        std::vector<FoLit> kept;
                        kept.reserve(cl.size());
                        for (const FoLit& l : cl) {
                            if (arena_.is_ground(l.lhs) && (!l.is_eq || arena_.is_ground(l.rhs))) {
                                GroundAtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
                                if (auto it = g_units.find(key); it != g_units.end()) {
                                    const uint8_t need = l.positive ? 1u : 2u;
                                    if (it->second & need) {
                                        subsumed = true;
                                        break;
                                    } else {
                                        shrunk = true;
                                        continue;
                                    }
                                }
                            }
                            kept.push_back(l);
                        }
                        if (subsumed) {
                            changed = true;
                            continue;
                        }
                        if (shrunk) {
                            changed = true;
                            if (kept.empty()) {
                                res_.trivially_unsat = true;
                                return;
                            }
                            if (normalize_clause_lits(arena_, kept)) continue;
                            if (kept.empty()) {
                                res_.trivially_unsat = true;
                                return;
                            }
                            next_cl.push_back(std::move(kept));
                            next_seed.push_back(is_seed[i]);
                        } else {
                            next_cl.push_back(std::move(cl));
                            next_seed.push_back(is_seed[i]);
                        }
                    }
                    res_.clauses = std::move(next_cl);
                    is_seed = std::move(next_seed);
                }
            }

            // 4. Pure Predicate Elimination (equisatisfiable for UNSAT proving).
            {
                const uint32_t nsyms = arena_.num_syms();
                std::vector<uint8_t> pos_seen(nsyms, 0), neg_seen(nsyms, 0), impure(nsyms, 0);
                for (const auto& cl : res_.clauses) {
                    for (const FoLit& l : cl) {
                        if (l.is_eq) {
                            mark_term_syms_impure(l.lhs, impure);
                            mark_term_syms_impure(l.rhs, impure);
                        } else {
                            const FoSymId psym = arena_.sym_of(l.lhs);
                            if (psym < nsyms) {
                                if (l.positive) pos_seen[psym] = 1;
                                else neg_seen[psym] = 1;
                            }
                            for (FoTermId a : arena_.args(l.lhs)) {
                                mark_term_syms_impure(a, impure);
                            }
                        }
                    }
                }
                std::vector<uint8_t> is_pure(nsyms, 0);
                bool any_pure = false;
                for (uint32_t s = 0; s < nsyms; ++s) {
                    if (arena_.sym_info(s).is_pred && !impure[s] &&
                        (pos_seen[s] != neg_seen[s])) {
                        is_pure[s] = 1;
                        any_pure = true;
                    }
                }
                if (any_pure) {
                    changed = true;
                    std::vector<std::vector<FoLit>> next_cl;
                    std::vector<uint8_t> next_seed;
                    next_cl.reserve(res_.clauses.size());
                    next_seed.reserve(res_.clauses.size());
                    for (size_t i = 0; i < res_.clauses.size(); ++i) {
                        bool drop = false;
                        for (const FoLit& l : res_.clauses[i]) {
                            if (!l.is_eq && is_pure[arena_.sym_of(l.lhs)]) {
                                drop = true;
                                break;
                            }
                        }
                        if (!drop) {
                            next_cl.push_back(std::move(res_.clauses[i]));
                            next_seed.push_back(is_seed[i]);
                        }
                    }
                    res_.clauses = std::move(next_cl);
                    is_seed = std::move(next_seed);
                }
            }

            if (!changed || res_.clauses.empty()) break;
        }

        res_.seed_clauses.clear();
        for (size_t i = 0; i < is_seed.size(); ++i) {
            if (is_seed[i]) res_.seed_clauses.push_back(static_cast<uint32_t>(i));
        }
    }

    Theory& th_;
    FoTermArena& arena_;
    FoClausifyResult& res_;
    std::unordered_map<const Sort*, FoSortId> sort_map_;
    std::unordered_map<const FunctionSymbol*, FoSymId> sym_map_;
    std::vector<Sort*> seen_dt_sorts_;
    bool has_bool_proxy_ = false;
    FoSortId bool_proxy_sort_ = 0;
    FoSymId bool_true_sym_ = 0;
    FoSymId bool_false_sym_ = 0;
    uint64_t sk_ctr_ = 0;
    uint64_t def_ctr_ = 0;
};

} // namespace

FoClausifyResult clausify_for_fo(Theory& th,
                                 std::span<Term* const> assertions,
                                 FoTermArena& arena) {
    FoClausifyResult res;
    FoClausifier cl(th, arena, res);
    if (!cl.run(assertions)) {
        res.eligible = false;
    }
    return res;
}

bool apply_sine_filter(const FoTermArena& arena,
                       const std::vector<std::vector<FoLit>>& all_clauses,
                       const std::vector<uint32_t>& seed_indices,
                       std::vector<std::vector<FoLit>>& out_filtered,
                       std::vector<uint32_t>& out_seed_indices,
                       double tolerance,
                       uint32_t depth_limit) {
    out_seed_indices.clear();
    const size_t nc = all_clauses.size();
    if (nc <= 150) return false;

    const uint32_t nsyms = arena.num_syms();
    if (nsyms == 0) return false;

    std::vector<uint32_t> eff_seeds = seed_indices;
    if (eff_seeds.size() < 8) {
        for (size_t ci = 0; ci < nc; ++ci) {
            bool all_neg = !all_clauses[ci].empty();
            for (const FoLit& l : all_clauses[ci]) {
                if (l.positive) { all_neg = false; break; }
            }
            if (all_neg) eff_seeds.push_back(static_cast<uint32_t>(ci));
        }
    }
    if (eff_seeds.empty()) return false;

    std::vector<uint8_t> is_seed_flag(nc, 0);
    for (uint32_t sci : eff_seeds) {
        if (sci < nc) is_seed_flag[sci] = 1;
    }

    std::vector<std::vector<FoSymId>> clause_syms(nc);
    std::vector<uint32_t> gen(nsyms, 0u);
    for (size_t ci = 0; ci < nc; ++ci) {
        auto& syms = clause_syms[ci];
        for (const FoLit& l : all_clauses[ci]) {
            arena.collect_syms(l.lhs, syms);
            if (l.is_eq) arena.collect_syms(l.rhs, syms);
        }
        for (FoSymId s : syms) ++gen[s];
    }

    std::vector<std::vector<uint32_t>> triggers(nsyms);
    std::vector<uint8_t> selected(nc, 0);
    for (size_t ci = 0; ci < nc; ++ci) {
        if (clause_syms[ci].empty()) {
            selected[ci] = 1;
            continue;
        }
        uint32_t min_g = UINT32_MAX;
        for (FoSymId s : clause_syms[ci]) min_g = std::min(min_g, gen[s]);
        const double thresh = tolerance * static_cast<double>(min_g);
        for (FoSymId s : clause_syms[ci]) {
            if (static_cast<double>(gen[s]) <= thresh) {
                triggers[s].push_back(static_cast<uint32_t>(ci));
            }
        }
    }

    std::vector<uint8_t> sym_visited(nsyms, 0);
    std::queue<std::pair<FoSymId, uint32_t>> q;
    for (uint32_t sci : eff_seeds) {
        if (sci >= nc) continue;
        selected[sci] = 1;
        for (FoSymId s : clause_syms[sci]) {
            if (!sym_visited[s]) {
                sym_visited[s] = 1;
                q.emplace(s, 0u);
            }
        }
    }

    while (!q.empty()) {
        auto [sym, d] = q.front();
        q.pop();
        if (d >= depth_limit) continue;
        for (uint32_t ci : triggers[sym]) {
            if (selected[ci]) continue;
            selected[ci] = 1;
            for (FoSymId ns : clause_syms[ci]) {
                if (!sym_visited[ns]) {
                    sym_visited[ns] = 1;
                    q.emplace(ns, d + 1);
                }
            }
        }
    }

    out_filtered.clear();
    out_filtered.reserve(nc);
    for (size_t ci = 0; ci < nc; ++ci) {
        if (selected[ci]) {
            if (is_seed_flag[ci]) {
                out_seed_indices.push_back(static_cast<uint32_t>(out_filtered.size()));
            }
            out_filtered.push_back(all_clauses[ci]);
        }
    }
    if (out_filtered.empty() || out_filtered.size() >= nc) {
        out_filtered.clear();
        out_seed_indices.clear();
        return false;
    }
    return true;
}

} // namespace helix::fo
