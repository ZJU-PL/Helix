#include "induct/induct_analyze.hpp"

#include "induct/induct_internal.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>

namespace helix::induct {

using detail::contains_symbol;
using detail::tester_ctor_name_local;
using detail::unwrap_annot;

namespace {

Term* simplify_branch_dt(Theory& th, Term* root) {
    if (!root) return nullptr;
    Term* cur = root;
    for (int iter = 0; iter < 4; ++iter) {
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
                            for (size_t i = 0; i < mc.vars.size(); ++i) subst[mc.vars[i]] = ctor_args[i];
                            return substitute_term(th, mc.body, subst);
                        }
                        if (mc.constructor == nullptr) {
                            if (mc.vars.size() == 1) {
                                std::unordered_map<TermVariable*, Term*> subst{{mc.vars[0], dt}};
                                return substitute_term(th, mc.body, subst);
                            }
                            if (mc.vars.empty()) return mc.body;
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
                        std::string_view expected = tester_ctor_name_local(fn);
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
                            for (const auto& c : rs->symbol()->dt_constructors()) {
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
                        if (a->as_app()->function() != b->as_app()->function()) return th.false_term();
                        if (a->as_app()->num_params() == 0) return th.true_term();
                        std::vector<Term*> eqs;
                        for (size_t i = 0; i < a->as_app()->num_params(); ++i) {
                            eqs.push_back(th.mk_eq(a->as_app()->parameters()[i], b->as_app()->parameters()[i]));
                        }
                        return eqs.size() == 1 ? eqs[0] : static_cast<Term*>(th.mk_and(eqs));
                    }
                } else if (nm == smtlib::ITE && app->num_params() == 3) {
                    Term* c = unwrap_annot(app->parameters()[0]);
                    if (c == th.true_term()) return app->parameters()[1];
                    if (c == th.false_term()) return app->parameters()[2];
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

} // namespace


// ============================================================================
// FunctionalSchemeExtractor
// ============================================================================
namespace {

TermVariable* find_tested_dt_var_in_cond(Term* cond, std::span<TermVariable* const> vars) {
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
        for (TermVariable* v : vars) {
            if (arg == v && v->sort()->real_sort()->is_datatype_sort()) return v;
        }
    } else if (fn->name() == smtlib::EQUALS && app->num_params() == 2) {
        Term* a = unwrap_annot(app->parameters()[0]);
        Term* b = unwrap_annot(app->parameters()[1]);
        for (TermVariable* v : vars) {
            if (!v->sort()->real_sort()->is_datatype_sort()) continue;
            if ((a == v && b->is_application() && b->as_app()->function()->is_constructor() && b->as_app()->num_params() == 0) ||
                (b == v && a->is_application() && a->as_app()->function()->is_constructor() && a->as_app()->num_params() == 0)) {
                return v;
            }
        }
    } else if (fn->name() == smtlib::AND || fn->name() == smtlib::OR) {
        for (Term* p : app->parameters()) {
            if (TermVariable* v = find_tested_dt_var_in_cond(p, vars)) return v;
        }
    }
    return nullptr;
}

// Find outermost unguarded splitting construct (`match` on a branch var, `ite`, or DT tester guard
// inside a Bool conjunction/disjunction) without descending into binders.
enum class SplitKind : uint8_t { None, MatchVar, DtVarCond, GeneralIte };

struct SplitSite {
    SplitKind kind = SplitKind::None;
    Term* node = nullptr;
    TermVariable* dt_var = nullptr;
};

SplitSite find_split_site(Term* root,
                          const FunctionSymbol* rec_fn,
                          std::span<TermVariable* const> vars) {
    root = unwrap_annot(root);
    if (!root) return {};

    // BFS/DFS in evaluation order so outermost splits come first.
    std::vector<Term*> stk{root};
    std::unordered_set<Term*> vis;
    while (!stk.empty()) {
        Term* cur = unwrap_annot(stk.back());
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;

        if (cur->is_match()) {
            Term* dt = unwrap_annot(cur->as_match()->data_term());
            for (TermVariable* v : vars) {
                if (dt == v && v->sort()->real_sort()->is_datatype_sort() &&
                    v->sort()->real_sort()->symbol()->dt_constructors().size() <= 6) {
                    return SplitSite{SplitKind::MatchVar, cur, v};
                }
            }
            continue; // Do not descend into unhandled match binder
        }
        if (cur->is_quantified() || cur->is_lambda() || cur->is_let()) {
            continue;
        }
        if (cur->is_application()) {
            auto* app = cur->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::ITE && app->num_params() == 3) {
                Term* cond = unwrap_annot(app->parameters()[0]);
                if (TermVariable* dtv = find_tested_dt_var_in_cond(cond, vars)) {
                    if (dtv->sort()->real_sort()->symbol()->dt_constructors().size() <= 6) {
                        return SplitSite{SplitKind::DtVarCond, cur, dtv};
                    }
                }
                return SplitSite{SplitKind::GeneralIte, cur, nullptr};
            }
            if ((nm == smtlib::AND || nm == smtlib::OR) && contains_symbol(cur, rec_fn)) {
                if (TermVariable* dtv = find_tested_dt_var_in_cond(cur, vars)) {
                    if (dtv->sort()->real_sort()->symbol()->dt_constructors().size() <= 6) {
                        return SplitSite{SplitKind::DtVarCond, cur, dtv};
                    }
                }
            }
            // Descend left-to-right (push in reverse).
            for (size_t i = app->num_params(); i > 0; --i) {
                stk.push_back(app->parameters()[i - 1]);
            }
        }
    }
    return {};
}

Term* replace_exact_node(Theory& th, Term* root, Term* target, Term* repl) {
    if (!root || root == target) return repl;
    return transform_term(th, root, [&](Term* t) -> Term* {
        return (t == target) ? repl : t;
    });
}

// Collect all syntactic calls `rec_fn(a_0..a_{k-1})` in `expr` outside binders.
// Returns false if a recursive call appears inside a binder (Quantified/Lambda/Let/Match)
// or references a variable not in `allowed_vars`.
bool collect_rec_calls_safe(Term* expr,
                            const FunctionSymbol* rec_fn,
                            size_t arity,
                            const std::unordered_set<TermVariable*>& allowed_vars,
                            std::vector<std::vector<Term*>>& out_calls) {
    if (!expr) return true;
    std::vector<Term*> stk{expr};
    std::unordered_set<Term*> vis;
    while (!stk.empty()) {
        Term* cur = unwrap_annot(stk.back());
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        if (cur->is_quantified() || cur->is_lambda() || cur->is_let() || cur->is_match()) {
            if (contains_symbol(cur, rec_fn)) return false;
            continue;
        }
        if (cur->is_application()) {
            auto* app = cur->as_app();
            if (app->function() == rec_fn) {
                if (app->num_params() != arity) return false;
                std::vector<Term*> args;
                args.reserve(arity);
                for (Term* p : app->parameters()) {
                    Term* sp = unwrap_annot(p);
                    compute_free_vars(sp);
                    for (TermVariable* fv : sp->free_vars()) {
                        if (!allowed_vars.count(fv)) return false;
                    }
                    args.push_back(sp);
                }
                bool dup = false;
                for (const auto& ex : out_calls) {
                    if (ex == args) { dup = true; break; }
                }
                if (!dup) out_calls.push_back(std::move(args));
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return true;
}

struct BranchWork {
    std::vector<TermVariable*> vars;
    std::vector<Term*> patterns;
    std::vector<Term*> conds;
    std::vector<std::vector<Term*>> rec_calls;
    Term* expr = nullptr;
};

bool expand_branches_from_worklist(Theory& th,
                                   const FunctionSymbol* fn,
                                   size_t arity,
                                   std::vector<BranchWork> work,
                                   std::vector<FunctionalBranch>& out_branches) {
    constexpr size_t kMaxBranches = 12;
    constexpr size_t kMaxSplits = 24;
    size_t splits = 0;

    while (!work.empty()) {
        if (out_branches.size() + work.size() > kMaxBranches || splits > kMaxSplits) {
            return false;
        }
        BranchWork st = std::move(work.back());
        work.pop_back();

        st.expr = simplify_branch_dt(th, st.expr);
        if (!st.expr) return false;

        SplitSite site = find_split_site(st.expr, fn, st.vars);
        if (site.kind == SplitKind::MatchVar || site.kind == SplitKind::DtVarCond) {
            ++splits;
            TermVariable* dv = site.dt_var;
            Sort* rs = dv->sort()->real_sort();
            SortSymbol* sym = rs->symbol();
            auto dt_args = rs->args();
            const auto& ctors = sym->dt_constructors();
            if (ctors.empty() || ctors.size() > 6) return false;

            // For MatchVar, verify exhaustiveness (all constructors covered or wildcard default).
            if (site.kind == SplitKind::MatchVar) {
                const auto* m = site.node->as_match();
                bool has_default = false;
                std::unordered_set<const FunctionSymbol*> covered;
                for (const auto& mc : m->cases()) {
                    if (!mc.constructor) has_default = true;
                    else covered.insert(mc.constructor);
                }
                if (!has_default) {
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
                        if (!covered.count(cfn)) return false;
                    }
                }
            }

            for (size_t ci = ctors.size(); ci > 0; --ci) {
                const size_t cidx = ci - 1;
                FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, cidx, dt_args);
                std::vector<TermVariable*> new_vars;
                new_vars.reserve(st.vars.size() + ctors[cidx].selector_sorts.size());
                for (TermVariable* ov : st.vars) {
                    if (ov != dv) new_vars.push_back(ov);
                }
                std::vector<Term*> c_args;
                c_args.reserve(ctors[cidx].selector_sorts.size());
                for (Sort* ss : ctors[cidx].selector_sorts) {
                    Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                    TermVariable* wv = th.create_fresh_term_variable("fb", inst_s);
                    new_vars.push_back(wv);
                    c_args.push_back(wv);
                }
                Term* ctor_app = c_args.empty() ? static_cast<Term*>(th.term(cfn))
                                                : static_cast<Term*>(th.term(cfn, c_args));
                std::unordered_map<TermVariable*, Term*> subst{{dv, ctor_app}};

                BranchWork nxt;
                nxt.vars = std::move(new_vars);
                nxt.patterns.reserve(st.patterns.size());
                for (Term* p : st.patterns) nxt.patterns.push_back(substitute_term(th, p, subst));
                nxt.conds.reserve(st.conds.size());
                bool dead = false;
                for (Term* c : st.conds) {
                    Term* sc = simplify_branch_dt(th, substitute_term(th, c, subst));
                    if (sc == th.false_term()) { dead = true; break; }
                    if (sc && sc != th.true_term()) nxt.conds.push_back(sc);
                }
                if (dead) continue;

                nxt.rec_calls.reserve(st.rec_calls.size());
                for (const auto& rc : st.rec_calls) {
                    std::vector<Term*> nrc;
                    nrc.reserve(rc.size());
                    for (Term* a : rc) nrc.push_back(simplify_branch_dt(th, substitute_term(th, a, subst)));
                    nxt.rec_calls.push_back(std::move(nrc));
                }
                nxt.expr = simplify_branch_dt(th, substitute_term(th, st.expr, subst));
                if (!nxt.expr) return false;
                work.push_back(std::move(nxt));
            }
            continue;
        }

        if (site.kind == SplitKind::GeneralIte) {
            ++splits;
            auto* iapp = site.node->as_app();
            Term* cond = unwrap_annot(iapp->parameters()[0]);
            Term* t_then = iapp->parameters()[1];
            Term* t_else = iapp->parameters()[2];

            // Verify cond has no free vars outside st.vars and no binder-trapped rec calls.
            std::unordered_set<TermVariable*> vset(st.vars.begin(), st.vars.end());
            compute_free_vars(cond);
            for (TermVariable* fv : cond->free_vars()) {
                if (!vset.count(fv)) return false;
            }
            if (!collect_rec_calls_safe(cond, fn, arity, vset, st.rec_calls)) return false;

            // Push else first so then is processed first.
            BranchWork else_br = st;
            else_br.conds.push_back(util_not(th, cond));
            else_br.expr = replace_exact_node(th, st.expr, site.node, t_else);
            work.push_back(std::move(else_br));

            BranchWork then_br = std::move(st);
            then_br.conds.push_back(cond);
            then_br.expr = replace_exact_node(th, then_br.expr, site.node, t_then);
            work.push_back(std::move(then_br));
            continue;
        }

        // Leaf branch: collect all recursive calls in `st.expr`.
        std::unordered_set<TermVariable*> vset(st.vars.begin(), st.vars.end());
        if (!collect_rec_calls_safe(st.expr, fn, arity, vset, st.rec_calls)) {
            return false;
        }

        FunctionalBranch fb;
        fb.branch_vars = std::move(st.vars);
        fb.param_patterns = std::move(st.patterns);
        fb.path_conds = std::move(st.conds);
        fb.rec_calls = std::move(st.rec_calls);
        out_branches.push_back(std::move(fb));
    }

    if (out_branches.size() < 2 || out_branches.size() > kMaxBranches) return false;
    bool has_base = false;
    bool has_rec = false;
    for (const auto& br : out_branches) {
        if (br.rec_calls.empty()) has_base = true;
        else has_rec = true;
    }
    return has_base && has_rec;
}

} // namespace

std::vector<FunctionalScheme> FunctionalSchemeExtractor::extract(
    Theory& th,
    std::span<const RecFunDef> rec_defs,
    std::span<Term* const> assertions,
    std::span<Term* const> rec_axioms) {
    std::vector<FunctionalScheme> schemes;
    std::unordered_set<const FunctionSymbol*> seen_funs;

    // Map each `rec_axiom` term to its 0-based index in `assertions`.
    std::unordered_map<const Term*, uint32_t> assert_term_to_idx;
    for (size_t i = 0; i < assertions.size(); ++i) {
        if (!assertions[i]) continue;
        assert_term_to_idx[assertions[i]] = static_cast<uint32_t>(i);
        assert_term_to_idx[unwrap_annot(assertions[i])] = static_cast<uint32_t>(i);
    }

    // Source A: `define-fun-rec` definitions.
    for (size_t r = 0; r < rec_defs.size(); ++r) {
        const RecFunDef& def = rec_defs[r];
        if (!def.fn || !def.body || def.params.empty() || def.params.size() > 6) continue;
        Term* body = formula_unlet(strip_annotations(def.body));
        if (!body || !contains_symbol(body, def.fn)) continue;

        BranchWork init;
        init.vars = def.params;
        init.patterns.assign(def.params.begin(), def.params.end());
        init.expr = body;

        std::vector<FunctionalBranch> branches;
        if (expand_branches_from_worklist(th, def.fn, def.params.size(), {std::move(init)}, branches)) {
            FunctionalScheme sc;
            sc.fn = def.fn;
            sc.params = def.params;
            sc.branches = std::move(branches);
            if (r < rec_axioms.size()) {
                if (auto it = assert_term_to_idx.find(unwrap_annot(rec_axioms[r])); it != assert_term_to_idx.end()) {
                    sc.source_indices.push_back(it->second);
                }
            }
            seen_funs.insert(def.fn);
            schemes.push_back(std::move(sc));
        }
    }

    // Source B: Single quantified defining equation `∀v_1..v_k. (= (f v_1..v_k) body)` where `body` contains `f`.
    for (size_t idx = 0; idx < assertions.size(); ++idx) {
        Term* raw = assertions[idx];
        if (!raw) continue;
        Term* cur = unwrap_annot(formula_unlet(strip_annotations(raw)));
        if (!cur || !cur->is_quantified() || !cur->as_quant()->is_forall()) continue;

        std::vector<TermVariable*> qvars;
        while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
            for (TermVariable* v : cur->as_quant()->variables()) qvars.push_back(v);
            cur = unwrap_annot(cur->as_quant()->subformula());
        }
        if (!cur || !cur->is_application() || qvars.empty() || qvars.size() > 6) continue;
        auto* app = cur->as_app();
        if (app->function()->name() != smtlib::EQUALS || app->num_params() != 2) continue;

        auto try_single_def = [&](Term* lhs, Term* rhs) -> bool {
            lhs = unwrap_annot(lhs);
            rhs = unwrap_annot(rhs);
            if (!lhs || !rhs || !lhs->is_application()) return false;
            auto* lapp = lhs->as_app();
            FunctionSymbol* fn = lapp->function();
            if (!fn->is_uninterpreted() || fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                return false;
            }
            if (seen_funs.count(fn) || lapp->num_params() != qvars.size()) return false;
            if (!contains_symbol(rhs, fn)) return false;

            std::vector<TermVariable*> params;
            std::unordered_set<TermVariable*> pset;
            for (Term* p : lapp->parameters()) {
                Term* sp = unwrap_annot(p);
                if (!sp || !sp->is_variable()) return false;
                TermVariable* pv = sp->as_var();
                if (!pset.insert(pv).second) return false;
                params.push_back(pv);
            }
            // Verify all free vars of rhs are in pset.
            compute_free_vars(rhs);
            for (TermVariable* fv : rhs->free_vars()) {
                if (!pset.count(fv)) return false;
            }

            BranchWork init;
            init.vars = params;
            init.patterns.assign(params.begin(), params.end());
            init.expr = rhs;

            std::vector<FunctionalBranch> branches;
            if (expand_branches_from_worklist(th, fn, params.size(), {std::move(init)}, branches)) {
                FunctionalScheme sc;
                sc.fn = fn;
                sc.params = std::move(params);
                sc.branches = std::move(branches);
                sc.source_indices.push_back(static_cast<uint32_t>(idx));
                seen_funs.insert(fn);
                schemes.push_back(std::move(sc));
                return true;
            }
            return false;
        };

        if (!try_single_def(app->parameters()[0], app->parameters()[1])) {
            try_single_def(app->parameters()[1], app->parameters()[0]);
        }
    }

    // Source C: Multi-axiom exhaustive constructor-case definitions (e.g. `f(Z, y) = ...`, `f(S(x), y) = ...`).
    struct CtorCaseClause {
        size_t active_arg = 0;
        const FunctionSymbol* ctor = nullptr;
        std::vector<TermVariable*> clause_vars;
        std::vector<Term*> arg_patterns;
        Term* rhs = nullptr;
        uint32_t assert_idx = 0;
    };
    std::unordered_map<FunctionSymbol*, std::vector<CtorCaseClause>> ctor_clauses;

    for (size_t idx = 0; idx < assertions.size(); ++idx) {
        Term* raw = assertions[idx];
        if (!raw) continue;
        Term* cur = unwrap_annot(formula_unlet(strip_annotations(raw)));
        if (!cur) continue;
        std::vector<TermVariable*> qvars;
        while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
            for (TermVariable* v : cur->as_quant()->variables()) qvars.push_back(v);
            cur = unwrap_annot(cur->as_quant()->subformula());
        }
        if (!cur || !cur->is_application() || qvars.size() > 8) continue;
        std::unordered_set<TermVariable*> qset(qvars.begin(), qvars.end());

        auto try_add_clause = [&](Term* lhs, Term* rhs) {
            lhs = unwrap_annot(lhs);
            rhs = unwrap_annot(rhs);
            if (!lhs || !rhs || !lhs->is_application()) return;
            auto* lapp = lhs->as_app();
            FunctionSymbol* fn = lapp->function();
            if (!fn->is_uninterpreted() || fn->is_constructor() || fn->is_selector() || fn->is_tester()) return;
            if (seen_funs.count(fn) || lapp->num_params() == 0 || lapp->num_params() > 5) return;

            // Find a single ADT constructor argument position `active_arg`; all other args must be distinct vars.
            int active_pos = -1;
            const FunctionSymbol* matched_ctor = nullptr;
            std::unordered_set<TermVariable*> used_vars;
            std::vector<Term*> pats;
            pats.reserve(lapp->num_params());

            for (size_t i = 0; i < lapp->num_params(); ++i) {
                Term* a = unwrap_annot(lapp->parameters()[i]);
                if (!a) return;
                if (a->is_variable()) {
                    TermVariable* av = a->as_var();
                    if (!qset.count(av) || !used_vars.insert(av).second) return;
                    pats.push_back(av);
                } else if (a->is_application() && a->as_app()->function()->is_constructor()) {
                    if (active_pos >= 0) return; // Only single-arg top-level pattern here; nested args split via rhs
                    active_pos = static_cast<int>(i);
                    matched_ctor = a->as_app()->function();
                    for (Term* ca : a->as_app()->parameters()) {
                        Term* sca = unwrap_annot(ca);
                        if (!sca || !sca->is_variable()) return;
                        TermVariable* cv = sca->as_var();
                        if (!qset.count(cv) || !used_vars.insert(cv).second) return;
                    }
                    pats.push_back(a);
                } else {
                    return;
                }
            }
            if (active_pos < 0 || !matched_ctor) return;
            compute_free_vars(rhs);
            for (TermVariable* fv : rhs->free_vars()) {
                if (!used_vars.count(fv)) return;
            }
            CtorCaseClause cl;
            cl.active_arg = static_cast<size_t>(active_pos);
            cl.ctor = matched_ctor;
            cl.clause_vars.assign(used_vars.begin(), used_vars.end());
            cl.arg_patterns = std::move(pats);
            cl.rhs = rhs;
            cl.assert_idx = static_cast<uint32_t>(idx);
            ctor_clauses[fn].push_back(std::move(cl));
        };

        auto* app = cur->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::EQUALS && app->num_params() == 2) {
            try_add_clause(app->parameters()[0], app->parameters()[1]);
            try_add_clause(app->parameters()[1], app->parameters()[0]);
        } else if (nm == smtlib::NOT && app->num_params() == 1) {
            try_add_clause(app->parameters()[0], th.false_term());
        } else if (app->function()->is_uninterpreted() && app->sort()->is_bool_sort()) {
            try_add_clause(cur, th.true_term());
        }
    }

    for (auto& [fn, clauses] : ctor_clauses) {
        if (seen_funs.count(fn) || clauses.size() < 2) continue;
        // Group by `active_arg`.
        for (size_t pos = 0; pos < fn->num_params(); ++pos) {
            Sort* ps = fn->param_sorts()[pos]->real_sort();
            if (!GoalExtractor::is_inductive_adt_sort(ps)) continue;
            SortSymbol* sym = ps->symbol();
            const auto& ctors = sym->dt_constructors();
            if (ctors.size() < 2 || ctors.size() > 6) continue;

            std::unordered_map<const FunctionSymbol*, const CtorCaseClause*> by_ctor;
            bool has_rec_rhs = false;
            for (const auto& cl : clauses) {
                if (cl.active_arg != pos) continue;
                if (!by_ctor.count(cl.ctor)) {
                    by_ctor[cl.ctor] = &cl;
                    if (contains_symbol(cl.rhs, fn)) has_rec_rhs = true;
                }
            }
            if (!has_rec_rhs || by_ctor.size() != ctors.size()) continue;

            // Only build multi-axiom functional scheme if at least one rhs has an `ite`/`match`/tester split
            // (plain constructor structural recursion is already handled by `try_adt_structural`!).
            bool has_extra_branching = false;
            for (const auto& [_, cl] : by_ctor) {
                if (find_split_site(cl->rhs, fn, cl->clause_vars).kind != SplitKind::None) {
                    has_extra_branching = true;
                    break;
                }
            }
            if (!has_extra_branching) continue;

            std::vector<BranchWork> work;
            std::vector<uint32_t> src_idxs;
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, ps->args());
                auto it = by_ctor.find(cfn);
                if (it == by_ctor.end()) { work.clear(); break; }
                const CtorCaseClause* cl = it->second;
                BranchWork bw;
                bw.vars = cl->clause_vars;
                bw.patterns = cl->arg_patterns;
                bw.expr = cl->rhs;
                work.push_back(std::move(bw));
                src_idxs.push_back(cl->assert_idx);
            }
            if (work.empty()) continue;

            std::vector<FunctionalBranch> branches;
            if (expand_branches_from_worklist(th, fn, fn->num_params(), std::move(work), branches)) {
                FunctionalScheme sc;
                sc.fn = fn;
                for (size_t pi = 0; pi < fn->num_params(); ++pi) {
                    sc.params.push_back(th.create_fresh_term_variable("fp", fn->param_sorts()[pi]->real_sort()));
                }
                sc.branches = std::move(branches);
                sc.source_indices = std::move(src_idxs);
                seen_funs.insert(fn);
                schemes.push_back(std::move(sc));
                break;
            }
        }
    }

    return schemes;
}


} // namespace helix::induct
