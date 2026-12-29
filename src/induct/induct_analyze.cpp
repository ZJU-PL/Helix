#include "induct/induct_analyze.hpp"

#include "induct/induct_internal.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <numeric>

namespace helix::induct {

namespace detail {

bool contains_symbol(const Term* root, const FunctionSymbol* fn) {
    if (!root || !fn) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (app->function() == fn) return true;
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified:
                stk.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                stk.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
        }
    }
    return false;
}

} // namespace detail

using detail::contains_symbol;
using detail::extract_int_const;
using detail::unwrap_annot;

namespace {

bool is_uninterpreted_nullary_const(const Term* t) {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->num_params() != 0) return false;
    const FunctionSymbol* fn = app->function();
    if (!fn) return false;
    if (fn->is_defined() || fn->is_constructor() || fn->is_selector() ||
        fn->is_tester() || fn->is_model_value()) {
        return false;
    }
    return fn->is_uninterpreted();
}

void collect_nullary_consts(const Term* root, std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out) {
    if (!root) return;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Application: {
                const auto* app = t->as_app();
                if (is_uninterpreted_nullary_const(t)) {
                    out.insert(const_cast<Term*>(t));
                }
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified:
                stk.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                stk.push_back(t->as_lambda()->subterm());
                break;
            case TermKind::Match:
                stk.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
                break;
        }
    }
}

void flatten_conjunction(Term* t, std::vector<Term*>& out) {
    if (!t) return;
    t = unwrap_annot(t);
    if (t->is_application() && t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) {
            flatten_conjunction(p, out);
        }
        return;
    }
    out.push_back(t);
}

struct FlatAssertion {
    Term* term = nullptr;
    uint32_t orig_idx = 0;
    bool is_rec_ax = false;
};

void flatten_conjunction_indexed(Term* t, uint32_t orig_idx, bool is_rec_ax,
                                 std::vector<FlatAssertion>& out) {
    if (!t) return;
    t = unwrap_annot(t);
    if (t->is_application() && t->as_app()->function()->name() == smtlib::AND) {
        for (Term* p : t->as_app()->parameters()) {
            flatten_conjunction_indexed(p, orig_idx, is_rec_ax, out);
        }
        return;
    }
    out.push_back(FlatAssertion{t, orig_idx, is_rec_ax});
}


bool term_contains_subterm(const Term* root, const Term* needle) {
    if (!root || !needle) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == needle) return true;
        switch (t->kind()) {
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
    return false;
}

size_t term_ast_size(const Term* root, size_t cap = 20) {
    if (!root) return 0;
    size_t sz = 0;
    std::vector<const Term*> stk{root};
    while (!stk.empty() && sz <= cap) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t) continue;
        ++sz;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        }
    }
    return sz;
}


bool term_uses_var_in_match_or_tester(const Term* root, const TermVariable* v) {
    if (!root || !v) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Match: {
                const auto* m = t->as_match();
                if (unwrap_annot(m->data_term()) == v) return true;
                stk.push_back(m->data_term());
                for (const auto& c : m->cases()) stk.push_back(c.body);
                break;
            }
            case TermKind::Application: {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                if ((fn->is_tester() || fn->is_selector()) && app->num_params() == 1 &&
                    unwrap_annot(app->parameters()[0]) == v) {
                    return true;
                }
                // `(= v ctor0)` base-case comparison (common in ite-style `define-fun-rec`)
                if (fn->name() == smtlib::EQUALS && app->num_params() == 2) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    if ((a == v && b->is_application() && b->as_app()->function()->is_constructor()) ||
                        (b == v && a->is_application() && a->as_app()->function()->is_constructor())) {
                        return true;
                    }
                }
                // Integer recursion check: `(- v 1)`, `(+ v 1)`, `(<= v 0)`, `(<= v y)`, `(- v y)`, `(= v 0)`
                if ((fn->name() == smtlib::LEQ || fn->name() == smtlib::LT ||
                     fn->name() == smtlib::GEQ || fn->name() == smtlib::GT ||
                     fn->name() == smtlib::EQUALS || fn->name() == smtlib::MINUS ||
                     fn->name() == smtlib::PLUS) &&
                    app->num_params() == 2) {
                    Term* p0 = unwrap_annot(app->parameters()[0]);
                    Term* p1 = unwrap_annot(app->parameters()[1]);
                    if (p0 == v || p1 == v) {
                        int64_t dummy = 0;
                        if (extract_int_const(p0, dummy) || extract_int_const(p1, dummy)) {
                            return true;
                        }
                        if (v->sort()->real_sort()->is_int_sort() &&
                            p0->sort()->real_sort()->is_int_sort() &&
                            p1->sort()->real_sort()->is_int_sort()) {
                            return true;
                        }
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
                break;
            }
            case TermKind::Annotated:
                stk.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Let:
                for (Term* val : t->as_let()->values()) stk.push_back(val);
                stk.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified:
                stk.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                stk.push_back(t->as_lambda()->subterm());
                break;
            default:
                break;
        }
    }
    return false;
}

Term* mk_conj_vec(Theory& th, std::span<Term* const> items) {
    if (items.empty()) return th.true_term();
    if (items.size() == 1) return items[0];
    return th.mk_and(items);
}

// Peel:
//   - `(not (forall (vs) body))` -> (vs, body)
//   - `(exists (vs) body)` -> (vs, not body)
//   - `(not (=> H1 (=> H2 ... (forall (vs) body))))` -> (vs, (=> (and H1 H2 ...) body)) (when vars not free in H_i)
bool peel_negated_universal(Theory& th, Term* assertion,
                            std::vector<TermVariable*>& out_vars,
                            Term*& out_body) {
    Term* t = unwrap_annot(assertion);
    if (!t) return false;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
        t->as_app()->num_params() == 1) {
        Term* inner = unwrap_annot(t->as_app()->parameters()[0]);
        if (inner && inner->is_quantified() && inner->as_quant()->is_forall()) {
            out_vars.clear();
            Term* cur = inner;
            while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
                for (TermVariable* v : cur->as_quant()->variables()) out_vars.push_back(v);
                cur = unwrap_annot(cur->as_quant()->subformula());
            }
            out_body = cur;
            return !out_vars.empty() && out_body != nullptr;
        }
        if (inner && inner->is_application() &&
            inner->as_app()->function()->name() == smtlib::IMPLIES &&
            inner->as_app()->num_params() == 2) {
            std::vector<Term*> hyps;
            Term* cons = inner;
            while (cons && cons->is_application() &&
                   cons->as_app()->function()->name() == smtlib::IMPLIES &&
                   cons->as_app()->num_params() == 2) {
                hyps.push_back(unwrap_annot(cons->as_app()->parameters()[0]));
                cons = unwrap_annot(cons->as_app()->parameters()[1]);
            }
            if (cons && cons->is_quantified() && cons->as_quant()->is_forall()) {
                out_vars.clear();
                Term* cur = cons;
                while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
                    for (TermVariable* v : cur->as_quant()->variables()) out_vars.push_back(v);
                    cur = unwrap_annot(cur->as_quant()->subformula());
                }
                if (!out_vars.empty() && cur) {
                    Term* h_all = mk_conj_vec(th, hyps);
                    compute_free_vars(h_all);
                    bool clash = false;
                    for (TermVariable* fv : h_all->free_vars()) {
                        if (std::find(out_vars.begin(), out_vars.end(), fv) != out_vars.end()) {
                            clash = true;
                            break;
                        }
                    }
                    if (!clash) {
                        out_body = th.mk_implies(h_all, cur);
                        return true;
                    }
                }
            }
        }
    }
    if (t->is_quantified() && t->as_quant()->is_exists()) {
        out_vars.clear();
        Term* cur = t;
        while (cur && cur->is_quantified() && cur->as_quant()->is_exists()) {
            for (TermVariable* v : cur->as_quant()->variables()) out_vars.push_back(v);
            cur = unwrap_annot(cur->as_quant()->subformula());
        }
        if (!out_vars.empty() && cur) {
            out_body = util_not(th, cur);
            return true;
        }
    }
    return false;
}

Term* make_shifted_bound(Theory& th, Term* b, int64_t delta) {
    int64_t cval = 0;
    if (extract_int_const(b, cval)) {
        if ((delta > 0 && cval <= INT64_MAX - delta) || (delta < 0 && cval >= INT64_MIN - delta)) {
            return th.numeral(cval + delta, th.int_sort());
        }
    }
    if (delta == 0) return b;
    if (delta > 0) return th.term(smtlib::PLUS, std::array<Term*, 2>{b, th.numeral(delta, th.int_sort())});
    return th.term(smtlib::MINUS, std::array<Term*, 2>{b, th.numeral(-delta, th.int_sort())});
}

void extract_bound_from_atom(Theory& th, Term* h, bool negated, std::vector<IntBoundHint>& out) {
    h = unwrap_annot(h);
    if (!h || !h->is_application()) return;
    auto* app = h->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::NOT && app->num_params() == 1) {
        extract_bound_from_atom(th, app->parameters()[0], !negated, out);
        return;
    }
    if (app->num_params() != 2) return;
    Term* a = unwrap_annot(app->parameters()[0]);
    Term* b = unwrap_annot(app->parameters()[1]);
    if (!a || !b || !a->sort()->is_int_sort() || !b->sort()->is_int_sort()) return;

    std::string_view eff = nm;
    if (negated) {
        if (nm == smtlib::GEQ) eff = smtlib::LT;
        else if (nm == smtlib::GT) eff = smtlib::LEQ;
        else if (nm == smtlib::LEQ) eff = smtlib::GT;
        else if (nm == smtlib::LT) eff = smtlib::GEQ;
        else return;
    }

    auto is_ind_cand = [](const Term* t) {
        return t && (t->is_variable() || is_uninterpreted_nullary_const(t));
    };
    auto add_hint = [&](Term* tgt, Term* bound, int64_t delta, bool is_lower) {
        if (!is_ind_cand(tgt)) return;
        if (term_contains_subterm(bound, tgt)) return;
        Term* bt = make_shifted_bound(th, bound, delta);
        out.push_back(IntBoundHint{tgt, bt, is_lower});
    };

    if (eff == smtlib::GEQ) {
        add_hint(a, b, 0, true);
        add_hint(b, a, 0, false);
    } else if (eff == smtlib::GT) {
        add_hint(a, b, +1, true);
        add_hint(b, a, -1, false);
    } else if (eff == smtlib::LEQ) {
        add_hint(a, b, 0, false);
        add_hint(b, a, 0, true);
    } else if (eff == smtlib::LT) {
        add_hint(a, b, -1, false);
        add_hint(b, a, +1, true);
    }
}


} // namespace

void ActivePositionAnalyzer::mark_active(const FunctionSymbol* fn, size_t idx) {
    if (!fn || idx >= 64) return;
    active_mask_[fn] |= (1ULL << idx);
    rec_funs_.insert(fn);
}

bool ActivePositionAnalyzer::is_active(const FunctionSymbol* fn, size_t arg_idx) const noexcept {
    if (!fn || arg_idx >= 64) return false;
    auto it = active_mask_.find(fn);
    if (it == active_mask_.end()) return false;
    return (it->second & (1ULL << arg_idx)) != 0;
}

bool ActivePositionAnalyzer::is_recursive_fun(const FunctionSymbol* fn) const noexcept {
    return fn && rec_funs_.count(fn) != 0;
}

void ActivePositionAnalyzer::analyze_quant_axiom(const Term* ax) {
    if (!ax) return;
    const Term* cur = unwrap_annot(const_cast<Term*>(ax));
    while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
        cur = unwrap_annot(const_cast<Term*>(cur->as_quant()->subformula()));
    }
    if (!cur) return;

    std::vector<const Term*> work{cur};
    std::unordered_set<const Term*> vis;
    while (!work.empty()) {
        const Term* t = unwrap_annot(const_cast<Term*>(work.back()));
        work.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!t->is_application()) continue;
        const auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        if (nm == smtlib::AND) {
            for (Term* p : app->parameters()) work.push_back(p);
            continue;
        }
        if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            work.push_back(app->parameters()[1]);
            continue;
        }
        if (nm == smtlib::EQUALS && app->num_params() == 2) {
            const Term* lhs = unwrap_annot(app->parameters()[0]);
            const Term* rhs = unwrap_annot(app->parameters()[1]);
            auto inspect_eq = [&](const Term* l, const Term* r) {
                if (!l || !l->is_application()) return;
                const auto* lapp = l->as_app();
                const FunctionSymbol* fn = lapp->function();
                if (!fn->is_uninterpreted() || lapp->num_params() == 0) return;
                const bool self_rec = contains_symbol(r, fn);
                for (size_t i = 0; i < lapp->num_params(); ++i) {
                    const Term* arg = unwrap_annot(lapp->parameters()[i]);
                    if (!arg) continue;
                    if (arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        mark_active(fn, i);
                    } else if (arg->is_application() &&
                               (arg->as_app()->function()->name() == smtlib::PLUS ||
                                arg->as_app()->function()->name() == smtlib::MINUS)) {
                        mark_active(fn, i);
                    } else if (arg->is_variable() &&
                               term_uses_var_in_match_or_tester(r, arg->as_var())) {
                        mark_active(fn, i);
                    } else if (self_rec && arg->is_variable() &&
                               term_uses_var_in_match_or_tester(r, arg->as_var())) {
                        mark_active(fn, i);
                    }
                }
            };
            inspect_eq(lhs, rhs);
            inspect_eq(rhs, lhs);
        } else if (app->function()->is_uninterpreted() && app->num_params() > 0) {
            const FunctionSymbol* fn = app->function();
            for (size_t i = 0; i < app->num_params(); ++i) {
                const Term* arg = unwrap_annot(app->parameters()[i]);
                if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                    mark_active(fn, i);
                }
            }
        }
    }
}

void ActivePositionAnalyzer::analyze(std::span<const RecFunDef> rec_defs,
                                     std::span<Term* const> axioms) {
    active_mask_.clear();
    rec_funs_.clear();

    for (const RecFunDef& def : rec_defs) {
        if (!def.fn || !def.body) continue;
        rec_funs_.insert(def.fn);
        for (size_t i = 0; i < def.params.size(); ++i) {
            if (term_uses_var_in_match_or_tester(def.body, def.params[i])) {
                mark_active(def.fn, i);
            }
        }
    }
    for (Term* ax : axioms) {
        analyze_quant_axiom(ax);
    }
}

namespace {

bool dt_sort_reaches(const Sort* cur, const Sort* target,
                     std::unordered_set<const Sort*>& visited,
                     uint32_t depth) {
    if (!cur || !target) return false;
    const Sort* rc = cur->real_sort();
    if (rc->equals_sort(target)) return true;
    if (depth >= 4 || !rc->is_datatype_sort()) return false;
    if (!visited.insert(rc).second) return false;
    const SortSymbol* sym = rc->symbol();
    for (const auto& c : sym->dt_constructors()) {
        for (Sort* sel_s : c.selector_sorts) {
            Sort* inst = (sym->num_params() > 0)
                             ? sel_s->map_sort(rc->args())->real_sort()
                             : sel_s->real_sort();
            if (dt_sort_reaches(inst, target, visited, depth + 1)) return true;
        }
    }
    return false;
}

} // namespace

bool GoalExtractor::is_inductive_adt_sort(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort()) return false;
    const SortSymbol* sym = rs->symbol();
    const auto& ctors = sym->dt_constructors();
    if (ctors.empty() || ctors.size() > 16) return false;
    bool has_direct_rec = false;
    bool has_mutual_rec = false;
    bool has_base = false;
    for (const auto& c : ctors) {
        bool ctor_rec = false;
        for (Sort* sel_s : c.selector_sorts) {
            Sort* inst = (sym->num_params() > 0)
                             ? sel_s->map_sort(rs->args())->real_sort()
                             : sel_s->real_sort();
            if (inst->equals_sort(rs)) {
                ctor_rec = true;
                has_direct_rec = true;
            } else if (inst->is_datatype_sort()) {
                std::unordered_set<const Sort*> vis;
                if (dt_sort_reaches(inst, rs, vis, 0)) {
                    ctor_rec = true;
                    has_mutual_rec = true;
                }
            }
        }
        if (!ctor_rec) has_base = true;
    }
    if (has_direct_rec && has_base) return true;
    return has_mutual_rec;
}

bool GoalExtractor::is_wrapper_adt_sort(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort() || is_inductive_adt_sort(rs)) return false;
    const SortSymbol* sym = rs->symbol();
    const auto& ctors = sym->dt_constructors();
    if (ctors.empty() || ctors.size() > 4) return false;
    for (const auto& c : ctors) {
        for (Sort* sel_s : c.selector_sorts) {
            Sort* inst = (sym->num_params() > 0)
                             ? sel_s->map_sort(rs->args())->real_sort()
                             : sel_s->real_sort();
            if (is_inductive_adt_sort(inst) || inst->is_int_sort()) {
                return true;
            }
        }
    }
    return false;
}

void GoalExtractor::extract_int_bounds(Theory& th,
                                       std::span<Term* const> hyps,
                                       std::vector<IntBoundHint>& out) {
    for (Term* raw : hyps) {
        extract_bound_from_atom(th, raw, /*negated=*/false, out);
    }
}

void GoalExtractor::extract_int_bounds_from_disj(Theory& th,
                                                 Term* body,
                                                 std::vector<IntBoundHint>& out) {
    body = unwrap_annot(body);
    if (!body || !body->is_application()) return;
    auto* app = body->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::IMPLIES && app->num_params() == 2) {
        std::vector<Term*> hyps;
        flatten_conjunction(app->parameters()[0], hyps);
        extract_int_bounds(th, hyps, out);
        extract_int_bounds_from_disj(th, app->parameters()[1], out);
    } else if (nm == smtlib::OR) {
        for (Term* p : app->parameters()) {
            extract_bound_from_atom(th, p, /*negated=*/true, out);
        }
    }
}

std::vector<GoalProblem> GoalExtractor::extract(Theory& th,
                                                std::span<Term* const> assertions,
                                                std::span<Term* const> rec_fun_axioms) {
    std::vector<GoalProblem> results;
    if (assertions.empty()) return results;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> rec_ax_set;
    for (Term* ra : rec_fun_axioms) {
        if (!ra) continue;
        rec_ax_set.insert(ra);
        rec_ax_set.insert(unwrap_annot(ra));
    }

    // Expand non-recursive `define-fun` & `let` and flatten top-level conjunctions,
    // strictly tracking each flattened assertion's 0-based originating index in `assertions`.
    std::vector<FlatAssertion> flat_assertions;
    flat_assertions.reserve(assertions.size());
    for (size_t idx = 0; idx < assertions.size(); ++idx) {
        Term* a = assertions[idx];
        if (!a) continue;
        const bool is_rec = rec_ax_set.count(a) != 0 || rec_ax_set.count(unwrap_annot(a)) != 0;
        Term* expanded = expand_definitions(th, formula_unlet(strip_annotations(a)));
        flatten_conjunction_indexed(expanded ? expanded : a, static_cast<uint32_t>(idx), is_rec, flat_assertions);
    }

    // 1. Explicit negated universal conjectures: `(not (forall ...))`, `(exists ...)`, `(not (=> H (forall ...)))`.
    for (size_t i = 0; i < flat_assertions.size(); ++i) {
        std::vector<TermVariable*> qvars;
        Term* qbody = nullptr;
        if (peel_negated_universal(th, flat_assertions[i].term, qvars, qbody)) {
            GoalProblem gp;
            gp.from_explicit_quant = true;
            gp.universal_vars = std::move(qvars);
            gp.conjecture_body = qbody;
            gp.orig_negated_assertions.push_back(flat_assertions[i].term);
            gp.orig_negated_indices.push_back(flat_assertions[i].orig_idx);
            for (size_t j = 0; j < flat_assertions.size(); ++j) {
                if (j != i) {
                    gp.axioms.push_back(flat_assertions[j].term);
                    gp.axiom_indices.push_back(flat_assertions[j].orig_idx);
                }
            }
            extract_int_bounds_from_disj(th, qbody, gp.int_bounds);
            results.push_back(std::move(gp));
        }
    }

    // 2. Partition remaining assertions into quantified/base axioms vs Skolemized ground goals.
    std::vector<FlatAssertion> quant_axioms;
    std::vector<FlatAssertion> ground_assertions;
    for (const FlatAssertion& fa : flat_assertions) {
        if (fa.is_rec_ax || rec_ax_set.count(fa.term) || term_contains_quantifier(fa.term)) {
            quant_axioms.push_back(fa);
        } else {
            ground_assertions.push_back(fa);
        }
    }
    if (ground_assertions.empty()) {
        return results;
    }

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> axiom_consts;
    for (const FlatAssertion& qa : quant_axioms) {
        collect_nullary_consts(qa.term, axiom_consts);
    }

    std::vector<FlatAssertion> bg_ground_axioms;
    std::vector<FlatAssertion> candidate_goal_asserts;
    std::vector<std::vector<Term*>> assert_fresh_sks;

    for (const FlatAssertion& ga : ground_assertions) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> gconsts;
        collect_nullary_consts(ga.term, gconsts);
        std::vector<Term*> fresh_sks;
        for (Term* c : gconsts) {
            if (!axiom_consts.count(c)) fresh_sks.push_back(c);
        }
        if (fresh_sks.empty()) {
            bg_ground_axioms.push_back(ga);
        } else {
            candidate_goal_asserts.push_back(ga);
            assert_fresh_sks.push_back(std::move(fresh_sks));
        }
    }

    if (candidate_goal_asserts.empty()) {
        return results;
    }

    // Connected-component partitioning over `candidate_goal_asserts` by shared fresh Skolems!
    const size_t ncand = candidate_goal_asserts.size();
    std::vector<uint32_t> parent(ncand);
    std::iota(parent.begin(), parent.end(), 0u);
    auto uf_find = [&](uint32_t x) {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    };
    auto uf_unite = [&](uint32_t a, uint32_t b) {
        a = uf_find(a);
        b = uf_find(b);
        if (a != b) parent[b] = a;
    };

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> sk_owner;
    for (size_t i = 0; i < ncand; ++i) {
        for (Term* sk : assert_fresh_sks[i]) {
            auto it = sk_owner.find(sk);
            if (it == sk_owner.end()) sk_owner[sk] = static_cast<uint32_t>(i);
            else uf_unite(it->second, static_cast<uint32_t>(i));
        }
    }

    std::unordered_map<uint32_t, std::vector<size_t>> comps;
    for (size_t i = 0; i < ncand; ++i) {
        comps[uf_find(static_cast<uint32_t>(i))].push_back(i);
    }

    std::vector<std::vector<size_t>> ordered_comps;
    for (auto& [_, idxs] : comps) {
        ordered_comps.push_back(std::move(idxs));
    }
    auto comp_has_neg = [&](const std::vector<size_t>& idxs) {
        for (size_t idx : idxs) {
            Term* s = unwrap_annot(candidate_goal_asserts[idx].term);
            if (s->is_application() && s->as_app()->function()->name() == smtlib::NOT &&
                s->as_app()->num_params() == 1) {
                return true;
            }
        }
        return false;
    };
    std::stable_sort(ordered_comps.begin(), ordered_comps.end(),
                     [&](const auto& a, const auto& b) {
                         bool na = comp_has_neg(a);
                         bool nb = comp_has_neg(b);
                         if (na != nb) return na > nb;
                         return a.size() < b.size();
                     });

    const size_t max_comps = std::min<size_t>(ordered_comps.size(), 4);
    for (size_t ci = 0; ci < max_comps; ++ci) {
        const auto& idxs = ordered_comps[ci];
        std::vector<uint8_t> in_comp(ncand, 0);
        for (size_t idx : idxs) in_comp[idx] = 1;

        GoalProblem gp;
        gp.from_explicit_quant = false;
        for (const FlatAssertion& qa : quant_axioms) {
            gp.axioms.push_back(qa.term);
            gp.axiom_indices.push_back(qa.orig_idx);
        }
        for (const FlatAssertion& bga : bg_ground_axioms) {
            gp.axioms.push_back(bga.term);
            gp.axiom_indices.push_back(bga.orig_idx);
        }

        std::unordered_set<Term*, TermPtrHash, TermPtrEq> comp_sks_set;
        std::vector<Term*> neg_goals;
        std::vector<Term*> pos_hyps;

        for (size_t i = 0; i < ncand; ++i) {
            const FlatAssertion& ga = candidate_goal_asserts[i];
            if (!in_comp[i]) {
                gp.axioms.push_back(ga.term);
                gp.axiom_indices.push_back(ga.orig_idx);
                continue;
            }
            gp.orig_negated_assertions.push_back(ga.term);
            gp.orig_negated_indices.push_back(ga.orig_idx);
            for (Term* sk : assert_fresh_sks[i]) {
                if (comp_sks_set.insert(sk).second) gp.skolem_consts.push_back(sk);
            }
            Term* s = unwrap_annot(ga.term);
            if (s->is_application() && s->as_app()->function()->name() == smtlib::NOT &&
                s->as_app()->num_params() == 1) {
                neg_goals.push_back(s->as_app()->parameters()[0]);
            } else {
                pos_hyps.push_back(s);
            }
        }

        extract_int_bounds(th, pos_hyps, gp.int_bounds);

        if (neg_goals.size() == 1 && !pos_hyps.empty()) {
            gp.conjecture_body = th.mk_implies(mk_conj_vec(th, pos_hyps), neg_goals[0]);
            extract_int_bounds_from_disj(th, neg_goals[0], gp.int_bounds);
        } else if (neg_goals.size() == 1 && pos_hyps.empty()) {
            gp.conjecture_body = neg_goals[0];
            extract_int_bounds_from_disj(th, neg_goals[0], gp.int_bounds);
        } else {
            gp.conjecture_body = util_not(th, mk_conj_vec(th, gp.orig_negated_assertions));
        }

        results.push_back(std::move(gp));
    }

    return results;
}

std::vector<InductionTarget> ActivePositionAnalyzer::rank_targets(const GoalProblem& problem,
                                                                  bool allow_adt,
                                                                  bool allow_int,
                                                                  bool allow_subterms) const {
    std::unordered_map<Term*, InductionTarget, TermPtrHash, TermPtrEq> cand_map;

    auto register_candidate = [&](Term* t, bool is_var, bool is_subterm) {
        if (!t) return;
        Sort* rs = t->sort()->real_sort();
        const bool is_adt = allow_adt && GoalExtractor::is_inductive_adt_sort(rs);
        const bool is_wrapper = allow_adt && !is_adt && !is_subterm &&
                                GoalExtractor::is_wrapper_adt_sort(rs);
        const bool is_int = allow_int && rs->is_int_sort();
        if (!is_adt && !is_wrapper && !is_int) return;
        auto& entry = cand_map[t];
        if (!entry.term) {
            entry.term = t;
            entry.sort = rs;
            entry.is_var = is_var;
            entry.is_subterm = is_subterm;
            entry.score = is_subterm ? (is_adt ? 12 : 5)
                                     : (is_adt ? 20 : (is_int ? 10 : 6));
        }
    };

    for (TermVariable* v : problem.universal_vars) {
        register_candidate(v, true, false);
    }
    for (Term* sk : problem.skolem_consts) {
        register_candidate(sk, false, false);
    }
    if (!problem.conjecture_body) return {};

    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> subterm_occ;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> active_subterms;

    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{problem.conjecture_body};
    while (!stk.empty()) {
        const Term* cur = stk.back();
        stk.pop_back();
        if (!cur || !vis.insert(cur).second) continue;
        switch (cur->kind()) {
            case TermKind::Application: {
                const auto* app = cur->as_app();
                const FunctionSymbol* fn = app->function();
                for (size_t i = 0; i < app->num_params(); ++i) {
                    Term* arg = unwrap_annot(app->parameters()[i]);
                    if (auto it = cand_map.find(arg); it != cand_map.end()) {
                        it->second.score += 3;
                        if (is_active(fn, i)) {
                            it->second.is_active_pos = true;
                            it->second.score += 50;
                        } else if (is_recursive_fun(fn)) {
                            it->second.score += 10;
                        }
                    } else if (allow_subterms && arg && arg->is_application() &&
                               arg->as_app()->num_params() > 0 &&
                               !arg->as_app()->function()->is_constructor()) {
                        compute_free_vars(arg);
                        if (is_closed(arg) && term_ast_size(arg, 12) <= 10) {
                            ++subterm_occ[arg];
                            if (is_active(fn, i)) {
                                active_subterms.insert(arg);
                            }
                        }
                    }
                    stk.push_back(arg);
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
            case TermKind::Quantified:
                stk.push_back(cur->as_quant()->subformula());
                break;
            case TermKind::Lambda:
                stk.push_back(cur->as_lambda()->subterm());
                break;
            case TermKind::Match: {
                const auto* m = cur->as_match();
                Term* dt = unwrap_annot(m->data_term());
                if (auto it = cand_map.find(dt); it != cand_map.end()) {
                    it->second.is_active_pos = true;
                    it->second.score += 60;
                }
                stk.push_back(dt);
                for (const auto& c : m->cases()) stk.push_back(c.body);
                break;
            }
            default:
                break;
        }
    }

    if (allow_subterms) {
        size_t added_sub = 0;
        for (Term* st : active_subterms) {
            if (added_sub >= 3) break;
            if (subterm_occ[st] >= 1 && !cand_map.count(st)) {
                register_candidate(st, false, true);
                if (auto it = cand_map.find(st); it != cand_map.end()) {
                    it->second.is_active_pos = true;
                    it->second.score += (subterm_occ[st] >= 2) ? 35 : 15;
                    ++added_sub;
                }
            }
        }
    }

    if (cand_map.empty()) return {};

    for (const auto& bh : problem.int_bounds) {
        if (auto it = cand_map.find(bh.target); it != cand_map.end()) {
            it->second.score += 25;
        }
    }

    std::vector<InductionTarget> ranked;
    ranked.reserve(cand_map.size());
    for (auto& [_, entry] : cand_map) {
        ranked.push_back(entry);
    }
    std::stable_sort(ranked.begin(), ranked.end(), [](const InductionTarget& a, const InductionTarget& b) {
        if (a.is_subterm != b.is_subterm) return !a.is_subterm && b.is_subterm;
        if (a.is_active_pos != b.is_active_pos) return a.is_active_pos > b.is_active_pos;
        if (a.score != b.score) return a.score > b.score;
        return a.term->id() < b.term->id();
    });
    return ranked;
}


} // namespace helix::induct
