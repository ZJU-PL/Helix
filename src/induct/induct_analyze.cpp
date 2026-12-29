#include "induct/induct_analyze.hpp"

#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <numeric>

namespace helix::induct {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

std::string_view tester_ctor_name_local(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_tester()) return {};
    if (!fn->indices().empty()) return fn->indices()[0];
    std::string_view nm = fn->name();
    if (nm.size() > 3 && nm.substr(0, 3) == "is-") return nm.substr(3);
    return {};
}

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

bool extract_int_const(const Term* t, int64_t& val) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (t->is_constant() && t->as_const()->is_numeral()) {
        const BigInt bi = t->as_const()->as_bigint();
        if (bi.fits_i64()) {
            val = bi.to_i64();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1) {
            int64_t inner = 0;
            if (extract_int_const(app->parameters()[0], inner) && inner != INT64_MIN) {
                val = -inner;
                return true;
            }
        }
    }
    return false;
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

// ============================================================================
// GroundQuickChecker
// ============================================================================
bool GroundQuickChecker::QcVal::operator==(const QcVal& o) const noexcept {
    if (kind != o.kind) return false;
    switch (kind) {
        case Kind::Bool: return bval == o.bval;
        case Kind::Int: return ival == o.ival;
        case Kind::Uninterp:
            return uval == o.uval && (sort == o.sort || (sort && o.sort && sort->equals_sort(o.sort)));
        case Kind::Ctor:
            return ctor == o.ctor && args == o.args;
    }
    return false;
}

namespace {

size_t hash_qc_val(const GroundQuickChecker::QcVal& v) noexcept {
    size_t h = static_cast<size_t>(v.kind) * 1469598103934665603ULL;
    switch (v.kind) {
        case GroundQuickChecker::QcVal::Kind::Bool:
            h ^= (v.bval ? 0x9e3779b97f4a7c15ULL : 0x517cc1b727220a95ULL);
            break;
        case GroundQuickChecker::QcVal::Kind::Int:
            h ^= std::hash<int64_t>{}(v.ival) + 0x9e3779b97f4a7c15ULL;
            break;
        case GroundQuickChecker::QcVal::Kind::Uninterp:
            h ^= (static_cast<size_t>(v.uval) * 0x9e3779b97f4a7c15ULL) ^
                 (v.sort ? static_cast<size_t>(v.sort->real_sort()->id()) : 0ULL);
            break;
        case GroundQuickChecker::QcVal::Kind::Ctor:
            h ^= std::hash<const void*>{}(v.ctor);
            for (const auto& a : v.args) {
                h ^= hash_qc_val(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            break;
    }
    return h;
}

bool is_valid_qc_pattern(Term* pat,
                         const std::unordered_set<TermVariable*>& qset,
                         std::unordered_set<TermVariable*>& bound_out,
                         int& specificity_out) {
    pat = unwrap_annot(pat);
    if (!pat) return false;
    if (pat->is_variable()) {
        TermVariable* tv = pat->as_var();
        if (!qset.count(tv)) return false;
        bound_out.insert(tv);
        return true;
    }
    int64_t cval = 0;
    if (extract_int_const(pat, cval)) {
        specificity_out += 20;
        return true;
    }
    if (pat->is_application()) {
        auto* app = pat->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_constructor()) {
            specificity_out += 12;
            for (Term* p : app->parameters()) {
                if (!is_valid_qc_pattern(p, qset, bound_out, specificity_out)) return false;
            }
            return true;
        }
        // `(+ v c)` or `(+ c v)` or `(- v c)` with small constant c.
        if ((fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS) && app->num_params() == 2) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            int64_t k = 0;
            if (a->is_variable() && qset.count(a->as_var()) && extract_int_const(b, k) && k >= -16 && k <= 16) {
                bound_out.insert(a->as_var());
                specificity_out += 10;
                return true;
            }
            if (fn->name() == smtlib::PLUS && b->is_variable() && qset.count(b->as_var()) &&
                extract_int_const(a, k) && k >= -16 && k <= 16) {
                bound_out.insert(b->as_var());
                specificity_out += 10;
                return true;
            }
        }
    }
    return false;
}

bool rhs_looks_like_defining_body(const Term* rhs, const FunctionSymbol* fn) {
    if (!rhs) return false;
    rhs = unwrap_annot(const_cast<Term*>(rhs));
    if (rhs->is_match() || rhs->is_constant() || rhs->is_variable()) return true;
    if (rhs->is_application()) {
        const auto* app = rhs->as_app();
        if (app->function() == fn) return false; // Avoid `f(x, y) = f(y, x)` commutativity loops!
        return true;
    }
    return false;
}

} // namespace

size_t GroundQuickChecker::MemoKeyHash::operator()(const MemoKey& k) const noexcept {
    size_t h = std::hash<const void*>{}(k.fn);
    for (const auto& a : k.args) {
        h ^= hash_qc_val(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

GroundQuickChecker::GroundQuickChecker(Theory& th,
                                       std::span<const RecFunDef> rec_defs,
                                       std::span<Term* const> axioms)
    : th_(th) {
    for (const RecFunDef& def : rec_defs) {
        if (!def.fn || !def.body) continue;
        rec_def_funs_.insert(def.fn);
        QcRule r;
        r.arg_pats.assign(def.params.begin(), def.params.end());
        r.rhs = formula_unlet(strip_annotations(def.body));
        r.pat_vars.insert(def.params.begin(), def.params.end());
        r.specificity = 100;
        rules_[def.fn].push_back(std::move(r));
    }
    for (Term* ax : axioms) {
        add_rules_from_axiom(ax);
    }
    for (auto& [_, rlist] : rules_) {
        std::stable_sort(rlist.begin(), rlist.end(), [](const QcRule& a, const QcRule& b) {
            return a.specificity > b.specificity;
        });
    }
}

void GroundQuickChecker::add_rules_from_axiom(Term* ax) {
    if (!ax) return;
    Term* cur = unwrap_annot(formula_unlet(strip_annotations(ax)));
    if (!cur) return;

    std::unordered_set<TermVariable*> qset;
    while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
        for (TermVariable* v : cur->as_quant()->variables()) qset.insert(v);
        cur = unwrap_annot(cur->as_quant()->subformula());
    }
    if (!cur || !cur->is_application()) return;

    Term* guard = nullptr;
    if (cur->as_app()->function()->name() == smtlib::IMPLIES && cur->as_app()->num_params() == 2) {
        guard = unwrap_annot(cur->as_app()->parameters()[0]);
        if (term_contains_quantifier(guard)) return;
        cur = unwrap_annot(cur->as_app()->parameters()[1]);
        if (!cur || !cur->is_application()) return;
    }

    auto try_register = [&](Term* lhs, Term* rhs) {
        lhs = unwrap_annot(lhs);
        rhs = unwrap_annot(rhs);
        if (!lhs || !rhs || !lhs->is_application()) return;
        if (term_contains_quantifier(rhs)) return;
        auto* lapp = lhs->as_app();
        FunctionSymbol* fn = lapp->function();
        if (!fn->is_uninterpreted() || fn->is_constructor() || fn->is_selector() ||
            fn->is_tester() || fn->is_defined()) {
            return;
        }
        if (rec_def_funs_.count(fn)) return; // Already has exact `define-fun-rec` body!
        if (lapp->num_params() == 0 || lapp->num_params() > 6) return;

        std::unordered_set<TermVariable*> bound_vars;
        int spec = 0;
        std::vector<Term*> pats;
        pats.reserve(lapp->num_params());
        for (Term* p : lapp->parameters()) {
            if (!is_valid_qc_pattern(p, qset, bound_vars, spec)) return;
            pats.push_back(unwrap_annot(p));
        }

        // Reject all-variable rules whose RHS does not look like a definition (e.g. `f(x,y) = f(y,x)`).
        if (spec == 0) {
            if (!rhs_looks_like_defining_body(rhs, fn)) return;
            if (guard) spec = 6;
            else spec = 3;
        } else if (guard) {
            spec += 1;
        }

        // Every free variable of `rhs` and `guard` must be bound by `lhs`.
        compute_free_vars(rhs);
        for (TermVariable* fv : rhs->free_vars()) {
            if (!bound_vars.count(fv)) return;
        }
        if (guard) {
            compute_free_vars(guard);
            for (TermVariable* fv : guard->free_vars()) {
                if (!bound_vars.count(fv)) return;
            }
        }

        QcRule r;
        r.arg_pats = std::move(pats);
        r.guard = guard;
        r.rhs = rhs;
        r.pat_vars = std::move(bound_vars);
        r.specificity = spec;
        rules_[fn].push_back(std::move(r));
    };

    auto* app = cur->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::AND) {
        for (Term* p : app->parameters()) {
            Term* sp = unwrap_annot(p);
            if (!sp || !sp->is_application()) continue;
            if (sp->as_app()->function()->name() == smtlib::EQUALS && sp->as_app()->num_params() == 2) {
                try_register(sp->as_app()->parameters()[0], sp->as_app()->parameters()[1]);
                try_register(sp->as_app()->parameters()[1], sp->as_app()->parameters()[0]);
            }
        }
    } else if (nm == smtlib::EQUALS && app->num_params() == 2) {
        try_register(app->parameters()[0], app->parameters()[1]);
        try_register(app->parameters()[1], app->parameters()[0]);
    } else if (nm == smtlib::NOT && app->num_params() == 1) {
        try_register(app->parameters()[0], th_.false_term());
    } else if (app->function()->is_uninterpreted() && app->sort()->is_bool_sort()) {
        try_register(cur, th_.true_term());
    }
}

bool GroundQuickChecker::match_pattern(Term* pat, const QcVal& val,
                                       const std::unordered_set<TermVariable*>& pat_vars,
                                       std::unordered_map<const TermVariable*, QcVal>& env) const {
    pat = unwrap_annot(pat);
    if (!pat) return false;
    if (pat->is_variable()) {
        TermVariable* tv = pat->as_var();
        if (!pat_vars.count(tv)) return false;
        auto it = env.find(tv);
        if (it != env.end()) return it->second == val;
        env.emplace(tv, val);
        return true;
    }
    int64_t cval = 0;
    if (extract_int_const(pat, cval)) {
        return val.kind == QcVal::Kind::Int && val.ival == cval;
    }
    if (pat->is_application()) {
        auto* app = pat->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_constructor()) {
            if (val.kind != QcVal::Kind::Ctor || val.ctor != fn ||
                val.args.size() != app->num_params()) {
                return false;
            }
            for (size_t i = 0; i < app->num_params(); ++i) {
                if (!match_pattern(app->parameters()[i], val.args[i], pat_vars, env)) return false;
            }
            return true;
        }
        if ((fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS) && app->num_params() == 2 &&
            val.kind == QcVal::Kind::Int) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            int64_t k = 0;
            TermVariable* tv = nullptr;
            int64_t target_v = 0;
            if (a->is_variable() && extract_int_const(b, k)) {
                tv = a->as_var();
                __int128 tmp = (fn->name() == smtlib::PLUS)
                                   ? (static_cast<__int128>(val.ival) - static_cast<__int128>(k))
                                   : (static_cast<__int128>(val.ival) + static_cast<__int128>(k));
                if (tmp < INT64_MIN || tmp > INT64_MAX) return false;
                target_v = static_cast<int64_t>(tmp);
            } else if (fn->name() == smtlib::PLUS && b->is_variable() && extract_int_const(a, k)) {
                tv = b->as_var();
                __int128 tmp = static_cast<__int128>(val.ival) - static_cast<__int128>(k);
                if (tmp < INT64_MIN || tmp > INT64_MAX) return false;
                target_v = static_cast<int64_t>(tmp);
            }
            if (tv && pat_vars.count(tv)) {
                QcVal iv;
                iv.kind = QcVal::Kind::Int;
                iv.ival = target_v;
                iv.sort = th_.int_sort();
                auto it = env.find(tv);
                if (it != env.end()) return it->second == iv;
                env.emplace(tv, std::move(iv));
                return true;
            }
        }
    }
    return false;
}

std::optional<GroundQuickChecker::QcVal> GroundQuickChecker::eval_term(
    Term* t,
    std::unordered_map<const TermVariable*, QcVal>& env,
    int& fuel,
    int depth) {
    if (!t || fuel <= 0 || depth > 28) return std::nullopt;
    --fuel;
    t = unwrap_annot(t);
    if (!t) return std::nullopt;

    auto mk_bool = [&](bool b) {
        QcVal v;
        v.kind = QcVal::Kind::Bool;
        v.bval = b;
        v.sort = th_.bool_sort();
        return v;
    };
    auto mk_int = [&](int64_t x) {
        QcVal v;
        v.kind = QcVal::Kind::Int;
        v.ival = x;
        v.sort = th_.int_sort();
        return v;
    };

    switch (t->kind()) {
        case TermKind::Constant: {
            int64_t cv = 0;
            if (extract_int_const(t, cv)) return mk_int(cv);
            return std::nullopt;
        }
        case TermKind::Variable: {
            auto it = env.find(t->as_var());
            if (it != env.end()) return it->second;
            return std::nullopt;
        }
        case TermKind::Annotated:
            return eval_term(t->as_annot()->subterm(), env, fuel, depth);
        case TermKind::Let: {
            const auto* lt = t->as_let();
            std::vector<QcVal> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                auto ev = eval_term(v, env, fuel, depth);
                if (!ev) return std::nullopt;
                vals.push_back(std::move(*ev));
            }
            std::vector<std::pair<const TermVariable*, std::optional<QcVal>>> saved;
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                const TermVariable* tv = lt->variables()[i];
                auto it = env.find(tv);
                if (it != env.end()) saved.emplace_back(tv, it->second);
                else saved.emplace_back(tv, std::nullopt);
                env[tv] = vals[i];
            }
            auto res = eval_term(lt->subterm(), env, fuel, depth);
            for (auto& [tv, old] : saved) {
                if (old) env[tv] = std::move(*old);
                else env.erase(tv);
            }
            return res;
        }
        case TermKind::Match: {
            const auto* m = t->as_match();
            auto dv = eval_term(m->data_term(), env, fuel, depth);
            if (!dv || dv->kind != QcVal::Kind::Ctor) return std::nullopt;
            for (const auto& mc : m->cases()) {
                if (mc.constructor == dv->ctor && mc.vars.size() == dv->args.size()) {
                    std::vector<std::pair<const TermVariable*, std::optional<QcVal>>> saved;
                    for (size_t i = 0; i < mc.vars.size(); ++i) {
                        const TermVariable* tv = mc.vars[i];
                        auto it = env.find(tv);
                        if (it != env.end()) saved.emplace_back(tv, it->second);
                        else saved.emplace_back(tv, std::nullopt);
                        env[tv] = dv->args[i];
                    }
                    auto res = eval_term(mc.body, env, fuel, depth);
                    for (auto& [tv, old] : saved) {
                        if (old) env[tv] = std::move(*old);
                        else env.erase(tv);
                    }
                    return res;
                }
                if (mc.constructor == nullptr) {
                    if (mc.vars.size() == 1) {
                        const TermVariable* tv = mc.vars[0];
                        auto it = env.find(tv);
                        std::optional<QcVal> old = (it != env.end()) ? std::optional<QcVal>(it->second) : std::nullopt;
                        env[tv] = *dv;
                        auto res = eval_term(mc.body, env, fuel, depth);
                        if (old) env[tv] = std::move(*old);
                        else env.erase(tv);
                        return res;
                    }
                    if (mc.vars.empty()) return eval_term(mc.body, env, fuel, depth);
                }
            }
            return std::nullopt;
        }
        case TermKind::Quantified:
        case TermKind::Lambda:
            return std::nullopt;
        case TermKind::Application: {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            const std::string_view nm = fn->name();

            if (t == th_.true_term() || nm == smtlib::TRUE_SYM) return mk_bool(true);
            if (t == th_.false_term() || nm == smtlib::FALSE_SYM) return mk_bool(false);

            if (nm == smtlib::NOT && app->num_params() == 1) {
                auto a = eval_term(app->parameters()[0], env, fuel, depth);
                if (!a || a->kind != QcVal::Kind::Bool) return std::nullopt;
                return mk_bool(!a->bval);
            }
            if (nm == smtlib::AND) {
                bool saw_unk = false;
                for (Term* p : app->parameters()) {
                    auto a = eval_term(p, env, fuel, depth);
                    if (!a || a->kind != QcVal::Kind::Bool) { saw_unk = true; continue; }
                    if (!a->bval) return mk_bool(false);
                }
                return saw_unk ? std::nullopt : std::optional<QcVal>(mk_bool(true));
            }
            if (nm == smtlib::OR) {
                bool saw_unk = false;
                for (Term* p : app->parameters()) {
                    auto a = eval_term(p, env, fuel, depth);
                    if (!a || a->kind != QcVal::Kind::Bool) { saw_unk = true; continue; }
                    if (a->bval) return mk_bool(true);
                }
                return saw_unk ? std::nullopt : std::optional<QcVal>(mk_bool(false));
            }
            if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                auto a = eval_term(app->parameters()[0], env, fuel, depth);
                if (a && a->kind == QcVal::Kind::Bool && !a->bval) return mk_bool(true);
                auto b = eval_term(app->parameters()[1], env, fuel, depth);
                if (b && b->kind == QcVal::Kind::Bool && b->bval) return mk_bool(true);
                if (a && b && a->kind == QcVal::Kind::Bool && b->kind == QcVal::Kind::Bool) {
                    return mk_bool(!a->bval || b->bval);
                }
                return std::nullopt;
            }
            if (nm == smtlib::XOR && app->num_params() == 2) {
                auto a = eval_term(app->parameters()[0], env, fuel, depth);
                auto b = eval_term(app->parameters()[1], env, fuel, depth);
                if (!a || !b || a->kind != QcVal::Kind::Bool || b->kind != QcVal::Kind::Bool) return std::nullopt;
                return mk_bool(a->bval != b->bval);
            }
            if (nm == smtlib::ITE && app->num_params() == 3) {
                auto c = eval_term(app->parameters()[0], env, fuel, depth);
                if (!c || c->kind != QcVal::Kind::Bool) return std::nullopt;
                return eval_term(c->bval ? app->parameters()[1] : app->parameters()[2], env, fuel, depth);
            }
            if (nm == smtlib::EQUALS && app->num_params() >= 2) {
                auto first = eval_term(app->parameters()[0], env, fuel, depth);
                if (!first) return std::nullopt;
                for (size_t i = 1; i < app->num_params(); ++i) {
                    auto nxt = eval_term(app->parameters()[i], env, fuel, depth);
                    if (!nxt) return std::nullopt;
                    if (!(*first == *nxt)) return mk_bool(false);
                }
                return mk_bool(true);
            }
            if (nm == smtlib::DISTINCT && app->num_params() >= 2) {
                std::vector<QcVal> vals;
                vals.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    auto ev = eval_term(p, env, fuel, depth);
                    if (!ev) return std::nullopt;
                    for (const auto& prev : vals) {
                        if (prev == *ev) return mk_bool(false);
                    }
                    vals.push_back(std::move(*ev));
                }
                return mk_bool(true);
            }

            // Integer arithmetic
            if (nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL ||
                nm == smtlib::DIV || nm == smtlib::MOD || nm == smtlib::ABS ||
                nm == smtlib::LT || nm == smtlib::LEQ || nm == smtlib::GT || nm == smtlib::GEQ) {
                std::vector<int64_t> ivs;
                ivs.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    auto ev = eval_term(p, env, fuel, depth);
                    if (!ev || ev->kind != QcVal::Kind::Int) return std::nullopt;
                    ivs.push_back(ev->ival);
                }
                if (nm == smtlib::PLUS) {
                    __int128 acc = 0;
                    for (int64_t x : ivs) acc += x;
                    if (acc < INT64_MIN || acc > INT64_MAX) return std::nullopt;
                    return mk_int(static_cast<int64_t>(acc));
                }
                if (nm == smtlib::MINUS) {
                    if (ivs.size() == 1) {
                        if (ivs[0] == INT64_MIN) return std::nullopt;
                        return mk_int(-ivs[0]);
                    }
                    __int128 acc = ivs[0];
                    for (size_t i = 1; i < ivs.size(); ++i) acc -= ivs[i];
                    if (acc < INT64_MIN || acc > INT64_MAX) return std::nullopt;
                    return mk_int(static_cast<int64_t>(acc));
                }
                if (nm == smtlib::MUL) {
                    __int128 acc = 1;
                    for (int64_t x : ivs) {
                        acc *= x;
                        if (acc < INT64_MIN || acc > INT64_MAX) return std::nullopt;
                    }
                    return mk_int(static_cast<int64_t>(acc));
                }
                if (nm == smtlib::ABS && ivs.size() == 1) {
                    if (ivs[0] == INT64_MIN) return std::nullopt;
                    return mk_int(ivs[0] < 0 ? -ivs[0] : ivs[0]);
                }
                if ((nm == smtlib::DIV || nm == smtlib::MOD) && ivs.size() == 2) {
                    const int64_t a = ivs[0];
                    const int64_t b = ivs[1];
                    if (b == 0 || (a == INT64_MIN && b == -1)) return std::nullopt;
                    // SMT-LIB Euclidean div/mod: a = b*q + r with 0 <= r < |b|.
                    int64_t q = a / b;
                    int64_t r = a % b;
                    if (r < 0) {
                        if (b > 0) { --q; r += b; }
                        else { ++q; r -= b; }
                    }
                    return mk_int(nm == smtlib::DIV ? q : r);
                }
                if (ivs.size() >= 2) {
                    for (size_t i = 0; i + 1 < ivs.size(); ++i) {
                        bool ok = false;
                        if (nm == smtlib::LT) ok = ivs[i] < ivs[i + 1];
                        else if (nm == smtlib::LEQ) ok = ivs[i] <= ivs[i + 1];
                        else if (nm == smtlib::GT) ok = ivs[i] > ivs[i + 1];
                        else if (nm == smtlib::GEQ) ok = ivs[i] >= ivs[i + 1];
                        if (!ok) return mk_bool(false);
                    }
                    return mk_bool(true);
                }
                return std::nullopt;
            }

            // Datatype constructors / testers / selectors
            if (fn->is_constructor()) {
                QcVal v;
                v.kind = QcVal::Kind::Ctor;
                v.ctor = fn;
                v.sort = t->sort()->real_sort();
                v.args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    auto ev = eval_term(p, env, fuel, depth);
                    if (!ev) return std::nullopt;
                    v.args.push_back(std::move(*ev));
                }
                return v;
            }
            if (fn->is_tester() && app->num_params() == 1) {
                auto ev = eval_term(app->parameters()[0], env, fuel, depth);
                if (!ev || ev->kind != QcVal::Kind::Ctor) return std::nullopt;
                std::string_view expected = tester_ctor_name_local(fn);
                if (expected.empty()) return std::nullopt;
                return mk_bool(ev->ctor->name() == expected);
            }
            if (fn->is_selector() && app->num_params() == 1) {
                auto ev = eval_term(app->parameters()[0], env, fuel, depth);
                if (!ev || ev->kind != QcVal::Kind::Ctor || !ev->sort || !ev->sort->is_datatype_sort()) {
                    return std::nullopt;
                }
                for (const auto& c : ev->sort->symbol()->dt_constructors()) {
                    if (c.name == ev->ctor->name()) {
                        for (size_t si = 0; si < c.selectors.size(); ++si) {
                            if (c.selectors[si] == fn->name() && si < ev->args.size()) {
                                return ev->args[si];
                            }
                        }
                    }
                }
                return std::nullopt;
            }

            // Defined / axiom-rewritten user function
            auto rit = rules_.find(fn);
            if (rit == rules_.end()) return std::nullopt;

            std::vector<QcVal> arg_vals;
            arg_vals.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                auto ev = eval_term(p, env, fuel, depth);
                if (!ev) return std::nullopt;
                arg_vals.push_back(std::move(*ev));
            }

            MemoKey mk{fn, arg_vals};
            if (auto mit = eval_memo_.find(mk); mit != eval_memo_.end()) {
                return mit->second;
            }

            // Reserve sentinel to prevent infinite self-recursion loops.
            std::optional<QcVal> result = std::nullopt;
            for (const QcRule& rule : rit->second) {
                if (rule.arg_pats.size() != arg_vals.size()) continue;
                std::unordered_map<const TermVariable*, QcVal> local_env;
                bool matched = true;
                for (size_t i = 0; i < arg_vals.size(); ++i) {
                    if (!match_pattern(rule.arg_pats[i], arg_vals[i], rule.pat_vars, local_env)) {
                        matched = false;
                        break;
                    }
                }
                if (!matched) continue;
                if (rule.guard) {
                    auto gv = eval_term(rule.guard, local_env, fuel, depth + 1);
                    if (!gv || gv->kind != QcVal::Kind::Bool || !gv->bval) continue;
                }
                auto rv = eval_term(rule.rhs, local_env, fuel, depth + 1);
                if (rv) {
                    result = std::move(rv);
                    break;
                }
            }
            // Only cache definite results (don't cache fuel exhaustion!).
            if (result && eval_memo_.size() < 2048) {
                eval_memo_.emplace(std::move(mk), result);
            }
            return result;
        }
    }
    return std::nullopt;
}

const std::vector<GroundQuickChecker::QcVal>& GroundQuickChecker::get_test_values(Sort* s) {
    Sort* rs = s->real_sort();
    if (auto it = test_val_cache_.find(rs); it != test_val_cache_.end()) return it->second;
    auto vals = build_test_values(rs, /*depth=*/0);
    auto [it, _] = test_val_cache_.emplace(rs, std::move(vals));
    return it->second;
}

std::vector<GroundQuickChecker::QcVal> GroundQuickChecker::build_test_values(Sort* s, uint32_t depth) {
    Sort* rs = s->real_sort();
    std::vector<QcVal> out;
    if (rs->is_bool_sort()) {
        QcVal f; f.kind = QcVal::Kind::Bool; f.bval = false; f.sort = rs;
        QcVal t; t.kind = QcVal::Kind::Bool; t.bval = true; t.sort = rs;
        out.push_back(f);
        out.push_back(t);
        return out;
    }
    if (rs->is_int_sort()) {
        const int64_t lim = (depth == 0) ? 3 : 2;
        for (int64_t x = 0; x < lim; ++x) {
            QcVal v; v.kind = QcVal::Kind::Int; v.ival = x; v.sort = rs;
            out.push_back(v);
        }
        return out;
    }
    if (!rs->is_datatype_sort()) {
        // Canonical distinct elements e0, e1 for uninterpreted element sorts (e.g. List of Elem).
        for (uint32_t u = 0; u < 2; ++u) {
            QcVal v; v.kind = QcVal::Kind::Uninterp; v.uval = u; v.sort = rs;
            out.push_back(v);
        }
        return out;
    }

    SortSymbol* sym = rs->symbol();
    auto dt_args = rs->args();
    const auto& ctors = sym->dt_constructors();
    if (ctors.empty() || ctors.size() > 8) return out;

    const size_t cap = (depth == 0) ? 4 : 2;
    auto push_unique = [&](QcVal v) {
        if (out.size() >= cap) return;
        for (const auto& ex : out) {
            if (ex == v) return;
        }
        out.push_back(std::move(v));
    };

    // 1. Base (non-self-recursive) constructors.
    std::vector<size_t> rec_ctors;
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        bool self_rec = false;
        for (Sort* ss : ctors[ci].selector_sorts) {
            Sort* inst = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
            if (inst->equals_sort(rs)) { self_rec = true; break; }
        }
        if (self_rec) {
            rec_ctors.push_back(ci);
            continue;
        }
        FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, ci, dt_args);
        if (ctors[ci].selector_sorts.empty()) {
            QcVal v; v.kind = QcVal::Kind::Ctor; v.ctor = cfn; v.sort = rs;
            push_unique(std::move(v));
        } else if (depth < 2) {
            std::vector<std::vector<QcVal>> arg_choices;
            bool ok = true;
            for (Sort* ss : ctors[ci].selector_sorts) {
                Sort* inst = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                auto cv = build_test_values(inst, depth + 1);
                if (cv.empty()) { ok = false; break; }
                arg_choices.push_back(std::move(cv));
            }
            if (ok) {
                // Emit up to 2 distinct base instances (e.g. leaf(0), leaf(1)).
                for (size_t k = 0; k < 2 && out.size() < cap; ++k) {
                    QcVal v; v.kind = QcVal::Kind::Ctor; v.ctor = cfn; v.sort = rs;
                    for (const auto& ch : arg_choices) {
                        v.args.push_back(ch[k % ch.size()]);
                    }
                    push_unique(std::move(v));
                }
            }
        }
    }

    if (out.empty() || rec_ctors.empty() || depth >= 2) return out;

    // 2. Build small depth-1 and depth-2 recursive constructor instances (including asymmetric ones!).
    const QcVal base0 = out[0];
    for (size_t rci : rec_ctors) {
        if (out.size() >= cap) break;
        FunctionSymbol* cfn = th_.instantiate_dt_constructor(sym, rci, dt_args);
        const auto& sels = ctors[rci].selector_sorts;
        std::vector<size_t> self_positions;
        std::vector<std::vector<QcVal>> non_self_vals(sels.size());
        bool ok = true;
        for (size_t si = 0; si < sels.size(); ++si) {
            Sort* inst = (sym->num_params() > 0) ? sels[si]->map_sort(dt_args)->real_sort() : sels[si]->real_sort();
            if (inst->equals_sort(rs)) {
                self_positions.push_back(si);
            } else {
                non_self_vals[si] = build_test_values(inst, depth + 1);
                if (non_self_vals[si].empty()) { ok = false; break; }
            }
        }
        if (!ok) continue;

        auto mk_rec = [&](size_t elem_pick, const std::vector<QcVal>& rec_children) {
            QcVal v; v.kind = QcVal::Kind::Ctor; v.ctor = cfn; v.sort = rs;
            size_t ridx = 0;
            for (size_t si = 0; si < sels.size(); ++si) {
                if (ridx < self_positions.size() && self_positions[ridx] == si) {
                    v.args.push_back(rec_children[ridx++]);
                } else {
                    const auto& nv = non_self_vals[si];
                    v.args.push_back(nv[elem_pick % nv.size()]);
                }
            }
            return v;
        };

        if (self_positions.size() == 1) {
            // Nat-like `S(x)` or List-like `cons(h, t)`:
            // Produce: c(e0, base), c(e1, c(e0, base)), c(e1, base) or S(S(S(Z)))!
            QcVal d1_0 = mk_rec(0, {base0});
            push_unique(d1_0);
            QcVal d2 = mk_rec(1, {d1_0}); // cons(1, cons(0, nil)) or S(S(Z)) — asymmetric!
            push_unique(d2);
            if (sels.size() == 1) {
                // Unary Nat-like: add depth-3 `S(S(S(Z)))`!
                push_unique(mk_rec(0, {d2}));
            } else {
                // List-like: add `cons(1, nil)` so `[1]` vs `[0]` tests non-commutativity!
                push_unique(mk_rec(1, {base0}));
            }
        } else if (self_positions.size() == 2) {
            // Binary Tree-like `node(..., left, right)`:
            // Produce: node(0, leaf, leaf), node(1, node(0, leaf, leaf), leaf), node(0, leaf, node(1, leaf, leaf))!
            QcVal d1 = mk_rec(0, {base0, base0});
            push_unique(d1);
            push_unique(mk_rec(1, {d1, base0})); // Left-heavy asymmetric tree!
            push_unique(mk_rec(0, {base0, d1})); // Right-heavy asymmetric tree!
        } else {
            std::vector<QcVal> ch(self_positions.size(), base0);
            push_unique(mk_rec(0, ch));
        }
    }

    return out;
}

QuickCheckResult GroundQuickChecker::check_universal(std::span<TermVariable* const> vars, Term* body) {
    if (!body || vars.empty() || vars.size() > 4 || rules_.empty()) {
        return QuickCheckResult::Pass;
    }

    std::vector<const std::vector<QcVal>*> domains;
    domains.reserve(vars.size());
    for (TermVariable* v : vars) {
        const auto& dom = get_test_values(v->sort());
        if (dom.empty()) return QuickCheckResult::Pass;
        domains.push_back(&dom);
    }

    // Limit per-variable fanout so total tuples <= 24 (runs in microseconds!).
    std::vector<size_t> lims(vars.size());
    for (size_t i = 0; i < vars.size(); ++i) {
        size_t cap = (vars.size() <= 2) ? 4 : ((vars.size() == 3) ? 3 : 2);
        lims[i] = std::min(domains[i]->size(), cap);
    }

    std::vector<size_t> idxs(vars.size(), 0);
    std::unordered_map<const TermVariable*, QcVal> env;
    constexpr size_t kMaxTuples = 24;
    size_t tested = 0;

    while (tested < kMaxTuples) {
        env.clear();
        for (size_t i = 0; i < vars.size(); ++i) {
            env.emplace(vars[i], (*domains[i])[idxs[i]]);
        }
        int fuel = 256;
        auto res = eval_term(body, env, fuel, /*depth=*/0);
        if (res && res->kind == QcVal::Kind::Bool && !res->bval) {
            return QuickCheckResult::Falsified;
        }
        ++tested;

        // Increment mixed-radix tuple counter.
        size_t pos = vars.size();
        while (pos > 0) {
            --pos;
            if (++idxs[pos] < lims[pos]) break;
            idxs[pos] = 0;
            if (pos == 0) return QuickCheckResult::Pass;
        }
    }
    return QuickCheckResult::Pass;
}

} // namespace helix::induct
