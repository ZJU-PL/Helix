#include "chc/chc_clause.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <sstream>

namespace helix::chc {

// =========================================================================
// Term & Formula Utility Helpers
// =========================================================================

namespace {

bool sort_has_bv_impl(const Sort* s, std::unordered_set<const SortSymbol*>& vis) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bitvec_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_has_bv_impl(a, vis)) return true;
    }
    if (rs->is_datatype_sort()) {
        const SortSymbol* sym = rs->symbol();
        if (vis.insert(sym).second) {
            for (const auto& ctor : sym->dt_constructors()) {
                for (const Sort* ss : ctor.selector_sorts) {
                    if (sort_has_bv_impl(ss, vis)) return true;
                }
            }
        }
    }
    return false;
}

} // namespace

bool sort_has_bv_rec(const Sort* s) noexcept {
    std::unordered_set<const SortSymbol*> vis;
    return sort_has_bv_impl(s, vis);
}

bool sort_has_array_rec(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_array_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_has_array_rec(a)) return true;
    }
    return false;
}

bool sort_has_dt_rec(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_datatype_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_has_dt_rec(a)) return true;
    }
    return false;
}

bool sort_has_real_rec(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_real_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_has_real_rec(a)) return true;
    }
    return false;
}

bool sort_has_int_rec(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_int_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_has_int_rec(a)) return true;
    }
    return false;
}

bool sort_has_string_rec(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_string_sort() || rs->is_reglan_sort()) return true;
    for (const Sort* a : rs->args()) {
        if (sort_has_string_rec(a)) return true;
    }
    return false;
}

void flatten_conjunction(Term* t, std::vector<Term*>& out) {
    if (!t) return;
    std::vector<Term*> stk{t};
    while (!stk.empty()) {
        Term* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        cur = strip_annotations(cur);
        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::AND) {
            auto ps = cur->as_app()->parameters();
            for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);
        } else {
            out.push_back(cur);
        }
    }
}

void flatten_disjunction(Term* t, std::vector<Term*>& out) {
    if (!t) return;
    std::vector<Term*> stk{t};
    while (!stk.empty()) {
        Term* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        cur = strip_annotations(cur);
        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::OR) {
            auto ps = cur->as_app()->parameters();
            for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);
        } else {
            out.push_back(cur);
        }
    }
}

Term* mk_conj(Theory& th, std::span<Term* const> parts) {
    std::vector<Term*> flat;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* p : parts) {
        if (!p) continue;
        std::vector<Term*> sub;
        flatten_conjunction(p, sub);
        for (Term* s : sub) {
            if (s == th.false_term()) return th.false_term();
            if (s == th.true_term()) continue;
            if (seen.insert(s).second) flat.push_back(s);
        }
    }
    if (flat.empty()) return th.true_term();
    if (flat.size() == 1) return flat[0];
    return th.mk_and(flat);
}

Term* mk_disj(Theory& th, std::span<Term* const> parts) {
    std::vector<Term*> flat;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* p : parts) {
        if (!p) continue;
        std::vector<Term*> sub;
        flatten_disjunction(p, sub);
        for (Term* s : sub) {
            if (s == th.true_term()) return th.true_term();
            if (s == th.false_term()) continue;
            if (seen.insert(s).second) flat.push_back(s);
        }
    }
    if (flat.empty()) return th.false_term();
    if (flat.size() == 1) return flat[0];
    return th.mk_or(flat);
}

namespace {

bool extract_num_const(const Term* t, Rational& out) {
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        Rational sub;
        if (extract_num_const(t->as_app()->param(0), sub)) {
            out = -sub;
            return true;
        }
    }
    return false;
}

Term* simplify_chc_once(Theory& th, Term* root) {
    if (!root) return nullptr;
    Term* t = strip_annotations(formula_unlet(root));
    return transform_term(th, t, [&](Term* cur) -> Term* {
        if (!cur || !cur->is_application()) return cur;
        auto* app = cur->as_app();
        FunctionSymbol* fs = app->function();
        std::string_view fn = fs->name();
        auto ps = app->parameters();

        // Datatype selector of constructor: (sel_k (ctor a_0 ... a_k ...)) -> a_k
        if (fs->is_selector() && ps.size() == 1 && ps[0]->is_application() &&
            ps[0]->as_app()->function()->is_constructor()) {
            Sort* dt_sort = ps[0]->sort()->real_sort();
            if (dt_sort->is_datatype_sort()) {
                FunctionSymbol* ctor_fs = ps[0]->as_app()->function();
                for (const auto& c : dt_sort->symbol()->dt_constructors()) {
                    if (c.name == ctor_fs->name()) {
                        for (size_t si = 0; si < c.selectors.size() && si < ps[0]->as_app()->num_params(); ++si) {
                            if (c.selectors[si] == fn) return ps[0]->as_app()->param(si);
                        }
                    }
                }
            }
        }
        // Datatype tester of constructor: ((_ is C1) (C2 ...)) -> true/false
        if (fs->is_tester() && ps.size() == 1 && ps[0]->is_application() &&
            ps[0]->as_app()->function()->is_constructor() && fs->indices().size() == 1) {
            return (fs->indices()[0] == ps[0]->as_app()->function()->name())
                       ? th.true_term() : th.false_term();
        }
        if (fs->is_uninterpreted()) return cur;

        if (fn == smtlib::NOT && ps.size() == 1) {
            if (ps[0] == th.true_term()) return th.false_term();
            if (ps[0] == th.false_term()) return th.true_term();
            if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::NOT &&
                ps[0]->as_app()->num_params() == 1) {
                return ps[0]->as_app()->param(0);
            }
            return th.mk_not(ps[0]);
        }
        if (fn == smtlib::AND) return mk_conj(th, ps);
        if (fn == smtlib::OR) return mk_disj(th, ps);
        if (fn == smtlib::IMPLIES && ps.size() == 2) {
            if (ps[0] == th.false_term() || ps[1] == th.true_term()) return th.true_term();
            if (ps[0] == th.true_term()) return ps[1];
            if (ps[1] == th.false_term()) return th.mk_not(ps[0]);
            if (ps[0] == ps[1]) return th.true_term();
            return th.mk_implies(ps[0], ps[1]);
        }
        if (fn == smtlib::ITE && ps.size() == 3) {
            if (ps[0] == th.true_term()) return ps[1];
            if (ps[0] == th.false_term()) return ps[2];
            if (ps[1] == ps[2]) return ps[1];
            if (cur->sort()->is_bool_sort()) {
                if (ps[1] == th.true_term() && ps[2] == th.false_term()) return ps[0];
                if (ps[1] == th.false_term() && ps[2] == th.true_term()) return th.mk_not(ps[0]);
                if (ps[2] == th.false_term()) return mk_conj(th, std::array<Term*, 2>{ps[0], ps[1]});
                if (ps[1] == th.true_term()) return mk_disj(th, std::array<Term*, 2>{ps[0], ps[2]});
                if (ps[1] == th.false_term()) return mk_conj(th, std::array<Term*, 2>{th.mk_not(ps[0]), ps[2]});
                if (ps[2] == th.true_term()) return mk_disj(th, std::array<Term*, 2>{th.mk_not(ps[0]), ps[1]});
            }
            return th.mk_ite(ps[0], ps[1], ps[2]);
        }
        if (fn == smtlib::EQUALS && ps.size() == 2) {
            if (ps[0] == ps[1]) return th.true_term();
            if (ps[0]->sort()->is_bool_sort()) {
                if (ps[0] == th.true_term()) return ps[1];
                if (ps[1] == th.true_term()) return ps[0];
                if (ps[0] == th.false_term()) return th.mk_not(ps[1]);
                if (ps[1] == th.false_term()) return th.mk_not(ps[0]);
            }
            Rational r0, r1;
            if (extract_num_const(ps[0], r0) && extract_num_const(ps[1], r1)) {
                return (r0 == r1) ? th.true_term() : th.false_term();
            }
            if (ps[0]->is_constant() && ps[1]->is_constant() &&
                ps[0]->as_const()->is_bitvec() && ps[1]->as_const()->is_bitvec()) {
                return (ps[0]->as_const()->as_bigint() == ps[1]->as_const()->as_bigint())
                           ? th.true_term() : th.false_term();
            }
            if (ps[0]->is_application() && ps[1]->is_application() &&
                ps[0]->as_app()->function()->is_constructor() &&
                ps[1]->as_app()->function()->is_constructor()) {
                if (ps[0]->as_app()->function() != ps[1]->as_app()->function()) {
                    return th.false_term();
                }
            }
            return th.mk_eq(ps[0], ps[1]);
        }
        if (fn == smtlib::DISTINCT && ps.size() == 2) {
            if (ps[0] == ps[1]) return th.false_term();
            Rational r0, r1;
            if (extract_num_const(ps[0], r0) && extract_num_const(ps[1], r1)) {
                return (r0 != r1) ? th.true_term() : th.false_term();
            }
            if (ps[0]->is_constant() && ps[1]->is_constant() &&
                ps[0]->as_const()->is_bitvec() && ps[1]->as_const()->is_bitvec()) {
                return (ps[0]->as_const()->as_bigint() != ps[1]->as_const()->as_bigint())
                           ? th.true_term() : th.false_term();
            }
        }
        // Array select-of-store simplification
        if (fn == smtlib::SELECT && ps.size() == 2 && ps[0]->is_application()) {
            auto* arr_app = ps[0]->as_app();
            std::string_view afn = arr_app->function()->name();
            if (afn == smtlib::CONST_SYM && arr_app->num_params() == 1) {
                return arr_app->param(0);
            }
            if (afn == smtlib::STORE && arr_app->num_params() == 3) {
                if (arr_app->param(1) == ps[1]) return arr_app->param(2);
                Rational i0, i1;
                if (extract_num_const(arr_app->param(1), i0) && extract_num_const(ps[1], i1)) {
                    if (i0 == i1) return arr_app->param(2);
                    return th.term(th.get_select_fun(arr_app->param(0)->sort()),
                                   arr_app->param(0), ps[1]);
                }
            }
        }
        // Arithmetic constant comparisons
        if ((fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT) &&
            ps.size() == 2 && ps[0]->sort()->is_numeric_sort()) {
            if (ps[0] == ps[1]) {
                return (fn == smtlib::LEQ || fn == smtlib::GEQ) ? th.true_term() : th.false_term();
            }
            Rational r0, r1;
            if (extract_num_const(ps[0], r0) && extract_num_const(ps[1], r1)) {
                bool res = false;
                if (fn == smtlib::LEQ) res = (r0 <= r1);
                else if (fn == smtlib::LT) res = (r0 < r1);
                else if (fn == smtlib::GEQ) res = (r0 >= r1);
                else res = (r0 > r1);
                return res ? th.true_term() : th.false_term();
            }
        }
        // Constant arithmetic folding
        if ((fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL) &&
            cur->sort()->is_numeric_sort()) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(cur);
            if (aff.is_constant()) {
                return th.constant(aff.constant(), cur->sort());
            }
        }
        // Constant BV folding for common binary/comparison ops
        if (ps.size() == 2 && ps[0]->is_constant() && ps[1]->is_constant() &&
            ps[0]->as_const()->is_bitvec() && ps[1]->as_const()->is_bitvec()) {
            uint32_t w = ps[0]->sort()->bitvec_width();
            BigInt a = ps[0]->as_const()->as_bigint();
            BigInt b = ps[1]->as_const()->as_bigint();
            BigInt mod = BigInt::pow2(w);
            if (fn == smtlib::BVADD) return th.bitvec_const(BigInt::smt_mod(a + b, mod), w);
            if (fn == smtlib::BVSUB) return th.bitvec_const(BigInt::smt_mod(a - b, mod), w);
            if (fn == smtlib::BVMUL) return th.bitvec_const(BigInt::smt_mod(a * b, mod), w);
            if (fn == smtlib::BVULT) return (a < b) ? th.true_term() : th.false_term();
            if (fn == smtlib::BVULE) return (a <= b) ? th.true_term() : th.false_term();
            if (fn == smtlib::BVUGT) return (a > b) ? th.true_term() : th.false_term();
            if (fn == smtlib::BVUGE) return (a >= b) ? th.true_term() : th.false_term();
        }
        return cur;
    });
}

} // namespace

Term* simplify_chc_term(Theory& th, Term* t) {
    if (!t) return nullptr;
    Term* cur = t;
    for (int i = 0; i < 6; ++i) {
        Term* nxt = simplify_chc_once(th, cur);
        if (nxt == cur) break;
        cur = nxt;
    }
    return cur;
}

Term* substitute_terms_map(Theory& th, Term* root,
                           const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& repl) {
    if (!root || repl.empty()) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (auto rit = repl.find(t); rit != repl.end()) return rit->second;
        if (auto mit = memo.find(t); mit != memo.end()) return mit->second;
        Term* res = t;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Application: {
                auto* app = t->as_app();
                bool changed = false;
                std::vector<Term*> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    Term* np = go(p);
                    if (np != p) changed = true;
                    args.push_back(np);
                }
                if (changed) res = th.term(app->function(), args);
                break;
            }
            case TermKind::Annotated: {
                Term* sub = go(t->as_annot()->subterm());
                if (sub != t->as_annot()->subterm()) {
                    res = th.annotated_term(t->as_annot()->annotations(), sub);
                }
                break;
            }
            case TermKind::Let: {
                auto* lt = t->as_let();
                bool changed = false;
                std::vector<Term*> vals;
                vals.reserve(lt->values().size());
                for (Term* v : lt->values()) {
                    Term* nv = go(v);
                    if (nv != v) changed = true;
                    vals.push_back(nv);
                }
                Term* sub = go(lt->subterm());
                if (sub != lt->subterm()) changed = true;
                if (changed) res = th.let(lt->variables(), vals, sub);
                break;
            }
            case TermKind::Quantified: {
                auto* q = t->as_quant();
                // Do not replace bound variables
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> filtered;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> bound(
                    q->variables().begin(), q->variables().end());
                bool conflict = false;
                for (const auto& [k, v] : repl) {
                    if (bound.count(k)) { conflict = true; break; }
                }
                if (!conflict) {
                    Term* sub = go(q->subformula());
                    if (sub != q->subformula()) res = th.quantified_formula(q->quantifier(), q->variables(), sub);
                } else {
                    for (const auto& [k, v] : repl) {
                        if (!bound.count(k)) filtered.emplace(k, v);
                    }
                    Term* sub = substitute_terms_map(th, q->subformula(), filtered);
                    if (sub != q->subformula()) res = th.quantified_formula(q->quantifier(), q->variables(), sub);
                }
                break;
            }
            case TermKind::Lambda: {
                auto* l = t->as_lambda();
                Term* sub = go(l->subterm());
                if (sub != l->subterm()) res = th.lambda(l->variables(), sub);
                break;
            }
            case TermKind::Match: {
                auto* m = t->as_match();
                Term* nd = go(m->data_term());
                bool changed = (nd != m->data_term());
                std::vector<MatchTerm::Case> ncases;
                ncases.reserve(m->cases().size());
                for (const auto& c : m->cases()) {
                    MatchTerm::Case nc = c;
                    nc.body = go(c.body);
                    if (nc.body != c.body) changed = true;
                    ncases.push_back(std::move(nc));
                }
                if (changed) res = th.match(nd, ncases);
                break;
            }
        }
        memo[t] = res;
        return res;
    };
    return go(root);
}

Term* try_underapprox_array_foralls_for_sat(Theory& th, Term* formula) {
    if (!formula || !term_contains_quantifier(formula)) return nullptr;
    std::vector<Term*> conjs;
    flatten_conjunction(formula, conjs);

    std::unordered_map<TermVariable*, Term*> witness;
    std::vector<TermVariable*> witness_order;
    std::vector<bool> eliminated_conj(conjs.size(), false);

    auto contains_any_bvar = [](const Term* t, const std::unordered_set<TermVariable*>& bvars) -> bool {
        if (!t) return false;
        for (TermVariable* fv : t->free_vars()) {
            if (bvars.count(fv)) return true;
        }
        return false;
    };

    for (size_t ci = 0; ci < conjs.size(); ++ci) {
        Term* s = strip_annotations(conjs[ci]);
        if (!s || !s->is_quantified() || !s->as_quant()->is_forall()) continue;
        auto* q = s->as_quant();
        std::unordered_set<TermVariable*> bvars(q->variables().begin(), q->variables().end());

        // Collect candidate `(array_var, const_val)` pairs from `(op (select arr idx) val)` atoms.
        std::vector<std::pair<TermVariable*, Term*>> cands;
        std::unordered_set<const Term*> vis;
        std::vector<Term*> stk{q->subformula()};
        while (!stk.empty()) {
            Term* cur = strip_annotations(stk.back());
            stk.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            if (!cur->is_application()) continue;
            auto* app = cur->as_app();
            std::string_view fn = app->function()->name();
            auto ps = app->parameters();
            if (ps.size() == 2 &&
                (fn == smtlib::EQUALS || fn == smtlib::LEQ || fn == smtlib::GEQ ||
                 fn == smtlib::LT || fn == smtlib::GT)) {
                auto try_pair = [&](Term* sel_side, Term* val_side, bool sel_is_lhs) {
                    sel_side = strip_annotations(sel_side);
                    val_side = strip_annotations(val_side);
                    if (!sel_side || !sel_side->is_application() ||
                        sel_side->as_app()->function()->name() != smtlib::SELECT ||
                        sel_side->as_app()->num_params() != 2) {
                        return;
                    }
                    Term* arr_t = strip_annotations(sel_side->as_app()->param(0));
                    Term* idx_t = strip_annotations(sel_side->as_app()->param(1));
                    if (!arr_t || !arr_t->is_variable() || bvars.count(arr_t->as_var())) return;
                    if (!arr_t->sort() || !arr_t->sort()->real_sort()->is_array_sort()) return;
                    if (!contains_any_bvar(idx_t, bvars) || contains_any_bvar(val_side, bvars)) return;
                    Sort* val_sort = arr_t->sort()->real_sort()->args()[1]->real_sort();
                    if (!val_side->sort() || !val_side->sort()->real_sort()->equals_sort(val_sort)) return;

                    Term* cand_val = val_side;
                    const bool strict_lt = (fn == smtlib::LT && sel_is_lhs) || (fn == smtlib::GT && !sel_is_lhs);
                    const bool strict_gt = (fn == smtlib::GT && sel_is_lhs) || (fn == smtlib::LT && !sel_is_lhs);
                    if (strict_lt || strict_gt) {
                        if (val_sort->is_int_sort()) {
                            Sort* i2[2] = {val_sort, val_sort};
                            Term* one = th.numeral(1, val_sort);
                            cand_val = simplify_chc_term(
                                th, th.term(th.get_function(strict_gt ? smtlib::PLUS : smtlib::MINUS, i2),
                                            val_side, one));
                        } else if (val_sort->is_real_sort()) {
                            Sort* r2[2] = {val_sort, val_sort};
                            Term* one = th.constant(Rational::one(), val_sort);
                            cand_val = simplify_chc_term(
                                th, th.term(th.get_function(strict_gt ? smtlib::PLUS : smtlib::MINUS, r2),
                                            val_side, one));
                        } else {
                            return;
                        }
                    }
                    cands.emplace_back(arr_t->as_var(), cand_val);
                };
                try_pair(ps[0], ps[1], true);
                try_pair(ps[1], ps[0], false);
            }
            for (Term* p : ps) stk.push_back(p);
        }

        // First check if existing witnesses already make this `forall` identically true.
        if (!witness.empty()) {
            Term* sub_check = simplify_chc_term(th, substitute_term(th, q->subformula(), witness));
            if (sub_check == th.true_term()) {
                eliminated_conj[ci] = true;
                continue;
            }
        }

        // Try each candidate `(arr, cand_val)` and accept ONLY if substituting `arr -> const(cand_val)`
        // simplifies `q->subformula()` identically to `th.true_term()`!
        for (const auto& [arr_v, cand_val] : cands) {
            if (witness.count(arr_v)) continue;
            Term* carr = th.term(th.get_const_array_fun(arr_v->sort()), cand_val);
            std::unordered_map<TermVariable*, Term*> trial = witness;
            trial[arr_v] = carr;
            Term* sub_check = simplify_chc_term(th, substitute_term(th, q->subformula(), trial));
            if (sub_check == th.true_term()) {
                witness[arr_v] = carr;
                witness_order.push_back(arr_v);
                eliminated_conj[ci] = true;
                break;
            }
        }
    }

    if (witness.empty()) return nullptr;

    // Re-check all remaining `forall` conjuncts under the combined witness map.
    for (size_t ci = 0; ci < conjs.size(); ++ci) {
        if (eliminated_conj[ci]) continue;
        Term* s = strip_annotations(conjs[ci]);
        if (s && s->is_quantified() && s->as_quant()->is_forall()) {
            Term* sub_check = simplify_chc_term(th, substitute_term(th, s->as_quant()->subformula(), witness));
            if (sub_check == th.true_term()) {
                eliminated_conj[ci] = true;
            }
        }
    }

    std::vector<Term*> out_parts;
    out_parts.reserve(witness_order.size() + conjs.size());
    for (TermVariable* arr_v : witness_order) {
        out_parts.push_back(th.mk_eq(arr_v, witness[arr_v]));
    }
    for (size_t ci = 0; ci < conjs.size(); ++ci) {
        if (eliminated_conj[ci]) continue;
        out_parts.push_back(simplify_chc_term(th, substitute_term(th, conjs[ci], witness)));
    }
    return simplify_chc_term(th, mk_conj(th, out_parts));
}

void collect_free_vars_ordered(const Term* root, std::vector<TermVariable*>& out) {
    if (!root) return;
    std::unordered_set<TermVariable*> seen(out.begin(), out.end());
    for (TermVariable* v : root->free_vars()) {
        if (seen.insert(v).second) out.push_back(v);
    }
}

bool term_contains_var(const Term* root, const TermVariable* var) {
    if (!root || !var) return false;
    for (TermVariable* v : root->free_vars()) {
        if (v == var) return true;
    }
    return false;
}

bool term_contains_fun(const Term* root, const FunctionSymbol* fn) {
    if (!root || !fn) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            if (t->as_app()->function() == fn) return true;
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_lambda()) {
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return false;
}

bool term_has_leaked_aux_symbol(const Term* root) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const FunctionSymbol* fs = t->as_app()->function();
            std::string_view nm = fs->name();
            if (nm != "_size" &&
                (fs->is_model_value() ||
                 (fs->is_intern() && fs->is_uninterpreted()) ||
                 nm == smtlib::DIFF || nm.starts_with("@diff") ||
                 nm.starts_with("@ite") || nm.starts_with("@aux") ||
                 nm.starts_with("@sk") || nm.starts_with("@chc_") ||
                 nm.starts_with("@uc_") ||
                 nm.starts_with(".div") || nm.starts_with(".mod"))) {
                return true;
            }
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_lambda()) {
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return false;
}

// =========================================================================
// ChcTermTranslator
// =========================================================================

void ChcTermTranslator::ensure_datatype_cloned(SortSymbol* ss) {
    if (!ss || !ss->is_datatype() || sort_sym_map_.count(ss)) return;
    if (SortSymbol* existing = dst_.lookup_sort_symbol(ss->name())) {
        sort_sym_map_[ss] = existing;
        return;
    }
    SortSymbol* dst_sym = dst_.declare_datatype_symbol(ss->name(), ss->num_params());
    sort_sym_map_[ss] = dst_sym;

    std::vector<Sort*> new_params;
    std::vector<std::pair<SortSymbol*, Sort*>> prev_sort_vars;
    for (uint32_t pi = 0; pi < ss->dt_params().size(); ++pi) {
        Sort* op = ss->dt_params()[pi];
        auto pit = sort_var_map_.find(op->symbol());
        prev_sort_vars.emplace_back(op->symbol(), pit != sort_var_map_.end() ? pit->second : nullptr);
        Sort* np = dst_.create_sort_variable(op->name(), pi);
        sort_var_map_[op->symbol()] = np;
        new_params.push_back(np);
    }
    std::vector<DataTypeConstructor> new_ctors;
    for (const auto& oc : ss->dt_constructors()) {
        DataTypeConstructor nc;
        nc.name = dst_.intern_string(oc.name);
        for (size_t si = 0; si < oc.selectors.size(); ++si) {
            nc.selectors.push_back(dst_.intern_string(oc.selectors[si]));
            nc.selector_sorts.push_back(translate_sort(oc.selector_sorts[si]));
        }
        new_ctors.push_back(std::move(nc));
    }
    for (const auto& [sym, old_s] : prev_sort_vars) {
        if (old_s) sort_var_map_[sym] = old_s;
        else sort_var_map_.erase(sym);
    }
    dst_.register_datatype_constructors(dst_sym, new_params, new_ctors);
}

Sort* ChcTermTranslator::translate_sort(Sort* s) {
    if (!s) return nullptr;
    if (auto it = sort_map_.find(s); it != sort_map_.end()) return it->second;
    Sort* rs = s->real_sort();
    if (rs->symbol()->is_sort_variable()) {
        if (auto vit = sort_var_map_.find(rs->symbol()); vit != sort_var_map_.end()) {
            sort_map_[s] = vit->second;
            return vit->second;
        }
        Sort* np = dst_.create_sort_variable(rs->name(), rs->symbol()->sort_var_pos());
        sort_var_map_[rs->symbol()] = np;
        sort_map_[s] = np;
        return np;
    }
    if (rs->is_bool_sort()) {
        Sort* bs = dst_.bool_sort();
        if (!bs) throw SMTLIBException("ChcTermTranslator: destination theory lacks Bool sort");
        return sort_map_[s] = bs;
    }
    if (rs->is_int_sort()) {
        Sort* is = dst_.int_sort();
        if (!is) throw SMTLIBException("ChcTermTranslator: destination theory lacks Int sort");
        return sort_map_[s] = is;
    }
    if (rs->is_real_sort()) {
        Sort* rd = dst_.real_sort();
        if (!rd) throw SMTLIBException("ChcTermTranslator: destination theory lacks Real sort");
        return sort_map_[s] = rd;
    }
    if (rs->is_bitvec_sort()) return sort_map_[s] = dst_.get_bitvec_sort(rs->bitvec_width());
    if (rs->is_fp_sort()) return sort_map_[s] = dst_.get_fp_sort(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return sort_map_[s] = dst_.get_rm_sort();
    if (rs->is_finite_field_sort()) return sort_map_[s] = dst_.get_finite_field_sort(rs->ff_order());
    if (rs->is_array_sort()) {
        Sort* ds = dst_.get_array_sort(translate_sort(rs->args()[0]), translate_sort(rs->args()[1]));
        return sort_map_[s] = ds;
    }
    if (rs->symbol()->is_datatype()) {
        ensure_datatype_cloned(rs->symbol());
    } else if (!rs->symbol()->is_internal() && !dst_.lookup_sort_symbol(rs->name())) {
        dst_.declare_sort(rs->name(), rs->num_args());
    }
    std::vector<Sort*> args;
    args.reserve(rs->num_args());
    for (Sort* a : rs->args()) args.push_back(translate_sort(a));
    Sort* res = dst_.get_sort(rs->name(), rs->indices(), args);
    sort_map_[s] = res;
    return res;
}

FunctionSymbol* ChcTermTranslator::translate_fun(FunctionSymbol* f) {
    if (!f) return nullptr;
    if (auto it = fun_map_.find(f); it != fun_map_.end()) return it->second;
    std::vector<Sort*> ps;
    ps.reserve(f->num_params());
    for (Sort* s : f->param_sorts()) ps.push_back(translate_sort(s));
    Sort* ret = translate_sort(f->return_sort());

    FunctionSymbol* res = nullptr;
    if (f->is_model_value()) {
        res = dst_.get_or_create_model_value(f->name(), ret);
    } else if (f->is_constructor() || f->is_selector() || f->is_tester()) {
        for (Sort* s : f->param_sorts()) (void)translate_sort(s);
        (void)translate_sort(f->return_sort());
        res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
    } else if (!f->is_intern()) {
        res = dst_.lookup_declared_fun(f->name());
        if (!res || !res->matches_signature(f->name(), f->indices(), ps, ret)) {
            if (f->is_defined()) {
                std::vector<TermVariable*> dvars;
                dvars.reserve(f->definition_vars().size());
                for (TermVariable* v : f->definition_vars()) {
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    dvars.push_back(nv);
                }
                ++binder_depth_;
                Term* body = translate_term(f->definition());
                --binder_depth_;
                res = dst_.define_fun(f->name(), dvars, ret, body);
            } else if (!res) {
                res = dst_.declare_fun(f->name(), ps, ret);
            } else {
                res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
            }
        }
    } else if (f->is_uninterpreted_internal()) {
        res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
    } else {
        try {
            res = dst_.get_function_with_result(f->name(), f->indices(), ret, ps);
        } catch (const SMTLIBException&) {
            res = dst_.get_or_create_instantiated_fun(f->name(), f->indices(), ps, ret, f->flags());
        }
    }
    fun_map_[f] = res;
    return res;
}

Term* ChcTermTranslator::translate_term(Term* t) {
    if (!t) return nullptr;
    if (auto pit = pinned_terms_.find(t); pit != pinned_terms_.end()) return pit->second;
    if (binder_depth_ == 0) {
        if (auto it = term_map_.find(t); it != term_map_.end()) return it->second;
    }
    Term* res = nullptr;
    switch (t->kind()) {
        case TermKind::Variable: {
            auto* tv = t->as_var();
            if (auto vtit = var_term_map_.find(tv); vtit != var_term_map_.end()) {
                res = vtit->second;
            } else if (auto vit = var_map_.find(tv); vit != var_map_.end()) {
                res = vit->second;
            } else {
                TermVariable* nv = dst_.create_term_variable(tv->name(), translate_sort(tv->sort()));
                var_map_[tv] = nv;
                res = nv;
            }
            break;
        }
        case TermKind::Constant: {
            auto* ct = t->as_const();
            Sort* ds = translate_sort(ct->sort());
            if (ct->is_bitvec()) {
                res = dst_.bitvec_const(ct->as_bigint(), ds->bitvec_width());
            } else if (ct->is_fp()) {
                res = dst_.fp_const(ct->as_bigint(), ds->fp_exp_width(), ds->fp_sig_width());
            } else if (ct->is_finite_field()) {
                res = dst_.ff_const(ct->as_bigint(), ds->ff_order());
            } else if (ct->is_string()) {
                res = dst_.string_lit(ct->raw_string());
            } else if (ct->is_numeral()) {
                res = dst_.numeral(ct->as_bigint(), ds);
            } else if (ct->is_decimal()) {
                res = dst_.decimal(ct->raw_string());
            } else {
                res = dst_.constant(ct->rational(), ds);
            }
            break;
        }
        case TermKind::Application: {
            auto* app = t->as_app();
            FunctionSymbol* df = translate_fun(app->function());
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) args.push_back(translate_term(p));
            res = dst_.term(df, args);
            break;
        }
        case TermKind::Let: {
            auto* lt = t->as_let();
            std::vector<Term*> vals;
            vals.reserve(lt->values().size());
            for (Term* v : lt->values()) vals.push_back(translate_term(v));
            std::vector<TermVariable*> nvars;
            std::vector<TermVariable*> prev_v;
            std::vector<Term*> prev_vt;
            nvars.reserve(lt->variables().size());
            for (TermVariable* v : lt->variables()) {
                auto pit = var_map_.find(v);
                prev_v.push_back(pit != var_map_.end() ? pit->second : nullptr);
                auto vtit = var_term_map_.find(v);
                prev_vt.push_back(vtit != var_term_map_.end() ? vtit->second : nullptr);
                var_term_map_.erase(v);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                var_map_[v] = nv;
                nvars.push_back(nv);
            }
            ++binder_depth_;
            Term* sub = translate_term(lt->subterm());
            --binder_depth_;
            for (size_t i = 0; i < lt->variables().size(); ++i) {
                if (prev_v[i]) var_map_[lt->variables()[i]] = prev_v[i];
                else var_map_.erase(lt->variables()[i]);
                if (prev_vt[i]) var_term_map_[lt->variables()[i]] = prev_vt[i];
            }
            res = dst_.let(nvars, vals, sub);
            break;
        }
        case TermKind::Quantified: {
            auto* q = t->as_quant();
            std::vector<TermVariable*> nvars;
            std::vector<TermVariable*> prev_v;
            std::vector<Term*> prev_vt;
            nvars.reserve(q->variables().size());
            for (TermVariable* v : q->variables()) {
                auto pit = var_map_.find(v);
                prev_v.push_back(pit != var_map_.end() ? pit->second : nullptr);
                auto vtit = var_term_map_.find(v);
                prev_vt.push_back(vtit != var_term_map_.end() ? vtit->second : nullptr);
                var_term_map_.erase(v);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                var_map_[v] = nv;
                nvars.push_back(nv);
            }
            ++binder_depth_;
            Term* body = translate_term(q->subformula());
            --binder_depth_;
            for (size_t i = 0; i < q->variables().size(); ++i) {
                if (prev_v[i]) var_map_[q->variables()[i]] = prev_v[i];
                else var_map_.erase(q->variables()[i]);
                if (prev_vt[i]) var_term_map_[q->variables()[i]] = prev_vt[i];
            }
            res = dst_.quantified_formula(q->quantifier(), nvars, body);
            break;
        }
        case TermKind::Annotated: {
            auto* an = t->as_annot();
            res = translate_term(an->subterm());
            break;
        }
        case TermKind::Lambda: {
            auto* l = t->as_lambda();
            std::vector<TermVariable*> nvars;
            std::vector<TermVariable*> prev_v;
            std::vector<Term*> prev_vt;
            nvars.reserve(l->variables().size());
            for (TermVariable* v : l->variables()) {
                auto pit = var_map_.find(v);
                prev_v.push_back(pit != var_map_.end() ? pit->second : nullptr);
                auto vtit = var_term_map_.find(v);
                prev_vt.push_back(vtit != var_term_map_.end() ? vtit->second : nullptr);
                var_term_map_.erase(v);
                TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                var_map_[v] = nv;
                nvars.push_back(nv);
            }
            ++binder_depth_;
            Term* sub = translate_term(l->subterm());
            --binder_depth_;
            for (size_t i = 0; i < l->variables().size(); ++i) {
                if (prev_v[i]) var_map_[l->variables()[i]] = prev_v[i];
                else var_map_.erase(l->variables()[i]);
                if (prev_vt[i]) var_term_map_[l->variables()[i]] = prev_vt[i];
            }
            res = dst_.lambda(nvars, sub);
            break;
        }
        case TermKind::Match: {
            auto* m = t->as_match();
            Term* nd = translate_term(m->data_term());
            std::vector<MatchTerm::Case> ncases;
            ncases.reserve(m->cases().size());
            for (const auto& c : m->cases()) {
                MatchTerm::Case nc;
                nc.constructor = c.constructor ? translate_fun(c.constructor) : nullptr;
                std::vector<TermVariable*> prev_v;
                std::vector<Term*> prev_vt;
                for (TermVariable* v : c.vars) {
                    auto pit = var_map_.find(v);
                    prev_v.push_back(pit != var_map_.end() ? pit->second : nullptr);
                    auto vtit = var_term_map_.find(v);
                    prev_vt.push_back(vtit != var_term_map_.end() ? vtit->second : nullptr);
                    var_term_map_.erase(v);
                    TermVariable* nv = dst_.create_term_variable(v->name(), translate_sort(v->sort()));
                    var_map_[v] = nv;
                    nc.vars.push_back(nv);
                }
                ++binder_depth_;
                nc.body = translate_term(c.body);
                --binder_depth_;
                for (size_t i = 0; i < c.vars.size(); ++i) {
                    if (prev_v[i]) var_map_[c.vars[i]] = prev_v[i];
                    else var_map_.erase(c.vars[i]);
                    if (prev_vt[i]) var_term_map_[c.vars[i]] = prev_vt[i];
                }
                ncases.push_back(std::move(nc));
            }
            res = dst_.match(nd, ncases);
            break;
        }
    }
    if (binder_depth_ == 0) {
        term_map_[t] = res;
    }
    return res;
}

void ChcTermTranslator::clone_declarations() {
    for (const auto& e : src_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (!ss || ss->is_internal()) continue;
        if (ss->is_datatype()) {
            ensure_datatype_cloned(ss);
        } else if (!dst_.lookup_sort_symbol(ss->name())) {
            dst_.declare_sort(ss->name(), ss->num_params());
        }
    }
    for (FunctionSymbol* fs : src_.all_declared_funs_order()) {
        if (!fs || !fs->is_uninterpreted() || fs->is_defined() ||
            fs->is_constructor() || fs->is_selector() || fs->is_tester()) {
            continue;
        }
        (void)translate_fun(fs);
    }
}

// =========================================================================
// ChcWorkerSolver
// =========================================================================

ChcWorkerSolver::ChcWorkerSolver(Theory& parent_th, WorkerMode mode,
                                 int64_t timeout_ms, const TimeoutHandler* parent_timeout,
                                 std::string sat_solver)
    : parent_th_(parent_th),
      parent_timeout_(parent_timeout),
      base_timeout_ms_(timeout_ms),
      logger_(std::make_unique<NullLogger>()),
      opts_(std::make_unique<OptionMap>(*logger_, false)),
      solver_(std::make_unique<HelixSolver>(*opts_)),
      to_worker_(parent_th, solver_->theory()),
      from_worker_(solver_->theory(), parent_th) {
    solver_->set_option(smtlib::STRICT_LOGIC_CHECK, false);
    solver_->set_option(smtlib::GLOBAL_DECLARATIONS, true);
    solver_->set_option(smtlib::PRODUCE_MODELS, true);
    solver_->set_option(smtlib::PRODUCE_UNSAT_ASSUMPTIONS, true);
    if (!sat_solver.empty() && sat_solver != "auto") {
        solver_->set_option(":sat-solver", sat_solver);
    }
    if (mode == WorkerMode::ProofInterp) {
        solver_->set_option(smtlib::PRODUCE_INTERPOLANTS, true);
        solver_->set_option(":core-preproc", false);
        solver_->set_option(":diff-logic-fast", false);
        solver_->set_option(":mcsat", std::string("off"));
        solver_->set_option(":ef-solver", std::string("off"));
        solver_->set_option(smtlib::SIMPLIFY_INTERPOLANTS, true);
    } else if (mode == WorkerMode::NativeBv) {
        solver_->set_option(":core-preproc", false);
        solver_->set_option(":mcsat", std::string("off"));
        solver_->set_option(":ef-solver", std::string("off"));
    } else if (mode == WorkerMode::Strings) {
        solver_->set_option(smtlib::STRINGS_EXP, true);
        solver_->set_option(":ef-solver", std::string("off"));
    } else {
        solver_->set_option(":ef-solver", std::string("off"));
    }

    int64_t eff_ms = timeout_ms;
    if (parent_timeout_ && parent_timeout_->has_timeout()) {
        int64_t rem = parent_timeout_->remaining_ms();
        eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
    }
    if (eff_ms > 0) {
        solver_->set_option(smtlib::TIMEOUT, eff_ms);
    }
    solver_->set_logic("ALL");
    to_worker_.clone_declarations();
}

void ChcWorkerSolver::sync_cancel_from_parent() {
    if (!parent_timeout_) return;
    if (parent_timeout_->is_termination_requested()) {
        solver_->request_cancel();
        return;
    }
    if (parent_timeout_->has_timeout()) {
        int64_t rem = std::max<int64_t>(1, parent_timeout_->remaining_ms());
        int64_t eff = (base_timeout_ms_ > 0) ? std::min(base_timeout_ms_, rem) : rem;
        solver_->set_option(smtlib::TIMEOUT, eff);
    } else if (base_timeout_ms_ > 0) {
        solver_->set_option(smtlib::TIMEOUT, base_timeout_ms_);
    } else if (std::get<int64_t>(opts_->get(smtlib::TIMEOUT)) != 0) {
        solver_->set_option(smtlib::TIMEOUT, int64_t{0});
    }

    if (parent_timeout_->has_resource_limit()) {
        uint64_t rem_r = parent_timeout_->remaining_resource();
        if (rem_r == 0) {
            solver_->request_cancel();
        } else {
            int64_t eff_r = static_cast<int64_t>(
                std::min<uint64_t>(rem_r, static_cast<uint64_t>(INT64_MAX)));
            solver_->set_option(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, eff_r);
        }
    } else if (std::get<int64_t>(opts_->get(smtlib::REPRODUCIBLE_RESOURCE_LIMIT)) != 0) {
        solver_->set_option(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, int64_t{0});
    }
}

void ChcWorkerSolver::set_timeout_ms(int64_t ms) {
    base_timeout_ms_ = ms;
    int64_t eff_ms = ms;
    if (parent_timeout_ && parent_timeout_->has_timeout()) {
        int64_t rem = parent_timeout_->remaining_ms();
        eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
    }
    solver_->set_option(smtlib::TIMEOUT, eff_ms);
}

bool ChcWorkerSolver::prepare_budget() {
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) return false;
    sync_cancel_from_parent();
    return true;
}

void ChcWorkerSolver::charge_external_resource(uint64_t amount) const noexcept {
    if (parent_timeout_ && amount > 0) {
        parent_timeout_->charge_resource(amount);
    }
}

Term* ChcWorkerSolver::skolemize_var(TermVariable* v, std::string_view prefix) {
    if (!v) return nullptr;
    if (auto it = var_to_skolem_.find(v); it != var_to_skolem_.end()) {
        return it->second;
    }
    Sort* ws = to_worker_.translate_sort(v->sort());
    std::string nm = std::string(prefix) + "." + std::to_string(skolem_counter_++);
    FunctionSymbol* sk = solver_->theory().declare_fun(nm, {}, ws);
    Term* sk_term = solver_->theory().term(sk);
    var_to_skolem_[v] = sk_term;
    skolem_to_var_[sk] = v;
    to_worker_.bind_var(v, sk_term);
    to_worker_.clear_term_cache();
    from_worker_.bind_term(sk_term, v);
    return sk_term;
}

Term* ChcWorkerSolver::to_worker(Term* parent_term) {
    if (!parent_term) return nullptr;
    for (TermVariable* fv : parent_term->free_vars()) {
        if (!var_to_skolem_.count(fv)) {
            skolemize_var(fv);
        }
    }
    return to_worker_.translate_term(parent_term);
}

Term* ChcWorkerSolver::from_worker(Term* worker_term) {
    if (!worker_term) return nullptr;
    return from_worker_.translate_term(worker_term);
}

void ChcWorkerSolver::push(uint32_t levels) { solver_->push(levels); }
void ChcWorkerSolver::pop(uint32_t levels) { solver_->pop(levels); }

void ChcWorkerSolver::assert_formula(Term* parent_term) {
    Term* wt = to_worker(parent_term);
    if (wt) solver_->assert_term(wt);
}

void ChcWorkerSolver::assert_worker_formula(Term* worker_term) {
    if (worker_term) solver_->assert_term(worker_term);
}

Term* ChcWorkerSolver::assert_named(Term* parent_term, const std::string& label) {
    Term* wt = to_worker(parent_term);
    if (!wt) return nullptr;
    Annotation ann{smtlib::NAMED, solver_->theory().intern_string(label)};
    Term* named = solver_->theory().annotated_term({&ann, 1}, wt);
    solver_->assert_term(named);
    return named;
}

LBool ChcWorkerSolver::check_sat() {
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) return LBool::UNKNOWN;
    sync_cancel_from_parent();
    LBool r = solver_->check_sat();
    if (parent_timeout_) {
        parent_timeout_->charge_resource(8ULL + solver_->last_resource_used());
    }
    return r;
}

LBool ChcWorkerSolver::check_sat_with_fmf(int64_t fmf_timeout_ms) {
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) return LBool::UNKNOWN;
    const bool prev_fmf = std::get<bool>(opts_->get(smtlib::STRINGS_FMF));
    const int64_t prev_tmo = base_timeout_ms_;
    if (fmf_timeout_ms > 0) set_timeout_ms(fmf_timeout_ms);
    solver_->set_option(smtlib::STRINGS_FMF, true);
    LBool r = check_sat();
    solver_->set_option(smtlib::STRINGS_FMF, prev_fmf);
    if (fmf_timeout_ms > 0) set_timeout_ms(prev_tmo);
    return r;
}

LBool ChcWorkerSolver::check_sat_assuming(std::span<Term* const> parent_assumps) {
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) return LBool::UNKNOWN;
    sync_cancel_from_parent();
    std::vector<Term*> wa;
    wa.reserve(parent_assumps.size());
    for (Term* a : parent_assumps) wa.push_back(to_worker(a));
    LBool r = solver_->check_sat_assuming(wa);
    if (parent_timeout_) {
        parent_timeout_->charge_resource(8ULL + solver_->last_resource_used());
    }
    return r;
}

LBool ChcWorkerSolver::check_sat_assuming_worker(std::span<Term* const> worker_assumps) {
    if (parent_timeout_ && parent_timeout_->is_termination_requested()) return LBool::UNKNOWN;
    sync_cancel_from_parent();
    LBool r = solver_->check_sat_assuming(worker_assumps);
    if (parent_timeout_) {
        parent_timeout_->charge_resource(8ULL + solver_->last_resource_used());
    }
    return r;
}

Term* ChcWorkerSolver::eval(Term* parent_term) {
    Term* wt = to_worker(parent_term);
    if (!wt) return nullptr;
    return eval_worker(wt);
}

Term* ChcWorkerSolver::eval_worker(Term* worker_term) {
    if (!worker_term) return nullptr;
    Term* arr[1] = {worker_term};
    auto vals = solver_->get_value(arr);
    if (vals.empty() || !vals[0].value) return nullptr;
    return from_worker_.translate_term(vals[0].value);
}

std::vector<Term*> ChcWorkerSolver::get_interpolants(std::span<Term* const> worker_partition,
                                                     std::span<const int> start_of_subtree) {
    auto witps = solver_->get_interpolants(worker_partition, start_of_subtree);
    std::vector<Term*> out;
    out.reserve(witps.size());
    for (Term* wi : witps) {
        out.push_back(from_worker_.translate_term(wi));
    }
    return out;
}

std::vector<Term*> ChcWorkerSolver::get_unsat_assumptions_worker() {
    return solver_->get_unsat_assumptions();
}

// =========================================================================
// Core CHC IR Methods
// =========================================================================

Term* HornClause::to_smt_formula(Theory& th, const ChcProblem& prob) const {
    std::vector<Term*> lhs;
    lhs.reserve(body.size() + 1);
    for (const RelApp& b : body) {
        lhs.push_back(th.term(prob.rels[b.rel_id].fn, b.args));
    }
    if (constraint && constraint != th.true_term()) {
        lhs.push_back(constraint);
    }
    Term* rhs = head.has_value()
                    ? static_cast<Term*>(th.term(prob.rels[head->rel_id].fn, head->args))
                    : static_cast<Term*>(th.false_term());
    Term* impl = lhs.empty() ? rhs : th.mk_implies(mk_conj(th, lhs), rhs);
    if (vars.empty()) return impl;
    return th.forall(vars, impl);
}

NormClause NormClause::normalize(Theory& th, const ChcProblem& prob, const HornClause& c) {
    NormClause nc;
    nc.clause.id = c.id;
    nc.clause.name = c.name;

    std::vector<Term*> eqs;
    if (c.constraint && c.constraint != th.true_term()) {
        flatten_conjunction(c.constraint, eqs);
    }
    std::unordered_set<TermVariable*> used_vars;
    for (TermVariable* v : c.vars) used_vars.insert(v);

    auto normalize_app = [&](const RelApp& app) -> RelApp {
        RelApp out;
        out.rel_id = app.rel_id;
        out.args.reserve(app.args.size());
        const auto& sorts = prob.rels[app.rel_id].arg_sorts;
        for (size_t i = 0; i < app.args.size(); ++i) {
            Term* arg = app.args[i];
            Sort* s = (i < sorts.size()) ? sorts[i] : arg->sort();
            TermVariable* fv = th.create_fresh_term_variable("v", s);
            used_vars.insert(fv);
            out.args.push_back(fv);
            if (arg != fv) {
                eqs.push_back(th.mk_eq(fv, arg));
            }
        }
        return out;
    };

    if (c.head.has_value()) {
        nc.clause.head = normalize_app(*c.head);
    }
    nc.clause.body.reserve(c.body.size());
    for (const RelApp& b : c.body) {
        nc.clause.body.push_back(normalize_app(b));
    }
    nc.clause.constraint = simplify_chc_term(th, mk_conj(th, eqs));
    prob.refresh_clause_vars(nc.clause);
    nc.is_normalized = true;
    return nc;
}

uint32_t ChcProblem::add_rel(FunctionSymbol* fn) {
    if (auto it = fn_to_rel.find(fn); it != fn_to_rel.end()) {
        return it->second;
    }
    uint32_t id = static_cast<uint32_t>(rels.size());
    RelSym rs;
    rs.id = id;
    rs.fn = fn;
    rs.name = std::string(fn->name());
    rs.arg_sorts.assign(fn->param_sorts().begin(), fn->param_sorts().end());
    rs.canonical_params.reserve(rs.arg_sorts.size());
    for (size_t i = 0; i < rs.arg_sorts.size(); ++i) {
        rs.canonical_params.push_back(
            th->create_fresh_term_variable("p_" + std::to_string(i), rs.arg_sorts[i]));
    }
    fn_to_rel[fn] = id;
    rels.push_back(std::move(rs));
    return id;
}

uint32_t ChcProblem::add_fresh_rel(std::string_view prefix, std::span<Sort* const> sorts) {
    FunctionSymbol* fn = th->get_or_create_fresh_aux_fun(
        prefix, sorts, th->bool_sort(),
        FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
    return add_rel(fn);
}

std::optional<uint32_t> ChcProblem::find_rel(const FunctionSymbol* fn) const {
    auto it = fn_to_rel.find(const_cast<FunctionSymbol*>(fn));
    if (it == fn_to_rel.end()) return std::nullopt;
    return it->second;
}

uint32_t ChcProblem::add_clause(HornClause c) {
    c.id = static_cast<uint32_t>(clauses.size());
    if (!c.constraint) c.constraint = th->true_term();
    refresh_clause_vars(c);
    clauses.push_back(std::move(c));
    return clauses.back().id;
}

void ChcProblem::refresh_clause_vars(HornClause& c) const {
    std::vector<TermVariable*> vs;
    if (c.head.has_value()) {
        for (Term* a : c.head->args) collect_free_vars_ordered(a, vs);
    }
    for (const RelApp& b : c.body) {
        for (Term* a : b.args) collect_free_vars_ordered(a, vs);
    }
    if (c.constraint) collect_free_vars_ordered(c.constraint, vs);
    c.vars = std::move(vs);
}

namespace {

bool problem_scan_terms(const ChcProblem& prob, const std::function<bool(const Term*)>& pred) {
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk;
    for (const HornClause& c : prob.clauses) {
        if (c.constraint) stk.push_back(c.constraint);
        if (c.head.has_value()) {
            for (Term* a : c.head->args) stk.push_back(a);
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) stk.push_back(a);
        }
    }
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (pred(t)) return true;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_lambda()) {
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
        }
    }
    return false;
}

} // namespace

bool ChcProblem::has_bv() const {
    for (const RelSym& r : rels) {
        for (Sort* s : r.arg_sorts) {
            if (sort_has_bv_rec(s)) return true;
        }
    }
    return problem_scan_terms(*this, [](const Term* t) { return sort_has_bv_rec(t->sort()); });
}

bool ChcProblem::has_arrays() const {
    for (const RelSym& r : rels) {
        for (Sort* s : r.arg_sorts) {
            if (sort_has_array_rec(s)) return true;
        }
    }
    return problem_scan_terms(*this, [](const Term* t) { return sort_has_array_rec(t->sort()); });
}

bool ChcProblem::has_datatypes() const {
    for (const RelSym& r : rels) {
        for (Sort* s : r.arg_sorts) {
            if (sort_has_dt_rec(s)) return true;
        }
    }
    return problem_scan_terms(*this, [](const Term* t) { return sort_has_dt_rec(t->sort()); });
}

bool ChcProblem::has_reals() const {
    for (const RelSym& r : rels) {
        for (Sort* s : r.arg_sorts) {
            if (sort_has_real_rec(s)) return true;
        }
    }
    return problem_scan_terms(*this, [](const Term* t) { return sort_has_real_rec(t->sort()); });
}

bool ChcProblem::has_ints() const {
    for (const RelSym& r : rels) {
        for (Sort* s : r.arg_sorts) {
            if (sort_has_int_rec(s)) return true;
        }
    }
    return problem_scan_terms(*this, [](const Term* t) { return sort_has_int_rec(t->sort()); });
}

bool ChcProblem::has_strings() const {
    for (const RelSym& r : rels) {
        for (Sort* s : r.arg_sorts) {
            if (sort_has_string_rec(s)) return true;
        }
    }
    return problem_scan_terms(*this, [](const Term* t) { return sort_has_string_rec(t->sort()); });
}

bool ChcProblem::has_quantifiers_in_constraints() const {
    for (const HornClause& c : clauses) {
        if (c.constraint && term_contains_quantifier(c.constraint)) return true;
    }
    return false;
}

bool ChcProblem::is_linear() const {
    for (const HornClause& c : clauses) {
        if (c.is_nonlinear()) return false;
    }
    return true;
}

bool ChcProblem::has_queries() const {
    for (const HornClause& c : clauses) {
        if (c.is_query()) return true;
    }
    return false;
}

// =========================================================================
// ChcSolution & ChcCounterexample
// =========================================================================

void ChcSolution::set(uint32_t rel_id, FunctionSymbol* fn,
                      std::vector<TermVariable*> params, Term* body) {
    RelInvariant inv{std::move(params), body};
    rel_invs[rel_id] = inv;
    if (fn) fn_invs[fn] = std::move(inv);
}

const RelInvariant* ChcSolution::find(uint32_t rel_id) const {
    auto it = rel_invs.find(rel_id);
    return it == rel_invs.end() ? nullptr : &it->second;
}

const RelInvariant* ChcSolution::find_by_fn(const FunctionSymbol* fn) const {
    auto it = fn_invs.find(const_cast<FunctionSymbol*>(fn));
    return it == fn_invs.end() ? nullptr : &it->second;
}

Term* ChcSolution::substitute_app(Theory& th, const ChcProblem& prob, const RelApp& app) const {
    const RelInvariant* inv = find(app.rel_id);
    if (!inv && app.rel_id < prob.rels.size() && prob.rels[app.rel_id].fn) {
        inv = find_by_fn(prob.rels[app.rel_id].fn);
    }
    if (!inv || !inv->body) return th.false_term();
    if (inv->params.empty() || app.args.empty()) return inv->body;
    std::unordered_map<TermVariable*, Term*> subst;
    size_t n = std::min(inv->params.size(), app.args.size());
    subst.reserve(n * 2 + 1);
    for (size_t i = 0; i < n; ++i) {
        subst[inv->params[i]] = app.args[i];
    }
    return substitute_term(th, inv->body, subst);
}

namespace {

std::string canonical_arg_name(size_t idx) {
    if (idx < 26) {
        return std::string(1, static_cast<char>('A' + idx));
    }
    return std::string(1, static_cast<char>('A' + (idx % 26))) + std::to_string(idx / 26);
}

// Rewrite `((_ divisible k) t)` -> `(= (mod t k) 0)` for portable SMT-LIB 2.6 model output.
Term* rewrite_divisible_to_mod(Theory& th, Term* root) {
    if (!root) return nullptr;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        Term* res = t;
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            auto ps = app->parameters();
            std::vector<Term*> nps;
            nps.reserve(ps.size());
            bool changed = false;
            for (Term* p : ps) {
                Term* np = go(p);
                if (np != p) changed = true;
                nps.push_back(np);
            }
            if (fs->name() == smtlib::DIVISIBLE && fs->indices().size() == 1 &&
                nps.size() == 1 && nps[0]->sort()->real_sort()->is_int_sort()) {
                std::string_view d_str = fs->indices()[0];
                bool all_digits = !d_str.empty();
                for (char ch : d_str) {
                    if (ch < '0' || ch > '9') { all_digits = false; break; }
                }
                if (all_digits) {
                    BigInt d{std::string(d_str)};
                    if (d > BigInt(0)) {
                        Sort* is = th.int_sort();
                        Sort* i2[2] = {is, is};
                        Term* mod_t = th.term(th.get_function(smtlib::MOD, i2),
                                              nps[0], th.numeral(d, is));
                        res = th.mk_eq(mod_t, th.numeral(0, is));
                        memo[t] = res;
                        return res;
                    }
                }
            }
            if (changed) {
                res = th.term(fs, nps);
            }
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            Term* nsub = go(q->subformula());
            if (nsub != q->subformula()) {
                res = th.quantified_formula(q->quantifier(), q->variables(), nsub);
            }
        } else if (t->is_annotated()) {
            auto* an = t->as_annot();
            Term* nsub = go(an->subterm());
            if (nsub != an->subterm()) {
                res = th.annotated_term(an->annotations(), nsub);
            }
        }
        memo[t] = res;
        return res;
    };
    return go(root);
}

} // namespace

std::string ChcSolution::format_model(Theory& th, const ChcProblem& prob) const {
    std::ostringstream os;
    os << "(\n";
    for (const RelSym& r : prob.rels) {
        if (!r.fn || r.fn->is_intern()) continue;
        const RelInvariant* inv = find(r.id);
        if (!inv) inv = find_by_fn(r.fn);

        std::vector<TermVariable*> clean_params;
        clean_params.reserve(r.arg_sorts.size());
        std::unordered_set<std::string> used_pnames;
        for (size_t i = 0; i < r.arg_sorts.size(); ++i) {
            std::string nm = canonical_arg_name(i);
            uint32_t suffix = 0;
            while (th.lookup_declared_fun(nm) || !used_pnames.insert(nm).second) {
                nm = canonical_arg_name(i) + "_" + std::to_string(suffix++);
            }
            clean_params.push_back(th.create_term_variable(nm, r.arg_sorts[i]));
        }
        Term* body = th.false_term();
        if (inv && inv->body) {
            std::unordered_map<TermVariable*, Term*> rename;
            size_t n = std::min(inv->params.size(), clean_params.size());
            for (size_t i = 0; i < n; ++i) rename[inv->params[i]] = clean_params[i];
            body = simplify_chc_term(th, substitute_term(th, inv->body, rename));
            body = rewrite_divisible_to_mod(th, body);
        }

        os << "  (define-fun " << print_term::quote_identifier(r.fn->name()) << " (";
        for (size_t i = 0; i < clean_params.size(); ++i) {
            if (i > 0) os << " ";
            os << "(" << print_term::quote_identifier(clean_params[i]->name()) << " "
               << clean_params[i]->sort()->to_string() << ")";
        }
        const bool use_let = (dag_size(body) > 32);
        os << ") Bool " << print_term::format_term(body, use_let) << ")\n";
    }
    os << ")";
    return os.str();
}

std::string ChcCounterexample::to_string(const ChcProblem& prob) const {
    if (!valid || nodes.empty()) return "(unsat)";
    std::ostringstream os;
    for (const CexNode& n : nodes) {
        os << n.id << ": ";
        if (!n.head_instance.has_value()) {
            os << "false";
        } else {
            const auto& rel = prob.rels[n.head_instance->rel_id];
            os << rel.name;
            if (!n.head_instance->args.empty()) {
                os << "(";
                for (size_t i = 0; i < n.head_instance->args.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << print_term::format_term(n.head_instance->args[i], false);
                }
                os << ")";
            }
        }
        if (!n.children.empty()) {
            os << " -> ";
            for (size_t i = 0; i < n.children.size(); ++i) {
                if (i > 0) os << ", ";
                os << n.children[i];
            }
        }
        os << "\n";
    }
    return os.str();
}

Term* ChcCounterexample::to_answer_term(Theory& th, const ChcProblem& prob) const {
    if (!valid || nodes.empty()) return th.true_term();
    // Build a well-typed ground conjunction of derived facts along the refutation DAG.
    std::vector<Term*> facts;
    for (const CexNode& n : nodes) {
        if (!n.head_instance.has_value()) continue;
        if (n.head_instance->rel_id >= prob.rels.size()) continue;
        FunctionSymbol* fn = prob.rels[n.head_instance->rel_id].fn;
        if (!fn || fn->is_intern()) continue;
        const auto& args = n.head_instance->args;
        if (args.size() != fn->num_params()) continue;
        bool sorts_ok = true;
        for (size_t i = 0; i < args.size(); ++i) {
            if (!args[i] ||
                !args[i]->sort()->real_sort()->equals_sort(fn->param_sorts()[i]->real_sort())) {
                sorts_ok = false;
                break;
            }
        }
        if (!sorts_ok) continue;
        facts.push_back(th.term(fn, args));
    }
    if (facts.empty()) return th.true_term();
    return mk_conj(th, facts);
}

namespace {

bool collect_cex_topo_order(const ChcCounterexample& cex,
                            const ChcProblem& prob,
                            std::vector<uint32_t>& out_order) {
    out_order.clear();
    if (!cex.valid || cex.nodes.empty() || cex.root >= cex.nodes.size()) return false;
    std::vector<uint8_t> color(cex.nodes.size(), 0);
    std::function<bool(uint32_t)> dfs = [&](uint32_t nid) -> bool {
        if (nid >= cex.nodes.size()) return false;
        if (color[nid] == 2) return true;
        if (color[nid] == 1) return false; // cycle
        color[nid] = 1;
        const CexNode& n = cex.nodes[nid];
        if (n.clause_id >= prob.clauses.size()) return false;
        for (uint32_t cid : n.children) {
            if (!dfs(cid)) return false;
        }
        color[nid] = 2;
        out_order.push_back(nid);
        return true;
    };
    return dfs(cex.root) && !out_order.empty();
}

Term* build_cex_conclusion(Theory& th, const ChcProblem& prob, const CexNode& n) {
    const HornClause& c = prob.clauses[n.clause_id];
    if (c.is_query()) {
        return th.false_term();
    }
    if (n.head_instance.has_value() && n.head_instance->rel_id < prob.rels.size()) {
        const RelSym& rel = prob.rels[n.head_instance->rel_id];
        if (rel.fn && n.head_instance->args.size() == rel.fn->num_params()) {
            bool sorts_ok = true;
            for (size_t i = 0; i < n.head_instance->args.size(); ++i) {
                Term* a = n.head_instance->args[i];
                if (!a || !a->sort()->real_sort()->equals_sort(rel.fn->param_sorts()[i]->real_sort())) {
                    sorts_ok = false;
                    break;
                }
            }
            if (sorts_ok) {
                return th.term(rel.fn, n.head_instance->args);
            }
        }
    }
    if (c.head.has_value() && c.head->rel_id < prob.rels.size()) {
        const RelSym& rel = prob.rels[c.head->rel_id];
        if (rel.fn && c.head->args.size() == rel.fn->num_params()) {
            return th.term(rel.fn, c.head->args);
        }
    }
    return th.false_term();
}

} // namespace

Term* ChcCounterexample::to_proof_term(Theory& th, const ChcProblem& prob) const {
    std::vector<uint32_t> order;
    if (!collect_cex_topo_order(*this, prob, order)) return nullptr;

    Sort* bool_s = th.bool_sort();
    Sort* b1[1] = {bool_s};
    FunctionSymbol* asserted_fn =
        th.get_or_create_instantiated_fun("asserted", {}, b1, bool_s, FunctionSymbol::INTERNAL);

    std::unordered_map<uint32_t, Term*> node_proof;
    node_proof.reserve(order.size() * 2 + 1);
    for (uint32_t nid : order) {
        const CexNode& n = nodes[nid];
        const HornClause& c = prob.clauses[n.clause_id];
        Term* clause_fml = c.to_smt_formula(th, prob);
        Term* leaf = th.term(asserted_fn, clause_fml);
        Term* concl = build_cex_conclusion(th, prob, n);

        std::vector<Term*> args;
        args.reserve(n.children.size() + 2);
        args.push_back(leaf);
        for (uint32_t cid : n.children) {
            auto it = node_proof.find(cid);
            if (it == node_proof.end() || !it->second) return nullptr;
            args.push_back(it->second);
        }
        args.push_back(concl);

        std::vector<Sort*> ps(args.size(), bool_s);
        FunctionSymbol* hr_fn =
            th.get_or_create_instantiated_fun("hyper-res", {}, ps, bool_s, FunctionSymbol::INTERNAL);
        node_proof[nid] = th.term(hr_fn, args);
    }
    auto rit = node_proof.find(root);
    return (rit != node_proof.end()) ? rit->second : nullptr;
}

std::string ChcCounterexample::format_proof(Theory& th,
                                            const ChcProblem& prob,
                                            bool use_cse) const {
    std::vector<uint32_t> order;
    if (!collect_cex_topo_order(*this, prob, order)) return "(unsat)";

    auto fmt_step = [&](uint32_t nid,
                        const std::unordered_map<uint32_t, std::string>& names) -> std::string {
        const CexNode& n = nodes[nid];
        const HornClause& c = prob.clauses[n.clause_id];
        Term* clause_fml = c.to_smt_formula(th, prob);
        Term* concl = build_cex_conclusion(th, prob, n);
        const bool clause_cse = use_cse && dag_size(clause_fml) > 32;
        const bool concl_cse = use_cse && dag_size(concl) > 32;

        std::ostringstream step;
        step << "(hyper-res (asserted " << print_term::format_term(clause_fml, clause_cse) << ")";
        for (uint32_t cid : n.children) {
            auto it = names.find(cid);
            step << " " << (it != names.end() ? it->second : "@p?");
        }
        step << " " << print_term::format_term(concl, concl_cse) << ")";
        return step.str();
    };

    if (order.size() == 1) {
        return fmt_step(order[0], {});
    }

    std::unordered_map<uint32_t, std::string> names;
    names.reserve(order.size() * 2 + 1);
    std::ostringstream os;
    os << "(let (";
    for (size_t i = 0; i + 1 < order.size(); ++i) {
        uint32_t nid = order[i];
        std::string pname = "@p" + std::to_string(i);
        if (i > 0) os << "\n      ";
        os << "(" << pname << " " << fmt_step(nid, names) << ")";
        names.emplace(nid, std::move(pname));
    }
    os << ")\n  " << fmt_step(order.back(), names) << ")";
    return os.str();
}

// =========================================================================
// BackTranslatorStack
// =========================================================================

ChcSolution BackTranslatorStack::translate_solution(Theory& th, ChcSolution sol) const {
    for (size_t i = stack_.size(); i-- > 0;) {
        sol = stack_[i]->translate_solution(th, sol);
    }
    return sol;
}

ChcCounterexample BackTranslatorStack::translate_cex(Theory& th, ChcCounterexample cex) const {
    for (size_t i = stack_.size(); i-- > 0;) {
        cex = stack_[i]->translate_cex(th, cex);
    }
    return cex;
}

} // namespace helix::chc
