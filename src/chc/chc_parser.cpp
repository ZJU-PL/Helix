#include "chc/chc_parser.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"

#include <algorithm>
#include <functional>
#include <optional>

namespace helix::chc {

Term* ChcParser::lower_match_terms(Theory& th, Term* root) {
    if (!root) return nullptr;
    return transform_term(th, root, [&](Term* cur) -> Term* {
        if (!cur || !cur->is_match()) return cur;
        auto* m = cur->as_match();
        Term* scrut = m->data_term();
        Sort* ds = scrut->sort()->real_sort();
        if (!ds->is_datatype_sort() || m->cases().empty()) return cur;
        SortSymbol* dsym = ds->symbol();
        Term* acc = nullptr;
        for (size_t ci = m->cases().size(); ci-- > 0;) {
            const auto& mc = m->cases()[ci];
            std::unordered_map<TermVariable*, Term*> subst;
            if (!mc.constructor) {
                if (mc.vars.size() == 1) subst[mc.vars[0]] = scrut;
                Term* body = substitute_term(th, mc.body, subst);
                acc = body;
            } else {
                // Find constructor index to build selector applications
                size_t ctor_idx = SIZE_MAX;
                const auto& ctors = dsym->dt_constructors();
                for (size_t k = 0; k < ctors.size(); ++k) {
                    if (ctors[k].name == mc.constructor->name()) {
                        ctor_idx = k;
                        break;
                    }
                }
                if (ctor_idx != SIZE_MAX) {
                    for (size_t si = 0; si < mc.vars.size() && si < ctors[ctor_idx].selectors.size(); ++si) {
                        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ctor_idx, si, ds->args());
                        subst[mc.vars[si]] = th.term(sel, scrut);
                    }
                }
                Term* body = substitute_term(th, mc.body, subst);
                if (!acc) {
                    acc = body;
                } else {
                    FunctionSymbol* tester = th.instantiate_dt_tester(dsym, mc.constructor->name(), ds);
                    acc = th.mk_ite(th.term(tester, scrut), body, acc);
                }
            }
        }
        return acc ? acc : cur;
    });
}

namespace {

bool contains_any_fun(const Term* root, const std::unordered_set<FunctionSymbol*>& funs) {
    if (!root || funs.empty()) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            if (funs.count(t->as_app()->function())) return true;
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

bool contains_any_rel(const Term* root, const std::unordered_set<FunctionSymbol*>& rel_funs) {
    return contains_any_fun(root, rel_funs);
}

bool term_has_fun_under_binder(const Term* root, const std::unordered_set<FunctionSymbol*>& funs) {
    if (!root || funs.empty()) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_quantified()) {
            if (contains_any_fun(t->as_quant()->subformula(), funs)) return true;
        } else if (t->is_lambda()) {
            if (contains_any_fun(t->as_lambda()->subterm(), funs)) return true;
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& c : t->as_match()->cases()) stk.push_back(c.body);
        }
    }
    return false;
}

bool is_rel_app(const Term* t, const std::unordered_set<FunctionSymbol*>& rel_funs) {
    return t && t->is_application() && rel_funs.count(t->as_app()->function()) != 0;
}

Term* alpha_freshen_quant(Theory& th, const QuantifiedFormula* q) {
    std::unordered_map<TermVariable*, Term*> subst;
    for (TermVariable* v : q->variables()) {
        subst[v] = th.create_fresh_term_variable(v->name(), v->sort());
    }
    return substitute_term(th, q->subformula(), subst);
}

// Convert short-circuiting Bool connectives guarding recursive calls into explicit ite forms
// so branch splitting preserves base-case termination (e.g. `(and (> n 0) (f (- n 1)))`).
Term* normalize_rec_guards(Theory& th, Term* root,
                           const std::unordered_set<FunctionSymbol*>& rec_set) {
    if (!root || rec_set.empty() || !contains_any_fun(root, rec_set)) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> go = [&](Term* cur) -> Term* {
        if (!cur || !contains_any_fun(cur, rec_set)) return cur;
        if (auto it = memo.find(cur); it != memo.end()) return it->second;
        Term* res = cur;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            auto ps = app->parameters();
            std::vector<Term*> nps;
            nps.reserve(ps.size());
            bool changed = false;
            for (Term* p : ps) {
                Term* np = go(p);
                if (np != p) changed = true;
                nps.push_back(np);
            }
            std::string_view fn = app->function()->name();
            if (cur->sort()->is_bool_sort() && !app->function()->is_uninterpreted()) {
                if (fn == smtlib::AND && nps.size() >= 2) {
                    std::vector<Term*> non_rec, has_rec;
                    for (Term* p : nps) {
                        if (contains_any_fun(p, rec_set)) has_rec.push_back(p);
                        else non_rec.push_back(p);
                    }
                    if (!non_rec.empty() && !has_rec.empty()) {
                        res = th.mk_ite(mk_conj(th, non_rec), mk_conj(th, has_rec), th.false_term());
                        memo[cur] = res;
                        return res;
                    }
                } else if (fn == smtlib::OR && nps.size() >= 2) {
                    std::vector<Term*> non_rec, has_rec;
                    for (Term* p : nps) {
                        if (contains_any_fun(p, rec_set)) has_rec.push_back(p);
                        else non_rec.push_back(p);
                    }
                    if (!non_rec.empty() && !has_rec.empty()) {
                        res = th.mk_ite(mk_disj(th, non_rec), th.true_term(), mk_disj(th, has_rec));
                        memo[cur] = res;
                        return res;
                    }
                } else if (fn == smtlib::IMPLIES && nps.size() >= 2) {
                    std::vector<Term*> disj;
                    disj.reserve(nps.size());
                    for (size_t i = 0; i + 1 < nps.size(); ++i) disj.push_back(th.mk_not(nps[i]));
                    disj.push_back(nps.back());
                    std::vector<Term*> non_rec, has_rec;
                    for (Term* p : disj) {
                        if (contains_any_fun(p, rec_set)) has_rec.push_back(p);
                        else non_rec.push_back(p);
                    }
                    if (!non_rec.empty() && !has_rec.empty()) {
                        res = th.mk_ite(mk_disj(th, non_rec), th.true_term(), mk_disj(th, has_rec));
                        memo[cur] = res;
                        return res;
                    }
                }
            }
            if (changed) {
                res = th.term(app->function(), nps);
            }
        }
        memo[cur] = res;
        return res;
    };
    return go(root);
}

// Find an ite(c, t, e) subterm whose condition c is free of splittable ites and whose
// then/else branch contains a recursive function call.
Term* find_splittable_ite(Term* root, const std::unordered_set<FunctionSymbol*>& rec_set) {
    if (!root || rec_set.empty() || !contains_any_fun(root, rec_set)) return nullptr;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::function<Term*(Term*)> go = [&](Term* cur) -> Term* {
        if (!cur || !vis.insert(cur).second) return nullptr;
        if (cur->is_quantified() || cur->is_lambda()) return nullptr;
        if (!contains_any_fun(cur, rec_set)) return nullptr;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            if (app->function()->name() == smtlib::ITE && app->num_params() == 3) {
                if (Term* ic = go(app->param(0))) return ic;
                if (contains_any_fun(app->param(1), rec_set) ||
                    contains_any_fun(app->param(2), rec_set)) {
                    return cur;
                }
                return nullptr;
            }
            for (Term* p : app->parameters()) {
                if (Term* r = go(p)) return r;
            }
        }
        return nullptr;
    };
    return go(root);
}

bool split_rec_ite_branches(Theory& th, Term* expr,
                            const std::unordered_set<FunctionSymbol*>& rec_set,
                            std::vector<std::pair<std::vector<Term*>, Term*>>& out_branches,
                            std::string& out_error,
                            size_t max_branches = 512) {
    out_branches.clear();
    std::vector<std::pair<std::vector<Term*>, Term*>> worklist;
    worklist.emplace_back(std::vector<Term*>{}, expr);
    while (!worklist.empty()) {
        auto [guards, cur] = std::move(worklist.back());
        worklist.pop_back();
        cur = normalize_rec_guards(th, cur, rec_set);
        Term* ite_node = find_splittable_ite(cur, rec_set);
        if (!ite_node) {
            out_branches.emplace_back(std::move(guards), simplify_chc_term(th, cur));
            continue;
        }
        if (out_branches.size() + worklist.size() >= max_branches) {
            out_error = "Recursive function body exceeds maximum branch split limit";
            return false;
        }
        auto* ite_app = ite_node->as_app();
        Term* cond = ite_app->param(0);
        Term* th_br = ite_app->param(1);
        Term* el_br = ite_app->param(2);
        Term* c_pos = simplify_chc_term(th, cond);
        Term* c_neg = simplify_chc_term(th, th.mk_not(cond));

        if (c_neg != th.false_term()) {
            std::vector<Term*> g2 = guards;
            if (c_neg != th.true_term()) g2.push_back(c_neg);
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> r2{{ite_node, el_br}};
            Term* e2 = substitute_terms_map(th, cur, r2);
            worklist.emplace_back(std::move(g2), e2);
        }
        if (c_pos != th.false_term()) {
            std::vector<Term*> g1 = std::move(guards);
            if (c_pos != th.true_term()) g1.push_back(c_pos);
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> r1{{ite_node, th_br}};
            Term* e1 = substitute_terms_map(th, cur, r1);
            worklist.emplace_back(std::move(g1), e1);
        }
    }
    return true;
}

// Bottom-up flattening of recursive function calls `g(a_1..a_m)` to fresh result variables `rc`
// plus body predicates `R_g(a_1..a_m, rc)`. Identical calls within the same clause are memoized.
Term* flatten_rec_calls(
    Theory& th,
    Term* root,
    const std::unordered_set<FunctionSymbol*>& rec_set,
    const std::unordered_map<FunctionSymbol*, uint32_t>& rec_to_rel,
    std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq>& call_cache,
    std::vector<RelApp>& out_body_atoms,
    std::string& out_error) {
    if (!root || rec_set.empty() || !contains_any_fun(root, rec_set)) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> go = [&](Term* cur) -> Term* {
        if (!cur) return nullptr;
        if (auto it = memo.find(cur); it != memo.end()) return it->second;
        if (!contains_any_fun(cur, rec_set)) {
            memo[cur] = cur;
            return cur;
        }
        switch (cur->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                memo[cur] = cur;
                return cur;
            case TermKind::Annotated: {
                Term* sub = go(cur->as_annot()->subterm());
                memo[cur] = sub;
                return sub;
            }
            case TermKind::Quantified:
            case TermKind::Lambda:
                out_error = "Recursive function call inside non-eliminable quantifier or lambda";
                return nullptr;
            case TermKind::Let:
            case TermKind::Match:
                out_error = "Unexpected let/match wrapping recursive function call";
                return nullptr;
            case TermKind::Application: {
                auto* app = cur->as_app();
                std::vector<Term*> new_args;
                new_args.reserve(app->num_params());
                bool changed = false;
                for (Term* p : app->parameters()) {
                    Term* np = go(p);
                    if (!np) return nullptr;
                    if (np != p) changed = true;
                    new_args.push_back(np);
                }
                Term* rebuilt = changed ? static_cast<Term*>(th.term(app->function(), new_args)) : cur;
                auto rit = rec_to_rel.find(app->function());
                if (rit != rec_to_rel.end()) {
                    if (auto cit = call_cache.find(rebuilt); cit != call_cache.end()) {
                        memo[cur] = cit->second;
                        return cit->second;
                    }
                    TermVariable* rv = th.create_fresh_term_variable("rc", app->function()->return_sort());
                    std::vector<Term*> rel_args = std::move(new_args);
                    rel_args.push_back(rv);
                    out_body_atoms.push_back(RelApp{rit->second, std::move(rel_args)});
                    call_cache[rebuilt] = rv;
                    memo[cur] = rv;
                    return rv;
                }
                memo[cur] = rebuilt;
                return rebuilt;
            }
        }
        return cur;
    };
    return go(root);
}

// Rewrites `(= (P ...) true)` -> `(P ...)`, `(distinct (P ...) true)` -> `(not (P ...))`,
// chained Bool equalities, and Bool equivalences involving relation symbols.
Term* normalize_bool_rel_eqs(Theory& th, Term* root,
                             const std::unordered_set<FunctionSymbol*>& rel_funs) {
    return transform_term(th, root, [&](Term* cur) -> Term* {
        if (!cur || !cur->is_application()) return cur;
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::EQUALS && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
            auto mk_bool_eq = [&](Term* a, Term* b) -> Term* {
                if (a == th.true_term()) return b;
                if (b == th.true_term()) return a;
                if (a == th.false_term()) return th.mk_not(b);
                if (b == th.false_term()) return th.mk_not(a);
                if (contains_any_rel(a, rel_funs) || contains_any_rel(b, rel_funs)) {
                    return th.mk_and(th.mk_implies(a, b), th.mk_implies(b, a));
                }
                return th.mk_eq(a, b);
            };
            if (ps.size() == 2) return mk_bool_eq(ps[0], ps[1]);
            if (contains_any_rel(cur, rel_funs)) {
                std::vector<Term*> parts;
                parts.reserve(ps.size() - 1);
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    parts.push_back(mk_bool_eq(ps[i], ps[i + 1]));
                }
                return mk_conj(th, parts);
            }
        }
        if (fn == smtlib::DISTINCT && ps.size() >= 2 && ps[0]->sort()->is_bool_sort() &&
            contains_any_rel(cur, rel_funs)) {
            if (ps.size() > 2) {
                // >2 distinct Bool values is impossible (pigeonhole over {true, false})
                return th.false_term();
            }
            if (ps[0] == th.true_term()) return th.mk_not(ps[1]);
            if (ps[1] == th.true_term()) return th.mk_not(ps[0]);
            if (ps[0] == th.false_term()) return ps[1];
            if (ps[1] == th.false_term()) return ps[0];
            return th.mk_and(th.mk_or(ps[0], ps[1]),
                             th.mk_or(th.mk_not(ps[0]), th.mk_not(ps[1])));
        }
        return cur;
    });
}

// Negation normal form with respect to formulas containing Horn relations or recursive functions.
// Pure background subformulas (containing NO relation or recursive symbols) are left untouched!
Term* to_rel_nnf(Theory& th, Term* f, bool negated,
                 const std::unordered_set<FunctionSymbol*>& rel_funs,
                 const std::unordered_set<FunctionSymbol*>& rec_funs) {
    f = strip_annotations(f);
    const bool has_rel = contains_any_rel(f, rel_funs);
    const bool has_rec = contains_any_fun(f, rec_funs);
    if (!has_rel && !has_rec) {
        // Soundly collapse vacuous universally-quantified background tautologies/contradictions
        // (such as `(forall (...) (=> ... true))` or `(not (exists (...) (and ... false)))`)
        // without stripping non-trivial quantified background axioms.
        Term* cur = f;
        bool cur_neg = negated;
        bool peeled = false;
        while (cur) {
            cur = strip_annotations(cur);
            if (cur->is_quantified()) {
                auto* q = cur->as_quant();
                if ((!cur_neg && q->is_forall()) || (cur_neg && q->is_exists())) {
                    cur = alpha_freshen_quant(th, q);
                    peeled = true;
                    continue;
                }
            } else if (cur->is_application() && cur->as_app()->function()->name() == smtlib::NOT &&
                       cur->as_app()->num_params() == 1) {
                cur = cur->as_app()->param(0);
                cur_neg = !cur_neg;
                peeled = true;
                continue;
            }
            break;
        }
        if (peeled) {
            Term* simp = simplify_chc_term(th, cur_neg ? th.mk_not(cur) : cur);
            if (simp == th.true_term() || simp == th.false_term()) {
                return simp;
            }
        }
        return negated ? th.mk_not(f) : f;
    }
    if (f->is_quantified()) {
        auto* q = f->as_quant();
        // Inside a positive clause context: forall is universal, negated exists is universal!
        if ((!negated && q->is_forall()) || (negated && q->is_exists())) {
            Term* body = alpha_freshen_quant(th, q);
            return to_rel_nnf(th, body, negated, rel_funs, rec_funs);
        }
        // Existential quantifier wrapping a relation/rec-fun in positive context (or forall in negative):
        // Keep quantifier so caller rejects cleanly as non-Horn / non-eliminable.
        return negated ? th.mk_not(f) : f;
    }
    if (f->is_application()) {
        auto* app = f->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (rel_funs.count(app->function())) {
            return negated ? th.mk_not(f) : f;
        }
        if (fn == smtlib::NOT && ps.size() == 1) {
            return to_rel_nnf(th, ps[0], !negated, rel_funs, rec_funs);
        }
        if (fn == smtlib::AND) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(to_rel_nnf(th, p, negated, rel_funs, rec_funs));
            return negated ? mk_disj(th, args) : mk_conj(th, args);
        }
        if (fn == smtlib::OR) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(to_rel_nnf(th, p, negated, rel_funs, rec_funs));
            return negated ? mk_conj(th, args) : mk_disj(th, args);
        }
        if (fn == smtlib::IMPLIES && ps.size() >= 2) {
            // (=> a1 a2 ... an b) <=> (or (not a1) ... (not an) b)
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                args.push_back(to_rel_nnf(th, ps[i], !negated, rel_funs, rec_funs));
            }
            args.push_back(to_rel_nnf(th, ps.back(), negated, rel_funs, rec_funs));
            return negated ? mk_conj(th, args) : mk_disj(th, args);
        }
        if (fn == smtlib::ITE && ps.size() == 3 && f->sort()->is_bool_sort()) {
            // ite(c, t, e) <=> (and (=> c t) (=> (not c) e))
            // not(ite(c, t, e)) <=> (and (=> c (not t)) (=> (not c) (not e)))
            Term* b1 = th.mk_implies(ps[0], negated ? th.mk_not(ps[1]) : ps[1]);
            Term* b2 = th.mk_implies(th.mk_not(ps[0]), negated ? th.mk_not(ps[2]) : ps[2]);
            return to_rel_nnf(th, th.mk_and(b1, b2), false, rel_funs, rec_funs);
        }
        if (fn == smtlib::XOR && ps.size() == 2) {
            Term* eqv = th.mk_and(th.mk_or(ps[0], ps[1]),
                                  th.mk_or(th.mk_not(ps[0]), th.mk_not(ps[1])));
            return to_rel_nnf(th, eqv, negated, rel_funs, rec_funs);
        }
    }
    return negated ? th.mk_not(f) : f;
}

// =========================================================================
// Horn-Safe Quantifier Lifting (Prenexing) & Local Exact Quantifier Elimination
// =========================================================================

bool extract_int_const(const Term* t, BigInt& out) {
    if (!t || !t->sort() || !t->sort()->real_sort()->is_int_sort()) return false;
    t = strip_annotations(const_cast<Term*>(t));
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->const_kind() == ConstantKind::RationalVal) {
            const Rational& r = c->rational();
            if (r.is_integral()) {
                out = r.numerator();
                return true;
            }
        }
        return false;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        BigInt sub;
        if (extract_int_const(t->as_app()->param(0), sub)) {
            out = -sub;
            return true;
        }
    }
    return false;
}

Term* mk_int_const(Theory& th, const BigInt& val) {
    Sort* is = th.int_sort();
    if (val < BigInt(0)) {
        Sort* i1[1] = {is};
        return th.term(th.get_function(smtlib::MINUS, i1), th.numeral(-val, is));
    }
    return th.numeral(val, is);
}

Term* mk_int_neg(Theory& th, Term* t) {
    BigInt c;
    if (extract_int_const(t, c)) return mk_int_const(th, -c);
    Sort* is = th.int_sort();
    Sort* i1[1] = {is};
    return simplify_chc_term(th, th.term(th.get_function(smtlib::MINUS, i1), t));
}

Term* mk_int_add(Theory& th, Term* a, Term* b) {
    BigInt ca, cb;
    bool ha = extract_int_const(a, ca);
    bool hb = extract_int_const(b, cb);
    if (ha && hb) return mk_int_const(th, ca + cb);
    if (ha && ca.is_zero()) return b;
    if (hb && cb.is_zero()) return a;
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    return simplify_chc_term(th, th.term(th.get_function(smtlib::PLUS, i2), a, b));
}

Term* mk_int_sub(Theory& th, Term* a, Term* b) {
    BigInt ca, cb;
    bool ha = extract_int_const(a, ca);
    bool hb = extract_int_const(b, cb);
    if (ha && hb) return mk_int_const(th, ca - cb);
    if (hb && cb.is_zero()) return a;
    if (ha && ca.is_zero()) return mk_int_neg(th, b);
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    return simplify_chc_term(th, th.term(th.get_function(smtlib::MINUS, i2), a, b));
}

Term* mk_int_mul_const(Theory& th, const BigInt& k, Term* t) {
    if (k.is_zero()) return mk_int_const(th, BigInt(0));
    if (k == BigInt(1)) return t;
    if (k == BigInt(-1)) return mk_int_neg(th, t);
    BigInt ct;
    if (extract_int_const(t, ct)) return mk_int_const(th, k * ct);
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    return simplify_chc_term(th, th.term(th.get_function(smtlib::MUL, i2), mk_int_const(th, k), t));
}

Term* mk_int_leq(Theory& th, Term* a, Term* b) {
    BigInt ca, cb;
    if (extract_int_const(a, ca) && extract_int_const(b, cb)) {
        return (ca <= cb) ? th.true_term() : th.false_term();
    }
    if (a == b) return th.true_term();
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    return simplify_chc_term(th, th.term(th.get_function(smtlib::LEQ, i2), a, b));
}

// Decompose an Int-sorted expression `expr` as `out_coeff * v + out_rest` where `v` does not
// appear in `out_rest`. Returns false if `expr` is nonlinear or uses unsupported ops on `v`.
bool decompose_linear_int_var(Theory& th,
                              Term* expr,
                              const TermVariable* v,
                              BigInt& out_coeff,
                              Term*& out_rest) {
    if (!expr || !expr->sort() || !expr->sort()->real_sort()->is_int_sort()) return false;
    expr = strip_annotations(expr);
    if (!term_contains_var(expr, v)) {
        out_coeff = BigInt(0);
        out_rest = expr;
        return true;
    }
    if (expr == v) {
        out_coeff = BigInt(1);
        out_rest = mk_int_const(th, BigInt(0));
        return true;
    }
    if (!expr->is_application()) return false;
    auto* app = expr->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();

    if (fn == smtlib::PLUS && !ps.empty()) {
        BigInt sum_c(0);
        Term* sum_r = mk_int_const(th, BigInt(0));
        for (Term* p : ps) {
            BigInt pc(0);
            Term* pr = nullptr;
            if (!decompose_linear_int_var(th, p, v, pc, pr)) return false;
            sum_c = sum_c + pc;
            sum_r = mk_int_add(th, sum_r, pr);
        }
        out_coeff = std::move(sum_c);
        out_rest = sum_r;
        return true;
    }
    if (fn == smtlib::MINUS && !ps.empty()) {
        if (ps.size() == 1) {
            BigInt pc(0);
            Term* pr = nullptr;
            if (!decompose_linear_int_var(th, ps[0], v, pc, pr)) return false;
            out_coeff = -pc;
            out_rest = mk_int_neg(th, pr);
            return true;
        }
        BigInt sum_c(0);
        Term* sum_r = nullptr;
        if (!decompose_linear_int_var(th, ps[0], v, sum_c, sum_r)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            BigInt pc(0);
            Term* pr = nullptr;
            if (!decompose_linear_int_var(th, ps[i], v, pc, pr)) return false;
            sum_c = sum_c - pc;
            sum_r = mk_int_sub(th, sum_r, pr);
        }
        out_coeff = std::move(sum_c);
        out_rest = sum_r;
        return true;
    }
    if (fn == smtlib::MUL && ps.size() >= 2) {
        BigInt const_prod(1);
        size_t var_idx = SIZE_MAX;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (term_contains_var(ps[i], v)) {
                if (var_idx != SIZE_MAX) return false; // nonlinear (v * v)
                var_idx = i;
            } else {
                BigInt k;
                if (!extract_int_const(ps[i], k)) return false; // non-constant multiplier
                const_prod = const_prod * k;
            }
        }
        if (var_idx == SIZE_MAX) return false;
        BigInt vc(0);
        Term* vr = nullptr;
        if (!decompose_linear_int_var(th, ps[var_idx], v, vc, vr)) return false;
        out_coeff = const_prod * vc;
        out_rest = mk_int_mul_const(th, const_prod, vr);
        return true;
    }
    return false;
}

enum class LinRelOp : uint8_t { Eq, Distinct, Leq, Lt, Geq, Gt };

bool classify_bin_int_relop(const ApplicationTerm* app, LinRelOp& out_op) {
    if (!app || app->num_params() != 2) return false;
    Term* lhs = app->param(0);
    Term* rhs = app->param(1);
    if (!lhs->sort() || !rhs->sort() ||
        !lhs->sort()->real_sort()->is_int_sort() ||
        !rhs->sort()->real_sort()->is_int_sort()) {
        return false;
    }
    std::string_view fn = app->function()->name();
    if (fn == smtlib::EQUALS) { out_op = LinRelOp::Eq; return true; }
    if (fn == smtlib::DISTINCT) { out_op = LinRelOp::Distinct; return true; }
    if (fn == smtlib::LEQ) { out_op = LinRelOp::Leq; return true; }
    if (fn == smtlib::LT) { out_op = LinRelOp::Lt; return true; }
    if (fn == smtlib::GEQ) { out_op = LinRelOp::Geq; return true; }
    if (fn == smtlib::GT) { out_op = LinRelOp::Gt; return true; }
    return false;
}

Term* mk_bin_int_relop(Theory& th, LinRelOp op, Term* a, Term* b) {
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    switch (op) {
        case LinRelOp::Eq: return simplify_chc_term(th, th.mk_eq(a, b));
        case LinRelOp::Distinct: return simplify_chc_term(th, th.mk_not(th.mk_eq(a, b)));
        case LinRelOp::Leq: return mk_int_leq(th, a, b);
        case LinRelOp::Lt: return simplify_chc_term(th, th.term(th.get_function(smtlib::LT, i2), a, b));
        case LinRelOp::Geq: return simplify_chc_term(th, th.term(th.get_function(smtlib::GEQ, i2), a, b));
        case LinRelOp::Gt: return simplify_chc_term(th, th.term(th.get_function(smtlib::GT, i2), a, b));
    }
    return th.true_term();
}

// Analyze a literal `lit` containing Int variable `v` into exact unit-coefficient bounds:
//   - If `v` cancels out (`0 * v op rhs`), sets `out_v_cancelled = true` and `out_vfree_term`.
//   - Otherwise requires `|coeff| == 1` and populates `out_lo` (`lo <= v`), `out_hi` (`v <= hi`),
//     and/or `out_neq` (`v != neq`). Returns false if not a unit linear Int comparison on `v`.
bool analyze_unit_int_lit(Theory& th,
                          Term* lit,
                          const TermVariable* v,
                          bool& out_v_cancelled,
                          Term*& out_vfree_term,
                          std::optional<Term*>& out_lo,
                          std::optional<Term*>& out_hi,
                          std::optional<Term*>& out_neq) {
    out_v_cancelled = false;
    out_vfree_term = nullptr;
    out_lo.reset();
    out_hi.reset();
    out_neq.reset();

    bool neg = false;
    Term* cur = strip_annotations(lit);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::NOT &&
           cur->as_app()->num_params() == 1) {
        neg = !neg;
        cur = strip_annotations(cur->as_app()->param(0));
    }
    if (!cur || !cur->is_application()) return false;
    LinRelOp op;
    if (!classify_bin_int_relop(cur->as_app(), op)) return false;

    BigInt cL(0), cR(0);
    Term* rL = nullptr;
    Term* rR = nullptr;
    if (!decompose_linear_int_var(th, cur->as_app()->param(0), v, cL, rL)) return false;
    if (!decompose_linear_int_var(th, cur->as_app()->param(1), v, cR, rR)) return false;

    BigInt coeff = cL - cR;
    Term* rhs_term = mk_int_sub(th, rR, rL); // represents `coeff * v <op> rhs_term`

    if (coeff.is_zero()) {
        Term* cmp = mk_bin_int_relop(th, op, mk_int_const(th, BigInt(0)), rhs_term);
        out_v_cancelled = true;
        out_vfree_term = neg ? simplify_chc_term(th, th.mk_not(cmp)) : cmp;
        return true;
    }
    if (coeff != BigInt(1) && coeff != BigInt(-1)) return false;

    Term* bound = rhs_term;
    if (coeff == BigInt(-1)) {
        bound = mk_int_neg(th, rhs_term);
        if (op == LinRelOp::Leq) op = LinRelOp::Geq;
        else if (op == LinRelOp::Geq) op = LinRelOp::Leq;
        else if (op == LinRelOp::Lt) op = LinRelOp::Gt;
        else if (op == LinRelOp::Gt) op = LinRelOp::Lt;
    }

    if (neg) {
        switch (op) {
            case LinRelOp::Eq: op = LinRelOp::Distinct; break;
            case LinRelOp::Distinct: op = LinRelOp::Eq; break;
            case LinRelOp::Leq: op = LinRelOp::Gt; break;
            case LinRelOp::Lt: op = LinRelOp::Geq; break;
            case LinRelOp::Geq: op = LinRelOp::Lt; break;
            case LinRelOp::Gt: op = LinRelOp::Leq; break;
        }
    }

    // Now the literal is exactly `v <op> bound` (positive!).
    switch (op) {
        case LinRelOp::Leq:
            out_hi = bound;
            break;
        case LinRelOp::Lt:
            out_hi = mk_int_sub(th, bound, mk_int_const(th, BigInt(1)));
            break;
        case LinRelOp::Geq:
            out_lo = bound;
            break;
        case LinRelOp::Gt:
            out_lo = mk_int_add(th, bound, mk_int_const(th, BigInt(1)));
            break;
        case LinRelOp::Eq:
            out_lo = bound;
            out_hi = bound;
            break;
        case LinRelOp::Distinct:
            out_neq = bound;
            break;
    }
    return true;
}

// Expand chained comparisons `(<= a b c)` / `(= a b c)` / `(distinct a b c)` mentioning any
// variable in `target_vars` into binary conjunctions so DER / range / unit-FM see every pair.
Term* expand_chained_comparisons(Theory& th,
                                 Term* root,
                                 const std::unordered_set<TermVariable*>& target_vars) {
    if (!root || target_vars.empty()) return root;
    auto mentions_any = [&](const Term* t) -> bool {
        for (TermVariable* fv : t->free_vars()) {
            if (target_vars.count(fv)) return true;
        }
        return false;
    };
    return transform_term(th, root, [&](Term* cur) -> Term* {
        if (!cur || !cur->is_application()) return cur;
        auto* app = cur->as_app();
        auto ps = app->parameters();
        if (ps.size() <= 2) return cur;
        if (!mentions_any(cur)) return cur;
        std::string_view fn = app->function()->name();
        if (fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
            fn == smtlib::GT || fn == smtlib::EQUALS) {
            std::vector<Term*> parts;
            parts.reserve(ps.size() - 1);
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                if (fn == smtlib::EQUALS) {
                    parts.push_back(th.mk_eq(ps[i], ps[i + 1]));
                } else {
                    Sort* s2[2] = {ps[i]->sort(), ps[i + 1]->sort()};
                    parts.push_back(th.term(th.get_function(fn, s2), ps[i], ps[i + 1]));
                }
            }
            return mk_conj(th, parts);
        }
        if (fn == smtlib::DISTINCT && ps.size() <= 8) {
            std::vector<Term*> parts;
            parts.reserve((ps.size() * (ps.size() - 1)) / 2);
            for (size_t i = 0; i < ps.size(); ++i) {
                for (size_t j = i + 1; j < ps.size(); ++j) {
                    parts.push_back(th.mk_not(th.mk_eq(ps[i], ps[j])));
                }
            }
            return mk_conj(th, parts);
        }
        return cur;
    });
}

void flatten_conj_signed(Theory& th, Term* f, bool neg, std::vector<Term*>& out) {
    if (!f) return;
    f = strip_annotations(f);
    if (f->is_application()) {
        auto* app = f->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::NOT && ps.size() == 1) {
            flatten_conj_signed(th, ps[0], !neg, out);
            return;
        }
        if (!neg && fn == smtlib::AND) {
            for (Term* p : ps) flatten_conj_signed(th, p, false, out);
            return;
        }
        if (neg && fn == smtlib::OR) {
            for (Term* p : ps) flatten_conj_signed(th, p, true, out);
            return;
        }
        if (neg && fn == smtlib::IMPLIES && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) flatten_conj_signed(th, ps[i], false, out);
            flatten_conj_signed(th, ps.back(), true, out);
            return;
        }
    }
    out.push_back(neg ? th.mk_not(f) : f);
}

void flatten_disj_signed(Theory& th, Term* f, bool neg, std::vector<Term*>& out) {
    if (!f) return;
    f = strip_annotations(f);
    if (f->is_application()) {
        auto* app = f->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::NOT && ps.size() == 1) {
            flatten_disj_signed(th, ps[0], !neg, out);
            return;
        }
        if (!neg && fn == smtlib::OR) {
            for (Term* p : ps) flatten_disj_signed(th, p, false, out);
            return;
        }
        if (!neg && fn == smtlib::IMPLIES && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) flatten_disj_signed(th, ps[i], true, out);
            flatten_disj_signed(th, ps.back(), false, out);
            return;
        }
        if (neg && fn == smtlib::AND) {
            for (Term* p : ps) flatten_disj_signed(th, p, true, out);
            return;
        }
    }
    out.push_back(neg ? th.mk_not(f) : f);
}

void update_const_int_bounds_from_lit(Theory& th,
                                      Term* positive_lit,
                                      const TermVariable* v,
                                      std::optional<BigInt>& lo,
                                      std::optional<BigInt>& hi) {
    bool cancelled = false;
    Term* vfree = nullptr;
    std::optional<Term*> tlo, thi, tneq;
    if (!analyze_unit_int_lit(th, positive_lit, v, cancelled, vfree, tlo, thi, tneq) || cancelled) {
        return;
    }
    if (tlo.has_value()) {
        BigInt c;
        if (extract_int_const(*tlo, c)) {
            if (!lo.has_value() || c > *lo) lo = c;
        }
    }
    if (thi.has_value()) {
        BigInt c;
        if (extract_int_const(*thi, c)) {
            if (!hi.has_value() || c < *hi) hi = c;
        }
    }
}

bool can_unit_fm_elim_var_rec(Theory& th, Term* cur, const TermVariable* v) {
    if (!cur) return true;
    cur = strip_annotations(cur);
    if (!term_contains_var(cur, v)) return true;
    if (cur->is_quantified() || cur->is_lambda() || cur->is_match() || cur->is_let()) return false;
    if (!cur->is_application()) return false;
    auto* app = cur->as_app();
    std::string_view fn = app->function()->name();
    auto ps = app->parameters();
    if (fn == smtlib::NOT || fn == smtlib::AND || fn == smtlib::OR || fn == smtlib::IMPLIES ||
        (fn == smtlib::ITE && cur->sort()->is_bool_sort()) ||
        (fn == smtlib::XOR && ps.size() == 2) ||
        ((fn == smtlib::EQUALS || fn == smtlib::DISTINCT) && ps.size() == 2 &&
         ps[0]->sort()->is_bool_sort())) {
        for (Term* p : ps) {
            if (!can_unit_fm_elim_var_rec(th, p, v)) return false;
        }
        return true;
    }
    bool cancelled = false;
    Term* vfree = nullptr;
    std::optional<Term*> lo, hi, neq;
    return analyze_unit_int_lit(th, cur, v, cancelled, vfree, lo, hi, neq);
}

bool to_var_dnf(Theory& th,
                Term* cur,
                const TermVariable* v,
                bool neg,
                std::vector<std::vector<Term*>>& out_cubes,
                size_t max_cubes) {
    cur = strip_annotations(cur);
    if (!term_contains_var(cur, v)) {
        out_cubes.push_back({neg ? th.mk_not(cur) : cur});
        return out_cubes.size() <= max_cubes;
    }
    auto combine_conj = [&](std::span<Term* const> parts, std::span<const uint8_t> negs) -> bool {
        std::vector<std::vector<Term*>> acc(1);
        for (size_t i = 0; i < parts.size(); ++i) {
            std::vector<std::vector<Term*>> sub;
            if (!to_var_dnf(th, parts[i], v, negs[i] != 0, sub, max_cubes)) return false;
            std::vector<std::vector<Term*>> next;
            if (acc.size() * sub.size() > max_cubes) return false;
            next.reserve(acc.size() * sub.size());
            for (const auto& a : acc) {
                for (const auto& b : sub) {
                    std::vector<Term*> merged = a;
                    merged.insert(merged.end(), b.begin(), b.end());
                    next.push_back(std::move(merged));
                }
            }
            acc = std::move(next);
        }
        for (auto& c : acc) out_cubes.push_back(std::move(c));
        return out_cubes.size() <= max_cubes;
    };

    if (cur->is_application()) {
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::NOT && ps.size() == 1) {
            return to_var_dnf(th, ps[0], v, !neg, out_cubes, max_cubes);
        }
        if ((!neg && fn == smtlib::AND) || (neg && fn == smtlib::OR)) {
            std::vector<uint8_t> ns(ps.size(), neg ? 1u : 0u);
            return combine_conj(ps, ns);
        }
        if ((!neg && fn == smtlib::OR) || (neg && fn == smtlib::AND)) {
            for (Term* p : ps) {
                if (!to_var_dnf(th, p, v, neg, out_cubes, max_cubes)) return false;
            }
            return true;
        }
        if (fn == smtlib::IMPLIES && ps.size() >= 2) {
            if (!neg) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!to_var_dnf(th, ps[i], v, true, out_cubes, max_cubes)) return false;
                }
                return to_var_dnf(th, ps.back(), v, false, out_cubes, max_cubes);
            }
            std::vector<uint8_t> ns(ps.size(), 0u);
            ns.back() = 1u;
            return combine_conj(ps, ns);
        }
        if (fn == smtlib::ITE && ps.size() == 3 && cur->sort()->is_bool_sort()) {
            const uint8_t nval = neg ? 1u : 0u;
            Term* b1[2] = {ps[0], ps[1]};
            uint8_t n1[2] = {0u, nval};
            if (!combine_conj(b1, n1)) return false;
            Term* b2[2] = {ps[0], ps[2]};
            uint8_t n2[2] = {1u, nval};
            return combine_conj(b2, n2);
        }
        if (((fn == smtlib::EQUALS || fn == smtlib::DISTINCT || fn == smtlib::XOR) &&
             ps.size() == 2 && ps[0]->sort()->is_bool_sort())) {
            const bool is_eq = (fn == smtlib::EQUALS) ? !neg : neg;
            Term* pair[2] = {ps[0], ps[1]};
            if (is_eq) {
                uint8_t n1[2] = {0u, 0u};
                uint8_t n2[2] = {1u, 1u};
                return combine_conj(pair, n1) && combine_conj(pair, n2);
            }
            uint8_t n1[2] = {0u, 1u};
            uint8_t n2[2] = {1u, 0u};
            return combine_conj(pair, n1) && combine_conj(pair, n2);
        }
    }

    out_cubes.push_back({neg ? th.mk_not(cur) : cur});
    return out_cubes.size() <= max_cubes;
}

// Exact single-variable Presburger elimination over `Int` when `v` only appears linearly with
// unit coefficients (±1) inside integer comparisons (no div/mod/uninterp/non-unit coeff).
// Returns nullptr if not applicable or budget exceeded.
Term* try_unit_fm_elim_int_var(Theory& th, Term* body, TermVariable* v, bool is_forall) {
    if (!body || !v || !v->sort()->real_sort()->is_int_sort()) return nullptr;
    if (term_contains_quantifier(body) || dag_size(body) > 128) return nullptr;
    Term* work = is_forall ? th.mk_not(body) : body;
    if (!can_unit_fm_elim_var_rec(th, work, v)) return nullptr;

    constexpr size_t kMaxCubes = 24;
    constexpr size_t kMaxPairs = 64;
    std::vector<std::vector<Term*>> cubes;
    if (!to_var_dnf(th, work, v, /*neg=*/false, cubes, kMaxCubes)) return nullptr;

    std::vector<Term*> out_disj;
    out_disj.reserve(cubes.size());
    size_t expanded_cubes = 0;

    for (const auto& cube : cubes) {
        std::vector<Term*> vfree;
        std::vector<Term*> base_lo;
        std::vector<Term*> base_hi;
        std::vector<Term*> neqs;

        for (Term* lit : cube) {
            if (!term_contains_var(lit, v)) {
                vfree.push_back(lit);
                continue;
            }
            bool cancelled = false;
            Term* vf = nullptr;
            std::optional<Term*> lo, hi, neq;
            if (!analyze_unit_int_lit(th, lit, v, cancelled, vf, lo, hi, neq)) return nullptr;
            if (cancelled) {
                vfree.push_back(vf);
                continue;
            }
            if (lo.has_value()) base_lo.push_back(*lo);
            if (hi.has_value()) base_hi.push_back(*hi);
            if (neq.has_value()) neqs.push_back(*neq);
        }

        if (neqs.size() > 2) return nullptr;
        const size_t nmasks = size_t{1} << neqs.size();
        for (size_t mask = 0; mask < nmasks; ++mask) {
            if (++expanded_cubes > kMaxCubes) return nullptr;
            std::vector<Term*> los = base_lo;
            std::vector<Term*> hiss = base_hi;
            for (size_t bi = 0; bi < neqs.size(); ++bi) {
                if ((mask >> bi) & 1u) {
                    los.push_back(mk_int_add(th, neqs[bi], mk_int_const(th, BigInt(1))));
                } else {
                    hiss.push_back(mk_int_sub(th, neqs[bi], mk_int_const(th, BigInt(1))));
                }
            }
            if (los.size() * hiss.size() > kMaxPairs) return nullptr;
            std::vector<Term*> parts = vfree;
            parts.reserve(vfree.size() + los.size() * hiss.size());
            for (Term* l : los) {
                for (Term* u : hiss) {
                    parts.push_back(mk_int_leq(th, l, u));
                }
            }
            Term* ec = simplify_chc_term(th, mk_conj(th, parts));
            if (ec == th.true_term()) {
                return is_forall ? th.false_term() : th.true_term();
            }
            if (ec != th.false_term()) out_disj.push_back(ec);
        }
    }

    Term* exists_res = simplify_chc_term(th, mk_disj(th, out_disj));
    return is_forall ? simplify_chc_term(th, th.mk_not(exists_res)) : exists_res;
}

// Stage A: Exact equivalence-preserving local quantifier elimination (`res <=> f` in ALL polarities).
// Handles vacuous variables, all-sort DER (one-point equality), small Bool case splits,
// small constant-bounded Int ranges, exact LRA QE, and exact unit-coefficient LIA FM.
Term* simplify_local_quantifiers(Theory& th, Term* f) {
    if (!f) return nullptr;
    f = strip_annotations(f);
    if (!term_contains_quantifier(f)) return f;

    if (f->is_application()) {
        auto* app = f->as_app();
        bool changed = false;
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            Term* np = simplify_local_quantifiers(th, p);
            if (np != p) changed = true;
            nps.push_back(np);
        }
        return changed ? simplify_chc_term(th, th.term(app->function(), nps)) : f;
    }

    if (!f->is_quantified()) return f;

    auto* q = f->as_quant();
    const bool is_forall = q->is_forall();
    const int qkind = q->quantifier();
    Term* body = simplify_chc_term(th, simplify_local_quantifiers(th, q->subformula()));
    std::vector<TermVariable*> rem(q->variables().begin(), q->variables().end());

    auto drop_unused = [&]() {
        rem.erase(std::remove_if(rem.begin(), rem.end(),
                                 [&](TermVariable* v) { return !term_contains_var(body, v); }),
                  rem.end());
    };
    drop_unused();
    if (rem.empty()) return body;

    {
        std::unordered_set<TermVariable*> rset(rem.begin(), rem.end());
        body = simplify_chc_term(th, expand_chained_comparisons(th, body, rset));
        drop_unused();
        if (rem.empty()) return body;
    }

    uint32_t bool_splits = 0;
    bool progress = true;
    while (progress && !rem.empty()) {
        progress = false;

        // 1. Destructive Equality Resolution (DER) / One-Point Rule for ALL sorts
        {
            std::unordered_set<TermVariable*> rset(rem.begin(), rem.end());
            std::vector<Term*> parts;
            if (is_forall) flatten_disj_signed(th, body, false, parts);
            else flatten_conj_signed(th, body, false, parts);

            for (size_t idx = 0; idx < parts.size(); ++idx) {
                Term* p = strip_annotations(parts[idx]);
                TermVariable* elim_v = nullptr;
                Term* repl = nullptr;

                if (!is_forall) {
                    // exists: `v`, `(not v)`, `(= v t)`, `(= t v)`
                    if (p->is_variable() && p->sort()->is_bool_sort() && rset.count(p->as_var())) {
                        elim_v = p->as_var();
                        repl = th.true_term();
                    } else if (p->is_application() && p->as_app()->function()->name() == smtlib::NOT &&
                               p->as_app()->num_params() == 1 &&
                               strip_annotations(p->as_app()->param(0))->is_variable() &&
                               rset.count(strip_annotations(p->as_app()->param(0))->as_var())) {
                        elim_v = strip_annotations(p->as_app()->param(0))->as_var();
                        repl = th.false_term();
                    } else if (p->is_application() &&
                               p->as_app()->function()->name() == smtlib::EQUALS &&
                               p->as_app()->num_params() == 2) {
                        Term* a = strip_annotations(p->as_app()->param(0));
                        Term* b = strip_annotations(p->as_app()->param(1));
                        if (a->is_variable() && rset.count(a->as_var()) &&
                            !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                            elim_v = a->as_var();
                            repl = b;
                        } else if (b->is_variable() && rset.count(b->as_var()) &&
                                   !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                            elim_v = b->as_var();
                            repl = a;
                        }
                    }
                } else {
                    // forall: `(not v)` => v=true, `v` => v=false, `(not (= v t))` / `(distinct v t)` => v=t
                    if (p->is_variable() && p->sort()->is_bool_sort() && rset.count(p->as_var())) {
                        elim_v = p->as_var();
                        repl = th.false_term();
                    } else if (p->is_application() && p->as_app()->function()->name() == smtlib::NOT &&
                               p->as_app()->num_params() == 1) {
                        Term* inner = strip_annotations(p->as_app()->param(0));
                        if (inner->is_variable() && inner->sort()->is_bool_sort() &&
                            rset.count(inner->as_var())) {
                            elim_v = inner->as_var();
                            repl = th.true_term();
                        } else if (inner->is_application() &&
                                   inner->as_app()->function()->name() == smtlib::EQUALS &&
                                   inner->as_app()->num_params() == 2) {
                            Term* a = strip_annotations(inner->as_app()->param(0));
                            Term* b = strip_annotations(inner->as_app()->param(1));
                            if (a->is_variable() && rset.count(a->as_var()) &&
                                !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                                elim_v = a->as_var();
                                repl = b;
                            } else if (b->is_variable() && rset.count(b->as_var()) &&
                                       !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                                elim_v = b->as_var();
                                repl = a;
                            }
                        }
                    } else if (p->is_application() &&
                               p->as_app()->function()->name() == smtlib::DISTINCT &&
                               p->as_app()->num_params() == 2) {
                        Term* a = strip_annotations(p->as_app()->param(0));
                        Term* b = strip_annotations(p->as_app()->param(1));
                        if (a->is_variable() && rset.count(a->as_var()) &&
                            !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                            elim_v = a->as_var();
                            repl = b;
                        } else if (b->is_variable() && rset.count(b->as_var()) &&
                                   !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                            elim_v = b->as_var();
                            repl = a;
                        }
                    }
                }

                if (elim_v && repl) {
                    std::unordered_map<TermVariable*, Term*> sm{{elim_v, repl}};
                    std::vector<Term*> next;
                    next.reserve(parts.size() - 1);
                    for (size_t j = 0; j < parts.size(); ++j) {
                        if (j == idx) continue;
                        next.push_back(substitute_term(th, parts[j], sm));
                    }
                    body = simplify_chc_term(th, is_forall ? mk_disj(th, next) : mk_conj(th, next));
                    rem.erase(std::remove(rem.begin(), rem.end(), elim_v), rem.end());
                    drop_unused();
                    progress = true;
                    break;
                }
            }
            if (progress) continue;
        }

        // 2. Small Bool-sorted quantifier case split (exact for all theories)
        if (bool_splits < 4u && dag_size(body) <= 256) {
            TermVariable* bv = nullptr;
            for (TermVariable* v : rem) {
                if (v->sort()->real_sort()->is_bool_sort()) { bv = v; break; }
            }
            if (bv) {
                std::unordered_map<TermVariable*, Term*> mt{{bv, th.true_term()}};
                std::unordered_map<TermVariable*, Term*> mf{{bv, th.false_term()}};
                Term* bt = simplify_chc_term(th, substitute_term(th, body, mt));
                Term* bf = simplify_chc_term(th, substitute_term(th, body, mf));
                body = simplify_chc_term(th, is_forall ? th.mk_and(bt, bf) : th.mk_or(bt, bf));
                rem.erase(std::remove(rem.begin(), rem.end(), bv), rem.end());
                drop_unused();
                ++bool_splits;
                progress = true;
                continue;
            }
        }

        // 3. Finite constant-bounded Integer range expansion (e.g. `forall i. 0 <= i < 4 => ...`)
        if (dag_size(body) <= 256) {
            std::vector<Term*> parts;
            if (is_forall) flatten_disj_signed(th, body, false, parts);
            else flatten_conj_signed(th, body, false, parts);

            for (TermVariable* v : rem) {
                if (!v->sort()->real_sort()->is_int_sort()) continue;
                std::optional<BigInt> lo, hi;
                for (Term* p : parts) {
                    Term* guard = is_forall ? th.mk_not(p) : p;
                    update_const_int_bounds_from_lit(th, guard, v, lo, hi);
                }
                if (lo.has_value() && hi.has_value()) {
                    if (*hi < *lo) {
                        return is_forall ? th.true_term() : th.false_term();
                    }
                    BigInt span = *hi - *lo;
                    if (span <= BigInt(15)) {
                        std::vector<Term*> insts;
                        for (BigInt cur_val = *lo; cur_val <= *hi; cur_val = cur_val + BigInt(1)) {
                            std::unordered_map<TermVariable*, Term*> sm{{v, mk_int_const(th, cur_val)}};
                            insts.push_back(simplify_chc_term(th, substitute_term(th, body, sm)));
                        }
                        body = simplify_chc_term(th, is_forall ? mk_conj(th, insts) : mk_disj(th, insts));
                        rem.erase(std::remove(rem.begin(), rem.end(), v), rem.end());
                        drop_unused();
                        progress = true;
                        break;
                    }
                }
            }
            if (progress) continue;
        }

        // 4. Exact LRA quantifier elimination (via mbp::eliminate_lra_quantifiers)
        {
            bool has_real = false;
            for (TermVariable* v : rem) {
                if (v->sort()->real_sort()->is_real_sort()) { has_real = true; break; }
            }
            if (has_real && dag_size(body) <= 512) {
                Term* qcur = th.quantified_formula(qkind, rem, body);
                bool lra_changed = false;
                Term* qres = mbp::eliminate_lra_quantifiers(th, qcur, lra_changed);
                if (lra_changed && qres) {
                    qres = simplify_chc_term(th, qres);
                    if (!qres->is_quantified() || qres->as_quant()->quantifier() != qkind) {
                        return simplify_local_quantifiers(th, qres);
                    }
                    auto* nq = qres->as_quant();
                    if (nq->variables().size() < rem.size()) {
                        rem.assign(nq->variables().begin(), nq->variables().end());
                        body = simplify_chc_term(th, nq->subformula());
                        drop_unused();
                        progress = true;
                        continue;
                    }
                }
            }
        }

        // 5. Exact unit-coefficient LIA Fourier-Motzkin elimination over `Int`
        if (!term_contains_quantifier(body) && dag_size(body) <= 128) {
            for (TermVariable* v : rem) {
                if (!v->sort()->real_sort()->is_int_sort()) continue;
                Term* elim = try_unit_fm_elim_int_var(th, body, v, is_forall);
                if (elim) {
                    body = simplify_chc_term(th, elim);
                    rem.erase(std::remove(rem.begin(), rem.end(), v), rem.end());
                    drop_unused();
                    progress = true;
                    break;
                }
            }
            if (progress) continue;
        }
    }

    if (rem.empty()) return simplify_chc_term(th, body);
    return th.quantified_formula(qkind, rem, body);
}

// Stage B: Polarity-preserving Horn prenex lifting of existential quantifiers out of a clause
// constraint into fresh clause-level free variables (which become universally quantified by the
// outer Horn clause: `(B /\ (exists k. chi)) => H`  <=>  `forall k. (B /\ chi) => H`).
//
// Exact invariant:
//   - pos == true:  returns `res` s.t. `f`       <=> `exists fresh_vars. res`
//   - pos == false: returns `res` s.t. `(not f)` <=> `exists fresh_vars. res`
Term* lift_horn_exists(Theory& th, Term* f, bool pos) {
    if (!f) return nullptr;
    f = strip_annotations(f);
    if (!term_contains_quantifier(f)) {
        return pos ? f : th.mk_not(f);
    }
    if (f->is_quantified()) {
        auto* q = f->as_quant();
        if ((pos && q->is_exists()) || (!pos && q->is_forall())) {
            Term* body = alpha_freshen_quant(th, q);
            return lift_horn_exists(th, body, pos);
        }
        return pos ? f : th.mk_not(f);
    }
    if (f->is_application()) {
        auto* app = f->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::NOT && ps.size() == 1) {
            return lift_horn_exists(th, ps[0], !pos);
        }
        if (fn == smtlib::AND) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(lift_horn_exists(th, p, pos));
            return pos ? mk_conj(th, args) : mk_disj(th, args);
        }
        if (fn == smtlib::OR) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(lift_horn_exists(th, p, pos));
            return pos ? mk_disj(th, args) : mk_conj(th, args);
        }
        if (fn == smtlib::IMPLIES && ps.size() >= 2) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                args.push_back(lift_horn_exists(th, ps[i], !pos));
            }
            args.push_back(lift_horn_exists(th, ps.back(), pos));
            return pos ? mk_disj(th, args) : mk_conj(th, args);
        }
        if (fn == smtlib::ITE && ps.size() == 3 && f->sort()->is_bool_sort() &&
            !term_contains_quantifier(ps[0])) {
            return th.mk_ite(ps[0],
                             lift_horn_exists(th, ps[1], pos),
                             lift_horn_exists(th, ps[2], pos));
        }
    }
    return pos ? f : th.mk_not(f);
}

Term* eliminate_horn_constraint_quantifiers(Theory& th, Term* constraint) {
    if (!constraint || !term_contains_quantifier(constraint)) return constraint;
    // 1. Lift all positive `exists` / negative `forall` directly into clause variables (O(1) size,
    //    works for all theories without formula blowup).
    Term* cur = simplify_chc_term(th, lift_horn_exists(th, constraint, /*pos=*/true));
    if (!term_contains_quantifier(cur)) return cur;

    // 2. Apply exact local quantifier elimination on remaining true universals / mixed-polarity
    //    quantifiers (DER, Bool split, small constant Int range, LRA QE, unit-FM LIA QE).
    Term* q_simp = simplify_local_quantifiers(th, cur);
    if (q_simp && q_simp != cur) {
        cur = simplify_chc_term(th, q_simp);
        // 3. Re-lift any existentials newly exposed (e.g., after simplifying an `ite` condition).
        if (term_contains_quantifier(cur)) {
            cur = simplify_chc_term(th, lift_horn_exists(th, cur, /*pos=*/true));
        }
    }
    return cur;
}

bool emit_clause_with_rec_flattening(
    ChcProblem& prob,
    HornClause raw_clause,
    const std::unordered_set<FunctionSymbol*>& rec_set,
    const std::unordered_map<FunctionSymbol*, uint32_t>& rec_to_rel,
    std::string& out_error) {
    Theory& th = *prob.th;
    if (rec_set.empty()) {
        if (raw_clause.constraint != th.false_term()) {
            prob.add_clause(std::move(raw_clause));
        }
        return true;
    }

    auto clause_find_splittable_ite = [&](const HornClause& c) -> Term* {
        if (Term* t = find_splittable_ite(c.constraint, rec_set)) return t;
        if (c.head.has_value()) {
            for (Term* a : c.head->args) {
                if (Term* t = find_splittable_ite(a, rec_set)) return t;
            }
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) {
                if (Term* t = find_splittable_ite(a, rec_set)) return t;
            }
        }
        return nullptr;
    };

    auto subst_clause_term = [&](HornClause& c, Term* from, Term* to) {
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> r{{from, to}};
        c.constraint = substitute_terms_map(th, c.constraint, r);
        if (c.head.has_value()) {
            for (Term*& a : c.head->args) a = substitute_terms_map(th, a, r);
        }
        for (RelApp& b : c.body) {
            for (Term*& a : b.args) a = substitute_terms_map(th, a, r);
        }
    };

    constexpr size_t kMaxUserBranches = 512;
    std::vector<HornClause> worklist;
    worklist.push_back(std::move(raw_clause));
    size_t emitted = 0;

    while (!worklist.empty()) {
        HornClause cur = std::move(worklist.back());
        worklist.pop_back();
        if (cur.constraint == th.false_term()) continue;

        if (Term* ite_node = clause_find_splittable_ite(cur)) {
            if (emitted + worklist.size() >= kMaxUserBranches) {
                out_error = "Clause with recursive function calls exceeds branch split limit";
                return false;
            }
            auto* ite_app = ite_node->as_app();
            Term* cond = ite_app->param(0);
            Term* th_br = ite_app->param(1);
            Term* el_br = ite_app->param(2);
            Term* c_pos = simplify_chc_term(th, cond);
            Term* c_neg = simplify_chc_term(th, th.mk_not(cond));

            if (c_neg != th.false_term()) {
                HornClause c2 = cur;
                subst_clause_term(c2, ite_node, el_br);
                if (c_neg != th.true_term()) {
                    Term* pair[2] = {c2.constraint, c_neg};
                    c2.constraint = simplify_chc_term(th, mk_conj(th, pair));
                }
                if (c2.constraint != th.false_term()) worklist.push_back(std::move(c2));
            }
            if (c_pos != th.false_term()) {
                HornClause c1 = std::move(cur);
                subst_clause_term(c1, ite_node, th_br);
                if (c_pos != th.true_term()) {
                    Term* pair[2] = {c1.constraint, c_pos};
                    c1.constraint = simplify_chc_term(th, mk_conj(th, pair));
                }
                if (c1.constraint != th.false_term()) worklist.push_back(std::move(c1));
            }
            continue;
        }

        std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> call_cache;
        std::vector<RelApp> extra_body;
        if (cur.head.has_value()) {
            for (Term*& a : cur.head->args) {
                a = flatten_rec_calls(th, a, rec_set, rec_to_rel, call_cache, extra_body, out_error);
                if (!a) return false;
            }
        }
        for (RelApp& b : cur.body) {
            for (Term*& a : b.args) {
                a = flatten_rec_calls(th, a, rec_set, rec_to_rel, call_cache, extra_body, out_error);
                if (!a) return false;
            }
        }
        cur.constraint = flatten_rec_calls(
            th, cur.constraint, rec_set, rec_to_rel, call_cache, extra_body, out_error);
        if (!cur.constraint) return false;
        cur.constraint = simplify_chc_term(th, cur.constraint);
        if (cur.constraint == th.false_term()) continue;
        for (RelApp& eb : extra_body) cur.body.push_back(std::move(eb));
        prob.add_clause(std::move(cur));
        ++emitted;
    }
    return true;
}

// Convert a rel-NNF formula into a list of Horn clauses (distributing conjunctions inside disjunctions
// ONLY when they contain relation symbols!).
bool extract_clauses_from_nnf(ChcProblem& prob, Term* f,
                              const std::unordered_set<FunctionSymbol*>& rel_funs,
                              const std::unordered_set<FunctionSymbol*>& rec_set,
                              const std::unordered_map<FunctionSymbol*, uint32_t>& rec_to_rel,
                              std::string_view rule_name,
                              std::string& out_error) {
    Theory& th = *prob.th;
    f = strip_annotations(f);
    if (f == th.true_term()) return true;

    const bool has_rel = contains_any_rel(f, rel_funs);
    const bool has_rec = contains_any_fun(f, rec_set);

    // Top-level conjunction -> split into separate clauses
    if (f->is_application() && f->as_app()->function()->name() == smtlib::AND &&
        (has_rel || has_rec)) {
        for (Term* p : f->as_app()->parameters()) {
            if (!extract_clauses_from_nnf(prob, p, rel_funs, rec_set, rec_to_rel, rule_name, out_error)) {
                return false;
            }
        }
        return true;
    }

    // Disjunction (or single literal)
    std::vector<Term*> lits;
    if (f->is_application() && f->as_app()->function()->name() == smtlib::OR &&
        (has_rel || has_rec)) {
        flatten_disjunction(f, lits);
    } else {
        lits.push_back(f);
    }

    // Check if any disjunct containing relations is itself a conjunction (needs distribution)
    for (size_t i = 0; i < lits.size(); ++i) {
        if (contains_any_rel(lits[i], rel_funs) &&
            lits[i]->is_application() &&
            lits[i]->as_app()->function()->name() == smtlib::AND) {
            auto cparts = lits[i]->as_app()->parameters();
            for (Term* cp : cparts) {
                std::vector<Term*> branch = lits;
                branch[i] = cp;
                if (!extract_clauses_from_nnf(prob, mk_disj(th, branch), rel_funs, rec_set,
                                              rec_to_rel, rule_name, out_error)) {
                    return false;
                }
            }
            return true;
        }
    }

    // Now every disjunct is either:
    //  - positive rel app: (P a1 ... ak)
    //  - negative rel app: (not (P a1 ... ak))
    //  - pure background formula T (no relations; may contain rec_funs) -> contributes (not T) to constraint!
    std::vector<RelApp> pos_rels;
    std::vector<RelApp> neg_rels;
    std::vector<Term*> bg_disjuncts;

    for (Term* lit : lits) {
        if (!contains_any_rel(lit, rel_funs)) {
            bg_disjuncts.push_back(lit);
            continue;
        }
        if (is_rel_app(lit, rel_funs)) {
            auto* app = lit->as_app();
            for (Term* arg : app->parameters()) {
                if (contains_any_rel(arg, rel_funs)) {
                    out_error = "Nested relation symbol inside argument of relation application";
                    return false;
                }
            }
            uint32_t rid = prob.add_rel(app->function());
            pos_rels.push_back(RelApp{rid, std::vector<Term*>(app->parameters().begin(), app->parameters().end())});
            continue;
        }
        if (lit->is_application() && lit->as_app()->function()->name() == smtlib::NOT &&
            lit->as_app()->num_params() == 1 && is_rel_app(lit->as_app()->param(0), rel_funs)) {
            auto* app = lit->as_app()->param(0)->as_app();
            for (Term* arg : app->parameters()) {
                if (contains_any_rel(arg, rel_funs)) {
                    out_error = "Nested relation symbol inside argument of negated relation application";
                    return false;
                }
            }
            uint32_t rid = prob.add_rel(app->function());
            neg_rels.push_back(RelApp{rid, std::vector<Term*>(app->parameters().begin(), app->parameters().end())});
            continue;
        }
        out_error = "Non-Horn formula construct involving relation symbol: " + lit->to_string();
        return false;
    }

    if (pos_rels.size() > 1) {
        out_error = "Non-Horn clause with multiple positive relation literals (" +
                    std::to_string(pos_rels.size()) + ")";
        return false;
    }

    // Background disjuncts (or B1 B2 ... Bk) become constraint (and (not B1) (not B2) ... (not Bk))
    std::vector<Term*> constr_parts;
    constr_parts.reserve(bg_disjuncts.size());
    for (Term* bd : bg_disjuncts) {
        constr_parts.push_back(th.mk_not(bd));
    }

    HornClause clause;
    if (!pos_rels.empty()) {
        clause.head = std::move(pos_rels[0]);
    }
    clause.body = std::move(neg_rels);
    clause.constraint = simplify_chc_term(th, mk_conj(th, constr_parts));
    clause.name = std::string(rule_name);

    // Eliminate / prenex-lift Horn-safe quantifiers inside clause constraints on actual Horn
    // clauses (rules, relational queries, or recursive-function queries), while leaving pure
    // non-relational quantified background axioms untouched for Core SMT fallback.
    if (clause.constraint && term_contains_quantifier(clause.constraint) &&
        (clause.head.has_value() || !clause.body.empty() ||
         contains_any_fun(clause.constraint, rec_set))) {
        clause.constraint = eliminate_horn_constraint_quantifiers(th, clause.constraint);
    }

    // Drop trivially satisfied clauses where constraint simplifies to false
    if (clause.constraint == th.false_term()) {
        return true;
    }
    return emit_clause_with_rec_flattening(prob, std::move(clause), rec_set, rec_to_rel, out_error);
}

bool parse_assertion_into_impl(
    ChcProblem& prob,
    Term* assertion,
    const std::unordered_set<FunctionSymbol*>& rel_funs,
    const std::unordered_set<FunctionSymbol*>& rec_set,
    const std::unordered_map<FunctionSymbol*, uint32_t>& rec_to_rel,
    std::string& out_error,
    std::string_view rule_name = "") {
    if (!assertion) return true;
    Theory& th = *prob.th;
    Term* t = expand_definitions(th, assertion);
    if (!t) {
        out_error = "Failed to expand definitions in CHC assertion";
        return false;
    }
    t = formula_unlet(t);
    t = strip_annotations(t);
    t = ChcParser::lower_match_terms(th, t);
    t = normalize_bool_rel_eqs(th, t, rel_funs);
    Term* nnf = to_rel_nnf(th, t, false, rel_funs, rec_set);
    return extract_clauses_from_nnf(prob, nnf, rel_funs, rec_set, rec_to_rel, rule_name, out_error);
}

// Relationalize all recursive functions in `rec_funs` into internal graph relations R_f(x..., res)
// and emit their Horn defining clauses into `prob`, verifying that every SCC has at least one
// reachable non-recursive base case.
bool relationalize_rec_funs_into(
    ChcProblem& prob,
    const std::unordered_set<FunctionSymbol*>& user_rel_funs,
    std::span<const RecFunDef> rec_funs,
    std::unordered_set<FunctionSymbol*>& out_rec_set,
    std::unordered_map<FunctionSymbol*, uint32_t>& out_rec_to_rel,
    std::vector<FunctionSymbol*>& out_internal_rels,
    std::string& out_error) {
    if (rec_funs.empty()) return true;
    Theory& th = *prob.th;
    const size_t n = rec_funs.size();
    std::unordered_map<uint32_t, size_t> rel_to_rec_idx;
    std::vector<uint32_t> rec_rel_ids(n, 0);

    for (size_t i = 0; i < n; ++i) {
        const RecFunDef& d = rec_funs[i];
        if (!d.fn || !d.body) {
            out_error = "Invalid recursive function definition";
            return false;
        }
        if (!out_rec_set.insert(d.fn).second) {
            out_error = "Duplicate recursive function definition: " + std::string(d.fn->name());
            return false;
        }
        std::vector<Sort*> rel_sorts;
        rel_sorts.reserve(d.fn->num_params() + 1);
        for (Sort* s : d.fn->param_sorts()) rel_sorts.push_back(s);
        rel_sorts.push_back(d.fn->return_sort());
        uint32_t rid = prob.add_fresh_rel("@rec_" + std::string(d.fn->name()), rel_sorts);
        rec_rel_ids[i] = rid;
        out_rec_to_rel[d.fn] = rid;
        rel_to_rec_idx[rid] = i;
        out_internal_rels.push_back(prob.rels[rid].fn);
    }

    std::vector<std::vector<std::vector<size_t>>> fn_clause_deps(n);
    for (size_t i = 0; i < n; ++i) {
        const RecFunDef& d = rec_funs[i];
        std::vector<TermVariable*> fresh_params;
        fresh_params.reserve(d.params.size());
        std::unordered_map<TermVariable*, Term*> param_subst;
        for (TermVariable* pv : d.params) {
            TermVariable* fp = th.create_fresh_term_variable(pv->name(), pv->sort());
            fresh_params.push_back(fp);
            param_subst[pv] = fp;
        }
        Term* body = substitute_term(th, d.body, param_subst);
        body = expand_definitions(th, body);
        if (!body) {
            out_error = "Failed to expand definitions in recursive function " + std::string(d.fn->name());
            return false;
        }
        body = formula_unlet(body);
        body = strip_annotations(body);
        body = ChcParser::lower_match_terms(th, body);

        if (contains_any_rel(body, user_rel_funs)) {
            out_error = "Recursive function " + std::string(d.fn->name()) +
                        " body cannot reference Horn relation predicate";
            return false;
        }
        if (term_has_fun_under_binder(body, out_rec_set)) {
            out_error = "Quantifier or lambda wrapping recursive call in " + std::string(d.fn->name()) +
                        " is not supported in CHC";
            return false;
        }

        body = normalize_rec_guards(th, body, out_rec_set);
        std::vector<std::pair<std::vector<Term*>, Term*>> branches;
        if (!split_rec_ite_branches(th, body, out_rec_set, branches, out_error)) {
            return false;
        }

        for (auto& [guards, val_expr] : branches) {
            std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> call_cache;
            std::vector<RelApp> body_atoms;
            std::vector<Term*> constr_parts;
            constr_parts.reserve(guards.size() + 1);
            for (Term* g : guards) {
                Term* fg = flatten_rec_calls(
                    th, g, out_rec_set, out_rec_to_rel, call_cache, body_atoms, out_error);
                if (!fg) return false;
                constr_parts.push_back(fg);
            }
            Term* flat_val = flatten_rec_calls(
                th, val_expr, out_rec_set, out_rec_to_rel, call_cache, body_atoms, out_error);
            if (!flat_val) return false;

            TermVariable* res_var = th.create_fresh_term_variable("res", d.fn->return_sort());
            constr_parts.push_back(th.mk_eq(res_var, flat_val));
            Term* constr = simplify_chc_term(th, mk_conj(th, constr_parts));
            if (constr == th.false_term()) continue;

            std::vector<size_t> deps;
            deps.reserve(body_atoms.size());
            for (const RelApp& ba : body_atoms) {
                if (auto dit = rel_to_rec_idx.find(ba.rel_id); dit != rel_to_rec_idx.end()) {
                    deps.push_back(dit->second);
                }
            }
            fn_clause_deps[i].push_back(std::move(deps));

            HornClause hc;
            std::vector<Term*> head_args(fresh_params.begin(), fresh_params.end());
            head_args.push_back(res_var);
            hc.head = RelApp{rec_rel_ids[i], std::move(head_args)};
            hc.body = std::move(body_atoms);
            hc.constraint = constr;
            prob.add_clause(std::move(hc));
        }
    }

    // Soundness guard: bottom-up reachability fixpoint ensuring every recursive function SCC
    // has at least one reachable non-recursive base derivation (preventing vacuous SAT).
    std::vector<bool> productive(n, false);
    bool progress = true;
    while (progress) {
        progress = false;
        for (size_t i = 0; i < n; ++i) {
            if (productive[i]) continue;
            for (const auto& deps : fn_clause_deps[i]) {
                bool all_ok = true;
                for (size_t dep : deps) {
                    if (!productive[dep]) {
                        all_ok = false;
                        break;
                    }
                }
                if (all_ok) {
                    productive[i] = true;
                    progress = true;
                    break;
                }
            }
        }
    }

    std::vector<std::string> unprod;
    for (size_t i = 0; i < n; ++i) {
        if (!productive[i]) unprod.emplace_back(rec_funs[i].fn->name());
    }
    if (!unprod.empty()) {
        std::string msg = "Recursive function SCC has no reachable non-recursive base case: ";
        for (size_t k = 0; k < unprod.size(); ++k) {
            if (k > 0) msg += ", ";
            msg += unprod[k];
        }
        out_error = std::move(msg);
        return false;
    }
    return true;
}

} // namespace

bool ChcParser::parse_assertion_into(
    ChcProblem& prob,
    Term* assertion,
    const std::unordered_set<FunctionSymbol*>& rel_funs,
    std::string& out_error,
    std::string_view rule_name) {
    static const std::unordered_set<FunctionSymbol*> kEmptyRecSet;
    static const std::unordered_map<FunctionSymbol*, uint32_t> kEmptyRecMap;
    return parse_assertion_into_impl(prob, assertion, rel_funs, kEmptyRecSet, kEmptyRecMap,
                                     out_error, rule_name);
}

ChcParseResult ChcParser::parse_assertions(
    Theory& th,
    std::span<Term* const> assertions,
    const std::unordered_set<FunctionSymbol*>& explicit_rels,
    std::span<const RecFunDef> rec_funs) {
    ChcParseResult res;
    res.problem = std::make_unique<ChcProblem>(th);

    std::unordered_set<FunctionSymbol*> rec_fun_names;
    rec_fun_names.reserve(rec_funs.size() * 2 + 1);
    for (const RecFunDef& d : rec_funs) {
        if (d.fn) rec_fun_names.insert(d.fn);
    }

    std::unordered_set<FunctionSymbol*> rel_funs;
    if (!explicit_rels.empty()) {
        for (FunctionSymbol* fn : explicit_rels) {
            if (fn && !rec_fun_names.count(fn)) rel_funs.insert(fn);
        }
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                continue;
            }
            if (rec_fun_names.count(fn)) continue;
            if (rel_funs.count(fn)) {
                res.problem->add_rel(fn);
            } else {
                res.problem->bg_funs.push_back(fn);
            }
        }
        for (FunctionSymbol* fn : rel_funs) {
            res.problem->add_rel(fn);
        }
    } else {
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                continue;
            }
            if (rec_fun_names.count(fn)) continue;
            if (fn->return_sort()->is_bool_sort()) {
                rel_funs.insert(fn);
                res.problem->add_rel(fn);
            } else {
                res.problem->bg_funs.push_back(fn);
            }
        }
    }

    std::unordered_set<FunctionSymbol*> rec_set;
    std::unordered_map<FunctionSymbol*, uint32_t> rec_to_rel;
    std::vector<FunctionSymbol*> internal_rels;
    if (!relationalize_rec_funs_into(*res.problem, rel_funs, rec_funs,
                                     rec_set, rec_to_rel, internal_rels, res.error)) {
        res.ok = false;
        return res;
    }

    for (Term* a : assertions) {
        if (!parse_assertion_into_impl(*res.problem, a, rel_funs, rec_set, rec_to_rel, res.error)) {
            res.ok = false;
            return res;
        }
    }

    res.ok = true;
    return res;
}

RecFunLowerResult ChcParser::lower_rec_funs_for_fixedpoint(
    Theory& th,
    const std::unordered_set<FunctionSymbol*>& explicit_rels,
    std::span<const RecFunDef> rec_funs,
    std::span<const HelixSolver::FpRuleEntry> rules,
    std::span<Term* const> axioms,
    std::span<Term* const> queries) {
    RecFunLowerResult out;
    ChcProblem prob(th);

    std::unordered_set<FunctionSymbol*> rec_fun_names;
    rec_fun_names.reserve(rec_funs.size() * 2 + 1);
    for (const RecFunDef& d : rec_funs) {
        if (d.fn) rec_fun_names.insert(d.fn);
    }

    std::unordered_set<FunctionSymbol*> rel_funs;
    if (!explicit_rels.empty()) {
        for (FunctionSymbol* fn : explicit_rels) {
            if (fn && !rec_fun_names.count(fn)) {
                rel_funs.insert(fn);
                prob.add_rel(fn);
            }
        }
    } else {
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                continue;
            }
            if (rec_fun_names.count(fn)) continue;
            if (fn->return_sort()->is_bool_sort()) {
                rel_funs.insert(fn);
                prob.add_rel(fn);
            }
        }
    }

    std::unordered_set<FunctionSymbol*> rec_set;
    std::unordered_map<FunctionSymbol*, uint32_t> rec_to_rel;
    if (!relationalize_rec_funs_into(prob, rel_funs, rec_funs,
                                     rec_set, rec_to_rel, out.internal_rels, out.error)) {
        out.ok = false;
        return out;
    }
    const size_t def_clause_count = prob.clauses.size();
    out.def_clauses.reserve(def_clause_count);
    for (size_t i = 0; i < def_clause_count; ++i) {
        out.def_clauses.push_back(prob.clauses[i].to_smt_formula(th, prob));
    }

    for (const auto& re : rules) {
        if (!contains_any_fun(re.term, rec_set)) {
            out.rules.push_back(re.term);
            out.rule_names.push_back(re.name);
            continue;
        }
        size_t before = prob.clauses.size();
        if (!parse_assertion_into_impl(prob, re.term, rel_funs, rec_set, rec_to_rel, out.error, re.name)) {
            out.ok = false;
            return out;
        }
        for (size_t ci = before; ci < prob.clauses.size(); ++ci) {
            out.rules.push_back(prob.clauses[ci].to_smt_formula(th, prob));
            out.rule_names.push_back(re.name);
        }
    }

    for (Term* ax : axioms) {
        if (!contains_any_fun(ax, rec_set)) {
            out.axioms.push_back(ax);
            continue;
        }
        size_t before = prob.clauses.size();
        if (!parse_assertion_into_impl(prob, ax, rel_funs, rec_set, rec_to_rel, out.error)) {
            out.ok = false;
            return out;
        }
        for (size_t ci = before; ci < prob.clauses.size(); ++ci) {
            out.axioms.push_back(prob.clauses[ci].to_smt_formula(th, prob));
        }
    }

    // Rewrite positive existential queries: peel top-level exists, split splittable ites,
    // and flatten recursive calls into `(exists (vars... rc...) (and R_f(..., rc) ... body))`.
    for (Term* q : queries) {
        if (!q || !contains_any_fun(q, rec_set)) {
            out.queries.push_back(q);
            continue;
        }
        Term* t = expand_definitions(th, q);
        if (!t) {
            out.ok = false;
            out.error = "Failed to expand definitions in Fixedpoint query";
            return out;
        }
        t = lower_match_terms(th, strip_annotations(formula_unlet(t)));
        std::vector<TermVariable*> qvars;
        while (t && t->is_quantified() && t->as_quant()->is_exists()) {
            auto* ex = t->as_quant();
            std::unordered_map<TermVariable*, Term*> subst;
            for (TermVariable* v : ex->variables()) {
                TermVariable* fv = th.create_fresh_term_variable(v->name(), v->sort());
                qvars.push_back(fv);
                subst[v] = fv;
            }
            t = strip_annotations(substitute_term(th, ex->subformula(), subst));
        }
        t = normalize_rec_guards(th, t, rec_set);
        std::vector<std::pair<std::vector<Term*>, Term*>> branches;
        if (!split_rec_ite_branches(th, t, rec_set, branches, out.error)) {
            out.ok = false;
            return out;
        }
        std::vector<Term*> q_disj;
        for (auto& [guards, b_expr] : branches) {
            std::unordered_map<Term*, TermVariable*, TermPtrHash, TermPtrEq> call_cache;
            std::vector<RelApp> body_atoms;
            std::vector<Term*> parts;
            for (Term* g : guards) {
                Term* fg = flatten_rec_calls(th, g, rec_set, rec_to_rel, call_cache, body_atoms, out.error);
                if (!fg) { out.ok = false; return out; }
                parts.push_back(fg);
            }
            Term* fb = flatten_rec_calls(th, b_expr, rec_set, rec_to_rel, call_cache, body_atoms, out.error);
            if (!fb) { out.ok = false; return out; }
            parts.push_back(fb);
            for (const RelApp& ba : body_atoms) {
                parts.push_back(th.term(prob.rels[ba.rel_id].fn, ba.args));
            }
            Term* conj = simplify_chc_term(th, mk_conj(th, parts));
            if (conj == th.false_term()) continue;
            std::vector<TermVariable*> ex_vars = qvars;
            collect_free_vars_ordered(conj, ex_vars);
            // Keep only variables that actually appear free in `conj`
            std::vector<TermVariable*> used_ex;
            std::unordered_set<TermVariable*> free_set(conj->free_vars().begin(), conj->free_vars().end());
            std::unordered_set<TermVariable*> seen;
            for (TermVariable* v : ex_vars) {
                if (free_set.count(v) && seen.insert(v).second) used_ex.push_back(v);
            }
            q_disj.push_back(used_ex.empty() ? conj : static_cast<Term*>(th.exists(used_ex, conj)));
        }
        out.queries.push_back(mk_disj(th, q_disj));
    }

    out.ok = true;
    return out;
}

} // namespace helix::chc
