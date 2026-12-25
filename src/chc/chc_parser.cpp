#include "chc/chc_parser.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <functional>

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

bool contains_any_rel(const Term* root, const std::unordered_set<FunctionSymbol*>& rel_funs) {
    if (!root) return false;
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk{root};
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            if (rel_funs.count(t->as_app()->function())) return true;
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

// Negation normal form with respect to formulas containing Horn relations.
// Background subformulas (containing NO relation symbols) are left untouched!
Term* to_rel_nnf(Theory& th, Term* f, bool negated,
                 const std::unordered_set<FunctionSymbol*>& rel_funs) {
    f = strip_annotations(f);
    if (!contains_any_rel(f, rel_funs)) {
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
            return to_rel_nnf(th, body, negated, rel_funs);
        }
        // Existential quantifier wrapping a relation in positive context (or forall in negative):
        // Keep quantifier so caller rejects cleanly as non-Horn.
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
            return to_rel_nnf(th, ps[0], !negated, rel_funs);
        }
        if (fn == smtlib::AND) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(to_rel_nnf(th, p, negated, rel_funs));
            return negated ? mk_disj(th, args) : mk_conj(th, args);
        }
        if (fn == smtlib::OR) {
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (Term* p : ps) args.push_back(to_rel_nnf(th, p, negated, rel_funs));
            return negated ? mk_conj(th, args) : mk_disj(th, args);
        }
        if (fn == smtlib::IMPLIES && ps.size() >= 2) {
            // (=> a1 a2 ... an b) <=> (or (not a1) ... (not an) b)
            std::vector<Term*> args;
            args.reserve(ps.size());
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                args.push_back(to_rel_nnf(th, ps[i], !negated, rel_funs));
            }
            args.push_back(to_rel_nnf(th, ps.back(), negated, rel_funs));
            return negated ? mk_conj(th, args) : mk_disj(th, args);
        }
        if (fn == smtlib::ITE && ps.size() == 3 && f->sort()->is_bool_sort()) {
            // ite(c, t, e) <=> (and (=> c t) (=> (not c) e))
            // not(ite(c, t, e)) <=> (and (=> c (not t)) (=> (not c) (not e)))
            Term* b1 = th.mk_implies(ps[0], negated ? th.mk_not(ps[1]) : ps[1]);
            Term* b2 = th.mk_implies(th.mk_not(ps[0]), negated ? th.mk_not(ps[2]) : ps[2]);
            return to_rel_nnf(th, th.mk_and(b1, b2), false, rel_funs);
        }
        if (fn == smtlib::XOR && ps.size() == 2) {
            Term* eqv = th.mk_and(th.mk_or(ps[0], ps[1]),
                                  th.mk_or(th.mk_not(ps[0]), th.mk_not(ps[1])));
            return to_rel_nnf(th, eqv, negated, rel_funs);
        }
    }
    return negated ? th.mk_not(f) : f;
}

// Convert a rel-NNF formula into a list of Horn clauses (distributing conjunctions inside disjunctions
// ONLY when they contain relation symbols!).
bool extract_clauses_from_nnf(ChcProblem& prob, Term* f,
                              const std::unordered_set<FunctionSymbol*>& rel_funs,
                              std::string_view rule_name,
                              std::string& out_error) {
    Theory& th = *prob.th;
    f = strip_annotations(f);
    if (f == th.true_term()) return true;

    // Top-level conjunction -> split into separate clauses
    if (f->is_application() && f->as_app()->function()->name() == smtlib::AND &&
        contains_any_rel(f, rel_funs)) {
        for (Term* p : f->as_app()->parameters()) {
            if (!extract_clauses_from_nnf(prob, p, rel_funs, rule_name, out_error)) return false;
        }
        return true;
    }

    // Disjunction (or single literal)
    std::vector<Term*> lits;
    if (f->is_application() && f->as_app()->function()->name() == smtlib::OR &&
        contains_any_rel(f, rel_funs)) {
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
                if (!extract_clauses_from_nnf(prob, mk_disj(th, branch), rel_funs, rule_name, out_error)) {
                    return false;
                }
            }
            return true;
        }
    }

    // Now every disjunct is either:
    //  - positive rel app: (P a1 ... ak)
    //  - negative rel app: (not (P a1 ... ak))
    //  - pure background formula T (no relations) -> contributes (not T) to constraint!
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

    // Drop trivially satisfied clauses where constraint simplifies to false
    if (clause.constraint == th.false_term()) {
        return true;
    }
    prob.add_clause(std::move(clause));
    return true;
}

} // namespace

bool ChcParser::parse_assertion_into(
    ChcProblem& prob,
    Term* assertion,
    const std::unordered_set<FunctionSymbol*>& rel_funs,
    std::string& out_error,
    std::string_view rule_name) {
    if (!assertion) return true;
    Theory& th = *prob.th;
    Term* t = expand_definitions(th, assertion);
    if (!t) {
        out_error = "Failed to expand definitions in CHC assertion";
        return false;
    }
    t = formula_unlet(t);
    t = strip_annotations(t);
    t = lower_match_terms(th, t);
    t = normalize_bool_rel_eqs(th, t, rel_funs);
    Term* nnf = to_rel_nnf(th, t, false, rel_funs);
    return extract_clauses_from_nnf(prob, nnf, rel_funs, rule_name, out_error);
}

ChcParseResult ChcParser::parse_assertions(
    Theory& th,
    std::span<Term* const> assertions,
    const std::unordered_set<FunctionSymbol*>& explicit_rels) {
    ChcParseResult res;
    res.problem = std::make_unique<ChcProblem>(th);

    std::unordered_set<FunctionSymbol*> rel_funs;
    if (!explicit_rels.empty()) {
        rel_funs = explicit_rels;
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                continue;
            }
            if (rel_funs.count(fn)) {
                res.problem->add_rel(fn);
            } else {
                res.problem->bg_funs.push_back(fn);
            }
        }
        for (FunctionSymbol* fn : explicit_rels) {
            res.problem->add_rel(fn);
        }
    } else {
        for (FunctionSymbol* fn : th.all_declared_funs_order()) {
            if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
                fn->is_constructor() || fn->is_selector() || fn->is_tester()) {
                continue;
            }
            if (fn->return_sort()->is_bool_sort()) {
                rel_funs.insert(fn);
                res.problem->add_rel(fn);
            } else {
                res.problem->bg_funs.push_back(fn);
            }
        }
    }

    for (Term* a : assertions) {
        if (!parse_assertion_into(*res.problem, a, rel_funs, res.error)) {
            res.ok = false;
            return res;
        }
    }

    res.ok = true;
    return res;
}

} // namespace helix::chc
