#include "convert/lambda_lift.hpp"

#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <unordered_map>
#include <unordered_set>

namespace helix {

namespace {

Term* strip_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_select_app(const Term* t) {
    return t->is_application() && t->as_app()->num_params() == 2 &&
           t->as_app()->function()->name() == smtlib::SELECT;
}

bool is_store_app(const Term* t) {
    return t->is_application() && t->as_app()->num_params() == 3 &&
           t->as_app()->function()->name() == smtlib::STORE;
}

bool lambda_head_through_store(Theory& th, Term* t) {
    t = strip_annot(t);
    if (!t) return false;
    if (lambda_head(th, t)) return true;
    if (is_store_app(t)) return lambda_head_through_store(th, t->as_app()->param(0));
    return false;
}

// Beta-reduces a single-variable lambda applied to `arg`.
Term* beta(Theory& th, Term* lam, Term* arg) {
    auto* lm = lam->as_lambda();
    std::unordered_map<TermVariable*, Term*> sub;
    sub.emplace(lm->variables()[0], arg);
    return substitute_term(th, lm->subterm(), sub);
}

class LambdaLifter {
public:
    LambdaLifter(Theory& th, std::vector<Term*>* axioms) : th_(th), axioms_(axioms) {}

    Term* run(Term* t) { return process(t); }

private:
    Term* process(Term* t) {
        if (auto it = memo_.find(t); it != memo_.end()) return it->second;
        Term* res = t;
        switch (t->kind()) {
            case TermKind::Constant:
            case TermKind::Variable:
                break;
            case TermKind::Application: {
                auto* app = t->as_app();
                if (is_select_app(t)) {
                    Term* arr = strip_annot(app->param(0));
                    if (Term* lam = lambda_head(th_, arr)) {
                        res = process(beta(th_, lam, app->param(1)));
                        break;
                    }
                    if (arr && is_store_app(arr) &&
                        lambda_head_through_store(th_, arr->as_app()->param(0))) {
                        Term* k = arr->as_app()->param(1);
                        Term* v = arr->as_app()->param(2);
                        Term* q = app->param(1);
                        Term* eq_args[2] = {q, k};
                        Term* sel_args[2] = {arr->as_app()->param(0), q};
                        res = process(th_.mk_ite(th_.term(smtlib::EQUALS, eq_args), v,
                                                 th_.term(smtlib::SELECT, sel_args)));
                        break;
                    }
                }
                if (app->num_params() == 0) break;
                std::vector<Term*> args;
                args.reserve(app->num_params());
                bool ch = false;
                for (Term* p : app->parameters()) {
                    Term* np = process(p);
                    ch |= (np != p);
                    args.push_back(np);
                }
                if (ch) res = th_.term(app->function(), args);
                break;
            }
            case TermKind::Let:
                res = process(formula_unlet(t));
                break;
            case TermKind::Quantified: {
                auto* q = t->as_quant();
                Term* nb = process(q->subformula());
                if (nb != q->subformula()) res = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                break;
            }
            case TermKind::Annotated: {
                auto* at = t->as_annot();
                Term* ns = process(at->subterm());
                if (ns != at->subterm()) res = th_.annotated_term(at->annotations(), ns);
                break;
            }
            case TermKind::Match: {
                auto* mt = t->as_match();
                bool ch = false;
                Term* nd = process(mt->data_term());
                ch |= (nd != mt->data_term());
                std::vector<MatchTerm::Case> cases(mt->cases().begin(), mt->cases().end());
                for (auto& c : cases) {
                    Term* nb = process(c.body);
                    ch |= (nb != c.body);
                    c.body = nb;
                }
                if (ch) res = th_.match(nd, cases);
                break;
            }
            case TermKind::Lambda:
                res = axioms_ ? lift(t) : reduce_lambda_body(t);
                break;
        }
        memo_[t] = res;
        return res;
    }

    // Beta-reduction-only mode: keep the lambda, but normalize its body.
    Term* reduce_lambda_body(Term* t) {
        auto* lm = t->as_lambda();
        Term* nb = process(lm->subterm());
        return nb == lm->subterm() ? t : th_.lambda(lm->variables(), nb);
    }

    Term* lift(Term* t) {
        auto* lm = t->as_lambda();
        auto vars = lm->variables();
        if (vars.size() != 1) {
            // Theory::lambda curries multi-variable lambdas; this is defensive only.
            throw SMTLIBException("lambda lifting expects single-variable (curried) lambdas");
        }
        Term* nb = process(lm->subterm());
        TermVariable* x = vars[0];
        Sort* arr_sort = th_.get_array_sort(x->sort(), nb->sort());
        // Finite-support lambdas (constant bodies, or `ite (= x k) v rest` chains) are exactly
        // representable as const-array/store chains; no quantified axiom is needed.
        if (Term* lit = finite_array(x, nb, arr_sort)) return lit;
        // Free variables of the lambda (excluding its own bound variable), in a deterministic order.
        std::vector<TermVariable*> fvs;
        {
            std::unordered_set<TermVariable*> seen;
            for (TermVariable* v : nb->free_vars()) {
                if (v == x || !seen.insert(v).second) continue;
                fvs.push_back(v);
            }
        }
        Sort* arr_sort2 = arr_sort;
        std::vector<Sort*> ps;
        ps.reserve(fvs.size());
        for (TermVariable* v : fvs) ps.push_back(v->sort());
        FunctionSymbol* f = th_.get_or_create_fresh_aux_fun("@lambda", ps, arr_sort2);
        Term* head = nullptr;
        if (fvs.empty()) {
            head = th_.term(f);
        } else {
            std::vector<Term*> args(fvs.begin(), fvs.end());
            head = th_.term(f, args);
        }
        Term* sel_args[2] = {head, x};
        Term* sel = th_.term(smtlib::SELECT, sel_args);
        std::vector<TermVariable*> qvars(fvs.begin(), fvs.end());
        qvars.push_back(x);
        axioms_->push_back(th_.forall(qvars, th_.mk_eq(sel, nb)));
        return head;
    }

    static bool mentions(Term* t, TermVariable* x) {
        for (TermVariable* v : t->free_vars()) {
            if (v == x) return true;
        }
        return false;
    }

    Term* finite_array(TermVariable* x, Term* body, Sort* arr_sort) {
        Term* b = strip_annot(body);
        if (!mentions(b, x)) {
            return th_.term(th_.get_const_array_fun(arr_sort), b);
        }
        if (b->is_application() && b->as_app()->num_params() == 3 &&
            b->as_app()->function()->name() == smtlib::ITE) {
            auto* app = b->as_app();
            Term* c = strip_annot(app->param(0));
            Term* then_t = app->param(1);
            if (mentions(then_t, x)) return nullptr;
            if (!c->is_application() || c->as_app()->num_params() != 2 ||
                c->as_app()->function()->name() != smtlib::EQUALS) {
                return nullptr;
            }
            Term* l = strip_annot(c->as_app()->param(0));
            Term* r = strip_annot(c->as_app()->param(1));
            Term* key = nullptr;
            if (l == x && !mentions(r, x)) key = r;
            else if (r == x && !mentions(l, x)) key = l;
            if (!key) return nullptr;
            Term* rest = finite_array(x, app->param(2), arr_sort);
            if (!rest) return nullptr;
            Term* st_args[3] = {rest, key, then_t};
            return th_.term(smtlib::STORE, st_args);
        }
        return nullptr;
    }

    Theory& th_;
    std::vector<Term*>* axioms_;
    std::unordered_map<Term*, Term*> memo_;
};

} // namespace

bool term_contains_lambda(const Term* root) {
    std::unordered_set<const Term*> seen;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* t = st.back();
        st.pop_back();
        if (!t || !seen.insert(t).second) continue;
        switch (t->kind()) {
            case TermKind::Lambda:
                return true;
            case TermKind::Application:
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
                break;
            case TermKind::Let:
                for (Term* v : t->as_let()->values()) st.push_back(v);
                st.push_back(t->as_let()->subterm());
                break;
            case TermKind::Quantified:
                st.push_back(t->as_quant()->subformula());
                break;
            case TermKind::Annotated:
                st.push_back(t->as_annot()->subterm());
                break;
            case TermKind::Match:
                st.push_back(t->as_match()->data_term());
                for (const auto& c : t->as_match()->cases()) st.push_back(c.body);
                break;
            case TermKind::Constant:
            case TermKind::Variable:
                break;
        }
    }
    return false;
}

Term* lambda_head(Theory& th, Term* t) {
    t = strip_annot(t);
    if (!t) return nullptr;
    if (t->is_lambda()) return t->as_lambda()->variables().size() == 1 ? t : nullptr;
    if (is_select_app(t)) {
        Term* inner = lambda_head(th, t->as_app()->param(0));
        if (!inner) return nullptr;
        return lambda_head(th, beta(th, inner, t->as_app()->param(1)));
    }
    return nullptr;
}

Term* beta_reduce_selects(Theory& th, Term* t) {
    if (!term_contains_lambda(t)) return t;
    LambdaLifter l(th, nullptr);
    return l.run(t);
}

Term* lift_lambdas(Theory& th, Term* t, std::vector<Term*>& axioms) {
    if (!term_contains_lambda(t)) return t;
    LambdaLifter l(th, &axioms);
    return l.run(t);
}

} // namespace helix
