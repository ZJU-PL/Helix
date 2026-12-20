#include "interpolate/cc_interpolator.hpp"
#include "convert/smt_affine_term.hpp"
#include "interpolate/eq_interpolator.hpp"
#include "logic/smtlib_constants.hpp"

#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

Term* CCInterpolator::interpolate_lemma(Theory& th,
                                        const Clause* cls,
                                        const TermColorFn& term_color,
                                        const LitColorFn& lit_color,
                                        const SymColorFn& sym_color,
                                        const IsMixedFn& is_mixed,
                                        bool& out_mixed) {
    bool has_a = false, has_b = false;
    std::vector<Literal> a_eqs, b_eqs, a_diseqs;
    for (Literal l : cls->literals()) {
        if (is_mixed(l.get_smt_formula(th))) out_mixed = true;
        Color c = lit_color(l);
        if (c == Color::A) {
            has_a = true;
            if (l.is_negated()) a_eqs.push_back(l.negate());
            else a_diseqs.push_back(l);
        } else if (c == Color::B) {
            has_b = true;
            if (l.is_negated()) b_eqs.push_back(l.negate());
        } else {
            if (l.is_negated()) {
                a_eqs.push_back(l.negate()); // assign shared eqs to A (McMillan)
                has_a = true;
            } else {
                a_diseqs.push_back(l);
            }
        }
    }
    if (!has_a) return th.true_term();
    if (!has_b) return th.false_term();

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> a_terms, b_terms;
    auto collect_subterms = [](Term* root, std::unordered_set<Term*, TermPtrHash, TermPtrEq>& dst) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back(); st.pop_back();
            if (!dst.insert(t).second) continue;
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    };
    for (Literal l : cls->literals()) {
        Color c = lit_color(l);
        Term* f = l.get_smt_formula(th);
        if (f->is_application() && f->as_app()->function()->name() == smtlib::NOT) f = f->as_app()->param(0);
        if (f->is_application() && f->as_app()->function()->name() == smtlib::EQUALS && f->as_app()->num_params() == 2) {
            Term* lhs = f->as_app()->param(0);
            Term* rhs = f->as_app()->param(1);
            if (c == Color::A) { collect_subterms(lhs, a_terms); collect_subterms(rhs, a_terms); }
            else if (c == Color::B) { collect_subterms(lhs, b_terms); collect_subterms(rhs, b_terms); }
            else {
                collect_subterms(lhs, a_terms); collect_subterms(rhs, a_terms);
                collect_subterms(lhs, b_terms); collect_subterms(rhs, b_terms);
            }
        }
    }

    // Congruence closure over A-side positive equalities
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
    std::function<Term*(Term*)> find = [&](Term* x) -> Term* {
        auto it = uf.find(x);
        if (it == uf.end() || it->second == x) return x;
        return uf[x] = find(it->second);
    };
    for (Literal l : a_eqs) {
        Term* f = l.get_smt_formula(th);
        if (f->is_application() && f->as_app()->function()->name() == smtlib::EQUALS && f->as_app()->num_params() == 2) {
            Term* r1 = find(f->as_app()->param(0));
            Term* r2 = find(f->as_app()->param(1));
            if (r1 != r2) uf[r1] = r2;
        }
    }
    std::vector<Term*> a_apps;
    for (Term* t : a_terms) if (t->is_application() && t->as_app()->num_params() > 0) a_apps.push_back(t);
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < a_apps.size(); ++i) {
            for (size_t j = i + 1; j < a_apps.size(); ++j) {
                auto* a1 = a_apps[i]->as_app();
                auto* a2 = a_apps[j]->as_app();
                if (a1->function() != a2->function() || a1->num_params() != a2->num_params()) continue;
                Term* r1 = find(a1);
                Term* r2 = find(a2);
                if (r1 == r2) continue;
                bool args_eq = true;
                for (size_t k = 0; k < a1->num_params(); ++k) {
                    if (find(a1->param(k)) != find(a2->param(k))) { args_eq = false; break; }
                }
                if (args_eq) { uf[r1] = r2; changed = true; }
            }
        }
    }

    // McMillan AB-pure witness selection (constants -> b_terms -> any AB term)
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ab_witness;
    for (Term* t : a_terms) {
        if (!t->sort()->is_bool_sort() && t->is_constant() && term_color(t) == Color::AB) {
            ab_witness[find(t)] = t;
        }
    }
    for (Term* t : a_terms) {
        if (!t->sort()->is_bool_sort() && term_color(t) == Color::AB && b_terms.count(t)) {
            Term* r = find(t);
            if (!ab_witness.count(r)) ab_witness[r] = t;
        }
    }
    for (Term* t : a_terms) {
        if (!t->sort()->is_bool_sort() && term_color(t) == Color::AB) {
            Term* r = find(t);
            if (!ab_witness.count(r)) ab_witness[r] = t;
        }
    }

    std::vector<Term*> summary;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_sum;
    auto push_sum = [&](Term* s) {
        if (s && seen_sum.insert(s).second) summary.push_back(s);
    };

    // Fixed-point congruence projection of AB-pure witnesses
    bool proj_changed = true;
    int proj_iters = 0;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_proj;
    while (proj_changed && proj_iters < 8) {
        proj_changed = false;
        ++proj_iters;
        for (Term* t : a_apps) {
            if (t->sort()->is_bool_sort()) continue;
            Term* r = find(t);
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted() && sym_color(fn) != Color::AB) continue;
            if (!fn->is_uninterpreted() &&
                (fn->name() == smtlib::MUL || fn->name() == smtlib::DIV || fn->name() == smtlib::MOD)) continue;
            bool all_ok = true;
            std::vector<Term*> nargs;
            nargs.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                auto wit = ab_witness.find(find(p));
                if (wit == ab_witness.end()) { all_ok = false; break; }
                nargs.push_back(wit->second);
            }
            if (!all_ok) continue;
            Term* proj = th.term(fn, nargs);
            if (!fn->is_uninterpreted() && proj->sort()->is_numeric_sort() &&
                (fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS || fn->name() == smtlib::MUL)) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(proj);
                if (!proj->sort()->is_int_sort() || aff.is_integral()) {
                    proj = aff.to_term(th, proj->sort());
                } else {
                    continue;
                }
            }
            if (!seen_proj.insert(proj).second) continue;
            if (term_color(proj) != Color::AB) continue;
            auto cur_w = ab_witness.find(r);
            if (cur_w == ab_witness.end()) {
                ab_witness[r] = proj;
                proj_changed = true;
            } else if (cur_w->second != proj) {
                push_sum(th.mk_eq(cur_w->second, proj));
            }
        }
    }

    std::vector<Term*> shared_list;
    for (Term* t : a_terms) {
        if (!t->sort()->is_bool_sort() && term_color(t) == Color::AB && b_terms.count(t)) {
            shared_list.push_back(t);
        }
    }
    for (size_t i = 0; i < shared_list.size(); ++i) {
        for (size_t j = i + 1; j < shared_list.size(); ++j) {
            if (find(shared_list[i]) == find(shared_list[j])) {
                push_sum(th.mk_eq(shared_list[i], shared_list[j]));
            }
        }
    }
    for (Term* t : shared_list) {
        Term* w = ab_witness[find(t)];
        if (w && w != t) push_sum(th.mk_eq(t, w));
    }

    // Project Bool-sorted applications (e.g. DT testers ((_ is c) u) or AB-shared UF predicates (p u))
    // that A forces equal to true or false through ab_witness (fixes dt_cases004/005 CC lemmas).
    {
        Term* tr_rep = find(th.true_term());
        Term* fa_rep = find(th.false_term());
        for (Term* t : a_apps) {
            if (!t->sort()->is_bool_sort()) continue;
            Term* rt = find(t);
            if (rt != tr_rep && rt != fa_rep) continue;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (!fn->is_tester() && !fn->is_uninterpreted()) continue;
            if (fn->is_uninterpreted() && sym_color(fn) != Color::AB) continue;
            std::vector<Term*> nargs;
            nargs.reserve(app->num_params());
            bool ok = true;
            for (Term* p : app->parameters()) {
                auto wit = ab_witness.find(find(p));
                if (wit == ab_witness.end()) { ok = false; break; }
                nargs.push_back(wit->second);
            }
            if (!ok) continue;
            Term* proj = th.term(fn, nargs);
            if (term_color(proj) != Color::AB) continue;
            push_sum(rt == tr_rep ? proj : th.mk_not(proj));
        }
    }

    // Project A-side/shared disequalities via EQInterpolator + AB-pure witnesses
    auto to_eq_color = [](Color c) {
        switch (c) {
            case Color::A: return EQInterpolator::Color::A;
            case Color::B: return EQInterpolator::Color::B;
            case Color::AB: return EQInterpolator::Color::AB;
        }
        return EQInterpolator::Color::AB;
    };
    auto eq_tc = [&](const Term* t) { return to_eq_color(term_color(t)); };
    for (Literal dl : a_diseqs) {
        Term* f = dl.get_smt_formula(th);
        if (f->is_application() && f->as_app()->function()->name() == smtlib::EQUALS && f->as_app()->num_params() == 2) {
            Term* u = f->as_app()->param(0);
            Term* v = f->as_app()->param(1);
            auto su = ab_witness.find(find(u));
            auto sv = ab_witness.find(find(v));
            if (su != ab_witness.end() && sv != ab_witness.end()) {
                if (su->second == sv->second) return th.false_term();
                push_sum(th.mk_not(th.mk_eq(su->second, sv->second)));
            } else {
                Term* piv = (su != ab_witness.end()) ? su->second : (sv != ab_witness.end() ? sv->second : nullptr);
                if (Term* projected = EQInterpolator::project_mixed_eq(th, u, v, false, piv, eq_tc)) {
                    push_sum(projected);
                }
            }
        } else if (term_color(f) == Color::AB) {
            push_sum(th.mk_not(f));
        }
    }
    if (summary.empty()) {
        for (Term* t : a_terms) {
            if (t->sort()->is_bool_sort() || term_color(t) != Color::AB) continue;
            Term* w = ab_witness[find(t)];
            if (w && w != t) push_sum(th.mk_eq(t, w));
        }
    }
    if (summary.empty()) return th.true_term();
    return th.mk_and(summary);
}

} // namespace smtinterpol
