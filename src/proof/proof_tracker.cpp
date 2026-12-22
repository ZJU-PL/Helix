#include "proof/proof_tracker.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <functional>
#include <unordered_map>

namespace helix {

ProofTracker::ProofTracker(Theory& th, bool enabled) noexcept
    : th_(th), enabled_(enabled) {}

Term* ProofTracker::unwrap_top(Term* t) const noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

void ProofTracker::ensure_fns() {
    if (assume_fn_) return;
    Sort* bs = th_.bool_sort();
    Sort* p1[1] = {bs};
    Sort* p3[3] = {bs, bs, bs};
    assume_fn_ = th_.get_or_create_instantiated_fun("assume", {}, p1, bs, FunctionSymbol::INTERNAL);
    axiom_fn_ = th_.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
    oracle_fn_ = th_.get_or_create_instantiated_fun("oracle", {}, p1, bs, FunctionSymbol::INTERNAL);
    res_fn_ = th_.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    quant_fn_ = th_.get_or_create_instantiated_fun("quant", {}, p3, bs, FunctionSymbol::INTERNAL);
}

Term* ProofTracker::mk_raw_not(Term* t) {
    return th_.term(th_.not_fun(), t);
}

Term* ProofTracker::mk_raw_eq(Term* a, Term* b) {
    return th_.term(th_.get_equals_fun(a->sort()->real_sort()), a, b);
}

Term* ProofTracker::mk_or_raw(std::span<Term* const> lits) {
    if (lits.empty()) return th_.false_term();
    if (lits.size() == 1) return lits[0];
    std::vector<Term*> raw;
    raw.reserve(lits.size());
    for (Term* l : lits) raw.push_back(l);
    return th_.term(th_.or_fun(), raw);
}

Term* ProofTracker::asserted(Term* raw_formula) {
    if (!enabled_ || !raw_formula) return nullptr;
    ensure_fns();
    return th_.term(assume_fn_, unwrap_top(raw_formula));
}

Term* ProofTracker::axiom(ResoluteRule rule, std::span<Term* const> lits, std::string_view param) {
    if (!enabled_) return nullptr;
    ensure_fns();
    Term* ct = mk_or_raw(lits);
    Annotation a;
    a.key = th_.intern_string(resolute_rule_name(rule));
    if (!param.empty()) a.value = th_.intern_string(param);
    else a.value = std::monostate{};
    FunctionSymbol* fn = (rule == ResoluteRule::ORACLE) ? oracle_fn_ : axiom_fn_;
    return th_.term(fn, th_.annotated_term({&a, 1}, ct));
}

Term* ProofTracker::resolve(Term* pivot, Term* p1, Term* p2) {
    if (!enabled_ || !pivot || !p1 || !p2) return nullptr;
    ensure_fns();
    return th_.term(res_fn_, pivot, p1, p2);
}

Term* ProofTracker::reflexivity(Term* t) {
    if (!enabled_ || !t) return nullptr;
    Term* eq = mk_raw_eq(t, t);
    return axiom(ResoluteRule::REFL, std::span<Term* const>(&eq, 1));
}

Term* ProofTracker::symmetry(Term* a, Term* b, Term* eq_pf_ab) {
    if (!enabled_ || !a || !b || !eq_pf_ab) return nullptr;
    if (a == b) return eq_pf_ab;
    Term* eq_ab = mk_raw_eq(a, b);
    Term* eq_ba = mk_raw_eq(b, a);
    Term* sym_ax = axiom(ResoluteRule::SYMM, std::array<Term*, 2>{mk_raw_not(eq_ab), eq_ba});
    return resolve(eq_ab, eq_pf_ab, sym_ax);
}

Term* ProofTracker::transitivity(Term* a, Term* b, Term* c, Term* eq_pf_ab, Term* eq_pf_bc) {
    if (!enabled_ || !a || !b || !c) return nullptr;
    if (a == b) return eq_pf_bc ? eq_pf_bc : reflexivity(c);
    if (b == c) return eq_pf_ab ? eq_pf_ab : reflexivity(a);
    if (!eq_pf_ab || !eq_pf_bc) return nullptr;
    Term* eq_ab = mk_raw_eq(a, b);
    Term* eq_bc = mk_raw_eq(b, c);
    Term* eq_ac = mk_raw_eq(a, c);
    Term* tr_ax = axiom(ResoluteRule::TRANS,
                        std::array<Term*, 3>{mk_raw_not(eq_ab), mk_raw_not(eq_bc), eq_ac});
    return resolve(eq_bc, eq_pf_bc, resolve(eq_ab, eq_pf_ab, tr_ax));
}

Term* ProofTracker::congruence(Term* orig, Term* simp,
                               std::span<Term* const> orig_args,
                               std::span<Term* const> simp_args,
                               std::span<Term* const> child_eq_pfs) {
    if (!enabled_ || !orig || !simp) return nullptr;
    if (orig == simp) return reflexivity(orig);
    std::vector<Term*> cl;
    std::vector<std::pair<Term*, Term*>> changed;
    for (size_t i = 0; i < orig_args.size(); ++i) {
        if (orig_args[i] == simp_args[i]) continue;
        if (!child_eq_pfs[i]) return nullptr;
        Term* eq_i = mk_raw_eq(orig_args[i], simp_args[i]);
        cl.push_back(mk_raw_not(eq_i));
        changed.emplace_back(eq_i, child_eq_pfs[i]);
    }
    cl.push_back(mk_raw_eq(orig, simp));
    Term* pf = axiom(ResoluteRule::CONG, cl);
    for (const auto& [eq_i, cpf] : changed) {
        pf = resolve(eq_i, cpf, pf);
    }
    return pf;
}

Term* ProofTracker::quant_cong(QuantifiedFormula* orig, QuantifiedFormula* simp, Term* body_eq_pf) {
    if (!enabled_ || !orig || !simp || !body_eq_pf) return nullptr;
    if (orig == simp) return reflexivity(orig);
    ensure_fns();
    return th_.term(quant_fn_, orig, simp, body_eq_pf);
}

Term* ProofTracker::modus_ponens(Term* pf_a, Term* a, Term* b, Term* eq_pf_ab) {
    if (!enabled_ || !pf_a || !a || !b) return nullptr;
    if (a == b || !eq_pf_ab) return pf_a;
    Term* eq_ab = mk_raw_eq(a, b);
    Term* iff_ax = axiom(ResoluteRule::IFF_MINUS1,
                         std::array<Term*, 3>{mk_raw_not(eq_ab), mk_raw_not(a), b});
    Term* impl_pf = resolve(eq_ab, eq_pf_ab, iff_ax);
    return resolve(a, pf_a, impl_pf);
}

Term* ProofTracker::rewrite_rule(ResoluteRule rule, Term* from, Term* to, std::string_view param) {
    if (!enabled_ || !from || !to) return nullptr;
    Term* eq = th_.term(th_.get_equals_fun(from->sort()->real_sort()), from, to);
    return axiom(rule, std::span<Term* const>(&eq, 1), param);
}

std::pair<Term*, Term*> ProofTracker::expand_defs_with_proof(Term* root) {
    if (!enabled_ || !root) return {root, nullptr};
    std::unordered_map<Term*, std::pair<Term*, Term*>, TermPtrHash, TermPtrEq> memo;
    std::function<std::pair<Term*, Term*>(Term*, int)> go =
        [&](Term* t, int depth) -> std::pair<Term*, Term*> {
        if (!t || depth > 128) return {t, nullptr};
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        std::pair<Term*, Term*> res{t, nullptr};
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_defined() && fn->definition()) {
                std::unordered_map<TermVariable*, Term*> sub;
                auto formals = fn->definition_vars();
                for (size_t i = 0; i < formals.size() && i < app->num_params(); ++i) {
                    sub[formals[i]] = app->param(i);
                }
                Term* unfolded = substitute_term(th_, fn->definition(), sub);
                Term* exp_pf = rewrite_rule(ResoluteRule::EXPAND, t, unfolded);
                auto [final_t, tail_pf] = go(unfolded, depth + 1);
                Term* total_pf = (tail_pf && unfolded != final_t)
                    ? transitivity(t, unfolded, final_t, exp_pf, tail_pf)
                    : exp_pf;
                res = {final_t, total_pf};
            } else {
                std::vector<Term*> oargs, sargs, cpfs;
                bool changed = false;
                for (Term* p : app->parameters()) {
                    auto [sp, cpf] = go(p, depth + 1);
                    if (sp != p) changed = true;
                    oargs.push_back(p);
                    sargs.push_back(sp);
                    cpfs.push_back(cpf);
                }
                if (changed) {
                    Term* nt = th_.term(fn, sargs);
                    Term* cpf = congruence(t, nt, oargs, sargs, cpfs);
                    res = {nt, cpf};
                }
            }
        } else if (t->is_annotated()) {
            auto [st, spf] = go(t->as_annot()->subterm(), depth + 1);
            if (st != t->as_annot()->subterm()) {
                Term* inner = t->as_annot()->subterm();
                Term* del_pf = rewrite_rule(ResoluteRule::DEL_ANNOT, t, inner);
                res = {st, transitivity(t, inner, st, del_pf, spf)};
            }
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            auto [nb, bpf] = go(q->subformula(), depth + 1);
            if (nb != q->subformula() && bpf) {
                Term* nq = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                res = {nq, quant_cong(q, nq->as_quant(), bpf)};
            }
        } else if (t->is_let()) {
            // Preserve `let` for unlet_with_proof; do not silently rewrite inside without proof.
            res = {t, nullptr};
        }
        memo.emplace(t, res);
        return res;
    };
    return go(root, 0);
}

std::pair<Term*, Term*> ProofTracker::unlet_with_proof(Term* root) {
    if (!enabled_ || !root) return {root, nullptr};
    std::unordered_map<Term*, std::pair<Term*, Term*>, TermPtrHash, TermPtrEq> memo;
    std::function<std::pair<Term*, Term*>(Term*, int)> go =
        [&](Term* t, int depth) -> std::pair<Term*, Term*> {
        if (!t || depth > 128) return {t, nullptr};
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        std::pair<Term*, Term*> res{t, nullptr};
        if (t->is_let()) {
            auto* lt = t->as_let();
            std::unordered_map<TermVariable*, Term*> sub;
            auto vs = lt->variables();
            auto vals = lt->values();
            for (size_t i = 0; i < vs.size() && i < vals.size(); ++i) {
                sub[vs[i]] = vals[i];
            }
            Term* body_sub = substitute_term(th_, lt->subterm(), sub);
            Term* exp_pf = rewrite_rule(ResoluteRule::EXPAND, t, body_sub);
            auto [final_t, tail_pf] = go(body_sub, depth + 1);
            Term* total_pf = (tail_pf && body_sub != final_t)
                ? transitivity(t, body_sub, final_t, exp_pf, tail_pf)
                : exp_pf;
            res = {final_t, total_pf};
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::vector<Term*> oargs, sargs, cpfs;
            bool changed = false;
            for (Term* p : app->parameters()) {
                auto [sp, cpf] = go(p, depth + 1);
                if (sp != p) changed = true;
                oargs.push_back(p);
                sargs.push_back(sp);
                cpfs.push_back(cpf);
            }
            if (changed) {
                Term* nt = th_.term(app->function(), sargs);
                res = {nt, congruence(t, nt, oargs, sargs, cpfs)};
            }
        } else if (t->is_annotated()) {
            Term* inner = t->as_annot()->subterm();
            auto [st, spf] = go(inner, depth + 1);
            if (st != inner) {
                Term* del_pf = rewrite_rule(ResoluteRule::DEL_ANNOT, t, inner);
                res = {st, transitivity(t, inner, st, del_pf, spf)};
            }
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            auto [nb, bpf] = go(q->subformula(), depth + 1);
            if (nb != q->subformula() && bpf) {
                Term* nq = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                res = {nq, quant_cong(q, nq->as_quant(), bpf)};
            }
        }
        memo.emplace(t, res);
        return res;
    };
    return go(root, 0);
}

std::pair<Term*, Term*> ProofTracker::strip_annotations_with_proof(Term* root) {
    if (!enabled_ || !root) return {root, nullptr};
    std::unordered_map<Term*, std::pair<Term*, Term*>, TermPtrHash, TermPtrEq> memo;
    std::function<std::pair<Term*, Term*>(Term*, int)> go =
        [&](Term* t, int depth) -> std::pair<Term*, Term*> {
        if (!t || depth > 128) return {t, nullptr};
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        std::pair<Term*, Term*> res{t, nullptr};
        if (t->is_annotated()) {
            Term* inner = t->as_annot()->subterm();
            auto [st, spf] = go(inner, depth + 1);
            Term* del_pf = rewrite_rule(ResoluteRule::DEL_ANNOT, t, inner);
            Term* total_pf = (spf && inner != st)
                ? transitivity(t, inner, st, del_pf, spf)
                : del_pf;
            res = {st, total_pf};
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::vector<Term*> oargs, sargs, cpfs;
            bool changed = false;
            for (Term* p : app->parameters()) {
                auto [sp, cpf] = go(p, depth + 1);
                if (sp != p) changed = true;
                oargs.push_back(p);
                sargs.push_back(sp);
                cpfs.push_back(cpf);
            }
            if (changed) {
                Term* nt = th_.term(app->function(), sargs);
                res = {nt, congruence(t, nt, oargs, sargs, cpfs)};
            }
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            auto [nb, bpf] = go(q->subformula(), depth + 1);
            if (nb != q->subformula() && bpf) {
                Term* nq = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                res = {nq, quant_cong(q, nq->as_quant(), bpf)};
            }
        }
        memo.emplace(t, res);
        return res;
    };
    return go(root, 0);
}

std::pair<Term*, Term*> ProofTracker::lower_match_with_proof(Term* root) {
    if (!enabled_ || !root) return {root, nullptr};
    std::unordered_map<Term*, std::pair<Term*, Term*>, TermPtrHash, TermPtrEq> memo;
    std::function<std::pair<Term*, Term*>(Term*, int)> go =
        [&](Term* t, int depth) -> std::pair<Term*, Term*> {
        if (!t || depth > 128) return {t, nullptr};
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        std::pair<Term*, Term*> res{t, nullptr};
        if (t->is_match()) {
            auto* mt = t->as_match();
            Term* d = mt->data_term();
            Sort* ds = d->sort()->real_sort();
            auto cases = mt->cases();
            auto make_ctor_subst = [&](const MatchTerm::Case& c) {
                std::unordered_map<TermVariable*, Term*> sub;
                if (!c.constructor) {
                    if (!c.vars.empty()) sub[c.vars[0]] = d;
                    return sub;
                }
                const DataTypeConstructor* found = nullptr;
                for (const auto& dc : ds->symbol()->dt_constructors()) {
                    if (dc.name == c.constructor->name()) { found = &dc; break; }
                }
                if (found) {
                    for (size_t k = 0; k < c.vars.size() && k < found->selectors.size(); ++k) {
                        Sort* ss = found->selector_sorts[k]->map_sort(ds->args())->real_sort();
                        Sort* p1[1] = {ds};
                        FunctionSymbol* sf = th_.get_function_with_result(found->selectors[k], {}, ss, p1);
                        sub[c.vars[k]] = th_.term(sf, d);
                    }
                }
                return sub;
            };
            Term* acc = substitute_term(th_, cases.back().body, make_ctor_subst(cases.back()));
            for (size_t i = cases.size() - 1; i > 0; --i) {
                const auto& c = cases[i - 1];
                if (!c.constructor) {
                    acc = substitute_term(th_, c.body, make_ctor_subst(c));
                    continue;
                }
                Term* body = substitute_term(th_, c.body, make_ctor_subst(c));
                std::string_view idx[1] = {c.constructor->name()};
                Sort* p1[1] = {ds};
                FunctionSymbol* tf = th_.get_function_with_result(smtlib::IS, idx, th_.bool_sort(), p1);
                Term* cond = th_.term(tf, d);
                acc = th_.mk_ite(cond, body, acc);
            }
            Term* m_pf = rewrite_rule(ResoluteRule::DT_MATCH, t, acc);
            auto [final_t, tail_pf] = go(acc, depth + 1);
            Term* total_pf = (tail_pf && acc != final_t)
                ? transitivity(t, acc, final_t, m_pf, tail_pf)
                : m_pf;
            res = {final_t, total_pf};
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::vector<Term*> oargs, sargs, cpfs;
            bool changed = false;
            for (Term* p : app->parameters()) {
                auto [sp, cpf] = go(p, depth + 1);
                if (sp != p) changed = true;
                oargs.push_back(p);
                sargs.push_back(sp);
                cpfs.push_back(cpf);
            }
            if (changed) {
                Term* nt = th_.term(app->function(), sargs);
                res = {nt, congruence(t, nt, oargs, sargs, cpfs)};
            }
        } else if (t->is_annotated()) {
            Term* inner = t->as_annot()->subterm();
            auto [st, spf] = go(inner, depth + 1);
            if (st != inner) {
                Term* del_pf = rewrite_rule(ResoluteRule::DEL_ANNOT, t, inner);
                res = {st, transitivity(t, inner, st, del_pf, spf)};
            }
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            auto [nb, bpf] = go(q->subformula(), depth + 1);
            if (nb != q->subformula() && bpf) {
                Term* nq = th_.quantified_formula(q->quantifier(), q->variables(), nb);
                res = {nq, quant_cong(q, nq->as_quant(), bpf)};
            }
        }
        memo.emplace(t, res);
        return res;
    };
    return go(root, 0);
}

} // namespace helix
