#include "interpolate/la_interpolator.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/proof_engine.hpp"
#include "theory/linar/linar_solve.hpp"

namespace smtinterpol {

Term* LAInterpolator::interpolate_lemma(Theory& th,
                                        const Clause* cls,
                                        const TermColorFn& /*term_color*/,
                                        const LitColorFn& lit_color,
                                        const IsMixedFn& is_mixed,
                                        bool& out_mixed) {
    const ProofNode* pn = cls->proof();
    const LAAnnotation* la = nullptr;
    if (cls->annotation && cls->annotation->is_la()) {
        la = static_cast<const LAAnnotation*>(cls->annotation);
    } else if (pn && pn->is_leaf()) {
        const auto* leaf = static_cast<const LeafNode*>(pn);
        if (leaf->annotation() && leaf->annotation()->is_la()) {
            la = static_cast<const LAAnnotation*>(leaf->annotation());
        }
    }
    if (!la || la->entries().empty()) {
        bool any_a = false, any_b = false;
        for (Literal l : cls->literals()) {
            Color c = lit_color(l);
            if (c == Color::A) any_a = true;
            else if (c == Color::B) any_b = true;
        }
        return (any_a && !any_b) ? th.false_term() : th.true_term();
    }

    SMTAffineTerm sum_a;
    bool strict_a = false;
    bool has_a = false;
    bool has_b = false;
    bool is_real = false;

    for (const auto& entry : la->entries()) {
        Literal lit = entry.lit;
        if (is_mixed(lit.get_smt_formula(th))) out_mixed = true;
        Color c = lit_color(lit);
        if (c == Color::B) { has_b = true; continue; }
        has_a = true; // A or shared (McMillan strength)

        DPLLAtom* a = lit.get_atom();
        if (a->kind() == AtomKind::BoundConstraint) {
            auto* bc = static_cast<BoundConstraint*>(a);
            LinVar* v = bc->var();
            if (!v->is_int) is_real = true;
            SMTAffineTerm vaff;
            if (v->term) {
                vaff.add(Rational::one(), v->term);
            } else {
                Term* st = bc->smt_term();
                if (st && st->is_application() && st->as_app()->num_params() == 2) {
                    std::string_view cmp = st->as_app()->function()->name();
                    bool rev = (cmp == smtlib::GEQ || cmp == smtlib::GT);
                    bool st_strict = (cmp == smtlib::LT || cmp == smtlib::GT);
                    vaff = SMTAffineTerm::from_term(st->as_app()->param(rev ? 1 : 0));
                    vaff.add(Rational::mone(), SMTAffineTerm::from_term(st->as_app()->param(rev ? 0 : 1)));
                    if (lit.is_negated()) {
                        vaff.negate();
                        if (v->is_int) vaff.add(Rational::one());
                        else if (!st_strict) strict_a = true;
                    } else if (st_strict || bc->bound().eps() < 0) {
                        strict_a = true;
                    }
                    sum_a.add(entry.coeff, vaff);
                    continue;
                }
            }
            if (lit.is_positive()) {
                vaff.add(bc->bound().real().negate());
                if (bc->bound().eps() < 0) strict_a = true;
            } else {
                vaff.negate();
                InfinitesimalNumber lb = bc->neg_lower_bound();
                vaff.add(lb.real());
                if (lb.eps() > 0) strict_a = true;
            }
            sum_a.add(entry.coeff, vaff);
        } else if (a->kind() == AtomKind::LAEquality && lit.is_positive()) {
            auto* eq = static_cast<LAEquality*>(a);
            if (!eq->var()->is_int) is_real = true;
            Term* st = eq->smt_term();
            if (st && st->is_application() && st->as_app()->num_params() == 2) {
                SMTAffineTerm eq_aff = SMTAffineTerm::from_term(st->as_app()->param(0));
                eq_aff.add(Rational::mone(), SMTAffineTerm::from_term(st->as_app()->param(1)));
                sum_a.add(entry.coeff, eq_aff);
            }
        }
    }

    if (!has_a) return th.true_term();
    if (!has_b) return th.false_term();

    if (sum_a.is_constant()) {
        int s = sum_a.constant().signum();
        bool sat = strict_a ? (s < 0) : (s <= 0);
        return sat ? th.true_term() : th.false_term();
    }
    bool need_real = is_real || !sum_a.is_integral();
    Sort* arith_s = need_real ? th.real_sort() : th.int_sort();
    if (!arith_s) {
        sum_a.normalize_to_int();
        arith_s = th.int_sort();
    }
    Term* lhs = sum_a.to_term(th, arith_s);
    Term* zero = th.constant(Rational::zero(), arith_s);
    Sort* s2[2] = {arith_s, arith_s};
    return th.term(th.get_function(strict_a ? smtlib::LT : smtlib::LEQ, s2), lhs, zero);
}

} // namespace smtinterpol
