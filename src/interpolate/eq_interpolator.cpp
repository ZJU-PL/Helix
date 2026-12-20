#include "interpolate/eq_interpolator.hpp"
#include "convert/smt_affine_term.hpp"
#include "interpolate/interpolant_purifier.hpp"
#include "logic/smtlib_constants.hpp"

namespace smtinterpol {

Term* EQInterpolator::project_mixed_eq(Theory& th,
                                       Term* lhs,
                                       Term* rhs,
                                       bool positive,
                                       const Term* ab_pivot,
                                       const TermColorFn& term_color) {
    if (!lhs || !rhs) return nullptr;
    auto is_ab = [&](const Term* t) { return t && term_color(t) == Color::AB; };

    // Fast path: direct AB-shared equality
    if (is_ab(lhs) && is_ab(rhs)) {
        Term* eq = th.mk_eq(lhs, rhs);
        return positive ? eq : th.mk_not(eq);
    }

    // Constant numeric difference check: e.g. x = x + k (k != 0) is false
    if (lhs->sort()->is_numeric_sort() && rhs->sort()->is_numeric_sort()) {
        SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
        if (diff.is_constant()) {
            bool eq_val = diff.constant().is_zero();
            return (positive == eq_val) ? th.true_term() : th.false_term();
        }
    }

    // Pivot abstraction: if an AB-shared term equals the A-side endpoint (or B-side endpoint)
    if (ab_pivot && is_ab(ab_pivot)) {
        Term* p = const_cast<Term*>(ab_pivot);
        if (is_ab(lhs) && !is_ab(rhs)) {
            Term* eq = th.mk_eq(lhs, p);
            return positive ? eq : th.mk_not(eq);
        }
        if (is_ab(rhs) && !is_ab(lhs)) {
            Term* eq = th.mk_eq(p, rhs);
            return positive ? eq : th.mk_not(eq);
        }
    }
    return nullptr;
}

Term* EQInterpolator::purify_formula(Theory& th,
                                     Term* formula,
                                     InterpolantPurifier& purifier,
                                     const IsSymbolSharedFn& is_shared) {
    (void)th;
    return purifier.purify(formula, is_shared);
}

} // namespace smtinterpol
