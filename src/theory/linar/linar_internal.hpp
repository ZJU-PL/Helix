#pragma once

#include "theory/linar/linar_solve.hpp"

namespace helix {

inline Rational la_signed_coeff(Literal r, const Rational& mag, bool is_lower) noexcept {
    if (is_lower && !r.is_null() && r.get_atom() && r.get_atom()->kind() == AtomKind::LAEquality) {
        return mag.negate();
    }
    return mag;
}

} // namespace helix
