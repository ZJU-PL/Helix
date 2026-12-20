#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <functional>

namespace smtinterpol {

class InterpolantPurifier;

// Mixed-equality and offset-equality interpolation helper
// (modeled after SMTInterpol's EQInterpolator.java).
class EQInterpolator {
public:
    enum class Color : uint8_t { A = 1, B = 2, AB = 3 };

    using TermColorFn = std::function<Color(const Term*)>;
    using IsSymbolSharedFn = std::function<bool(FunctionSymbol*)>;

    // Build an AB-pure interpolant for a mixed equality `lhs = rhs` (or its negation)
    // using an AB-shared pivot witness when available, or offset-difference normalization.
    static Term* project_mixed_eq(Theory& th,
                                  Term* lhs,
                                  Term* rhs,
                                  bool positive,
                                  const Term* ab_pivot,
                                  const TermColorFn& term_color);

    // Purify residual non-shared subterms inside a candidate interpolant formula.
    static Term* purify_formula(Theory& th,
                                Term* formula,
                                InterpolantPurifier& purifier,
                                const IsSymbolSharedFn& is_shared);
};

} // namespace smtinterpol
