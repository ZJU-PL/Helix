#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <functional>

namespace smtinterpol {

// Proof-level congruence closure Craig interpolator
// (modeled after SMTInterpol's CCInterpolator.java).
class CCInterpolator {
public:
    enum class Color : uint8_t { A = 1, B = 2, AB = 3 };

    using TermColorFn = std::function<Color(const Term*)>;
    using LitColorFn = std::function<Color(Literal)>;
    using SymColorFn = std::function<Color(FunctionSymbol*)>;
    using IsMixedFn = std::function<bool(const Term*)>;

    static Term* interpolate_lemma(Theory& th,
                                   const Clause* cls,
                                   const TermColorFn& term_color,
                                   const LitColorFn& lit_color,
                                   const SymColorFn& sym_color,
                                   const IsMixedFn& is_mixed,
                                   bool& out_mixed);
};

} // namespace smtinterpol
