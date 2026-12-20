#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/cclosure/cc_term.hpp"

#include <cstdint>
#include <functional>

namespace smtinterpol {

// Proof-level Craig interpolator for algebraic DataType lemmas
// (modeled after SMTInterpol's DatatypeInterpolator.java and DatatypeCycleInterpolator.java).
//
// Handles:
//   - dtDisjoint, dtInject, dtConstructor, dtProject, dtTester, dtUnique, dtExhaust, dtCycle.
class DatatypeInterpolator {
public:
    enum class Color : uint8_t { A = 1, B = 2, AB = 3 };

    using TermColorFn = std::function<Color(const Term*)>;
    using LitColorFn = std::function<Color(Literal)>;

    static Term* interpolate_lemma(Theory& th,
                                   const Clause* cls,
                                   const CCAnnotation* ann,
                                   const TermColorFn& term_color,
                                   const LitColorFn& lit_color,
                                   bool& out_mixed);
};

} // namespace smtinterpol
