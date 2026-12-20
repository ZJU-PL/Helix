#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <functional>

namespace smtinterpol {

class CCAnnotation;

// Proof-level array lemma interpolator implementing Christ-Hoenicke-Nutz /
// Hoenicke-Schindler (IJCAR 2018) weak-equivalence summarization over:
//   - selectOverStore (both same-index and different-index branches, incl. AB store projections)
//   - constArray and constArrayEq
//   - constStoreEq (with AB-boundary splitting and iterated @diff weak-equivalence chains)
//   - extDiff, extStore1, and extFinite
//
// Returns a pure AB-symbol interpolant Term* if the lemma is interpolated cleanly,
// or nullptr if the lemma contains mixed terms that require caller-side purification/fallback.
class ArrayInterpolator {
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

    // Build the quantifier-free Hoenicke-Schindler iterated @diff weak-equivalence formula
    // stating that arrays `a` and `b` differ in at most `max_diffs` indices:
    //   a_0 = a; a_{i+1} = store(a_i, (@diff a_i b), (select b (@diff a_i b))); return (a_k = b).
    static Term* build_weak_eq_formula(Theory& th, Term* a, Term* b, size_t max_diffs);

    // Build the explicit store-patch weak-equivalence formula when all differing indices are AB-shared:
    //   (store (... (store a k_1 (select b k_1)) ...) k_m (select b k_m)) = b.
    static Term* build_indexed_weak_eq(Theory& th, Term* a, Term* b, const std::vector<Term*>& ab_indices);
};

} // namespace smtinterpol
