#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <functional>
#include <optional>
#include <utility>
#include <vector>

namespace helix {

struct ValueEqCallbacks {
    // Optional: decide equivalence of two RegLan terms. Return std::nullopt if undecidable.
    std::function<std::optional<bool>(Term*, Term*)> regex_equiv;
    // Optional: return the model's finite universe for an uninterpreted sort U.
    // Callers should only supply this once the model's U-domain is finalized.
    std::function<std::vector<Term*>(Sort*)> uninterp_universe;
};

// Enumerate all canonical values of a finite sort up to `max_card` elements.
// Supports Bool, RoundingMode, BitVec, FloatingPoint (canonical NaN), FiniteField,
// and non-recursive (including parametric) Datatype sorts built from finite fields.
// Returns false if the sort is infinite, unsupported, or exceeds `max_card`.
bool enumerate_finite_domain(Theory& th, Sort* sort, size_t max_card, std::vector<Term*>& out);

// Check whether `t` is `(as const _) v`, storing `v` in `def_out`.
bool is_const_array_term(Term* t, Term*& def_out);

// Unwrap a chain of `store` applications into its base term and deduplicated (key, val)
// entries in newest-first order (so the first matching key wins).
void unwrap_array_model_val(Theory& th, Term* t, Term*& base_out,
                            std::vector<std::pair<Term*, Term*>>& entries,
                            const ValueEqCallbacks& cb, bool& verifiable);

// Shared extensional value equality for model evaluation and validation.
// Compares scalars (numeric, FloatingPoint, FiniteField, String, RoundingMode, RegLan via
// callback), datatype constructors recursively, and arrays extensionally (with finite-domain
// pointwise checks for Bool, RoundingMode, BitVec, FloatingPoint, FiniteField, small Datatypes,
// and optional uninterpreted-sort universes via callback).
bool model_values_equal_ext(Theory& th, Term* a, Term* b,
                            const ValueEqCallbacks& cb, bool& verifiable);

inline bool model_values_equal_ext(Theory& th, Term* a, Term* b) {
    bool verifiable = true;
    static const ValueEqCallbacks kEmpty;
    return model_values_equal_ext(th, a, b, kEmpty, verifiable);
}

} // namespace helix
