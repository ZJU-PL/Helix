#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::opt {

// Exact optimization value: inf_coeff * oo + finite + eps_coeff * epsilon,
// where inf_coeff in {-1, 0, +1}, finite is an exact Rational (0 when infinite),
// and eps_coeff is in {-1, 0, +1} (0 when infinite; -1 means open upper limit r - eps,
// +1 means open lower limit r + eps).
struct OptValue {
    int8_t inf_coeff = 0; // -1: -oo, 0: finite, +1: +oo
    Rational finite = Rational::zero();
    int8_t eps_coeff = 0; // -1, 0, +1

    static OptValue zero() noexcept { return OptValue{0, Rational::zero(), 0}; }
    static OptValue pos_inf() noexcept { return OptValue{1, Rational::zero(), 0}; }
    static OptValue neg_inf() noexcept { return OptValue{-1, Rational::zero(), 0}; }
    static OptValue from_rational(Rational r, int8_t eps = 0) noexcept {
        return OptValue{0, std::move(r), eps};
    }

    bool is_finite() const noexcept { return inf_coeff == 0; }
    bool is_pos_inf() const noexcept { return inf_coeff > 0; }
    bool is_neg_inf() const noexcept { return inf_coeff < 0; }
    bool is_infinite() const noexcept { return inf_coeff != 0; }
    bool has_eps() const noexcept { return inf_coeff == 0 && eps_coeff != 0; }

    OptValue negate() const {
        if (inf_coeff != 0) return OptValue{static_cast<int8_t>(-inf_coeff), Rational::zero(), 0};
        return OptValue{0, finite.negate(), static_cast<int8_t>(-eps_coeff)};
    }

    OptValue add_rational(const Rational& r) const {
        if (inf_coeff != 0) return *this;
        return OptValue{0, finite.add(r), eps_coeff};
    }

    int compare_to(const OptValue& o) const noexcept {
        if (inf_coeff != o.inf_coeff) return inf_coeff < o.inf_coeff ? -1 : 1;
        if (inf_coeff != 0) return 0;
        int c = finite.compare_to(o.finite);
        if (c != 0) return c;
        if (eps_coeff != o.eps_coeff) return eps_coeff < o.eps_coeff ? -1 : 1;
        return 0;
    }

    bool operator==(const OptValue& o) const noexcept { return compare_to(o) == 0; }
    bool operator!=(const OptValue& o) const noexcept { return compare_to(o) != 0; }
    bool operator<(const OptValue& o) const noexcept { return compare_to(o) < 0; }
    bool operator<=(const OptValue& o) const noexcept { return compare_to(o) <= 0; }
    bool operator>(const OptValue& o) const noexcept { return compare_to(o) > 0; }
    bool operator>=(const OptValue& o) const noexcept { return compare_to(o) >= 0; }

    // Converts to an AST expression matching Z3's Z3_optimize_get_lower/upper:
    // oo, (* (- 1) oo), b, b + epsilon, b + (-1)*epsilon.
    // `fallback_sort` is used only when Int/Real sorts are absent in `th` (e.g. QF_BV).
    Term* to_term(Theory& th, bool prefer_int = true, Sort* fallback_sort = nullptr) const;

    // Converts to a 3-element vector [inf_coeff, finite, eps_coeff] matching Z3's
    // Z3_optimize_get_lower_as_vector / Z3_optimize_get_upper_as_vector.
    std::vector<Term*> to_vector_terms(Theory& th) const;

    // Formats as SMT-LIB2 string for `(get-objectives)`.
    std::string format_smt2() const;
};

} // namespace helix::opt
