#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/linked_hash_map.hpp"

#include <string>
#include <vector>

namespace smtinterpol {

// Exact linear affine combination: sum_i (c_i * t_i) + constant_
// Preserves insertion order of summands for determinism.
class SMTAffineTerm {
public:
    SMTAffineTerm() = default;
    explicit SMTAffineTerm(Rational c) : constant_(std::move(c)) {}
    explicit SMTAffineTerm(Term* t);
    SMTAffineTerm(Rational coeff, Term* t);

    static SMTAffineTerm from_term(Term* t);

    void add(const Rational& c);
    void add(const Rational& coeff, Term* t);
    void add(const SMTAffineTerm& other);
    void add(const Rational& factor, const SMTAffineTerm& other);
    void mul(const Rational& factor);
    void negate();
    void clear();

    bool is_constant() const noexcept { return summands_.empty(); }
    bool is_zero() const noexcept { return summands_.empty() && constant_.is_zero(); }
    const Rational& constant() const noexcept { return constant_; }
    void set_constant(Rational c) noexcept { constant_ = std::move(c); }
    const LinkedHashMap<Term*, Rational, TermPtrHash, TermPtrEq>& summands() const noexcept {
        return summands_;
    }
    size_t num_summands() const noexcept { return summands_.size(); }

    // GCD of all summand coefficients (0 if constant)
    Rational gcd_coeffs() const;
    // Normalize so that all coefficients (and constant if integral) have gcd 1, leading coeff > 0
    Rational normalize_gcd();
    // Ensure all summand coefficients are integers by multiplying by lcm of denominators
    Rational normalize_to_int();
    bool is_integral() const noexcept;

    Term* to_term(Theory& theory, Sort* sort) const;
    std::string to_string() const;

    bool operator==(const SMTAffineTerm& o) const;

private:
    LinkedHashMap<Term*, Rational, TermPtrHash, TermPtrEq> summands_;
    Rational constant_ = Rational::zero();
};

} // namespace smtinterpol
