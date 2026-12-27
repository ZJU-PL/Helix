#pragma once

#include "logic/bigint.hpp"
#include "mcsat/function_ref.hpp"
#include "mcsat/mcsat_types.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

// === Modular arithmetic over prime field F_p (canonical representatives in [0, p - 1]) ===

BigInt ff_norm(const BigInt& a, const BigInt& p);
BigInt ff_add(const BigInt& a, const BigInt& b, const BigInt& p);
BigInt ff_sub(const BigInt& a, const BigInt& b, const BigInt& p);
BigInt ff_neg(const BigInt& a, const BigInt& p);
BigInt ff_mul(const BigInt& a, const BigInt& b, const BigInt& p);
BigInt ff_inv(const BigInt& a, const BigInt& p); // requires a % p != 0
BigInt ff_pow(const BigInt& base, const BigInt& exp, const BigInt& p);

// === Univariate polynomial over F_p[x] (dense ascending degrees, leading coeff != 0) ===

struct FfUPoly {
    std::vector<BigInt> coeffs; // empty == zero polynomial

    static FfUPoly zero() { return {}; }
    static FfUPoly constant(const BigInt& c, const BigInt& p);
    static FfUPoly linear(const BigInt& a, const BigInt& b, const BigInt& p); // a*x + b

    bool is_zero() const noexcept { return coeffs.empty(); }
    bool is_constant() const noexcept { return coeffs.size() <= 1; }
    size_t degree() const noexcept { return coeffs.empty() ? 0u : coeffs.size() - 1u; }
    const BigInt& lc() const noexcept { return coeffs.back(); }

    void trim();
    void make_monic(const BigInt& p);
    BigInt eval(const BigInt& x, const BigInt& p) const;

    static FfUPoly add(const FfUPoly& a, const FfUPoly& b, const BigInt& p);
    static FfUPoly sub(const FfUPoly& a, const FfUPoly& b, const BigInt& p);
    static FfUPoly mul(const FfUPoly& a, const FfUPoly& b, const BigInt& p);
    static FfUPoly scale(const FfUPoly& a, const BigInt& c, const BigInt& p);
    static void div_rem(const FfUPoly& a, const FfUPoly& b, const BigInt& p,
                        FfUPoly& out_q, FfUPoly& out_r);
    static FfUPoly mod(const FfUPoly& a, const FfUPoly& b, const BigInt& p);
    static FfUPoly gcd(FfUPoly a, FfUPoly b, const BigInt& p); // returns monic gcd
    static FfUPoly pow_mod(const FfUPoly& base, const BigInt& exp,
                           const FfUPoly& modulus, const BigInt& p);

    // Finds all distinct roots of `f` in F_p via Cantor-Zassenhaus (sorted ascending).
    // Precondition: !f.is_zero().
    static void find_roots(const FfUPoly& f, const BigInt& p,
                           std::vector<BigInt>& out_roots, uint64_t& rng_state);
};

// === Multivariate polynomial arithmetic over F_p (reusing CanonicalPoly representation) ===

// Reduces all coefficients mod p, merges like monomials, removes zeros.
void ff_poly_canonicalize(CanonicalPoly& poly, const BigInt& p);
// Canonicalizes mod p and scales leading coefficient to 1 (preserving zero-set).
void ff_poly_make_monic(CanonicalPoly& poly, const BigInt& p);
// Cleans a zero-set polynomial in F_p: Fermat degree reduction (when p fits in uint32_t),
// monomial exponent collapse (c * x^a * y^b = 0 <=> x*y = 0), and monic normalization.
void ff_poly_clean_zero(CanonicalPoly& poly, const BigInt& p);

CanonicalPoly ff_poly_from_const(const BigInt& c, const BigInt& p);
CanonicalPoly ff_poly_add(const CanonicalPoly& a, const CanonicalPoly& b, const BigInt& p);
CanonicalPoly ff_poly_sub(const CanonicalPoly& a, const CanonicalPoly& b, const BigInt& p);
CanonicalPoly ff_poly_neg(const CanonicalPoly& a, const BigInt& p);
CanonicalPoly ff_poly_mul(const CanonicalPoly& a, const CanonicalPoly& b, const BigInt& p);
CanonicalPoly ff_poly_scale(const CanonicalPoly& a, const BigInt& c, const BigInt& p);

// Substitutes `pos_var -> const_val` (mod p) in `poly`.
CanonicalPoly ff_poly_substitute_const(const CanonicalPoly& poly, TermId pos_var,
                                       const BigInt& const_val, const BigInt& p);
// Substitutes `pos_var -> new_var` (mod p) in `poly`.
CanonicalPoly ff_poly_substitute_var(const CanonicalPoly& poly, TermId pos_var,
                                     TermId new_var, const BigInt& p);

// Evaluates `poly` under a complete variable assignment (returning value in [0, p-1]).
using FfEvalVarFn = FunctionRef<bool(TermId pos_var, BigInt& out_val)>;
bool ff_poly_eval_full(const CanonicalPoly& poly, const BigInt& p,
                       FfEvalVarFn get_var, BigInt& out_val);

// Evaluates all variables EXCEPT `top_var` to produce a univariate FfUPoly in `top_var`.
bool ff_poly_to_univariate(const CanonicalPoly& poly, TermId top_var, const BigInt& p,
                           FfEvalVarFn get_var, FfUPoly& out_upoly);

// === Model-guided RegSer / Euclidean pseudo-division conflict explanation over F_p ===
//
// Given unit constraints in `top_var` (`eq_polys` asserted == 0, `ne_polys` asserted != 0)
// that have no common solution for `top_var in F_p` under assignment `get_var` (over lower vars),
// produces lower-variable side conditions:
//   - `out_e_eq`: non-constant polynomials evaluating to 0 under `get_var`
//   - `out_e_ne`: non-constant polynomials evaluating to != 0 under `get_var`
// such that:
//   (AND_{e in out_e_eq} e == 0) /\ (AND_{e in out_e_ne} e != 0)
//   /\ (AND_{f in eq_polys} f == 0) /\ (AND_{g in ne_polys} g != 0)
// is UNSAT over F_p (for all values of `top_var`).
void ff_explain_conflict_polys(TermId top_var,
                               const BigInt& p,
                               const std::vector<CanonicalPoly>& eq_polys,
                               const std::vector<CanonicalPoly>& ne_polys,
                               FfEvalVarFn get_var,
                               std::vector<CanonicalPoly>& out_e_eq,
                               std::vector<CanonicalPoly>& out_e_ne);

} // namespace helix::mcsat
