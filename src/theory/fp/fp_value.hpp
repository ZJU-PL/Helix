#pragma once

#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <cstdint>
#include <optional>
#include <string>

namespace helix::fp {

// Concrete IEEE-754 floating-point value of arbitrary format (eb >= 2, sb >= 2).
// Stored in canonical IEEE-754 bit-vector representation (width eb + sb, where
// all NaNs are canonicalized to sign=0, exp=1^eb, sig=10^(sb-2)).
// Uses MPFR (when HELIX_HAS_MPFR and format fits MPFR limits) with a complete
// SymFPU + GMP fallback (also exposed directly for cross-validation testing).
class FpValue {
public:
    FpValue(uint32_t eb, uint32_t sb, const BigInt& ieee_bv);

    static BigInt canonicalize_ieee_bv(const BigInt& bv, uint32_t eb, uint32_t sb);
    static void split_ieee_bv(uint32_t eb, uint32_t sb, const BigInt& bv,
                              bool& sign, BigInt& exp, BigInt& sig);

    static FpValue from_ieee_bv(uint32_t eb, uint32_t sb, const BigInt& bv);
    static FpValue from_components(bool sign, uint32_t eb, const BigInt& exp,
                                   uint32_t sig_bits, const BigInt& sig);
    static FpValue pos_zero(uint32_t eb, uint32_t sb);
    static FpValue neg_zero(uint32_t eb, uint32_t sb);
    static FpValue zero(uint32_t eb, uint32_t sb, bool sign);
    static FpValue pos_inf(uint32_t eb, uint32_t sb);
    static FpValue neg_inf(uint32_t eb, uint32_t sb);
    static FpValue inf(uint32_t eb, uint32_t sb, bool sign);
    static FpValue nan(uint32_t eb, uint32_t sb);

    // Conversions into FpValue
    static FpValue from_rational(uint32_t eb, uint32_t sb, RoundingMode rm, const Rational& r);
    // Exact conversion of r * 2^pow2_exp in O(1) without materializing 2^pow2_exp.
    static FpValue from_rational_pow2(uint32_t eb, uint32_t sb, RoundingMode rm,
                                      const Rational& r, int64_t pow2_exp);
    static FpValue from_fp(uint32_t target_eb, uint32_t target_sb, RoundingMode rm, const FpValue& src);
    static FpValue from_sbv(uint32_t eb, uint32_t sb, RoundingMode rm, const BigInt& bv, uint32_t bv_width);
    static FpValue from_ubv(uint32_t eb, uint32_t sb, RoundingMode rm, const BigInt& bv, uint32_t bv_width);

    // Accessors
    uint32_t eb() const noexcept { return eb_; }
    uint32_t sb() const noexcept { return sb_; }
    uint32_t ieee_bv_width() const noexcept { return eb_ + sb_; }
    const BigInt& as_ieee_bv() const noexcept { return bv_; }
    bool sign_bit() const noexcept { return bv_.test_bit(eb_ + sb_ - 1); }

    // Structural equality (SMT-LIB `=`: NaN == NaN, +0 != -0)
    bool operator==(const FpValue& o) const noexcept {
        return eb_ == o.eb_ && sb_ == o.sb_ && bv_ == o.bv_;
    }
    bool operator!=(const FpValue& o) const noexcept { return !(*this == o); }

    // Classification predicates (zero-allocation in-place GMP bit scans)
    bool is_zero() const noexcept;
    bool is_normal() const noexcept;
    bool is_subnormal() const noexcept;
    bool is_nan() const noexcept;
    bool is_inf() const noexcept;
    bool is_neg() const noexcept;
    bool is_pos() const noexcept;

    // IEEE-754 comparisons (zero-allocation)
    bool fp_eq(const FpValue& o) const noexcept;
    bool fp_lt(const FpValue& o) const noexcept;
    bool fp_leq(const FpValue& o) const noexcept;
    bool fp_gt(const FpValue& o) const noexcept;
    bool fp_geq(const FpValue& o) const noexcept;

    static bool is_min_max_unspecified(const FpValue& a, const FpValue& b) noexcept;

    // Arithmetic & unary/binary operations
    FpValue fp_abs() const;
    FpValue fp_neg() const;
    FpValue fp_min(const FpValue& o) const;
    FpValue fp_max(const FpValue& o) const;
    FpValue fp_add(RoundingMode rm, const FpValue& o) const;
    FpValue fp_sub(RoundingMode rm, const FpValue& o) const;
    FpValue fp_mul(RoundingMode rm, const FpValue& o) const;
    FpValue fp_div(RoundingMode rm, const FpValue& o) const;
    FpValue fp_fma(RoundingMode rm, const FpValue& b, const FpValue& c) const;
    FpValue fp_sqrt(RoundingMode rm) const;
    FpValue fp_rti(RoundingMode rm) const;
    FpValue fp_rem(const FpValue& o) const;

    // Conversions out of FpValue
    // Returns std::nullopt when unspecified (NaN, Inf, or out-of-range after rounding).
    std::optional<BigInt> to_bv(RoundingMode rm, uint32_t bv_width, bool is_signed) const;
    // Returns std::nullopt for NaN or Inf (unspecified in SMT-LIB).
    std::optional<Rational> to_rational() const;

    std::string to_smt2_string() const;

    // Explicit SymFPU+GMP backend entry points (used as fallback & for MPFR cross-testing)
    static bool has_mpfr() noexcept;
    static FpValue symfpu_from_rational(uint32_t eb, uint32_t sb, RoundingMode rm, const Rational& r);
    static FpValue symfpu_from_rational_pow2(uint32_t eb, uint32_t sb, RoundingMode rm,
                                             const Rational& r, int64_t pow2_exp);
    static FpValue symfpu_from_fp(uint32_t target_eb, uint32_t target_sb, RoundingMode rm, const FpValue& src);
    static FpValue symfpu_from_sbv(uint32_t eb, uint32_t sb, RoundingMode rm, const BigInt& bv, uint32_t bv_width);
    static FpValue symfpu_from_ubv(uint32_t eb, uint32_t sb, RoundingMode rm, const BigInt& bv, uint32_t bv_width);
    FpValue symfpu_add(RoundingMode rm, const FpValue& o) const;
    FpValue symfpu_mul(RoundingMode rm, const FpValue& o) const;
    FpValue symfpu_div(RoundingMode rm, const FpValue& o) const;
    FpValue symfpu_fma(RoundingMode rm, const FpValue& b, const FpValue& c) const;
    FpValue symfpu_sqrt(RoundingMode rm) const;
    FpValue symfpu_rti(RoundingMode rm) const;
    FpValue symfpu_rem(const FpValue& o) const;
    std::optional<BigInt> symfpu_to_bv(RoundingMode rm, uint32_t bv_width, bool is_signed) const;

private:
    struct RawCanonicalTag {};
    FpValue(uint32_t eb, uint32_t sb, BigInt&& canonical_bv, RawCanonicalTag) noexcept
        : eb_(eb), sb_(sb), bv_(std::move(canonical_bv)) {}

    bool sig_is_zero() const noexcept;
    bool exp_is_zero() const noexcept;
    bool exp_is_all_ones() const noexcept;
    BigInt exp_bits() const;
    BigInt sig_bits() const;
    BigInt magnitude_bits() const;

    uint32_t eb_;
    uint32_t sb_;
    BigInt bv_; // canonical eb_ + sb_ bit unsigned integer
};

} // namespace helix::fp
