#include "theory/fp/fp_value.hpp"

#include "theory/fp/symfpu_concrete.hpp"

#ifdef HELIX_HAS_MPFR
#ifndef MPFR_USE_C99_FEATURE
#define MPFR_USE_C99_FEATURE 1
#endif
#include <mpfr.h>
#endif

#include <symfpu/core/add.h>
#include <symfpu/core/classify.h>
#include <symfpu/core/compare.h>
#include <symfpu/core/convert.h>
#include <symfpu/core/divide.h>
#include <symfpu/core/fma.h>
#include <symfpu/core/multiply.h>
#include <symfpu/core/packing.h>
#include <symfpu/core/remainder.h>
#include <symfpu/core/sign.h>
#include <symfpu/core/sqrt.h>
#include <symfpu/core/unpackedFloat.h>

#include <cassert>
#include <mutex>
#include <sstream>
#include <utility>

namespace helix::fp {

namespace {

using ConcreteUnpacked = ::symfpu::unpackedFloat<SymFpuConcreteTraits>;

inline BigInt mask_bits(const BigInt& v, uint32_t width) {
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(width));
    return r;
}

inline std::string to_bin_str(const BigInt& v, uint32_t width) {
    std::string s(width, '0');
    for (uint32_t i = 0; i < width; ++i) {
        if (v.test_bit(width - 1 - i)) {
            s[i] = '1';
        }
    }
    return s;
}

inline ConcreteUnpacked unpack_concrete(uint32_t eb, uint32_t sb, const BigInt& ieee_bv) {
    SymFpuTypeInfo fmt(eb, sb);
    SymFpuBv<false> packed(eb + sb, ieee_bv);
    return ::symfpu::unpack<SymFpuConcreteTraits>(fmt, packed);
}

inline FpValue pack_concrete(uint32_t eb, uint32_t sb, const ConcreteUnpacked& uf) {
    SymFpuTypeInfo fmt(eb, sb);
    SymFpuBv<false> packed = ::symfpu::pack<SymFpuConcreteTraits>(fmt, uf);
    return FpValue(eb, sb, packed.value());
}

#ifdef HELIX_HAS_MPFR

// Check if (eb, sb) fits safely inside MPFR's exponent and precision bounds
// (with extra margin for mpfr_round_nearest_away which needs prec+1 and emin-1).
inline bool can_use_mpfr(uint32_t eb, uint32_t sb) noexcept {
    const uint32_t max_eb = (mp_bits_per_limb >= 64) ? 58u : 28u;
    if (eb < 2 || sb < 2 || eb > max_eb) return false;
    if (static_cast<mpfr_prec_t>(sb) > MPFR_PREC_MAX - 2) return false;
    const int64_t exp_max = (int64_t{1} << (eb - 1)) - 1;
    const int64_t exp_min = 1 - exp_max;
    const int64_t mpfr_emax = exp_max + 1;
    const int64_t mpfr_emin = exp_min - static_cast<int64_t>(sb) + 2;
    if (mpfr_emin <= static_cast<int64_t>(mpfr_get_emin_min()) + 2) return false;
    if (mpfr_emax >= static_cast<int64_t>(mpfr_get_emax_max()) - 2) return false;
    return mpfr_emin <= mpfr_emax;
}

inline int64_t ieee_exp_max(uint32_t eb) noexcept {
    return (int64_t{1} << (eb - 1)) - 1;
}

inline int64_t ieee_exp_min(uint32_t eb) noexcept {
    return 1 - ieee_exp_max(eb);
}

inline int64_t exp_bias(uint32_t eb) noexcept {
    return ieee_exp_max(eb);
}

inline int64_t mpfr_fmt_emax(uint32_t eb) noexcept {
    return ieee_exp_max(eb) + 1;
}

inline int64_t mpfr_fmt_emin(uint32_t eb, uint32_t sb) noexcept {
    return ieee_exp_min(eb) - static_cast<int64_t>(sb) + 2;
}

inline mpfr_rnd_t rm_to_mpfr(RoundingMode rm) noexcept {
    switch (rm) {
        case RoundingMode::RNA: return MPFR_RNDNA;
        case RoundingMode::RNE: return MPFR_RNDN;
        case RoundingMode::RTN: return MPFR_RNDD;
        case RoundingMode::RTP: return MPFR_RNDU;
        case RoundingMode::RTZ: return MPFR_RNDZ;
        default: return MPFR_RNDN;
    }
}

// RAII guard saving/restoring MPFR exponent range.
// When MPFR is built without TLS (mpfr_buildopt_tls_p() == 0), acquires a process-wide
// mutex so concurrent contexts cannot race on MPFR's global emin/emax.
class MpfrRangeGuard {
public:
    MpfrRangeGuard()
        : lock_(global_mutex(), std::defer_lock) {
        if (!mpfr_buildopt_tls_p()) lock_.lock();
        saved_emin_ = mpfr_get_emin();
        saved_emax_ = mpfr_get_emax();
    }

    MpfrRangeGuard(uint32_t eb, uint32_t sb)
        : lock_(global_mutex(), std::defer_lock) {
        if (!mpfr_buildopt_tls_p()) lock_.lock();
        saved_emin_ = mpfr_get_emin();
        saved_emax_ = mpfr_get_emax();
        set_format(eb, sb);
    }

    ~MpfrRangeGuard() noexcept {
        mpfr_set_emin(saved_emin_);
        mpfr_set_emax(saved_emax_);
    }

    MpfrRangeGuard(const MpfrRangeGuard&) = delete;
    MpfrRangeGuard& operator=(const MpfrRangeGuard&) = delete;

    static void set_full_range() noexcept {
        mpfr_set_emin(mpfr_get_emin_min());
        mpfr_set_emax(mpfr_get_emax_max());
    }

    static void set_format(uint32_t eb, uint32_t sb) noexcept {
        int r1 = mpfr_set_emax(static_cast<mpfr_exp_t>(mpfr_fmt_emax(eb)));
        int r2 = mpfr_set_emin(static_cast<mpfr_exp_t>(mpfr_fmt_emin(eb, sb)));
        assert(r1 == 0 && r2 == 0);
        (void)r1;
        (void)r2;
    }

private:
    static std::mutex& global_mutex() {
        static std::mutex mu;
        return mu;
    }

    std::unique_lock<std::mutex> lock_;
    mpfr_exp_t saved_emin_;
    mpfr_exp_t saved_emax_;
};

// RAII wrapper for a stack-local mpfr_t.
struct LocalMpfr {
    mpfr_t v;
    explicit LocalMpfr(uint32_t prec) { mpfr_init2(v, static_cast<mpfr_prec_t>(prec)); }
    ~LocalMpfr() { mpfr_clear(v); }
    LocalMpfr(const LocalMpfr&) = delete;
    LocalMpfr& operator=(const LocalMpfr&) = delete;
};

// RAII wrapper for a stack-local mpq_t.
struct LocalMpq {
    mpq_t q;
    LocalMpq() { mpq_init(q); }
    ~LocalMpq() { mpq_clear(q); }
    LocalMpq(const LocalMpq&) = delete;
    LocalMpq& operator=(const LocalMpq&) = delete;
};

// Load canonical FpValue directly into mpfr_t via GMP limbs (zero string allocation).
// Assumes full MPFR exponent range is active and prec(dst) == fp.sb().
void fp_to_mpfr(const FpValue& fp, mpfr_t dst) {
    const uint32_t eb = fp.eb();
    const uint32_t sb = fp.sb();
    if (fp.is_nan()) {
        mpfr_set_nan(dst);
        return;
    }
    const int sign = fp.sign_bit() ? -1 : 1;
    if (fp.is_inf()) {
        mpfr_set_inf(dst, sign);
        return;
    }
    if (fp.is_zero()) {
        mpfr_set_zero(dst, sign);
        return;
    }
    const uint32_t sig_w = sb - 1;
    const int64_t bias = exp_bias(eb);
    bool dummy_sign = false;
    BigInt bv_exp, bv_sig;
    FpValue::split_ieee_bv(eb, sb, fp.as_ieee_bv(), dummy_sign, bv_exp, bv_sig);

    int64_t exp2 = 0;
    if (bv_exp.is_zero()) {
        // Subnormal: (-1)^sign * bv_sig * 2^(1 - bias - (sb - 1))
        exp2 = (1 - bias) - static_cast<int64_t>(sig_w);
    } else {
        // Normal: (-1)^sign * (2^(sb - 1) + bv_sig) * 2^(bv_exp - bias - (sb - 1))
        mpz_setbit(bv_sig.raw(), static_cast<mp_bitcnt_t>(sig_w));
        exp2 = (static_cast<int64_t>(bv_exp.to_u64()) - bias) - static_cast<int64_t>(sig_w);
    }
    int tern = mpfr_set_z_2exp(dst, bv_sig.raw(), static_cast<mpfr_exp_t>(exp2), MPFR_RNDN);
    assert(tern == 0);
    (void)tern;
    if (sign < 0) {
        mpfr_neg(dst, dst, MPFR_RNDN);
    }
}

// Convert mpfr_t (already rounded & subnormalized for format (eb, sb)) to FpValue
// directly via mpfr_get_z_2exp (zero string allocation).
FpValue mpfr_to_fp(uint32_t eb, uint32_t sb, const mpfr_t src) {
    if (mpfr_nan_p(src)) {
        return FpValue::nan(eb, sb);
    }
    const bool neg = (mpfr_signbit(src) != 0);
    if (mpfr_zero_p(src)) {
        return FpValue::zero(eb, sb, neg);
    }
    if (mpfr_inf_p(src)) {
        return FpValue::inf(eb, sb, neg);
    }
    const uint32_t sig_w = sb - 1;
    BigInt mant;
    // src == mant * 2^exp2, with 2^(sb - 1) <= |mant| < 2^sb.
    const mpfr_exp_t exp2 = mpfr_get_z_2exp(mant.raw(), src);
    mpz_abs(mant.raw(), mant.raw());

    const int64_t biased = static_cast<int64_t>(exp2) + static_cast<int64_t>(sig_w) + exp_bias(eb);
    if (biased > 0) {
        // Normal: strip implicit leading 1 bit at sig_w and pack exponent.
        mpz_clrbit(mant.raw(), static_cast<mp_bitcnt_t>(sig_w));
        BigInt bv_exp(static_cast<uint64_t>(biased));
        return FpValue::from_components(neg, eb, bv_exp, sig_w, mant);
    }
    // Subnormal: align mantissa to 2^(1 - bias - sig_w), shift = 1 - biased >= 1.
    const uint64_t shift = static_cast<uint64_t>(1 - biased);
    mpz_fdiv_q_2exp(mant.raw(), mant.raw(), static_cast<mp_bitcnt_t>(shift));
    return FpValue::from_components(neg, eb, BigInt::zero(), sig_w, mant);
}

// Common MPFR finish sequence: optional range check + IEEE subnormalization + pack.
inline FpValue mpfr_finish_and_pack(uint32_t eb, uint32_t sb, RoundingMode rm,
                                    mpfr_t res, int ternary, bool check_range) {
    const mpfr_rnd_t rm_m = rm_to_mpfr(rm);
    if (check_range && mpfr_regular_p(res)) {
        ternary = (rm == RoundingMode::RNA)
                      ? mpfr_round_nearest_away(mpfr_check_range, res, ternary)
                      : mpfr_check_range(res, ternary, rm_m);
    }
    mpfr_subnormalize(res, ternary, rm_m);
    return mpfr_to_fp(eb, sb, res);
}

// Dispatch an MPFR operation that accepts (res, args..., rnd) under format (eb, sb).
template <typename MpfrFn, typename... Args>
inline FpValue mpfr_eval_rounded(uint32_t eb, uint32_t sb, RoundingMode rm,
                                 bool check_range, MpfrFn fn, Args&&... args) {
    MpfrRangeGuard::set_format(eb, sb);
    LocalMpfr res(sb);
    int i = (rm == RoundingMode::RNA)
                ? mpfr_round_nearest_away(fn, res.v, std::forward<Args>(args)...)
                : fn(res.v, std::forward<Args>(args)..., rm_to_mpfr(rm));
    return mpfr_finish_and_pack(eb, sb, rm, res.v, i, check_range);
}

#endif // HELIX_HAS_MPFR

} // namespace

// ============================================================================
// Static constructors & helpers
// ============================================================================

bool FpValue::has_mpfr() noexcept {
#ifdef HELIX_HAS_MPFR
    return true;
#else
    return false;
#endif
}

BigInt FpValue::canonicalize_ieee_bv(const BigInt& bv, uint32_t eb, uint32_t sb) {
    const uint32_t total = eb + sb;
    const uint32_t sig_w = sb - 1;
    BigInt masked = mask_bits(bv, total);
    const bool exp_all1 =
        mpz_scan0(masked.raw(), static_cast<mp_bitcnt_t>(sig_w)) >= static_cast<mp_bitcnt_t>(total - 1);
    const bool sig_nz =
        mpz_scan1(masked.raw(), 0) < static_cast<mp_bitcnt_t>(sig_w);
    if (exp_all1 && sig_nz) {
        // Canonical NaN: sign=0, exp=1^eb, sig=10^(sb-2)
        BigInt exp_mask = BigInt::pow2(eb) - BigInt::one();
        return (exp_mask << sig_w) | BigInt::pow2(sig_w - 1);
    }
    return masked;
}

void FpValue::split_ieee_bv(uint32_t eb, uint32_t sb, const BigInt& bv,
                            bool& sign, BigInt& exp, BigInt& sig) {
    const uint32_t total = eb + sb;
    const uint32_t sig_w = sb - 1;
    BigInt masked = mask_bits(bv, total);
    sign = masked.test_bit(total - 1);
    mpz_fdiv_r_2exp(sig.raw(), masked.raw(), static_cast<mp_bitcnt_t>(sig_w));
    mpz_fdiv_q_2exp(exp.raw(), masked.raw(), static_cast<mp_bitcnt_t>(sig_w));
    mpz_fdiv_r_2exp(exp.raw(), exp.raw(), static_cast<mp_bitcnt_t>(eb));
}

FpValue::FpValue(uint32_t eb, uint32_t sb, const BigInt& ieee_bv)
    : eb_(eb), sb_(sb), bv_(canonicalize_ieee_bv(ieee_bv, eb, sb)) {
    assert(eb >= 2 && sb >= 2);
}

FpValue FpValue::from_ieee_bv(uint32_t eb, uint32_t sb, const BigInt& bv) {
    return FpValue(eb, sb, bv);
}

FpValue FpValue::from_components(bool sign, uint32_t eb, const BigInt& exp,
                                 uint32_t sig_w, const BigInt& sig) {
    assert(eb >= 2 && sig_w >= 1);
    const uint32_t sb = sig_w + 1;
    BigInt combined = mask_bits(exp, eb);
    mpz_mul_2exp(combined.raw(), combined.raw(), static_cast<mp_bitcnt_t>(sig_w));
    BigInt s = mask_bits(sig, sig_w);
    mpz_ior(combined.raw(), combined.raw(), s.raw());
    if (sign) {
        mpz_setbit(combined.raw(), static_cast<mp_bitcnt_t>(eb + sig_w));
    }
    return FpValue(eb, sb, combined);
}

FpValue FpValue::pos_zero(uint32_t eb, uint32_t sb) {
    assert(eb >= 2 && sb >= 2);
    return FpValue(eb, sb, BigInt(), RawCanonicalTag{});
}

FpValue FpValue::neg_zero(uint32_t eb, uint32_t sb) {
    assert(eb >= 2 && sb >= 2);
    BigInt v;
    mpz_setbit(v.raw(), static_cast<mp_bitcnt_t>(eb + sb - 1));
    return FpValue(eb, sb, std::move(v), RawCanonicalTag{});
}

FpValue FpValue::zero(uint32_t eb, uint32_t sb, bool sign) {
    return sign ? neg_zero(eb, sb) : pos_zero(eb, sb);
}

FpValue FpValue::pos_inf(uint32_t eb, uint32_t sb) {
    assert(eb >= 2 && sb >= 2);
    BigInt v = (BigInt::pow2(eb) - BigInt::one()) << (sb - 1);
    return FpValue(eb, sb, std::move(v), RawCanonicalTag{});
}

FpValue FpValue::neg_inf(uint32_t eb, uint32_t sb) {
    assert(eb >= 2 && sb >= 2);
    BigInt v = (BigInt::pow2(eb) - BigInt::one()) << (sb - 1);
    mpz_setbit(v.raw(), static_cast<mp_bitcnt_t>(eb + sb - 1));
    return FpValue(eb, sb, std::move(v), RawCanonicalTag{});
}

FpValue FpValue::inf(uint32_t eb, uint32_t sb, bool sign) {
    return sign ? neg_inf(eb, sb) : pos_inf(eb, sb);
}

FpValue FpValue::nan(uint32_t eb, uint32_t sb) {
    assert(eb >= 2 && sb >= 2);
    const uint32_t sig_w = sb - 1;
    BigInt v = (BigInt::pow2(eb) - BigInt::one()) << sig_w;
    mpz_setbit(v.raw(), static_cast<mp_bitcnt_t>(sig_w - 1));
    return FpValue(eb, sb, std::move(v), RawCanonicalTag{});
}

// ============================================================================
// Pure-bit classification, comparisons, abs/neg/min/max (zero-allocation)
// ============================================================================

bool FpValue::sig_is_zero() const noexcept {
    return mpz_scan1(bv_.raw(), 0) >= static_cast<mp_bitcnt_t>(sb_ - 1);
}

bool FpValue::exp_is_zero() const noexcept {
    return mpz_scan1(bv_.raw(), static_cast<mp_bitcnt_t>(sb_ - 1)) >=
           static_cast<mp_bitcnt_t>(eb_ + sb_ - 1);
}

bool FpValue::exp_is_all_ones() const noexcept {
    return mpz_scan0(bv_.raw(), static_cast<mp_bitcnt_t>(sb_ - 1)) >=
           static_cast<mp_bitcnt_t>(eb_ + sb_ - 1);
}

BigInt FpValue::exp_bits() const {
    BigInt r;
    mpz_fdiv_q_2exp(r.raw(), bv_.raw(), static_cast<mp_bitcnt_t>(sb_ - 1));
    mpz_fdiv_r_2exp(r.raw(), r.raw(), static_cast<mp_bitcnt_t>(eb_));
    return r;
}

BigInt FpValue::sig_bits() const {
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), bv_.raw(), static_cast<mp_bitcnt_t>(sb_ - 1));
    return r;
}

BigInt FpValue::magnitude_bits() const {
    BigInt r = bv_;
    mpz_clrbit(r.raw(), static_cast<mp_bitcnt_t>(eb_ + sb_ - 1));
    return r;
}

bool FpValue::is_zero() const noexcept {
    return mpz_scan1(bv_.raw(), 0) >= static_cast<mp_bitcnt_t>(eb_ + sb_ - 1);
}

bool FpValue::is_nan() const noexcept {
    return exp_is_all_ones() && !sig_is_zero();
}

bool FpValue::is_inf() const noexcept {
    return exp_is_all_ones() && sig_is_zero();
}

bool FpValue::is_subnormal() const noexcept {
    return exp_is_zero() && !sig_is_zero();
}

bool FpValue::is_normal() const noexcept {
    return !exp_is_zero() && !exp_is_all_ones();
}

bool FpValue::is_neg() const noexcept {
    return !is_nan() && sign_bit();
}

bool FpValue::is_pos() const noexcept {
    return !is_nan() && !sign_bit();
}

bool FpValue::fp_eq(const FpValue& o) const noexcept {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    if (is_nan() || o.is_nan()) return false;
    if (is_zero() && o.is_zero()) return true;
    return bv_ == o.bv_;
}

bool FpValue::fp_lt(const FpValue& o) const noexcept {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    if (is_nan() || o.is_nan()) return false;
    if (is_zero() && o.is_zero()) return false;
    const bool s1 = sign_bit();
    const bool s2 = o.sign_bit();
    if (s1 != s2) return s1; // negative < positive
    // Same sign bit => comparing full unsigned bit-vectors compares magnitudes directly.
    return s1 ? (bv_ > o.bv_) : (bv_ < o.bv_);
}

bool FpValue::fp_leq(const FpValue& o) const noexcept {
    return fp_lt(o) || fp_eq(o);
}

bool FpValue::fp_gt(const FpValue& o) const noexcept {
    return o.fp_lt(*this);
}

bool FpValue::fp_geq(const FpValue& o) const noexcept {
    return o.fp_leq(*this);
}

bool FpValue::is_min_max_unspecified(const FpValue& a, const FpValue& b) noexcept {
    return a.is_zero() && b.is_zero() && a.sign_bit() != b.sign_bit();
}

FpValue FpValue::fp_abs() const {
    if (is_nan()) return *this;
    BigInt r = bv_;
    mpz_clrbit(r.raw(), static_cast<mp_bitcnt_t>(eb_ + sb_ - 1));
    return FpValue(eb_, sb_, std::move(r), RawCanonicalTag{});
}

FpValue FpValue::fp_neg() const {
    if (is_nan()) return *this;
    BigInt r = bv_;
    mpz_combit(r.raw(), static_cast<mp_bitcnt_t>(eb_ + sb_ - 1));
    return FpValue(eb_, sb_, std::move(r), RawCanonicalTag{});
}

FpValue FpValue::fp_min(const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    if (is_nan()) return o;
    if (o.is_nan()) return *this;
    if (is_zero() && o.is_zero()) {
        return (sign_bit() != o.sign_bit()) ? neg_zero(eb_, sb_) : *this;
    }
    return fp_lt(o) ? *this : o;
}

FpValue FpValue::fp_max(const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    if (is_nan()) return o;
    if (o.is_nan()) return *this;
    if (is_zero() && o.is_zero()) {
        return (sign_bit() != o.sign_bit()) ? pos_zero(eb_, sb_) : *this;
    }
    return fp_gt(o) ? *this : o;
}

FpValue FpValue::fp_sub(RoundingMode rm, const FpValue& o) const {
    return fp_add(rm, o.fp_neg());
}

std::optional<Rational> FpValue::to_rational() const {
    if (is_nan() || is_inf()) return std::nullopt;
    if (is_zero()) return Rational::zero();

    bool neg = sign_bit();
    BigInt e = exp_bits();
    BigInt s = sig_bits();
    BigInt bias = BigInt::pow2(eb_ - 1) - BigInt::one();

    BigInt mantissa;
    BigInt pow2_exp;
    if (e.is_zero()) {
        // Subnormal: s * 2^(1 - bias - (sb - 1))
        mantissa = std::move(s);
        pow2_exp = (BigInt::one() - bias) - BigInt(static_cast<uint64_t>(sb_ - 1));
    } else {
        // Normal: (2^(sb-1) + s) * 2^(e - bias - (sb - 1))
        mantissa = std::move(s);
        mpz_setbit(mantissa.raw(), static_cast<mp_bitcnt_t>(sb_ - 1));
        pow2_exp = (e - bias) - BigInt(static_cast<uint64_t>(sb_ - 1));
    }
    // Strip trailing zero bits from mantissa before checking shift magnitude.
    mp_bitcnt_t tz = mpz_scan1(mantissa.raw(), 0);
    if (tz > 0) {
        mpz_fdiv_q_2exp(mantissa.raw(), mantissa.raw(), tz);
        pow2_exp = pow2_exp + BigInt(static_cast<uint64_t>(tz));
    }
    // Guard against huge exponents (e.g. eb >= 32) that would overflow GMP bit shifts.
    // 2^20 bits (~128 KB) easily covers Float16/32/64/128/256.
    constexpr uint64_t kMaxRationalPow2Exp = 1ULL << 20;
    BigInt abs_exp = pow2_exp.abs();
    if (!abs_exp.fits_u64() || abs_exp.to_u64() > kMaxRationalPow2Exp) {
        return std::nullopt;
    }
    if (neg) mantissa = -mantissa;
    if (pow2_exp.signum() >= 0) {
        return Rational::value_of(mantissa << abs_exp.to_u64());
    }
    return Rational::value_of(mantissa, BigInt::pow2(abs_exp.to_u64()));
}

std::string FpValue::to_smt2_string() const {
    bool sign = false;
    BigInt exp, sig;
    split_ieee_bv(eb_, sb_, bv_, sign, exp, sig);
    std::ostringstream oss;
    oss << "(fp #b" << (sign ? '1' : '0')
        << " #b" << to_bin_str(exp, eb_)
        << " #b" << to_bin_str(sig, sb_ - 1) << ")";
    return oss.str();
}

// ============================================================================
// SymFPU + GMP backend (always compiled; used as fallback & cross-validator)
// ============================================================================

FpValue FpValue::symfpu_from_rational(uint32_t eb, uint32_t sb, RoundingMode rm,
                                      const Rational& r) {
    return symfpu_from_rational_pow2(eb, sb, rm, r, 0);
}

FpValue FpValue::symfpu_from_rational_pow2(uint32_t eb, uint32_t sb, RoundingMode rm,
                                           const Rational& r, int64_t pow2_exp) {
    assert(r.is_rational());
    if (r.is_zero()) {
        return pos_zero(eb, sb);
    }
    bool neg = r.is_negative();
    BigInt num = r.numerator().abs();
    BigInt den = r.denominator();
    assert(num.signum() > 0 && den.signum() > 0);

    // Compute iexp0 = floor(log2(num / den)) in O(1) via bit-lengths.
    int64_t bn = static_cast<int64_t>(mpz_sizeinbase(num.raw(), 2));
    int64_t bd = static_cast<int64_t>(mpz_sizeinbase(den.raw(), 2));
    int64_t e0 = bn - bd;
    int64_t iexp0 = e0;
    if (e0 >= 0) {
        if (num < (den << static_cast<uint64_t>(e0))) {
            iexp0 = e0 - 1;
        }
    } else {
        if ((num << static_cast<uint64_t>(-e0)) < den) {
            iexp0 = e0 - 1;
        }
    }

    // Total binary exponent iexp = iexp0 + pow2_exp, computed without overflow.
    BigInt iexp_bi = BigInt(iexp0) + BigInt(pow2_exp);
    BigInt max_norm_exp = BigInt::pow2(eb - 1) - BigInt::one();
    BigInt min_sub_exp = (BigInt::one() - max_norm_exp) - BigInt(static_cast<uint64_t>(sb - 1));

    // O(1) exact overflow handling when strictly beyond overflow threshold for all rounding modes.
    if (iexp_bi > max_norm_exp + BigInt(2)) {
        bool to_inf = (rm == RoundingMode::RNE || rm == RoundingMode::RNA ||
                       (rm == RoundingMode::RTP && !neg) ||
                       (rm == RoundingMode::RTN && neg));
        if (to_inf) return inf(eb, sb, neg);
        BigInt max_exp = BigInt::pow2(eb) - BigInt(2);
        BigInt max_sig = BigInt::pow2(sb - 1) - BigInt::one();
        return from_components(neg, eb, max_exp, sb - 1, max_sig);
    }
    // O(1) exact underflow handling when strictly in (0, 0.5 * min_subnormal).
    if (iexp_bi < min_sub_exp - BigInt(2)) {
        bool to_min_sub = (rm == RoundingMode::RTP && !neg) || (rm == RoundingMode::RTN && neg);
        if (to_min_sub) {
            return from_components(neg, eb, BigInt::zero(), sb - 1, BigInt::one());
        }
        return zero(eb, sb, neg);
    }

    // Build exact (sb + 2)-bit significand (sb + 1 magnitude bits + 1 sticky bit) from num/den.
    uint64_t n_sig_bits = static_cast<uint64_t>(sb) + 2;
    BigInt shift_bi = BigInt(static_cast<uint64_t>(sb)) - BigInt(iexp0);
    BigInt quot, rem;
    if (shift_bi.signum() >= 0) {
        assert(shift_bi.fits_u64());
        BigInt scaled_num = num << shift_bi.to_u64();
        mpz_tdiv_qr(quot.raw(), rem.raw(), scaled_num.raw(), den.raw());
    } else {
        BigInt neg_sh = -shift_bi;
        assert(neg_sh.fits_u64());
        BigInt scaled_den = den << neg_sh.to_u64();
        mpz_tdiv_qr(quot.raw(), rem.raw(), num.raw(), scaled_den.raw());
    }
    BigInt sig_val = quot << 1;
    if (!rem.is_zero()) {
        mpz_setbit(sig_val.raw(), 0);
    }

    // Determine exact_format exponent bit-width so iexp_bi is a normal exponent.
    uint64_t n_exp_bits = 2;
    if (iexp_bi.signum() > 0) {
        BigInt representable(4);
        while (representable <= iexp_bi) {
            representable = representable << 1;
            n_exp_bits += 1;
        }
    } else if (iexp_bi.signum() < 0) {
        BigInt representable(-4);
        while (representable + BigInt(2) > iexp_bi) {
            representable = representable << 1;
            n_exp_bits += 1;
        }
    }
    n_exp_bits += 1; // sign bit

    SymFpuTypeInfo exact_fmt(n_exp_bits, n_sig_bits);
    uint64_t exact_exp_w = ConcreteUnpacked::exponentWidth(exact_fmt);

    SymFpuBv<true> exp_bv(exact_exp_w, iexp_bi);
    SymFpuBv<false> sig_bv(n_sig_bits, sig_val);
    ConcreteUnpacked exact_uf(neg, exp_bv, sig_bv);

    SymFpuTypeInfo target_fmt(eb, sb);
    ConcreteUnpacked res_uf = ::symfpu::convertFloatToFloat<SymFpuConcreteTraits>(
        exact_fmt, target_fmt, rm, exact_uf);
    return pack_concrete(eb, sb, res_uf);
}

FpValue FpValue::symfpu_from_fp(uint32_t target_eb, uint32_t target_sb, RoundingMode rm,
                                const FpValue& src) {
    SymFpuTypeInfo src_fmt(src.eb_, src.sb_);
    SymFpuTypeInfo dst_fmt(target_eb, target_sb);
    ConcreteUnpacked src_uf = unpack_concrete(src.eb_, src.sb_, src.bv_);
    ConcreteUnpacked dst_uf = ::symfpu::convertFloatToFloat<SymFpuConcreteTraits>(
        src_fmt, dst_fmt, rm, src_uf);
    return pack_concrete(target_eb, target_sb, dst_uf);
}

FpValue FpValue::symfpu_from_sbv(uint32_t eb, uint32_t sb, RoundingMode rm,
                                 const BigInt& bv, uint32_t bv_width) {
    SymFpuTypeInfo fmt(eb, sb);
    SymFpuBv<true> sbv(bv_width, bv);
    ConcreteUnpacked res = ::symfpu::convertSBVToFloat<SymFpuConcreteTraits>(fmt, rm, sbv);
    return pack_concrete(eb, sb, res);
}

FpValue FpValue::symfpu_from_ubv(uint32_t eb, uint32_t sb, RoundingMode rm,
                                 const BigInt& bv, uint32_t bv_width) {
    SymFpuTypeInfo fmt(eb, sb);
    SymFpuBv<false> ubv(bv_width, bv);
    ConcreteUnpacked res = ::symfpu::convertUBVToFloat<SymFpuConcreteTraits>(fmt, rm, ubv);
    return pack_concrete(eb, sb, res);
}

FpValue FpValue::symfpu_add(RoundingMode rm, const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    ConcreteUnpacked b = unpack_concrete(eb_, sb_, o.bv_);
    return pack_concrete(eb_, sb_, ::symfpu::add<SymFpuConcreteTraits>(fmt, rm, a, b, true));
}

FpValue FpValue::symfpu_mul(RoundingMode rm, const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    ConcreteUnpacked b = unpack_concrete(eb_, sb_, o.bv_);
    return pack_concrete(eb_, sb_, ::symfpu::multiply<SymFpuConcreteTraits>(fmt, rm, a, b));
}

FpValue FpValue::symfpu_div(RoundingMode rm, const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    ConcreteUnpacked b = unpack_concrete(eb_, sb_, o.bv_);
    return pack_concrete(eb_, sb_, ::symfpu::divide<SymFpuConcreteTraits>(fmt, rm, a, b));
}

FpValue FpValue::symfpu_fma(RoundingMode rm, const FpValue& b_fp, const FpValue& c_fp) const {
    assert(eb_ == b_fp.eb_ && sb_ == b_fp.sb_ && eb_ == c_fp.eb_ && sb_ == c_fp.sb_);
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    ConcreteUnpacked b = unpack_concrete(eb_, sb_, b_fp.bv_);
    ConcreteUnpacked c = unpack_concrete(eb_, sb_, c_fp.bv_);
    return pack_concrete(eb_, sb_, ::symfpu::fma<SymFpuConcreteTraits>(fmt, rm, a, b, c));
}

FpValue FpValue::symfpu_sqrt(RoundingMode rm) const {
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    return pack_concrete(eb_, sb_, ::symfpu::sqrt<SymFpuConcreteTraits>(fmt, rm, a));
}

FpValue FpValue::symfpu_rti(RoundingMode rm) const {
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    return pack_concrete(eb_, sb_, ::symfpu::roundToIntegral<SymFpuConcreteTraits>(fmt, rm, a));
}

FpValue FpValue::symfpu_rem(const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
    SymFpuTypeInfo fmt(eb_, sb_);
    ConcreteUnpacked a = unpack_concrete(eb_, sb_, bv_);
    ConcreteUnpacked b = unpack_concrete(eb_, sb_, o.bv_);
    return pack_concrete(eb_, sb_, ::symfpu::remainder<SymFpuConcreteTraits>(fmt, a, b));
}

std::optional<BigInt> FpValue::symfpu_to_bv(RoundingMode rm, uint32_t bv_width,
                                            bool is_signed) const {
    assert(bv_width >= 1);
    if (is_nan() || is_inf()) return std::nullopt;
    if (is_zero()) return BigInt::zero();

    // Unpack to exact normalized (-1)^sign * m * 2^(e - (sb - 1)) with 2^(sb-1) <= m < 2^sb
    // so 2^e <= |val| < 2^(e + 1).
    ConcreteUnpacked uf = unpack_concrete(eb_, sb_, bv_);
    bool neg = uf.getSign();
    const auto& exp_bv = uf.getExponent();
    uint64_t ew = exp_bv.getWidth();
    BigInt e = exp_bv.value();
    if (e.test_bit(ew - 1)) {
        e = e - BigInt::pow2(ew);
    }
    const BigInt& m = uf.getSignificand().value();

    // Fast O(1) overflow check before any big shifts.
    if (e >= BigInt(static_cast<int64_t>(bv_width) + 2)) {
        return std::nullopt;
    }

    BigInt z;
    if (e < BigInt(-2)) {
        // 0 < |val| < 0.5
        if (rm == RoundingMode::RTP && !neg) {
            z = BigInt::one();
        } else if (rm == RoundingMode::RTN && neg) {
            z = BigInt::mone();
        } else {
            z = BigInt::zero();
        }
    } else {
        // -2 <= e < bv_width + 2
        int64_t e_i64 = e.to_i64();
        int64_t k = e_i64 - static_cast<int64_t>(sb_ - 1);
        BigInt mag;
        if (k >= 0) {
            mag = m << static_cast<uint64_t>(k);
        } else {
            uint64_t sh = static_cast<uint64_t>(-k);
            BigInt q = m >> sh;
            // Check if any low sh bits are non-zero
            bool exact = (mpz_scan1(m.raw(), 0) >= static_cast<mp_bitcnt_t>(sh));
            if (exact) {
                mag = std::move(q);
            } else {
                bool half_bit = m.test_bit(sh - 1);
                bool sticky = (sh > 1) && (mpz_scan1(m.raw(), 0) < static_cast<mp_bitcnt_t>(sh - 1));
                bool round_up = false;
                switch (rm) {
                    case RoundingMode::RTZ: round_up = false; break;
                    case RoundingMode::RTP: round_up = !neg; break;
                    case RoundingMode::RTN: round_up = neg; break;
                    case RoundingMode::RNA: round_up = half_bit; break;
                    case RoundingMode::RNE: round_up = half_bit && (sticky || q.is_odd()); break;
                    default: break;
                }
                mag = round_up ? (q + BigInt::one()) : std::move(q);
            }
        }
        z = neg ? -mag : std::move(mag);
    }

    if (is_signed) {
        BigInt min_v = -BigInt::pow2(bv_width - 1);
        BigInt max_v = BigInt::pow2(bv_width - 1) - BigInt::one();
        if (z < min_v || z > max_v) return std::nullopt;
        return mask_bits(z, bv_width);
    }
    BigInt max_v = BigInt::pow2(bv_width) - BigInt::one();
    if (z.is_negative() || z > max_v) return std::nullopt;
    return z;
}

// ============================================================================
// Primary entry points (MPFR fast path when available, else SymFPU+GMP)
// ============================================================================

FpValue FpValue::from_rational(uint32_t eb, uint32_t sb, RoundingMode rm, const Rational& r) {
    assert(r.is_rational());
    if (r.is_zero()) {
        return pos_zero(eb, sb);
    }
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb, sb)) {
        MpfrRangeGuard guard;
        LocalMpq lq;
        BigInt num = r.numerator();
        BigInt den = r.denominator();
        mpz_set(mpq_numref(lq.q), num.raw());
        mpz_set(mpq_denref(lq.q), den.raw());
        return mpfr_eval_rounded(eb, sb, rm, /*check_range=*/true, mpfr_set_q, lq.q);
    }
#endif
    return symfpu_from_rational(eb, sb, rm, r);
}

FpValue FpValue::from_rational_pow2(uint32_t eb, uint32_t sb, RoundingMode rm,
                                    const Rational& r, int64_t pow2_exp) {
    if (pow2_exp == 0) {
        return from_rational(eb, sb, rm, r);
    }
    return symfpu_from_rational_pow2(eb, sb, rm, r, pow2_exp);
}

FpValue FpValue::from_fp(uint32_t target_eb, uint32_t target_sb, RoundingMode rm,
                         const FpValue& src) {
    if (src.eb_ == target_eb && src.sb_ == target_sb) {
        return src;
    }
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(src.eb_, src.sb_) && can_use_mpfr(target_eb, target_sb)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr src_m(src.sb_);
        fp_to_mpfr(src, src_m.v);
        return mpfr_eval_rounded(target_eb, target_sb, rm, /*check_range=*/true, mpfr_set, src_m.v);
    }
#endif
    return symfpu_from_fp(target_eb, target_sb, rm, src);
}

FpValue FpValue::from_sbv(uint32_t eb, uint32_t sb, RoundingMode rm,
                          const BigInt& bv, uint32_t bv_width) {
    assert(bv_width >= 1);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb, sb)) {
        BigInt masked = mask_bits(bv, bv_width);
        BigInt signed_val = masked.test_bit(bv_width - 1)
                                ? (masked - BigInt::pow2(bv_width))
                                : std::move(masked);
        MpfrRangeGuard guard;
        return mpfr_eval_rounded(eb, sb, rm, /*check_range=*/true, mpfr_set_z, signed_val.raw());
    }
#endif
    return symfpu_from_sbv(eb, sb, rm, bv, bv_width);
}

FpValue FpValue::from_ubv(uint32_t eb, uint32_t sb, RoundingMode rm,
                          const BigInt& bv, uint32_t bv_width) {
    assert(bv_width >= 1);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb, sb)) {
        BigInt masked = mask_bits(bv, bv_width);
        MpfrRangeGuard guard;
        return mpfr_eval_rounded(eb, sb, rm, /*check_range=*/true, mpfr_set_z, masked.raw());
    }
#endif
    return symfpu_from_ubv(eb, sb, rm, bv, bv_width);
}

FpValue FpValue::fp_add(RoundingMode rm, const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), b(sb_);
        fp_to_mpfr(*this, a.v);
        fp_to_mpfr(o, b.v);
        return mpfr_eval_rounded(eb_, sb_, rm, /*check_range=*/false, mpfr_add, a.v, b.v);
    }
#endif
    return symfpu_add(rm, o);
}

FpValue FpValue::fp_mul(RoundingMode rm, const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), b(sb_);
        fp_to_mpfr(*this, a.v);
        fp_to_mpfr(o, b.v);
        return mpfr_eval_rounded(eb_, sb_, rm, /*check_range=*/false, mpfr_mul, a.v, b.v);
    }
#endif
    return symfpu_mul(rm, o);
}

FpValue FpValue::fp_div(RoundingMode rm, const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), b(sb_);
        fp_to_mpfr(*this, a.v);
        fp_to_mpfr(o, b.v);
        return mpfr_eval_rounded(eb_, sb_, rm, /*check_range=*/false, mpfr_div, a.v, b.v);
    }
#endif
    return symfpu_div(rm, o);
}

FpValue FpValue::fp_fma(RoundingMode rm, const FpValue& b_fp, const FpValue& c_fp) const {
    assert(eb_ == b_fp.eb_ && sb_ == b_fp.sb_ && eb_ == c_fp.eb_ && sb_ == c_fp.sb_);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), b(sb_), c(sb_);
        fp_to_mpfr(*this, a.v);
        fp_to_mpfr(b_fp, b.v);
        fp_to_mpfr(c_fp, c.v);
        return mpfr_eval_rounded(eb_, sb_, rm, /*check_range=*/false, mpfr_fma, a.v, b.v, c.v);
    }
#endif
    return symfpu_fma(rm, b_fp, c_fp);
}

FpValue FpValue::fp_sqrt(RoundingMode rm) const {
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_);
        fp_to_mpfr(*this, a.v);
        return mpfr_eval_rounded(eb_, sb_, rm, /*check_range=*/false, mpfr_sqrt, a.v);
    }
#endif
    return symfpu_sqrt(rm);
}

FpValue FpValue::fp_rti(RoundingMode rm) const {
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), res(sb_);
        fp_to_mpfr(*this, a.v);
        MpfrRangeGuard::set_format(eb_, sb_);
        int i = (rm == RoundingMode::RNA)
                    ? mpfr_round(res.v, a.v)
                    : mpfr_rint(res.v, a.v, rm_to_mpfr(rm));
        return mpfr_finish_and_pack(eb_, sb_, rm, res.v, i, /*check_range=*/false);
    }
#endif
    return symfpu_rti(rm);
}

FpValue FpValue::fp_rem(const FpValue& o) const {
    assert(eb_ == o.eb_ && sb_ == o.sb_);
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_)) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), b(sb_), res(sb_);
        fp_to_mpfr(*this, a.v);
        fp_to_mpfr(o, b.v);
        MpfrRangeGuard::set_format(eb_, sb_);
        int i = mpfr_remainder(res.v, a.v, b.v, MPFR_RNDN);
        return mpfr_finish_and_pack(eb_, sb_, RoundingMode::RNE, res.v, i, /*check_range=*/false);
    }
#endif
    return symfpu_rem(o);
}

std::optional<BigInt> FpValue::to_bv(RoundingMode rm, uint32_t bv_width, bool is_signed) const {
    assert(bv_width >= 1);
    if (is_nan() || is_inf()) return std::nullopt;
#ifdef HELIX_HAS_MPFR
    if (can_use_mpfr(eb_, sb_) && static_cast<int64_t>(bv_width) < mpfr_get_emax_max() - 2) {
        MpfrRangeGuard guard;
        MpfrRangeGuard::set_full_range();
        LocalMpfr a(sb_), rti(sb_);
        fp_to_mpfr(*this, a.v);
        if (rm == RoundingMode::RNA) {
            mpfr_round(rti.v, a.v);
        } else {
            mpfr_rint(rti.v, a.v, rm_to_mpfr(rm));
        }
        mpfr_exp_t e = static_cast<mpfr_exp_t>(bv_width);
        bool in_range = is_signed
                            ? (mpfr_cmp_si_2exp(rti.v, -1, e - 1) >= 0
                               && mpfr_cmp_ui_2exp(rti.v, 1, e - 1) < 0)
                            : (mpfr_sgn(rti.v) >= 0
                               && mpfr_cmp_ui_2exp(rti.v, 1, e) < 0);
        if (!in_range) return std::nullopt;
        BigInt z;
        mpfr_get_z(z.raw(), rti.v, MPFR_RNDZ);
        return mask_bits(z, bv_width);
    }
#endif
    return symfpu_to_bv(rm, bv_width, is_signed);
}

} // namespace helix::fp
