#pragma once

#include <gmp.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <type_traits>

namespace helix {

// Arbitrary-precision integer backed by GMP mpz_t.
class BigInt {
public:
    BigInt() { mpz_init(val_); }
    BigInt(int v) : BigInt(static_cast<int64_t>(v)) {}
    BigInt(uint32_t v) : BigInt(static_cast<uint64_t>(v)) {}
    BigInt(int64_t v);
    BigInt(uint64_t v);
    // Cover the alternate 64-bit integer type across Linux LP64 (long long != int64_t)
    // and macOS LP64 (long != int64_t) so literals like 1ULL/1LL and size_t never collide.
    template <typename T>
        requires ((std::is_same_v<T, long> || std::is_same_v<T, long long>) &&
                  !std::is_same_v<T, int64_t>)
    BigInt(T v) : BigInt(static_cast<int64_t>(v)) {}
    template <typename T>
        requires ((std::is_same_v<T, unsigned long> || std::is_same_v<T, unsigned long long>) &&
                  !std::is_same_v<T, uint64_t>)
    BigInt(T v) : BigInt(static_cast<uint64_t>(v)) {}
    explicit BigInt(const char* s, int base = 10) : BigInt(std::string_view(s), base) {}
    explicit BigInt(const std::string& s, int base = 10);
    explicit BigInt(std::string_view sv, int base = 10);
    BigInt(const mpz_t src) { mpz_init_set(val_, src); }

    BigInt(const BigInt& o) { mpz_init_set(val_, o.val_); }
    BigInt(BigInt&& o) noexcept {
        mpz_init(val_);
        mpz_swap(val_, o.val_);
    }
    BigInt& operator=(const BigInt& o) {
        if (this != &o) mpz_set(val_, o.val_);
        return *this;
    }
    BigInt& operator=(BigInt&& o) noexcept {
        if (this != &o) mpz_swap(val_, o.val_);
        return *this;
    }
    ~BigInt() { mpz_clear(val_); }

    mpz_t& raw() noexcept { return val_; }
    const mpz_t& raw() const noexcept { return val_; }

    int signum() const noexcept { return mpz_sgn(val_); }
    bool is_zero() const noexcept { return mpz_sgn(val_) == 0; }
    bool is_one() const noexcept { return mpz_cmp_si(val_, 1) == 0; }
    bool is_negative() const noexcept { return mpz_sgn(val_) < 0; }
    bool is_even() const noexcept { return mpz_even_p(val_) != 0; }
    bool is_odd() const noexcept { return mpz_odd_p(val_) != 0; }

    bool fits_i64() const noexcept;
    bool fits_i64_abs_safe() const noexcept; // |v| <= INT64_MAX (excludes INT64_MIN)
    int64_t to_i64() const noexcept;
    bool fits_u64() const noexcept;
    uint64_t to_u64() const noexcept;
    size_t bit_length() const noexcept;

    BigInt operator-() const { BigInt r; mpz_neg(r.val_, val_); return r; }
    BigInt abs() const { BigInt r; mpz_abs(r.val_, val_); return r; }

    BigInt operator+(const BigInt& o) const { BigInt r; mpz_add(r.val_, val_, o.val_); return r; }
    BigInt operator-(const BigInt& o) const { BigInt r; mpz_sub(r.val_, val_, o.val_); return r; }
    BigInt operator*(const BigInt& o) const { BigInt r; mpz_mul(r.val_, val_, o.val_); return r; }
    BigInt operator/(const BigInt& o) const { BigInt r; mpz_tdiv_q(r.val_, val_, o.val_); return r; }
    BigInt operator%(const BigInt& o) const { BigInt r; mpz_tdiv_r(r.val_, val_, o.val_); return r; }

    // Euclidean (SMT-LIB 2) div and mod: 0 <= mod < |b|
    static BigInt smt_div(const BigInt& a, const BigInt& b);
    static BigInt smt_mod(const BigInt& a, const BigInt& b);
    static BigInt floor_div(const BigInt& a, const BigInt& b);
    static BigInt ceil_div(const BigInt& a, const BigInt& b);
    static BigInt gcd(const BigInt& a, const BigInt& b);
    static BigInt lcm(const BigInt& a, const BigInt& b);
    static BigInt pow2(uint64_t exp);
    static BigInt pow(const BigInt& base, uint64_t exp);

    BigInt& operator+=(const BigInt& o) { mpz_add(val_, val_, o.val_); return *this; }
    BigInt& operator-=(const BigInt& o) { mpz_sub(val_, val_, o.val_); return *this; }
    BigInt& operator*=(const BigInt& o) { mpz_mul(val_, val_, o.val_); return *this; }

    BigInt operator&(const BigInt& o) const { BigInt r; mpz_and(r.val_, val_, o.val_); return r; }
    BigInt operator|(const BigInt& o) const { BigInt r; mpz_ior(r.val_, val_, o.val_); return r; }
    BigInt operator^(const BigInt& o) const { BigInt r; mpz_xor(r.val_, val_, o.val_); return r; }
    BigInt operator<<(uint64_t bits) const { BigInt r; mpz_mul_2exp(r.val_, val_, static_cast<mp_bitcnt_t>(bits)); return r; }
    BigInt operator>>(uint64_t bits) const { BigInt r; mpz_fdiv_q_2exp(r.val_, val_, static_cast<mp_bitcnt_t>(bits)); return r; }
    bool test_bit(uint64_t bit) const noexcept { return mpz_tstbit(val_, static_cast<mp_bitcnt_t>(bit)) != 0; }

    int compare(const BigInt& o) const noexcept { return mpz_cmp(val_, o.val_); }
    bool operator==(const BigInt& o) const noexcept { return mpz_cmp(val_, o.val_) == 0; }
    bool operator!=(const BigInt& o) const noexcept { return mpz_cmp(val_, o.val_) != 0; }
    bool operator<(const BigInt& o)  const noexcept { return mpz_cmp(val_, o.val_) < 0; }
    bool operator<=(const BigInt& o) const noexcept { return mpz_cmp(val_, o.val_) <= 0; }
    bool operator>(const BigInt& o)  const noexcept { return mpz_cmp(val_, o.val_) > 0; }
    bool operator>=(const BigInt& o) const noexcept { return mpz_cmp(val_, o.val_) >= 0; }

    std::string to_string(int base = 10) const;
    uint32_t hash_code() const noexcept;

    static const BigInt& zero();
    static const BigInt& one();
    static const BigInt& mone();

private:
    mpz_t val_;
};

} // namespace helix
