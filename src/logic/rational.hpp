#pragma once

#include "logic/bigint.hpp"
#include <atomic>
#include <cstdint>
#include <functional>
#include <string>
#include <string_view>

namespace helix {

// 16-byte exact Rational number with inline 63-bit fast path (no heap allocation!)
// and refcounted GMP mpz_t fallback for arbitrarily large values.
// Matches SMTInterpol's Rational.java semantics for finite values, +inf, -inf, and nan.
class Rational {
public:
    struct BigRat {
        BigInt num;
        BigInt den;
        mutable std::atomic<uint32_t> refcount{1}; // atomic so cross-thread teardown/sharing is race-free
        BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) {}
    };

    Rational() noexcept : num_(0), den_(1) {}

    Rational(const Rational& o) noexcept : num_(o.num_), den_(o.den_) {
        if (den_ == -1) {
            big_ptr()->refcount.fetch_add(1, std::memory_order_relaxed);
        }
    }

    Rational(Rational&& o) noexcept : num_(o.num_), den_(o.den_) {
        o.num_ = 0;
        o.den_ = 1;
    }

    Rational& operator=(const Rational& o) noexcept {
        if (this != &o) {
            if (den_ == -1) release();
            num_ = o.num_;
            den_ = o.den_;
            if (den_ == -1) big_ptr()->refcount.fetch_add(1, std::memory_order_relaxed);
        }
        return *this;
    }

    Rational& operator=(Rational&& o) noexcept {
        if (this != &o) {
            if (den_ == -1) release();
            num_ = o.num_;
            den_ = o.den_;
            o.num_ = 0;
            o.den_ = 1;
        }
        return *this;
    }

    ~Rational() noexcept {
        if (den_ == -1) release();
    }

    static Rational value_of(int64_t num, int64_t den = 1);
    static Rational value_of(const BigInt& num, const BigInt& den);
    static Rational value_of(const BigInt& num);
    static Rational from_decimal_string(std::string_view dec);
    static Rational from_string(std::string_view s);

    static const Rational& zero() noexcept;
    static const Rational& one() noexcept;
    static const Rational& mone() noexcept;
    static const Rational& two() noexcept;
    static const Rational& positive_infinity() noexcept;
    static const Rational& negative_infinity() noexcept;
    static const Rational& nan() noexcept;

    bool is_small() const noexcept { return den_ >= 0; }
    bool is_rational() const noexcept { return den_ != 0; } // finite
    bool is_nan() const noexcept { return den_ == 0 && num_ == 0; }
    bool is_pos_inf() const noexcept { return den_ == 0 && num_ > 0; }
    bool is_neg_inf() const noexcept { return den_ == 0 && num_ < 0; }
    bool is_infinite() const noexcept { return den_ == 0 && num_ != 0; }
    bool is_zero() const noexcept { return den_ > 0 && num_ == 0; }
    bool is_one() const noexcept { return den_ == 1 && num_ == 1; }
    bool is_mone() const noexcept { return den_ == 1 && num_ == -1; }
    bool is_integral() const noexcept;
    bool is_negative() const noexcept;
    int signum() const noexcept;

    BigInt numerator() const;
    BigInt denominator() const;
    int64_t small_num() const noexcept { return num_; }
    int64_t small_den() const noexcept { return den_; }

    Rational add(const Rational& o) const;
    Rational sub(const Rational& o) const;
    Rational mul(const Rational& o) const;
    Rational mul(const BigInt& o) const;
    Rational& add_mul_inplace(const Rational& a, const Rational& b);
    Rational div(const Rational& o) const;
    Rational negate() const;
    Rational inverse() const;
    Rational abs() const;
    Rational floor() const;
    Rational ceil() const;
    Rational frac() const;
    Rational gcd(const Rational& o) const;

    Rational operator+(const Rational& o) const { return add(o); }
    Rational operator-(const Rational& o) const { return sub(o); }
    Rational operator*(const Rational& o) const { return mul(o); }
    Rational operator/(const Rational& o) const { return div(o); }
    Rational operator-() const { return negate(); }

    int compare_to(const Rational& o) const noexcept;
    bool operator==(const Rational& o) const noexcept;
    bool operator!=(const Rational& o) const noexcept { return !(*this == o); }
    bool operator<(const Rational& o) const noexcept { return compare_to(o) < 0; }
    bool operator<=(const Rational& o) const noexcept { return compare_to(o) <= 0; }
    bool operator>(const Rational& o) const noexcept { return compare_to(o) > 0; }
    bool operator>=(const Rational& o) const noexcept { return compare_to(o) >= 0; }

    uint32_t hash_code() const noexcept;
    std::string to_string() const;
    double to_double() const noexcept;

private:
    struct RawTag {};
    Rational(int64_t n, int64_t d, RawTag) noexcept : num_(n), den_(d) {}

    BigRat* big_ptr() const noexcept {
        return reinterpret_cast<BigRat*>(static_cast<uintptr_t>(num_));
    }

    void release() noexcept {
        BigRat* p = big_ptr();
        if (p->refcount.fetch_sub(1, std::memory_order_acq_rel) == 1) {
            free_big(p);
        }
    }

    static BigRat* alloc_big(BigInt n, BigInt d);
    static void free_big(BigRat* p) noexcept;
    static Rational make_big(BigInt n, BigInt d);

    int64_t num_;
    int64_t den_;
};

struct RationalHash {
    size_t operator()(const Rational& r) const noexcept {
        return static_cast<size_t>(r.hash_code());
    }
};

} // namespace helix
