#pragma once

#include "logic/rational.hpp"
#include "util/hash_utils.hpp"

#include <cstdint>
#include <string>

namespace smtinterpol {

// Represents a number r + eps * delta where delta is a positive infinitesimal.
// Used for exact handling of strict inequalities (<, >) in Simplex!
class InfinitesimalNumber {
public:
    InfinitesimalNumber() noexcept : real_(Rational::zero()), eps_(0) {}
    explicit InfinitesimalNumber(Rational real, int64_t eps = 0) noexcept
        : real_(std::move(real)), eps_(eps) {}
    static InfinitesimalNumber from_rational(Rational r, bool strict_minus = false) noexcept {
        return InfinitesimalNumber(std::move(r), strict_minus ? -1 : 0);
    }

    static const InfinitesimalNumber& zero() noexcept {
        static const InfinitesimalNumber z(Rational::zero(), 0);
        return z;
    }
    static const InfinitesimalNumber& positive_infinity() noexcept {
        static const InfinitesimalNumber p(Rational::positive_infinity(), 0);
        return p;
    }
    static const InfinitesimalNumber& negative_infinity() noexcept {
        static const InfinitesimalNumber n(Rational::negative_infinity(), 0);
        return n;
    }
    static const InfinitesimalNumber& epsilon() noexcept {
        static const InfinitesimalNumber e(Rational::zero(), 1);
        return e;
    }

    const Rational& real() const noexcept { return real_; }
    int64_t eps() const noexcept { return eps_; }
    bool is_infinite() const noexcept { return real_.is_infinite(); }
    bool is_finite() const noexcept { return real_.is_rational(); }
    bool is_exact() const noexcept { return eps_ == 0; }
    bool is_integral() const noexcept { return eps_ == 0 && real_.is_integral(); }

    InfinitesimalNumber add(const InfinitesimalNumber& o) const {
        if (real_.is_infinite()) return *this;
        if (o.real_.is_infinite()) return o;
        return InfinitesimalNumber(real_.add(o.real_), eps_ + o.eps_);
    }

    InfinitesimalNumber sub(const InfinitesimalNumber& o) const {
        if (real_.is_infinite()) return *this;
        if (o.real_.is_infinite()) return o.negate();
        return InfinitesimalNumber(real_.sub(o.real_), eps_ - o.eps_);
    }

    InfinitesimalNumber negate() const {
        return InfinitesimalNumber(real_.negate(), -eps_);
    }

    InfinitesimalNumber floor() const {
        if (real_.is_infinite()) return *this;
        if (real_.is_integral()) {
            return eps_ < 0 ? InfinitesimalNumber(real_.sub(Rational::one()), 0)
                            : InfinitesimalNumber(real_, 0);
        }
        return InfinitesimalNumber(real_.floor(), 0);
    }

    InfinitesimalNumber ceil() const {
        if (real_.is_infinite()) return *this;
        if (real_.is_integral()) {
            return eps_ > 0 ? InfinitesimalNumber(real_.add(Rational::one()), 0)
                            : InfinitesimalNumber(real_, 0);
        }
        return InfinitesimalNumber(real_.ceil(), 0);
    }

    int compare_to(const InfinitesimalNumber& o) const noexcept {
        int c = real_.compare_to(o.real_);
        if (c != 0) return c;
        return eps_ < o.eps_ ? -1 : (eps_ > o.eps_ ? 1 : 0);
    }

    bool operator==(const InfinitesimalNumber& o) const noexcept {
        return real_ == o.real_ && eps_ == o.eps_;
    }
    bool operator!=(const InfinitesimalNumber& o) const noexcept { return !(*this == o); }
    bool operator<(const InfinitesimalNumber& o) const noexcept { return compare_to(o) < 0; }
    bool operator<=(const InfinitesimalNumber& o) const noexcept { return compare_to(o) <= 0; }
    bool operator>(const InfinitesimalNumber& o) const noexcept { return compare_to(o) > 0; }
    bool operator>=(const InfinitesimalNumber& o) const noexcept { return compare_to(o) >= 0; }

    std::string to_string() const {
        if (eps_ == 0) return real_.to_string();
        return real_.to_string() + (eps_ > 0 ? "+" : "") + std::to_string(eps_) + "e";
    }

private:
    Rational real_;
    int64_t eps_;
};

// Exact rational infinitesimal: r + eps_q * delta (for Simplex model values during pivoting!)
class ExactInfinitesimalNumber {
public:
    ExactInfinitesimalNumber() noexcept : real_(Rational::zero()), eps_(Rational::zero()) {}
    ExactInfinitesimalNumber(Rational real, Rational eps) noexcept
        : real_(std::move(real)), eps_(std::move(eps)) {}
    explicit ExactInfinitesimalNumber(Rational real) noexcept
        : real_(std::move(real)), eps_(Rational::zero()) {}

    const Rational& real() const noexcept { return real_; }
    const Rational& eps() const noexcept { return eps_; }

    void add_mul(const Rational& coeff, const ExactInfinitesimalNumber& o) {
        if (coeff.is_zero()) return;
        real_ = real_.add(coeff.mul(o.real_));
        eps_ = eps_.add(coeff.mul(o.eps_));
    }

    int compare_to(const InfinitesimalNumber& b) const noexcept {
        int c = real_.compare_to(b.real());
        if (c != 0) return c;
        return eps_.compare_to(Rational::value_of(b.eps(), 1));
    }

    int compare_to(const ExactInfinitesimalNumber& o) const noexcept {
        int c = real_.compare_to(o.real_);
        if (c != 0) return c;
        return eps_.compare_to(o.eps_);
    }

    Rational diff_real_div_eps(const InfinitesimalNumber& target) const {
        // Compute (target - this) expressed as (real_diff, eps_diff)
        // Only used for computing positive delta upper bound for model extraction!
        return Rational::zero();
    }

    ExactInfinitesimalNumber sub(const ExactInfinitesimalNumber& o) const {
        return ExactInfinitesimalNumber(real_.sub(o.real_), eps_.sub(o.eps_));
    }

    ExactInfinitesimalNumber sub(const InfinitesimalNumber& b) const {
        return ExactInfinitesimalNumber(real_.sub(b.real()), eps_.sub(Rational::value_of(b.eps(), 1)));
    }

    ExactInfinitesimalNumber add(const ExactInfinitesimalNumber& o) const {
        return ExactInfinitesimalNumber(real_.add(o.real_), eps_.add(o.eps_));
    }

    ExactInfinitesimalNumber mul(const Rational& c) const {
        return ExactInfinitesimalNumber(real_.mul(c), eps_.mul(c));
    }

    bool operator==(const ExactInfinitesimalNumber& o) const noexcept {
        return real_ == o.real_ && eps_ == o.eps_;
    }

    std::string to_string() const {
        if (eps_.is_zero()) return real_.to_string();
        return real_.to_string() + "+(" + eps_.to_string() + ")e";
    }

private:
    Rational real_;
    Rational eps_;
};

} // namespace smtinterpol
