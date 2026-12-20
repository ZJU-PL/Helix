#include "logic/rational.hpp"
#include "logic/exceptions.hpp"
#include "util/hash_utils.hpp"

#include <cstdlib>
#include <limits>
#include <numeric>

namespace smtinterpol {

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;

inline constexpr int64_t kMaxInline = std::numeric_limits<int64_t>::max();

inline bool fits_inline(i128 v) noexcept {
    return v >= -static_cast<i128>(kMaxInline) && v <= static_cast<i128>(kMaxInline);
}

inline u128 abs_i128(i128 v) noexcept {
    return v < 0 ? static_cast<u128>(-v) : static_cast<u128>(v);
}

inline u128 gcd_u128(u128 a, u128 b) noexcept {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline uint64_t gcd_u64(uint64_t a, uint64_t b) noexcept {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline BigInt i128_to_bigint(i128 v) {
    bool neg = v < 0;
    u128 u = abs_i128(v);
    BigInt r(static_cast<uint64_t>(u >> 64));
    r = r << 64;
    r += BigInt(static_cast<uint64_t>(u));
    return neg ? -r : r;
}

} // namespace

const Rational& Rational::zero() noexcept {
    static const Rational v(0, 1, RawTag{});
    return v;
}
const Rational& Rational::one() noexcept {
    static const Rational v(1, 1, RawTag{});
    return v;
}
const Rational& Rational::mone() noexcept {
    static const Rational v(-1, 1, RawTag{});
    return v;
}
const Rational& Rational::two() noexcept {
    static const Rational v(2, 1, RawTag{});
    return v;
}
const Rational& Rational::positive_infinity() noexcept {
    static const Rational v(1, 0, RawTag{});
    return v;
}
const Rational& Rational::negative_infinity() noexcept {
    static const Rational v(-1, 0, RawTag{});
    return v;
}
const Rational& Rational::nan() noexcept {
    static const Rational v(0, 0, RawTag{});
    return v;
}

Rational Rational::make_big(BigInt n, BigInt d) {
    // Assumes normalized: d > 0, gcd(|n|, d) == 1
    if (n.fits_i64_abs_safe() && d.fits_i64_abs_safe()) {
        return Rational(n.to_i64(), d.to_i64(), RawTag{});
    }
    auto* p = new BigRat(std::move(n), std::move(d));
    return Rational(static_cast<int64_t>(reinterpret_cast<uintptr_t>(p)), -1, RawTag{});
}

Rational Rational::value_of(int64_t num, int64_t den) {
    if (den == 0) {
        if (num == 0) return nan();
        return num > 0 ? positive_infinity() : negative_infinity();
    }
    if (num == 0) return zero();
    if (num == std::numeric_limits<int64_t>::min() || den == std::numeric_limits<int64_t>::min()) {
        return value_of(BigInt(num), BigInt(den));
    }
    if (den < 0) {
        num = -num;
        den = -den;
    }
    if (den == 1) {
        return Rational(num, 1, RawTag{});
    }
    uint64_t anum = static_cast<uint64_t>(num < 0 ? -num : num);
    uint64_t g = gcd_u64(anum, static_cast<uint64_t>(den));
    if (g > 1) {
        num /= static_cast<int64_t>(g);
        den /= static_cast<int64_t>(g);
    }
    return Rational(num, den, RawTag{});
}

Rational Rational::value_of(const BigInt& num, const BigInt& den) {
    int ds = den.signum();
    if (ds == 0) {
        int ns = num.signum();
        if (ns == 0) return nan();
        return ns > 0 ? positive_infinity() : negative_infinity();
    }
    if (num.is_zero()) return zero();
    BigInt n = ds < 0 ? -num : num;
    BigInt d = ds < 0 ? -den : den;
    if (!d.is_one()) {
        BigInt g = BigInt::gcd(n, d);
        if (!g.is_one()) {
            n = n / g;
            d = d / g;
        }
    }
    return make_big(std::move(n), std::move(d));
}

Rational Rational::value_of(const BigInt& num) {
    if (num.fits_i64_abs_safe()) {
        return Rational(num.to_i64(), 1, RawTag{});
    }
    auto* p = new BigRat(num, BigInt(static_cast<int64_t>(1)));
    return Rational(static_cast<int64_t>(reinterpret_cast<uintptr_t>(p)), -1, RawTag{});
}

Rational Rational::from_decimal_string(std::string_view dec) {
    if (dec.empty()) throw SMTLIBException("Empty decimal literal");
    bool neg = false;
    size_t start = 0;
    if (dec[0] == '-') { neg = true; start = 1; }
    else if (dec[0] == '+') { start = 1; }
    size_t dot = dec.find('.', start);
    if (dot == std::string_view::npos) {
        BigInt n(dec.substr(start));
        if (neg) n = -n;
        return value_of(n);
    }
    std::string digits;
    digits.reserve(dec.size() - start);
    digits.append(dec.substr(start, dot - start));
    std::string_view frac = dec.substr(dot + 1);
    while (!frac.empty() && frac.back() == '0') frac.remove_suffix(1);
    digits.append(frac);
    if (digits.empty()) return zero();
    BigInt n(digits);
    if (neg) n = -n;
    if (frac.empty()) return value_of(n);
    BigInt d = BigInt::pow(BigInt(static_cast<int64_t>(10)), frac.size());
    return value_of(n, d);
}

Rational Rational::from_string(std::string_view s) {
    if (s == "inf") return positive_infinity();
    if (s == "-inf") return negative_infinity();
    if (s == "nan") return nan();
    size_t slash = s.find('/');
    if (slash != std::string_view::npos) {
        return value_of(BigInt(s.substr(0, slash)), BigInt(s.substr(slash + 1)));
    }
    if (s.find('.') != std::string_view::npos) {
        return from_decimal_string(s);
    }
    return value_of(BigInt(s));
}

bool Rational::is_integral() const noexcept {
    if (den_ == -1) return big_ptr()->den.is_one();
    return den_ <= 1;
}

bool Rational::is_negative() const noexcept {
    if (den_ == -1) return big_ptr()->num.is_negative();
    return num_ < 0;
}

int Rational::signum() const noexcept {
    if (den_ == -1) return big_ptr()->num.signum();
    return num_ < 0 ? -1 : (num_ == 0 ? 0 : 1);
}

BigInt Rational::numerator() const {
    if (den_ == -1) return big_ptr()->num;
    return BigInt(num_);
}

BigInt Rational::denominator() const {
    if (den_ == -1) return big_ptr()->den;
    return BigInt(den_);
}

Rational Rational::add(const Rational& o) const {
    if (den_ > 0 && o.den_ > 0) {
        if (num_ == 0) return o;
        if (o.num_ == 0) return *this;
        if (den_ == o.den_) {
            i128 n = static_cast<i128>(num_) + static_cast<i128>(o.num_);
            if (fits_inline(n)) {
                return value_of(static_cast<int64_t>(n), den_);
            }
            return value_of(i128_to_bigint(n), BigInt(den_));
        }
        uint64_t g = gcd_u64(static_cast<uint64_t>(den_), static_cast<uint64_t>(o.den_));
        int64_t td = den_ / static_cast<int64_t>(g);
        int64_t od = o.den_ / static_cast<int64_t>(g);
        i128 new_n = static_cast<i128>(num_) * od + static_cast<i128>(o.num_) * td;
        i128 new_d = static_cast<i128>(den_) * od;
        if (new_n == 0) return zero();
        u128 g2 = gcd_u128(abs_i128(new_n), static_cast<u128>(new_d));
        if (g2 > 1) {
            new_n /= static_cast<i128>(g2);
            new_d /= static_cast<i128>(g2);
        }
        if (fits_inline(new_n) && fits_inline(new_d)) {
            return Rational(static_cast<int64_t>(new_n), static_cast<int64_t>(new_d), RawTag{});
        }
        return value_of(i128_to_bigint(new_n), i128_to_bigint(new_d));
    }
    // Special values (inf/nan)
    if (is_zero()) return o;
    if (o.is_zero()) return *this;
    if (den_ == 0 || o.den_ == 0) {
        if (is_nan() || o.is_nan()) return nan();
        if (den_ == 0 && o.den_ == 0) {
            return (num_ == o.num_) ? *this : nan();
        }
        return (den_ == 0) ? *this : o;
    }
    // At least one is big rational
    BigInt tn = numerator(), td = denominator();
    BigInt on = o.numerator(), od = o.denominator();
    if (td == od) {
        return value_of(tn + on, td);
    }
    BigInt g = BigInt::gcd(td, od);
    BigInt tdg = td / g;
    BigInt odg = od / g;
    return value_of(tn * odg + on * tdg, td * odg);
}

Rational Rational::sub(const Rational& o) const {
    if (o.is_zero()) return *this;
    return add(o.negate());
}

Rational Rational::mul(const Rational& o) const {
    if (den_ > 0 && o.den_ > 0) {
        if (num_ == 0 || o.num_ == 0) return zero();
        if (den_ == 1 && num_ == 1) return o;
        if (o.den_ == 1 && o.num_ == 1) return *this;
        if (den_ == 1 && num_ == -1) return o.negate();
        if (o.den_ == 1 && o.num_ == -1) return negate();
        // Cross-cancel before multiplying to stay inline longer!
        uint64_t g1 = gcd_u64(static_cast<uint64_t>(num_ < 0 ? -num_ : num_), static_cast<uint64_t>(o.den_));
        uint64_t g2 = gcd_u64(static_cast<uint64_t>(o.num_ < 0 ? -o.num_ : o.num_), static_cast<uint64_t>(den_));
        i128 n = static_cast<i128>(num_ / static_cast<int64_t>(g1)) * (o.num_ / static_cast<int64_t>(g2));
        i128 d = static_cast<i128>(den_ / static_cast<int64_t>(g2)) * (o.den_ / static_cast<int64_t>(g1));
        if (fits_inline(n) && fits_inline(d)) {
            return Rational(static_cast<int64_t>(n), static_cast<int64_t>(d), RawTag{});
        }
        return make_big(i128_to_bigint(n), i128_to_bigint(d));
    }
    if (den_ == 0 || o.den_ == 0) {
        int s = signum() * o.signum();
        return s > 0 ? positive_infinity() : (s < 0 ? negative_infinity() : nan());
    }
    if (is_zero() || o.is_zero()) return zero();
    if (is_one()) return o;
    if (o.is_one()) return *this;
    if (is_mone()) return o.negate();
    if (o.is_mone()) return negate();
    return value_of(numerator() * o.numerator(), denominator() * o.denominator());
}

Rational Rational::mul(const BigInt& o) const {
    if (o.is_zero()) {
        return den_ == 0 ? nan() : zero();
    }
    if (o.is_one()) return *this;
    if (o.fits_i64_abs_safe()) {
        return mul(Rational(o.to_i64(), 1, RawTag{}));
    }
    if (den_ == 0) {
        int s = num_ * o.signum();
        return s > 0 ? positive_infinity() : (s < 0 ? negative_infinity() : nan());
    }
    if (is_zero()) return zero();
    return value_of(numerator() * o, denominator());
}

Rational Rational::div(const Rational& o) const {
    if (o.is_one()) return *this;
    if (o.is_mone()) return negate();
    if (den_ > 0 && o.den_ > 0) {
        if (o.num_ == 0) {
            return num_ == 0 ? nan() : (num_ > 0 ? positive_infinity() : negative_infinity());
        }
        if (num_ == 0) return zero();
        int64_t on = o.num_, od = o.den_;
        if (on < 0) {
            on = -on;
            od = -od;
        }
        // multiply by od / on (cross-canceling)
        uint64_t g1 = gcd_u64(static_cast<uint64_t>(num_ < 0 ? -num_ : num_), static_cast<uint64_t>(on));
        uint64_t g2 = gcd_u64(static_cast<uint64_t>(od < 0 ? -od : od), static_cast<uint64_t>(den_));
        i128 n = static_cast<i128>(num_ / static_cast<int64_t>(g1)) * (od / static_cast<int64_t>(g2));
        i128 d = static_cast<i128>(den_ / static_cast<int64_t>(g2)) * (on / static_cast<int64_t>(g1));
        if (fits_inline(n) && fits_inline(d)) {
            return Rational(static_cast<int64_t>(n), static_cast<int64_t>(d), RawTag{});
        }
        return make_big(i128_to_bigint(n), i128_to_bigint(d));
    }
    // Special values
    if (is_nan() || o.is_nan()) return nan();
    if (den_ == 0 && o.den_ == 0) return nan();
    if (den_ == 0) {
        if (o.is_zero()) return *this;
        return o.is_negative() ? negate() : *this;
    }
    if (o.den_ == 0) return zero();
    if (o.is_zero()) {
        int s = signum();
        return s > 0 ? positive_infinity() : (s < 0 ? negative_infinity() : nan());
    }
    return value_of(numerator() * o.denominator(), denominator() * o.numerator());
}

Rational Rational::negate() const {
    if (den_ >= 0) {
        return Rational(-num_, den_, RawTag{});
    }
    BigRat* p = big_ptr();
    return make_big(-p->num, p->den);
}

Rational Rational::inverse() const {
    if (den_ == 0) {
        return is_nan() ? nan() : zero();
    }
    if (den_ > 0) {
        if (num_ == 0) return positive_infinity();
        if (num_ < 0) return Rational(-den_, -num_, RawTag{});
        return Rational(den_, num_, RawTag{});
    }
    BigRat* p = big_ptr();
    if (p->num.is_negative()) return make_big(-p->den, -p->num);
    return make_big(p->den, p->num);
}

Rational Rational::abs() const {
    if (den_ >= 0) {
        return Rational(num_ < 0 ? -num_ : num_, den_, RawTag{});
    }
    BigRat* p = big_ptr();
    return make_big(p->num.abs(), p->den);
}

Rational Rational::floor() const {
    if (den_ >= 0) {
        if (den_ <= 1) return *this;
        int64_t q = num_ / den_;
        if (num_ < 0) --q;
        return Rational(q, 1, RawTag{});
    }
    BigRat* p = big_ptr();
    if (p->den.is_one()) return *this;
    return value_of(BigInt::floor_div(p->num, p->den));
}

Rational Rational::ceil() const {
    if (den_ >= 0) {
        if (den_ <= 1) return *this;
        int64_t q = num_ / den_;
        if (num_ > 0) ++q;
        return Rational(q, 1, RawTag{});
    }
    BigRat* p = big_ptr();
    if (p->den.is_one()) return *this;
    return value_of(BigInt::ceil_div(p->num, p->den));
}

Rational Rational::frac() const {
    if (den_ >= 0) {
        if (den_ <= 1) return zero();
        int64_t r = num_ % den_;
        if (r < 0) r += den_;
        return Rational(r, den_, RawTag{});
    }
    BigRat* p = big_ptr();
    if (p->den.is_one()) return zero();
    return make_big(BigInt::smt_mod(p->num, p->den), p->den);
}

Rational Rational::gcd(const Rational& o) const {
    if (is_zero()) return o.abs();
    if (o.is_zero()) return abs();
    if (den_ == 0 || o.den_ == 0) return nan();
    if (den_ > 0 && o.den_ > 0) {
        uint64_t gd = gcd_u64(static_cast<uint64_t>(den_), static_cast<uint64_t>(o.den_));
        i128 d = static_cast<i128>(den_ / static_cast<int64_t>(gd)) * o.den_;
        uint64_t an = static_cast<uint64_t>(num_ < 0 ? -num_ : num_);
        uint64_t ao = static_cast<uint64_t>(o.num_ < 0 ? -o.num_ : o.num_);
        uint64_t gn = gcd_u64(an, ao);
        if (fits_inline(d)) {
            return value_of(static_cast<int64_t>(gn), static_cast<int64_t>(d));
        }
        return value_of(BigInt(gn), i128_to_bigint(d));
    }
    BigInt td = denominator(), od = o.denominator();
    BigInt gd = BigInt::gcd(td, od);
    BigInt d = (td / gd) * od;
    BigInt n = BigInt::gcd(numerator(), o.numerator());
    return value_of(n, d);
}

int Rational::compare_to(const Rational& o) const noexcept {
    if (den_ >= 0 && o.den_ >= 0) {
        if (den_ == o.den_) {
            return num_ < o.num_ ? -1 : (num_ == o.num_ ? 0 : 1);
        }
        if (den_ == 0) return num_; // +inf > finite, -inf < finite, nan handled below
        if (o.den_ == 0) return -o.num_;
        i128 lt = static_cast<i128>(num_) * o.den_;
        i128 rt = static_cast<i128>(o.num_) * den_;
        return lt < rt ? -1 : (lt == rt ? 0 : 1);
    }
    if (den_ == 0) return num_;
    if (o.den_ == 0) return -o.num_;
    BigInt lt = numerator() * o.denominator();
    BigInt rt = o.numerator() * denominator();
    return lt.compare(rt);
}

bool Rational::operator==(const Rational& o) const noexcept {
    if (den_ != o.den_) return false;
    if (den_ >= 0) return num_ == o.num_;
    BigRat* a = big_ptr();
    BigRat* b = o.big_ptr();
    return a == b || (a->num == b->num && a->den == b->den);
}

uint32_t Rational::hash_code() const noexcept {
    if (den_ >= 0) {
        uint32_t h1 = hash_utils::hash_jenkins_pair(
            static_cast<uint32_t>(num_), static_cast<uint32_t>(static_cast<uint64_t>(num_) >> 32));
        uint32_t h2 = hash_utils::hash_jenkins_pair(
            static_cast<uint32_t>(den_), static_cast<uint32_t>(static_cast<uint64_t>(den_) >> 32));
        return hash_utils::hash_jenkins_pair(h1, h2);
    }
    BigRat* p = big_ptr();
    return hash_utils::hash_jenkins_pair(p->num.hash_code(), p->den.hash_code());
}

std::string Rational::to_string() const {
    if (den_ == 0) {
        return num_ > 0 ? "inf" : (num_ == 0 ? "nan" : "-inf");
    }
    if (den_ == 1) return std::to_string(num_);
    if (den_ > 0) return std::to_string(num_) + "/" + std::to_string(den_);
    BigRat* p = big_ptr();
    if (p->den.is_one()) return p->num.to_string();
    return p->num.to_string() + "/" + p->den.to_string();
}

double Rational::to_double() const noexcept {
    if (den_ == 0) {
        if (num_ > 0) return std::numeric_limits<double>::infinity();
        if (num_ < 0) return -std::numeric_limits<double>::infinity();
        return std::numeric_limits<double>::quiet_NaN();
    }
    if (den_ > 0) {
        return static_cast<double>(num_) / static_cast<double>(den_);
    }
    BigRat* p = big_ptr();
    return mpz_get_d(p->num.raw()) / mpz_get_d(p->den.raw());
}

} // namespace smtinterpol
