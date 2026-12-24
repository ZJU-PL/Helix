#include "logic/rational.hpp"
#include "logic/exceptions.hpp"
#include "util/hash_utils.hpp"

#include <bit>
#include <cmath>
#include <cstdlib>
#include <limits>
#include <numeric>
#include <utility>
#include <vector>

namespace helix {

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;

inline constexpr int64_t kMaxInline = std::numeric_limits<int64_t>::max();
inline constexpr int64_t kMinInt64 = std::numeric_limits<int64_t>::min();

inline bool fits_inline(i128 v) noexcept {
    return v >= -static_cast<i128>(kMaxInline) && v <= static_cast<i128>(kMaxInline);
}

inline u128 abs_i128(i128 v) noexcept {
    return v < 0 ? static_cast<u128>(-v) : static_cast<u128>(v);
}

// Stein's binary GCD (avoids slow 64-bit division/modulo instructions).
inline uint64_t gcd_u64(uint64_t u, uint64_t v) noexcept {
    if (u == 0) return v;
    if (v == 0) return u;
    unsigned shift = static_cast<unsigned>(std::countr_zero(u | v));
    u >>= std::countr_zero(u);
    do {
        v >>= std::countr_zero(v);
        if (u > v) std::swap(u, v);
        v -= u;
    } while (v != 0);
    return u << shift;
}

inline BigInt i128_to_bigint(i128 v) {
    bool neg = v < 0;
    u128 u = abs_i128(v);
    BigInt r(static_cast<uint64_t>(u >> 64));
    r = r << 64;
    r += BigInt(static_cast<uint64_t>(u));
    return neg ? -r : r;
}

// Per-thread freelist pool for BigRat to avoid heap churn on >63-bit overflows
// and reuse GMP limb allocations cleanly (freed at thread exit for zero leaks under LSan).
// State: 0 = uninitialized, 1 = alive, -1 = destroyed (avoids resurrecting during teardown).
constexpr size_t kBigRatPoolMax = 1024;
thread_local int g_big_rat_pool_state = 0;

struct BigRatPool {
    std::vector<Rational::BigRat*> free_list;
    BigRatPool() {
        free_list.reserve(256);
        g_big_rat_pool_state = 1;
    }
    ~BigRatPool() {
        g_big_rat_pool_state = -1;
        for (Rational::BigRat* p : free_list) delete p;
        free_list.clear();
    }
};

BigRatPool& big_rat_pool() noexcept {
    thread_local BigRatPool pool;
    return pool;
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

Rational::BigRat* Rational::alloc_big(BigInt n, BigInt d) {
    if (g_big_rat_pool_state >= 0) {
        BigRatPool& pool = big_rat_pool();
        if (g_big_rat_pool_state == 1 && !pool.free_list.empty()) {
            BigRat* p = pool.free_list.back();
            pool.free_list.pop_back();
            mpz_swap(p->num.raw(), n.raw());
            mpz_swap(p->den.raw(), d.raw());
            p->refcount.store(1, std::memory_order_relaxed);
            return p;
        }
    }
    return new BigRat(std::move(n), std::move(d));
}

void Rational::free_big(BigRat* p) noexcept {
    if (g_big_rat_pool_state == 1) {
        BigRatPool& pool = big_rat_pool();
        if (pool.free_list.size() < kBigRatPoolMax) {
            pool.free_list.push_back(p);
            return;
        }
    }
    delete p;
}

Rational Rational::make_big(BigInt n, BigInt d) {
    // Assumes normalized: d > 0, gcd(|n|, d) == 1
    if (n.fits_i64_abs_safe() && d.fits_i64_abs_safe()) {
        return Rational(n.to_i64(), d.to_i64(), RawTag{});
    }
    BigRat* p = alloc_big(std::move(n), std::move(d));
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
    BigRat* p = alloc_big(BigInt(num), BigInt::one());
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
        if (den_ == 1 && o.den_ == 1) {
            int64_t s;
            if (!__builtin_add_overflow(num_, o.num_, &s) && s != kMinInt64) {
                return Rational(s, 1, RawTag{});
            }
            return value_of(i128_to_bigint(static_cast<i128>(num_) + static_cast<i128>(o.num_)));
        }
        if (den_ == o.den_) {
            i128 n = static_cast<i128>(num_) + static_cast<i128>(o.num_);
            if (n == 0) return zero();
            uint64_t g = gcd_u64(static_cast<uint64_t>(abs_i128(n) % static_cast<u128>(den_)),
                                 static_cast<uint64_t>(den_));
            if (g > 1) {
                n /= static_cast<i128>(g);
                int64_t d = den_ / static_cast<int64_t>(g);
                if (fits_inline(n)) return Rational(static_cast<int64_t>(n), d, RawTag{});
                return make_big(i128_to_bigint(n), BigInt(d));
            }
            if (fits_inline(n)) return Rational(static_cast<int64_t>(n), den_, RawTag{});
            return make_big(i128_to_bigint(n), BigInt(den_));
        }
        if (den_ == 1) {
            // gcd(num_ * o.den_ + o.num_, o.den_) == gcd(o.num_, o.den_) == 1
            i128 new_n = static_cast<i128>(num_) * o.den_ + static_cast<i128>(o.num_);
            if (fits_inline(new_n)) return Rational(static_cast<int64_t>(new_n), o.den_, RawTag{});
            return make_big(i128_to_bigint(new_n), BigInt(o.den_));
        }
        if (o.den_ == 1) {
            i128 new_n = static_cast<i128>(o.num_) * den_ + static_cast<i128>(num_);
            if (fits_inline(new_n)) return Rational(static_cast<int64_t>(new_n), den_, RawTag{});
            return make_big(i128_to_bigint(new_n), BigInt(den_));
        }
        uint64_t g = gcd_u64(static_cast<uint64_t>(den_), static_cast<uint64_t>(o.den_));
        int64_t td = den_ / static_cast<int64_t>(g);
        int64_t od = o.den_ / static_cast<int64_t>(g);
        i128 new_n = static_cast<i128>(num_) * od + static_cast<i128>(o.num_) * td;
        i128 new_d = static_cast<i128>(den_) * od;
        if (new_n == 0) return zero();
        if (g > 1) {
            // Every prime factor of gcd(new_n, new_d) divides g.
            uint64_t g2 = gcd_u64(static_cast<uint64_t>(abs_i128(new_n) % g), g);
            if (g2 > 1) {
                new_n /= static_cast<i128>(g2);
                new_d /= static_cast<i128>(g2);
            }
        }
        if (fits_inline(new_n) && fits_inline(new_d)) {
            return Rational(static_cast<int64_t>(new_n), static_cast<int64_t>(new_d), RawTag{});
        }
        return make_big(i128_to_bigint(new_n), i128_to_bigint(new_d));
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
    BigInt tn_tmp, td_tmp, on_tmp, od_tmp;
    const BigInt& tn = (den_ == -1) ? big_ptr()->num : (tn_tmp = BigInt(num_));
    const BigInt& td = (den_ == -1) ? big_ptr()->den : (td_tmp = BigInt(den_));
    const BigInt& on = (o.den_ == -1) ? o.big_ptr()->num : (on_tmp = BigInt(o.num_));
    const BigInt& od = (o.den_ == -1) ? o.big_ptr()->den : (od_tmp = BigInt(o.den_));
    if (td == od) {
        return value_of(tn + on, td);
    }
    if (td.is_one()) {
        return make_big(tn * od + on, od);
    }
    if (od.is_one()) {
        return make_big(on * td + tn, td);
    }
    BigInt g = BigInt::gcd(td, od);
    BigInt tdg = td / g;
    BigInt odg = od / g;
    BigInt new_n = tn * odg + on * tdg;
    if (new_n.is_zero()) return zero();
    BigInt new_d = td * odg;
    if (!g.is_one()) {
        BigInt g2 = BigInt::gcd(new_n, g);
        if (!g2.is_one()) {
            new_n = new_n / g2;
            new_d = new_d / g2;
        }
    }
    return make_big(std::move(new_n), std::move(new_d));
}

Rational Rational::sub(const Rational& o) const {
    if (den_ == 1 && o.den_ == 1) {
        int64_t s;
        if (!__builtin_sub_overflow(num_, o.num_, &s) && s != kMinInt64) {
            return Rational(s, 1, RawTag{});
        }
        return value_of(i128_to_bigint(static_cast<i128>(num_) - static_cast<i128>(o.num_)));
    }
    if (o.is_zero()) return *this;
    return add(o.negate());
}

Rational Rational::mul(const Rational& o) const {
    if (den_ > 0 && o.den_ > 0) {
        if (num_ == 0 || o.num_ == 0) return zero();
        if (den_ == 1 && o.den_ == 1) {
            int64_t p;
            if (!__builtin_mul_overflow(num_, o.num_, &p) && p != kMinInt64) {
                return Rational(p, 1, RawTag{});
            }
            return value_of(i128_to_bigint(static_cast<i128>(num_) * static_cast<i128>(o.num_)));
        }
        if (den_ == 1 && num_ == 1) return o;
        if (o.den_ == 1 && o.num_ == 1) return *this;
        if (den_ == 1 && num_ == -1) return Rational(-o.num_, o.den_, RawTag{});
        if (o.den_ == 1 && o.num_ == -1) return Rational(-num_, den_, RawTag{});
        // Cross-cancel before multiplying (skip gcd when denominator is 1).
        uint64_t g1 = (o.den_ == 1) ? 1u
            : gcd_u64(static_cast<uint64_t>(num_ < 0 ? -num_ : num_), static_cast<uint64_t>(o.den_));
        uint64_t g2 = (den_ == 1) ? 1u
            : gcd_u64(static_cast<uint64_t>(o.num_ < 0 ? -o.num_ : o.num_), static_cast<uint64_t>(den_));
        i128 n = static_cast<i128>(g1 == 1 ? num_ : num_ / static_cast<int64_t>(g1)) *
                 (g2 == 1 ? o.num_ : o.num_ / static_cast<int64_t>(g2));
        i128 d = static_cast<i128>(g2 == 1 ? den_ : den_ / static_cast<int64_t>(g2)) *
                 (g1 == 1 ? o.den_ : o.den_ / static_cast<int64_t>(g1));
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
    BigInt tn_tmp, td_tmp, on_tmp, od_tmp;
    const BigInt& tn = (den_ == -1) ? big_ptr()->num : (tn_tmp = BigInt(num_));
    const BigInt& td = (den_ == -1) ? big_ptr()->den : (td_tmp = BigInt(den_));
    const BigInt& on = (o.den_ == -1) ? o.big_ptr()->num : (on_tmp = BigInt(o.num_));
    const BigInt& od = (o.den_ == -1) ? o.big_ptr()->den : (od_tmp = BigInt(o.den_));
    BigInt g1 = od.is_one() ? BigInt::one() : BigInt::gcd(tn, od);
    BigInt g2 = td.is_one() ? BigInt::one() : BigInt::gcd(on, td);
    BigInt rn = (g1.is_one() ? tn : (tn / g1)) * (g2.is_one() ? on : (on / g2));
    BigInt rd = (g2.is_one() ? td : (td / g2)) * (g1.is_one() ? od : (od / g1));
    return make_big(std::move(rn), std::move(rd));
}

Rational& Rational::add_mul_inplace(const Rational& a, const Rational& b) {
    if (a.is_zero() || b.is_zero()) return *this;
    if (den_ == 1 && a.den_ == 1 && b.den_ == 1) {
        // |num_|, |a.num_|, |b.num_| <= INT64_MAX => |num_ + a*b| < 2^126 + 2^63 < INT128_MAX
        i128 v = static_cast<i128>(num_) + static_cast<i128>(a.num_) * static_cast<i128>(b.num_);
        if (fits_inline(v)) {
            num_ = static_cast<int64_t>(v);
            return *this;
        }
        *this = value_of(i128_to_bigint(v));
        return *this;
    }
    if (den_ > 0 && a.den_ > 0 && b.den_ > 0) {
        if (num_ == 0) {
            *this = a.mul(b);
            return *this;
        }
        uint64_t g1 = (b.den_ == 1) ? 1u
            : gcd_u64(static_cast<uint64_t>(a.num_ < 0 ? -a.num_ : a.num_), static_cast<uint64_t>(b.den_));
        uint64_t g2 = (a.den_ == 1) ? 1u
            : gcd_u64(static_cast<uint64_t>(b.num_ < 0 ? -b.num_ : b.num_), static_cast<uint64_t>(a.den_));
        i128 pn = static_cast<i128>(g1 == 1 ? a.num_ : a.num_ / static_cast<int64_t>(g1)) *
                  (g2 == 1 ? b.num_ : b.num_ / static_cast<int64_t>(g2));
        i128 pd = static_cast<i128>(g2 == 1 ? a.den_ : a.den_ / static_cast<int64_t>(g2)) *
                  (g1 == 1 ? b.den_ : b.den_ / static_cast<int64_t>(g1));
        if (fits_inline(pn) && fits_inline(pd)) {
            int64_t pns = static_cast<int64_t>(pn);
            int64_t pds = static_cast<int64_t>(pd);
            if (den_ == pds) {
                i128 n = static_cast<i128>(num_) + static_cast<i128>(pns);
                if (n == 0) { num_ = 0; den_ = 1; return *this; }
                if (den_ == 1) {
                    if (fits_inline(n)) { num_ = static_cast<int64_t>(n); return *this; }
                    *this = value_of(i128_to_bigint(n));
                    return *this;
                }
                uint64_t g = gcd_u64(static_cast<uint64_t>(abs_i128(n) % static_cast<u128>(den_)),
                                     static_cast<uint64_t>(den_));
                if (g > 1) { n /= static_cast<i128>(g); den_ /= static_cast<int64_t>(g); }
                if (fits_inline(n)) { num_ = static_cast<int64_t>(n); return *this; }
                *this = make_big(i128_to_bigint(n), BigInt(den_));
                return *this;
            }
            if (den_ == 1) {
                i128 new_n = static_cast<i128>(num_) * pds + static_cast<i128>(pns);
                if (fits_inline(new_n)) { num_ = static_cast<int64_t>(new_n); den_ = pds; return *this; }
                *this = make_big(i128_to_bigint(new_n), BigInt(pds));
                return *this;
            }
            if (pds == 1) {
                i128 new_n = static_cast<i128>(pns) * den_ + static_cast<i128>(num_);
                if (fits_inline(new_n)) { num_ = static_cast<int64_t>(new_n); return *this; }
                *this = make_big(i128_to_bigint(new_n), BigInt(den_));
                return *this;
            }
            uint64_t g = gcd_u64(static_cast<uint64_t>(den_), static_cast<uint64_t>(pds));
            int64_t td = den_ / static_cast<int64_t>(g);
            int64_t od = pds / static_cast<int64_t>(g);
            i128 new_n = static_cast<i128>(num_) * od + static_cast<i128>(pns) * td;
            i128 new_d = static_cast<i128>(den_) * od;
            if (new_n == 0) { num_ = 0; den_ = 1; return *this; }
            if (g > 1) {
                uint64_t g2 = gcd_u64(static_cast<uint64_t>(abs_i128(new_n) % g), g);
                if (g2 > 1) {
                    new_n /= static_cast<i128>(g2);
                    new_d /= static_cast<i128>(g2);
                }
            }
            if (fits_inline(new_n) && fits_inline(new_d)) {
                num_ = static_cast<int64_t>(new_n);
                den_ = static_cast<int64_t>(new_d);
                return *this;
            }
            *this = make_big(i128_to_bigint(new_n), i128_to_bigint(new_d));
            return *this;
        }
        *this = add(make_big(i128_to_bigint(pn), i128_to_bigint(pd)));
        return *this;
    }
    if (den_ != 0 && a.den_ != 0 && b.den_ != 0) {
        if (is_zero()) {
            *this = a.mul(b);
            return *this;
        }
        BigInt tn_tmp, td_tmp, an_tmp, ad_tmp, bn_tmp, bd_tmp;
        const BigInt& tn = (den_ == -1) ? big_ptr()->num : (tn_tmp = BigInt(num_));
        const BigInt& td = (den_ == -1) ? big_ptr()->den : (td_tmp = BigInt(den_));
        const BigInt& an = (a.den_ == -1) ? a.big_ptr()->num : (an_tmp = BigInt(a.num_));
        const BigInt& ad = (a.den_ == -1) ? a.big_ptr()->den : (ad_tmp = BigInt(a.den_));
        const BigInt& bn = (b.den_ == -1) ? b.big_ptr()->num : (bn_tmp = BigInt(b.num_));
        const BigInt& bd = (b.den_ == -1) ? b.big_ptr()->den : (bd_tmp = BigInt(b.den_));
        // Cross-cancel product a*b
        BigInt g1 = bd.is_one() ? BigInt::one() : BigInt::gcd(an, bd);
        BigInt g2 = ad.is_one() ? BigInt::one() : BigInt::gcd(bn, ad);
        BigInt pn = (g1.is_one() ? an : (an / g1)) * (g2.is_one() ? bn : (bn / g2));
        BigInt pd = (g2.is_one() ? ad : (ad / g2)) * (g1.is_one() ? bd : (bd / g1));
        if (td == pd) {
            BigInt new_n = tn + pn;
            if (new_n.is_zero()) { *this = zero(); return *this; }
            if (td.is_one()) { *this = make_big(std::move(new_n), BigInt::one()); return *this; }
            BigInt g = BigInt::gcd(new_n, td);
            if (!g.is_one()) *this = make_big(new_n / g, td / g);
            else *this = make_big(std::move(new_n), td);
            return *this;
        }
        if (td.is_one()) {
            BigInt new_n = std::move(pn);
            mpz_addmul(new_n.raw(), tn.raw(), pd.raw());
            *this = make_big(std::move(new_n), std::move(pd));
            return *this;
        }
        if (pd.is_one()) {
            BigInt new_n = tn;
            mpz_addmul(new_n.raw(), pn.raw(), td.raw());
            *this = make_big(std::move(new_n), td);
            return *this;
        }
        BigInt g = BigInt::gcd(td, pd);
        BigInt tdg = g.is_one() ? td : (td / g);
        BigInt pdg = g.is_one() ? pd : (pd / g);
        BigInt new_n = tn * pdg;
        mpz_addmul(new_n.raw(), pn.raw(), tdg.raw());
        if (new_n.is_zero()) { *this = zero(); return *this; }
        BigInt new_d = td * pdg;
        if (!g.is_one()) {
            BigInt g2_add = BigInt::gcd(new_n, g);
            if (!g2_add.is_one()) {
                new_n = new_n / g2_add;
                new_d = new_d / g2_add;
            }
        }
        *this = make_big(std::move(new_n), std::move(new_d));
        return *this;
    }
    *this = add(a.mul(b));
    return *this;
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
        // multiply by od / on (cross-canceling; skip gcd when denominator is 1)
        uint64_t g1 = (on == 1) ? 1u
            : gcd_u64(static_cast<uint64_t>(num_ < 0 ? -num_ : num_), static_cast<uint64_t>(on));
        uint64_t g2 = (den_ == 1) ? 1u
            : gcd_u64(static_cast<uint64_t>(od < 0 ? -od : od), static_cast<uint64_t>(den_));
        i128 n = static_cast<i128>(g1 == 1 ? num_ : num_ / static_cast<int64_t>(g1)) *
                 (g2 == 1 ? od : od / static_cast<int64_t>(g2));
        i128 d = static_cast<i128>(g2 == 1 ? den_ : den_ / static_cast<int64_t>(g2)) *
                 (g1 == 1 ? on : on / static_cast<int64_t>(g1));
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
    BigInt tn_tmp, td_tmp, on_tmp, od_tmp;
    const BigInt& tn = (den_ == -1) ? big_ptr()->num : (tn_tmp = BigInt(num_));
    const BigInt& td = (den_ == -1) ? big_ptr()->den : (td_tmp = BigInt(den_));
    const BigInt& on_raw = (o.den_ == -1) ? o.big_ptr()->num : (on_tmp = BigInt(o.num_));
    const BigInt& od_raw = (o.den_ == -1) ? o.big_ptr()->den : (od_tmp = BigInt(o.den_));
    bool flip = on_raw.is_negative();
    BigInt on_pos = flip ? -on_raw : on_raw;
    BigInt od_signed = flip ? -od_raw : od_raw;
    BigInt g1 = on_pos.is_one() ? BigInt::one() : BigInt::gcd(tn, on_pos);
    BigInt g2 = td.is_one() ? BigInt::one() : BigInt::gcd(od_signed, td);
    BigInt rn = (g1.is_one() ? tn : (tn / g1)) * (g2.is_one() ? od_signed : (od_signed / g2));
    BigInt rd = (g2.is_one() ? td : (td / g2)) * (g1.is_one() ? on_pos : (on_pos / g1));
    return make_big(std::move(rn), std::move(rd));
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
        uint64_t an = static_cast<uint64_t>(num_ < 0 ? -num_ : num_);
        uint64_t ao = static_cast<uint64_t>(o.num_ < 0 ? -o.num_ : o.num_);
        uint64_t gn = gcd_u64(an, ao);
        if (den_ == 1 && o.den_ == 1) {
            return Rational(static_cast<int64_t>(gn), 1, RawTag{});
        }
        uint64_t gd = gcd_u64(static_cast<uint64_t>(den_), static_cast<uint64_t>(o.den_));
        i128 d = static_cast<i128>(den_ / static_cast<int64_t>(gd)) * o.den_;
        if (fits_inline(d)) {
            return value_of(static_cast<int64_t>(gn), static_cast<int64_t>(d));
        }
        return value_of(BigInt(gn), i128_to_bigint(d));
    }
    BigInt tn_tmp, td_tmp, on_tmp, od_tmp;
    const BigInt& tn = (den_ == -1) ? big_ptr()->num : (tn_tmp = BigInt(num_));
    const BigInt& td = (den_ == -1) ? big_ptr()->den : (td_tmp = BigInt(den_));
    const BigInt& on = (o.den_ == -1) ? o.big_ptr()->num : (on_tmp = BigInt(o.num_));
    const BigInt& od = (o.den_ == -1) ? o.big_ptr()->den : (od_tmp = BigInt(o.den_));
    BigInt gd = BigInt::gcd(td, od);
    BigInt d = (td / gd) * od;
    BigInt n = BigInt::gcd(tn, on);
    return make_big(std::move(n), std::move(d));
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
    int s1 = signum();
    int s2 = o.signum();
    if (s1 != s2) return s1 < s2 ? -1 : 1;
    if (s1 == 0) return 0;
    BigInt tn_tmp, td_tmp, on_tmp, od_tmp;
    const BigInt& tn = (den_ == -1) ? big_ptr()->num : (tn_tmp = BigInt(num_));
    const BigInt& td = (den_ == -1) ? big_ptr()->den : (td_tmp = BigInt(den_));
    const BigInt& on = (o.den_ == -1) ? o.big_ptr()->num : (on_tmp = BigInt(o.num_));
    const BigInt& od = (o.den_ == -1) ? o.big_ptr()->den : (od_tmp = BigInt(o.den_));
    if (td == od) return tn.compare(on);
    BigInt lt = tn * od;
    BigInt rt = on * td;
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
    long exp_n = 0;
    long exp_d = 0;
    double dn = mpz_get_d_2exp(&exp_n, p->num.raw());
    double dd = mpz_get_d_2exp(&exp_d, p->den.raw());
    if (dd == 0.0) return std::numeric_limits<double>::quiet_NaN();
    if (dn == 0.0) return 0.0;
    long diff = exp_n - exp_d;
    if (diff > 1025) return (dn > 0.0) ? std::numeric_limits<double>::infinity() : -std::numeric_limits<double>::infinity();
    if (diff < -1075) return 0.0;
    return std::ldexp(dn / dd, static_cast<int>(diff));
}

} // namespace helix
