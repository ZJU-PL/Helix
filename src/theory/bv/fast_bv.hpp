#pragma once

#include "logic/bigint.hpp"

#include <gmp.h>

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <memory>
#include <random>
#include <string>

namespace smtinterpol::bv {

// Zero-heap-allocation inline bit-vector value for width <= 64 (inspired by Bitwuzla's BitVector),
// transparently falling back to GMP BigInt only for width > 64.
class FastBv {
public:
    FastBv() noexcept = default;

    static constexpr uint64_t mask64(uint32_t w) noexcept {
        if (w == 0) return 0ULL;
        if (w >= 64) return ~uint64_t(0);
        return (uint64_t(1) << w) - 1ULL;
    }

    static FastBv from_u64(uint64_t v, uint32_t w) {
        FastBv r;
        r.width_ = w;
        if (w <= 64) {
            r.val_ = v & mask64(w);
        } else {
            r.big_ = std::make_unique<BigInt>(v);
        }
        return r;
    }

    static FastBv from_bigint(const BigInt& v, uint32_t w) {
        FastBv r;
        r.width_ = w;
        if (w <= 64) {
            uint64_t lo = 0;
            if (v.signum() < 0) {
                BigInt m = BigInt::smt_mod(v, BigInt::pow2(w));
                lo = m.to_u64();
            } else {
                // Fast extract of low 64 bits directly from GMP limbs!
                lo = mpz_get_ui(v.raw());
                if (sizeof(unsigned long) < 8) {
                    BigInt m = BigInt::smt_mod(v, BigInt::pow2(w));
                    lo = m.to_u64();
                }
            }
            r.val_ = lo & mask64(w);
        } else {
            r.big_ = std::make_unique<BigInt>(BigInt::smt_mod(v, BigInt::pow2(w)));
        }
        return r;
    }

    static FastBv zero(uint32_t w) { return from_u64(0, w); }
    static FastBv one(uint32_t w) { return from_u64(1, w); }
    static FastBv ones(uint32_t w) {
        if (w <= 64) return from_u64(mask64(w), w);
        FastBv r;
        r.width_ = w;
        r.big_ = std::make_unique<BigInt>(BigInt::pow2(w) - BigInt(1));
        return r;
    }
    static FastBv min_signed(uint32_t w) {
        if (w == 0) return zero(0);
        if (w <= 64) return from_u64(uint64_t(1) << (w - 1), w);
        FastBv r;
        r.width_ = w;
        r.big_ = std::make_unique<BigInt>(BigInt::pow2(w - 1));
        return r;
    }
    static FastBv max_signed(uint32_t w) {
        if (w == 0) return zero(0);
        if (w <= 64) return from_u64((uint64_t(1) << (w - 1)) - 1ULL, w);
        FastBv r;
        r.width_ = w;
        r.big_ = std::make_unique<BigInt>(BigInt::pow2(w - 1) - BigInt(1));
        return r;
    }
    static FastBv random(std::mt19937_64& rng, uint32_t w) {
        if (w <= 64) return from_u64(rng(), w);
        BigInt res(0);
        uint32_t rem = w;
        while (rem > 0) {
            uint32_t ch = std::min<uint32_t>(rem, 64);
            uint64_t v = rng() & mask64(ch);
            res = res * BigInt::pow2(ch) + BigInt(v);
            rem -= ch;
        }
        return from_bigint(res, w);
    }

    FastBv(const FastBv& o) : width_(o.width_), val_(o.val_) {
        if (o.big_) big_ = std::make_unique<BigInt>(*o.big_);
    }
    FastBv& operator=(const FastBv& o) {
        if (this == &o) return *this;
        width_ = o.width_;
        val_ = o.val_;
        if (o.big_) big_ = std::make_unique<BigInt>(*o.big_);
        else big_.reset();
        return *this;
    }
    FastBv(FastBv&&) noexcept = default;
    FastBv& operator=(FastBv&&) noexcept = default;

    uint32_t width() const noexcept { return width_; }
    bool is_small() const noexcept { return width_ <= 64; }
    uint64_t u64() const noexcept { return val_; }

    void set_bit(uint32_t i) {
        if (width_ <= 64) {
            if (i < width_) val_ |= (uint64_t(1) << i);
        } else {
            mpz_setbit(big_->raw(), i);
        }
    }

    bool is_zero() const noexcept {
        return is_small() ? (val_ == 0) : big_->is_zero();
    }
    bool is_odd() const noexcept {
        return is_small() ? ((val_ & 1ULL) != 0) : (mpz_odd_p(big_->raw()) != 0);
    }
    bool msb() const noexcept {
        if (width_ == 0) return false;
        return is_small() ? (((val_ >> (width_ - 1)) & 1ULL) != 0)
                          : (mpz_tstbit(big_->raw(), width_ - 1) != 0);
    }
    bool is_all1() const noexcept {
        if (is_small()) return val_ == mask64(width_);
        return *big_ == (BigInt::pow2(width_) - BigInt(1));
    }

    BigInt to_bigint() const {
        if (is_small()) return BigInt(val_);
        return *big_;
    }

    size_t hash() const noexcept {
        uint64_t h = width_ * 0x9e3779b97f4a7c15ULL;
        if (is_small()) {
            h ^= val_;
        } else {
            size_t n = mpz_size(big_->raw());
            h ^= n * 0xbf58476d1ce4e5b9ULL;
            if (n > 0) h ^= static_cast<uint64_t>(mpz_getlimbn(big_->raw(), 0));
            if (n > 1) h ^= static_cast<uint64_t>(mpz_getlimbn(big_->raw(), 1)) * 0x94d049bb133111ebULL;
            if (n > 2) h ^= static_cast<uint64_t>(mpz_getlimbn(big_->raw(), static_cast<mp_size_t>(n - 1))) * 0xd6e8feb86659fd93ULL;
        }
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27;
        h *= 0x94d049bb133111ebULL;
        h ^= h >> 31;
        return static_cast<size_t>(h);
    }

    bool operator==(const FastBv& o) const noexcept {
        if (width_ != o.width_) return false;
        if (is_small()) return val_ == o.val_;
        return *big_ == *o.big_;
    }
    bool operator!=(const FastBv& o) const noexcept { return !(*this == o); }

    bool ult(const FastBv& o) const noexcept {
        if (is_small()) return val_ < o.val_;
        return *big_ < *o.big_;
    }
    bool ule(const FastBv& o) const noexcept {
        if (is_small()) return val_ <= o.val_;
        return *big_ <= *o.big_;
    }
    bool slt(const FastBv& o) const noexcept {
        bool sa = msb(), sb = o.msb();
        if (sa != sb) return sa;
        return ult(o);
    }
    bool sle(const FastBv& o) const noexcept { return (*this == o) || slt(o); }

    FastBv flip_bit(uint32_t bit) const {
        if (width_ == 0) return *this;
        bit %= width_;
        if (is_small()) return from_u64(val_ ^ (uint64_t(1) << bit), width_);
        return from_bigint(*big_ ^ BigInt::pow2(bit), width_);
    }

    FastBv bv_not() const {
        if (is_small()) return from_u64((~val_) & mask64(width_), width_);
        return from_bigint((BigInt::pow2(width_) - BigInt(1)) - *big_, width_);
    }
    FastBv bv_neg() const {
        if (is_small()) return from_u64((uint64_t(0) - val_) & mask64(width_), width_);
        return from_bigint(BigInt::pow2(width_) - *big_, width_);
    }
    FastBv bv_and(const FastBv& o) const {
        if (is_small()) return from_u64(val_ & o.val_, width_);
        return from_bigint(*big_ & *o.big_, width_);
    }
    FastBv bv_or(const FastBv& o) const {
        if (is_small()) return from_u64(val_ | o.val_, width_);
        return from_bigint(*big_ | *o.big_, width_);
    }
    FastBv bv_xor(const FastBv& o) const {
        if (is_small()) return from_u64(val_ ^ o.val_, width_);
        return from_bigint(*big_ ^ *o.big_, width_);
    }
    FastBv bv_add(const FastBv& o) const {
        if (is_small()) return from_u64((val_ + o.val_) & mask64(width_), width_);
        return from_bigint(*big_ + *o.big_, width_);
    }
    FastBv bv_sub(const FastBv& o) const {
        if (is_small()) return from_u64((val_ - o.val_) & mask64(width_), width_);
        return from_bigint(*big_ - *o.big_, width_);
    }
    FastBv bv_mul(const FastBv& o) const {
        if (is_small()) return from_u64((val_ * o.val_) & mask64(width_), width_);
        return from_bigint(*big_ * *o.big_, width_);
    }
    bool try_modinv(FastBv& out) const {
        if (!is_odd()) return false;
        if (is_small()) {
            uint64_t inv = 1;
            for (int i = 0; i < 6; ++i) inv *= (uint64_t(2) - val_ * inv);
            out = from_u64(inv & mask64(width_), width_);
            return true;
        }
        BigInt inv;
        BigInt mod = BigInt::pow2(width_);
        if (!mpz_invert(inv.raw(), big_->raw(), mod.raw())) return false;
        out = from_bigint(inv, width_);
        return true;
    }
    FastBv bv_udiv(const FastBv& o) const {
        if (is_small()) return from_u64(o.val_ == 0 ? mask64(width_) : (val_ / o.val_), width_);
        return o.is_zero() ? ones(width_) : from_bigint(BigInt::smt_div(*big_, *o.big_), width_);
    }
    FastBv bv_urem(const FastBv& o) const {
        if (is_small()) return from_u64(o.val_ == 0 ? val_ : (val_ % o.val_), width_);
        return o.is_zero() ? *this : from_bigint(BigInt::smt_mod(*big_, *o.big_), width_);
    }
    FastBv bv_sdiv(const FastBv& o) const {
        bool sa = msb(), sb = o.msb();
        FastBv aa = sa ? bv_neg() : *this;
        FastBv ab = sb ? o.bv_neg() : o;
        FastBv u = aa.bv_udiv(ab);
        return (sa == sb) ? u : u.bv_neg();
    }
    FastBv bv_srem(const FastBv& o) const {
        bool sa = msb(), sb = o.msb();
        FastBv aa = sa ? bv_neg() : *this;
        FastBv ab = sb ? o.bv_neg() : o;
        FastBv u = aa.bv_urem(ab);
        return sa ? u.bv_neg() : u;
    }
    FastBv bv_smod(const FastBv& o) const {
        bool sa = msb(), sb = o.msb();
        FastBv aa = sa ? bv_neg() : *this;
        FastBv ab = sb ? o.bv_neg() : o;
        FastBv u = aa.bv_urem(ab);
        if (u.is_zero()) return zero(width_);
        if (!sa && !sb) return u;
        if (sa && !sb) return u.bv_neg().bv_add(o);
        if (!sa && sb) return u.bv_add(o);
        return u.bv_neg();
    }
    FastBv bv_shl(const FastBv& o) const {
        if (is_small()) {
            if (o.val_ >= width_) return zero(width_);
            return from_u64((val_ << o.val_) & mask64(width_), width_);
        }
        if (*o.big_ >= BigInt(width_)) return zero(width_);
        uint32_t sh = static_cast<uint32_t>(o.big_->to_u64());
        return from_bigint(*big_ * BigInt::pow2(sh), width_);
    }
    FastBv bv_lshr(const FastBv& o) const {
        if (is_small()) {
            if (o.val_ >= width_) return zero(width_);
            return from_u64(val_ >> o.val_, width_);
        }
        if (*o.big_ >= BigInt(width_)) return zero(width_);
        uint32_t sh = static_cast<uint32_t>(o.big_->to_u64());
        return from_bigint(BigInt::smt_div(*big_, BigInt::pow2(sh)), width_);
    }
    FastBv bv_ashr(const FastBv& o) const {
        bool neg = msb();
        if (is_small()) {
            if (o.val_ >= width_) return neg ? ones(width_) : zero(width_);
            if (o.val_ == 0) return *this;
            uint64_t q = val_ >> o.val_;
            if (neg) {
                uint64_t fill = mask64(width_) & ~mask64(width_ - static_cast<uint32_t>(o.val_));
                q |= fill;
            }
            return from_u64(q, width_);
        }
        if (*o.big_ >= BigInt(width_)) return neg ? ones(width_) : zero(width_);
        uint32_t sh = static_cast<uint32_t>(o.big_->to_u64());
        if (sh == 0) return *this;
        BigInt mod = BigInt::pow2(width_);
        BigInt q = BigInt::smt_div(*big_, BigInt::pow2(sh));
        return from_bigint(neg ? (mod - BigInt::pow2(width_ - sh) + q) : q, width_);
    }
    static FastBv bv_concat(const FastBv& hi, const FastBv& lo) {
        uint32_t rw = hi.width_ + lo.width_;
        if (rw <= 64) {
            return from_u64((hi.val_ << lo.width_) | lo.val_, rw);
        }
        return from_bigint(hi.to_bigint() * BigInt::pow2(lo.width_) + lo.to_bigint(), rw);
    }
    FastBv bv_extract(uint32_t hi, uint32_t lo) const {
        uint32_t rw = hi - lo + 1;
        if (is_small()) {
            return from_u64((val_ >> lo) & mask64(rw), rw);
        }
        return from_bigint(BigInt::smt_div(*big_, BigInt::pow2(lo)), rw);
    }
    FastBv bv_zext(uint32_t n) const {
        uint32_t rw = width_ + n;
        if (rw <= 64) return from_u64(val_, rw);
        return from_bigint(to_bigint(), rw);
    }
    FastBv bv_sext(uint32_t n) const {
        uint32_t rw = width_ + n;
        bool neg = msb();
        if (rw <= 64) {
            uint64_t v = val_;
            if (neg && n > 0) v |= (mask64(rw) & ~mask64(width_));
            return from_u64(v, rw);
        }
        BigInt b = to_bigint();
        if (neg) b = b - BigInt::pow2(width_);
        return from_bigint(b, rw);
    }
    FastBv bv_repeat(uint32_t k) const {
        uint32_t rw = width_ * k;
        if (rw <= 64) {
            uint64_t r = val_;
            for (uint32_t i = 1; i < k; ++i) r = (r << width_) | val_;
            return from_u64(r, rw);
        }
        BigInt shift = BigInt::pow2(width_);
        BigInt inner = to_bigint(), r = inner;
        for (uint32_t i = 1; i < k; ++i) r = r * shift + inner;
        return from_bigint(r, rw);
    }
    FastBv bv_rol(uint32_t n) const {
        if (width_ == 0) return *this;
        uint32_t k = n % width_;
        if (k == 0) return *this;
        if (is_small()) return from_u64(((val_ << k) | (val_ >> (width_ - k))) & mask64(width_), width_);
        BigInt b = *big_;
        return from_bigint(BigInt::smt_mod(b * BigInt::pow2(k), BigInt::pow2(width_)) +
                           BigInt::smt_div(b, BigInt::pow2(width_ - k)), width_);
    }
    FastBv bv_ror(uint32_t n) const {
        if (width_ == 0) return *this;
        uint32_t k = n % width_;
        return bv_rol((width_ - k) % width_);
    }
    bool bv_nego() const { return *this == min_signed(width_); }
    bool bv_uaddo(const FastBv& o) const {
        if (is_small()) {
            __uint128_t s = static_cast<__uint128_t>(val_) + static_cast<__uint128_t>(o.val_);
            return s > static_cast<__uint128_t>(mask64(width_));
        }
        return (*big_ + *o.big_) >= BigInt::pow2(width_);
    }
    bool bv_saddo(const FastBv& o) const {
        FastBv s = bv_add(o);
        return (msb() == o.msb()) && (msb() != s.msb());
    }
    bool bv_usubo(const FastBv& o) const { return ult(o); }
    bool bv_ssubo(const FastBv& o) const {
        FastBv s = bv_sub(o);
        return (msb() != o.msb()) && (msb() != s.msb());
    }
    bool bv_umulo(const FastBv& o) const {
        if (is_small()) {
            __uint128_t p = static_cast<__uint128_t>(val_) * static_cast<__uint128_t>(o.val_);
            return p > static_cast<__uint128_t>(mask64(width_));
        }
        return (*big_ * *o.big_) >= BigInt::pow2(width_);
    }
    bool bv_smulo(const FastBv& o) const {
        if (is_small()) {
            __int128_t sa = msb() ? static_cast<__int128_t>(static_cast<__uint128_t>(val_) - (static_cast<__uint128_t>(1) << width_)) : static_cast<__int128_t>(val_);
            __int128_t sb = o.msb() ? static_cast<__int128_t>(static_cast<__uint128_t>(o.val_) - (static_cast<__uint128_t>(1) << width_)) : static_cast<__int128_t>(o.val_);
            __int128_t p = sa * sb;
            __int128_t mx = static_cast<__int128_t>((static_cast<__uint128_t>(1) << (width_ - 1)) - 1);
            __int128_t mn = -static_cast<__int128_t>(static_cast<__uint128_t>(1) << (width_ - 1));
            return p > mx || p < mn;
        }
        BigInt mod = BigInt::pow2(width_);
        BigInt half = BigInt::pow2(width_ - 1);
        BigInt sa = msb() ? (*big_ - mod) : *big_;
        BigInt sb = o.msb() ? (*o.big_ - mod) : *o.big_;
        BigInt p = sa * sb;
        return p >= half || p < -half;
    }
    bool bv_sdivo(const FastBv& o) const {
        return bv_nego() && o.is_all1();
    }

private:
    uint32_t width_ = 0;
    uint64_t val_ = 0;
    std::unique_ptr<BigInt> big_;
};

} // namespace smtinterpol::bv
