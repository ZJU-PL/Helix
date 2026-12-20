#include "logic/bigint.hpp"
#include "logic/exceptions.hpp"
#include "util/hash_utils.hpp"

#include <cstdlib>
#include <limits>
#include <stdexcept>

namespace helix {

BigInt::BigInt(int64_t v) {
    if constexpr (sizeof(long) >= sizeof(int64_t)) {
        mpz_init_set_si(val_, static_cast<long>(v));
    } else {
        mpz_init(val_);
        if (v >= 0) {
            uint64_t u = static_cast<uint64_t>(v);
            mpz_import(val_, 1, -1, sizeof(uint64_t), 0, 0, &u);
        } else {
            uint64_t u = 0ULL - static_cast<uint64_t>(v);
            mpz_import(val_, 1, -1, sizeof(uint64_t), 0, 0, &u);
            mpz_neg(val_, val_);
        }
    }
}

BigInt::BigInt(uint64_t v) {
    if constexpr (sizeof(unsigned long) >= sizeof(uint64_t)) {
        mpz_init_set_ui(val_, static_cast<unsigned long>(v));
    } else {
        mpz_init(val_);
        if (v != 0) {
            mpz_import(val_, 1, -1, sizeof(uint64_t), 0, 0, &v);
        }
    }
}

BigInt::BigInt(const std::string& s, int base) {
    if (mpz_init_set_str(val_, s.c_str(), base) != 0) {
        mpz_clear(val_);
        throw SMTLIBException("Invalid integer literal: " + s);
    }
}

BigInt::BigInt(std::string_view sv, int base) : BigInt(std::string(sv), base) {}

bool BigInt::fits_i64() const noexcept {
    int s = mpz_sgn(val_);
    if (s == 0) return true;
    if constexpr (sizeof(mp_limb_t) == sizeof(uint64_t)) {
        if (mpz_size(val_) > 1) return false;
        uint64_t u = static_cast<uint64_t>(mpz_getlimbn(val_, 0));
        return s > 0 ? (u < (1ULL << 63)) : (u <= (1ULL << 63));
    } else {
        size_t bits = mpz_sizeinbase(val_, 2);
        if (bits > 64) return false;
        if (bits < 64) return true;
        if (s > 0) return false; // 2^63 doesn't fit in int64_t
        // Negative: check == -2^63
        uint64_t u = 0;
        mpz_export(&u, nullptr, -1, sizeof(uint64_t), 0, 0, val_);
        return u == (1ULL << 63);
    }
}

bool BigInt::fits_i64_abs_safe() const noexcept {
    if (mpz_sgn(val_) == 0) return true;
    if constexpr (sizeof(mp_limb_t) == sizeof(uint64_t)) {
        if (mpz_size(val_) > 1) return false;
        return static_cast<uint64_t>(mpz_getlimbn(val_, 0)) < (1ULL << 63);
    } else {
        return mpz_sizeinbase(val_, 2) <= 63;
    }
}

int64_t BigInt::to_i64() const noexcept {
    int s = mpz_sgn(val_);
    if (s == 0) return 0;
    if constexpr (sizeof(mp_limb_t) == sizeof(uint64_t)) {
        uint64_t u = static_cast<uint64_t>(mpz_getlimbn(val_, 0));
        return s < 0 ? static_cast<int64_t>(0ULL - u) : static_cast<int64_t>(u);
    } else {
        uint64_t u = 0;
        mpz_export(&u, nullptr, -1, sizeof(uint64_t), 0, 0, val_);
        return s < 0 ? static_cast<int64_t>(0ULL - u) : static_cast<int64_t>(u);
    }
}

bool BigInt::fits_u64() const noexcept {
    if (mpz_sgn(val_) < 0) return false;
    if (mpz_sgn(val_) == 0) return true;
    if constexpr (sizeof(mp_limb_t) == sizeof(uint64_t)) {
        return mpz_size(val_) <= 1;
    } else {
        return mpz_sizeinbase(val_, 2) <= 64;
    }
}

uint64_t BigInt::to_u64() const noexcept {
    if (mpz_sgn(val_) == 0) return 0;
    if constexpr (sizeof(mp_limb_t) == sizeof(uint64_t)) {
        return static_cast<uint64_t>(mpz_getlimbn(val_, 0));
    } else {
        uint64_t u = 0;
        mpz_export(&u, nullptr, -1, sizeof(uint64_t), 0, 0, val_);
        return u;
    }
}

size_t BigInt::bit_length() const noexcept {
    if (mpz_sgn(val_) == 0) return 0;
    return mpz_sizeinbase(val_, 2);
}

BigInt BigInt::smt_div(const BigInt& a, const BigInt& b) {
    if (b.is_zero()) throw SMTLIBException("Division by zero");
    BigInt r;
    if (b.signum() > 0) {
        mpz_fdiv_q(r.val_, a.val_, b.val_);
    } else {
        mpz_cdiv_q(r.val_, a.val_, b.val_);
    }
    return r;
}

BigInt BigInt::smt_mod(const BigInt& a, const BigInt& b) {
    if (b.is_zero()) throw SMTLIBException("Modulo by zero");
    BigInt r;
    mpz_mod(r.val_, a.val_, b.val_);
    return r;
}

BigInt BigInt::floor_div(const BigInt& a, const BigInt& b) {
    BigInt r;
    mpz_fdiv_q(r.val_, a.val_, b.val_);
    return r;
}

BigInt BigInt::ceil_div(const BigInt& a, const BigInt& b) {
    BigInt r;
    mpz_cdiv_q(r.val_, a.val_, b.val_);
    return r;
}

BigInt BigInt::gcd(const BigInt& a, const BigInt& b) {
    BigInt r;
    mpz_gcd(r.val_, a.val_, b.val_);
    return r;
}

BigInt BigInt::lcm(const BigInt& a, const BigInt& b) {
    BigInt r;
    mpz_lcm(r.val_, a.val_, b.val_);
    return r;
}

BigInt BigInt::pow2(uint64_t exp) {
    BigInt r;
    mpz_ui_pow_ui(r.val_, 2, static_cast<unsigned long>(exp));
    return r;
}

BigInt BigInt::pow(const BigInt& base, uint64_t exp) {
    BigInt r;
    mpz_pow_ui(r.val_, base.val_, static_cast<unsigned long>(exp));
    return r;
}

std::string BigInt::to_string(int base) const {
    char* buf = mpz_get_str(nullptr, base, val_);
    std::string res(buf);
    void (*freefunc)(void*, size_t);
    mp_get_memory_functions(nullptr, nullptr, &freefunc);
    freefunc(buf, res.size() + 1);
    return res;
}

uint32_t BigInt::hash_code() const noexcept {
    int s = mpz_sgn(val_);
    if (s == 0) return 0;
    size_t limbs = mpz_size(val_);
    uint32_t h = (s < 0) ? 0x85ebca6bu : 0xc2b2ae35u;
    for (size_t i = 0; i < limbs; ++i) {
        uint64_t limb = static_cast<uint64_t>(mpz_getlimbn(val_, static_cast<mp_size_t>(i)));
        h = hash_utils::combine(h, static_cast<uint32_t>(limb));
        h = hash_utils::combine(h, static_cast<uint32_t>(limb >> 32));
    }
    return h;
}

const BigInt& BigInt::zero() {
    static const BigInt z(static_cast<int64_t>(0));
    return z;
}

const BigInt& BigInt::one() {
    static const BigInt o(static_cast<int64_t>(1));
    return o;
}

const BigInt& BigInt::mone() {
    static const BigInt m(static_cast<int64_t>(-1));
    return m;
}

} // namespace helix
