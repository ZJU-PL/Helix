#include "theory/bv/bitblaster.hpp"

#include <algorithm>
#include <cassert>

namespace helix::bv {

Bits BitBlaster::bv_const(const BigInt& val, uint32_t width) const {
    Bits res(width, AIG_FALSE);
    if (width <= 64 && val.signum() >= 0 && mpz_fits_ulong_p(val.raw())) {
        uint64_t u = static_cast<uint64_t>(mpz_get_ui(val.raw()));
        for (uint32_t i = 0; i < width && u != 0; ++i, u >>= 1) {
            if (u & 1ULL) res[i] = AIG_TRUE;
        }
        return res;
    }
    BigInt u = val;
    if (u.signum() < 0) {
        u = u + BigInt::pow2(width);
    }
    for (uint32_t i = 0; i < width; ++i) {
        if (mpz_tstbit(u.raw(), i)) res[i] = AIG_TRUE;
    }
    return res;
}

Bits BitBlaster::bv_var(uint32_t width) {
    Bits res;
    res.reserve(width);
    for (uint32_t i = 0; i < width; ++i) res.push_back(mgr_.mk_var());
    return res;
}

BigInt BitBlaster::eval_bits(const Bits& bits, const AigCnfEncoder& enc) const {
    BigInt val(0);
    for (uint32_t i = 0; i < bits.size(); ++i) {
        if (enc.value(bits[i])) {
            mpz_setbit(val.raw(), i);
        }
    }
    return val;
}

FastBv BitBlaster::eval_fast_bv(const Bits& bits, const AigCnfEncoder& enc) const {
    uint32_t w = static_cast<uint32_t>(bits.size());
    if (w <= 64) {
        uint64_t val = 0;
        for (uint32_t i = 0; i < w; ++i) {
            if (enc.value(bits[i])) val |= (uint64_t(1) << i);
        }
        return FastBv::from_u64(val, w);
    }
    return FastBv::from_bigint(eval_bits(bits, enc), w);
}

Bits BitBlaster::bv_not(const Bits& a) {
    Bits res;
    res.reserve(a.size());
    for (AigLit x : a) res.push_back(mgr_.mk_not(x));
    return res;
}

Bits BitBlaster::bv_and(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    Bits res;
    res.reserve(a.size());
    for (size_t i = 0; i < a.size(); ++i) res.push_back(mgr_.mk_and(a[i], b[i]));
    return res;
}

Bits BitBlaster::bv_or(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    Bits res;
    res.reserve(a.size());
    for (size_t i = 0; i < a.size(); ++i) res.push_back(mgr_.mk_or(a[i], b[i]));
    return res;
}

Bits BitBlaster::bv_xor(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    Bits res;
    res.reserve(a.size());
    for (size_t i = 0; i < a.size(); ++i) res.push_back(mgr_.mk_xor(a[i], b[i]));
    return res;
}

Bits BitBlaster::bv_nand(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    Bits res;
    res.reserve(a.size());
    for (size_t i = 0; i < a.size(); ++i) res.push_back(mgr_.mk_not(mgr_.mk_and(a[i], b[i])));
    return res;
}

Bits BitBlaster::bv_nor(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    Bits res;
    res.reserve(a.size());
    for (size_t i = 0; i < a.size(); ++i) res.push_back(mgr_.mk_not(mgr_.mk_or(a[i], b[i])));
    return res;
}

Bits BitBlaster::bv_xnor(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    Bits res;
    res.reserve(a.size());
    for (size_t i = 0; i < a.size(); ++i) res.push_back(mgr_.mk_iff(a[i], b[i]));
    return res;
}

Bits BitBlaster::bv_comp(const Bits& a, const Bits& b) {
    return {bv_eq(a, b)};
}

AigLit BitBlaster::full_adder_sum(AigLit a, AigLit b, AigLit cin) {
    return mgr_.mk_xor(mgr_.mk_xor(a, b), cin);
}

AigLit BitBlaster::full_adder_carry(AigLit a, AigLit b, AigLit cin) {
    // Majority(a, b, cin) = (a & b) | (cin & (a | b))
    //                     = ~(~(a & b) & ~(cin & ~(~a & ~b)))
    // Shares (a & b) and (~a & ~b) with mk_xor(a, b) and matches AigCnfEncoder::match_maj!
    return mgr_.mk_or(mgr_.mk_and(a, b), mgr_.mk_and(cin, mgr_.mk_or(a, b)));
}

Bits BitBlaster::bv_add(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    AigLit carry = AIG_FALSE;
    for (size_t i = 0; i < w; ++i) {
        AigLit x = mgr_.mk_xor(a[i], b[i]);
        AigLit s = mgr_.mk_xor(x, carry);
        if (i + 1 < w) carry = full_adder_carry(a[i], b[i], carry);
        res[i] = s;
    }
    return res;
}

Bits BitBlaster::bv_neg(const Bits& a) {
    // Two's complement: (~a) + 1
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    AigLit carry = AIG_TRUE;
    for (size_t i = 0; i < w; ++i) {
        AigLit na = mgr_.mk_not(a[i]);
        res[i] = mgr_.mk_xor(na, carry);
        if (i + 1 < w) carry = mgr_.mk_and(na, carry);
    }
    return res;
}

Bits BitBlaster::bv_sub(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    size_t w = a.size();
    Bits res(w, AIG_FALSE);
    AigLit carry = AIG_TRUE;
    for (size_t i = 0; i < w; ++i) {
        AigLit nb = mgr_.mk_not(b[i]);
        AigLit x = mgr_.mk_xor(a[i], nb);
        res[i] = mgr_.mk_xor(x, carry);
        if (i + 1 < w) carry = full_adder_carry(a[i], nb, carry);
    }
    return res;
}

Bits BitBlaster::bv_mul(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    size_t w = a.size();
    if (w == 0) return {};
    // Canonicalize operand order so bvmul(x, y) and bvmul(y, x) share identical AIG nodes!
    // Put the operand with more constant-zero bits on the outer loop to skip whole rows.
    const Bits* pa = &a;
    const Bits* pb = &b;
    size_t za = static_cast<size_t>(std::count(a.begin(), a.end(), AIG_FALSE));
    size_t zb = static_cast<size_t>(std::count(b.begin(), b.end(), AIG_FALSE));
    if (za > zb || (za == zb && a > b)) std::swap(pa, pb);
    const Bits& lhs = *pa;
    const Bits& rhs = *pb;
    Bits res(w, AIG_FALSE);
    for (size_t i = 0; i < w; ++i) {
        if (rhs[i] == AIG_FALSE) continue;
        // Shift lhs left by i (only lower w - i bits contribute to mod 2^w)
        AigLit carry = AIG_FALSE;
        for (size_t j = 0; j + i < w; ++j) {
            AigLit pp = mgr_.mk_and(lhs[j], rhs[i]);
            if (pp == AIG_FALSE && carry == AIG_FALSE) continue;
            AigLit x = mgr_.mk_xor(res[i + j], pp);
            AigLit s = mgr_.mk_xor(x, carry);
            if (i + j + 1 < w) carry = full_adder_carry(res[i + j], pp, carry);
            res[i + j] = s;
        }
    }
    return res;
}

Bits BitBlaster::bv_mul_square(const Bits& a) {
    // Exploit a^2 = sum_{2i<w} 2^{2i} a_i + sum_{i<j, i+j+1<w} 2^{i+j+1} (a_i & a_j) mod 2^w.
    size_t w = a.size();
    if (w == 0) return {};
    Bits res(w, AIG_FALSE);
    for (size_t i = 0; 2 * i < w; ++i) {
        res[2 * i] = a[i];
    }
    for (size_t i = 0; i < w; ++i) {
        if (a[i] == AIG_FALSE) continue;
        AigLit carry = AIG_FALSE;
        for (size_t j = i + 1; i + j + 1 < w; ++j) {
            size_t pos = i + j + 1;
            AigLit pp = mgr_.mk_and(a[i], a[j]);
            if (pp == AIG_FALSE && carry == AIG_FALSE) continue;
            AigLit x = mgr_.mk_xor(res[pos], pp);
            AigLit s = mgr_.mk_xor(x, carry);
            if (pos + 1 < w) carry = full_adder_carry(res[pos], pp, carry);
            res[pos] = s;
        }
    }
    return res;
}

AigLit BitBlaster::bv_eq(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    // Pass 1 (zero AIG allocations): short-circuit if any bit pair is complementary.
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] == mgr_.mk_not(b[i])) return AIG_FALSE;
    }
    AigLit eq = AIG_TRUE;
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] == b[i]) continue;
        eq = mgr_.mk_and(eq, mgr_.mk_iff(a[i], b[i]));
        if (eq == AIG_FALSE) return AIG_FALSE;
    }
    return eq;
}

AigLit BitBlaster::bv_ult_prefix(const Bits& a, const Bits& b, size_t n) {
    assert(n <= a.size() && n <= b.size());
    // MSB-cut: if a[k] == ~b[k], bits [0..k-1] cannot affect the comparison and borrow
    // leaving bit k is simply b[k] (1 when a[k]=0,b[k]=1; 0 when a[k]=1,b[k]=0).
    size_t start = 0;
    AigLit borrow = AIG_FALSE;
    for (size_t i = n; i > 0; --i) {
        if (a[i - 1] == mgr_.mk_not(b[i - 1])) {
            borrow = b[i - 1];
            start = i;
            break;
        }
    }
    // Unsigned a < b ripple borrow: borrow_next = majority(~a[i], b[i], borrow).
    // Compiles to a single propagation-complete majority gate per bit (half the SAT vars of xor+ite!).
    for (size_t i = start; i < n; ++i) {
        if (a[i] == b[i]) continue;
        if (b[i] == AIG_FALSE) {
            borrow = mgr_.mk_and(mgr_.mk_not(a[i]), borrow);
        } else if (b[i] == AIG_TRUE) {
            borrow = mgr_.mk_or(mgr_.mk_not(a[i]), borrow);
        } else if (a[i] == AIG_FALSE) {
            borrow = mgr_.mk_or(b[i], borrow);
        } else if (a[i] == AIG_TRUE) {
            borrow = mgr_.mk_and(b[i], borrow);
        } else {
            borrow = full_adder_carry(mgr_.mk_not(a[i]), b[i], borrow);
        }
    }
    return borrow;
}

AigLit BitBlaster::bv_ult(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    return bv_ult_prefix(a, b, a.size());
}

AigLit BitBlaster::bv_ule(const Bits& a, const Bits& b) {
    return mgr_.mk_not(bv_ult(b, a));
}

AigLit BitBlaster::bv_slt(const Bits& a, const Bits& b) {
    assert(a.size() == b.size() && !a.empty());
    size_t msb = a.size() - 1;
    AigLit sa = a[msb], sb = b[msb];
    // Signed a < b: if signs differ, result is sa (a<0 <= b); if signs match, unsigned < on low msb bits.
    if (sa == mgr_.mk_not(sb)) return sa;
    if (sa == sb) return bv_ult_prefix(a, b, msb);
    AigLit lo_lt = bv_ult_prefix(a, b, msb);
    // Single maj3 gate: maj3(sa, ~sb, lo_lt) == (sa & ~sb) | ((sa == sb) & lo_lt).
    if (sa == AIG_FALSE) return mgr_.mk_and(mgr_.mk_not(sb), lo_lt);
    if (sa == AIG_TRUE) return mgr_.mk_or(mgr_.mk_not(sb), lo_lt);
    if (sb == AIG_FALSE) return mgr_.mk_or(sa, lo_lt);
    if (sb == AIG_TRUE) return mgr_.mk_and(sa, lo_lt);
    return full_adder_carry(sa, mgr_.mk_not(sb), lo_lt);
}

AigLit BitBlaster::bv_sle(const Bits& a, const Bits& b) {
    return mgr_.mk_not(bv_slt(b, a));
}

Bits BitBlaster::bv_shl(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    size_t w = a.size();
    if (w <= 1) {
        if (w == 0) return {};
        return {mgr_.mk_and(a[0], mgr_.mk_not(b[0]))};
    }
    size_t logw = 0;
    while ((size_t{1} << logw) < w) ++logw;
    // Sum constant-1 control bits first: if fixed_part >= w, shift unconditionally overflows to 0.
    size_t fixed_part = 0;
    for (size_t s = 0; s < logw; ++s) {
        if (b[s] == AIG_TRUE) {
            fixed_part += (size_t{1} << s);
            if (fixed_part >= w) return Bits(w, AIG_FALSE);
        }
    }
    // Check overflow: any shift bit at index >= log2_ceil(w) sets result to 0.
    AigLit overflow = AIG_FALSE;
    for (size_t i = logw; i < w; ++i) {
        overflow = mgr_.mk_or(overflow, b[i]);
        if (overflow == AIG_TRUE) return Bits(w, AIG_FALSE);
    }
    // Pre-shift by constant fixed_part in O(w) with zero AIG gates.
    Bits cur(w, AIG_FALSE);
    for (size_t i = fixed_part; i < w; ++i) cur[i] = a[i - fixed_part];
    // O(w log w) barrel shifter stages over remaining non-constant control bits.
    for (size_t s = 0; s < logw; ++s) {
        AigLit bit = b[s];
        if (bit == AIG_FALSE || bit == AIG_TRUE) continue;
        size_t shift = size_t{1} << s;
        Bits next(w, AIG_FALSE);
        for (size_t i = 0; i < w; ++i) {
            AigLit shifted = (i >= shift) ? cur[i - shift] : AIG_FALSE;
            next[i] = mgr_.mk_ite(bit, shifted, cur[i]);
        }
        cur = std::move(next);
    }
    if (overflow != AIG_FALSE) {
        AigLit not_ov = mgr_.mk_not(overflow);
        for (size_t i = 0; i < w; ++i) cur[i] = mgr_.mk_and(cur[i], not_ov);
    }
    return cur;
}

Bits BitBlaster::bv_shift_right_impl(const Bits& a, const Bits& b, AigLit fill_bit) {
    assert(a.size() == b.size());
    size_t w = a.size();
    if (w <= 1) {
        if (w == 0) return {};
        return {mgr_.mk_ite(b[0], fill_bit, a[0])};
    }
    size_t logw = 0;
    while ((size_t{1} << logw) < w) ++logw;
    size_t fixed_part = 0;
    for (size_t s = 0; s < logw; ++s) {
        if (b[s] == AIG_TRUE) {
            fixed_part += (size_t{1} << s);
            if (fixed_part >= w) return Bits(w, fill_bit);
        }
    }
    AigLit overflow = AIG_FALSE;
    for (size_t i = logw; i < w; ++i) {
        overflow = mgr_.mk_or(overflow, b[i]);
        if (overflow == AIG_TRUE) return Bits(w, fill_bit);
    }
    Bits cur(w, fill_bit);
    for (size_t i = 0; i + fixed_part < w; ++i) cur[i] = a[i + fixed_part];
    for (size_t s = 0; s < logw; ++s) {
        AigLit bit = b[s];
        if (bit == AIG_FALSE || bit == AIG_TRUE) continue;
        size_t shift = size_t{1} << s;
        Bits next(w, fill_bit);
        for (size_t i = 0; i < w; ++i) {
            AigLit shifted = (i + shift < w) ? cur[i + shift] : fill_bit;
            next[i] = mgr_.mk_ite(bit, shifted, cur[i]);
        }
        cur = std::move(next);
    }
    if (overflow != AIG_FALSE) {
        for (size_t i = 0; i < w; ++i) cur[i] = mgr_.mk_ite(overflow, fill_bit, cur[i]);
    }
    return cur;
}

Bits BitBlaster::bv_lshr(const Bits& a, const Bits& b) {
    return bv_shift_right_impl(a, b, AIG_FALSE);
}

Bits BitBlaster::bv_ashr(const Bits& a, const Bits& b) {
    assert(!a.empty());
    return bv_shift_right_impl(a, b, a.back());
}

void BitBlaster::bv_udiv_urem(const Bits& a, const Bits& b, Bits& q, Bits& r) {
    assert(a.size() == b.size());
    size_t w = a.size();
    if (w == 0) { q.clear(); r.clear(); return; }

    // Bitwuzla-style 2-stage restoring shift/subtract divider:
    //   Stage 1: compute subtraction carries for rem + (~b) + 1; q[i] = carry[w].
    //   Stage 2: rem[j] = rem[j] ^ (q[i] & (~b[j] ^ carry[j])) (skipped when q[i] == 0).
    // Preserves exact SMT-LIB 2 division-by-zero semantics: when b == 0, d[j] == 1 and
    // carry[j] == 1 for all j, so q = all-1s and rem stays equal to a.
    Bits d(w);
    for (size_t j = 0; j < w; ++j) d[j] = mgr_.mk_not(b[j]);

    q.assign(w, AIG_FALSE);
    Bits rem(w, AIG_FALSE);
    std::vector<AigLit> carry(w + 1);

    for (size_t step = 0; step < w; ++step) {
        size_t i = w - 1 - step;
        // Shift rem left by 1 and bring down a[i]
        for (size_t j = w - 1; j >= 1; --j) rem[j] = rem[j - 1];
        rem[0] = a[i];

        carry[0] = AIG_TRUE;
        for (size_t j = 0; j < w; ++j) {
            carry[j + 1] = full_adder_carry(rem[j], d[j], carry[j]);
        }
        AigLit qi = carry[w];
        q[i] = qi;

        if (qi == AIG_FALSE) continue;
        for (size_t j = 0; j < w; ++j) {
            AigLit x = mgr_.mk_xor(d[j], carry[j]);
            AigLit sel = mgr_.mk_and(x, qi);
            rem[j] = mgr_.mk_xor(sel, rem[j]);
        }
    }
    r = std::move(rem);
}

Bits BitBlaster::bv_udiv(const Bits& a, const Bits& b) {
    Bits q, r;
    bv_udiv_urem(a, b, q, r);
    return q;
}

Bits BitBlaster::bv_urem(const Bits& a, const Bits& b) {
    Bits q, r;
    bv_udiv_urem(a, b, q, r);
    return r;
}

Bits BitBlaster::bv_sdiv(const Bits& a, const Bits& b) {
    // SMT-LIB 2 exact definition:
    //   msb_s = a[w-1], msb_t = b[w-1]
    //   abs_a = msb_s ? -a : a, abs_b = msb_t ? -b : b
    //   u = bvudiv(abs_a, abs_b)
    //   res = (msb_s == msb_t) ? u : -u
    // Check edge cases:
    //   b = 0, a >= 0: abs_a=a, abs_b=0, u=all1, msb_s=0, msb_t=0 => all1 (-1). Exact!
    //   b = 0, a < 0:  abs_a=-a, abs_b=0, u=all1, msb_s=1, msb_t=0 => -all1 = 1. Exact!
    //   a = INT_MIN, b = -1: abs_a=INT_MIN, abs_b=1, u=INT_MIN, msb_s=msb_t=1 => INT_MIN. Exact!
    AigLit sa = a.back();
    AigLit sb = b.back();
    Bits abs_a = bv_ite(sa, bv_neg(a), a);
    Bits abs_b = bv_ite(sb, bv_neg(b), b);
    Bits u = bv_udiv(abs_a, abs_b);
    return bv_ite(mgr_.mk_iff(sa, sb), u, bv_neg(u));
}

Bits BitBlaster::bv_srem(const Bits& a, const Bits& b) {
    // SMT-LIB 2 exact definition:
    //   u = bvurem(|a|, |b|)
    //   res = (a < 0) ? -u : u
    // Check b = 0: |a| rem 0 = |a|; if a < 0 => -|a| = a; else => |a| = a. Exact!
    AigLit sa = a.back();
    AigLit sb = b.back();
    Bits abs_a = bv_ite(sa, bv_neg(a), a);
    Bits abs_b = bv_ite(sb, bv_neg(b), b);
    Bits u = bv_urem(abs_a, abs_b);
    return bv_ite(sa, bv_neg(u), u);
}

Bits BitBlaster::bv_smod(const Bits& a, const Bits& b) {
    // Compact single-adder SMT-LIB 2 exact definition:
    //   abs_a = msb_a ? -a : a, abs_b = msb_b ? -b : b
    //   u  = bvurem(abs_a, abs_b)
    //   r2 = msb_a ? -u : u
    //   if (msb_a == msb_b) || (u == 0): r2  else: r2 + b
    // Check b = 0: u = |a|, r2 = a, and r2 + 0 = a. Exact!
    AigLit sa = a.back();
    AigLit sb = b.back();
    Bits abs_a = bv_ite(sa, bv_neg(a), a);
    Bits abs_b = bv_ite(sb, bv_neg(b), b);
    Bits u = bv_urem(abs_a, abs_b);
    Bits r2 = bv_ite(sa, bv_neg(u), u);
    Bits zero(a.size(), AIG_FALSE);
    AigLit keep_r2 = mgr_.mk_or(mgr_.mk_iff(sa, sb), bv_eq(u, zero));
    if (keep_r2 == AIG_TRUE) return r2;
    return bv_ite(keep_r2, r2, bv_add(r2, b));
}

Bits BitBlaster::bv_concat(const Bits& hi, const Bits& lo) const {
    // LSB-first: lo comes first, then hi!
    Bits res;
    res.reserve(lo.size() + hi.size());
    res.insert(res.end(), lo.begin(), lo.end());
    res.insert(res.end(), hi.begin(), hi.end());
    return res;
}

Bits BitBlaster::bv_extract(const Bits& a, uint32_t hi, uint32_t lo) const {
    assert(lo <= hi && hi < a.size());
    return Bits(a.begin() + lo, a.begin() + hi + 1);
}

Bits BitBlaster::bv_zero_extend(const Bits& a, uint32_t n) const {
    Bits res = a;
    res.resize(a.size() + n, AIG_FALSE);
    return res;
}

Bits BitBlaster::bv_sign_extend(const Bits& a, uint32_t n) const {
    assert(!a.empty());
    Bits res = a;
    res.resize(a.size() + n, a.back());
    return res;
}

Bits BitBlaster::bv_repeat(const Bits& a, uint32_t n) const {
    Bits res;
    res.reserve(a.size() * n);
    for (uint32_t i = 0; i < n; ++i) res.insert(res.end(), a.begin(), a.end());
    return res;
}

Bits BitBlaster::bv_rotate_left(const Bits& a, uint32_t n) const {
    if (a.empty()) return {};
    size_t w = a.size();
    size_t k = n % w;
    Bits res(w);
    for (size_t i = 0; i < w; ++i) res[(i + k) % w] = a[i];
    return res;
}

Bits BitBlaster::bv_rotate_right(const Bits& a, uint32_t n) const {
    if (a.empty()) return {};
    size_t w = a.size();
    size_t k = n % w;
    Bits res(w);
    for (size_t i = 0; i < w; ++i) res[i] = a[(i + k) % w];
    return res;
}

Bits BitBlaster::bv_ite(AigLit c, const Bits& t, const Bits& e) {
    assert(t.size() == e.size());
    if (c == AIG_TRUE) return t;
    if (c == AIG_FALSE) return e;
    Bits res;
    res.reserve(t.size());
    for (size_t i = 0; i < t.size(); ++i) res.push_back(mgr_.mk_ite(c, t[i], e[i]));
    return res;
}

AigLit BitBlaster::bv_nego(const Bits& a) {
    assert(!a.empty());
    // INT_MIN: MSB=1 and all lower bits=0
    AigLit ov = a.back();
    for (size_t i = 0; i + 1 < a.size(); ++i) {
        ov = mgr_.mk_and(ov, mgr_.mk_not(a[i]));
        if (ov == AIG_FALSE) return AIG_FALSE;
    }
    return ov;
}

AigLit BitBlaster::bv_uaddo(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    AigLit carry = AIG_FALSE;
    for (size_t i = 0; i < a.size(); ++i) {
        carry = full_adder_carry(a[i], b[i], carry);
    }
    return carry;
}

AigLit BitBlaster::bv_saddo(const Bits& a, const Bits& b) {
    assert(a.size() == b.size() && !a.empty());
    AigLit sa = a.back(), sb = b.back();
    AigLit sr = bv_add(a, b).back();
    return mgr_.mk_and(mgr_.mk_iff(sa, sb), mgr_.mk_xor(sa, sr));
}

AigLit BitBlaster::bv_ssubo(const Bits& a, const Bits& b) {
    assert(a.size() == b.size() && !a.empty());
    AigLit sa = a.back(), sb = b.back();
    AigLit sr = bv_sub(a, b).back();
    return mgr_.mk_and(mgr_.mk_xor(sa, sb), mgr_.mk_xor(sa, sr));
}

AigLit BitBlaster::bv_umulo(const Bits& a, const Bits& b) {
    assert(a.size() == b.size());
    size_t w = a.size();
    if (w <= 1) return AIG_FALSE;
    // Exact check via 2w-bit unsigned multiplication: overflow iff any upper bit [w .. 2w-1] is 1.
    // Fast path: partial products whose weight i+j >= w immediately trigger overflow.
    AigLit ov = AIG_FALSE;
    Bits res(w, AIG_FALSE);
    for (size_t i = 0; i < w; ++i) {
        if (b[i] == AIG_FALSE) continue;
        AigLit carry = AIG_FALSE;
        for (size_t j = 0; j < w; ++j) {
            AigLit pp = mgr_.mk_and(a[j], b[i]);
            if (i + j >= w) {
                ov = mgr_.mk_or(ov, pp);
                continue;
            }
            if (pp == AIG_FALSE && carry == AIG_FALSE) continue;
            AigLit s = full_adder_sum(res[i + j], pp, carry);
            carry = full_adder_carry(res[i + j], pp, carry);
            res[i + j] = s;
        }
        ov = mgr_.mk_or(ov, carry);
        if (ov == AIG_TRUE) return AIG_TRUE;
    }
    return ov;
}

AigLit BitBlaster::bv_smulo(const Bits& a, const Bits& b) {
    assert(a.size() == b.size() && !a.empty());
    uint32_t w = static_cast<uint32_t>(a.size());
    Bits p = bv_mul(bv_sign_extend(a, w), bv_sign_extend(b, w));
    AigLit sign = p[w - 1];
    AigLit ov = AIG_FALSE;
    for (size_t i = w; i < p.size(); ++i) {
        ov = mgr_.mk_or(ov, mgr_.mk_xor(p[i], sign));
        if (ov == AIG_TRUE) return AIG_TRUE;
    }
    return ov;
}

AigLit BitBlaster::bv_sdivo(const Bits& a, const Bits& b) {
    assert(a.size() == b.size() && !a.empty());
    AigLit b_all1 = AIG_TRUE;
    for (size_t i = 0; i < b.size(); ++i) {
        b_all1 = mgr_.mk_and(b_all1, b[i]);
        if (b_all1 == AIG_FALSE) return AIG_FALSE;
    }
    return mgr_.mk_and(bv_nego(a), b_all1);
}

} // namespace helix::bv
