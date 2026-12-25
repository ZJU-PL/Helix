#include "theory/bv/bv_abstraction_lemmas.hpp"

#include <algorithm>

namespace helix::bv {

namespace {

// Cheap BigInt BV arithmetic helpers (all inputs expected in [0, 2^w)).
BigInt bm(const BigInt& v, uint32_t w) {
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return r;
}

BigInt bnot(const BigInt& a, uint32_t w) {
    return (BigInt::pow2(w) - BigInt(1)) - a;
}

BigInt bneg(const BigInt& a, uint32_t w) {
    if (a.is_zero()) return BigInt(0);
    return BigInt::pow2(w) - a;
}

BigInt badd(const BigInt& a, const BigInt& b, uint32_t w) {
    return bm(a + b, w);
}

BigInt bsub(const BigInt& a, const BigInt& b, uint32_t w) {
    return bm(a + BigInt::pow2(w) - b, w);
}

BigInt band(const BigInt& a, const BigInt& b) {
    return a & b;
}

BigInt bor(const BigInt& a, const BigInt& b) {
    return a | b;
}

BigInt bxor(const BigInt& a, const BigInt& b) {
    return a ^ b;
}

BigInt bshl(const BigInt& a, const BigInt& b, uint32_t w) {
    if (b >= BigInt(w)) return BigInt(0);
    uint32_t k = static_cast<uint32_t>(b.to_u64());
    BigInt r;
    mpz_mul_2exp(r.raw(), a.raw(), static_cast<mp_bitcnt_t>(k));
    return bm(r, w);
}

BigInt blshr(const BigInt& a, const BigInt& b, uint32_t w) {
    if (b >= BigInt(w)) return BigInt(0);
    uint32_t k = static_cast<uint32_t>(b.to_u64());
    BigInt r;
    mpz_tdiv_q_2exp(r.raw(), a.raw(), static_cast<mp_bitcnt_t>(k));
    return r;
}

// Helper: emit a single AIG lemma once when bit `bit_idx` is not yet set and `violated` is true.
template <typename BuildFn>
bool try_emit(uint64_t& mask,
              unsigned bit_idx,
              bool violated,
              const std::function<bool(const std::vector<AigLit>&)>& emit,
              BuildFn&& build) {
    if (!violated) return false;
    uint64_t bit = uint64_t(1) << bit_idx;
    if (mask & bit) return false;
    mask |= bit;
    AigLit lit = build();
    return emit({lit});
}

} // namespace

bool emit_violated_mul_lemmas(
    AigMgr& aig,
    BitBlaster& bb,
    uint32_t w,
    const Bits& x,
    const Bits& s,
    const Bits& t,
    const BigInt& vx,
    const BigInt& vs,
    const BigInt& vt,
    uint64_t& emitted_mask,
    const std::function<bool(const std::vector<AigLit>&)>& emit) {
    if (w < 3) return false;
    const BigInt one(1);
    const bool diff = (x != s);
    auto mk1 = [&]() { return bb.bv_const(one, w); };

    // Match Bitwuzla's MUL5..MUL19 lemma ordering (MUL1_POW2, MUL2_NEG_POW2, MUL3_IC,
    // and MUL4_ODD are handled directly in Tier 1 before calling this helper).
    // Emit at most one violated lemma per op per refinement check.
    auto check_asym = [&](unsigned bit_idx, auto&& check_dir) -> bool {
        if (check_dir(bit_idx, x, s, vx, vs)) return true;
        if (diff && check_dir(bit_idx + 11u, s, x, vs, vx)) return true;
        return false;
    };

    // MUL3_IC: (= (bvand (bvor (bvneg b) b) t) t) [both directions]
    if (check_asym(26, [&](unsigned bidx, const Bits& /*a*/, const Bits& b, const BigInt& /*va*/, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                band(bor(bneg(vb, w), vb), vt) != vt, emit, [&]() {
                    return bb.bv_eq(bb.bv_and(bb.bv_or(bb.bv_neg(b), b), t), t);
                });
        })) return true;
    // MUL5: (distinct b (bvnot (bvor t (bvand 1 (bvor a b)))))
    if (check_asym(4, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                vb == bnot(bor(vt, band(one, bor(va, vb))), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(b, bb.bv_not(bb.bv_or(t, bb.bv_and(mk1(), bb.bv_or(a, b))))));
                });
        })) return true;
    // MUL6: (distinct (bvand a t) (bvor b (bvnot t)))
    if (check_asym(5, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                band(va, vt) == bor(vb, bnot(vt, w)), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(bb.bv_and(a, t), bb.bv_or(b, bb.bv_not(t))));
                });
        })) return true;
    // MUL7: (distinct t (bvshl (bvor b 1) (bvshl t a)))
    if (check_asym(6, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                vt == bshl(bor(vb, one), bshl(vt, va, w), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(t, bb.bv_shl(bb.bv_or(b, mk1()), bb.bv_shl(t, a))));
                });
        })) return true;
    // MUL8: (= b (bvshl b (bvand a (bvlshr 1 t))))
    if (check_asym(7, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                vb != bshl(vb, band(va, blshr(one, vt, w)), w), emit, [&]() {
                    return bb.bv_eq(b, bb.bv_shl(b, bb.bv_and(a, bb.bv_lshr(mk1(), t))));
                });
        })) return true;
    // MUL9: (bvuge t (bvand 1 (bvlshr (bvand x s) 1)))
    if (try_emit(emitted_mask, 0,
        vt < band(one, blshr(band(vx, vs), one, w)), emit, [&]() {
            return bb.bv_uge(t, bb.bv_and(mk1(), bb.bv_lshr(bb.bv_and(x, s), mk1())));
        })) return true;
    // MUL10: (distinct a (bvxor 1 (bvshl a (bvxor b t))))
    if (check_asym(8, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                va == bxor(one, bshl(va, bxor(vb, vt), w)), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(a, bb.bv_xor(mk1(), bb.bv_shl(a, bb.bv_xor(b, t)))));
                });
        })) return true;
    // MUL11: (distinct t (bvor 1 (bvnot (bvxor x s))))
    if (try_emit(emitted_mask, 1,
        vt == bor(one, bnot(bxor(vx, vs), w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_or(mk1(), bb.bv_not(bb.bv_xor(x, s)))));
        })) return true;
    // MUL12: (distinct t (bvor (bvnot 1) (bvxor x s)))
    if (try_emit(emitted_mask, 2,
        vt == bor(bnot(one, w), bxor(vx, vs)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_or(bb.bv_not(mk1()), bb.bv_xor(x, s))));
        })) return true;
    // MUL13: (distinct a (bvsub (bvshl a (bvadd b t)) 1))
    if (check_asym(9, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                va == bsub(bshl(va, badd(vb, vt, w), w), one, w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(a, bb.bv_sub(bb.bv_shl(a, bb.bv_add(b, t)), mk1())));
                });
        })) return true;
    // MUL14: (distinct a (bvsub 1 (bvshl a (bvsub b t))))
    if (check_asym(10, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                va == bsub(one, bshl(va, bsub(vb, vt, w), w), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(a, bb.bv_sub(mk1(), bb.bv_shl(a, bb.bv_sub(b, t)))));
                });
        })) return true;
    // MUL15: (distinct b (bvadd 1 (bvshl b (bvsub t a))))
    if (check_asym(11, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                vb == badd(one, bshl(vb, bsub(vt, va, w), w), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(b, bb.bv_add(mk1(), bb.bv_shl(b, bb.bv_sub(t, a)))));
                });
        })) return true;
    // MUL16: (distinct b (bvsub 1 (bvshl b (bvsub t a))))
    if (check_asym(12, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                vb == bsub(one, bshl(vb, bsub(vt, va, w), w), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(b, bb.bv_sub(mk1(), bb.bv_shl(b, bb.bv_sub(t, a)))));
                });
        })) return true;
    // MUL17: (distinct b (bvadd 1 (bvshl b (bvsub a t))))
    if (check_asym(13, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                vb == badd(one, bshl(vb, bsub(va, vt, w), w), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(b, bb.bv_add(mk1(), bb.bv_shl(b, bb.bv_sub(a, t)))));
                });
        })) return true;
    // MUL18: (distinct t (bvor 1 (bvadd x s)))
    if (try_emit(emitted_mask, 3,
        vt == bor(one, badd(vx, vs, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_or(mk1(), bb.bv_add(x, s))));
        })) return true;
    // MUL19: (distinct a (bvnot (bvshl a (bvadd b t))))
    if (check_asym(14, [&](unsigned bidx, const Bits& a, const Bits& b, const BigInt& va, const BigInt& vb) {
            return try_emit(emitted_mask, bidx,
                va == bnot(bshl(va, badd(vb, vt, w), w), w), emit, [&]() {
                    return aig.mk_not(bb.bv_eq(a, bb.bv_not(bb.bv_shl(a, bb.bv_add(b, t)))));
                });
        })) return true;

    return false;
}

bool emit_violated_udiv_lemmas(
    AigMgr& aig,
    BitBlaster& bb,
    uint32_t w,
    const Bits& x,
    const Bits& s,
    const Bits& t,
    const BigInt& vx,
    const BigInt& vs,
    const BigInt& vt,
    uint64_t& emitted_mask,
    const std::function<bool(const std::vector<AigLit>&)>& emit) {
    if (w < 3) return false;
    const BigInt one(1);
    const BigInt ones = BigInt::pow2(w) - one;
    auto mk1 = [&]() { return bb.bv_const(one, w); };

    // Emit at most one violated UDIV6..36 lemma per op per refinement check
    // (matches Bitwuzla's default eager-refine=false; avoids building 15+ barrel shifters at once).
    // UDIV6: (=> (and (= s ~0) (distinct x ~0)) (= t 0))
    if (try_emit(emitted_mask, 0,
        vs == ones && vx != ones && !vt.is_zero(), emit, [&]() {
            return aig.mk_or(aig.mk_not(bb.bv_eq(s, Bits(w, AIG_TRUE))),
                             aig.mk_or(bb.bv_eq(x, Bits(w, AIG_TRUE)),
                                       bb.bv_eq(t, Bits(w, AIG_FALSE))));
        })) return true;
    // UDIV7: (bvuge x (bvneg (bvand (bvneg s) (bvneg t))))
    if (try_emit(emitted_mask, 1,
        vx < bneg(band(bneg(vs, w), bneg(vt, w)), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_neg(bb.bv_and(bb.bv_neg(s), bb.bv_neg(t))));
        })) return true;
    // UDIV8: (bvuge (bvneg (bvor s 1)) t)
    if (try_emit(emitted_mask, 2,
        bneg(bor(vs, one), w) < vt, emit, [&]() {
            return bb.bv_uge(bb.bv_neg(bb.bv_or(s, mk1())), t);
        })) return true;
    // UDIV9: (distinct t (bvneg (bvand s (bvnot x))))
    if (try_emit(emitted_mask, 3,
        vt == bneg(band(vs, bnot(vx, w)), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_neg(bb.bv_and(s, bb.bv_not(x)))));
        })) return true;
    // UDIV10: (distinct (bvor s t) (bvand x (bvnot 1)))
    if (try_emit(emitted_mask, 4,
        bor(vs, vt) == band(vx, bnot(one, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(bb.bv_or(s, t), bb.bv_and(x, bb.bv_not(mk1()))));
        })) return true;
    // UDIV11: (distinct (bvor s 1) (bvand x (bvnot t)))
    if (try_emit(emitted_mask, 5,
        bor(vs, one) == band(vx, bnot(vt, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(bb.bv_or(s, mk1()), bb.bv_and(x, bb.bv_not(t))));
        })) return true;
    // UDIV12: (bvuge (bvand x (bvneg t)) (bvand s t))
    if (try_emit(emitted_mask, 6,
        band(vx, bneg(vt, w)) < band(vs, vt), emit, [&]() {
            return bb.bv_uge(bb.bv_and(x, bb.bv_neg(t)), bb.bv_and(s, t));
        })) return true;
    // UDIV13: (bvuge s (bvlshr x t))
    if (try_emit(emitted_mask, 7,
        vs < blshr(vx, vt, w), emit, [&]() {
            return bb.bv_uge(s, bb.bv_lshr(x, t));
        })) return true;
    // UDIV14: (bvuge x (bvshl (bvlshr s (bvshl s t)) 1))
    if (try_emit(emitted_mask, 8,
        vx < bshl(blshr(vs, bshl(vs, vt, w), w), one, w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(bb.bv_lshr(s, bb.bv_shl(s, t)), mk1()));
        })) return true;
    // UDIV15: (bvuge x (bvlshr (bvshl t 1) (bvshl t s)))
    if (try_emit(emitted_mask, 9,
        vx < blshr(bshl(vt, one, w), bshl(vt, vs, w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_lshr(bb.bv_shl(t, mk1()), bb.bv_shl(t, s)));
        })) return true;
    // UDIV16: (bvuge t (bvshl (bvlshr x s) 1))
    if (try_emit(emitted_mask, 10,
        vt < bshl(blshr(vx, vs, w), one, w), emit, [&]() {
            return bb.bv_uge(t, bb.bv_shl(bb.bv_lshr(x, s), mk1()));
        })) return true;
    // UDIV17: (bvuge x (bvand (bvor x t) (bvshl s 1)))
    if (try_emit(emitted_mask, 11,
        vx < band(bor(vx, vt), bshl(vs, one, w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_and(bb.bv_or(x, t), bb.bv_shl(s, mk1())));
        })) return true;
    // UDIV18: (bvuge x (bvand (bvor x s) (bvshl t 1)))
    if (try_emit(emitted_mask, 12,
        vx < band(bor(vx, vs), bshl(vt, one, w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_and(bb.bv_or(x, s), bb.bv_shl(t, mk1())));
        })) return true;
    // UDIV19: (distinct (bvlshr x t) (bvor s t))
    if (try_emit(emitted_mask, 13,
        blshr(vx, vt, w) == bor(vs, vt), emit, [&]() {
            return aig.mk_not(bb.bv_eq(bb.bv_lshr(x, t), bb.bv_or(s, t)));
        })) return true;
    // UDIV20: (distinct s (bvnot (bvlshr s (bvlshr t 1))))
    if (try_emit(emitted_mask, 14,
        vs == bnot(blshr(vs, blshr(vt, one, w), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(s, bb.bv_not(bb.bv_lshr(s, bb.bv_lshr(t, mk1())))));
        })) return true;
    // UDIV21: (distinct x (bvnot (bvand x (bvshl t 1))))
    if (try_emit(emitted_mask, 15,
        vx == bnot(band(vx, bshl(vt, one, w)), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_not(bb.bv_and(x, bb.bv_shl(t, mk1())))));
        })) return true;
    // UDIV22: (bvuge t (bvlshr (bvshl x 1) s))
    if (try_emit(emitted_mask, 16,
        vt < blshr(bshl(vx, one, w), vs, w), emit, [&]() {
            return bb.bv_uge(t, bb.bv_lshr(bb.bv_shl(x, mk1()), s));
        })) return true;
    // UDIV23: (bvuge x (bvshl s (bvnot (bvor x t))))
    if (try_emit(emitted_mask, 17,
        vx < bshl(vs, bnot(bor(vx, vt), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(s, bb.bv_not(bb.bv_or(x, t))));
        })) return true;
    // UDIV24: (bvuge x (bvshl t (bvnot (bvor x s))))
    if (try_emit(emitted_mask, 18,
        vx < bshl(vt, bnot(bor(vx, vs), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(t, bb.bv_not(bb.bv_or(x, s))));
        })) return true;
    // UDIV25: (bvuge x (bvxor t (bvlshr t (bvlshr s 1))))
    if (try_emit(emitted_mask, 19,
        vx < bxor(vt, blshr(vt, blshr(vs, one, w), w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_xor(t, bb.bv_lshr(t, bb.bv_lshr(s, mk1()))));
        })) return true;
    // UDIV26: (bvuge x (bvxor s (bvlshr s (bvlshr t 1))))
    if (try_emit(emitted_mask, 20,
        vx < bxor(vs, blshr(vs, blshr(vt, one, w), w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_xor(s, bb.bv_lshr(s, bb.bv_lshr(t, mk1()))));
        })) return true;
    // UDIV27: (bvuge x (bvshl s (bvnot (bvxor x t))))
    if (try_emit(emitted_mask, 21,
        vx < bshl(vs, bnot(bxor(vx, vt), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(s, bb.bv_not(bb.bv_xor(x, t))));
        })) return true;
    // UDIV28: (bvuge x (bvshl t (bvnot (bvxor x s))))
    if (try_emit(emitted_mask, 22,
        vx < bshl(vt, bnot(bxor(vx, vs), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(t, bb.bv_not(bb.bv_xor(x, s))));
        })) return true;
    // UDIV29: (distinct x (bvadd t (bvor s (bvadd x s))))
    if (try_emit(emitted_mask, 23,
        vx == badd(vt, bor(vs, badd(vx, vs, w)), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_add(t, bb.bv_or(s, bb.bv_add(x, s)))));
        })) return true;
    // UDIV30: (distinct x (bvadd t (bvadd 1 (bvshl 1 x))))
    if (try_emit(emitted_mask, 24,
        vx == badd(vt, badd(one, bshl(one, vx, w), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_add(t, bb.bv_add(mk1(), bb.bv_shl(mk1(), x)))));
        })) return true;
    // UDIV31: (bvuge s (bvlshr (bvadd x t) t))
    if (try_emit(emitted_mask, 25,
        vs < blshr(badd(vx, vt, w), vt, w), emit, [&]() {
            return bb.bv_uge(s, bb.bv_lshr(bb.bv_add(x, t), t));
        })) return true;
    // UDIV32: (distinct x (bvadd t (bvadd t (bvor x s))))
    if (try_emit(emitted_mask, 26,
        vx == badd(vt, badd(vt, bor(vx, vs), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_add(t, bb.bv_add(t, bb.bv_or(x, s)))));
        })) return true;
    // UDIV33: (bvuge (bvxor s (bvor x t)) (bvxor t 1))
    if (try_emit(emitted_mask, 27,
        bxor(vs, bor(vx, vt)) < bxor(vt, one), emit, [&]() {
            return bb.bv_uge(bb.bv_xor(s, bb.bv_or(x, t)), bb.bv_xor(t, mk1()));
        })) return true;
    // UDIV34: (bvuge t (bvlshr x (bvsub s 1)))
    if (try_emit(emitted_mask, 28,
        vt < blshr(vx, bsub(vs, one, w), w), emit, [&]() {
            return bb.bv_uge(t, bb.bv_lshr(x, bb.bv_sub(s, mk1())));
        })) return true;
    // UDIV35: (bvuge (bvsub s 1) (bvlshr x t))
    if (try_emit(emitted_mask, 29,
        bsub(vs, one, w) < blshr(vx, vt, w), emit, [&]() {
            return bb.bv_uge(bb.bv_sub(s, mk1()), bb.bv_lshr(x, t));
        })) return true;
    // UDIV36: (distinct x (bvsub 1 (bvshl x (bvsub x t))))
    if (try_emit(emitted_mask, 30,
        vx == bsub(one, bshl(vx, bsub(vx, vt, w), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_sub(mk1(), bb.bv_shl(x, bb.bv_sub(x, t)))));
        })) return true;
    return false;
}

bool emit_violated_urem_lemmas(
    AigMgr& aig,
    BitBlaster& bb,
    uint32_t w,
    const Bits& x,
    const Bits& s,
    const Bits& t,
    const BigInt& vx,
    const BigInt& vs,
    const BigInt& vt,
    uint64_t& emitted_mask,
    const std::function<bool(const std::vector<AigLit>&)>& emit) {
    if (w < 3) return false;
    const BigInt one(1);
    auto mk1 = [&]() { return bb.bv_const(one, w); };

    // UREM8..UREM15 (UREM7 is subsumed by UREM2/UREM4, matching Bitwuzla).
    // UREM8: (= x (bvand x (bvor s (bvor t (bvneg s)))))
    if (try_emit(emitted_mask, 1,
        vx != band(vx, bor(vs, bor(vt, bneg(vs, w)))), emit, [&]() {
            return bb.bv_eq(x, bb.bv_and(x, bb.bv_or(s, bb.bv_or(t, bb.bv_neg(s)))));
        })) return true;
    // UREM9: (bvuge x (bvor t (bvand x s)))
    if (try_emit(emitted_mask, 2,
        vx < bor(vt, band(vx, vs)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_or(t, bb.bv_and(x, s)));
        })) return true;
    // UREM10: (distinct 1 (bvand t (bvnot (bvor x s))))
    if (try_emit(emitted_mask, 3,
        one == band(vt, bnot(bor(vx, vs), w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(mk1(), bb.bv_and(t, bb.bv_not(bb.bv_or(x, s)))));
        })) return true;
    // UREM11: (distinct t (bvor (bvnot x) (bvneg s)))
    if (try_emit(emitted_mask, 4,
        vt == bor(bnot(vx, w), bneg(vs, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_or(bb.bv_not(x), bb.bv_neg(s))));
        })) return true;
    // UREM12: (bvuge (bvand t (bvor x s)) (bvand t 1))
    if (try_emit(emitted_mask, 5,
        band(vt, bor(vx, vs)) < band(vt, one), emit, [&]() {
            return bb.bv_uge(bb.bv_and(t, bb.bv_or(x, s)), bb.bv_and(t, mk1()));
        })) return true;
    // UREM13: (distinct x (bvor (bvneg x) (bvneg (bvnot t))))
    if (try_emit(emitted_mask, 6,
        vx == bor(bneg(vx, w), bneg(bnot(vt, w), w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_or(bb.bv_neg(x), bb.bv_neg(bb.bv_not(t)))));
        })) return true;
    // UREM14: (bvuge (bvadd x (bvneg s)) t)
    if (try_emit(emitted_mask, 7,
        badd(vx, bneg(vs, w), w) < vt, emit, [&]() {
            return bb.bv_uge(bb.bv_add(x, bb.bv_neg(s)), t);
        })) return true;
    // UREM15: (bvuge (bvxor (bvneg s) (bvor x s)) t)
    if (try_emit(emitted_mask, 8,
        bxor(bneg(vs, w), bor(vx, vs)) < vt, emit, [&]() {
            return bb.bv_uge(bb.bv_xor(bb.bv_neg(s), bb.bv_or(x, s)), t);
        })) return true;
    return false;
}

} // namespace helix::bv
