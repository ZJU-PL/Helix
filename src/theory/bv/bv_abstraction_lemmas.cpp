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
    bool added = false;

    auto run_dir = [&](unsigned base_bit,
                       const Bits& a, const Bits& b,
                       const BigInt& va, const BigInt& vb) {
        auto mk1 = [&]() { return bb.bv_const(one, w); };
        // MUL3_IC: (= (bvand (bvor (bvneg b) b) t) t)
        if (try_emit(emitted_mask, base_bit + 0,
            band(bor(bneg(vb, w), vb), vt) != vt, emit, [&]() {
                return bb.bv_eq(bb.bv_and(bb.bv_or(bb.bv_neg(b), b), t), t);
            })) { added = true; return; }
        // MUL5: (distinct b (bvnot (bvor t (bvand 1 (bvor a b)))))
        if (try_emit(emitted_mask, base_bit + 1,
            vb == bnot(bor(vt, band(one, bor(va, vb))), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(b, bb.bv_not(bb.bv_or(t, bb.bv_and(mk1(), bb.bv_or(a, b))))));
            })) { added = true; return; }
        // MUL6: (distinct (bvand a t) (bvor b (bvnot t)))
        if (try_emit(emitted_mask, base_bit + 2,
            band(va, vt) == bor(vb, bnot(vt, w)), emit, [&]() {
                return aig.mk_not(bb.bv_eq(bb.bv_and(a, t), bb.bv_or(b, bb.bv_not(t))));
            })) { added = true; return; }
        // MUL7: (distinct t (bvshl (bvor b 1) (bvshl t a)))
        if (try_emit(emitted_mask, base_bit + 3,
            vt == bshl(bor(vb, one), bshl(vt, va, w), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(t, bb.bv_shl(bb.bv_or(b, mk1()), bb.bv_shl(t, a))));
            })) { added = true; return; }
        // MUL8: (= b (bvshl b (bvand a (bvlshr 1 t))))
        if (try_emit(emitted_mask, base_bit + 4,
            vb != bshl(vb, band(va, blshr(one, vt, w)), w), emit, [&]() {
                return bb.bv_eq(b, bb.bv_shl(b, bb.bv_and(a, bb.bv_lshr(mk1(), t))));
            })) { added = true; return; }
        // MUL10: (distinct a (bvxor 1 (bvshl a (bvxor b t))))
        if (try_emit(emitted_mask, base_bit + 5,
            va == bxor(one, bshl(va, bxor(vb, vt), w)), emit, [&]() {
                return aig.mk_not(bb.bv_eq(a, bb.bv_xor(mk1(), bb.bv_shl(a, bb.bv_xor(b, t)))));
            })) { added = true; return; }
        // MUL13: (distinct a (bvsub (bvshl a (bvadd b t)) 1))
        if (try_emit(emitted_mask, base_bit + 6,
            va == bsub(bshl(va, badd(vb, vt, w), w), one, w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(a, bb.bv_sub(bb.bv_shl(a, bb.bv_add(b, t)), mk1())));
            })) { added = true; return; }
        // MUL14: (distinct a (bvsub 1 (bvshl a (bvsub b t))))
        if (try_emit(emitted_mask, base_bit + 7,
            va == bsub(one, bshl(va, bsub(vb, vt, w), w), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(a, bb.bv_sub(mk1(), bb.bv_shl(a, bb.bv_sub(b, t)))));
            })) { added = true; return; }
        // MUL15: (distinct b (bvadd 1 (bvshl b (bvsub t a))))
        if (try_emit(emitted_mask, base_bit + 8,
            vb == badd(one, bshl(vb, bsub(vt, va, w), w), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(b, bb.bv_add(mk1(), bb.bv_shl(b, bb.bv_sub(t, a)))));
            })) { added = true; return; }
        // MUL16: (distinct b (bvsub 1 (bvshl b (bvsub t a))))
        if (try_emit(emitted_mask, base_bit + 9,
            vb == bsub(one, bshl(vb, bsub(vt, va, w), w), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(b, bb.bv_sub(mk1(), bb.bv_shl(b, bb.bv_sub(t, a)))));
            })) { added = true; return; }
        // MUL17: (distinct b (bvadd 1 (bvshl b (bvsub a t))))
        if (try_emit(emitted_mask, base_bit + 10,
            vb == badd(one, bshl(vb, bsub(va, vt, w), w), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(b, bb.bv_add(mk1(), bb.bv_shl(b, bb.bv_sub(a, t)))));
            })) { added = true; return; }
        // MUL19: (distinct a (bvnot (bvshl a (bvadd b t))))
        if (try_emit(emitted_mask, base_bit + 11,
            va == bnot(bshl(va, badd(vb, vt, w), w), w), emit, [&]() {
                return aig.mk_not(bb.bv_eq(a, bb.bv_not(bb.bv_shl(a, bb.bv_add(b, t)))));
            })) { added = true; return; }
    };

    // Symmetric lemmas (bits 0..3) — emit at most one violated lemma per term per round
    // (matches lazy abstraction refinement; avoids blasting all O(w log w) shifter lemmas eagerly).
    auto mk1 = [&]() { return bb.bv_const(one, w); };
    // MUL9: (bvuge t (bvand 1 (bvlshr (bvand x s) 1)))
    if (try_emit(emitted_mask, 0,
        vt < band(one, blshr(band(vx, vs), one, w)), emit, [&]() {
            return bb.bv_uge(t, bb.bv_and(mk1(), bb.bv_lshr(bb.bv_and(x, s), mk1())));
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
    // MUL18: (distinct t (bvor 1 (bvadd x s)))
    if (try_emit(emitted_mask, 3,
        vt == bor(one, badd(vx, vs, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_or(mk1(), bb.bv_add(x, s))));
        })) return true;

    run_dir(4, x, s, vx, vs);
    if (added) return true;
    if (x != s) {
        run_dir(16, s, x, vs, vx);
    }
    return added;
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
    bool added = false;

    // UDIV6: (=> (and (= s ~0) (distinct x ~0)) (= t 0))
    // Keep batch emission for UDIV so wide dividers (e.g. 1024-bit) receive enough O(w log w)
    // guard lemmas before falling through to Pass 2/3 O(w^2) restoring-divider bitblasting.
    added |= try_emit(emitted_mask, 0,
        vs == ones && vx != ones && !vt.is_zero(), emit, [&]() {
            return aig.mk_or(aig.mk_not(bb.bv_eq(s, Bits(w, AIG_TRUE))),
                             aig.mk_or(bb.bv_eq(x, Bits(w, AIG_TRUE)),
                                       bb.bv_eq(t, Bits(w, AIG_FALSE))));
        });
    // UDIV7: (bvuge x (bvneg (bvand (bvneg s) (bvneg t))))
    added |= try_emit(emitted_mask, 1,
        vx < bneg(band(bneg(vs, w), bneg(vt, w)), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_neg(bb.bv_and(bb.bv_neg(s), bb.bv_neg(t))));
        });
    // UDIV8: (bvuge (bvneg (bvor s 1)) t)
    added |= try_emit(emitted_mask, 2,
        bneg(bor(vs, one), w) < vt, emit, [&]() {
            return bb.bv_uge(bb.bv_neg(bb.bv_or(s, mk1())), t);
        });
    // UDIV9: (distinct t (bvneg (bvand s (bvnot x))))
    added |= try_emit(emitted_mask, 3,
        vt == bneg(band(vs, bnot(vx, w)), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(t, bb.bv_neg(bb.bv_and(s, bb.bv_not(x)))));
        });
    // UDIV10: (distinct (bvor s t) (bvand x (bvnot 1)))
    added |= try_emit(emitted_mask, 4,
        bor(vs, vt) == band(vx, bnot(one, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(bb.bv_or(s, t), bb.bv_and(x, bb.bv_not(mk1()))));
        });
    // UDIV11: (distinct (bvor s 1) (bvand x (bvnot t)))
    added |= try_emit(emitted_mask, 5,
        bor(vs, one) == band(vx, bnot(vt, w)), emit, [&]() {
            return aig.mk_not(bb.bv_eq(bb.bv_or(s, mk1()), bb.bv_and(x, bb.bv_not(t))));
        });
    // UDIV12: (bvuge (bvand x (bvneg t)) (bvand s t))
    added |= try_emit(emitted_mask, 6,
        band(vx, bneg(vt, w)) < band(vs, vt), emit, [&]() {
            return bb.bv_uge(bb.bv_and(x, bb.bv_neg(t)), bb.bv_and(s, t));
        });
    // UDIV13: (bvuge s (bvlshr x t))
    added |= try_emit(emitted_mask, 7,
        vs < blshr(vx, vt, w), emit, [&]() {
            return bb.bv_uge(s, bb.bv_lshr(x, t));
        });
    // UDIV14: (bvuge x (bvshl (bvlshr s (bvshl s t)) 1))
    added |= try_emit(emitted_mask, 8,
        vx < bshl(blshr(vs, bshl(vs, vt, w), w), one, w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(bb.bv_lshr(s, bb.bv_shl(s, t)), mk1()));
        });
    // UDIV15: (bvuge x (bvlshr (bvshl t 1) (bvshl t s)))
    added |= try_emit(emitted_mask, 9,
        vx < blshr(bshl(vt, one, w), bshl(vt, vs, w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_lshr(bb.bv_shl(t, mk1()), bb.bv_shl(t, s)));
        });
    // UDIV16: (bvuge t (bvshl (bvlshr x s) 1))
    added |= try_emit(emitted_mask, 10,
        vt < bshl(blshr(vx, vs, w), one, w), emit, [&]() {
            return bb.bv_uge(t, bb.bv_shl(bb.bv_lshr(x, s), mk1()));
        });
    // UDIV17: (bvuge x (bvand (bvor x t) (bvshl s 1)))
    added |= try_emit(emitted_mask, 11,
        vx < band(bor(vx, vt), bshl(vs, one, w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_and(bb.bv_or(x, t), bb.bv_shl(s, mk1())));
        });
    // UDIV18: (bvuge x (bvand (bvor x s) (bvshl t 1)))
    added |= try_emit(emitted_mask, 12,
        vx < band(bor(vx, vs), bshl(vt, one, w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_and(bb.bv_or(x, s), bb.bv_shl(t, mk1())));
        });
    // UDIV19: (distinct (bvlshr x t) (bvor s t))
    added |= try_emit(emitted_mask, 13,
        blshr(vx, vt, w) == bor(vs, vt), emit, [&]() {
            return aig.mk_not(bb.bv_eq(bb.bv_lshr(x, t), bb.bv_or(s, t)));
        });
    // UDIV20: (distinct s (bvnot (bvlshr s (bvlshr t 1))))
    added |= try_emit(emitted_mask, 14,
        vs == bnot(blshr(vs, blshr(vt, one, w), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(s, bb.bv_not(bb.bv_lshr(s, bb.bv_lshr(t, mk1())))));
        });
    // UDIV21: (distinct x (bvnot (bvand x (bvshl t 1))))
    added |= try_emit(emitted_mask, 15,
        vx == bnot(band(vx, bshl(vt, one, w)), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_not(bb.bv_and(x, bb.bv_shl(t, mk1())))));
        });
    // UDIV22: (bvuge t (bvlshr (bvshl x 1) s))
    added |= try_emit(emitted_mask, 16,
        vt < blshr(bshl(vx, one, w), vs, w), emit, [&]() {
            return bb.bv_uge(t, bb.bv_lshr(bb.bv_shl(x, mk1()), s));
        });
    // UDIV23: (bvuge x (bvshl s (bvnot (bvor x t))))
    added |= try_emit(emitted_mask, 17,
        vx < bshl(vs, bnot(bor(vx, vt), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(s, bb.bv_not(bb.bv_or(x, t))));
        });
    // UDIV24: (bvuge x (bvshl t (bvnot (bvor x s))))
    added |= try_emit(emitted_mask, 18,
        vx < bshl(vt, bnot(bor(vx, vs), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(t, bb.bv_not(bb.bv_or(x, s))));
        });
    // UDIV25: (bvuge x (bvxor t (bvlshr t (bvlshr s 1))))
    added |= try_emit(emitted_mask, 19,
        vx < bxor(vt, blshr(vt, blshr(vs, one, w), w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_xor(t, bb.bv_lshr(t, bb.bv_lshr(s, mk1()))));
        });
    // UDIV26: (bvuge x (bvxor s (bvlshr s (bvlshr t 1))))
    added |= try_emit(emitted_mask, 20,
        vx < bxor(vs, blshr(vs, blshr(vt, one, w), w)), emit, [&]() {
            return bb.bv_uge(x, bb.bv_xor(s, bb.bv_lshr(s, bb.bv_lshr(t, mk1()))));
        });
    // UDIV27: (bvuge x (bvshl s (bvnot (bvxor x t))))
    added |= try_emit(emitted_mask, 21,
        vx < bshl(vs, bnot(bxor(vx, vt), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(s, bb.bv_not(bb.bv_xor(x, t))));
        });
    // UDIV28: (bvuge x (bvshl t (bvnot (bvxor x s))))
    added |= try_emit(emitted_mask, 22,
        vx < bshl(vt, bnot(bxor(vx, vs), w), w), emit, [&]() {
            return bb.bv_uge(x, bb.bv_shl(t, bb.bv_not(bb.bv_xor(x, s))));
        });
    // UDIV29: (distinct x (bvadd t (bvor s (bvadd x s))))
    added |= try_emit(emitted_mask, 23,
        vx == badd(vt, bor(vs, badd(vx, vs, w)), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_add(t, bb.bv_or(s, bb.bv_add(x, s)))));
        });
    // UDIV30: (distinct x (bvadd t (bvadd 1 (bvshl 1 x))))
    added |= try_emit(emitted_mask, 24,
        vx == badd(vt, badd(one, bshl(one, vx, w), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_add(t, bb.bv_add(mk1(), bb.bv_shl(mk1(), x)))));
        });
    // UDIV31: (bvuge s (bvlshr (bvadd x t) t))
    added |= try_emit(emitted_mask, 25,
        vs < blshr(badd(vx, vt, w), vt, w), emit, [&]() {
            return bb.bv_uge(s, bb.bv_lshr(bb.bv_add(x, t), t));
        });
    // UDIV32: (distinct x (bvadd t (bvadd t (bvor x s))))
    added |= try_emit(emitted_mask, 26,
        vx == badd(vt, badd(vt, bor(vx, vs), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_add(t, bb.bv_add(t, bb.bv_or(x, s)))));
        });
    // UDIV33: (bvuge (bvxor s (bvor x t)) (bvxor t 1))
    added |= try_emit(emitted_mask, 27,
        bxor(vs, bor(vx, vt)) < bxor(vt, one), emit, [&]() {
            return bb.bv_uge(bb.bv_xor(s, bb.bv_or(x, t)), bb.bv_xor(t, mk1()));
        });
    // UDIV34: (bvuge t (bvlshr x (bvsub s 1)))
    added |= try_emit(emitted_mask, 28,
        vt < blshr(vx, bsub(vs, one, w), w), emit, [&]() {
            return bb.bv_uge(t, bb.bv_lshr(x, bb.bv_sub(s, mk1())));
        });
    // UDIV35: (bvuge (bvsub s 1) (bvlshr x t))
    added |= try_emit(emitted_mask, 29,
        bsub(vs, one, w) < blshr(vx, vt, w), emit, [&]() {
            return bb.bv_uge(bb.bv_sub(s, mk1()), bb.bv_lshr(x, t));
        });
    // UDIV36: (distinct x (bvsub 1 (bvshl x (bvsub x t))))
    added |= try_emit(emitted_mask, 30,
        vx == bsub(one, bshl(vx, bsub(vx, vt, w), w), w), emit, [&]() {
            return aig.mk_not(bb.bv_eq(x, bb.bv_sub(mk1(), bb.bv_shl(x, bb.bv_sub(x, t)))));
        });
    return added;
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
    bool added = false;

    // UREM7: (bvuge (bvnot (bvneg s)) t)
    if (try_emit(emitted_mask, 0,
        bnot(bneg(vs, w), w) < vt, emit, [&]() {
            return bb.bv_uge(bb.bv_not(bb.bv_neg(s)), t);
        })) return true;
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
    return added;
}

} // namespace helix::bv
