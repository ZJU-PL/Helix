#pragma once

#include "logic/bigint.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/fast_bv.hpp"

#include <cstdint>
#include <vector>

namespace helix::bv {

// LSB-first bit-vector representation over AIG literals.
// bits[0] is the least significant bit; bits[w - 1] is the most significant (sign) bit.
using Bits = std::vector<AigLit>;

// Barrel-shifter AIG Bit-blaster implementing all SMT-LIB 2 FixedSizeBitVectors operators
// (inspired by Bitwuzla's BitblasterInterface).
class BitBlaster {
public:
    explicit BitBlaster(AigMgr& mgr) : mgr_(mgr) {}

    Bits bv_const(const BigInt& val, uint32_t width) const;
    Bits bv_var(uint32_t width);
    BigInt eval_bits(const Bits& bits, const AigCnfEncoder& enc) const;
    FastBv eval_fast_bv(const Bits& bits, const AigCnfEncoder& enc) const;

    // Bitwise
    Bits bv_not(const Bits& a);
    Bits bv_and(const Bits& a, const Bits& b);
    Bits bv_or(const Bits& a, const Bits& b);
    Bits bv_xor(const Bits& a, const Bits& b);
    Bits bv_nand(const Bits& a, const Bits& b);
    Bits bv_nor(const Bits& a, const Bits& b);
    Bits bv_xnor(const Bits& a, const Bits& b);
    Bits bv_comp(const Bits& a, const Bits& b);

    // Arithmetic
    Bits bv_neg(const Bits& a);
    Bits bv_add(const Bits& a, const Bits& b);
    Bits bv_sub(const Bits& a, const Bits& b);
    Bits bv_mul(const Bits& a, const Bits& b);
    Bits bv_mul_square(const Bits& a);
    void bv_udiv_urem(const Bits& a, const Bits& b, Bits& q, Bits& r);
    Bits bv_udiv(const Bits& a, const Bits& b);
    Bits bv_urem(const Bits& a, const Bits& b);
    Bits bv_sdiv(const Bits& a, const Bits& b);
    Bits bv_srem(const Bits& a, const Bits& b);
    Bits bv_smod(const Bits& a, const Bits& b);

    // Shifts (O(w log w) barrel shifters!)
    Bits bv_shl(const Bits& a, const Bits& b);
    Bits bv_lshr(const Bits& a, const Bits& b);
    Bits bv_ashr(const Bits& a, const Bits& b);

    // Structural & misc
    Bits bv_concat(const Bits& hi, const Bits& lo) const;
    Bits bv_extract(const Bits& a, uint32_t hi, uint32_t lo) const;
    Bits bv_zero_extend(const Bits& a, uint32_t n) const;
    Bits bv_sign_extend(const Bits& a, uint32_t n) const;
    Bits bv_repeat(const Bits& a, uint32_t n) const;
    Bits bv_rotate_left(const Bits& a, uint32_t n) const;
    Bits bv_rotate_right(const Bits& a, uint32_t n) const;
    Bits bv_ite(AigLit c, const Bits& t, const Bits& e);

    // Comparisons -> single AIG literal
    AigLit bv_eq(const Bits& a, const Bits& b);
    AigLit bv_ult(const Bits& a, const Bits& b);
    AigLit bv_ule(const Bits& a, const Bits& b);
    AigLit bv_ugt(const Bits& a, const Bits& b) { return bv_ult(b, a); }
    AigLit bv_uge(const Bits& a, const Bits& b) { return bv_ule(b, a); }
    AigLit bv_slt(const Bits& a, const Bits& b);
    AigLit bv_sle(const Bits& a, const Bits& b);
    AigLit bv_sgt(const Bits& a, const Bits& b) { return bv_slt(b, a); }
    AigLit bv_sge(const Bits& a, const Bits& b) { return bv_sle(b, a); }

    // SMT-LIB 2.6 overflow predicates -> single AIG literal
    AigLit bv_nego(const Bits& a);
    AigLit bv_uaddo(const Bits& a, const Bits& b);
    AigLit bv_saddo(const Bits& a, const Bits& b);
    AigLit bv_usubo(const Bits& a, const Bits& b) { return bv_ult(a, b); }
    AigLit bv_ssubo(const Bits& a, const Bits& b);
    AigLit bv_umulo(const Bits& a, const Bits& b);
    AigLit bv_smulo(const Bits& a, const Bits& b);
    AigLit bv_sdivo(const Bits& a, const Bits& b);

private:
    AigLit full_adder_sum(AigLit a, AigLit b, AigLit cin);
    AigLit full_adder_carry(AigLit a, AigLit b, AigLit cin);
    AigLit bv_ult_prefix(const Bits& a, const Bits& b, size_t n);
    Bits bv_shift_right_impl(const Bits& a, const Bits& b, AigLit fill_bit);

    AigMgr& mgr_;
};

} // namespace helix::bv
