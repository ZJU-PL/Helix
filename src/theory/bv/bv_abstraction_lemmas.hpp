#pragma once

#include "logic/bigint.hpp"
#include "theory/bv/aig.hpp"
#include "theory/bv/bitblaster.hpp"

#include <cstdint>
#include <functional>
#include <vector>

namespace helix::bv {

// Word-level abstraction lemmas for wide (>= 33-bit) lazy BV ops (MUL, UDIV, UREM).
// Each lemma is checked arithmetically on the current SAT assignment (va, vb, vo)
// before constructing any AIG gates, and tracked in `emitted_mask` so each lemma
// is emitted at most once per lazy op instance.
// All lemmas require width >= 3.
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
    const std::function<bool(const std::vector<AigLit>&)>& emit);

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
    const std::function<bool(const std::vector<AigLit>&)>& emit);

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
    const std::function<bool(const std::vector<AigLit>&)>& emit);

} // namespace helix::bv
