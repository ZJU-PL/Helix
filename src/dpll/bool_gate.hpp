#pragma once

#include <array>
#include <cstdint>

namespace helix {

// Compact 8-bit truth table for Boolean gates of arity <= 3.
//
// Encoding for arity 3 with label[0] < label[1] < label[2]:
//   index = (v0 << 2) | (v1 << 1) | v2; bit `index` of `mask` is f(v0, v1, v2).
// For arity < 3, the bit is invariant under unused columns and unused labels are -1.
// Negative literals in unnormalized inputs are represented as (var << 1) | neg_bit.
struct TruthTable3 {
    static constexpr int32_t kNullVar = -1;

    std::array<int32_t, 3> label{kNullVar, kNullVar, kNullVar};
    uint8_t nvars = 0;
    uint8_t mask = 0;

    static constexpr int32_t encode_lit(int32_t var, bool neg) noexcept {
        return (var << 1) | (neg ? 1 : 0);
    }
    static constexpr int32_t lit_var(int32_t lit) noexcept { return lit >> 1; }
    static constexpr bool lit_neg(int32_t lit) noexcept { return (lit & 1) != 0; }

    static constexpr TruthTable3 make_const(bool val) noexcept {
        return {{kNullVar, kNullVar, kNullVar}, 0, val ? uint8_t{0xff} : uint8_t{0x00}};
    }
    static constexpr TruthTable3 make_var(int32_t var, bool neg = false) noexcept {
        return {{var, kNullVar, kNullVar}, 1, neg ? uint8_t{0x0f} : uint8_t{0xf0}};
    }
    static TruthTable3 make_binary(uint8_t tt8, int32_t lit0, int32_t lit1) noexcept;
    static TruthTable3 make_ternary(uint8_t tt8, int32_t lit0, int32_t lit1, int32_t lit2) noexcept;

    // Common constructors taking encoded literals (encode_lit(var, neg)).
    static TruthTable3 make_and2(int32_t l0, int32_t l1) noexcept {
        return make_binary(0xc0, l0, l1);
    }
    static TruthTable3 make_or2(int32_t l0, int32_t l1) noexcept {
        return make_binary(0xfc, l0, l1);
    }
    static TruthTable3 make_xor2(int32_t l0, int32_t l1) noexcept {
        return make_binary(0x3c, l0, l1);
    }
    static TruthTable3 make_ite(int32_t cond, int32_t t, int32_t e) noexcept {
        // c=0 -> e, c=1 -> t: (c, t, e) -> 000:0 001:1 010:0 011:1 100:0 101:0 110:1 111:1 = 0xca
        return make_ternary(0xca, cond, t, e);
    }

    void normalize2() noexcept;
    void normalize3() noexcept;
    void normalize() noexcept;

    bool is_const() const noexcept { return nvars == 0; }
    bool const_val() const noexcept { return mask != 0; }
    bool is_unary() const noexcept { return nvars == 1; }
    int32_t to_encoded_lit() const noexcept; // valid when nvars == 1

    bool eval(bool v0, bool v1, bool v2) const noexcept {
        uint32_t idx = (v0 ? 4u : 0u) | (v1 ? 2u : 0u) | (v2 ? 1u : 0u);
        return ((mask >> idx) & 1u) != 0u;
    }

    bool operator==(const TruthTable3& o) const noexcept {
        return nvars == o.nvars && label == o.label && mask == o.mask;
    }

    // Compose binary `f(g(a, b), y)` (requires f.nvars==2, g.nvars==2, g outputs into f.label[0]).
    static bool compose_left(const TruthTable3& f, const TruthTable3& g, TruthTable3& out) noexcept;
    // Compose binary `f(x, h(c, d))` (requires f.nvars==2, h.nvars==2, h outputs into f.label[1]).
    static bool compose_right(const TruthTable3& f, const TruthTable3& h, TruthTable3& out) noexcept;
    // Compose `f(g(a,b), h(c,d))` when the union of variables has size <= 3.
    static bool compose_both(const TruthTable3& f, const TruthTable3& g, const TruthTable3& h,
                             TruthTable3& out) noexcept;
};

} // namespace helix
