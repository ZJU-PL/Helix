#include "dpll/bool_gate.hpp"

#include <algorithm>
#include <array>

namespace helix {

namespace {

// Projection masks for sorted 3-variable index (b0 << 2) | (b1 << 1) | b2.
constexpr std::array<uint8_t, 3> kVarMask{0xf0u, 0xccu, 0xaau};

constexpr uint8_t flip_col(uint8_t mask, uint32_t col) noexcept {
    // col 0: swap bits 0..3 with 4..7; col 1: swap (0,1,4,5) with (2,3,6,7); col 2: swap even/odd.
    switch (col) {
        case 0: return static_cast<uint8_t>(((mask & 0x0fu) << 4) | ((mask & 0xf0u) >> 4));
        case 1: return static_cast<uint8_t>(((mask & 0x33u) << 2) | ((mask & 0xccu) >> 2));
        case 2: return static_cast<uint8_t>(((mask & 0x55u) << 1) | ((mask & 0xaau) >> 1));
    }
    return mask;
}

constexpr uint8_t swap_cols(uint8_t mask, uint32_t c1, uint32_t c2) noexcept {
    if (c1 == c2) return mask;
    if (c1 > c2) {
        const uint32_t tmp = c1;
        c1 = c2;
        c2 = tmp;
    }
    if (c1 == 0 && c2 == 1) {
        return static_cast<uint8_t>((mask & 0xc3u) | ((mask & 0x0cu) << 2) | ((mask & 0x30u) >> 2));
    }
    if (c1 == 1 && c2 == 2) {
        return static_cast<uint8_t>((mask & 0x99u) | ((mask & 0x22u) << 1) | ((mask & 0x44u) >> 1));
    }
    // c1 == 0 && c2 == 2
    return static_cast<uint8_t>((mask & 0xa5u) | ((mask & 0x0au) << 3) | ((mask & 0x50u) >> 3));
}

constexpr bool depends_on(uint8_t mask, uint32_t col) noexcept {
    return mask != flip_col(mask, col);
}

constexpr uint8_t restrict_eq(uint8_t mask, uint32_t keep_col, uint32_t dup_col) noexcept {
    if (keep_col == dup_col) return mask;
    if (keep_col > dup_col) {
        const uint32_t tmp = keep_col;
        keep_col = dup_col;
        dup_col = tmp;
    }
    if (keep_col == 0 && dup_col == 1) {
        const uint8_t lo = static_cast<uint8_t>(mask & 0x03u);
        const uint8_t hi = static_cast<uint8_t>(mask & 0xc0u);
        return static_cast<uint8_t>(lo | (lo << 2) | hi | (hi >> 2));
    }
    if (keep_col == 0 && dup_col == 2) {
        const uint8_t lo = static_cast<uint8_t>(mask & 0x05u);
        const uint8_t hi = static_cast<uint8_t>(mask & 0xa0u);
        return static_cast<uint8_t>(lo | (lo << 1) | hi | (hi >> 1));
    }
    // keep_col == 1 && dup_col == 2
    const uint8_t even = static_cast<uint8_t>(mask & 0x11u);
    const uint8_t odd = static_cast<uint8_t>(mask & 0x88u);
    return static_cast<uint8_t>(even | (even << 1) | odd | (odd >> 1));
}

constexpr uint8_t find_var_mask(const int32_t* vars, uint32_t nv, int32_t v) noexcept {
    for (uint32_t k = 0; k < nv; ++k) {
        if (vars[k] == v) return kVarMask[k];
    }
    return 0;
}

constexpr uint8_t expand_to_frame(const TruthTable3& sub, const int32_t* uvars, uint32_t nu) noexcept {
    switch (sub.nvars) {
        case 0:
            return (sub.mask & 1u) ? uint8_t{0xffu} : uint8_t{0x00u};
        case 1: {
            const uint8_t x = find_var_mask(uvars, nu, sub.label[0]);
            return (sub.mask & 0x80u) ? x : static_cast<uint8_t>(~x);
        }
        case 2: {
            const uint8_t x0 = find_var_mask(uvars, nu, sub.label[0]);
            const uint8_t x1 = find_var_mask(uvars, nu, sub.label[1]);
            const uint8_t nx0 = static_cast<uint8_t>(~x0);
            const uint8_t nx1 = static_cast<uint8_t>(~x1);
            const uint8_t m = sub.mask;
            uint8_t res = 0;
            if (m & 0x01u) res |= static_cast<uint8_t>(nx0 & nx1);
            if (m & 0x04u) res |= static_cast<uint8_t>(nx0 & x1);
            if (m & 0x10u) res |= static_cast<uint8_t>(x0 & nx1);
            if (m & 0x40u) res |= static_cast<uint8_t>(x0 & x1);
            return res;
        }
        default:
            // All 3 sorted variables of `sub` are in `uvars` with nu <= 3, so frames match exactly.
            return sub.mask;
    }
}

constexpr void push_unique_var(std::array<int32_t, 6>& vars, uint32_t& count, int32_t v) noexcept {
    for (uint32_t i = 0; i < count; ++i) {
        if (vars[i] == v) return;
    }
    vars[count++] = v;
}

bool compose_general(const TruthTable3& f,
                     const TruthTable3* sub0,
                     const TruthTable3* sub1,
                     TruthTable3& out) noexcept {
    if (f.nvars != 2) return false;
    std::array<int32_t, 6> uvars{};
    uint32_t nu = 0;
    if (sub0) {
        for (uint32_t i = 0; i < sub0->nvars; ++i) push_unique_var(uvars, nu, sub0->label[i]);
    } else {
        push_unique_var(uvars, nu, f.label[0]);
    }
    if (sub1) {
        for (uint32_t i = 0; i < sub1->nvars; ++i) push_unique_var(uvars, nu, sub1->label[i]);
    } else {
        push_unique_var(uvars, nu, f.label[1]);
    }
    if (nu > 3) return false;

    // Sorting network for at most 3 elements.
    if (nu >= 2 && uvars[1] < uvars[0]) std::swap(uvars[0], uvars[1]);
    if (nu == 3) {
        if (uvars[2] < uvars[1]) std::swap(uvars[1], uvars[2]);
        if (uvars[1] < uvars[0]) std::swap(uvars[0], uvars[1]);
    }

    const uint8_t m0 = sub0 ? expand_to_frame(*sub0, uvars.data(), nu)
                            : find_var_mask(uvars.data(), nu, f.label[0]);
    const uint8_t m1 = sub1 ? expand_to_frame(*sub1, uvars.data(), nu)
                            : find_var_mask(uvars.data(), nu, f.label[1]);
    const uint8_t nm0 = static_cast<uint8_t>(~m0);
    const uint8_t nm1 = static_cast<uint8_t>(~m1);

    const uint8_t fm = f.mask;
    uint8_t rmask = 0;
    if (fm & 0x01u) rmask |= static_cast<uint8_t>(nm0 & nm1);
    if (fm & 0x04u) rmask |= static_cast<uint8_t>(nm0 & m1);
    if (fm & 0x10u) rmask |= static_cast<uint8_t>(m0 & nm1);
    if (fm & 0x40u) rmask |= static_cast<uint8_t>(m0 & m1);

    TruthTable3 res;
    res.label = {TruthTable3::kNullVar, TruthTable3::kNullVar, TruthTable3::kNullVar};
    for (uint32_t i = 0; i < nu; ++i) res.label[i] = uvars[i];
    res.nvars = static_cast<uint8_t>(nu);
    res.mask = rmask;
    res.normalize();
    out = res;
    return true;
}

} // namespace

TruthTable3 TruthTable3::make_binary(uint8_t tt8, int32_t lit0, int32_t lit1) noexcept {
    TruthTable3 t{{lit0, lit1, kNullVar}, 2, tt8};
    t.normalize2();
    return t;
}

TruthTable3 TruthTable3::make_ternary(uint8_t tt8, int32_t lit0, int32_t lit1, int32_t lit2) noexcept {
    TruthTable3 t{{lit0, lit1, lit2}, 3, tt8};
    t.normalize3();
    return t;
}

void TruthTable3::normalize2() noexcept {
    nvars = 2;
    label[2] = kNullVar;
    if (lit_neg(label[0])) mask = flip_col(mask, 0);
    if (lit_neg(label[1])) mask = flip_col(mask, 1);
    label[0] = lit_var(label[0]);
    label[1] = lit_var(label[1]);
    if (label[0] == label[1]) {
        mask = restrict_eq(mask, 0, 1);
        label[1] = kNullVar;
    } else if (label[0] > label[1]) {
        mask = swap_cols(mask, 0, 1);
        std::swap(label[0], label[1]);
    }
    // Expand/normalize constant column 2 from column 0/1
    mask = static_cast<uint8_t>((mask & 0xaa) | ((mask & 0xaa) >> 1));
    normalize();
}

void TruthTable3::normalize3() noexcept {
    nvars = 3;
    for (uint32_t c = 0; c < 3; ++c) {
        if (lit_neg(label[c])) mask = flip_col(mask, c);
        label[c] = lit_var(label[c]);
    }
    if (label[0] == label[1]) {
        mask = restrict_eq(mask, 0, 1);
        label[1] = kNullVar;
    }
    if (label[0] == label[2] && label[2] != kNullVar) {
        mask = restrict_eq(mask, 0, 2);
        label[2] = kNullVar;
    }
    if (label[1] != kNullVar && label[1] == label[2]) {
        mask = restrict_eq(mask, 1, 2);
        label[2] = kNullVar;
    }
    // Canonicalize order (valid labels < kNullVar sentinel treated as infinity)
    auto less_lbl = [](int32_t a, int32_t b) noexcept {
        if (a == kNullVar) return false;
        if (b == kNullVar) return true;
        return a < b;
    };
    if (less_lbl(label[1], label[0])) { mask = swap_cols(mask, 0, 1); std::swap(label[0], label[1]); }
    if (less_lbl(label[2], label[1])) { mask = swap_cols(mask, 1, 2); std::swap(label[1], label[2]); }
    if (less_lbl(label[1], label[0])) { mask = swap_cols(mask, 0, 1); std::swap(label[0], label[1]); }
    normalize();
}

void TruthTable3::normalize() noexcept {
    // Drop any irrelevant columns while keeping remaining columns sorted ascending.
    for (uint32_t c = 0; c < 3; ++c) {
        if (label[c] == kNullVar || !depends_on(mask, c)) {
            label[c] = kNullVar;
        }
    }
    // Compact non-null columns to the front, preserving column semantics.
    uint32_t dst = 0;
    for (uint32_t c = 0; c < 3; ++c) {
        if (label[c] != kNullVar) {
            if (dst != c) {
                mask = swap_cols(mask, dst, c);
                std::swap(label[dst], label[c]);
            }
            ++dst;
        }
    }
    nvars = dst;
    for (uint32_t c = dst; c < 3; ++c) label[c] = kNullVar;
    if (nvars == 0) {
        mask = (mask & 1u) ? 0xff : 0x00;
    } else if (nvars == 1) {
        mask = (mask & 0x80u) ? 0xf0 : 0x0f;
    } else if (nvars == 2) {
        // Ensure bit 2k and 2k+1 agree using column 2 invariance
        mask = static_cast<uint8_t>((mask & 0xaa) | ((mask & 0xaa) >> 1));
    }
}

int32_t TruthTable3::to_encoded_lit() const noexcept {
    if (nvars != 1) return kNullVar;
    return encode_lit(label[0], mask == 0x0f);
}

bool TruthTable3::compose_left(const TruthTable3& f, const TruthTable3& g, TruthTable3& out) noexcept {
    return compose_general(f, &g, nullptr, out);
}

bool TruthTable3::compose_right(const TruthTable3& f, const TruthTable3& h, TruthTable3& out) noexcept {
    return compose_general(f, nullptr, &h, out);
}

bool TruthTable3::compose_both(const TruthTable3& f, const TruthTable3& g, const TruthTable3& h,
                               TruthTable3& out) noexcept {
    return compose_general(f, &g, &h, out);
}

} // namespace helix
