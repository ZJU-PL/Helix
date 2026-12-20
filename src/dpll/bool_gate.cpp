#include "dpll/bool_gate.hpp"

#include <algorithm>
#include <array>

namespace helix {

namespace {

uint8_t flip_col(uint8_t mask, uint32_t col) noexcept {
    // col 0: swap bits 0..3 with 4..7; col 1: swap (0,1,4,5) with (2,3,6,7); col 2: swap even/odd.
    switch (col) {
        case 0: return static_cast<uint8_t>(((mask & 0x0fu) << 4) | ((mask & 0xf0u) >> 4));
        case 1: return static_cast<uint8_t>(((mask & 0x33u) << 2) | ((mask & 0xccu) >> 2));
        case 2: return static_cast<uint8_t>(((mask & 0x55u) << 1) | ((mask & 0xaau) >> 1));
    }
    return mask;
}

uint8_t swap_cols(uint8_t mask, uint32_t c1, uint32_t c2) noexcept {
    if (c1 == c2) return mask;
    uint8_t res = 0;
    for (uint32_t idx = 0; idx < 8; ++idx) {
        uint32_t b0 = (idx >> 2) & 1u;
        uint32_t b1 = (idx >> 1) & 1u;
        uint32_t b2 = idx & 1u;
        uint32_t bits[3] = {b0, b1, b2};
        std::swap(bits[c1], bits[c2]);
        uint32_t nidx = (bits[0] << 2) | (bits[1] << 1) | bits[2];
        if ((mask >> idx) & 1u) res |= static_cast<uint8_t>(1u << nidx);
    }
    return res;
}

bool depends_on(uint8_t mask, uint32_t col) noexcept {
    return mask != flip_col(mask, col);
}

uint8_t restrict_eq(uint8_t mask, uint32_t keep_col, uint32_t dup_col) noexcept {
    uint8_t res = 0;
    for (uint32_t idx = 0; idx < 8; ++idx) {
        uint32_t bits[3] = {(idx >> 2) & 1u, (idx >> 1) & 1u, idx & 1u};
        bits[dup_col] = bits[keep_col];
        uint32_t src = (bits[0] << 2) | (bits[1] << 1) | bits[2];
        if ((mask >> src) & 1u) res |= static_cast<uint8_t>(1u << idx);
    }
    return res;
}

uint8_t eval_table(const TruthTable3& t, const int32_t* vars, uint32_t nv, uint32_t assign) noexcept {
    uint32_t idx = 0;
    for (uint32_t c = 0; c < t.nvars; ++c) {
        uint32_t bit = 0;
        for (uint32_t k = 0; k < nv; ++k) {
            if (vars[k] == t.label[c]) {
                bit = (assign >> (nv - 1 - k)) & 1u;
                break;
            }
        }
        idx = (idx << 1) | bit;
    }
    if (t.nvars == 1) idx <<= 2;
    else if (t.nvars == 2) idx <<= 1;
    return static_cast<uint8_t>((t.mask >> idx) & 1u);
}

void push_unique_var(std::array<int32_t, 6>& vars, uint32_t& count, int32_t v) noexcept {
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
    std::sort(uvars.begin(), uvars.begin() + nu);

    TruthTable3 res;
    res.nvars = nu;
    res.label = {TruthTable3::kNullVar, TruthTable3::kNullVar, TruthTable3::kNullVar};
    for (uint32_t i = 0; i < nu; ++i) res.label[i] = uvars[i];
    res.mask = 0;

    for (uint32_t a = 0; a < (1u << nu); ++a) {
        uint8_t b0 = sub0 ? eval_table(*sub0, uvars.data(), nu, a)
                          : [&]() -> uint8_t {
                              for (uint32_t k = 0; k < nu; ++k) {
                                  if (uvars[k] == f.label[0]) {
                                      return static_cast<uint8_t>((a >> (nu - 1 - k)) & 1u);
                                  }
                              }
                              return 0;
                          }();
        uint8_t b1 = sub1 ? eval_table(*sub1, uvars.data(), nu, a)
                          : [&]() -> uint8_t {
                              for (uint32_t k = 0; k < nu; ++k) {
                                  if (uvars[k] == f.label[1]) {
                                      return static_cast<uint8_t>((a >> (nu - 1 - k)) & 1u);
                                  }
                              }
                              return 0;
                          }();
        uint8_t fv = static_cast<uint8_t>((f.mask >> ((b0 << 2) | (b1 << 1))) & 1u);
        if (fv) {
            uint32_t shifted = a << (3u - nu);
            if (nu == 3) {
                res.mask |= static_cast<uint8_t>(1u << shifted);
            } else if (nu == 2) {
                res.mask |= static_cast<uint8_t>(0x3u << shifted);
            } else if (nu == 1) {
                res.mask |= static_cast<uint8_t>(0xfu << shifted);
            } else {
                res.mask = 0xff;
            }
        }
    }
    res.normalize();
    out = res;
    return true;
}

} // namespace

TruthTable3 TruthTable3::make_binary(uint8_t tt8, int32_t lit0, int32_t lit1) noexcept {
    TruthTable3 t{2, {lit0, lit1, kNullVar}, tt8};
    t.normalize2();
    return t;
}

TruthTable3 TruthTable3::make_ternary(uint8_t tt8, int32_t lit0, int32_t lit1, int32_t lit2) noexcept {
    TruthTable3 t{3, {lit0, lit1, lit2}, tt8};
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
