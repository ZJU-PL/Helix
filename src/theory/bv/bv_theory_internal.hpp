#pragma once

#include "convert/lambda_lift.hpp"
#include "logic/term.hpp"

#include <cstdint>
#include <string>
#include <string_view>

namespace helix::bv::bv_detail {

inline bool is_opaque_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return !rs->is_bool_sort() && !rs->is_bitvec_sort()
        && !rs->is_fp_sort() && !rs->is_rm_sort();
}

inline bool is_supported_array_lambda(const Term* t) {
    if (!t || !t->is_lambda()) return false;
    const auto* lm = t->as_lambda();
    if (lm->variables().size() != 1) return false;
    if (!t->sort() || !t->sort()->real_sort()->is_array_sort()) return false;
    if (!t->free_vars().empty()) return false;
    return !term_contains_lambda(lm->subterm());
}

inline uint32_t parse_index_u32(std::string_view s) {
    return static_cast<uint32_t>(std::stoul(std::string(s)));
}

// Deterministic non-zero, non-all-ones default for unblasted 0-arity BV symbols (w >= 32)
// so deferred store indices do not spuriously collide with SAT phase-0 / phase-1 defaults.
inline uint64_t unblasted_bv_const_val(const FunctionSymbol* fn, uint32_t w) noexcept {
    if (w < 32) return 0ULL;
    uint64_t h = static_cast<uint64_t>(fn->hash_code()) * 0x9e3779b97f4a7c15ULL;
    h ^= h >> 33;
    h |= 1ULL;
    if (w < 64) {
        uint64_t mask = (1ULL << w) - 1ULL;
        h &= mask;
        if (h == 0ULL || h == mask) h = 3ULL;
    }
    return h;
}

} // namespace helix::bv::bv_detail
