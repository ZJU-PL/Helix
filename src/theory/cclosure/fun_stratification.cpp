#include "theory/cclosure/fun_stratification.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix {

void SortLevelTable::clear() {
    level_cache_.clear();
    card_cache_.clear();
}

uint32_t SortLevelTable::level(const Sort* s) {
    if (!s) return 0;
    const Sort* rs = s->real_sort();
    if (auto it = level_cache_.find(rs); it != level_cache_.end()) return it->second;
    uint32_t lv = 0;
    if (rs->is_array_sort()) {
        lv = 1u + std::max(level(rs->args()[0]), level(rs->args()[1]));
    }
    level_cache_[rs] = lv;
    return lv;
}

uint64_t SortLevelTable::finite_cardinality(const Sort* s, uint64_t max_card) {
    if (!s || max_card == 0) return 0;
    const Sort* rs = s->real_sort();
    if (auto it = card_cache_.find(rs); it != card_cache_.end()) {
        return it->second <= max_card ? it->second : 0;
    }

    uint64_t card = 0;
    if (rs->is_bool_sort()) {
        card = 2;
    } else if (rs->is_bitvec_sort()) {
        uint32_t w = rs->bitvec_width();
        if (w <= 63) {
            uint64_t c = uint64_t{1} << w;
            if (c <= max_card) card = c;
        }
    } else if (rs->is_array_sort()) {
        uint64_t ic = finite_cardinality(rs->args()[0], max_card);
        uint64_t ec = finite_cardinality(rs->args()[1], max_card);
        if (ic > 0 && ec > 0) {
            uint64_t prod = 1;
            bool ok = true;
            for (uint64_t i = 0; i < ic; ++i) {
                if (ec > 1 && prod > max_card / ec) { ok = false; break; }
                prod *= ec;
            }
            if (ok && prod <= max_card) card = prod;
        }
    }
    if (card > 0) card_cache_[rs] = card;
    return card;
}

} // namespace helix
