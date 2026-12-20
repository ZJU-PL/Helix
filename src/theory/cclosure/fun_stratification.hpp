#pragma once

#include "logic/sort.hpp"

#include <cstdint>
#include <unordered_map>

namespace helix {

// Computes stratification levels and small exact finite cardinalities for array/function sorts.
//
// Stratification levels:
//   - flevel(atomic sort) = 0
//   - flevel(Array I E)   = 1 + max(flevel(I), flevel(E))
//
// Processing array variables/disequalities in strictly increasing flevel ensures
// finite-domain higher-order arrays such as (Array (Array Bool Bool) T) settle
// their index domain before extensionality runs on the outer array sort.
class SortLevelTable {
public:
    uint32_t level(const Sort* s);

    // Returns exact cardinality when 1 <= |S| <= max_card; returns 0 if infinite or > max_card.
    uint64_t finite_cardinality(const Sort* s, uint64_t max_card = 16);

    void clear();

private:
    std::unordered_map<const Sort*, uint32_t> level_cache_;
    std::unordered_map<const Sort*, uint64_t> card_cache_;
};

} // namespace helix
