#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <unordered_set>
#include <vector>

namespace helix {

// Direct branch-clause flattener for nested non-Boolean ITE terms.
//
// For `(ite c1 (ite c2 a b) d)`, emits branch entries:
//   (c1, c2) => a
//   (c1, ~c2) => b
//   (~c1) => d
// pruning dead branches where a condition is constant or contradicts an ancestor.
struct IteBranch {
    // Pair (cond_term, required_truth_value). Clause is (\/_i (cond_i != req_i)) \/ (proxy = leaf).
    std::vector<std::pair<Term*, bool>> conds;
    Term* leaf = nullptr;
};

// Returns true if `root` was successfully flattened into `out_branches` within `max_branches`
// and without crossing any term marked in `shared_terms` (may be null).
bool flatten_nested_ite(Theory& th,
                        Term* root,
                        const std::unordered_set<Term*, TermPtrHash, TermPtrEq>* shared_terms,
                        std::vector<IteBranch>& out_branches,
                        size_t max_branches = 32);

} // namespace helix
