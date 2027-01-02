#pragma once

#include "mir.hpp"

#include <cstddef>
#include <vector>

namespace lattix::compiler {

// Core Dilworth minimal covering index synthesis via maximum bipartite matching on
// the subset-containment poset of required logical index key-column sets.
//
// Parameters:
//   arity: number of columns in the relation
//   required_key_sets: unordered logical key-column subsets (each subset will be covered
//                      as an exact prefix of some physical column permutation)
//   ordered_prefixes: optional exact ordered prefixes required by WCOJ Leapfrog plans
//
// Returns a CoveringIndexPlan with a minimum-size set of physical column permutations
// (for unordered subsets, provably minimum by Dilworth's theorem) plus any extra
// ordered prefixes needed by WCOJ.
[[nodiscard]] CoveringIndexPlan synthesize_covering_indices(
    std::size_t arity,
    const std::vector<std::vector<std::size_t>>& required_key_sets,
    const std::vector<std::vector<std::size_t>>& ordered_prefixes = {});

// Verify that every required key set is an exact prefix (as a set) of its assigned
// physical permutation, and every physical permutation is a valid bijection of 0..arity-1.
[[nodiscard]] bool verify_covering_plan(
    std::size_t arity,
    const std::vector<std::vector<std::size_t>>& required_key_sets,
    const CoveringIndexPlan& plan);

// Run Phase 2 Pass 1 on all B-Tree-backed relations in `mir`, populating `mir.covering_plans`.
void compute_covering_indices(MirProgram& mir);

} // namespace lattix::compiler
