#pragma once

#include "mir.hpp"

#include <string>
#include <vector>

namespace lattix::compiler {

// Hypergraph acyclicity check via Graham-Yu-Ozsoyoglu (GYO) reduction.
// Each hyperedge is a list of variable names participating in an equi-join atom.
// Returns true iff the join hypergraph contains a cycle (e.g. triangles, 4-cliques, cycles).
[[nodiscard]] bool is_cyclic_join_hypergraph(const std::vector<std::vector<std::string>>& hyperedges);

// Phase 2 Pass 3A: Selectivity-based join clause reordering (preserving for/if/let/agg dependencies).
void reorder_mir_joins(MirProgram& mir);

// Phase 2 Pass 3B: WCOJ Leapfrog Triejoin planner for cyclic multi-way equi-joins
// over B-Tree-indexed relations (runs when `mir.config.wcoj` is true).
void plan_mir_wcoj(MirProgram& mir);

// Phase 2 Pass 3C: SCC common-prefix loop fusion (Subplan CSE).
void fuse_scc_common_prefixes(MirProgram& mir);

// Convenience entry point executing all Phase 2 Pass 3 sub-passes in order
// (join reordering -> WCOJ planning -> SCC prefix fusion) and refreshing indices.
void optimize_mir_join_and_wcoj(MirProgram& mir);

} // namespace lattix::compiler
