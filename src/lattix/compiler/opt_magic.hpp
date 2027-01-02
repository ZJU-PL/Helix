#pragma once

#include "hir.hpp"

namespace lattix::compiler {

// Phase 2 Pass 2: Query-driven Magic Sets demand rewriting.
// When `hir.queries` is non-empty, adorns derived (IDB) predicates top-down from
// query declarations, synthesizes `magic_<rel>_<bf>` seed & demand rules, and
// guards adorned rules so only query-relevant facts are derived while preserving
// exact query relation output.
// Returns true if Magic Sets rewrote the program, false if it was a no-op.
bool apply_magic_sets(HirProgram& hir);

} // namespace lattix::compiler
