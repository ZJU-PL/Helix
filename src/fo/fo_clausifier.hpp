#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_term.hpp"
#include "logic/theory.hpp"

#include <span>
#include <vector>

namespace helix::fo {

struct FoClausifyResult {
    bool eligible = false;
    bool trivially_unsat = false;
    std::vector<std::vector<FoLit>> clauses;
    // Indices of seed/goal clauses (ground assertions, negated conjectures, used by SInE).
    std::vector<uint32_t> seed_clauses;
};

// Translate Helix assertions into first-order clauses (NNF + minimal-arity Skolemization +
// Tseitin CNF + Match desugaring + Bool-arg proxy + sound ADT axioms).
// Strictly UNSAT-sound: accepts UF and UFDT (rejecting Lambda/interpreted numeric/BV/Array/String/FP).
FoClausifyResult clausify_for_fo(Theory& th,
                                 std::span<Term* const> assertions,
                                 FoTermArena& arena);

// Vampire-style SInE premise selector (Shell/SineUtils): filters large axiom sets
// from seed clauses using symbol generality and trigger relation.
// Returns true iff filtering dropped at least one clause (100% sound for UNSAT).
bool apply_sine_filter(const FoTermArena& arena,
                       const std::vector<std::vector<FoLit>>& all_clauses,
                       const std::vector<uint32_t>& seed_indices,
                       std::vector<std::vector<FoLit>>& out_filtered,
                       std::vector<uint32_t>& out_seed_indices,
                       double tolerance = 1.8,
                       uint32_t depth_limit = 5);

} // namespace helix::fo
