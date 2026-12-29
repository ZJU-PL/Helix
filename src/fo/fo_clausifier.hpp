#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <span>
#include <vector>

namespace helix::fo {

struct FoClausifyResult {
    bool eligible = false;
    bool trivially_unsat = false;
    bool has_theory = false;
    std::vector<std::vector<FoLit>> clauses;
    // Parallel to `clauses`: sorted unique 0-based input assertion indices for UNSAT cores.
    std::vector<std::vector<uint32_t>> clause_origins;
    // Populated iff `trivially_unsat` is true.
    std::vector<uint32_t> unsat_origins;
    // Indices of seed/goal clauses (ground assertions, negated conjectures, used by SInE).
    std::vector<uint32_t> seed_clauses;
    // Populated iff `has_theory` is true (zero overhead on pure UF/UFDT).
    FoTheoryContext theory_ctx;
};

// Translate Helix assertions into first-order clauses (NNF + minimal-arity Skolemization +
// Tseitin CNF + Match desugaring + Bool-arg proxy + sound ADT axioms + theory abstraction
// for Int/Real/BV/Array + BCE + acyclic predicate/function definition elimination).
// Strictly UNSAT-sound: accepts UF, UFDT, UFLIA, UFLRA, UFDTLIA, AUFLIA, UFBV
// (rejecting Lambda, String, RegLan, FP, RM, FiniteField).
FoClausifyResult clausify_for_fo(Theory& th,
                                 std::span<Term* const> assertions,
                                 FoTermArena& arena,
                                 TimeoutHandler* timeout = nullptr);

// Vampire-style SInE premise selector (Shell/SineUtils): filters large axiom sets
// from seed clauses using symbol generality and trigger relation.
// Preserves `clause_origins` parallel to `out_filtered`.
// Returns true iff filtering dropped at least one clause (100% sound for UNSAT).
bool apply_sine_filter(const FoTermArena& arena,
                       const std::vector<std::vector<FoLit>>& all_clauses,
                       const std::vector<std::vector<uint32_t>>& all_origins,
                       const std::vector<uint32_t>& seed_indices,
                       std::vector<std::vector<FoLit>>& out_filtered,
                       std::vector<std::vector<uint32_t>>& out_origins,
                       std::vector<uint32_t>& out_seed_indices,
                       double tolerance = 1.8,
                       uint32_t depth_limit = 5);

} // namespace helix::fo
