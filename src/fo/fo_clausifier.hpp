#pragma once

#include "fo/fo_clause.hpp"
#include "fo/fo_proof.hpp"
#include "fo/fo_term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <span>
#include <vector>

namespace helix::fo {

struct FoClausifyOptions {
    bool enable_gve = true;
    bool enable_subterm_abstraction = true;
};

struct FoClausifyResult {
    bool eligible = false;
    bool trivially_unsat = false;
    bool has_theory = false;
    bool has_inductive_sort = false;
    std::vector<std::vector<FoLit>> clauses;
    // Parallel to `clauses`: sorted unique 0-based input assertion indices for UNSAT cores.
    std::vector<std::vector<uint32_t>> clause_origins;
    // Parallel to `clauses` when proof tracing is enabled (empty otherwise).
    std::vector<uint32_t> clause_proof_ids;
    // Populated iff `trivially_unsat` is true.
    std::vector<uint32_t> unsat_origins;
    uint32_t unsat_proof_id = kNoProofStep;
    // Preprocessing arithmetic / abstraction stats.
    uint64_t arith_simplifications = 0;
    uint64_t gve_eliminations = 0;
    uint64_t subterm_abstractions = 0;
    // Indices of seed/goal clauses (ground assertions, negated conjectures, used by SInE).
    std::vector<uint32_t> seed_clauses;
    // Populated iff `has_theory || has_inductive_sort` (zero overhead on pure UF).
    FoTheoryContext theory_ctx;
};

// Translate Helix assertions into first-order clauses (NNF + minimal-arity Skolemization +
// Tseitin CNF + Match desugaring + Bool-arg proxy + sound ADT axioms + theory abstraction
// for Int/Real/BV/Array + arithmetic normalization / GVE / bounded subterm abstraction +
// BCE + acyclic predicate/function definition elimination).
// Strictly UNSAT-sound: accepts UF, UFDT, UFLIA, UFLRA, UFDTLIA, AUFLIA, UFBV
// (rejecting Lambda, String, RegLan, FP, RM, FiniteField).
FoClausifyResult clausify_for_fo(Theory& th,
                                 std::span<Term* const> assertions,
                                 FoTermArena& arena,
                                 TimeoutHandler* timeout = nullptr,
                                 FoClausifyOptions opts = {},
                                 FoProofRecorder* proof = nullptr);

// Vampire-style SInE premise selector (Shell/SineUtils): filters large axiom sets
// from seed clauses using symbol generality and trigger relation.
// Preserves `clause_origins` (and optional `clause_proof_ids`) parallel to `out_filtered`.
// Returns true iff filtering dropped at least one clause (100% sound for UNSAT).
bool apply_sine_filter(const FoTermArena& arena,
                       const std::vector<std::vector<FoLit>>& all_clauses,
                       const std::vector<std::vector<uint32_t>>& all_origins,
                       const std::vector<uint32_t>& seed_indices,
                       std::vector<std::vector<FoLit>>& out_filtered,
                       std::vector<std::vector<uint32_t>>& out_origins,
                       std::vector<uint32_t>& out_seed_indices,
                       double tolerance = 1.8,
                       uint32_t depth_limit = 5,
                       const std::vector<uint32_t>* all_proof_ids = nullptr,
                       std::vector<uint32_t>* out_proof_ids = nullptr);

} // namespace helix::fo
