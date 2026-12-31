#pragma once

#include "fo/fo_term.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace helix::fo {

class FoArithContext;

// First-order literal:
//   - is_eq == true : `lhs = rhs` (positive) or `lhs != rhs` (negative)
//   - is_eq == false: predicate atom `lhs` (positive) or `¬lhs` (negative), rhs == kNullTerm
struct FoLit {
    bool positive = true;
    bool is_eq = true;
    FoTermId lhs = kNullTerm;
    FoTermId rhs = kNullTerm;

    bool operator==(const FoLit& o) const noexcept {
        return positive == o.positive && is_eq == o.is_eq && lhs == o.lhs && rhs == o.rhs;
    }
};

// Compact feature vector for O(1) subsumption pre-filtering (Vampire FV-index style).
struct ClauseFV {
    uint16_t num_lits = 0;
    uint16_t num_pos = 0;
    uint16_t num_neg = 0;
    uint16_t num_eq = 0;
    uint16_t num_pred = 0;
    uint16_t num_ground = 0;
    uint64_t sym_bloom = 0;
};

inline bool fv_subsumes_possible(const ClauseFV& pat, const ClauseFV& tgt) noexcept {
    return pat.num_lits <= tgt.num_lits &&
           pat.num_pos <= tgt.num_pos &&
           pat.num_neg <= tgt.num_neg &&
           pat.num_eq <= tgt.num_eq &&
           pat.num_pred <= tgt.num_pred &&
           pat.num_ground <= tgt.num_ground &&
           (pat.sym_bloom & ~tgt.sym_bloom) == 0ULL;
}

inline bool fv_sub_res_possible(const ClauseFV& pat, const ClauseFV& tgt) noexcept {
    return pat.num_lits >= 2 &&
           pat.num_lits <= tgt.num_lits &&
           (pat.sym_bloom & ~tgt.sym_bloom) == 0ULL;
}

struct FoClause {
    uint32_t id = 0;
    uint32_t age = 0;
    uint32_t weight = 0;
    ClauseFV fv;
    std::vector<FoLit> lits;
    // AVATAR split assertion set (sorted unique component IDs).
    std::vector<uint32_t> splits;
    // Input assertion origin indices (sorted unique 0-based indices into `assertions` for UNSAT cores).
    std::vector<uint32_t> origins;
    // 1-based FoProofRecorder step ID (0 when proof tracing is disabled).
    uint32_t proof_id = 0;
    bool is_active = false;
    bool is_dead = false;
    bool is_frozen = false;
    bool is_backup = false;          // True iff saved as an AVATAR restoration backup (restored at most once)
    bool is_oriented_unit_eq = false;
    uint8_t goal_dist = 255;         // Distance from seed/goal clauses (0 = seed, 255 = background axiom)
    // Indices of eligible literals for generating inferences (selected negative lit or KBO-maximal lits).
    std::vector<uint32_t> eligible_lits;
};

// Canonicalize equality literal orientation (`lhs >= rhs` by KBO or deterministic ID tie-break).
void orient_lit(const FoTermArena& arena, FoLit& lit);

// Destructive Equality Resolution (DER) + tautology elimination + duplicate removal +
// cheap condensation + alpha-normalization of variables to `0, 1, 2, ...`.
// Returns true iff clause is a tautology.
bool normalize_clause_lits(FoTermArena& arena,
                           std::vector<FoLit>& lits,
                           const FoArithContext* arith = nullptr,
                           bool shield_abstraction = false);

// Literal selection strategy for superposition/resolution (all 100% refutationally complete).
enum class FoLitSelection : uint8_t {
    SmartKBO = 0,         // KBO-aware negative selection (avoids KBO-dominated neg eq / all-var neg pred)
    ClassicNeg = 1,       // Classic negative selection (prefers negative predicates)
    HeavyNegAll = 2,      // Heaviest negative literal regardless of eq vs pred (no +100 pred bias)
    PureMaximal = 3,      // Select no negative literal; use all KBO/LPO-maximal literals
};

// Compute clause weight, unit-eq orientation, and eligible inference literals (literal selection + KBO maximal).
// When `smart_selection` is true, avoids selecting strictly KBO-dominated non-ground negative equalities
// and all-variable negative predicates (Vampire SelectMaxLComplexG-style); when false, uses classic
// negative-literal selection (preferred for forward-chaining axioms).
void finalize_clause_meta(const FoTermArena& arena,
                          FoClause& cl,
                          bool smart_selection = true,
                          const FoArithContext* arith = nullptr,
                          bool shield_abstraction = false,
                          FoLitSelection sel_override = FoLitSelection::SmartKBO);

// Compare two literals under KBO multiset extension (exposed for inference maximality checks).
KboOrd lit_kbo_compare(const FoTermArena& arena, const FoLit& a, const FoLit& b);

// Compute compact subsumption feature vector for a literal list.
ClauseFV compute_clause_fv(const FoTermArena& arena, const std::vector<FoLit>& lits) noexcept;

// Fast canonical hash of already-normalized literals for duplicate clause lookup.
uint64_t hash_clause_lits(const std::vector<FoLit>& lits) noexcept;

// Merge two sorted AVATAR split assertion vectors (or sorted origin index vectors).
std::vector<uint32_t> merge_splits(const std::vector<uint32_t>& a, const std::vector<uint32_t>& b);

inline std::vector<uint32_t> merge_origins(const std::vector<uint32_t>& a, const std::vector<uint32_t>& b) {
    return merge_splits(a, b);
}

// Detect extensionality-like clauses (`X = Y ∨ C`, `2 <= |lits| <= 4`, distinct variables `X != Y`).
bool is_extensionality_clause(const FoTermArena& arena, const FoClause& cl, uint32_t& out_eq_idx) noexcept;

// Returns true iff sorted vector `sub` is a subset of sorted vector `sup`.
bool splits_subset(const std::vector<uint32_t>& sub, const std::vector<uint32_t>& sup);

// Check if clause `c1` subsumes `c2` (exists subst `σ` with `c1σ ⊆ c2` as multisets/sets).
// Does NOT check split sets; caller checks `splits_subset(c1.splits, c2.splits)` when required.
bool clause_subsumes(const FoTermArena& arena, const FoClause& c1, const FoClause& c2);

// Apply unification substitution `subst` to every literal in `lits`.
std::vector<FoLit> apply_subst_lits(FoTermArena& arena, const std::vector<FoLit>& lits, const FoSubst& subst);

std::string lit_to_string(const FoTermArena& arena, const FoLit& lit);
std::string clause_to_string(const FoTermArena& arena, const FoClause& cl);

} // namespace helix::fo
