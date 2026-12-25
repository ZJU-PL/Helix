#pragma once

#include "chc/chc_clause.hpp"
#include "logic/rational.hpp"
#include "util/timeout.hpp"

#include <array>
#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::chc {

class PredStore;

enum class ArgRole : uint8_t {
    NonNumeric = 0,
    Unchanged = 1,
    Modified = 2,
};

struct RelLoopInfo {
    uint32_t rel_id = 0;
    uint32_t scc_id = 0;
    bool is_cyclic = false;
    std::vector<ArgRole> arg_roles;
    std::vector<std::pair<uint32_t, uint32_t>> coupled_pairs;
    // Coupled numeric triples (i < j < k) occurring together in constraints or updates.
    std::vector<std::array<uint32_t, 3>> coupled_triples;
    // Constant per-cycle step deltas observed across self-loops and elementary SCC cycles
    // (each vector maps arg_idx -> non-zero rational delta along one cycle).
    std::vector<std::vector<std::pair<uint32_t, Rational>>> cycle_deltas;
};

class LoopDetector {
public:
    static std::vector<RelLoopInfo> analyze(const ChcProblem& prob);
};

// Exact affine equality discovered by Karr-style abstract interpretation:
//   sum_i coeffs[i] * canonical_params[arg_indices[i]] = rhs
struct AffineEquality {
    std::vector<uint32_t> arg_indices;
    std::vector<Rational> coeffs;
    Rational rhs = Rational::zero();
    Term* lhs_expr = nullptr; // Linear combination over canonical_params
    Term* formula = nullptr;  // Canonical equality over canonical_params
};

struct RelAffineInvariant {
    uint32_t rel_id = 0;
    bool reachable = true; // false => proven unreachable under affine equality abstraction
    std::vector<AffineEquality> equalities;
};

// Karr-style exact affine equality invariant pre-analysis over the rational affine subspace
// lattice (handles facts, self-loops, multi-relation SCCs, and nonlinear multi-body clauses).
class KarrAffineAnalyzer {
public:
    static std::vector<RelAffineInvariant> analyze(const ChcProblem& prob,
                                                   const TimeoutHandler* timeout = nullptr);

    // Export sound inductive invariant formulas per relation (ready for Spacer `initial_lemmas`
    // and CEGAR `initial_preds`). When `include_unreachable_false` is true, relations proven
    // unreachable receive `false`.
    static std::unordered_map<uint32_t, std::vector<Term*>> export_invariants(
        const ChcProblem& prob,
        const std::vector<RelAffineInvariant>& invariants,
        bool include_unreachable_false = false);

    // Run Karr analysis and seed discovered affine equalities into `store`.
    // Returns number of predicates newly added.
    static uint32_t mine_predicates(const ChcProblem& prob,
                                    PredStore& store,
                                    const TimeoutHandler* timeout = nullptr);
};

struct NumericTemplate {
    Term* expr = nullptr;    // Int or Real term over rel.canonical_params
    uint32_t cost = 1;       // Lower cost = preferred template
    bool want_upper = true;
    bool want_lower = true;
};

struct BoolTemplate {
    Term* pred = nullptr;    // Bool formula over rel.canonical_params
    uint32_t cost = 1;
};

struct RelTemplates {
    std::vector<NumericTemplate> numeric;
    std::vector<BoolTemplate> boolean;
};

class AbstractionBuilder {
public:
    static std::vector<RelTemplates> build(const ChcProblem& prob,
                                           const std::vector<RelLoopInfo>& loop_info);

    static std::vector<RelTemplates> build(const ChcProblem& prob,
                                           const std::vector<RelLoopInfo>& loop_info,
                                           const std::vector<RelAffineInvariant>& karr_invs);
};

} // namespace helix::chc
