#pragma once

#include "chc/chc_clause.hpp"
#include "logic/rational.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::chc {

class PredStore;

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

// Exact affine transfer map for head numeric args in terms of a body atom's numeric args
// along a Horn clause: head_arg[j] = sum_k c_k * body_arg[k] + offset.
struct AffineTransfer {
    std::unordered_map<uint32_t, std::pair<std::map<uint32_t, Rational>, Rational>> head_exprs;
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

    // Reusable affine transfer & canonical linear expression utilities (used by CEGAR templates).
    static Term* build_canonical_linear_expr(Theory& th,
                                             const RelSym& rs,
                                             std::vector<std::pair<uint32_t, Rational>> terms,
                                             int64_t max_abs_coeff = 64);

    static AffineTransfer extract_clause_affine_transfer(
        Theory& th,
        const ChcProblem& prob,
        const HornClause& c,
        const RelApp& b,
        const std::vector<RelAffineInvariant>* karr_invs = nullptr);

    static AffineTransfer compose_transfers(const AffineTransfer& t1, const AffineTransfer& t2);

    static std::vector<std::pair<uint32_t, Rational>> extract_const_deltas(const AffineTransfer& tf);
};

} // namespace helix::chc
