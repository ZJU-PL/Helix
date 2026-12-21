#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

class BvRewriter;

enum class GaussResult : uint8_t {
    NO_CHANGE = 0,
    CHANGED = 1,
    UNSAT = 2,
};

// Word-level BV normalization and linear elimination passes:
//   1. Topological BV linear equality & disequality normalization (`normalize_bv_eq`,
//      `normalize_bv_diseq`).
//   2. Common-factor extraction inside BVADD (`factor_bv_add`), multiplicative chain
//      normalization (`normalize_bv_mul`), and bitwise AND chain normalization
//      (`normalize_bv_and`), gated by a bounded local AIG node-count score (with
//      square-multiplier awareness).
//   3. Multi-equation linear BV Gaussian elimination over Z / 2^w Z (`gauss_elim_mod2w`)
//      with odd-pivot modular inversion and 2-adic parity contradiction checks.
class BvNormalize {
public:
    using SubstMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;
    using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;

    static bool normalize_assertions(Theory& th,
                                     BvRewriter& rewriter,
                                     std::vector<Term*>& assertions,
                                     const std::vector<bool>& skip_assert,
                                     const std::vector<bool>* is_subst_def = nullptr,
                                     TerminationRequest* term_req = nullptr);

    // Normalize a single BV equality `(= lhs rhs)` by cancelling common linear summands
    // and moving negative-coefficient terms to the opposite side when beneficial.
    static Term* normalize_bv_eq(Theory& th, Term* eq);

    // Normalize a Boolean / 1-bit BV disequality `a != b` into `a = ~b` when one side is
    // a 0-arity variable or constant, and cancel common additive summands on wider BVs.
    static Term* normalize_bv_diseq(Theory& th, Term* diseq);

    // Factor common non-constant multiplicative factors in a BVADD term, accepting the
    // rewrite only if a bounded local AIG encoding shrinks.
    static Term* factor_bv_add(Theory& th, Term* add_term);

    // Normalize nested BVMUL chains over Z / 2^w Z (fold constants, cancel *1 / *0,
    // group equal factors for square-multiplier encoding), accepting only when smaller.
    static Term* normalize_bv_mul(Theory& th, Term* mul_term);

    // Normalize nested BVAND chains (flatten, fold constants, drop all1/duplicates,
    // collapse x & ~x -> 0), accepting only when strictly simpler.
    static Term* normalize_bv_and(Theory& th, Term* and_term);

    // Multi-equation Gaussian elimination over Z / 2^w Z on top-level BV equalities.
    // Leaves original equations in `assertions` so subsequent rewriting turns every
    // eliminated pivot equation into `true` and preserves any uneliminated rows.
    static GaussResult gauss_elim_mod2w(Theory& th,
                                        BvRewriter& rewriter,
                                        std::vector<Term*>& assertions,
                                        const std::vector<bool>& skip_assert,
                                        const std::vector<bool>& is_subst_def,
                                        SubstMap& subst_map,
                                        std::vector<Term*>& subst_undo,
                                        TermSet& declared_consts,
                                        TerminationRequest* term_req = nullptr);
};

} // namespace helix::bv
