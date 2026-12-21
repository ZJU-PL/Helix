#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <vector>

namespace helix::bv {

class BvRewriter;

// Lightweight word-level normalization pass inspired by PassNormalize:
//   1. Topological BV linear equality normalization (cancels common summands across
//      bvadd/bvsub/bvneg/bvmul-by-const and moves negative terms across `=`).
//   2. Common-factor extraction inside BVADD (`a*b + a*c -> a*(b + c)`) gated by
//      a bounded local AIG node-count score (AigScore) so shared or bit-shift cases
//      never regress.
class BvNormalize {
public:
    static bool normalize_assertions(Theory& th,
                                     BvRewriter& rewriter,
                                     std::vector<Term*>& assertions,
                                     const std::vector<bool>& skip_assert,
                                     TerminationRequest* term_req = nullptr);

    // Normalize a single BV equality `(= lhs rhs)` by cancelling common linear summands
    // and moving negative-coefficient terms to the opposite side when beneficial.
    static Term* normalize_bv_eq(Theory& th, Term* eq);

    // Factor common non-constant multiplicative factors in a BVADD term, accepting the
    // rewrite only if a bounded local AIG encoding shrinks (or folds to a constant).
    static Term* factor_bv_add(Theory& th, Term* add_term);
};

} // namespace helix::bv
