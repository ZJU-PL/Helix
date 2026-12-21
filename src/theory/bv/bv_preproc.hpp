#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <string_view>
#include <unordered_set>
#include <vector>

namespace helix::bv {

class BvRewriter;

// Bitwuzla/cvc5-inspired preprocessing passes executed before bit-blasting on level-0
// non-core assertion batches (intro_pow2 + embedded_constraints + propositional skeleton_preproc).
class BvPreproc {
public:
    // Pass 0 (cvc5 bv-intro-pow2):
    // In strictly positive top-level conjunctions, rewrite `(= (bvand a b) 0)` when
    // `a - b == 1` (or `b - a == 1`) mod 2^w (w >= 2) into `(= x (bvshl 1 sk))` with a
    // fresh internal bit-vector variable `sk` (exact equisatisfiability, preserving models
    // on all user variables since `bvshl 1 w == 0`).
    static bool apply_intro_pow2(Theory& th,
                                 BvRewriter& rewriter,
                                 std::vector<Term*>& assertions,
                                 const std::vector<bool>& skip_assert,
                                 TerminationRequest* term_req = nullptr);

    // Pass 1 (Bitwuzla embedded_constraints):
    // For every top-level asserted non-constant formula `a` (or `(not a)`),
    // substitute `a -> true` (or `a -> false`) inside all other assertions
    // (skipping `a` itself and avoiding self-cycles). Returns true if any change occurred.
    static bool apply_embedded_constraints(Theory& th,
                                           std::vector<Term*>& assertions,
                                           const std::vector<bool>& skip_assert,
                                           TerminationRequest* term_req = nullptr);

    // Pass 2 (Bitwuzla skeleton_preproc):
    // Builds a propositional skeleton AIG (treating BV/UF/Array atoms as Boolean leaves),
    // runs CaDiCaL simplify(), and harvests fixed unit literals back as implied assertions.
    // Returns true if the propositional skeleton alone proved UNSAT.
    static bool apply_skeleton_preproc(Theory& th,
                                       std::vector<Term*>& assertions,
                                       const std::vector<bool>& skip_assert,
                                       std::string_view backend,
                                       TerminationRequest* term_req = nullptr);
};

} // namespace helix::bv
