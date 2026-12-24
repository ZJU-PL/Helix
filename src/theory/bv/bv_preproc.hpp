#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

class BvRewriter;

enum class PreprocResult : uint8_t {
    NO_CHANGE = 0,
    CHANGED = 1,
    UNSAT = 2,
};

// Word-level and Boolean preprocessing passes executed before bit-blasting on level-0
// non-core assertion batches.
class BvPreproc {
public:
    using SubstMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;
    using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;

    // Pass 0 (intro_pow2):
    // In strictly positive top-level conjunctions, rewrite `(= (bvand a b) 0)` when
    // `a - b == 1` (or `b - a == 1`) mod 2^w (w >= 2) into `(= x (bvshl 1 sk))` with a
    // fresh internal bit-vector variable `sk`.
    static bool apply_intro_pow2(Theory& th,
                                 BvRewriter& rewriter,
                                 std::vector<Term*>& assertions,
                                 const std::vector<bool>& skip_assert,
                                 const std::vector<bool>* is_subst_def = nullptr,
                                 TerminationRequest* term_req = nullptr);

    // Beta-reduce any `(select (lambda ((x S)) body) idx)` array lambda applications.
    static bool apply_elim_lambda(Theory& th,
                                  std::vector<Term*>& assertions,
                                  const std::vector<bool>& skip_assert,
                                  const std::vector<bool>* is_subst_def = nullptr,
                                  TerminationRequest* term_req = nullptr);

    // Opt-in (`:pp-elim-bvudiv`, default false): replace ground `bvudiv`/`bvurem` with
    // fresh quotient/remainder variables constrained by exact unsigned division axioms.
    static bool apply_elim_udiv(Theory& th,
                                std::vector<Term*>& assertions,
                                const std::vector<bool>& skip_assert,
                                const std::vector<bool>* is_subst_def = nullptr,
                                TerminationRequest* term_req = nullptr);

    // Concat & slice variable substitution:
    //   - `(= (concat v1 ... vk) rhs)` with distinct unsubstituted 0-arity BV vars
    //   - `(= (concat const v) const)` / `(= (concat v const) const)`
    //   - `(= (zero_extend k v) const)` / `(= (sign_extend k v) const)`
    //   - Full disjoint slice reconstruction `(= ((_ extract hi lo) v) rhs)` covering [0, w-1]
    static PreprocResult apply_concat_slice_subst(Theory& th,
                                                  BvRewriter& rewriter,
                                                  std::vector<Term*>& assertions,
                                                  const std::vector<bool>& skip_assert,
                                                  const std::vector<bool>& is_subst_def,
                                                  SubstMap& subst_map,
                                                  std::vector<Term*>& subst_undo,
                                                  TermSet& declared_consts,
                                                  TerminationRequest* term_req = nullptr);

    // Pass 1 (embedded_constraints):
    // For every top-level asserted non-constant formula `a` (or `(not a)`),
    // substitute `a -> true` (or `a -> false`) inside all other assertions
    // (skipping `a` itself and avoiding self-cycles).
    static bool apply_embedded_constraints(Theory& th,
                                           std::vector<Term*>& assertions,
                                           const std::vector<bool>& skip_assert,
                                           const std::vector<bool>* is_subst_def = nullptr,
                                           TerminationRequest* term_req = nullptr);

    // Pass 2 (skeleton_preproc):
    // Builds a propositional skeleton AIG (treating BV/UF/Array atoms as Boolean leaves),
    // runs CaDiCaL simplify(), and harvests fixed unit literals back as implied assertions.
    // Returns true if the propositional skeleton alone proved UNSAT.
    static bool apply_skeleton_preproc(Theory& th,
                                       std::vector<Term*>& assertions,
                                       const std::vector<bool>& skip_assert,
                                       std::string_view backend,
                                       const std::vector<bool>* is_subst_def = nullptr,
                                       TermSet* out_seen_backbone = nullptr,
                                       TerminationRequest* term_req = nullptr);
    // Pass 3 (bv_order_prop):
    // Unconditional word-level BV partial-order propagation over constants, min/max ITEs,
    // general ITEs, and select-over-store chains. Rewrites unconditionally valid/invalid
    // bvule/bvult/bvugt/bvuge (and signed counterparts) to true/false.
    static bool apply_bv_order_prop(Theory& th,
                                    std::vector<Term*>& assertions,
                                    const std::vector<bool>& skip_assert,
                                    const std::vector<bool>* is_subst_def = nullptr,
                                    TerminationRequest* term_req = nullptr);

    // Pass 4 (cond_swap_elim):
    // Rewrites membership checks over conditional-swap pairs:
    //   (t != ite(c, u, v)) /\ (t != ite(c, v, u))  <==>  (t != u) /\ (t != v)
    // and the dual disjunction over equalities.
    static bool apply_cond_swap_elim(Theory& th,
                                     std::vector<Term*>& assertions,
                                     const std::vector<bool>& skip_assert,
                                     const std::vector<bool>* is_subst_def = nullptr,
                                     TerminationRequest* term_req = nullptr);

    // Pass 5 (ripple_carry_elim):
    // Recognizes word-level ripple-carry full-adder recurrences (width w >= 2):
    //   sum  = a ^ b ^ c
    //   cout = maj(a, b, c)  [(a&b)|(a&c)|(b&c) or (a&b)|(c&(a^b))]
    //   c    = concat(cout[w-2:0], c0)  (directly or via extract slices + var aliases)
    // Replaces the sum equality with `sum = bvadd(a, b, zero_extend(w-1, c0))`,
    // elides the carry-recurrence equalities, and records exact closed-form
    // substitutions for `c`, its aliases, and `cout` for model reconstruction.
    static bool apply_ripple_carry_elim(Theory& th,
                                        std::vector<Term*>& assertions,
                                        std::vector<bool>& skip_assert,
                                        const std::vector<bool>* is_subst_def,
                                        SubstMap& subst_map,
                                        std::vector<Term*>& subst_undo,
                                        TermSet& declared_consts,
                                        TerminationRequest* term_req = nullptr);

    // Pass 6 (shifted_interval_prop):
    // Collects top-level unsigned bounds `lo <= expr <= hi` (on any BV term `expr`) and
    // proves non-wrapping of `(c0 + base) mod 2^w` either from `c0 <= lo <= hi < 2^w`
    // or from an unconditional unsigned upper bound `c0 + max_u(base) < 2^w`.
    // Rewrites comparisons between `expr` and constants anywhere in active assertions:
    //   - folds comparisons provably true/false outside [lo, hi] (preserving defining bounds)
    //   - translates `(c0 + base) ⋈ k` into `base ⋈ (k - c0)` when non-wrapping.
    // Returns UNSAT if top-level unsigned bounds on the same term are empty.
    static PreprocResult apply_shifted_interval_prop(Theory& th,
                                                     std::vector<Term*>& assertions,
                                                     const std::vector<bool>& skip_assert,
                                                     const std::vector<bool>* is_subst_def = nullptr,
                                                     TerminationRequest* term_req = nullptr);
};

} // namespace helix::bv
