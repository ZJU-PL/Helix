#pragma once

#include "theory/strings/sft_solver.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace helix::strings {

// Symbolic NFA transition over a CharSet on [0, kMaxCodePoint].
struct SymNfaEdge {
    uint32_t src = 0;
    uint32_t dst = 0;
    CharSet chars;
};

// Lightweight symbolic NFA used by both KmpSft pre-image extraction and CHC(Strings)
// automata learning / verification.
struct SymNfa {
    uint32_t num_states = 0;
    uint32_t start_state = 0;
    std::vector<uint8_t> accepting;
    std::vector<SymNfaEdge> edges;
};

// Shared AST node counter bounded at `limit + 1`.
uint32_t estimate_re_nodes(const SymbolicDerive& derive, ReId r, uint32_t limit);

// Trim `nfa` to reachable & co-reachable states and run min-(in*out) Arden state elimination.
// Returns kReNone if the trimmed language is empty, kInvalidRe if state/node budgets are exceeded.
ReId sym_nfa_to_regex(const SymNfa& nfa,
                      SymbolicDerive& derive,
                      uint32_t max_states = 20,
                      uint32_t max_re_nodes = 96);

// BFS shortest concrete witness in L(nfa), choosing nice characters via SymbolicDerive::pick_nice_char.
// Returns std::nullopt if L(nfa) is empty.
std::optional<UString> sym_nfa_find_witness(const SymNfa& nfa);

// Result of an exact symbolic language/transducer inclusion query.
struct InclusionWitnessResult {
    enum class Status : uint8_t {
        Included = 0,       // Proven inclusion holds
        Counterexample = 1, // Shortest concrete violating tuple in `witnesses`
        Unknown = 2,        // Product state / edge / derivative budget exceeded
    };

    Status status = Status::Unknown;
    std::vector<UString> witnesses;
};

// Checks L(src_re) <= T^{-1}(L(dst_re)) by BFS over (sft_q, src_re_d, bad_dst_d),
// where bad_dst = dst_guard_re \cap ~dst_re.
// Returns Counterexample with witnesses = {w, T(w)} without extracting T^{-1} as a regex.
InclusionWitnessResult check_sft_inclusion(
    const KmpSft& sft,
    SymbolicDerive& derive,
    ReId src_re,
    ReId dst_re,
    uint32_t max_product_states = 4096,
    ReId dst_guard_re = kReAll);

// Checks (L(a_re) . L(b_re)) \cap L(guard_re) <= L(dst_re).
// Returns Counterexample with witnesses = {wa, wb, wa ++ wb}.
InclusionWitnessResult check_concat_inclusion(
    SymbolicDerive& derive,
    ReId a_re,
    ReId b_re,
    ReId guard_re,
    ReId dst_re,
    uint32_t max_product_states = 4096);

// One variable segment r_i in a linear contextual rewrite rule:
//   LHS: r_0 ++ lhs_lits[0] ++ r_1 ++ ... ++ lhs_lits[k-1] ++ r_k
//   RHS: r_0 ++ rhs_lits[0] ++ r_1 ++ ... ++ rhs_lits[k-1] ++ r_k
// Each r_i satisfies r_i in L(seg_re). Setting on_lhs/on_rhs = false allows a segment
// to appear on only one side (e.g., nondeterministic deletion/insertion/replacement).
struct RewriteSegSpec {
    ReId seg_re = kReAll;
    bool on_lhs = true;
    bool on_rhs = true;
};

// Checks whether for all segments r_0..r_k with r_i in L(segs[i].seg_re),
//   LHS(r) in L(src_re) /\ RHS(r) in L(dst_guard_re)  ==>  RHS(r) in L(dst_re).
// Returns Counterexample with witnesses = {X, Y} where X = LHS(r), Y = RHS(r).
InclusionWitnessResult check_rewrite_inclusion(
    SymbolicDerive& derive,
    ReId src_re,
    std::span<const RewriteSegSpec> segs,
    std::span<const UString> lhs_lits,
    std::span<const UString> rhs_lits,
    ReId dst_re,
    uint32_t max_product_states = 4096,
    ReId dst_guard_re = kReAll);

// Checks whether for all x in L(guard_re),
//   (lhs_pre ++ x ++ lhs_suf) in L(src_re) ==> (rhs_pre ++ x ++ rhs_mid ++ x ++ rhs_suf) in L(dst_re)
// via exact BFS over the reachable transition monoid of the candidate DFA(s).
// Returns Counterexample with witnesses = {lhs_pre++x++lhs_suf, rhs_pre++x++rhs_mid++x++rhs_suf}.
InclusionWitnessResult check_dup_inclusion(
    SymbolicDerive& derive,
    ReId src_re,
    ReId dst_re,
    const UString& lhs_pre,
    const UString& lhs_suf,
    const UString& rhs_pre,
    const UString& rhs_mid,
    const UString& rhs_suf,
    ReId guard_re = kReAll,
    uint32_t max_dfa_states = 16,
    uint32_t max_monoid_states = 4096);

} // namespace helix::strings
