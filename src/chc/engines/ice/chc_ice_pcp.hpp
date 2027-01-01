#pragma once

#include "chc/chc_clause.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace helix::chc {

// Sound solver & verifier helpers for two classic string CHC families:
//
// 1. Binary-relation PCP CHCs (`Acc(X, Y)` with constant tile facts,
//    right-append transitions `X' = X ++ g_i, Y' = Y ++ h_i`, and `X = Y` query):
//    - Rule A: Disjoint block-language prefix-incomparability invariant
//        Incomp(X, Y) \/ \/_j (len_cmp_j(X, Y) /\ X in g_j+ /\ Y in h_j+)
//    - Rule B: Prefix-unrolled regular suffix-closure + non-overlapping KMP
//      substring-count difference automaton
//        Incomp(X, Y) \/ \/_c (X = x_c /\ Y = y_c) \/ \/_s Suffix(X, Y; R_s, m, r)
//                     \/ \/_k (c_u(Y) - c_u(X) >= d(k_X(X), k_Y(Y)))
//    where Incomp(X, Y) := not(prefixof(X, Y)) /\ not(prefixof(Y, X)).
//
// 2. Lyndon-word suffix-closure CHCs (`Acc(W)` with non-empty Lyndon facts,
//    single-char prepend steps `c < W => Acc(c ++ W)`, and proper-suffix
//    lexicographic minimality query `W = A ++ V /\ A != "" /\ V != "" => W < V`):
//    Synthesizes and soundly verifies the weakest-query-negation invariant
//      W != "" /\ forall A, V. (W = A ++ V /\ A != "" /\ V != "") => W < V
//    via Lothaire's Combinatorics on Words Theorem 9.
class ChcPcpSolver {
public:
    struct Tile {
        strings::UString g;
        strings::UString h;
    };

    struct PcpProblem {
        uint32_t rel_id = 0;
        std::vector<Tile> tiles;
        std::vector<uint32_t> fact_clauses;
        std::vector<uint32_t> trans_clauses;
        std::vector<uint32_t> query_clauses;
    };

    // Exact check: is there ANY pair (x, y) with x in L(rx), y in L(ry),
    // and (|x| > |y| if `len_x_gt_y` else |y| > |x|), such that
    // `x ++ g` and `y ++ h` are prefix-compatible (one is a prefix of the other)?
    //
    // Returns true iff PROVEN disjoint (no such pair exists => always Incomp(x++g, y++h)).
    // Returns false if a compatible pair exists or derivative budget is exceeded.
    static bool check_append_mismatch(strings::SymbolicDerive& derive,
                                      strings::ReId rx,
                                      const strings::UString& g,
                                      strings::ReId ry,
                                      const strings::UString& h,
                                      bool len_x_gt_y,
                                      uint32_t max_states = 128);

    // Exact check: for all s in L(suf_re) with |s| >= min_len and
    // (mod_m <= 1 || |s| % mod_m == mod_r), prove either Incomp(s ++ g, h)
    // or s ++ g = h ++ s' with s' in L(suf_re), |s'| >= min_len, |s'| % mod_m == mod_r.
    static bool check_suffix_closure(strings::SymbolicDerive& derive,
                                     strings::ReId suf_re,
                                     uint32_t min_len,
                                     uint32_t mod_m,
                                     uint32_t mod_r,
                                     const strings::UString& g,
                                     const strings::UString& h,
                                     uint32_t max_states = 256);

    // Check whether a binary-string CHC problem is a pure right-append PCP instance.
    static std::optional<PcpProblem> extract_pcp_problem(const ChcProblem& prob);

    // Attempt to solve a PCP CHC problem via disjoint block-language incomparability.
    // Populates `out_sol` on success (verified via ChcVerifier if desired).
    static bool try_solve_pcp(const ChcProblem& prob, ChcSolution& out_sol);

    // Sound fast-path verifier for a single clause whose instantiated invariant
    // contains the prefix-incomparability / block-language disjunction.
    // Returns true iff the negated clause is PROVEN UNSAT.
    static bool try_verify_pcp_clause(Theory& th,
                                      const ChcProblem& prob,
                                      const ChcSolution& sol,
                                      uint32_t clause_id,
                                      std::string* out_reason = nullptr);

    // Attempt to solve a unary-string Lyndon CHC problem via Lothaire's Theorem 9.
    static bool try_solve_lyndon(const ChcProblem& prob, ChcSolution& out_sol);

    // Sound verifier for a clause whose relation invariant is the exact Lyndon predicate
    //   W != "" /\ forall A, V. (W = A ++ V /\ A != "" /\ V != "") => W < V.
    // Returns true iff the clause is PROVEN valid.
    static bool try_verify_lyndon_clause(Theory& th,
                                         const ChcProblem& prob,
                                         const ChcSolution& sol,
                                         uint32_t clause_id,
                                         std::string* out_reason = nullptr);

    // Helper: check if ground word `w` is a Lyndon word (non-empty and strictly less than
    // every non-empty proper suffix).
    static bool is_lyndon_word(const strings::UString& w);
};

} // namespace helix::chc
