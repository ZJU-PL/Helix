#pragma once

#include "chc/chc_clause.hpp"
#include "theory/strings/symbolic_derive.hpp"
#include "theory/strings/unicode_string.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>

namespace helix::chc {

// Sound word-equation disequality prover over regular-guarded variables.
//
// Proves (/\_{v} v in L(var_res[v]))  ==>  lhs != rhs  via four sound rules:
//   1. Edge-character disjointness (first_chars / last_chars on non-empty sides).
//   2. Exact Parikh character-count homomorphism imbalance (#ch(lhs) != #ch(rhs)).
//   3. Exact length-bound imbalance (|lhs| != |rhs|).
//   4. Lyndon-Schutzenberger commutativity reduction (A B = B A and Z Y X = X X Z).
//
// Also checks the common PCP/word-equation invariant `Acc(L, R) := (distinct L R)`
// and supports fast verification in both IceTeacher and ChcVerifier.
class WeqDiseqProver {
public:
    struct CharCountBounds {
        int64_t min_count = 0;
        std::optional<int64_t> max_count; // std::nullopt = unbounded (+inf)
    };

    // Compute sound min/max occurrences of code point `cp` in words of L(re).
    // Returns false if the derivative state budget is exceeded.
    static bool char_count_bounds(strings::SymbolicDerive& derive,
                                  strings::ReId re,
                                  uint32_t cp,
                                  CharCountBounds& out,
                                  uint32_t max_states = 128);

    // Compute sound exact set of possible first (or last, if `from_end=true`) characters
    // of non-empty words in L(re). Returns false if budget exceeded.
    static bool edge_chars(strings::SymbolicDerive& derive,
                           strings::ReId re,
                           strings::CharSet& out_chars,
                           bool& out_can_be_empty,
                           bool from_end = false,
                           uint32_t max_states = 128);

    // Sound disequality check for `lhs = rhs` under regular guards `var_res`.
    // Returns true iff `lhs != rhs` is provably valid for all assignments in `var_res`.
    static bool disprove_eq(strings::SymbolicDerive& derive,
                            Term* lhs,
                            Term* rhs,
                            const std::unordered_map<TermVariable*, strings::ReId>& var_res,
                            std::string* out_reason = nullptr);

    // Sound check for a negated Horn clause `body /\ constraint /\ not(head)` containing
    // a word-equation equality atom `(= t1 t2)` (e.g. from `Acc(L, R) := (distinct L R)`).
    // Returns true iff the clause is provably UNSAT.
    static bool try_refute_clause_conjuncts(Theory& th,
                                            Term* neg_clause,
                                            std::string* out_reason = nullptr);
};

} // namespace helix::chc
