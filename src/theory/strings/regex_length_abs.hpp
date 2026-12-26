#pragma once

#include "dpll/dpll_atom.hpp"
#include "theory/strings/string_state.hpp"
#include "theory/strings/symbolic_derive.hpp"

#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::strings {

// Cached semilinear length abstraction of a ground regular expression's derivative DFA.
struct LengthAbsInfo {
    bool complete = false;   // true iff derivative DFA has <= kMaxDfaStates states
    bool is_empty = false;   // true iff L(R) is empty
    bool is_finite = false;  // true iff trimmed DFA is acyclic
    uint32_t min_len = 0;    // shortest accepted length
    uint32_t max_len = 0;    // longest accepted length (valid when is_finite)

    // Exact accepted lengths when is_finite (always sorted & deduplicated).
    std::vector<uint32_t> finite_lengths;

    // Periodic length structure when !is_finite (trimmed DFA has cycles):
    // period = GCD of all cycle lengths across non-trivial SCCs (>= 1).
    uint32_t period = 1;
    // Accepted lengths achievable without visiting any cycle-capable state.
    std::vector<uint32_t> acyclic_lengths;
    // Pairs (residue, min_start_len) for accepting states on/after a cycle (when period > 1).
    // Every cyclic accepting length L satisfies L == min_start_len + period * k for some k >= 0.
    std::vector<std::pair<uint32_t, uint32_t>> cyclic_progressions;
};

// Ostrich 2026 Regex Length Abstraction (gated by :strings-len-abs):
//   1. Fast narrow-range exact BFS reachability check when lb == ub or ub - lb <= 32.
//   2. General semilinear length abstraction (min_len, max_len if acyclic, exact finite set,
//      and SCC cycle GCD periodic linear progressions) fed as pure LIA lemmas to LinArSolve.
class RegexLengthAbs {
public:
    static constexpr uint32_t kMaxDfaStates   = 256;
    static constexpr uint32_t kMaxNarrowSpan  = 32;
    static constexpr uint32_t kMaxNarrowUpper = 1024;
    static constexpr uint32_t kMaxPeriod      = 64;

    RegexLengthAbs(StringState& state, SymbolicDerive& derive);

    // Computes and caches the semilinear length abstraction of ground regex `r`.
    const LengthAbsInfo& analyze(ReId r);

    // Checks an EQC `eqc_rep` against its intersected ground regex `r`
    // (where `re_exp` is a set of currently-true literals proving `eqc_rep in r`).
    // Returns a conflict Clause* on immediate contradiction, or nullptr after emitting
    // any sound LIA length lemmas.
    Clause* check_eqc(CCTerm* eqc_rep, ReId r, const std::vector<Literal>& re_exp);

    void clear_cache() { cache_.clear(); }

private:
    LengthAbsInfo compute_info(ReId r);

    Clause* check_narrow_range(CCTerm* eqc_rep, Term* x_term, ReId r,
                               const std::vector<Literal>& re_exp,
                               const std::vector<Literal>& lemma_exp,
                               const LenBounds& bounds);

    StringState& state_;
    SymbolicDerive& derive_;
    std::unordered_map<ReId, LengthAbsInfo> cache_;
};

} // namespace helix::strings
