#pragma once

#include "theory/strings/string_state.hpp"

namespace helix::strings {

// Base solver for the theory of strings (cvc5 BaseSolver):
// - Initializes per-check EQC tables & flushes pending length axioms (len >= 0, len=0 <=> x="")
// - Detects direct constant-constant conflicts inside any String EQC
// - Propagates constant EQCs through str.++ and checks constant/length consistency
// - Normalizes singular concats (x ++ "" = x)
// - Enforces finite-length alphabet cardinality constraints (|Sigma| = 196,608)
class BaseSolver {
public:
    explicit BaseSolver(StringState& state);

    // Step 1: Rebuild EQC tables, check immediate duplicate-constant EQC conflicts,
    // and introduce length axioms for newly registered String terms.
    Clause* check_init();

    // Fast checkpoint version: ONLY checks for two distinct String constants
    // merged into the same CClosure EQC (no splitting lemmas).
    Clause* check_const_conflict_fast();

    // Step 2: Fold constant concatenations to a fixpoint, check constant-length
    // agreement, infer x = "" from len(x) = 0, and collapse singular concats.
    Clause* check_const_eqc();

    // Final step: Finite-length cardinality check over distinct String EQCs.
    Clause* check_cardinality();

private:
    Clause* flush_pending_length_axioms();

    StringState& state_;
};

} // namespace helix::strings
