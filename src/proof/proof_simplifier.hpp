#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>

namespace smtinterpol {

struct ProofSimplifyStats {
    size_t nodes_before = 0;
    size_t nodes_after = 0;
    size_t eliminated_res = 0;
    size_t merged_cse = 0;
};

// Resolute proof DAG simplifier modeled on SMTInterpol's ProofSimplifier.java.
// Performs dead-resolution elimination (missing pivot pruning), tautology/duplicate
// premise folding, self-redundant step collapse, and structural DAG hash-consing
// while strictly preserving the proved root clause.
class ProofSimplifier {
public:
    static Term* simplify(Theory& th, Term* proof_term, ProofSimplifyStats* out_stats = nullptr);
};

} // namespace smtinterpol
