#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <vector>

namespace helix {

class CCAnnotation;

struct ProofSimplifyStats {
    size_t nodes_before = 0;
    size_t nodes_after = 0;
    size_t eliminated_res = 0;
    size_t merged_cse = 0;
};

// Resolute proof DAG simplifier modeled on SMTInterpol's ProofSimplifier.java.
// Performs dead-resolution elimination (missing pivot pruning), tautology/duplicate
// premise folding, self-redundant step collapse, structural DAG hash-consing,
// full-DAG RecyclePivots, and lowering of CC / Array weak-equivalence lemmas into
// primitive Resolute rules (:refl, :symm, :trans, :cong, :selectstore2, :const).
class ProofSimplifier {
public:
    static Term* simplify(Theory& th, Term* proof_term, ProofSimplifyStats* out_stats = nullptr);

    // Lower a CClosure lemma (Kind::CC) into primitive Resolute
    // (:refl/:symm/:trans/:cong/:farkas/:res). Returns nullptr if no proof applies.
    static Term* elaborate_cc_lemma(Theory& th,
                                    const std::vector<Literal>& lits,
                                    const CCAnnotation* cc_ann,
                                    FunctionSymbol* axiom_fn,
                                    FunctionSymbol* res_fn);

    static Term* elaborate_cc_lemma_terms(Theory& th,
                                          const std::vector<Term*>& clause_lits,
                                          FunctionSymbol* axiom_fn,
                                          FunctionSymbol* res_fn);

    // Lower a 1-/2-literal affine equality equivalence or 3-literal affine transitivity
    // lemma into primitive Resolute (:refl/:symm/:trans/:trichotomy/:farkas/:res).
    // Returns nullptr if no proof applies.
    static Term* elaborate_la_eq_lemma(Theory& th,
                                       const std::vector<Term*>& clause_lits,
                                       FunctionSymbol* axiom_fn,
                                       FunctionSymbol* res_fn);

    // Lower an Array weak-equivalence lemma (:readOverWeakEQ / :readConstWeakEQ) into
    // primitive Resolute (:selectstore2/:const/:refl/:symm/:trans/:cong/:res), matching
    // ProofSimplifier.java's convertArraySelectWeakEqLemma / convertArraySelectConstWeakEqLemma.
    static Term* elaborate_array_weakeq_lemma(Theory& th,
                                              const std::vector<Literal>& lits,
                                              const CCAnnotation* cc_ann,
                                              FunctionSymbol* axiom_fn,
                                              FunctionSymbol* res_fn);
};

} // namespace helix
