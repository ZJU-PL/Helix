#pragma once

#include "dpll/dpll_atom.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"

#include "proof/resolute_rules.hpp"

#include <string>
#include <unordered_set>
#include <vector>

namespace helix {

class LinArSolve;

// Builds proof terms from DPLLEngine's proof DAG, applies LU/RPI/LURPI transformations,
// verifies resolution + CC/Array/DataType/Farkas theory lemmas, and extracts minimal unsat cores.
class ProofEngine {
public:
    // Collect names of asserted SourceAnnotations used to derive `unsat_clause`.
    static std::vector<std::string> collect_unsat_core_names(const Clause* unsat_clause);

    // Build an SMT-LIB 2 proof term proving `false` from `unsat_clause`.
    // Applies optional LU/RPI/LURPI proof transformation and supports Resolute-style FULL output.
    static Term* build_proof_term(Theory& theory, const Clause* unsat_clause,
                                  AvailableTransformations trans = AvailableTransformations::NONE,
                                  ProofMode mode = ProofMode::LOWLEVEL);

    // Verify propositional resolution soundness AND CC/Array/DataType/Farkas theory lemma soundness.
    static bool check_proof(Theory& theory, const Clause* unsat_clause, std::string& out_error,
                            const LinArSolve* linar = nullptr);

    // Verify a Resolute proof term (ProofMode::FULL) using the independent ResoluteChecker.
    static bool check_resolute_proof(Theory& theory, Term* proof_term, std::string& out_error,
                                     ResoluteStats* out_stats = nullptr, bool allow_oracle = true,
                                     const std::vector<std::pair<Term*, Term*>>* aux_defs = nullptr,
                                     const std::vector<Term*>* asserted_terms = nullptr);

    // Count unique proof nodes reachable from `unsat_clause`.
    static size_t count_proof_nodes(const Clause* unsat_clause);

private:
    static Term* clause_to_term(Theory& theory, const std::vector<Literal>& lits);
};

} // namespace helix
