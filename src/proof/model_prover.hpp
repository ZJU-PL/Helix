#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <string>
#include <vector>

namespace smtinterpol {

// Compact proof-producing term simplifier modeled after SMTInterpol's ModelProver.java.
// Simplifies boolean, ITE, let, and linear arithmetic terms while constructing a Resolute
// equality proof term certifying `(= input output)` via `:refl`, `:trans`, `:cong`, `:ite1`, `:ite2`, `:poly+`.
struct RewriteProofResult {
    Term* simplified = nullptr;
    Term* eq_proof = nullptr; // Resolute proof term for `(= input simplified)`
};

class ModelProver {
public:
    static RewriteProofResult simplify_with_proof(Theory& th, Term* term);

    // Validate a Resolute model proof term (modeled after MinimalProofChecker.checkModelProof),
    // unwrapping optional `:refine-fun` annotations and checking that the derived equality matches
    // the expected assertion conjunction.
    static bool check_model_proof(Theory& th,
                                  const std::vector<Term*>& assertions,
                                  Term* proof_term,
                                  std::string& out_error);
};

} // namespace smtinterpol
