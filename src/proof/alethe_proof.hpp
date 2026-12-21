#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix {

struct AletheStats {
    size_t total_steps = 0;      // assume + step commands
    size_t assume_steps = 0;
    size_t resolution_steps = 0;
    size_t verified_rules = 0;   // non-hole, non-resolution, non-assume steps
    size_t hole_steps = 0;
};

struct AletheExportContext {
    // Original top-level asserted formulas (in assertion order).
    std::vector<Term*> assertions;
    // Active assumptions passed to `(check-sat-assuming (...))`, if any.
    std::vector<Term*> assumptions;
    // Optional mapping from original asserted formula (or stripped subterm) to its `:named` label.
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> assertion_names;
    // Auxiliary proxy definitions `(proxy_nullary_term, original_term)` (e.g. `@ite.*`, `@to_int.*`, `@div.*`).
    std::vector<std::pair<Term*, Term*>> aux_defs;
};

// Exports Helix Resolute proof terms (ProofMode::FULL) to the standard Alethe
// proof format (compatible with Carcara / lean-smt / SMTCoq conventions) and
// provides an independent parser + structural/semantic checker for Alethe text.
class AletheProof {
public:
    // Translate a Resolute proof DAG term into an Alethe script text.
    // Returns empty string if `resolute_proof` is null or malformed.
    static std::string export_from_resolute(Theory& th,
                                            Term* resolute_proof,
                                            AletheStats* out_stats = nullptr,
                                            const AletheExportContext* ctx = nullptr);

    // Independently parse and check an Alethe proof script.
    // If `allow_hole` is false, any `:rule hole` step fails verification.
    static bool check(std::string_view alethe_text,
                      std::string& out_error,
                      AletheStats* out_stats = nullptr,
                      bool allow_hole = true);
};

} // namespace helix
