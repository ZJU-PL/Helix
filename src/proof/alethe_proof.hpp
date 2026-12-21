#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstddef>
#include <string>
#include <string_view>

namespace helix {

struct AletheStats {
    size_t total_steps = 0;      // assume + step commands
    size_t assume_steps = 0;
    size_t resolution_steps = 0;
    size_t verified_rules = 0;   // non-hole, non-resolution, non-assume steps
    size_t hole_steps = 0;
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
                                            AletheStats* out_stats = nullptr);

    // Independently parse and check an Alethe proof script.
    // If `allow_hole` is false, any `:rule hole` step fails verification.
    static bool check(std::string_view alethe_text,
                      std::string& out_error,
                      AletheStats* out_stats = nullptr,
                      bool allow_hole = true);
};

} // namespace helix
