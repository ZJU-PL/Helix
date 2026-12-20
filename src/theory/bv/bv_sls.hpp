#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <span>
#include <unordered_map>

namespace smtinterpol::bv {

// Verified propagation-based local search solver for pure QF_BV (inspired by Bitwuzla's
// BvPropSolver / SLS engine). Only ever proposes candidate SAT models; callers MUST
// independently verify every original assertion and assumption before returning SAT.
class BvSls {
public:
    using ModelMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;

    // Attempts to find a satisfying assignment within strict move/time budgets.
    // Returns true and populates `out_model` (mapping 0-ary Bool/BV variables to constants)
    // iff every provided assertion evaluates to true. Never returns UNSAT.
    static bool try_solve(Theory& th,
                          std::span<Term* const> assertions,
                          ModelMap& out_model,
                          TerminationRequest* term_req = nullptr,
                          uint32_t max_moves = 25000,
                          uint32_t max_ms = 80);
};

} // namespace smtinterpol::bv
