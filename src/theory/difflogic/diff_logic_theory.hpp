#pragma once

#include "dpll/dpll_atom.hpp"
#include "dpll/dpll_engine.hpp"
#include "dpll/i_theory.hpp"
#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/linar/lin_var.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::dl {

enum class DlResult : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3, // fallback to LinArSolve
};

// Standalone incremental Floyd-Warshall Difference Logic solver for QF_IDL and QF_RDL.
//
// Implementation notes:
//   - IDL uses checked 64-bit integer distances (int64_t + __builtin_add_overflow) and
//     cleanly returns DlResult::UNSUPPORTED on overflow instead of risking wraparound.
//   - RDL uses exact InfinitesimalNumber (Rational + int32_t eps) for strict inequalities.
//   - Caps vertex count at kMaxDim (2048) to avoid O(V^2) memory blowup.
class DiffLogicSolver {
public:
    static constexpr uint32_t kMaxDim = 2048;

    DiffLogicSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~DiffLogicSolver();

    static bool can_handle(const Theory& th);

    DlResult solve(std::span<Term* const> assertions, bool is_int);
    void reset();

    // Model value lookup after SAT (returns exact Rational/Bool constant Term*).
    Term* evaluate(Term* t);
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error);
    bool has_value(Term* t) const;
    const std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq>& model_values() const noexcept {
        return model_vals_;
    }

private:
    Theory& th_;
    LogProxy& logger_;
    TerminationRequest* term_req_;
    bool is_int_ = true;
    std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> model_vals_;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> bool_vals_;
};

} // namespace helix::dl
