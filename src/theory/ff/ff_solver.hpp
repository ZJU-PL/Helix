#pragma once

#include "logic/bigint.hpp"
#include "logic/theory.hpp"
#include "theory/ff/ff_poly.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::ff {

enum class FfResult : uint8_t {
    SAT,
    UNSAT,
    UNKNOWN,
    UNSUPPORTED,
};

// Standalone DPLL(T) solver for QF_FF (finite fields of prime order F_p).
// Pure C++20 + GMP (no external polynomial library dependency).
class FfSolver {
public:
    FfSolver(Theory& theory, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~FfSolver();

    FfSolver(const FfSolver&) = delete;
    FfSolver& operator=(const FfSolver&) = delete;

    static bool can_handle(const Theory& theory,
                           std::span<Term* const> assertions,
                           std::span<Term* const> assumptions);

    FfResult solve(std::span<Term* const> assertions,
                   std::span<Term* const> assumptions,
                   std::string_view sat_solver_kind = "auto");

    Term* evaluate(Term* t) const;
    std::string format_model() const;
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error) const;
    void reset();

private:
    Term* eval_rec(Term* t, std::unordered_map<TermVariable*, Term*>& env, int depth) const;

    Theory& theory_;
    [[maybe_unused]] LogProxy& logger_;
    TerminationRequest* term_req_ = nullptr;

    std::unordered_map<const Term*, bool> bool_values_;
    std::unordered_map<const Term*, BigInt> ff_values_;
    bool model_ready_ = false;
};

} // namespace helix::ff
