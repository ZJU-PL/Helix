#pragma once

#include "logic/bigint.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::nia {

enum class NiaBvResult : uint8_t {
    UNKNOWN = 0, // fall back to main DPLL + LinAr + Nonlinear solver
    SAT = 1,     // verified exact Int/Bool model found
};

// SAT-only bounded QF_NIA -> QF_BV under-approximation solver.
//
// Encodes supported pure Bool/Int nonlinear formulas into fixed-width signed
// bit-vectors with no-overflow guards inside a fresh temporary Theory and
// BvTheory across small escalating bit-width tiers (each strictly budgeted).
// A candidate SAT model is accepted ONLY after exact arbitrary-precision
// BigInt evaluation confirms every original assertion evaluates to true.
class NiaBvApproxSolver {
public:
    NiaBvApproxSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~NiaBvApproxSolver() = default;

    static bool can_handle(const Theory& th,
                           std::span<Term* const> assertions,
                           std::span<Term* const> assumptions);

    NiaBvResult solve(std::span<Term* const> assertions,
                      std::string_view sat_backend,
                      int64_t total_budget_ms = 250);

    void reset();

    Term* evaluate(Term* t);
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error);
    std::string format_model();

private:
    using EvalLetEnv = std::unordered_map<TermVariable*, Term*>;

    bool eval_bool(Term* t, const EvalLetEnv& env, bool& ok);
    BigInt eval_int(Term* t, const EvalLetEnv& env, bool& ok);

    Theory& th_;
    LogProxy& logger_;
    TerminationRequest* term_req_;
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> int_model_;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> bool_model_;
};

} // namespace helix::nia
