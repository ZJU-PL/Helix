#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "model/mbp/mbp.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::ef {

enum class QsatResult : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3, // fallback to QuantifierTheory
};

struct QsatBlock {
    bool is_exists = true;                 // true for even levels (EX), false for odd levels (FA)
    std::vector<TermVariable*> bound_vars; // quantified variables at this block
    std::vector<Term*> free_consts;        // level-0 original free 0-ary constants only
};

struct QsatProblem {
    std::vector<QsatBlock> blocks; // strictly alternating: blocks[0]=EX, blocks[1]=FA, blocks[2]=EX, ...
    Term* matrix = nullptr;        // quantifier-free matrix over blocks[i].bound_vars & blocks[0].free_consts
    bool has_bv = false;
    bool has_arith = false;
    bool has_dt = false;
    bool has_array = false;
};

// Normalize assertions into an alternating prenex QSAT game problem over MBP-supported
// theories (Bool, LIA, LRA, LIRA, BV, Array, Datatype).
// Returns false (UNSUPPORTED) if assertions are quantifier-free, purely existential,
// or contain unsupported constructs (e.g., UF applied to quantified variables, match, strings/FP).
bool qsat_analyze(Theory& th, std::span<Term* const> assertions, QsatProblem& out_prob);

// Game-theoretic arbitrary-alternation Quantifier Satisfiability solver powered by
// Helix's multi-theory Model-Based Projection (MBP).
class QsatSolver {
public:
    QsatSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);

    static bool can_handle(const Theory& th);

    QsatResult solve(std::span<Term* const> assertions,
                     uint32_t max_iters = 256,
                     const std::string& sat_solver = "auto");

    void reset();

    Term* evaluate(Term* t) const;
    std::string format_model() const;
    const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& model_values() const noexcept {
        return model_vals_;
    }

private:
    Theory& th_;
    [[maybe_unused]] LogProxy& logger_;
    TerminationRequest* term_req_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> model_vals_;
    std::vector<Term*> orig_free_order_;
};

} // namespace helix::ef
