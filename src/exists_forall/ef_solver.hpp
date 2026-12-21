#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "model/mbp/mbp.hpp"
#include "option/option_map.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::ef {

enum class EfResult : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3, // fallback to QuantifierTheory
};

struct EfClause {
    std::vector<TermVariable*> uvars;
    Term* body = nullptr; // forall uvars. body
};

struct EfProblem {
    std::vector<Term*> evars;        // existential 0-arg uninterpreted constants
    std::vector<Term*> conditions;   // quantifier-free assertions over evars
    std::vector<EfClause> uclauses;  // universal assertions (forall uvars. body)
    std::vector<std::pair<std::string, Sort*>> skolem_decls; // introduced outer exists Skolems
};

// Classifies a batch of assertions into an Exists-Forall problem
//   exists X. (/\ conditions) /\ (/\ forall Y_i. body_i(X, Y_i)).
// Returns false if assertions contain nested alternating quantifiers, no universal
// clauses, or unsupported constructs (caller falls back to QuantifierTheory).
bool ef_analyze(Theory& th, std::span<Term* const> assertions, EfProblem& out_prob);

// Exists-Forall CEGAR solver with Model-Based Projection generalization.
class EfSolver {
public:
    EfSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);

    static bool can_handle(const Theory& th);

    EfResult solve(std::span<Term* const> assertions,
                   std::string_view gen_mode_str = "auto",
                   uint32_t max_iters = 200);

    void reset();

    bool check_assertions(std::span<Term* const> assertions, std::string& out_error) const;
    Term* evaluate(Term* t) const;
    std::string format_model() const;
    const std::unordered_map<std::string, std::string>& model_values() const noexcept {
        return model_val_strings_;
    }

private:
    struct CheckedClause {
        std::vector<std::pair<std::string, Sort*>> udecls;
        Term* neg_body_with_u = nullptr;
    };
    Theory& th_;
    [[maybe_unused]] LogProxy& logger_;
    TerminationRequest* term_req_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> model_vals_;
    std::unordered_map<std::string, std::string> model_val_strings_;
    std::vector<std::pair<std::string, Sort*>> decl_order_;
    std::string checked_logic_;
    std::vector<Term*> checked_conditions_;
    std::vector<CheckedClause> checked_uclauses_;
};

} // namespace helix::ef
