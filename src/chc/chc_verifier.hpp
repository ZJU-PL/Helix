#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <string>

namespace helix::chc {

class ChcVerifier {
public:
    // Independently verifies that `sol` satisfies every Horn clause in `prob`:
    //   forall vars. (body[sol] /\ constraint => head[sol])
    // by checking that (body[sol] /\ constraint /\ !head[sol]) is UNSAT in a fresh worker solver.
    static bool verify_solution(const ChcProblem& prob,
                                const ChcSolution& sol,
                                std::string& out_error,
                                const TimeoutHandler* timeout = nullptr,
                                const std::string& sat_solver = "auto");

    // Independently verifies that `cex` is a valid, satisfiable refutation derivation
    // rooted at a query clause of `prob`. If `populate_instances` is non-null, fills in
    // well-typed ground `head_instance` arguments on `prob`'s original relations from the SAT model.
    static bool verify_counterexample(const ChcProblem& prob,
                                      const ChcCounterexample& cex,
                                      std::string& out_error,
                                      const TimeoutHandler* timeout = nullptr,
                                      const std::string& sat_solver = "auto",
                                      ChcCounterexample* populate_instances = nullptr);

    // Helper: emit inductive _size axioms for all `_size(t)` subterms occurring in `formulas`.
    static void collect_dt_size_axioms(Theory& th,
                                       std::span<Term* const> formulas,
                                       std::vector<Term*>& out_axioms);
};

} // namespace helix::chc
