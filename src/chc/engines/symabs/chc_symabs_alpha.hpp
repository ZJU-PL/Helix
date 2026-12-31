#pragma once

#include "chc/chc_clause.hpp"
#include "chc/engines/symabs/chc_symabs_domain.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace helix::chc {

// Persistent SMT worker & pre-translated head template terms for a single non-query Horn clause.
struct ClauseAlphaContext {
    uint32_t clause_id = 0;
    uint32_t head_rel = 0;
    bool is_pure_linear_arith = false;
    std::unique_ptr<ChcWorkerSolver> worker;
    std::vector<Term*> head_template_terms; // Parallel to layouts[head_rel].templates (worker Theory)
    std::vector<Term*> head_bool_terms;     // Parallel to layouts[head_rel].bool_params (worker Theory)

    static ClauseAlphaContext build(const ChcProblem& prob,
                                    uint32_t clause_id,
                                    const RelDomainLayout& head_layout,
                                    const TimeoutHandler* timeout,
                                    const std::string& sat_solver);
};

struct AlphaClauseResult {
    PartitionedRelState post;
    bool ok = true;          // False if aborted by timeout/rlimit (caller must NOT treat as converged!)
    bool infeasible = false; // True if clause body /\ constraint is UNSAT
    uint32_t symba_calls = 0;
};

// Computes the best abstract postcondition alpha^(gamma(body_states) /\ phi) for a single clause.
// When `existing_head_hint` is non-null (ascending iteration), computes
//   existing_head_hint |_| alpha^(clause)
// using `BoxObjectiveSpec::initial_bound` so unchanged templates close in 1 UNSAT call and
// already-+oo templates are skipped completely.
// When `existing_head_hint` is null (narrowing / initial visit), computes fresh exact alpha^(clause).
AlphaClauseResult compute_clause_post(const ChcProblem& prob,
                                      ClauseAlphaContext& ctx,
                                      const std::vector<RelDomainLayout>& layouts,
                                      const std::vector<PartitionedRelState>& cur_states,
                                      const PartitionedRelState* existing_head_hint,
                                      const TimeoutHandler* timeout);

} // namespace helix::chc
