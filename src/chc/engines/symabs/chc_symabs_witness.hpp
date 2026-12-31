#pragma once

#include "chc/chc_clause.hpp"
#include "chc/engines/ice/chc_ice_internal.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

namespace helix::chc {

// Lightweight, deterministic bidirectional Pos/Neg concrete witness prober for ChcSymAbs.
//
// Operates directly on `orig_prob` (avoiding LBE counterexample back-translation), reuses
// `ice_detail::IceData` for linear-time Horn unit propagation and acyclic shortest-path
// `ChcCounterexample` reconstruction, and uses the current verified over-approximation
// `orig_sol` to prune backward `Neg` pulls.
//
// Invoked ONLY when `SymAbs` converges to an inductive invariant that still fails a safety
// query (zero overhead on SAT problems solved directly).
class SymAbsWitnessProber {
public:
    SymAbsWitnessProber(const ChcProblem& orig_prob, std::string sat_solver);

    // Run a bounded deterministic number of bidirectional Pos/Neg propagation steps.
    // Returns true iff a concrete counterexample was constructed (and verified when
    // `verify_cex` is true), populating `out_cex`.
    bool probe(const ChcSolution& orig_sol,
               uint32_t max_steps,
               uint32_t max_probes,
               bool verify_cex,
               const TimeoutHandler* timeout,
               ChcCounterexample& out_cex);

private:
    struct SimpleFact {
        uint32_t clause_idx = 0;
        std::vector<TermVariable*> head_vars; // nullptr at constant-arg positions
        std::vector<Term*> head_consts;       // non-null at constant-arg positions
        Term* constraint = nullptr;
    };

    struct ClauseWorker {
        std::unique_ptr<ChcWorkerSolver> worker;
        std::vector<std::vector<Term*>> body_wargs;
        std::vector<Term*> head_wargs;
    };

    ClauseWorker& get_clause_worker(uint32_t ci, const TimeoutHandler* timeout);

    ice_detail::SampleId eval_app_sample(ClauseWorker& cw,
                                         const RelApp& app,
                                         const std::vector<Term*>& wargs);

    bool is_pure_simple_fact(uint32_t rel_id) const noexcept {
        return !has_imp_head_[rel_id] && !simple_facts_[rel_id].empty();
    }

    Term* instantiate_simple_fact(const SimpleFact& sf, const RelApp& app) const;
    Term* mk_simple_facts_disj_in_parent(const RelApp& app) const;
    Term* mk_body_pos_or_fact_in_parent(const RelApp& app,
                                        bool allow_mixed_facts,
                                        size_t start_idx = 0) const;
    Term* mk_diverse_head_in_parent(const RelApp& head,
                                    const std::vector<ice_detail::SampleId>& existing) const;

    Term* mk_sample_eq_in_parent(const RelApp& app, ice_detail::SampleId sid) const;
    Term* mk_samples_disj_in_parent(const RelApp& app,
                                    const std::vector<ice_detail::SampleId>& sids,
                                    size_t start_idx = 0) const;

    bool try_build_verified_cex(bool verify_cex,
                                const TimeoutHandler* timeout,
                                ChcCounterexample& out_cex) const;

    const ChcProblem& prob_;
    std::string sat_solver_;
    ice_detail::IceData data_;

    std::vector<uint32_t> fact_clauses_;
    std::vector<uint32_t> imp_clauses_;
    std::vector<uint32_t> query_clauses_;
    std::vector<std::vector<uint32_t>> facts_by_rel_;
    std::vector<std::vector<SimpleFact>> simple_facts_;
    std::vector<bool> has_imp_head_;
    std::vector<std::optional<ClauseWorker>> workers_;
    std::unordered_set<ice_detail::SampleId> assistant_tested_;

    std::vector<size_t> expanded_pos_idx_;
    std::vector<size_t> expanded_neg_idx_;
    bool facts_seeded_ = false;
};

} // namespace helix::chc
