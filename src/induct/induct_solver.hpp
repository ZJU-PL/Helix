#pragma once

#include "induct/induct_types.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/timeout.hpp"

#include <span>

namespace helix::induct {

// Standalone black-box structural & integer induction engine (UNSAT-only).
// Never modifies Helix's internal DPLL/CClosure/QuantifierTheory state:
//   - Extracts inductive conjectures from assertions + `define-fun-rec` axioms (with connected-component pruning).
//   - Ranks active recursive positions, compound active subterms, and applies Vampire-style Skolem generalization.
//   - Discharges ADT structural & Int (upward/downward/bidirectional/symbolic-bound/strong) induction subgoals
//     via isolated HelixSolver oracles.
//   - Supports bounded depth-2 nested induction and ALWAYS runs a mandatory final black-box soundness check
//     (`Axioms ∧ ProvedLemma ∧ OriginalNegatedGoals => UNSAT`) before returning LBool::UNSAT.
class InductSolver {
public:
    InductSolver() = default;
    explicit InductSolver(InductConfig cfg) : cfg_(cfg) {}

    LBool solve(HelixSolver& parent_solver,
                std::span<Term* const> assertions,
                std::span<const RecFunDef> rec_defs,
                std::span<Term* const> rec_axioms,
                TimeoutHandler* timeout);

    const InductStats& stats() const noexcept { return stats_; }
    InductConfig& config() noexcept { return cfg_; }
    const InductConfig& config() const noexcept { return cfg_; }

private:
    struct ProvedLemma {
        Term* universal_lemma = nullptr; // Closed `forall ...` formula proved from axioms
    };

    bool prove_by_induction(Theory& th,
                            class InductOracle& oracle,
                            const class ActivePositionAnalyzer& active,
                            std::span<Term* const> axioms,
                            TermVariable* ind_var,
                            std::span<TermVariable* const> gen_vars,
                            Term* body,
                            const std::vector<IntBoundHint>& int_bounds,
                            uint32_t depth,
                            uint32_t max_depth_limit,
                            int64_t subgoal_timeout_ms,
                            ProvedLemma& out_lemma);

    bool try_adt_structural(Theory& th,
                            class InductOracle& oracle,
                            const class ActivePositionAnalyzer& active,
                            std::span<Term* const> axioms,
                            TermVariable* ind_var,
                            std::span<TermVariable* const> gen_vars,
                            Term* body,
                            uint32_t depth,
                            uint32_t max_depth_limit,
                            int64_t subgoal_timeout_ms,
                            ProvedLemma& out_lemma);

    bool try_adt_simultaneous_pair(Theory& th,
                                   class InductOracle& oracle,
                                   const class ActivePositionAnalyzer& active,
                                   std::span<Term* const> axioms,
                                   TermVariable* var1,
                                   TermVariable* var2,
                                   std::span<TermVariable* const> gen_vars,
                                   Term* body,
                                   int64_t subgoal_timeout_ms,
                                   ProvedLemma& out_lemma);

    bool try_int_upward(Theory& th,
                        class InductOracle& oracle,
                        const class ActivePositionAnalyzer& active,
                        std::span<Term* const> axioms,
                        TermVariable* ind_var,
                        std::span<TermVariable* const> gen_vars,
                        Term* body,
                        Term* base_term,
                        uint32_t depth,
                        uint32_t max_depth_limit,
                        int64_t subgoal_timeout_ms,
                        ProvedLemma& out_lemma);

    bool try_int_upward_step2(Theory& th,
                              class InductOracle& oracle,
                              const class ActivePositionAnalyzer& active,
                              std::span<Term* const> axioms,
                              TermVariable* ind_var,
                              std::span<TermVariable* const> gen_vars,
                              Term* body,
                              Term* base_term,
                              uint32_t depth,
                              uint32_t max_depth_limit,
                              int64_t subgoal_timeout_ms,
                              ProvedLemma& out_lemma);

    bool try_int_downward(Theory& th,
                          class InductOracle& oracle,
                          const class ActivePositionAnalyzer& active,
                          std::span<Term* const> axioms,
                          TermVariable* ind_var,
                          std::span<TermVariable* const> gen_vars,
                          Term* body,
                          Term* base_term,
                          uint32_t depth,
                          uint32_t max_depth_limit,
                          int64_t subgoal_timeout_ms,
                          ProvedLemma& out_lemma);

    bool try_int_bidirectional(Theory& th,
                               class InductOracle& oracle,
                               const class ActivePositionAnalyzer& active,
                               std::span<Term* const> axioms,
                               TermVariable* ind_var,
                               std::span<TermVariable* const> gen_vars,
                               Term* body,
                               uint32_t depth,
                               uint32_t max_depth_limit,
                               int64_t subgoal_timeout_ms,
                               ProvedLemma& out_lemma);

    // Discharge one induction subgoal via `grind`; returns LBool::UNSAT if proved,
    // LBool::SAT if counterexample found, LBool::UNKNOWN otherwise.
    LBool discharge_subgoal(Theory& th,
                            class InductOracle& oracle,
                            const class ActivePositionAnalyzer& active,
                            std::span<Term* const> axioms,
                            std::span<Term* const> step_hyps,
                            std::span<Term* const> extra_nested_skolems,
                            std::span<Term* const> excluded_nested_skolems,
                            Term* conclusion_formula,
                            uint32_t depth,
                            uint32_t max_depth_limit,
                            int64_t subgoal_timeout_ms);

    Term* mk_fresh_skolem(Theory& th, std::string_view prefix, Sort* sort);

    InductConfig cfg_;
    InductStats stats_;
    uint64_t skolem_ctr_ = 0;
};

} // namespace helix::induct
