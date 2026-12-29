#pragma once

#include "induct/induct_types.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace helix::induct {

// Standalone black-box structural, functional, & integer induction engine (UNSAT-only).
// Never modifies Helix's internal DPLL/CClosure/QuantifierTheory state:
//   - Extracts inductive conjectures from assertions + `define-fun-rec` axioms (with connected-component pruning
//     and exact 0-based input assertion index provenance).
//   - Ranks active recursive positions, compound active subterms, and applies Vampire-style Skolem generalization.
//   - Discharges ADT structural, functional recursion (well-foundedness verified), simultaneous pair, and Int
//     (upward/downward/bidirectional/symbolic-bound/strong/step-2) induction subgoals via isolated HelixSolver oracles.
//   - Uses bounded ground QuickCheck evaluation to filter rich List/Tree/Nat/Int candidate lemmas in microseconds.
//   - ALWAYS runs a mandatory final black-box soundness check (`Axioms ∧ ProvedLemma ∧ OriginalNegatedGoals => UNSAT`)
//     before returning LBool::UNSAT, and records the sound subset of used input assertion indices.
class InductSolver {
public:
    InductSolver() = default;
    explicit InductSolver(InductConfig cfg) : cfg_(cfg) {}

    LBool solve(HelixSolver& parent_solver,
                std::span<Term* const> assertions,
                std::span<const RecFunDef> rec_defs,
                std::span<Term* const> rec_axioms,
                TimeoutHandler* timeout);

    // Sorted, deduplicated 0-based indices into the `assertions` span passed to `solve(...)`.
    // Cleared at the start of every `solve()` call; populated iff `solve()` returns LBool::UNSAT.
    const std::vector<uint32_t>& used_assertion_indices() const noexcept {
        return used_assertion_indices_;
    }

    // Closed universal lemmas proved during the most recent `solve(...)` call.
    const std::vector<Term*>& proved_lemmas() const noexcept {
        return proved_lemmas_;
    }

    // Structured TSTP proof-skeleton recording (populated iff `cfg_.enable_proof_trace` is true
    // and the most recent `solve(...)` returned `LBool::UNSAT`).
    bool has_proof_trace() const noexcept { return proof_trace_.valid; }
    std::string format_tstp_proof(std::string_view problem_name = "helix_problem") const;
    const InductProofTrace& proof_trace() const noexcept { return proof_trace_; }

    const InductStats& stats() const noexcept { return stats_; }
    InductConfig& config() noexcept { return cfg_; }
    const InductConfig& config() const noexcept { return cfg_; }

private:
    struct AxiomBundle {
        std::vector<Term*> terms;
        std::vector<uint32_t> input_indices;
        std::vector<int32_t> lemma_ids;

        void push(Term* t, uint32_t in_idx, int32_t lid = -1) {
            terms.push_back(t);
            input_indices.push_back(in_idx);
            lemma_ids.push_back(lid);
        }
        size_t size() const noexcept { return terms.size(); }
    };

    struct ProvedLemma {
        Term* universal_lemma = nullptr;    // Closed `forall ...` formula proved from axioms
        std::vector<SubgoalRecord> subgoals;// Exact subgoal trace used to prove this lemma
        ProofSchemeKind scheme = ProofSchemeKind::AdtStructural;
        std::string scheme_target;          // Induction variable(s) or recursive scheme name
    };

    bool prove_by_induction(Theory& th,
                            class InductOracle& oracle,
                            const class ActivePositionAnalyzer& active,
                            const AxiomBundle& axioms,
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
                            const AxiomBundle& axioms,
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
                                   const AxiomBundle& axioms,
                                   TermVariable* var1,
                                   TermVariable* var2,
                                   std::span<TermVariable* const> gen_vars,
                                   Term* body,
                                   int64_t subgoal_timeout_ms,
                                   ProvedLemma& out_lemma);

    bool try_functional_induction(Theory& th,
                                  class InductOracle& oracle,
                                  const class ActivePositionAnalyzer& active,
                                  const AxiomBundle& axioms,
                                  const FunctionalScheme& scheme,
                                  std::span<TermVariable* const> ind_params,
                                  std::span<TermVariable* const> gen_vars,
                                  Term* body,
                                  const std::vector<Term*>& domain_guards,
                                  int64_t subgoal_timeout_ms,
                                  ProvedLemma& out_lemma);

    bool try_int_upward(Theory& th,
                        class InductOracle& oracle,
                        const class ActivePositionAnalyzer& active,
                        const AxiomBundle& axioms,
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
                              const AxiomBundle& axioms,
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
                          const AxiomBundle& axioms,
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
                               const AxiomBundle& axioms,
                               TermVariable* ind_var,
                               std::span<TermVariable* const> gen_vars,
                               Term* body,
                               uint32_t depth,
                               uint32_t max_depth_limit,
                               int64_t subgoal_timeout_ms,
                               ProvedLemma& out_lemma);

    // Discharge one induction subgoal via `grind`; appends winning subgoal record(s) to `out_trace`
    // iff returning LBool::UNSAT.
    LBool discharge_subgoal(Theory& th,
                            class InductOracle& oracle,
                            const class ActivePositionAnalyzer& active,
                            const AxiomBundle& axioms,
                            std::span<Term* const> step_hyps,
                            std::span<Term* const> extra_nested_skolems,
                            std::span<Term* const> excluded_nested_skolems,
                            Term* conclusion_formula,
                            uint32_t depth,
                            uint32_t max_depth_limit,
                            int64_t subgoal_timeout_ms,
                            std::vector<SubgoalRecord>& out_trace,
                            std::string_view subgoal_label = {});

    void finalize_used_assertion_indices(class InductOracle& oracle,
                                         const SubgoalRecord& final_check_rec,
                                         const ProvedLemma& main_lemma,
                                         std::span<const ProvedLemma> stage25_lemmas,
                                         std::span<Term* const> assertions);

    Term* mk_fresh_skolem(Theory& th, std::string_view prefix, Sort* sort);

    InductConfig cfg_;
    InductStats stats_;
    std::vector<uint32_t> used_assertion_indices_;
    std::vector<Term*> proved_lemmas_;
    InductProofTrace proof_trace_;
    uint64_t skolem_ctr_ = 0;
};

} // namespace helix::induct
