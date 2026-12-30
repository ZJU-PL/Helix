#pragma once

#include "chc/chc_clause.hpp"
#include "model/mbp/mbp.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

// Ground reachable fact derived from base facts and clause transitions.
// Used both for exact counterexample tree construction and incremental under-approximation (MUST) queries.
struct ReachFact {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t clause_id = 0;
    std::vector<Term*> concrete_args; // Ground values for rel_id
    std::vector<uint32_t> child_reach_ids;
};

// Outcome of an incremental transition, inductiveness, or query check.
struct PropCheckResult {
    LBool status = LBool::UNKNOWN;

    // Populated when status == LBool::UNSAT:
    // Subset of indices into the input `cube_lits` that appear in the UNSAT core.
    std::vector<size_t> core_indices;
    // Highest level at which `not(core)` is guaranteed valid (INF_LEVEL if inductive).
    uint32_t block_level = 0;
    // Optional proof-derived Farkas half-spaces over `rel_id`'s canonical_params extracted
    // directly from Simplex LAAnnotation conflict proofs (populated when `extract_farkas == true`).
    std::vector<Term*> farkas_lits;

    // Populated when status == LBool::SAT:
    uint32_t sat_clause_id = UINT32_MAX;
    uint32_t sat_clause_local_idx = UINT32_MAX;
    // For MUST / MAY-MUST split queries: chosen ReachFact ID per body slot (UINT32_MAX for MAY slots).
    std::vector<uint32_t> must_reach_ids;
};

// Persistent incremental SMT solver manager for Spacer-style PDR.
//
// Maintains lazily instantiated persistent HelixSolver instances (with :global-declarations true,
// :produce-unsat-assumptions true, and monotone level activation literals `lvl_lit[k] => lemma`)
// so CDCL learned clauses, theory lemmas, and Simplex bases persist across POBs, predecessor
// queries, relative-inductiveness checks, frame propagation, and MUST/MAY under-approximation checks.
class ChcPropSolver {
public:
    static constexpr uint32_t INF_LEVEL = UINT32_MAX;

    // Slot mode for `check_rel_clause_may_must` / `check_query_may_must`:
    //   SLOT_MAY          (0): over-approximation F[body_lvl]
    //   SLOT_MUST         (1): under-approximation (disjunction of discovered ReachFacts)
    //   SLOT_MAY_NOT_MUST (-1): F[body_lvl] /\ !MUST (for guaranteed-progress nonlinear MBP splits)
    static constexpr int8_t SLOT_MAY = 0;
    static constexpr int8_t SLOT_MUST = 1;
    static constexpr int8_t SLOT_MAY_NOT_MUST = -1;

    ChcPropSolver(const ChcProblem& prob,
                  const TimeoutHandler* timeout = nullptr,
                  std::string sat_solver = "auto");
    ~ChcPropSolver();

    ChcPropSolver(const ChcPropSolver&) = delete;
    ChcPropSolver& operator=(const ChcPropSolver&) = delete;

    // Record a lemma valid for `rel_id` up to level `lvl` (or INF_LEVEL if inductive).
    // All persistent solvers sync lazily from the append-only lemma log on demand.
    void add_lemma(uint32_t rel_id, uint32_t lvl, Term* lemma);

    // Record a ground ReachFact (deduplicated by `concrete_args` per relation).
    uint32_t add_reach_fact(uint32_t rel_id,
                            uint32_t clause_id,
                            std::vector<Term*> concrete_args,
                            std::vector<uint32_t> child_reach_ids);

    const std::vector<ReachFact>& all_reach_facts() const noexcept { return all_reach_; }
    const std::vector<uint32_t>& reach_facts_for(uint32_t rel_id) const noexcept {
        return reach_by_rel_[rel_id];
    }

    const std::vector<uint32_t>& head_clauses(uint32_t rel_id) const noexcept {
        return head_clauses_[rel_id];
    }
    const std::vector<uint32_t>& query_clauses() const noexcept { return query_clauses_; }

    // Check if `cube_lits` (conjunction over `prob.rels[rel_id].canonical_params`) is already
    // blocked by `F[lvl](rel_id)` in the persistent per-relation frame solver.
    // On UNSAT, sets `*out_max_lvl` to the highest level at which the cube is blocked (possibly INF_LEVEL).
    LBool is_blocked_in_frame(uint32_t rel_id,
                              uint32_t lvl,
                              std::span<Term* const> cube_lits,
                              uint32_t* out_max_lvl = nullptr);

    // Check if ANY defining clause of `rel_id` can reach `cube_lits` from body frame `body_lvl`.
    // When `use_self_inductive` is true (and `body_lvl >= 1`), guards every self-recursive body
    // occurrence of `rel_id` with `not(cube_lits)` for relative-inductiveness checking.
    // On UNSAT, populates `core_indices` and `block_level` from UNSAT assumptions.
    // On SAT, populates `sat_clause_id` / `sat_clause_local_idx` and leaves the SAT model active.
    PropCheckResult check_rel_transition(uint32_t rel_id,
                                         uint32_t body_lvl,
                                         std::span<Term* const> cube_lits,
                                         bool use_self_inductive = false,
                                         bool extract_farkas = false);

    // Check if ANY defining clause of `rel_id` can reach `cube_lits` using ONLY discovered ReachFacts
    // (or directly from a fact clause). On true, returns the firing clause, child ReachFact IDs,
    // and ground head values.
    bool check_rel_must(uint32_t rel_id,
                        std::span<Term* const> cube_lits,
                        uint32_t& out_clause_id,
                        std::vector<uint32_t>& out_child_rids,
                        std::vector<Term*>& out_head_vals);

    // Check a specific defining clause `clause_local_idx` of `rel_id` with per-slot MUST/MAY modes.
    // On SAT, fills `must_reach_ids` for MUST slots and leaves the SAT model active.
    PropCheckResult check_rel_clause_may_must(uint32_t rel_id,
                                              uint32_t clause_local_idx,
                                              uint32_t body_lvl,
                                              std::span<const int8_t> slot_modes,
                                              std::span<Term* const> cube_lits);

    // Build a fast MBP evaluator backed by the currently active SAT model of `rel_id`'s solver
    // for defining clause `clause_local_idx` and target body slot `body_slot_idx` (or -1 if none).
    mbp::EvalFn make_rel_model_eval(uint32_t rel_id,
                                    uint32_t clause_local_idx,
                                    int body_slot_idx = -1);

    // Evaluate a term over `clause.vars` in the currently active SAT model of `rel_id`'s solver.
    Term* eval_rel_clause_term(uint32_t rel_id, uint32_t clause_local_idx, Term* clause_term);

    // Extract clean ground head arguments from the currently active SAT model of `rel_id`'s solver.
    bool eval_rel_head_ground(uint32_t rel_id,
                              uint32_t clause_local_idx,
                              std::vector<Term*>& out_head_vals);

    // Persistent query clause checks:
    PropCheckResult check_query_may(uint32_t query_idx, uint32_t lvl);
    bool check_query_must(uint32_t query_idx, std::vector<uint32_t>& out_child_rids);
    PropCheckResult check_query_may_must(uint32_t query_idx,
                                         uint32_t lvl,
                                         std::span<const int8_t> slot_modes);

    mbp::EvalFn make_query_model_eval(uint32_t query_idx, int body_slot_idx = -1);
    Term* eval_query_term(uint32_t query_idx, Term* clause_term);

private:
    struct LemmaEntry {
        uint32_t level = 1; // 1..N or INF_LEVEL
        Term* lemma = nullptr;
    };

    struct FrameSolver;
    struct RelSolver;
    struct QuerySolver;

    FrameSolver& ensure_frame_solver(uint32_t rel_id);
    RelSolver& ensure_rel_solver(uint32_t rel_id);
    QuerySolver& ensure_query_solver(uint32_t query_idx);

    const ChcProblem& prob_;
    Theory& th_;
    const TimeoutHandler* timeout_ = nullptr;
    std::string sat_solver_;
    bool pure_bv_ = false;
    bool has_nl_arith_ = false;
    bool has_datatypes_ = false;
    bool need_clone_decls_ = false;
    bool enable_farkas_proofs_ = false;

    std::vector<std::vector<uint32_t>> head_clauses_;
    std::vector<uint32_t> query_clauses_;

    std::vector<std::vector<LemmaEntry>> rel_lemma_log_;
    uint32_t max_finite_lvl_ = 0;

    std::vector<ReachFact> all_reach_;
    std::vector<std::vector<uint32_t>> reach_by_rel_;

    std::vector<std::unique_ptr<FrameSolver>> frame_solvers_;
    std::vector<std::unique_ptr<RelSolver>> rel_solvers_;
    std::vector<std::unique_ptr<QuerySolver>> query_solvers_;
};

} // namespace helix::chc
