#pragma once

#include "chc/engines/spacer/chc_spacer.hpp"

#include "chc/engines/spacer/chc_global_guide.hpp"
#include "chc/engines/spacer/chc_prop_solver.hpp"
#include "convert/smt_affine_term.hpp"
#include "model/mbp/mbp.hpp"

#include <cstdint>
#include <deque>
#include <queue>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::chc::spacer_detail {

struct Pob {
    uint32_t id = 0;
    uint32_t parent_id = UINT32_MAX;
    uint32_t rel_id = 0;
    uint32_t level = 0;
    uint32_t depth = 0;
    Term* cube = nullptr; // Over prob.rels[rel_id].canonical_params
    bool closed = false;
    bool is_conjecture = false;        // May-POB from Global Guidance (never triggers query UNSAT)
    uint8_t conj_gen = 0;              // Conjecture nesting generation (0 = real POB)
    uint64_t last_must_rf_epoch = UINT64_MAX;
    std::vector<Term*> model_vals;     // Optional concrete model values over canonical_params
    uint32_t blocked_level = 0;        // Highest level at which this persistent POB is proven blocked
    bool in_queue = false;             // True while this POB ID is currently sitting in `pq`
    bool expand_bnd_enabled = true;    // Allow one round of Spacer `expand_bnd` per POB
    uint8_t concretize_count = 0;      // Bounded GSpacer `Concretize` splits on speculative POBs
    std::vector<TermVariable*> split_vars; // Pattern variables for GSpacer `Concretize`
};

struct PersistentPobKey {
    uint32_t rel_id = 0;
    Term* cube = nullptr;
    bool operator==(const PersistentPobKey& o) const noexcept {
        return rel_id == o.rel_id && cube == o.cube;
    }
};

struct PersistentPobKeyHash {
    size_t operator()(const PersistentPobKey& k) const noexcept {
        return std::hash<uint32_t>{}(k.rel_id) ^ (std::hash<const void*>{}(k.cube) * 2654435761u);
    }
};

struct PobCmp {
    const std::vector<Pob>* pobs = nullptr;
    bool operator()(uint32_t a, uint32_t b) const noexcept {
        const Pob& pa = (*pobs)[a];
        const Pob& pb = (*pobs)[b];
        if (pa.level != pb.level) return pa.level > pb.level; // smallest level first
        return pa.depth < pb.depth;                           // deeper POB first
    }
};

struct LemmaEntry {
    Term* formula = nullptr;
    uint32_t max_level = 1; // 1..N+1 or ChcPropSolver::INF_LEVEL
};

struct NormCubeLit {
    bool is_linear = false;
    bool is_int = false;
    std::string lhs_key; // Canonical signature of LHS (or opaque literal identity)
    SMTAffineTerm lhs;   // Zero-constant normalized LHS (gcd of coeffs == 1)
    Rational rhs = Rational::zero(); // Represents: lhs <= rhs
    Term* orig_lit = nullptr;
};

struct DriftObservation {
    uint32_t level = 0;
    std::vector<Rational> rhs_vec;
};

struct DriftBucket {
    std::vector<NormCubeLit> template_lits;
    std::deque<DriftObservation> obs;
};

// Shared helper functions defined in chc_spacer_mbp.cpp
bool finish_halfspace(SMTAffineTerm aff, bool is_int, bool strict, NormCubeLit& out);
void decompose_cube_literal(Term* raw, std::vector<NormCubeLit>& out);
Term* halfspace_to_term(Theory& th, const SMTAffineTerm& lhs, const Rational& rhs, bool is_int);
mbp::EvalFn make_cached_eval(Theory& th, const mbp::EvalFn& base_eval);
bool match_dt_ctor_eq(Term* lit, Term*& out_lhs, ApplicationTerm*& out_ctor_app);
Term* eval_term_at_ground(Theory& th,
                          Term* raw,
                          const std::unordered_map<TermVariable*, Term*>& sub,
                          std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo);
bool find_dt_ctor_idx(SortSymbol* dsym, std::string_view ctor_name, size_t& out_ci);
Term* project_cube_mbp(Theory& th,
                       const mbp::EvalFn& raw_eval_fn,
                       const std::vector<Term*>& formulas,
                       const std::vector<TermVariable*>& keep_params,
                       const std::vector<TermVariable*>& elim_vars,
                       bool use_mbp);
Term* separate_from_reach_facts(Theory& th,
                                const ChcProblem& prob,
                                const ChcPropSolver& prop,
                                uint32_t rel_id,
                                Term* pred_cube,
                                const mbp::EvalFn& eval_fn);
std::vector<Term*> extract_rel_model_vals(const ChcProblem& prob,
                                          uint32_t rel_id,
                                          const mbp::EvalFn& eval_fn);
size_t count_lemma_disjuncts(Term* lemma);
void negate_lemma_to_cube_lits(Theory& th, Term* lemma, std::vector<Term*>& out_lits);

struct SpacerEngine {
    static GuidanceConfig make_gg_cfg(const SpacerConfig& c) {
        GuidanceConfig g;
        g.cluster_threshold = c.gg_cluster_threshold;
        g.max_clusters_per_rel = c.gg_max_clusters_per_rel;
        return g;
    }

    const ChcProblem& prob;
    SpacerConfig cfg;
    const TimeoutHandler* timeout;
    SpacerResult res;
    Theory& th;
    const uint32_t num_rels;

    ChcPropSolver prop;
    const std::vector<BigInt> problem_int_consts;
    const std::vector<Rational> problem_rat_consts;

    std::vector<std::vector<LemmaEntry>> rel_lemmas;
    std::vector<std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq>> lemma_idx_map;
    std::vector<std::unordered_map<std::string, DriftBucket>> drift_buckets;

    const bool gg_enabled;
    const bool prob_is_linear;
    ChcGlobalGuide guide;
    uint32_t gg_may_pobs_spawned = 0;
    uint32_t gg_verifications = 0;
    uint64_t gg_clause_checks = 0;
    int64_t gg_elapsed_us = 0;
    uint32_t gg_lemmas_absorbed = 0;
    uint32_t init_inf_checks = 0;

    std::vector<size_t> rel_max_clause_dag;
    std::vector<size_t> rel_total_clause_dag;
    std::vector<bool> rel_has_body_clause;
    std::vector<std::vector<uint32_t>> rel_nonfact_clauses;
    std::vector<std::vector<uint32_t>> rel_body_rels_uniq;
    size_t max_problem_rel_dag = 0;
    size_t max_problem_arity = 0;
    bool compact_linear = false;

    std::vector<std::unordered_map<std::string, uint32_t>> gg_failed_cache;
    std::vector<bool> rel_nonneg_seeded;
    std::vector<Pob>* active_pobs_ptr = nullptr;
    std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>* active_pq_ptr = nullptr;
    uint32_t* active_total_pobs_ptr = nullptr;
    uint32_t active_frontier_N = 0;
    bool has_new_inf_lemma = false;
    uint32_t interp_calls_total = 0;
    uint32_t interp_fail_streak = 0;
    uint32_t interp_skip_countdown = 0;

    std::vector<Pob> persistent_pobs;
    std::unordered_map<PersistentPobKey, uint32_t, PersistentPobKeyHash> persistent_pob_table;

    // Resumable session state across portfolio time slices
    bool karr_seeded = false;
    bool initial_lemmas_seeded = false;
    uint32_t cur_frontier_N = 0;
    bool terminal = false;
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> seeded_hint_seen;

    SpacerEngine(const ChcProblem& prob_in, const SpacerConfig& cfg_in,
                 const TimeoutHandler* timeout_in);

    // Core PDR helpers (chc_spacer.cpp)
    bool can_fire_nonfact_must(uint32_t r) const;
    uint64_t rel_body_rf_epoch(uint32_t r) const;
    uint8_t gg_rel_tier(uint32_t r) const;
    bool gg_budget_ok() const;
    std::vector<std::vector<std::vector<Term*>>> export_frames(uint32_t max_lvl) const;
    bool add_lemma_up_to(uint32_t r, uint32_t lvl, Term* lemma);
    std::vector<Term*> active_lemmas_at(uint32_t r, uint32_t lvl) const;
    Term* frame_formula(uint32_t r, uint32_t lvl, std::span<Term* const> args) const;
    ChcCounterexample build_cex_from_reach(uint32_t query_cid,
                                           const std::vector<uint32_t>& body_rids) const;
    void verify_and_seed_initial(uint32_t rid, Term* l, bool inductive_only = false);
    Term* project_clause_slot_mbp(const HornClause& c,
                                  size_t target_bi,
                                  uint32_t body_lvl,
                                  Term* head_cube,
                                  std::span<const int8_t> slot_modes,
                                  std::span<const uint32_t> must_rids,
                                  const mbp::EvalFn& raw_eval_fn,
                                  bool force_no_mbp = false);
    uint32_t enqueue_persistent_pob(uint32_t rel_id,
                                    uint32_t lvl,
                                    uint32_t depth,
                                    Term* cube,
                                    uint32_t parent_id,
                                    bool is_conj,
                                    uint8_t conj_gen,
                                    std::vector<Term*> mvals,
                                    std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>& pq,
                                    uint32_t& wave_pob_steps);
    bool expand_nonlinear_predecessor(bool is_query,
                                      uint32_t rel_or_qidx,
                                      uint32_t clause_local_idx,
                                      uint32_t clause_id,
                                      uint32_t body_lvl,
                                      Term* head_cube,
                                      const std::vector<Term*>& head_cube_lits,
                                      uint32_t parent_pob_id,
                                      uint32_t child_depth,
                                      bool child_is_conjecture,
                                      uint8_t child_conj_gen,
                                      std::vector<Pob>& pobs,
                                      std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>& pq,
                                      uint32_t& total_pobs_created);
    bool try_commit_unsat(uint32_t qci,
                          const std::vector<uint32_t>& body_rids,
                          uint32_t cur_N);
    void seed_verified_hints(const std::unordered_map<uint32_t, std::vector<Term*>>& hints,
                             bool inductive_only = false);
    SpacerResult solve();

    // Generalization, drift widening & Global Guidance (chc_spacer_gen.cpp)
    void try_constant_drift_widening(uint32_t rel_id,
                                     uint32_t body_lvl,
                                     uint32_t learned_lvl,
                                     const std::vector<Term*>& cube_lits);
    bool run_global_guidance(uint32_t rel_id,
                             uint32_t body_lvl,
                             uint32_t learned_lvl,
                             const std::vector<GuidanceCandidate>& candidates,
                             const std::string& triggered_key,
                             std::span<Term* const> bad_cube_lits,
                             std::span<Term* const> bad_model_vals,
                             uint8_t source_conj_gen = 0);
    std::pair<Term*, uint32_t> generalize_blocked_cube(uint32_t rel_id,
                                                       uint32_t body_lvl,
                                                       const std::vector<Term*>& orig_lits,
                                                       const std::vector<size_t>& init_core_indices,
                                                       uint32_t init_block_lvl,
                                                       uint32_t ctg_depth,
                                                       std::span<Term* const> pob_model_vals,
                                                       std::span<Term* const> proof_farkas_lits,
                                                       bool allow_expand_bnd);
};

} // namespace helix::chc::spacer_detail
