#pragma once

#include "fo/fo_arith.hpp"
#include "fo/fo_index.hpp"
#include "fo/fo_sat_subsumption.hpp"
#include "fo/fo_solver.hpp"

#include <chrono>
#include <cstdint>
#include <memory>
#include <queue>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::fo::detail {

struct InprocInductState {
    static constexpr uint32_t kMaxTriggersPerSolve = 3;
    uint32_t triggers_used = 0;
    std::unordered_set<uint64_t> tried_hashes;
};

inline Term* fo_unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool fo_is_inductive_adt_sort(const Sort* s) noexcept;
bool is_top_negated_universal_or_exists(const Term* t) noexcept;

// Discount / Otter-hybrid saturation engine instance (one per saturation pass).
class SaturationEngine {
public:
    SaturationEngine(FoTermArena& arena, const FoConfig& cfg, FoStats& stats,
                     const FoTheoryContext* tctx,
                     FoArithContext* arith_ctx,
                     std::span<Term* const> orig_assertions,
                     InprocInductState* induct_state,
                     FoProofRecorder* proof,
                     const std::unordered_map<uint32_t, uint32_t>* orig_assert_to_pid,
                     TimeoutHandler* timeout, TimeoutHandler* parent_timeout = nullptr,
                     std::span<const uint32_t> origin_map = {});

    bool init(const std::vector<std::vector<FoLit>>& init_clauses,
              const std::vector<std::vector<uint32_t>>& init_origins,
              const std::unordered_set<uint32_t>& seed_set,
              const std::vector<uint32_t>* init_proof_ids = nullptr);

    bool saturated() const noexcept {
        return saturated_ && !lrs_dropped_any_ && !limit_dropped_any_ &&
               !inference_truncated_ && !hit_step_cap_;
    }

    // Strict soundness predicate for claiming pure-FO `LBool::SAT` on complete saturation:
    // requires empty passive queue, ZERO drops/pruning/truncations/caps, ZERO AVATAR splits,
    // ZERO subterm abstractions, and clean Discount mode.
    bool saturated_for_sat() const noexcept {
        return saturated() &&
               avatar_.num_splits() == 0 &&
               !cfg_.otter_passive_units &&
               stats_.subterm_abstractions == 0 &&
               !is_expired();
    }

    uint64_t avatar_splits_count() const noexcept { return avatar_.num_splits(); }
    const std::vector<uint32_t>& unsat_origins() const noexcept { return unsat_origins_; }

    LBool run(uint64_t given_limit);

private:
    static constexpr uint32_t kNoClause = 0xFFFFFFFFu;
    static constexpr uint16_t kBank1 = 32768u;

    struct WeightItem {
        uint32_t score = 0;
        uint32_t id = 0;
        bool operator>(const WeightItem& o) const noexcept {
            if (score != o.score) return score > o.score;
            return id > o.id;
        }
    };

    // Compact POD subterm occurrence (zero per-entry heap allocations).
    struct SubtermPos {
        uint32_t cid = 0;
        uint32_t lit_idx = 0;
        uint32_t path_offset = 0;
        uint16_t path_len = 0;
        bool in_rhs = false;
        TermSig sig;
        FoTermId subterm = kNullTerm;
    };

    struct SupFromEntry {
        uint32_t cid = 0;
        uint32_t lit_idx = 0;
        TermSig sig;
        FoTermId from_lhs = kNullTerm;
        FoTermId from_rhs = kNullTerm;
    };

    bool is_expired() const noexcept {
        return (timeout_ && timeout_->is_termination_requested()) ||
               (parent_timeout_ && parent_timeout_->is_termination_requested());
    }

    bool shield_abs() const noexcept {
        return cfg_.enable_subterm_abstraction && arith_ctx_ && arith_ctx_->has_uf_and_arith();
    }

    static inline uint64_t sym_bloom_bit(FoSymId sym) noexcept {
        return 1ULL << (((sym * 0x9e3779b9u) >> 26) & 63u);
    }

    // Core loop / passive / AVATAR helpers (fo_solver.cpp)
    void update_lrs_limit(uint64_t given_in_run);
    bool is_duplicate_clause(const std::vector<FoLit>& lits,
                             const std::vector<uint32_t>& splits,
                             uint32_t ignore_id = kNoClause) const;
    void record_seen_clause(uint32_t cid);
    void sync_sym_tables();
    void mark_dead(uint32_t cid) noexcept;
    uint32_t alloc_clause(std::vector<FoLit> lits,
                          std::vector<uint32_t> splits,
                          std::vector<uint32_t> origins,
                          bool is_backup = false,
                          uint8_t goal_dist = 255,
                          uint32_t proof_id = kNoProofStep);
    void index_unit_clause(uint32_t cid);
    uint32_t compute_goal_relative_weight(const FoClause& c) const noexcept;
    uint32_t clause_priority_score(const FoClause& c) const noexcept;
    void push_passive(uint32_t cid);
    uint32_t pop_next_passive(uint64_t pick_idx);
    void freeze_clause(uint32_t cid);
    bool apply_avatar_diff(const FoAvatar::SplitOutcome& so);
    bool handle_empty_clause_event(const std::vector<uint32_t>& splits,
                                   const std::vector<uint32_t>& origins,
                                   uint32_t clause_pid = kNoProofStep);

    // Simplification, ingestion, demodulation, subsumption, compaction (fo_simplify.cpp)
    bool ingest_clause(std::vector<FoLit> lits,
                       std::vector<uint32_t> splits,
                       std::vector<uint32_t> origins,
                       bool allow_split = true,
                       uint8_t goal_dist = 255,
                       uint32_t incoming_pid = kNoProofStep,
                       const char* rule_name = nullptr,
                       const std::vector<uint32_t>* parent_pids = nullptr,
                       bool allow_abs = true,
                       bool is_input = false);
    FoTermId demodulate_term(FoTermId t,
                             uint32_t target_cid,
                             std::vector<uint32_t>& used_splits,
                             std::vector<uint32_t>& used_origins,
                             std::vector<uint32_t>* used_pids,
                             bool& changed,
                             uint32_t& steps);
    int match_unit_against_lit(const FoClause& ac, const FoLit& tl) const;
    FoTermId sub_demod_term(FoTermId t, const FoClause& cl, size_t lit_idx,
                            std::vector<uint32_t>& used_origins,
                            std::vector<uint32_t>* used_pids,
                            bool& changed, uint32_t& steps);
    bool forward_simplify(FoClause& cl, bool& out_taut, bool& out_subsumed);
    FoTermId rewrite_term_with_rule(FoTermId t, FoTermId g_lhs, FoSymId g_lhs_sym,
                                    FoTermId g_rhs, bool& rewritten);
    void backward_simplify(const FoClause& given, std::vector<GenClause>& requeue);
    uint64_t estimate_memory_bytes() const noexcept;
    void compact_dead_indices(uint32_t protected_gid = kNoClause);

    // Active indexing & inference generation (fo_infer.cpp)
    void index_subterms_of(uint32_t cid, uint32_t lit_idx, bool in_rhs,
                           FoTermId root, std::vector<uint16_t>& path);
    void add_sup_from(uint32_t cid, uint32_t lit_idx, FoTermId from_l, FoTermId from_r);
    void activate_clause(uint32_t cid);
    void superpose_one(const FoClause& from_c, uint32_t from_li,
                       FoTermId from_l, FoTermId from_r,
                       const TermSig& from_sig,
                       const SubtermPos& into_pos,
                       std::span<const uint16_t> into_path,
                       std::vector<GenClause>& out);
    void resolve_ext_pair(const FoClause& ext_c, uint32_t ext_eq_idx,
                          const FoClause& neq_c, uint32_t neq_idx,
                          std::vector<GenClause>& out);
    bool has_potential_unit_for(const FoLit& lit) const noexcept;
    void gather_complementary_units(const FoLit& lit, std::vector<uint32_t>& out_units) const;
    void run_ur_on_clause(const FoClause& c,
                          int pinned_lit,
                          const FoClause* pinned_unit,
                          std::vector<GenClause>& out,
                          size_t max_out);
    void generate_ur_resolution(const FoClause& g, std::vector<GenClause>& out);
    void generate_inferences(const FoClause& g, std::vector<GenClause>& out);

    // In-processing induction & theory reconstruction (fo_inproc_induct.cpp)
    bool is_reconstructible_term(FoTermId t) const noexcept;
    bool is_inproc_induct_candidate(const FoClause& cl) const noexcept;
    void maybe_record_induct_candidate(const FoClause& cl);
    bool translate_induct_lemma_to_fo(const Term* lemma,
                                      std::vector<FoLit>& out_lits);
    bool run_inproc_induction(const FoClause& cand);
    bool check_inproc_induct_candidates();

    FoTermArena& arena_;
    const FoConfig& cfg_;
    FoStats& stats_;
    const FoTheoryContext* tctx_;
    FoArithContext* arith_ctx_ = nullptr;
    std::span<Term* const> orig_assertions_;
    std::span<const uint32_t> origin_map_;
    InprocInductState* induct_state_ = nullptr;
    FoProofRecorder* proof_ = nullptr;
    const std::unordered_map<uint32_t, uint32_t>* orig_assert_to_pid_ = nullptr;
    TimeoutHandler* timeout_;
    TimeoutHandler* parent_timeout_;
    FoAvatar avatar_;
    bool has_quant_axioms_ = false;
    uint32_t derived_abs_count_ = 0;
    std::vector<uint32_t> induct_cand_cids_;

    std::vector<std::unique_ptr<FoClause>> clauses_;
    std::vector<uint32_t> age_q_;
    size_t age_head_ = 0;
    std::priority_queue<WeightItem, std::vector<WeightItem>, std::greater<WeightItem>> weight_q_;
    uint64_t live_passive_count_ = 0;

    std::vector<uint32_t> active_clauses_;
    std::vector<uint32_t> active_multi_nosym_;
    bool has_active_multi_ = false;
    bool has_sub_demod_rules_ = false;

    FoGroundCC ground_cc_;
    FoGlobalSubsumption global_sub_;

    // Reusable scratch buffers (zero per-clause / per-given heap churn).
    std::vector<DemodEntry> demod_cands_;
    std::vector<PredLitEntry> pred_cands_;
    std::vector<uint32_t> into_cands_;
    std::vector<SupFromEntry> from_cands_;
    std::vector<SubtermPos> g_positions_;
    std::vector<uint16_t> g_path_pool_;
    std::vector<GenClause> bwd_requeue_;
    std::vector<GenClause> generated_;
    std::vector<uint32_t> gs_pids_;
    std::vector<uint32_t> fs_orig_splits_;
    std::vector<uint32_t> fs_orig_origins_;
    std::vector<FoLit> fs_orig_lits_;
    std::vector<uint32_t> fs_demod_splits_;
    std::vector<uint32_t> fs_demod_origins_;
    std::vector<uint32_t> fs_demod_pids_;
    std::vector<uint32_t> fs_sd_pids_;
    std::vector<uint32_t> fs_ur_pids_;
    std::vector<FoLit> bwd_kept_;
    std::vector<FoLit> bwd_nlits_;
    std::vector<FoSymId> bwd_gsyms_;
    std::vector<FoSymId> act_csyms_;
    std::vector<uint16_t> act_path_;

    // LRS & saturation completeness tracking.
    std::chrono::steady_clock::time_point slice_start_{};
    int64_t slice_budget_ms_ = 0;
    uint32_t lrs_weight_limit_ = 140;
    uint32_t recent_given_weight_ = 12;
    bool lrs_dropped_any_ = false;
    bool limit_dropped_any_ = false;
    bool inference_truncated_ = false;
    bool hit_step_cap_ = false;

    // Flat O(1) FoSymId-indexed tables.
    ClauseFVIndex multi_fv_idx_;
    std::vector<std::vector<uint32_t>> active_multi_by_sym_;
    std::vector<std::vector<uint32_t>> active_by_sym_;
    std::vector<std::vector<uint32_t>> unit_pred_by_sym_;
    std::vector<std::vector<uint32_t>> unit_eq_by_sym_;
    std::vector<uint32_t> unit_eq_var_;
    std::vector<std::vector<SubDemodRule>> sub_demod_by_sym_;

    // Flat POD subterm pool + path pool + O(1) FoSymId-indexed lookup.
    std::vector<SubtermPos> subterm_pool_;
    std::vector<uint16_t> path_pool_;
    std::vector<std::vector<uint32_t>> sup_into_by_sym_;

    // Extensionality Resolution indices (indexed by FoSortId).
    std::vector<std::vector<ExtClauseEntry>> ext_clauses_by_sort_;
    std::vector<std::vector<NegEqEntry>> neg_eq_by_sort_;

    // Goal/seed symbol flags for Conjecture-Relative Weighting.
    std::vector<uint8_t> goal_syms_;

    // Alpha-canonical duplicate clause table.
    std::unordered_map<uint64_t, std::vector<uint32_t>> seen_clauses_;

    // Discrimination tree indices for Demodulation, Superposition, and Binary Resolution.
    FoDiscTree<DemodEntry> demod_tree_;
    FoDiscTree<SupFromEntry> sup_from_tree_;
    std::vector<SupFromEntry> sup_from_var_;
    FoDiscTree<uint32_t> sup_into_tree_;
    FoDiscTree<PredLitEntry> pos_pred_tree_;
    FoDiscTree<PredLitEntry> neg_pred_tree_;

    // AVATAR bookkeeping & UNSAT core origins.
    std::unordered_map<uint32_t, std::vector<uint32_t>> clauses_by_comp_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> frozen_by_comp_;
    std::unordered_map<uint32_t, std::vector<uint32_t>> restore_on_deact_;
    std::unordered_set<uint32_t> comp_seeded_;
    std::vector<uint32_t> unsat_origins_;
    bool saturated_ = false;
};

} // namespace helix::fo::detail
