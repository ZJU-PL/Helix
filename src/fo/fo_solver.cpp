#include "fo/fo_solver.hpp"
#include "fo/fo_saturation_internal.hpp"

#include "fo/fo_arith.hpp"
#include "fo/fo_clausifier.hpp"
#include "fo/fo_proof.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/term_utils.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <memory>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::fo {

namespace detail {

SaturationEngine::SaturationEngine(FoTermArena& arena, const FoConfig& cfg, FoStats& stats,
                 const FoTheoryContext* tctx,
                 FoArithContext* arith_ctx,
                 std::span<Term* const> orig_assertions,
                 InprocInductState* induct_state,
                 FoProofRecorder* proof,
                 const std::unordered_map<uint32_t, uint32_t>* orig_assert_to_pid,
                 TimeoutHandler* timeout, TimeoutHandler* parent_timeout,
                 std::span<const uint32_t> origin_map)
    : arena_(arena), cfg_(cfg), stats_(stats), tctx_(tctx),
      arith_ctx_(arith_ctx), orig_assertions_(orig_assertions),
      origin_map_(origin_map),
      induct_state_(induct_state), proof_(proof),
      orig_assert_to_pid_(orig_assert_to_pid),
      timeout_(timeout), parent_timeout_(parent_timeout),
      lrs_weight_limit_(cfg.max_clause_weight),
      active_multi_by_sym_(arena.num_syms()),
      active_by_sym_(arena.num_syms()),
      unit_pred_by_sym_(arena.num_syms()),
      unit_eq_by_sym_(arena.num_syms()),
      sub_demod_by_sym_(arena.num_syms()),
      sup_into_by_sym_(arena.num_syms()),
      ext_clauses_by_sort_(arena.num_sorts()),
      neg_eq_by_sort_(arena.num_sorts()),
      goal_syms_(arena.num_syms(), 0u) {
    avatar_.set_timeout(timeout);
    if (tctx_ && tctx_->has_theory) {
        avatar_.set_theory_context(&arena_, tctx_);
    }
    if (timeout && timeout->has_timeout()) {
        slice_budget_ms_ = timeout->remaining_ms();
    }
    for (Term* a : orig_assertions_) {
        if (a && term_contains_quantifier(a)) {
            has_quant_axioms_ = true;
            break;
        }
    }
    slice_start_ = std::chrono::steady_clock::now();
}


bool SaturationEngine::init(const std::vector<std::vector<FoLit>>& init_clauses,
          const std::vector<std::vector<uint32_t>>& init_origins,
          const std::unordered_set<uint32_t>& seed_set,
          const std::vector<uint32_t>* init_proof_ids) {
    stats_.input_clauses = init_clauses.size();

    // Collect conjecture / seed symbols for goal-relative weighting (`cfg_.goal_symbol_boost`).
    if (cfg_.goal_symbol_boost && !seed_set.empty()) {
        std::vector<FoSymId> sbuf;
        for (uint32_t sci : seed_set) {
            if (sci >= init_clauses.size()) continue;
            sbuf.clear();
            for (const FoLit& l : init_clauses[sci]) {
                arena_.collect_syms(l.lhs, sbuf);
                if (l.is_eq) arena_.collect_syms(l.rhs, sbuf);
            }
            for (FoSymId s : sbuf) {
                if (s < goal_syms_.size() && !arena_.sym_info(s).is_curried_app) {
                    goal_syms_[s] = 1u;
                }
            }
        }
    }

    // Ingest seed/goal clauses & unit clauses FIRST so ground rewrite rules and goal facts
    // immediately simplify background axioms and sit near the front of `age_q_`!
    std::vector<size_t> order(init_clauses.size());
    for (size_t i = 0; i < init_clauses.size(); ++i) order[i] = i;
    auto rank = [&](size_t i) -> uint8_t {
        const bool is_seed = seed_set.count(static_cast<uint32_t>(i)) != 0;
        const bool is_unit = init_clauses[i].size() == 1;
        if (is_seed && is_unit) return 0;
        if (is_unit) return 1;
        if (is_seed) return 2;
        return 3;
    };
    std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
        return rank(a) < rank(b);
    });

    const bool has_th = (tctx_ && tctx_->has_theory);
    if (has_th) avatar_.set_defer_theory_check(true);

    for (size_t i : order) {
        if (is_expired()) {
            if (has_th) avatar_.set_defer_theory_check(false);
            return false;
        }
        std::vector<FoLit> copy = init_clauses[i];
        std::vector<uint32_t> orig = (i < init_origins.size()) ? init_origins[i] : std::vector<uint32_t>{};
        uint32_t pid = (init_proof_ids && i < init_proof_ids->size()) ? (*init_proof_ids)[i] : kNoProofStep;
        uint8_t gdist = seed_set.count(static_cast<uint32_t>(i)) ? 0u : 255u;
        if (ingest_clause(std::move(copy), {}, std::move(orig), true, gdist, pid, nullptr, nullptr,
                          /*allow_abs=*/false, /*is_input=*/true)) {
            if (has_th) avatar_.set_defer_theory_check(false);
            stats_.unsat_proved = true;
            return true;
        }
    }

    if (has_th) {
        avatar_.set_defer_theory_check(false);
        auto to = avatar_.check_theory_model();
        stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
        if (to.sat_unsat) {
            unsat_origins_ = std::move(to.unsat_origins);
            if (proof_) {
                uint32_t rpid = proof_->record_step(
                    to.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                    to.unsat_proof_ids, {});
                proof_->set_refutation(rpid);
            }
            stats_.unsat_proved = true;
            return true;
        }
        if (to.model_changed && apply_avatar_diff(to)) {
            stats_.unsat_proved = true;
            return true;
        }
    }
    return false;
}


LBool SaturationEngine::run(uint64_t given_limit) {
    saturated_ = false;
    hit_step_cap_ = false;
    uint64_t picks = 0;
    const uint64_t start_given = stats_.given_clauses;
    const uint64_t start_gen = stats_.generated_clauses;
    while (true) {
        if (is_expired()) {
            hit_step_cap_ = true;
            return LBool::UNKNOWN;
        }
        const uint64_t given_in_run = stats_.given_clauses - start_given;
        if (given_in_run >= given_limit ||
            stats_.generated_clauses - start_gen >= cfg_.max_generated_clauses) {
            hit_step_cap_ = true;
            return LBool::UNKNOWN;
        }

        if (cfg_.enable_lrs && slice_budget_ms_ >= 200 && given_in_run >= 300 &&
            (given_in_run & 63u) == 0) {
            update_lrs_limit(given_in_run);
        }

        uint32_t gid = pop_next_passive(picks++);
        if (gid == kNoClause) {
            // Before declaring saturation on an inductive problem, check queued ground goals!
            if (!induct_cand_cids_.empty() && check_inproc_induct_candidates()) {
                stats_.unsat_proved = true;
                return LBool::UNSAT;
            }
            if (pop_next_passive(picks) != kNoClause) {
                continue;
            }
            saturated_ = true;
            return LBool::UNKNOWN;
        }

        FoClause* g = clauses_[gid].get();
        if (!g || g->is_dead || g->is_frozen || g->is_active) continue;
        if (cfg_.enable_avatar && !avatar_.all_active(g->splits)) {
            freeze_clause(gid);
            continue;
        }
        if (g->lits.size() > 1) {
            recent_given_weight_ = (recent_given_weight_ * 3u + g->weight) / 4u;
        }

        // Re-simplify a COPY of the given clause against current Active set (Discount/Otter loop).
        FoClause simp;
        simp.id = gid;
        simp.lits = g->lits;
        simp.splits = g->splits;
        simp.origins = g->origins;
        simp.proof_id = g->proof_id;
        simp.fv = g->fv;
        bool became_taut = false;
        bool became_subsumed = false;
        bool modified = forward_simplify(simp, became_taut, became_subsumed);
        if (became_taut || became_subsumed) {
            mark_dead(gid);
            continue;
        }
        if (simp.lits.empty()) {
            if (handle_empty_clause_event(simp.splits, simp.origins, simp.proof_id)) {
                stats_.unsat_proved = true;
                return LBool::UNSAT;
            }
            mark_dead(gid);
            continue;
        }
        if (modified) {
            uint8_t gd = g->goal_dist;
            mark_dead(gid);
            if (ingest_clause(std::move(simp.lits), std::move(simp.splits),
                              std::move(simp.origins), true, gd, simp.proof_id)) {
                stats_.unsat_proved = true;
                return LBool::UNSAT;
            }
            continue;
        }

        ++stats_.given_clauses;
        maybe_record_induct_candidate(*g);

        // Periodic in-processing induction checkpoints (zero cost on fast non-inductive problems!).
        const uint64_t given_now = stats_.given_clauses - start_given;
        if ((given_now == 12 || given_now == 48 || given_now == 160) &&
            !induct_cand_cids_.empty()) {
            if (check_inproc_induct_candidates()) {
                stats_.unsat_proved = true;
                return LBool::UNSAT;
            }
        }

        if ((stats_.given_clauses & 511u) == 0 ||
            (live_passive_count_ > cfg_.soft_retained_clause_watermark &&
             (stats_.given_clauses & 63u) == 0)) {
            compact_dead_indices(gid);
        }

        // Backward simplification of Active by `g` (only when `g.splits ⊆ target.splits`).
        bwd_requeue_.clear();
        backward_simplify(*g, bwd_requeue_);
        if (is_expired()) {
            hit_step_cap_ = true;
            return LBool::UNKNOWN;
        }

        // Add `g` to Active and indices.
        activate_clause(gid);

        // Re-ingest clauses rewritten by backward demodulation / unit resolution.
        for (GenClause& gc : bwd_requeue_) {
            if (is_expired()) {
                hit_step_cap_ = true;
                return LBool::UNKNOWN;
            }
            uint8_t ngd = (g->goal_dist < 4) ? static_cast<uint8_t>(g->goal_dist + 1) : 255u;
            if (ingest_clause(std::move(gc.lits), std::move(gc.splits),
                              std::move(gc.origins), true, ngd, kNoProofStep,
                              gc.rule_name, &gc.parent_pids)) {
                stats_.unsat_proved = true;
                return LBool::UNSAT;
            }
        }

        if (g->is_dead || g->is_frozen || !g->is_active) continue;

        // Generating inferences between `g` and Active!
        generated_.clear();
        generate_inferences(*g, generated_);
        const uint8_t child_gd = (g->goal_dist < 5) ? static_cast<uint8_t>(g->goal_dist + 1) : 255u;

        for (GenClause& gc : generated_) {
            if (is_expired() || stats_.generated_clauses >= cfg_.max_generated_clauses) {
                hit_step_cap_ = true;
                return LBool::UNKNOWN;
            }
            if (ingest_clause(std::move(gc.lits), std::move(gc.splits),
                              std::move(gc.origins), true, child_gd, kNoProofStep,
                              gc.rule_name, &gc.parent_pids)) {
                stats_.unsat_proved = true;
                return LBool::UNSAT;
            }
        }
    }
}


void SaturationEngine::update_lrs_limit(uint64_t given_in_run) {
    auto now = std::chrono::steady_clock::now();
    int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(now - slice_start_).count();
    if (elapsed_ms * 100 < slice_budget_ms_ * 35) return;
    int64_t rem_ms = std::max<int64_t>(1, slice_budget_ms_ - elapsed_ms);
    double rate = static_cast<double>(given_in_run) / std::max(1.0, static_cast<double>(elapsed_ms));
    uint64_t est_rem = static_cast<uint64_t>(rate * static_cast<double>(rem_ms) * 1.5);
    if (weight_q_.size() > est_rem * 2 + 256) {
        uint32_t target = std::max<uint32_t>(28u, recent_given_weight_ + 18u);
        if (target < lrs_weight_limit_) {
            lrs_weight_limit_ = target;
        }
    }
}


bool SaturationEngine::is_duplicate_clause(const std::vector<FoLit>& lits,
                         const std::vector<uint32_t>& splits,
                         uint32_t ignore_id) const {
    const uint64_t h = hash_clause_lits(lits);
    auto it = seen_clauses_.find(h);
    if (it == seen_clauses_.end()) return false;
    for (uint32_t cid : it->second) {
        if (cid == ignore_id) continue;
        const FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead || c->is_backup) continue;
        if (c->lits == lits && splits_subset(c->splits, splits)) {
            return true;
        }
    }
    return false;
}


void SaturationEngine::record_seen_clause(uint32_t cid) {
    const FoClause* c = clauses_[cid].get();
    if (!c || c->is_dead || c->is_backup) return;
    const uint64_t h = hash_clause_lits(c->lits);
    auto& bucket = seen_clauses_[h];
    if (bucket.size() > 8) {
        bucket.erase(std::remove_if(bucket.begin(), bucket.end(), [&](uint32_t id) {
            const FoClause* ec = clauses_[id].get();
            return !ec || ec->is_dead || ec->is_backup;
        }), bucket.end());
    }
    bucket.push_back(cid);
}


void SaturationEngine::sync_sym_tables() {
    const size_t nsyms = arena_.num_syms();
    if (nsyms <= active_by_sym_.size()) return;
    multi_fv_idx_.ensure_syms(nsyms);
    active_multi_by_sym_.resize(nsyms);
    active_by_sym_.resize(nsyms);
    unit_pred_by_sym_.resize(nsyms);
    unit_eq_by_sym_.resize(nsyms);
    sub_demod_by_sym_.resize(nsyms);
    sup_into_by_sym_.resize(nsyms);
    goal_syms_.resize(nsyms, 0u);
}


void SaturationEngine::mark_dead(uint32_t cid) noexcept {
    FoClause* c = clauses_[cid].get();
    if (!c || c->is_dead) return;
    if (!c->is_active && !c->is_frozen && !c->is_backup && live_passive_count_ > 0) {
        --live_passive_count_;
    }
    c->is_dead = true;
    c->is_active = false;
}


uint32_t SaturationEngine::alloc_clause(std::vector<FoLit> lits,
                      std::vector<uint32_t> splits,
                      std::vector<uint32_t> origins,
                      bool is_backup,
                      uint8_t goal_dist,
                      uint32_t proof_id) {
    sync_sym_tables();
    uint32_t id = static_cast<uint32_t>(clauses_.size());
    auto cl = std::make_unique<FoClause>();
    cl->id = id;
    cl->age = id;
    cl->lits = std::move(lits);
    cl->splits = std::move(splits);
    cl->origins = std::move(origins);
    cl->proof_id = proof_id;
    cl->is_backup = is_backup;
    cl->goal_dist = goal_dist;
    if (!is_backup) {
        finalize_clause_meta(arena_, *cl, cfg_.smart_selection, arith_ctx_, shield_abs(), cfg_.lit_selection);
        ++stats_.generated_clauses;
    }
    clauses_.push_back(std::move(cl));
    return id;
}

// Index unit clause `cid` into unit subsumption & demodulation tables.

void SaturationEngine::index_unit_clause(uint32_t cid) {
    const FoClause* c = clauses_[cid].get();
    if (!c || c->lits.size() != 1) return;
    const FoLit& ul = c->lits[0];
    if (!ul.is_eq) {
        unit_pred_by_sym_[arena_.sym_of(ul.lhs)].push_back(cid);
    } else {
        if (is_var(ul.lhs) || is_var(ul.rhs)) {
            unit_eq_var_.push_back(cid);
        } else {
            FoSymId sl = arena_.sym_of(ul.lhs);
            FoSymId sr = arena_.sym_of(ul.rhs);
            unit_eq_by_sym_[sl].push_back(cid);
            if (sr != sl) unit_eq_by_sym_[sr].push_back(cid);
        }
        if (ul.positive) {
            if (c->is_oriented_unit_eq) {
                if (!is_var(ul.lhs)) {
                    demod_tree_.insert(arena_, ul.lhs, DemodEntry{cid, ul.lhs, ul.rhs});
                }
            } else if (ul.lhs != ul.rhs) {
                KboOrd o = kbo_compare(arena_, ul.lhs, ul.rhs);
                if (o == KboOrd::INCOMP) {
                    if (!is_var(ul.lhs)) demod_tree_.insert(arena_, ul.lhs, DemodEntry{cid, ul.lhs, ul.rhs});
                    if (!is_var(ul.rhs)) demod_tree_.insert(arena_, ul.rhs, DemodEntry{cid, ul.rhs, ul.lhs});
                }
            }
        }
    }
}


uint32_t SaturationEngine::compute_goal_relative_weight(const FoClause& c) const noexcept {
    uint32_t w = 0;
    auto walk = [&](auto& self, FoTermId t) noexcept -> void {
        if (is_var(t)) {
            w += 1u;
            return;
        }
        const FoSymId sym = arena_.sym_of(t);
        w += (sym < goal_syms_.size() && goal_syms_[sym]) ? 1u : 3u;
        const uint32_t off = arena_.node(t).args_offset;
        const uint16_t ar = arena_.arity_of(t);
        for (uint16_t i = 0; i < ar; ++i) {
            self(self, arena_.arg_at(off, i));
        }
    };
    for (const FoLit& l : c.lits) {
        walk(walk, l.lhs);
        if (l.is_eq) walk(walk, l.rhs);
        w += 1u;
    }
    return w;
}


uint32_t SaturationEngine::clause_priority_score(const FoClause& c) const noexcept {
    if (cfg_.goal_symbol_boost) {
        uint32_t gw = compute_goal_relative_weight(c);
        uint32_t sc = (c.lits.size() == 1) ? gw : (gw * 2u + static_cast<uint32_t>(c.lits.size()));
        if (c.goal_dist == 0) sc = std::max(1u, sc / 3u);
        else if (c.goal_dist == 1) sc = std::max(1u, sc / 2u);
        else if (c.goal_dist == 2) sc = std::max(1u, (sc * 2u) / 3u);
        return sc;
    }
    uint32_t sc = c.weight * 2u + static_cast<uint32_t>(c.lits.size());
    if (c.lits.size() == 1) {
        sc = c.weight;
        if (c.is_oriented_unit_eq && c.weight <= 14) return std::max(1u, sc);
    }
    if (c.goal_dist == 0) {
        sc = std::max(1u, sc / 2u);
    } else if (c.goal_dist == 1) {
        sc = std::max(1u, (sc * 2u) / 3u);
    } else if (c.goal_dist == 2) {
        sc = std::max(1u, (sc * 3u) / 4u);
    }
    return sc;
}


void SaturationEngine::push_passive(uint32_t cid) {
    FoClause* c = clauses_[cid].get();
    if (!c || c->is_dead || c->is_active || c->is_frozen || c->is_backup) return;
    age_q_.push_back(cid);
    weight_q_.push(WeightItem{clause_priority_score(*c), cid});
    ++live_passive_count_;
}


uint32_t SaturationEngine::pop_next_passive(uint64_t pick_idx) {
    const bool pick_age = (cfg_.age_weight_ratio == 0) ||
                          ((pick_idx % (cfg_.age_weight_ratio + 1)) == 0);
    auto is_ready = [&](uint32_t id) {
        FoClause* c = clauses_[id].get();
        return c && !c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup;
    };
    if (pick_age) {
        while (age_head_ < age_q_.size()) {
            uint32_t id = age_q_[age_head_++];
            if (is_ready(id)) return id;
        }
    }
    while (!weight_q_.empty()) {
        uint32_t id = weight_q_.top().id;
        weight_q_.pop();
        if (is_ready(id)) return id;
    }
    while (age_head_ < age_q_.size()) {
        uint32_t id = age_q_[age_head_++];
        if (is_ready(id)) return id;
    }
    return kNoClause;
}


void SaturationEngine::freeze_clause(uint32_t cid) {
    FoClause* c = clauses_[cid].get();
    if (!c || c->is_dead || c->is_frozen || c->is_backup) return;
    if (!c->is_active && live_passive_count_ > 0) --live_passive_count_;
    c->is_frozen = true;
    c->is_active = false;
    for (uint32_t comp : c->splits) {
        if (!avatar_.is_comp_active(comp)) {
            frozen_by_comp_[comp].push_back(cid);
            break;
        }
    }
}


bool SaturationEngine::apply_avatar_diff(const FoAvatar::SplitOutcome& so) {
    stats_.avatar_splits = avatar_.num_splits();
    stats_.avatar_conflicts = avatar_.num_sat_conflicts();
    stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
    if (so.sat_unsat) {
        unsat_origins_ = so.unsat_origins;
        if (proof_) {
            uint32_t rpid = proof_->record_step(
                so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                so.unsat_proof_ids, {});
            proof_->set_refutation(rpid);
        }
        return true;
    }
    if (!so.model_changed) return false;

    std::vector<uint32_t> to_restore;
    for (uint32_t rcomp : so.removed_comps) {
        if (auto it = clauses_by_comp_.find(rcomp); it != clauses_by_comp_.end()) {
            for (uint32_t cid : it->second) {
                FoClause* rc = clauses_[cid].get();
                if (rc && !rc->is_dead && !rc->is_frozen && !rc->is_backup) {
                    freeze_clause(cid);
                }
            }
        }
        if (auto rit = restore_on_deact_.find(rcomp); rit != restore_on_deact_.end()) {
            for (uint32_t cid : rit->second) {
                to_restore.push_back(cid);
            }
            rit->second.clear();
        }
    }

    for (uint32_t acomp : so.added_comps) {
        if (auto fit = frozen_by_comp_.find(acomp); fit != frozen_by_comp_.end()) {
            auto list = std::move(fit->second);
            fit->second.clear();
            for (uint32_t cid : list) {
                FoClause* c = clauses_[cid].get();
                if (!c || c->is_dead || !c->is_frozen || c->is_backup) continue;
                if (avatar_.all_active(c->splits)) {
                    c->is_frozen = false;
                    push_passive(cid);
                } else {
                    for (uint32_t s : c->splits) {
                        if (!avatar_.is_comp_active(s)) {
                            frozen_by_comp_[s].push_back(cid);
                            break;
                        }
                    }
                }
            }
        }
        if (!comp_seeded_.count(acomp)) {
            comp_seeded_.insert(acomp);
            std::vector<FoLit> clits = avatar_.comp_lits(acomp);
            std::vector<uint32_t> csplits{acomp};
            uint32_t comp_pid = kNoProofStep;
            if (proof_) {
                uint32_t intro_pid = avatar_.comp_intro_proof_id(acomp);
                std::vector<uint32_t> pp;
                if (intro_pid != kNoProofStep) pp.push_back(intro_pid);
                comp_pid = proof_->record_step("avatar_component", std::move(pp), clits);
            }
            // Component assumption `C_j <- {acomp}` carries empty FO origins;
            // the SAT clause that split into `acomp` holds the assertion origins!
            if (ingest_clause(std::move(clits), std::move(csplits), {}, /*allow_split=*/false,
                              255, comp_pid)) {
                return true;
            }
        }
    }

    for (uint32_t cid : to_restore) {
        FoClause* c = clauses_[cid].get();
        if (!c || !c->is_backup) continue;
        c->is_backup = false;
        c->is_dead = false;
        c->is_active = false;
        c->is_frozen = false;
        finalize_clause_meta(arena_, *c, cfg_.smart_selection, arith_ctx_, shield_abs(), cfg_.lit_selection);
        for (uint32_t s : c->splits) {
            clauses_by_comp_[s].push_back(cid);
        }
        record_seen_clause(cid);
        if (cfg_.otter_passive_units && c->lits.size() == 1) {
            index_unit_clause(cid);
        }
        if (avatar_.all_active(c->splits)) {
            push_passive(cid);
        } else {
            freeze_clause(cid);
        }
    }
    return false;
}


bool SaturationEngine::handle_empty_clause_event(const std::vector<uint32_t>& splits,
                               const std::vector<uint32_t>& origins,
                               uint32_t clause_pid) {
    if (!cfg_.enable_avatar || splits.empty()) {
        unsat_origins_ = origins;
        if (proof_) {
            if (clause_pid != kNoProofStep && proof_->step_is_empty(clause_pid)) {
                proof_->set_refutation(clause_pid);
            } else {
                std::vector<uint32_t> pp;
                if (clause_pid != kNoProofStep) pp.push_back(clause_pid);
                uint32_t rpid = proof_->record_step("equality_resolution", std::move(pp), {});
                proof_->set_refutation(rpid);
            }
        }
        return true;
    }
    auto so = avatar_.handle_empty_clause(splits, origins, clause_pid);
    if (so.sat_unsat) {
        stats_.avatar_conflicts = avatar_.num_sat_conflicts();
        stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
        unsat_origins_ = std::move(so.unsat_origins);
        if (proof_) {
            std::vector<uint32_t> pp = so.unsat_proof_ids;
            if (pp.empty() && clause_pid != kNoProofStep) pp.push_back(clause_pid);
            uint32_t rpid = proof_->record_step(
                so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                std::move(pp), {});
            proof_->set_refutation(rpid);
        }
        return true;
    }
    return apply_avatar_diff(so);
}


} // namespace detail

using detail::InprocInductState;
using detail::SaturationEngine;

LBool FoSolver::solve(Theory& th,
                      std::span<Term* const> assertions,
                      bool enable_sine,
                      TimeoutHandler* timeout) {
    stats_ = FoStats{};
    used_assertion_indices_.clear();
    proof_trace_.clear();
    if (assertions.empty()) return LBool::UNKNOWN;

    FoConfig eff_cfg = cfg_;
    if (enable_sine) eff_cfg.enable_sine = true;

    InprocInductState induct_state;

    auto finalize_unsat_origins = [&](std::vector<uint32_t> orig) {
        used_assertion_indices_ = std::move(orig);
        std::sort(used_assertion_indices_.begin(), used_assertion_indices_.end());
        used_assertion_indices_.erase(
            std::unique(used_assertion_indices_.begin(), used_assertion_indices_.end()),
            used_assertion_indices_.end());
    };

    // Helper: run Formula-Level Pre-Clausification SInE on raw `assertions` BEFORE full clausification!
    // Preserves 100% exact 0-based original assertion indices via `origin_map` (and NEVER claims SAT!).
    auto run_formula_sine_stage = [&](double tol,
                                      uint32_t depth,
                                      bool strong_only,
                                      uint64_t given_cap,
                                      int64_t stage_ms,
                                      size_t& prev_selected_count) -> LBool {
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        FoFormulaSineResult fs = select_formula_sine_indices(th, assertions, tol, depth, strong_only);
        if (!fs.filtered || fs.selected_indices.size() == prev_selected_count) {
            return LBool::UNKNOWN;
        }
        prev_selected_count = fs.selected_indices.size();

        std::vector<Term*> sub_asserts;
        sub_asserts.reserve(fs.selected_indices.size());
        for (uint32_t idx : fs.selected_indices) sub_asserts.push_back(assertions[idx]);

        TimeoutHandler stage_to;
        if (stage_ms > 0) {
            int64_t eff_ms = stage_ms;
            if (timeout && timeout->has_timeout()) {
                eff_ms = std::min<int64_t>(eff_ms, timeout->remaining_ms());
            }
            if (eff_ms <= 10) return LBool::UNKNOWN;
            stage_to.set_timeout_ms(eff_ms);
        }
        TimeoutHandler* use_to = (stage_ms > 0) ? &stage_to : timeout;
        TimeoutHandler* parent_to = (stage_ms > 0) ? timeout : nullptr;

        FoTermArena sub_arena;
        std::unique_ptr<FoProofRecorder> sub_proof;
        if (eff_cfg.enable_proof_trace) {
            sub_proof = std::make_unique<FoProofRecorder>();
        }

        FoClausifyOptions scopts;
        scopts.enable_gve = eff_cfg.enable_gve;
        scopts.enable_ine = eff_cfg.enable_ine;
        scopts.enable_subterm_abstraction = eff_cfg.enable_subterm_abstraction;
        scopts.origin_map = fs.selected_indices;
        scopts.is_sine_filtered = true;

        FoClausifyResult scr = clausify_for_fo(th, sub_asserts, sub_arena, use_to, scopts, sub_proof.get());
        if (!scr.eligible) return LBool::UNKNOWN;

        stats_.arith_simplifications += scr.arith_simplifications;
        stats_.gve_eliminations += scr.gve_eliminations;
        stats_.ine_eliminations += scr.ine_eliminations;
        stats_.subterm_abstractions += scr.subterm_abstractions;

        const FoTheoryContext* stctx = (scr.has_theory || scr.has_inductive_sort) ? &scr.theory_ctx : nullptr;
        if (scr.trivially_unsat) {
            stats_.unsat_proved = true;
            finalize_unsat_origins(std::move(scr.unsat_origins));
            if (sub_proof) {
                if (scr.unsat_proof_id != kNoProofStep) {
                    sub_proof->set_refutation(scr.unsat_proof_id);
                } else {
                    uint32_t rpid = sub_proof->record_step("clausify", {}, {});
                    sub_proof->set_refutation(rpid);
                }
                proof_trace_ = sub_proof->finalize_reachable(sub_arena, stctx);
            }
            return LBool::UNSAT;
        }
        if (scr.clauses.empty()) return LBool::UNKNOWN;

        FoArithContext sub_arith;
        FoArithContext* sub_arith_ptr = nullptr;
        if (scr.has_theory) {
            sub_arith.init(th, sub_arena, scr.theory_ctx);
            if (sub_arith.has_arith()) sub_arith_ptr = &sub_arith;
        }

        std::unordered_map<uint32_t, uint32_t> sub_orig_to_pid;
        if (sub_proof) {
            for (size_t i = 0; i < scr.clause_origins.size() && i < scr.clause_proof_ids.size(); ++i) {
                if (scr.clause_origins[i].size() == 1 && scr.clause_proof_ids[i] != kNoProofStep) {
                    sub_orig_to_pid.emplace(scr.clause_origins[i][0], scr.clause_proof_ids[i]);
                }
            }
        }
        const size_t sub_ckpt = sub_proof ? sub_proof->checkpoint() : 0;
        std::unordered_set<uint32_t> sub_seeds(scr.seed_clauses.begin(), scr.seed_clauses.end());

        // Split the stage budget across two complementary strategies on the SInE subset:
        // (a) Clean Discount ClassicNeg + InvFreq KBO (fastest on Boogie/Why3/Dafny UFDTLIA VCs!)
        // (b) Otter + Conjecture-relative weight + SmartKBO (crushes goal-directed FOF/CNF!)
        const int64_t pass0_ms = (stage_ms > 0) ? std::max<int64_t>(35, (stage_ms * 55) / 100) : 0;
        for (int pass = 0; pass < 2; ++pass) {
            if (use_to && use_to->is_termination_requested()) break;
            if (parent_to && parent_to->is_termination_requested()) break;
            FoConfig pcfg = eff_cfg;
            pcfg.allow_sat_on_complete_saturation = false; // SInE subset NEVER claims SAT!
            if (pass == 0) {
                pcfg.smart_selection = false;
                pcfg.lit_selection = FoLitSelection::ClassicNeg;
                pcfg.goal_symbol_boost = false;
                pcfg.otter_passive_units = false;
                pcfg.age_weight_ratio = 5;
            } else {
                pcfg.smart_selection = true;
                pcfg.lit_selection = FoLitSelection::SmartKBO;
                pcfg.goal_symbol_boost = true;
                pcfg.otter_passive_units = true;
                pcfg.age_weight_ratio = 3;
            }
            sub_arena.set_ordering(TermOrdering::KBO);
            sub_arena.assign_kbo_precedences(PrecOrder::InvFreq);
            if (sub_proof) sub_proof->truncate(sub_ckpt);

            TimeoutHandler pass_to;
            TimeoutHandler* p_use = use_to;
            TimeoutHandler* p_par = parent_to;
            if (pass == 0 && pass0_ms > 0) {
                pass_to.set_timeout_ms(pass0_ms);
                p_use = &pass_to;
                p_par = use_to;
            }
            SaturationEngine eng(sub_arena, pcfg, stats_, stctx, sub_arith_ptr,
                                 sub_asserts, &induct_state, sub_proof.get(),
                                 sub_proof ? &sub_orig_to_pid : nullptr,
                                 p_use, p_par, fs.selected_indices);
            if (eng.init(scr.clauses, scr.clause_origins, sub_seeds,
                         sub_proof ? &scr.clause_proof_ids : nullptr) ||
                eng.run(given_cap) == LBool::UNSAT) {
                finalize_unsat_origins(eng.unsat_origins());
                if (sub_proof && sub_proof->refutation_id() != kNoProofStep) {
                    proof_trace_ = sub_proof->finalize_reachable(sub_arena, stctx);
                }
                return LBool::UNSAT;
            }
            if (eng.saturated() && !scr.has_theory && !scr.has_inductive_sort) {
                break; // Pure-FO SInE subset saturated without refutation; don't waste Pass 1!
            }
        }
        return LBool::UNKNOWN;
    };

    // 1. Formula-Level Pre-Clausification SInE:
    //    - When `enable_sine == true` and `assertions.size() > 80`: run tight + medium formula SInE FIRST
    //      with bounded budget (~30% total) so full clausification still has ~70% budget if needed!
    //    - When `enable_sine == false`, `!allow_sat_on_complete_saturation`, and `assertions.size() > 1500`:
    //      run one fast tight Pre-Clausification SInE probe FIRST before full clausification.
    bool ran_formula_sine = false;
    size_t prev_formula_sine_n = 0;
    if (eff_cfg.enable_sine && assertions.size() > 80) {
        ran_formula_sine = true;
        int64_t rem0 = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
        int64_t ms_s1 = std::min<int64_t>(240, std::max<int64_t>(60, (rem0 * 14) / 100));
        if (run_formula_sine_stage(1.35, 4u, /*strong_only=*/true,
                                   std::min<uint64_t>(4000, eff_cfg.max_given_clauses / 5),
                                   ms_s1, prev_formula_sine_n) == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        int64_t rem1 = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
        int64_t ms_s2 = std::min<int64_t>(280, std::max<int64_t>(60, (rem1 * 18) / 100));
        if (run_formula_sine_stage(eff_cfg.sine_tolerance, eff_cfg.sine_depth, /*strong_only=*/false,
                                   eff_cfg.max_given_clauses / 3,
                                   ms_s2, prev_formula_sine_n) == LBool::UNSAT) {
            return LBool::UNSAT;
        }
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
    } else if (!eff_cfg.enable_sine && !eff_cfg.allow_sat_on_complete_saturation && assertions.size() > 1500) {
        int64_t rem0 = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
        if (rem0 >= 200) {
            ran_formula_sine = true;
            int64_t ms_fast = std::min<int64_t>(180, std::max<int64_t>(60, (rem0 * 10) / 100));
            if (run_formula_sine_stage(1.35, 4u, /*strong_only=*/true,
                                       std::min<uint64_t>(4000, eff_cfg.max_given_clauses / 5),
                                       ms_fast, prev_formula_sine_n) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        }
    }

    // 2. Full Clausification (with automatic Pre-Clausification SInE fallback on clause-limit hit!).
    FoTermArena arena;
    std::unique_ptr<FoProofRecorder> proof_rec;
    if (eff_cfg.enable_proof_trace) {
        proof_rec = std::make_unique<FoProofRecorder>();
    }

    FoClausifyOptions copts;
    copts.enable_gve = eff_cfg.enable_gve;
    copts.enable_ine = eff_cfg.enable_ine;
    copts.enable_subterm_abstraction = eff_cfg.enable_subterm_abstraction;

    FoClausifyResult cr = clausify_for_fo(th, assertions, arena, timeout, copts, proof_rec.get());
    if (!cr.eligible) {
        if (cr.clause_limit_hit && assertions.size() > 80 &&
            !(timeout && timeout->is_termination_requested())) {
            int64_t rem = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 2000;
            if (run_formula_sine_stage(1.25, 4u, /*strong_only=*/true,
                                       eff_cfg.max_given_clauses / 3,
                                       std::max<int64_t>(80, rem / 2), prev_formula_sine_n) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
            if (run_formula_sine_stage(eff_cfg.sine_tolerance, eff_cfg.sine_depth, /*strong_only=*/false,
                                       eff_cfg.max_given_clauses / 2,
                                       0, prev_formula_sine_n) == LBool::UNSAT) {
                return LBool::UNSAT;
            }
        }
        return LBool::UNKNOWN;
    }

    stats_.arith_simplifications += cr.arith_simplifications;
    stats_.gve_eliminations += cr.gve_eliminations;
    stats_.ine_eliminations += cr.ine_eliminations;
    stats_.subterm_abstractions += cr.subterm_abstractions;

    const FoTheoryContext* tctx = (cr.has_theory || cr.has_inductive_sort) ? &cr.theory_ctx : nullptr;

    if (cr.trivially_unsat) {
        stats_.unsat_proved = true;
        finalize_unsat_origins(std::move(cr.unsat_origins));
        if (proof_rec) {
            if (cr.unsat_proof_id != kNoProofStep) {
                proof_rec->set_refutation(cr.unsat_proof_id);
            } else {
                uint32_t rpid = proof_rec->record_step("clausify", {}, {});
                proof_rec->set_refutation(rpid);
            }
            proof_trace_ = proof_rec->finalize_reachable(arena, tctx);
        }
        return LBool::UNSAT;
    }
    if (cr.clauses.empty()) {
        if (eff_cfg.allow_sat_on_complete_saturation && cr.sat_complete) {
            stats_.sat_proved = true;
            return LBool::SAT;
        }
        return LBool::UNKNOWN;
    }

    // Detect EPR (Effectively Propositional / Bernays-Schönfinkel): pure FO with zero non-nullary functions!
    bool is_epr = !cr.has_theory && !cr.has_dt && !cr.has_bool_proxy;
    if (is_epr) {
        for (uint32_t s = 0; s < arena.num_syms(); ++s) {
            const auto& si = arena.sym_info(s);
            if (!si.is_pred && !si.arg_sorts.empty()) {
                is_epr = false;
                break;
            }
        }
    }
    uint32_t max_in_lits = 0;
    uint32_t max_in_weight = 0;
    for (const auto& cl : cr.clauses) {
        if (cl.size() > max_in_lits) max_in_lits = static_cast<uint32_t>(cl.size());
        uint32_t w = 0;
        for (const FoLit& l : cl) {
            w += arena.weight_of(l.lhs) + (l.is_eq ? arena.weight_of(l.rhs) : 0u) + 1u;
        }
        if (w > max_in_weight) max_in_weight = w;
    }
    if (is_epr) {
        eff_cfg.max_clause_lits = std::max<uint32_t>(eff_cfg.max_clause_lits, std::max<uint32_t>(256u, max_in_lits * 2u));
        eff_cfg.max_clause_weight = std::max<uint32_t>(eff_cfg.max_clause_weight, std::max<uint32_t>(4096u, max_in_weight * 2u));
        if (max_in_weight > 100u || max_in_lits > 24u) {
            eff_cfg.enable_lrs = false;
        }
    }

    FoArithContext arith_ctx;
    FoArithContext* arith_ptr = nullptr;
    if (cr.has_theory) {
        arith_ctx.init(th, arena, cr.theory_ctx);
        if (arith_ctx.has_arith()) arith_ptr = &arith_ctx;
    }

    std::unordered_map<uint32_t, uint32_t> orig_assert_to_pid;
    if (proof_rec) {
        for (size_t i = 0; i < cr.clause_origins.size() && i < cr.clause_proof_ids.size(); ++i) {
            if (cr.clause_origins[i].size() == 1 && cr.clause_proof_ids[i] != kNoProofStep) {
                orig_assert_to_pid.emplace(cr.clause_origins[i][0], cr.clause_proof_ids[i]);
            }
        }
    }
    const size_t base_proof_ckpt = proof_rec ? proof_rec->checkpoint() : 0;

    auto record_unsat_and_proof = [&](const std::vector<uint32_t>& orig) {
        finalize_unsat_origins(orig);
        if (proof_rec && proof_rec->refutation_id() != kNoProofStep) {
            proof_trace_ = proof_rec->finalize_reachable(arena, tctx);
        }
    };

    std::unordered_set<uint32_t> seed_set(cr.seed_clauses.begin(), cr.seed_clauses.end());

    // Clause-level SInE when explicitly enabled and formula-level SInE wasn't already triggered (80..150 assertions -> >150 clauses).
    if (eff_cfg.enable_sine && !ran_formula_sine) {
        struct SineStage {
            double tol;
            uint32_t depth;
            uint64_t given_cap;
            int64_t time_pct;
            int64_t max_ms;
        };
        const std::array<SineStage, 2> stages{{
            {1.2, 4u, std::min<uint64_t>(2500, eff_cfg.max_given_clauses / 6), 25, 450},
            {eff_cfg.sine_tolerance, eff_cfg.sine_depth, eff_cfg.max_given_clauses / 3, 35, 650},
        }};
        size_t prev_filtered_size = 0;
        for (const auto& st : stages) {
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
            std::vector<std::vector<FoLit>> sine_clauses;
            std::vector<std::vector<uint32_t>> sine_origins;
            std::vector<uint32_t> sine_seed_vec;
            std::vector<uint32_t> sine_pids;
            if (apply_sine_filter(arena, cr.clauses, cr.clause_origins, cr.seed_clauses,
                                  sine_clauses, sine_origins, sine_seed_vec, st.tol, st.depth,
                                  proof_rec ? &cr.clause_proof_ids : nullptr,
                                  proof_rec ? &sine_pids : nullptr)) {
                if (sine_clauses.size() == prev_filtered_size) continue;
                prev_filtered_size = sine_clauses.size();
                std::unordered_set<uint32_t> sine_seeds(sine_seed_vec.begin(), sine_seed_vec.end());
                TimeoutHandler stage_to;
                if (timeout && timeout->has_timeout()) {
                    int64_t rem = timeout->remaining_ms();
                    int64_t slice = std::min<int64_t>(st.max_ms, std::max<int64_t>(60, (rem * st.time_pct) / 100));
                    stage_to.set_timeout_ms(std::min<int64_t>(rem, slice));
                } else {
                    stage_to.set_timeout_ms(st.max_ms);
                }
                if (proof_rec) proof_rec->truncate(base_proof_ckpt);
                FoConfig scfg = eff_cfg;
                scfg.allow_sat_on_complete_saturation = false;
                SaturationEngine sine_eng(arena, scfg, stats_, tctx, arith_ptr,
                                          assertions, &induct_state, proof_rec.get(),
                                          proof_rec ? &orig_assert_to_pid : nullptr,
                                          &stage_to, timeout);
                if (sine_eng.init(sine_clauses, sine_origins, sine_seeds, proof_rec ? &sine_pids : nullptr) ||
                    sine_eng.run(st.given_cap) == LBool::UNSAT) {
                    record_unsat_and_proof(sine_eng.unsat_origins());
                    return LBool::UNSAT;
                }
            }
        }
        if (timeout && timeout->is_termination_requested()) {
            return LBool::UNKNOWN;
        }
    }

    struct SliceStatus {
        bool saturated_terminal = false;
        bool sat_proved = false;
        bool needs_split_free_sat_verify = false;
    };

    auto run_slice = [&](const FoConfig& scfg,
                         const std::vector<std::vector<FoLit>>& cl_vec,
                         const std::vector<std::vector<uint32_t>>& orig_vec,
                         const std::vector<uint32_t>* pid_vec,
                         const std::unordered_set<uint32_t>& sset,
                         PrecOrder prec_mode,
                         TermOrdering ord_mode,
                         uint64_t given_cap,
                         int64_t slice_ms,
                         bool is_sine_subset,
                         SliceStatus& out_st) -> LBool {
        out_st = SliceStatus{};
        arena.set_ordering(ord_mode);
        arena.assign_kbo_precedences(prec_mode);
        if (proof_rec) proof_rec->truncate(base_proof_ckpt);
        TimeoutHandler slice_to;
        TimeoutHandler* use_to = timeout;
        TimeoutHandler* parent_to = nullptr;
        if (slice_ms > 0) {
            slice_to.set_timeout_ms(slice_ms);
            use_to = &slice_to;
            parent_to = timeout;
        }
        SaturationEngine eng(arena, scfg, stats_, tctx, arith_ptr,
                             assertions, &induct_state, proof_rec.get(),
                             proof_rec ? &orig_assert_to_pid : nullptr,
                             use_to, parent_to);
        if (eng.init(cl_vec, orig_vec, sset, pid_vec)) {
            record_unsat_and_proof(eng.unsat_origins());
            return LBool::UNSAT;
        }
        LBool r = eng.run(given_cap);
        if (r == LBool::UNSAT) {
            record_unsat_and_proof(eng.unsat_origins());
            return LBool::UNSAT;
        }

        // Strict Sound Pure-FO Complete Saturation SAT check!
        const bool can_claim_sat = eff_cfg.allow_sat_on_complete_saturation &&
                                   cr.sat_complete &&
                                   !is_sine_subset &&
                                   !cr.has_theory && !cr.has_dt &&
                                   !cr.has_bool_proxy && !cr.has_inductive_sort;
        if (can_claim_sat && eng.saturated_for_sat()) {
            out_st.saturated_terminal = true;
            out_st.sat_proved = true;
            stats_.sat_proved = true;
            return LBool::SAT;
        }
        if (can_claim_sat && eng.saturated() &&
            (eng.avatar_splits_count() > 0 || scfg.otter_passive_units)) {
            out_st.needs_split_free_sat_verify = true;
        }

        // Only treat full saturation as terminal on pure FO/UFDT (never skip theory slices!).
        out_st.saturated_terminal = eng.saturated() && !is_sine_subset &&
                                    !cr.has_theory && !cr.has_inductive_sort;
        return r;
    };

    const std::vector<uint32_t>* base_pids = proof_rec ? &cr.clause_proof_ids : nullptr;

    // Helper: if a slice with AVATAR or Otter passive units saturated cleanly on a pure-FO problem
    // and `allow_sat_on_complete_saturation` is true, run a fast dedicated split-free clean Discount
    // verification pass before claiming `LBool::SAT`!
    auto maybe_verify_split_free_sat = [&](const FoConfig& ref_cfg,
                                           PrecOrder prec_mode,
                                           TermOrdering ord_mode) -> LBool {
        if (!eff_cfg.allow_sat_on_complete_saturation || !cr.sat_complete) return LBool::UNKNOWN;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        FoConfig vcfg = ref_cfg;
        vcfg.enable_avatar = false;
        vcfg.enable_lrs = false;
        vcfg.otter_passive_units = false;
        vcfg.max_clause_lits = std::max<uint32_t>(vcfg.max_clause_lits, 256u);
        vcfg.max_clause_weight = std::max<uint32_t>(vcfg.max_clause_weight, 1024u);
        int64_t vms = 250;
        if (timeout && timeout->has_timeout()) {
            vms = std::min<int64_t>(vms, timeout->remaining_ms());
            if (vms <= 15) return LBool::UNKNOWN;
        }
        SliceStatus vst;
        return run_slice(vcfg, cr.clauses, cr.clause_origins, base_pids, seed_set,
                         prec_mode, ord_mode, eff_cfg.max_given_clauses, vms,
                         /*is_sine_subset=*/false, vst);
    };

    auto finish_if_terminal = [&](const SliceStatus& st, const FoConfig& ref_cfg,
                                  PrecOrder prec, TermOrdering ord, LBool& out_res) -> bool {
        if (st.sat_proved) {
            out_res = LBool::SAT;
            return true;
        }
        if (st.needs_split_free_sat_verify) {
            LBool vr = maybe_verify_split_free_sat(ref_cfg, prec, ord);
            if (vr == LBool::UNSAT || vr == LBool::SAT) {
                out_res = vr;
                return true;
            }
        }
        if (st.saturated_terminal) {
            out_res = LBool::UNKNOWN;
            return true;
        }
        return false;
    };

    // 3A. Dedicated EPR multi-slice schedule (zero non-nullary functions: AVATAR + generous limits!)
    if (is_epr) {
        const bool has_to = (timeout && timeout->has_timeout() && timeout->remaining_ms() >= 200);
        const int64_t total_rem = has_to ? timeout->remaining_ms() : 0;

        // EPR Slice 1 (45%): ClassicNeg + AVATAR + Otter passive units + low age/weight ratio
        {
            FoConfig e1 = eff_cfg;
            e1.smart_selection = false;
            e1.lit_selection = FoLitSelection::ClassicNeg;
            e1.enable_avatar = true;
            e1.otter_passive_units = true;
            e1.goal_symbol_boost = false;
            e1.age_weight_ratio = 2;
            SliceStatus st1;
            int64_t ms1 = has_to ? std::max<int64_t>(80, (total_rem * 45) / 100) : 0;
            LBool r1 = run_slice(e1, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::InvFreq, TermOrdering::KBO,
                                 eff_cfg.max_given_clauses, ms1, false, st1);
            if (r1 == LBool::UNSAT || r1 == LBool::SAT) return r1;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st1, e1, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // EPR Slice 2 (30%): SmartKBO + Conjecture boost + AVATAR
        {
            int64_t rem = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 0;
            if (!has_to || rem > 20) {
                FoConfig e2 = eff_cfg;
                e2.smart_selection = true;
                e2.lit_selection = FoLitSelection::SmartKBO;
                e2.enable_avatar = true;
                e2.otter_passive_units = false;
                e2.goal_symbol_boost = true;
                e2.age_weight_ratio = 3;
                SliceStatus st2;
                int64_t ms2 = has_to ? std::min<int64_t>(rem - 10, std::max<int64_t>(60, (total_rem * 30) / 100)) : 0;
                LBool r2 = run_slice(e2, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms2, false, st2);
                if (r2 == LBool::UNSAT || r2 == LBool::SAT) return r2;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st2, e2, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
                if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
            }
        }

        // EPR Slice 3 (remaining): HeavyNegAll + ReverseArity + AVATAR
        {
            int64_t rem = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 0;
            if (has_to && rem <= 15) return LBool::UNKNOWN;
            FoConfig e3 = eff_cfg;
            e3.smart_selection = false;
            e3.lit_selection = FoLitSelection::HeavyNegAll;
            e3.enable_avatar = true;
            e3.otter_passive_units = false;
            e3.age_weight_ratio = 1;
            SliceStatus st3;
            LBool r3 = run_slice(e3, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::ReverseArity, TermOrdering::KBO,
                                 eff_cfg.max_given_clauses, 0, false, st3);
            if (r3 == LBool::UNSAT || r3 == LBool::SAT) return r3;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st3, e3, PrecOrder::ReverseArity, TermOrdering::KBO, term_r)) return term_r;
            return LBool::UNKNOWN;
        }
    }

    // 3B. Orthogonal FO multi-slice schedule:
    //   Slice 1 (24%): Discount ClassicNeg + InvFreq KBO (fastest on Horn/SMT UF & SAT saturation!)
    //   Slice 2 (20%): Balanced Discount SmartKBO + InvFreq KBO (crushes axiom-heavy UFDTLIA & LCL415!)
    //   Slice 3 (20%): Otter + Conjecture-Relative Weight + SmartKBO (goal-directed algebra & Boogie VCs!)
    //   Slice 4 (14%): Discount HeavyNegAll (no pred bias over neg eq) + Conjecture boost + InvFreq KBO
    //   Slice 5 (half of remaining, large >120 clauses): Automatic formula/clause SInE focus
    //   Slice 6 (remaining): Diversified ReverseArity + LPO (or KBO on >400 clauses) + PureMaximal on tiny sets
    if (timeout && timeout->has_timeout() && timeout->remaining_ms() >= 250) {
        const int64_t total_rem = timeout->remaining_ms();

        // Slice 1 (24%, or fast 120ms cap on tiny <=32-clause SAT-seeking sets): Discount ClassicNeg + InvFreq KBO
        {
            FoConfig c1 = eff_cfg;
            c1.smart_selection = false;
            c1.lit_selection = FoLitSelection::ClassicNeg;
            c1.goal_symbol_boost = false;
            c1.otter_passive_units = false;
            c1.age_weight_ratio = 5;
            SliceStatus st1;
            int64_t ms1 = std::max<int64_t>(70, (total_rem * 24) / 100);
            if (cr.clauses.size() <= 32 && eff_cfg.allow_sat_on_complete_saturation) {
                ms1 = std::min<int64_t>(ms1, 120);
            }
            LBool r1 = run_slice(c1, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::InvFreq, TermOrdering::KBO,
                                 eff_cfg.max_given_clauses, ms1, false, st1);
            if (r1 == LBool::UNSAT || r1 == LBool::SAT) return r1;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st1, c1, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 2 (20%): Balanced Discount SmartKBO + InvFreq KBO (no goal bias)
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c2 = eff_cfg;
            c2.smart_selection = true;
            c2.lit_selection = FoLitSelection::SmartKBO;
            c2.goal_symbol_boost = false;
            c2.otter_passive_units = false;
            c2.age_weight_ratio = 4;
            SliceStatus st2;
            int64_t ms2 = std::min<int64_t>(rem - 10, std::max<int64_t>(65, (total_rem * 20) / 100));
            if (ms2 > 15) {
                LBool r2 = run_slice(c2, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms2, false, st2);
                if (r2 == LBool::UNSAT || r2 == LBool::SAT) return r2;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st2, c2, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            }
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 3 (20%): Conjecture-Relative-Weight + Otter passive unit indexing + SmartKBO
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c3 = eff_cfg;
            c3.smart_selection = true;
            c3.lit_selection = FoLitSelection::SmartKBO;
            c3.goal_symbol_boost = true;
            c3.otter_passive_units = true;
            c3.age_weight_ratio = 3;
            SliceStatus st3;
            int64_t ms3 = std::min<int64_t>(rem - 10, std::max<int64_t>(65, (total_rem * 20) / 100));
            if (ms3 > 15) {
                LBool r3 = run_slice(c3, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms3, false, st3);
                if (r3 == LBool::UNSAT || r3 == LBool::SAT) return r3;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st3, c3, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            }
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 4 (14%): HeavyNegAll (no +100 predicate bias over neg equalities) + Conjecture boost
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 20) return LBool::UNKNOWN;
            FoConfig c4 = eff_cfg;
            c4.smart_selection = false;
            c4.lit_selection = FoLitSelection::HeavyNegAll;
            c4.goal_symbol_boost = true;
            c4.otter_passive_units = false;
            c4.age_weight_ratio = 2;
            SliceStatus st4;
            int64_t ms4 = std::min<int64_t>(rem - 10, std::max<int64_t>(50, (total_rem * 14) / 100));
            if (ms4 > 15) {
                LBool r4 = run_slice(c4, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                     PrecOrder::InvFreq, TermOrdering::KBO,
                                     eff_cfg.max_given_clauses, ms4, false, st4);
                if (r4 == LBool::UNSAT || r4 == LBool::SAT) return r4;
                LBool term_r = LBool::UNKNOWN;
                if (finish_if_terminal(st4, c4, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
            }
            if (timeout->is_termination_requested()) return LBool::UNKNOWN;
        }

        // Slice 5 (half of remaining, only on large >120-clause sets when --fo-sine wasn't already run)
        if (!eff_cfg.enable_sine && cr.clauses.size() > 120) {
            int64_t rem = timeout->remaining_ms();
            if (rem >= 100) {
                if (!ran_formula_sine && assertions.size() > 80) {
                    if (run_formula_sine_stage(1.35, 4u, /*strong_only=*/true,
                                               eff_cfg.max_given_clauses / 3,
                                               rem / 2, prev_formula_sine_n) == LBool::UNSAT) {
                        return LBool::UNSAT;
                    }
                    if (timeout->is_termination_requested()) return LBool::UNKNOWN;
                } else if (!cr.seed_clauses.empty()) {
                    std::vector<std::vector<FoLit>> sine_clauses;
                    std::vector<std::vector<uint32_t>> sine_origins;
                    std::vector<uint32_t> sine_seed_vec;
                    std::vector<uint32_t> sine_pids;
                    if (apply_sine_filter(arena, cr.clauses, cr.clause_origins, cr.seed_clauses,
                                          sine_clauses, sine_origins, sine_seed_vec, 1.5, 5u,
                                          proof_rec ? &cr.clause_proof_ids : nullptr,
                                          proof_rec ? &sine_pids : nullptr)) {
                        std::unordered_set<uint32_t> sine_seeds(sine_seed_vec.begin(), sine_seed_vec.end());
                        FoConfig cs = eff_cfg;
                        cs.smart_selection = true;
                        cs.lit_selection = FoLitSelection::SmartKBO;
                        cs.goal_symbol_boost = true;
                        cs.otter_passive_units = true;
                        cs.age_weight_ratio = 3;
                        SliceStatus sts;
                        if (run_slice(cs, sine_clauses, sine_origins, proof_rec ? &sine_pids : nullptr,
                                      sine_seeds, PrecOrder::InvFreq, TermOrdering::KBO,
                                      eff_cfg.max_given_clauses / 3, rem / 2, true, sts) == LBool::UNSAT) {
                            return LBool::UNSAT;
                        }
                        if (timeout->is_termination_requested()) return LBool::UNKNOWN;
                    }
                }
            }
        }

        // Slice 6 (remaining time): Diversified Ordering — ReverseArity + LPO (or KBO on >400 clauses)
        {
            int64_t rem = timeout->remaining_ms();
            if (rem <= 15) return LBool::UNKNOWN;
            FoConfig c6 = eff_cfg;
            c6.smart_selection = false;
            c6.lit_selection = (cr.clauses.size() <= 32) ? FoLitSelection::PureMaximal : FoLitSelection::ClassicNeg;
            c6.goal_symbol_boost = false;
            c6.otter_passive_units = false;
            c6.age_weight_ratio = 2;
            SliceStatus st6;
            const TermOrdering ord6 = (cr.clauses.size() <= 400) ? TermOrdering::LPO : TermOrdering::KBO;
            LBool r6 = run_slice(c6, cr.clauses, cr.clause_origins, base_pids, seed_set,
                                 PrecOrder::ReverseArity, ord6,
                                 eff_cfg.max_given_clauses, 0, false, st6);
            if (r6 == LBool::UNSAT || r6 == LBool::SAT) return r6;
            LBool term_r = LBool::UNKNOWN;
            if (finish_if_terminal(st6, c6, PrecOrder::ReverseArity, ord6, term_r)) return term_r;
            return LBool::UNKNOWN;
        }
    }

    // No timeout (or tiny budget < 250ms): run classic -> conjecture-otter -> heavy-neg -> smart -> ReverseArity/LPO.
    {
        SliceStatus st1;
        FoConfig c1 = eff_cfg;
        c1.smart_selection = false;
        c1.lit_selection = FoLitSelection::ClassicNeg;
        LBool r1 = run_slice(c1, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::InvFreq, TermOrdering::KBO,
                             eff_cfg.max_given_clauses / 2, 0, false, st1);
        if (r1 == LBool::UNSAT || r1 == LBool::SAT) return r1;
        LBool term_r = LBool::UNKNOWN;
        if (finish_if_terminal(st1, c1, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

        SliceStatus st2;
        FoConfig c2 = eff_cfg;
        c2.smart_selection = true;
        c2.lit_selection = FoLitSelection::SmartKBO;
        c2.goal_symbol_boost = true;
        c2.otter_passive_units = true;
        c2.age_weight_ratio = 3;
        LBool r2 = run_slice(c2, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::InvFreq, TermOrdering::KBO,
                             eff_cfg.max_given_clauses / 3, 0, false, st2);
        if (r2 == LBool::UNSAT || r2 == LBool::SAT) return r2;
        if (finish_if_terminal(st2, c2, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

        SliceStatus st3;
        FoConfig c3 = eff_cfg;
        c3.smart_selection = false;
        c3.lit_selection = FoLitSelection::HeavyNegAll;
        c3.goal_symbol_boost = true;
        LBool r3 = run_slice(c3, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::InvFreq, TermOrdering::KBO,
                             eff_cfg.max_given_clauses / 4, 0, false, st3);
        if (r3 == LBool::UNSAT || r3 == LBool::SAT) return r3;
        if (finish_if_terminal(st3, c3, PrecOrder::InvFreq, TermOrdering::KBO, term_r)) return term_r;
        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

        SliceStatus st4;
        FoConfig c4 = eff_cfg;
        c4.smart_selection = false;
        c4.lit_selection = (cr.clauses.size() <= 32) ? FoLitSelection::PureMaximal : FoLitSelection::ClassicNeg;
        LBool r4 = run_slice(c4, cr.clauses, cr.clause_origins, base_pids, seed_set,
                             PrecOrder::ReverseArity, TermOrdering::LPO,
                             eff_cfg.max_given_clauses / 4, 0, false, st4);
        if (r4 == LBool::UNSAT || r4 == LBool::SAT) return r4;
        if (finish_if_terminal(st4, c4, PrecOrder::ReverseArity, TermOrdering::LPO, term_r)) return term_r;
        return LBool::UNKNOWN;
    }
}

} // namespace helix::fo
