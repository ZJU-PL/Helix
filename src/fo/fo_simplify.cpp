#include "fo/fo_saturation_internal.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::fo::detail {

bool SaturationEngine::ingest_clause(std::vector<FoLit> lits,
                   std::vector<uint32_t> splits,
                   std::vector<uint32_t> origins,
                   bool allow_split,
                   uint8_t goal_dist,
                   uint32_t incoming_pid,
                   const char* rule_name,
                   const std::vector<uint32_t>* parent_pids,
                   bool allow_abs,
                   bool is_input) {
    uint32_t cur_pid = incoming_pid;
    const bool shield = shield_abs();

    // Normalize lits first; if empty from DER on `t != t`, record the inference directly as `$false`!
    if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false; // tautology
    if (proof_ && cur_pid == kNoProofStep && rule_name != nullptr) {
        cur_pid = proof_->record_step(
            rule_name, parent_pids ? *parent_pids : std::vector<uint32_t>{}, lits);
    }
    if (lits.empty()) {
        return handle_empty_clause_event(splits, origins, cur_pid);
    }

    // Non-ground Linear Arithmetic constant folding, cancellation, GVE & INE during saturation!
    if (arith_ctx_ && arith_ctx_->has_arith()) {
        ArithSimpResult asr = arith_ctx_->simplify_clause_arith(
            arena_, lits, &stats_.arith_simplifications);
        sync_sym_tables();
        if (asr == ArithSimpResult::Tautology) return false;
        if (asr == ArithSimpResult::Modified) {
            if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false;
            if (proof_) cur_pid = proof_->record_step("arith_simplify", {cur_pid}, lits);
            if (lits.empty()) return handle_empty_clause_event(splits, origins, cur_pid);
        }
        if (cfg_.enable_gve) {
            ArithSimpResult gr = arith_ctx_->apply_gve(
                arena_, lits, shield, &stats_.gve_eliminations);
            sync_sym_tables();
            if (gr == ArithSimpResult::Tautology) return false;
            if (gr == ArithSimpResult::Modified) {
                if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false;
                if (proof_) cur_pid = proof_->record_step("gve", {cur_pid}, lits);
                if (lits.empty()) return handle_empty_clause_event(splits, origins, cur_pid);
            }
        }
        if (cfg_.enable_ine) {
            ArithSimpResult ir = arith_ctx_->apply_ine(
                arena_, lits, /*max_pairs=*/4, &stats_.ine_eliminations);
            sync_sym_tables();
            if (ir == ArithSimpResult::Tautology) return false;
            if (ir == ArithSimpResult::Modified) {
                if (normalize_clause_lits(arena_, lits, arith_ctx_, shield)) return false;
                if (proof_) cur_pid = proof_->record_step("ine", {cur_pid}, lits);
                if (lits.empty()) return handle_empty_clause_event(splits, origins, cur_pid);
            }
        }
        // Bounded subterm abstraction on small derived mixed UF + Arith clauses.
        if (allow_abs && shield && derived_abs_count_ < 64 && lits.size() <= 3) {
            if (arith_ctx_->abstract_clause_subterms(
                    arena_, lits, /*max_abs=*/1, /*max_lits=*/5, &stats_.subterm_abstractions)) {
                sync_sym_tables();
                ++derived_abs_count_;
                if (normalize_clause_lits(arena_, lits, arith_ctx_, true)) return false;
                if (proof_) cur_pid = proof_->record_step("subterm_abstraction", {cur_pid}, lits);
            }
        }
    }

    // Try AVATAR splitting BEFORE dropping long/heavy clauses so e.g. 201-literal ground
    // EPR goal disjunctions split cleanly into 201 unit components instead of being dropped!
    if (cfg_.enable_avatar && allow_split && lits.size() >= 2 &&
        (is_input || lits.size() > cfg_.max_clause_lits)) {
        uint32_t split_pid = proof_ ? proof_->record_step("avatar_split", {cur_pid}, lits) : kNoProofStep;
        auto so = avatar_.try_split(arena_, lits, splits, origins, split_pid);
        if (so.sat_unsat) {
            stats_.avatar_splits = avatar_.num_splits();
            stats_.avatar_conflicts = avatar_.num_sat_conflicts();
            stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
            unsat_origins_ = std::move(so.unsat_origins);
            if (proof_) {
                std::vector<uint32_t> pp = so.unsat_proof_ids;
                if (pp.empty() && split_pid != kNoProofStep) pp.push_back(split_pid);
                uint32_t rpid = proof_->record_step(
                    so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                    std::move(pp), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
        if (so.did_split) {
            return apply_avatar_diff(so);
        }
    }

    if (!is_input && lits.size() > cfg_.max_clause_lits) {
        limit_dropped_any_ = true;
        return false;
    }
    if (is_input && lits.size() > 4096) {
        limit_dropped_any_ = true;
        return false;
    }

    if (is_duplicate_clause(lits, splits)) {
        ++stats_.duplicates_dropped;
        return false;
    }

    FoClause tmp;
    tmp.id = kNoClause;
    tmp.lits = std::move(lits);
    tmp.splits = std::move(splits);
    tmp.origins = std::move(origins);
    tmp.proof_id = cur_pid;
    finalize_clause_meta(arena_, tmp, cfg_.smart_selection, arith_ctx_, shield, cfg_.lit_selection);
    if (!is_input && tmp.lits.size() > 1) {
        if (tmp.weight > cfg_.max_clause_weight) {
            limit_dropped_any_ = true;
            return false;
        }
        if (cfg_.enable_lrs && goal_dist > 1 && tmp.weight > lrs_weight_limit_) {
            lrs_dropped_any_ = true;
            ++stats_.lrs_pruned;
            return false;
        }
    }

    // Feed unconditional ground units directly into Proof-Producing Ground Congruence Closure!
    if (cfg_.enable_ground_cc && tmp.lits.size() == 1 && tmp.splits.empty()) {
        if (ground_cc_.assert_unit(arena_, tmp.lits[0], tmp.origins, tmp.proof_id)) {
            ++stats_.ground_cc_unsat;
            unsat_origins_ = ground_cc_.unsat_origins();
            if (proof_) {
                std::vector<uint32_t> cc_pids = ground_cc_.unsat_proof_ids();
                if (cc_pids.empty() && tmp.proof_id != kNoProofStep) cc_pids.push_back(tmp.proof_id);
                uint32_t rpid = proof_->record_step("ground_cc", std::move(cc_pids), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
    }

    // Ground Global Subsumption: strengthen/prune ground literals using accumulated ground SAT clauses!
    {
        gs_pids_.clear();
        int gs_rc = global_sub_.simplify(arena_, tmp.lits, tmp.origins, proof_ ? &gs_pids_ : nullptr);
        if (gs_rc == 3) {
            unsat_origins_ = global_sub_.unsat_origins();
            if (proof_) {
                uint32_t rpid = proof_->record_step(
                    "global_subsumption", global_sub_.unsat_proof_ids(), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
        if (gs_rc == 2) {
            ++stats_.subsumptions;
            return false;
        }
        if (gs_rc == 1) {
            if (normalize_clause_lits(arena_, tmp.lits, arith_ctx_, shield)) return false;
            if (proof_) {
                gs_pids_.push_back(tmp.proof_id);
                tmp.proof_id = proof_->record_step("global_subsumption", gs_pids_, tmp.lits);
            }
            if (tmp.lits.empty()) return handle_empty_clause_event(tmp.splits, tmp.origins, tmp.proof_id);
            if (is_duplicate_clause(tmp.lits, tmp.splits)) {
                ++stats_.duplicates_dropped;
                return false;
            }
            finalize_clause_meta(arena_, tmp, cfg_.smart_selection, arith_ctx_, shield, cfg_.lit_selection);
        }
    }

    if (cfg_.enable_avatar && allow_split && tmp.lits.size() >= 2 && !is_input) {
        uint32_t split_pid = proof_ ? proof_->record_step("avatar_split", {tmp.proof_id}, tmp.lits) : kNoProofStep;
        auto so = avatar_.try_split(arena_, tmp.lits, tmp.splits, tmp.origins, split_pid);
        if (so.sat_unsat) {
            stats_.avatar_splits = avatar_.num_splits();
            stats_.avatar_conflicts = avatar_.num_sat_conflicts();
            stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
            unsat_origins_ = std::move(so.unsat_origins);
            if (proof_) {
                std::vector<uint32_t> pp = so.unsat_proof_ids;
                if (pp.empty() && split_pid != kNoProofStep) pp.push_back(split_pid);
                uint32_t rpid = proof_->record_step(
                    so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                    std::move(pp), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
        if (so.did_split) {
            return apply_avatar_diff(so);
        }
    }

    // Forward simplify newly derived clause against active (and optionally passive) units.
    bool became_taut = false, became_subsumed = false;
    if (forward_simplify(tmp, became_taut, became_subsumed)) {
        if (became_taut || became_subsumed) return false;
        if (tmp.lits.empty()) return handle_empty_clause_event(tmp.splits, tmp.origins, tmp.proof_id);
        if (is_duplicate_clause(tmp.lits, tmp.splits)) {
            ++stats_.duplicates_dropped;
            return false;
        }
        if (cfg_.enable_avatar && allow_split && tmp.lits.size() >= 2) {
            uint32_t split_pid = proof_ ? proof_->record_step("avatar_split", {tmp.proof_id}, tmp.lits) : kNoProofStep;
            auto so = avatar_.try_split(arena_, tmp.lits, tmp.splits, tmp.origins, split_pid);
            if (so.sat_unsat) {
                stats_.avatar_splits = avatar_.num_splits();
                stats_.avatar_conflicts = avatar_.num_sat_conflicts();
                stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
                unsat_origins_ = std::move(so.unsat_origins);
                if (proof_) {
                    std::vector<uint32_t> pp = so.unsat_proof_ids;
                    if (pp.empty() && split_pid != kNoProofStep) pp.push_back(split_pid);
                    uint32_t rpid = proof_->record_step(
                        so.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                        std::move(pp), {});
                    proof_->set_refutation(rpid);
                }
                return true;
            }
            if (so.did_split) return apply_avatar_diff(so);
        }
    } else if (became_taut || became_subsumed) {
        return false;
    }

    if (cfg_.enable_ground_cc && tmp.lits.size() == 1 && tmp.splits.empty()) {
        if (ground_cc_.assert_unit(arena_, tmp.lits[0], tmp.origins, tmp.proof_id)) {
            ++stats_.ground_cc_unsat;
            unsat_origins_ = ground_cc_.unsat_origins();
            if (proof_) {
                std::vector<uint32_t> cc_pids = ground_cc_.unsat_proof_ids();
                if (cc_pids.empty() && tmp.proof_id != kNoProofStep) cc_pids.push_back(tmp.proof_id);
                uint32_t rpid = proof_->record_step("ground_cc", std::move(cc_pids), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
    }
    if (tmp.splits.empty() && tmp.lits.size() <= 12) {
        if (global_sub_.add_ground_clause(arena_, tmp.lits, tmp.origins, tmp.proof_id)) {
            unsat_origins_ = global_sub_.unsat_origins();
            if (proof_) {
                uint32_t rpid = proof_->record_step(
                    "global_subsumption", global_sub_.unsat_proof_ids(), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
    }
    if (cfg_.enable_avatar && tmp.lits.size() == 1) {
        const bool intern_th = (tctx_ && tctx_->has_theory);
        auto po = avatar_.propagate_unit_ground(
            arena_, tmp.lits[0], tmp.splits, tmp.origins, intern_th, tmp.proof_id);
        if (po.sat_unsat) {
            stats_.avatar_conflicts = avatar_.num_sat_conflicts();
            stats_.avatar_theory_conflicts = avatar_.num_theory_conflicts();
            unsat_origins_ = std::move(po.unsat_origins);
            if (proof_) {
                std::vector<uint32_t> pp = po.unsat_proof_ids;
                if (pp.empty() && tmp.proof_id != kNoProofStep) pp.push_back(tmp.proof_id);
                uint32_t rpid = proof_->record_step(
                    po.theory_involved ? "avatar_theory_refutation" : "avatar_refutation",
                    std::move(pp), {});
                proof_->set_refutation(rpid);
            }
            return true;
        }
        if (po.model_changed && apply_avatar_diff(po)) return true;
    }

    uint32_t cid = alloc_clause(
        std::move(tmp.lits), std::move(tmp.splits), std::move(tmp.origins),
        false, goal_dist, tmp.proof_id);
    record_seen_clause(cid);
    maybe_record_induct_candidate(*clauses_[cid]);
    for (uint32_t comp : clauses_[cid]->splits) {
        clauses_by_comp_[comp].push_back(cid);
    }
    if (cfg_.otter_passive_units && clauses_[cid]->lits.size() == 1) {
        index_unit_clause(cid);
    }
    if (!cfg_.enable_avatar || avatar_.all_active(clauses_[cid]->splits)) {
        push_passive(cid);
    } else {
        freeze_clause(cid);
    }
    return false;
}

// Reallocation-safe bottom-up demodulation using FoDiscTree.

FoTermId SaturationEngine::demodulate_term(FoTermId t,
                         uint32_t target_cid,
                         std::vector<uint32_t>& used_splits,
                         std::vector<uint32_t>& used_origins,
                         std::vector<uint32_t>* used_pids,
                         bool& changed,
                         uint32_t& steps) {
    if (steps == 0 || is_var(t)) return t;
    const FoSymId sym = arena_.sym_of(t);
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    if (ar > 0) {
        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool arg_changed = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            FoTermId na = demodulate_term(a, target_cid, used_splits, used_origins, used_pids, arg_changed, steps);
            dst[i] = na;
        }
        if (arg_changed) {
            changed = true;
            t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
        }
    }
    if (steps == 0) return t;

    demod_cands_.clear();
    demod_tree_.query_generalizations(arena_, t, demod_cands_);
    for (size_t i = 0; i < demod_cands_.size(); ++i) {
        const DemodEntry e = demod_cands_[i];
        if (e.clause_id == target_cid) continue;
        FoClause* dc = clauses_[e.clause_id].get();
        if (!dc || dc->is_dead || dc->is_frozen) continue;
        if (!dc->is_active && !cfg_.otter_passive_units) continue;
        FoSubst subst;
        if (fo_match(arena_, e.lhs, t, subst)) {
            FoTermId rhs_inst = fo_apply_match_subst(arena_, e.rhs, subst);
            if (rhs_inst != t && kbo_compare(arena_, t, rhs_inst) == KboOrd::GT) {
                --steps;
                ++stats_.demodulations;
                changed = true;
                used_splits = merge_splits(used_splits, dc->splits);
                used_origins = merge_origins(used_origins, dc->origins);
                if (used_pids && dc->proof_id != kNoProofStep) used_pids->push_back(dc->proof_id);
                return demodulate_term(rhs_inst, target_cid, used_splits, used_origins, used_pids, changed, steps);
            }
        }
    }
    return t;
}


int SaturationEngine::match_unit_against_lit(const FoClause& ac, const FoLit& tl) const {
    const FoLit& ul = ac.lits[0];
    if (tl.is_eq != ul.is_eq) return 0;
    bool matched = false;
    if (!ul.is_eq) {
        if (arena_.sym_of(ul.lhs) != arena_.sym_of(tl.lhs)) return 0;
        FoSubst sub;
        matched = fo_match(arena_, ul.lhs, tl.lhs, sub);
    } else {
        FoSubst sub1;
        matched = fo_match(arena_, ul.lhs, tl.lhs, sub1) &&
                  fo_match(arena_, ul.rhs, tl.rhs, sub1);
        if (!matched && tl.lhs != tl.rhs) {
            FoSubst sub2;
            matched = fo_match(arena_, ul.lhs, tl.rhs, sub2) &&
                      fo_match(arena_, ul.rhs, tl.lhs, sub2);
        }
    }
    if (!matched) return 0;
    return (ul.positive == tl.positive) ? 1 : -1;
}


FoTermId SaturationEngine::sub_demod_term(FoTermId t, const FoClause& cl, size_t lit_idx,
                        std::vector<uint32_t>& used_origins,
                        std::vector<uint32_t>* used_pids,
                        bool& changed, uint32_t& steps) {
    if (steps == 0 || is_var(t)) return t;
    const FoSymId sym = arena_.sym_of(t);
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    if (ar > 0) {
        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool ach = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            FoTermId na = sub_demod_term(a, cl, lit_idx, used_origins, used_pids, ach, steps);
            dst[i] = na;
        }
        if (ach) {
            changed = true;
            t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
        }
    }
    if (steps == 0) return t;
    const auto& bucket = sub_demod_by_sym_[arena_.sym_of(t)];
    for (const SubDemodRule& r : bucket) {
        if (r.cid == cl.id) continue;
        const FoClause* ac = clauses_[r.cid].get();
        if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) continue;
        if (!splits_subset(ac->splits, cl.splits)) continue;
        FoSubst sub;
        if (!fo_match(arena_, r.lhs, t, sub)) continue;
        FoTermId rhs_inst = fo_apply_match_subst(arena_, r.rhs, sub);
        if (rhs_inst == t || kbo_compare(arena_, t, rhs_inst) != KboOrd::GT) continue;
        const FoLit& side = ac->lits[1u - r.eq_idx];
        FoLit side_inst = side;
        side_inst.lhs = fo_apply_match_subst(arena_, side.lhs, sub);
        if (side.is_eq) {
            side_inst.rhs = fo_apply_match_subst(arena_, side.rhs, sub);
            orient_lit(arena_, side_inst);
        }
        bool side_present = false;
        for (size_t j = 0; j < cl.lits.size(); ++j) {
            if (j == lit_idx) continue;
            if (cl.lits[j] == side_inst) {
                side_present = true;
                break;
            }
        }
        if (side_present) {
            --steps;
            ++stats_.demodulations;
            changed = true;
            used_origins = merge_origins(used_origins, ac->origins);
            if (used_pids && ac->proof_id != kNoProofStep) used_pids->push_back(ac->proof_id);
            return rhs_inst;
        }
    }
    return t;
}


bool SaturationEngine::forward_simplify(FoClause& cl, bool& out_taut, bool& out_subsumed) {
    out_taut = false;
    out_subsumed = false;
    bool any_changed = false;
    const bool shield = shield_abs();

    // 1. Forward Demodulation (skip completely when no demodulators exist; avoid per-clause allocs!)
    if (demod_tree_.has_entries()) {
        const bool need_avatar_backup = cfg_.enable_avatar && avatar_.num_splits() > 0;
        if (need_avatar_backup) {
            fs_orig_splits_ = cl.splits;
            fs_orig_origins_ = cl.origins;
            fs_orig_lits_ = cl.lits;
        }
        const uint32_t orig_pid = cl.proof_id;

        uint32_t steps = 128;
        fs_demod_splits_ = cl.splits;
        fs_demod_origins_ = cl.origins;
        fs_demod_pids_.clear();
        if (proof_ && cl.proof_id != kNoProofStep) fs_demod_pids_.push_back(cl.proof_id);
        bool demod_changed = false;
        for (FoLit& l : cl.lits) {
            l.lhs = demodulate_term(l.lhs, cl.id, fs_demod_splits_, fs_demod_origins_,
                                    proof_ ? &fs_demod_pids_ : nullptr, demod_changed, steps);
            if (l.is_eq) {
                l.rhs = demodulate_term(l.rhs, cl.id, fs_demod_splits_, fs_demod_origins_,
                                        proof_ ? &fs_demod_pids_ : nullptr, demod_changed, steps);
            }
        }
        if (demod_changed) {
            any_changed = true;
            if (need_avatar_backup && !splits_subset(fs_demod_splits_, fs_orig_splits_)) {
                uint32_t backup_id = alloc_clause(
                    fs_orig_lits_, fs_orig_splits_, fs_orig_origins_, /*is_backup=*/true, 255, orig_pid);
                clauses_[backup_id]->is_dead = true;
                for (uint32_t s : fs_demod_splits_) {
                    if (!std::binary_search(fs_orig_splits_.begin(), fs_orig_splits_.end(), s)) {
                        restore_on_deact_[s].push_back(backup_id);
                    }
                }
            }
            cl.splits = fs_demod_splits_;
            cl.origins = fs_demod_origins_;
            if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) {
                out_taut = true;
                return true;
            }
            if (proof_) cl.proof_id = proof_->record_step("demodulation", fs_demod_pids_, cl.lits);
            if (cl.lits.empty()) return true;
            // Re-run arithmetic folding, GVE & INE after demodulation exposes numeric terms!
            if (arith_ctx_ && arith_ctx_->has_arith()) {
                ArithSimpResult asr = arith_ctx_->simplify_clause_arith(
                    arena_, cl.lits, &stats_.arith_simplifications);
                sync_sym_tables();
                if (asr == ArithSimpResult::Tautology) { out_taut = true; return true; }
                if (asr == ArithSimpResult::Modified) {
                    if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) { out_taut = true; return true; }
                    if (proof_) cl.proof_id = proof_->record_step("arith_simplify", {cl.proof_id}, cl.lits);
                    if (cl.lits.empty()) return true;
                }
                if (cfg_.enable_gve) {
                    ArithSimpResult gr = arith_ctx_->apply_gve(
                        arena_, cl.lits, shield, &stats_.gve_eliminations);
                    sync_sym_tables();
                    if (gr == ArithSimpResult::Tautology) { out_taut = true; return true; }
                    if (gr == ArithSimpResult::Modified) {
                        if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) { out_taut = true; return true; }
                        if (proof_) cl.proof_id = proof_->record_step("gve", {cl.proof_id}, cl.lits);
                        if (cl.lits.empty()) return true;
                    }
                }
                if (cfg_.enable_ine) {
                    ArithSimpResult ir = arith_ctx_->apply_ine(
                        arena_, cl.lits, /*max_pairs=*/4, &stats_.ine_eliminations);
                    sync_sym_tables();
                    if (ir == ArithSimpResult::Tautology) { out_taut = true; return true; }
                    if (ir == ArithSimpResult::Modified) {
                        if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) { out_taut = true; return true; }
                        if (proof_) cl.proof_id = proof_->record_step("ine", {cl.proof_id}, cl.lits);
                        if (cl.lits.empty()) return true;
                    }
                }
            }
        }
    }

    // 1b. Forward Subsumption Demodulation (2-literal conditional rewrite rules, splits_subset only!)
    if (cl.lits.size() >= 2 && has_sub_demod_rules_) {
        uint32_t sd_steps = 16;
        bool sd_changed = false;
        fs_sd_pids_.clear();
        if (proof_ && cl.proof_id != kNoProofStep) fs_sd_pids_.push_back(cl.proof_id);
        for (size_t li = 0; li < cl.lits.size() && sd_steps > 0; ++li) {
            cl.lits[li].lhs = sub_demod_term(cl.lits[li].lhs, cl, li, cl.origins,
                                             proof_ ? &fs_sd_pids_ : nullptr, sd_changed, sd_steps);
            if (cl.lits[li].is_eq && sd_steps > 0) {
                cl.lits[li].rhs = sub_demod_term(cl.lits[li].rhs, cl, li, cl.origins,
                                                 proof_ ? &fs_sd_pids_ : nullptr, sd_changed, sd_steps);
            }
        }
        if (sd_changed) {
            any_changed = true;
            if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) {
                out_taut = true;
                return true;
            }
            if (proof_) cl.proof_id = proof_->record_step("subsumption_demodulation", fs_sd_pids_, cl.lits);
            if (cl.lits.empty()) return true;
        }
    }

    // 2. Symbol-Indexed Forward Unit Subsumption & Unit Subsumption Resolution!
    auto check_unit_bucket = [&](const std::vector<uint32_t>& bucket, size_t lit_idx,
                                 const FoClause*& out_unit) -> int {
        const FoLit& tl = cl.lits[lit_idx];
        for (uint32_t aid : bucket) {
            if (aid == cl.id) continue;
            const FoClause* ac = clauses_[aid].get();
            if (!ac || ac->is_dead || ac->is_frozen) continue;
            if (!ac->is_active) {
                if (!cfg_.otter_passive_units) continue;
                if (cl.id != kNoClause && aid >= cl.id) continue;
            }
            if (!splits_subset(ac->splits, cl.splits)) continue;
            int m = match_unit_against_lit(*ac, tl);
            if (m != 0) {
                out_unit = ac;
                return m;
            }
        }
        return 0;
    };

    fs_ur_pids_.clear();
    bool unit_res_changed = false;
    if (proof_ && cl.proof_id != kNoProofStep) fs_ur_pids_.push_back(cl.proof_id);
    for (size_t i = 0; i < cl.lits.size(); ) {
        const FoLit& tl = cl.lits[i];
        const FoClause* hit_unit = nullptr;
        int res = 0;
        if (!tl.is_eq) {
            res = check_unit_bucket(unit_pred_by_sym_[arena_.sym_of(tl.lhs)], i, hit_unit);
        } else {
            if (!is_var(tl.lhs)) {
                res = check_unit_bucket(unit_eq_by_sym_[arena_.sym_of(tl.lhs)], i, hit_unit);
            }
            if (res == 0 && !is_var(tl.rhs) &&
                (is_var(tl.lhs) || arena_.sym_of(tl.rhs) != arena_.sym_of(tl.lhs))) {
                res = check_unit_bucket(unit_eq_by_sym_[arena_.sym_of(tl.rhs)], i, hit_unit);
            }
            if (res == 0 && !unit_eq_var_.empty()) {
                res = check_unit_bucket(unit_eq_var_, i, hit_unit);
            }
        }
        if (res == 1) {
            ++stats_.subsumptions;
            out_subsumed = true;
            return any_changed;
        }
        if (res == -1) {
            cl.lits.erase(cl.lits.begin() + static_cast<std::ptrdiff_t>(i));
            if (hit_unit) {
                cl.origins = merge_origins(cl.origins, hit_unit->origins);
                if (proof_ && hit_unit->proof_id != kNoProofStep) fs_ur_pids_.push_back(hit_unit->proof_id);
            }
            any_changed = true;
            unit_res_changed = true;
            if (cl.lits.empty()) {
                if (proof_) cl.proof_id = proof_->record_step("unit_resolution", fs_ur_pids_, {});
                return true;
            }
            continue;
        }
        ++i;
    }
    if (unit_res_changed && proof_) {
        cl.proof_id = proof_->record_step("unit_resolution", fs_ur_pids_, cl.lits);
    }

    // 3. Inline Feature-Vector & Rarest-Symbol Indexed Multi-Literal Forward Subsumption
    //    and Subsumption Resolution (lengths 2..16), using exact CaDiCaL SATSubsumption
    //    for wide clauses where bounded backtracking is incomplete.
    if (cl.lits.size() >= 2 && cl.lits.size() <= 16 && multi_fv_idx_.has_entries()) {
        ClauseFV target_fv =
            (!any_changed && cl.fv.num_lits == cl.lits.size())
                ? cl.fv
                : compute_clause_fv(arena_, cl.lits);
        size_t sub_checks = 0;
        constexpr size_t kMaxSubChecks = 32;
        auto check_sub = [&](const FoClause& pat, const FoClause& tgt) -> bool {
            if (cfg_.enable_sat_subsumption && (pat.lits.size() >= 4 || tgt.lits.size() >= 5)) {
                if (fo_sat_subsumes(arena_, pat.lits, tgt.lits)) {
                    ++stats_.sat_subsumptions;
                    return true;
                }
                return false;
            }
            return clause_subsumes(arena_, pat, tgt);
        };
        auto scan_fv_bucket = [&](const std::vector<ClauseFVIndex::Entry>& bucket) -> int {
            const size_t n = bucket.size();
            const size_t limit = std::min<size_t>(n, 256);
            for (size_t idx = 0; idx < limit; ++idx) {
                const ClauseFVIndex::Entry& e = bucket[n - 1 - idx];
                if (e.cid == cl.id) continue;
                const bool can_sub = fv_subsumes_possible(e.fv, target_fv);
                const bool can_res = cfg_.enable_subsumption_resolution &&
                                     !can_sub &&
                                     fv_sub_res_possible(e.fv, target_fv);
                if (!can_sub && !can_res) continue;
                const FoClause* ac = clauses_[e.cid].get();
                if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) continue;
                if (!splits_subset(ac->splits, cl.splits)) continue;
                if (++sub_checks > kMaxSubChecks) return 0;
                if (can_sub && check_sub(*ac, cl)) {
                    ++stats_.subsumptions;
                    out_subsumed = true;
                    return 1;
                }
                if (can_res) {
                    size_t rem_idx = cl.lits.size();
                    if (fo_sat_subsumption_resolve(arena_, ac->lits, cl.lits, rem_idx) &&
                        rem_idx < cl.lits.size()) {
                        ++stats_.subsumption_resolutions;
                        cl.lits.erase(cl.lits.begin() + static_cast<std::ptrdiff_t>(rem_idx));
                        cl.origins = merge_origins(cl.origins, ac->origins);
                        if (proof_) {
                            std::vector<uint32_t> sr_pids;
                            if (cl.proof_id != kNoProofStep) sr_pids.push_back(cl.proof_id);
                            if (ac->proof_id != kNoProofStep) sr_pids.push_back(ac->proof_id);
                            cl.proof_id = proof_->record_step("subsumption_resolution", sr_pids, cl.lits);
                        }
                        any_changed = true;
                        target_fv = compute_clause_fv(arena_, cl.lits);
                        return 2;
                    }
                }
            }
            return 0;
        };

        std::array<FoSymId, 24> cl_syms{};
        size_t n_syms = 0;
        auto collect_fast = [&](auto& self, FoTermId t) -> void {
            if (is_var(t) || n_syms >= cl_syms.size()) return;
            FoSymId s = arena_.sym_of(t);
            bool seen = false;
            for (size_t i = 0; i < n_syms; ++i) {
                if (cl_syms[i] == s) { seen = true; break; }
            }
            if (!seen && n_syms < cl_syms.size()) cl_syms[n_syms++] = s;
            const uint32_t off = arena_.node(t).args_offset;
            const uint16_t ar = arena_.arity_of(t);
            for (uint16_t i = 0; i < ar && n_syms < cl_syms.size(); ++i) {
                self(self, arena_.arg_at(off, i));
            }
        };
        for (const FoLit& l : cl.lits) {
            collect_fast(collect_fast, l.lhs);
            if (l.is_eq) collect_fast(collect_fast, l.rhs);
        }
        bool resolved_in_fwd = false;
        for (size_t si = 0; si < n_syms; ++si) {
            if (sub_checks >= kMaxSubChecks) break;
            const auto& b = multi_fv_idx_.bucket_for_sym(cl_syms[si]);
            if (b.empty()) continue;
            int rc = scan_fv_bucket(b);
            if (rc == 1) return any_changed;
            if (rc == 2) { resolved_in_fwd = true; break; }
        }
        if (!resolved_in_fwd && sub_checks < kMaxSubChecks && !multi_fv_idx_.nosym_bucket().empty()) {
            int rc = scan_fv_bucket(multi_fv_idx_.nosym_bucket());
            if (rc == 1) return any_changed;
            if (rc == 2) resolved_in_fwd = true;
        }
        // Targeted opposite-polarity predicate lookup for multi-literal forward subsumption resolution.
        if (!resolved_in_fwd && cfg_.enable_subsumption_resolution && sub_checks < kMaxSubChecks) {
            for (const FoLit& l : cl.lits) {
                if (l.is_eq || sub_checks >= kMaxSubChecks) continue;
                const auto& pb = multi_fv_idx_.pred_bucket(arena_.sym_of(l.lhs), !l.positive);
                if (pb.empty()) continue;
                int rc = scan_fv_bucket(pb);
                if (rc == 1) return any_changed;
                if (rc == 2) break;
            }
        }
        if (cl.lits.empty()) return true;
    }

    if (any_changed) {
        if (normalize_clause_lits(arena_, cl.lits, arith_ctx_, shield)) {
            out_taut = true;
            return true;
        }
    }
    return any_changed;
}


FoTermId SaturationEngine::rewrite_term_with_rule(FoTermId t, FoTermId g_lhs, FoSymId g_lhs_sym,
                                FoTermId g_rhs, bool& rewritten) {
    if (is_var(t)) return t;
    const FoSymId sym = arena_.sym_of(t);
    const uint32_t off = arena_.node(t).args_offset;
    const uint16_t ar = arena_.arity_of(t);
    if (ar > 0) {
        std::array<FoTermId, 8> small_args;
        std::vector<FoTermId> big_args;
        FoTermId* dst = nullptr;
        if (ar <= small_args.size()) {
            dst = small_args.data();
        } else {
            big_args.resize(ar);
            dst = big_args.data();
        }
        bool ch = false;
        for (uint16_t i = 0; i < ar; ++i) {
            FoTermId a = arena_.arg_at(off, i);
            FoTermId na = rewrite_term_with_rule(a, g_lhs, g_lhs_sym, g_rhs, rewritten);
            if (na != a) ch = true;
            dst[i] = na;
        }
        if (ch) {
            t = arena_.mk_app(sym, std::span<const FoTermId>(dst, ar));
        }
    }
    if (sym != g_lhs_sym) return t;
    FoSubst sub;
    if (fo_match(arena_, g_lhs, t, sub)) {
        FoTermId ri = fo_apply_match_subst(arena_, g_rhs, sub);
        if (ri != t && kbo_compare(arena_, t, ri) == KboOrd::GT) {
            rewritten = true;
            ++stats_.demodulations;
            return ri;
        }
    }
    return t;
}


void SaturationEngine::backward_simplify(const FoClause& given, std::vector<GenClause>& requeue) {
    const bool is_unit = (given.lits.size() == 1);
    const bool can_bwd_sub = (given.lits.size() <= 12);
    const bool can_bwd_sub_res = cfg_.enable_subsumption_resolution &&
                                 given.lits.size() >= 2 && given.lits.size() <= 8;
    const bool can_bwd_demod_l =
        is_unit && given.lits[0].is_eq && given.lits[0].positive && !is_var(given.lits[0].lhs);
    const bool can_bwd_demod_r =
        is_unit && given.lits[0].is_eq && given.lits[0].positive && !given.is_oriented_unit_eq &&
        given.lits[0].lhs != given.lits[0].rhs && !is_var(given.lits[0].rhs) &&
        kbo_compare(arena_, given.lits[0].lhs, given.lits[0].rhs) == KboOrd::INCOMP;
    if (!can_bwd_sub && !can_bwd_demod_l && !can_bwd_demod_r) return;

    const FoTermId g_lhs = (can_bwd_demod_l || can_bwd_demod_r) ? given.lits[0].lhs : kNullTerm;
    const FoTermId g_rhs = (can_bwd_demod_l || can_bwd_demod_r) ? given.lits[0].rhs : kNullTerm;
    const FoSymId g_lhs_sym = can_bwd_demod_l ? arena_.sym_of(g_lhs) : 0u;
    const FoSymId g_rhs_sym = can_bwd_demod_r ? arena_.sym_of(g_rhs) : 0u;
    const uint64_t demod_l_bit = can_bwd_demod_l ? sym_bloom_bit(g_lhs_sym) : 0ULL;
    const uint64_t demod_r_bit = can_bwd_demod_r ? sym_bloom_bit(g_rhs_sym) : 0ULL;
    const bool unit_pos = is_unit ? given.lits[0].positive : false;
    const bool unit_eq = is_unit ? given.lits[0].is_eq : false;

    auto bwd_check_sub = [&](const FoClause& pat, const FoClause& tgt) -> bool {
        if (cfg_.enable_sat_subsumption && (pat.lits.size() >= 4 || tgt.lits.size() >= 5)) {
            if (fo_sat_subsumes(arena_, pat.lits, tgt.lits)) {
                ++stats_.sat_subsumptions;
                return true;
            }
            return false;
        }
        return clause_subsumes(arena_, pat, tgt);
    };

    auto process_candidate = [&](uint32_t aid) {
        FoClause* ac = clauses_[aid].get();
        if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) return;
        if (!splits_subset(given.splits, ac->splits)) return;

        if (can_bwd_sub && fv_subsumes_possible(given.fv, ac->fv) &&
            bwd_check_sub(given, *ac)) {
            ++stats_.subsumptions;
            ac->is_dead = true;
            ac->is_active = false;
            return;
        }
        if (can_bwd_sub_res && ac->lits.size() >= given.lits.size() &&
            fv_sub_res_possible(given.fv, ac->fv)) {
            size_t rem_idx = ac->lits.size();
            if (fo_sat_subsumption_resolve(arena_, given.lits, ac->lits, rem_idx) &&
                rem_idx < ac->lits.size()) {
                ++stats_.subsumption_resolutions;
                bwd_kept_.clear();
                for (size_t li = 0; li < ac->lits.size(); ++li) {
                    if (li != rem_idx) bwd_kept_.push_back(ac->lits[li]);
                }
                ac->is_dead = true;
                ac->is_active = false;
                std::vector<uint32_t> pp;
                if (proof_) pp = {ac->proof_id, given.proof_id};
                requeue.push_back(GenClause{
                    std::vector<FoLit>(bwd_kept_.begin(), bwd_kept_.end()),
                    ac->splits, merge_origins(ac->origins, given.origins),
                    "subsumption_resolution", std::move(pp)});
                return;
            }
        }
        if (is_unit && ac->lits.size() >= 2) {
            // Fast FV pre-filter before scanning literals for backward unit resolution!
            const bool opp_pol_present = unit_pos ? (ac->fv.num_neg > 0) : (ac->fv.num_pos > 0);
            const bool kind_present = unit_eq ? (ac->fv.num_eq > 0) : (ac->fv.num_pred > 0);
            if (opp_pol_present && kind_present &&
                (given.fv.sym_bloom & ~ac->fv.sym_bloom) == 0ULL) {
                bool resolved_any = false;
                bwd_kept_.clear();
                for (size_t li = 0; li < ac->lits.size(); ++li) {
                    const FoLit& tl = ac->lits[li];
                    if (tl.is_eq == unit_eq && tl.positive != unit_pos &&
                        match_unit_against_lit(given, tl) == -1) {
                        if (!resolved_any) {
                            resolved_any = true;
                            bwd_kept_.insert(bwd_kept_.end(), ac->lits.begin(),
                                             ac->lits.begin() + static_cast<std::ptrdiff_t>(li));
                        }
                    } else if (resolved_any) {
                        bwd_kept_.push_back(tl);
                    }
                }
                if (resolved_any) {
                    ++stats_.subsumptions;
                    ac->is_dead = true;
                    ac->is_active = false;
                    std::vector<uint32_t> pp;
                    if (proof_) pp = {ac->proof_id, given.proof_id};
                    requeue.push_back(GenClause{
                        std::vector<FoLit>(bwd_kept_.begin(), bwd_kept_.end()),
                        ac->splits, merge_origins(ac->origins, given.origins),
                        "unit_resolution", std::move(pp)});
                    return;
                }
            }
        }
        if (can_bwd_demod_l || can_bwd_demod_r) {
            const bool try_l = can_bwd_demod_l && ((ac->fv.sym_bloom & demod_l_bit) != 0ULL);
            const bool try_r = can_bwd_demod_r && ((ac->fv.sym_bloom & demod_r_bit) != 0ULL);
            if (try_l || try_r) {
                bool rewritten = false;
                bwd_nlits_ = ac->lits;
                for (FoLit& l : bwd_nlits_) {
                    if (try_l) {
                        l.lhs = rewrite_term_with_rule(l.lhs, g_lhs, g_lhs_sym, g_rhs, rewritten);
                        if (l.is_eq) l.rhs = rewrite_term_with_rule(l.rhs, g_lhs, g_lhs_sym, g_rhs, rewritten);
                    }
                    if (try_r) {
                        l.lhs = rewrite_term_with_rule(l.lhs, g_rhs, g_rhs_sym, g_lhs, rewritten);
                        if (l.is_eq) l.rhs = rewrite_term_with_rule(l.rhs, g_rhs, g_rhs_sym, g_lhs, rewritten);
                    }
                }
                if (rewritten) {
                    ac->is_dead = true;
                    ac->is_active = false;
                    std::vector<uint32_t> pp;
                    if (proof_) pp = {ac->proof_id, given.proof_id};
                    requeue.push_back(GenClause{
                        std::vector<FoLit>(bwd_nlits_.begin(), bwd_nlits_.end()),
                        ac->splits, merge_origins(ac->origins, given.origins),
                        "demodulation", std::move(pp)});
                }
            }
        }
    };

    size_t scanned = 0;
    if (can_bwd_demod_l && can_bwd_demod_r) {
        for (uint32_t aid : active_by_sym_[g_lhs_sym]) {
            if ((++scanned & 255u) == 0 && is_expired()) return;
            process_candidate(aid);
        }
        if (g_rhs_sym != g_lhs_sym) {
            for (uint32_t aid : active_by_sym_[g_rhs_sym]) {
                if ((++scanned & 255u) == 0 && is_expired()) return;
                process_candidate(aid);
            }
        }
        return;
    }

    bwd_gsyms_.clear();
    for (const FoLit& l : given.lits) {
        arena_.collect_syms(l.lhs, bwd_gsyms_);
        if (l.is_eq && !can_bwd_demod_l) arena_.collect_syms(l.rhs, bwd_gsyms_);
    }
    if (!bwd_gsyms_.empty()) {
        const std::vector<uint32_t>* best_bucket = nullptr;
        for (FoSymId s : bwd_gsyms_) {
            const auto& b = active_by_sym_[s];
            if (b.empty()) return;
            if (!best_bucket || b.size() < best_bucket->size()) {
                best_bucket = &b;
            }
        }
        if (best_bucket) {
            const size_t scan_cap = is_unit ? best_bucket->size() : std::min<size_t>(best_bucket->size(), 384);
            const size_t bn = best_bucket->size();
            for (size_t idx = 0; idx < scan_cap; ++idx) {
                if ((++scanned & 255u) == 0 && is_expired()) return;
                process_candidate((*best_bucket)[bn - 1 - idx]);
            }
        }
        return;
    }

    for (uint32_t aid : active_clauses_) {
        if ((++scanned & 255u) == 0 && is_expired()) return;
        process_candidate(aid);
    }
}


uint64_t SaturationEngine::estimate_memory_bytes() const noexcept {
    uint64_t bytes = static_cast<uint64_t>(arena_.num_nodes()) * 40ULL +
                     static_cast<uint64_t>(live_passive_count_ + active_clauses_.size()) * 256ULL +
                     static_cast<uint64_t>(weight_q_.size()) * 16ULL +
                     static_cast<uint64_t>(age_q_.size()) * 4ULL +
                     static_cast<uint64_t>(subterm_pool_.size()) * sizeof(SubtermPos) +
                     static_cast<uint64_t>(path_pool_.size()) * sizeof(uint16_t);
    return bytes;
}


void SaturationEngine::compact_dead_indices(uint32_t protected_gid) {
    auto is_live = [&](uint32_t cid) noexcept {
        const FoClause* c = clauses_[cid].get();
        return c && !c->is_dead && c->is_active && !c->is_frozen;
    };
    auto is_live_unit = [&](uint32_t cid) noexcept {
        const FoClause* c = clauses_[cid].get();
        if (!c || c->is_dead) return false;
        return cfg_.otter_passive_units ? true : (c->is_active && !c->is_frozen);
    };
    auto sweep_ids = [&](std::vector<uint32_t>& v, auto&& pred) {
        if (!v.empty()) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](uint32_t id) { return !pred(id); }), v.end());
        }
    };
    sweep_ids(active_clauses_, is_live);
    sweep_ids(active_multi_nosym_, is_live);
    sweep_ids(unit_eq_var_, is_live_unit);
    multi_fv_idx_.compact(is_live);
    for (auto& v : active_by_sym_) sweep_ids(v, is_live);
    for (auto& v : active_multi_by_sym_) sweep_ids(v, is_live);
    for (auto& v : unit_pred_by_sym_) sweep_ids(v, is_live_unit);
    for (auto& v : unit_eq_by_sym_) sweep_ids(v, is_live_unit);
    for (auto& v : sub_demod_by_sym_) {
        if (!v.empty()) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](const SubDemodRule& r) { return !is_live(r.cid); }), v.end());
        }
    }
    for (auto& v : ext_clauses_by_sort_) {
        if (!v.empty()) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](const ExtClauseEntry& e) { return !is_live(e.cid); }), v.end());
        }
    }
    for (auto& v : neg_eq_by_sort_) {
        if (!v.empty()) {
            v.erase(std::remove_if(v.begin(), v.end(), [&](const NegEqEntry& e) { return !is_live(e.cid); }), v.end());
        }
    }
    demod_tree_.compact([&](const DemodEntry& e) { return is_live_unit(e.clause_id); });
    pos_pred_tree_.compact([&](const PredLitEntry& e) { return is_live(e.cid); });
    neg_pred_tree_.compact([&](const PredLitEntry& e) { return is_live(e.cid); });
    sup_from_tree_.compact([&](const SupFromEntry& e) { return is_live(e.cid); });
    sup_into_tree_.compact([&](uint32_t pid) { return is_live(subterm_pool_[pid].cid); });
    sup_from_var_.erase(
        std::remove_if(sup_from_var_.begin(), sup_from_var_.end(),
                       [&](const SupFromEntry& e) { return !is_live(e.cid); }),
        sup_from_var_.end());
    for (auto& v : sup_into_by_sym_) {
        if (!v.empty()) {
            v.erase(std::remove_if(v.begin(), v.end(),
                                   [&](uint32_t pid) { return !is_live(subterm_pool_[pid].cid); }),
                    v.end());
        }
    }

    // Sweep dead entries from `seen_clauses_` and AVATAR maps, and release dead FoClause memory!
    for (auto it = seen_clauses_.begin(); it != seen_clauses_.end(); ) {
        auto& bucket = it->second;
        bucket.erase(std::remove_if(bucket.begin(), bucket.end(), [&](uint32_t id) {
            const FoClause* c = clauses_[id].get();
            return !c || c->is_dead || c->is_backup;
        }), bucket.end());
        if (bucket.empty()) it = seen_clauses_.erase(it);
        else ++it;
    }
    for (auto& [_, vec] : clauses_by_comp_) {
        vec.erase(std::remove_if(vec.begin(), vec.end(), [&](uint32_t id) {
            const FoClause* c = clauses_[id].get();
            return !c || c->is_dead;
        }), vec.end());
    }
    for (auto& [_, vec] : frozen_by_comp_) {
        vec.erase(std::remove_if(vec.begin(), vec.end(), [&](uint32_t id) {
            const FoClause* c = clauses_[id].get();
            return !c || c->is_dead || !c->is_frozen;
        }), vec.end());
    }

    // Free dead FoClause heap buffers (preserving slot indices as nullptr) and recount live passives.
    uint64_t actual_live_passive = 0;
    for (size_t i = 0; i < clauses_.size(); ++i) {
        if (i == protected_gid) continue;
        FoClause* c = clauses_[i].get();
        if (!c) continue;
        if (c->is_dead && !c->is_backup) {
            clauses_[i].reset();
        } else if (!c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup) {
            ++actual_live_passive;
        }
    }
    live_passive_count_ = actual_live_passive;

    // Compact `age_q_` when head drift grows large.
    if (age_head_ >= 4096 && age_head_ * 2 >= age_q_.size()) {
        std::vector<uint32_t> live_age;
        live_age.reserve(age_q_.size() - age_head_);
        for (size_t i = age_head_; i < age_q_.size(); ++i) {
            uint32_t id = age_q_[i];
            const FoClause* c = clauses_[id].get();
            if (c && !c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup) {
                live_age.push_back(id);
            }
        }
        age_q_ = std::move(live_age);
        age_head_ = 0;
    }

    // Soft memory watermark: tighten LRS frontier and evict heaviest non-seed passive clauses
    // so long-running (60s–1200s) saturation stays strictly memory-bounded!
    const bool over_clause_wm = (live_passive_count_ > cfg_.soft_retained_clause_watermark);
    const bool over_mem_wm = (estimate_memory_bytes() > cfg_.soft_memory_watermark_bytes);
    if (over_clause_wm || over_mem_wm ||
        (weight_q_.size() > 16384 && weight_q_.size() > (live_passive_count_ + 1024) * 3)) {
        ++stats_.watermark_compactions;

        std::vector<WeightItem> live_items;
        live_items.reserve(static_cast<size_t>(live_passive_count_) + 16);
        while (!weight_q_.empty()) {
            WeightItem wi = weight_q_.top();
            weight_q_.pop();
            const FoClause* c = clauses_[wi.id].get();
            if (c && !c->is_dead && !c->is_active && !c->is_frozen && !c->is_backup) {
                live_items.push_back(wi);
            }
        }

        const size_t min_evict = std::min<size_t>(1024u, static_cast<size_t>(cfg_.soft_retained_clause_watermark));
        if ((over_clause_wm || over_mem_wm) && live_items.size() > min_evict) {
            // Tighten LRS frontier aggressively and prune heaviest non-unit, non-seed passive clauses!
            uint32_t tightened = std::max<uint32_t>(
                20u, std::min<uint32_t>(lrs_weight_limit_ - std::max<uint32_t>(1u, lrs_weight_limit_ / 5u),
                                        recent_given_weight_ + 10u));
            if (tightened < lrs_weight_limit_) lrs_weight_limit_ = tightened;

            const size_t target_keep = std::max<size_t>(
                32u, static_cast<size_t>((cfg_.soft_retained_clause_watermark * 3u) / 4u));
            std::sort(live_items.begin(), live_items.end(), [](const WeightItem& a, const WeightItem& b) {
                if (a.score != b.score) return a.score < b.score;
                return a.id < b.id;
            });

            std::vector<WeightItem> kept_items;
            kept_items.reserve(std::min(live_items.size(), target_keep + 256));
            for (size_t k = 0; k < live_items.size(); ++k) {
                const WeightItem& wi = live_items[k];
                FoClause* c = clauses_[wi.id].get();
                if (!c) continue;
                const bool protect = (wi.id == protected_gid) || (c->lits.size() == 1) || (c->goal_dist == 0);
                const bool over_frontier = (!protect) &&
                                           (kept_items.size() >= target_keep || c->weight > lrs_weight_limit_);
                if (over_frontier) {
                    c->is_dead = true;
                    clauses_[wi.id].reset();
                    lrs_dropped_any_ = true;
                    ++stats_.lrs_pruned;
                } else {
                    kept_items.push_back(wi);
                }
            }
            live_items = std::move(kept_items);
            live_passive_count_ = live_items.size();
        }

        for (const WeightItem& wi : live_items) {
            weight_q_.push(wi);
        }
    }
}


} // namespace helix::fo::detail
