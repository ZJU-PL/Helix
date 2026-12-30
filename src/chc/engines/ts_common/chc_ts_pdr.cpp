#include "chc/engines/ts_common/chc_linear_ts.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::ts_detail {

// =========================================================================
// Persistent Bounded IC3 / PD-KIND Strengthener (Shared by ChcKind & Split-TPA)
// =========================================================================

BoundedPdrStrengthener::BoundedPdrStrengthener(const LinearTS& ts,
                       Term* init_aux,
                       const TimeoutHandler* parent_timeout,
                       std::string sat_solver,
                       uint32_t max_frames)
    : ts_(ts),
      th_(*ts.th),
      parent_timeout_(parent_timeout),
      sat_solver_(std::move(sat_solver)),
      max_frames_(std::max<uint32_t>(max_frames, 3u)),
      frames_(max_frames_ + 1),
      frame_sets_(max_frames_ + 1),
      step_solvers_(max_frames_ + 1),
      step_tr_sels_(max_frames_ + 1),
      step_tr_formulas_(max_frames_ + 1) {
    tr_formula_ = ts_.instantiate_trans(ts_.x, ts_.xp, &base_tr_sels_unused_, "bpdr_tr");
    bad_xp_ = ts_.instantiate_bad(ts_.xp, &bad_xp_sels_, "bpdr_badp");
    // Implicant + eq-elim + guarded MBP is O(active branch size), safe even on large LRA TSs!
    use_mbp_ = (dag_size(tr_formula_) <= 6000 && ts_.x.size() <= 160);

    init_w_ = std::make_unique<ChcWorkerSolver>(
        th_, ts_.worker_mode(), 0, parent_timeout_, sat_solver_);
    init_w_->assert_formula(ts_.instantiate_init(ts_.x, &init_sels_, "bpdr_init"));

    if (init_aux && init_aux != th_.true_term()) {
        seed_global_invariant(init_aux);
    }
    if (ts_.bad_qf_exact) {
        Term* not_bad = simplify_chc_term(th_, th_.mk_not(ts_.instantiate_bad_qf(ts_.x)));
        std::vector<Term*> nb_conjs;
        flatten_conjunction(not_bad, nb_conjs);
        for (Term* c : nb_conjs) {
            if (c && c != th_.true_term()) add_frame_lemma(max_frames_, c);
        }
    }
}

void BoundedPdrStrengthener::seed_global_invariant(Term* inv) {
    if (!inv || inv == th_.true_term()) return;
    std::vector<Term*> conjs;
    flatten_conjunction(inv, conjs);
    for (Term* c : conjs) {
        if (!c || c == th_.true_term()) continue;
        if (!is_pure_over_vars(c, ts_.x_set)) continue;
        if (global_invs_.insert(c).second) {
            global_inv_list_.push_back(c);
            if (step_solvers_[0]) step_solvers_[0]->assert_formula(c);
            add_frame_lemma(max_frames_, c);
        }
    }
}

void BoundedPdrStrengthener::seed_frame_lemmas(uint32_t up_to, const std::vector<Term*>& lems) {
    uint32_t cap = std::min<uint32_t>(up_to, max_frames_);
    for (Term* l : lems) {
        if (l && l != th_.true_term() && is_pure_over_vars(l, ts_.x_set) && dag_size(l) <= 128) {
            add_frame_lemma(cap, l);
        }
    }
}

// Run a time-bounded IC3/PD-KIND burst up to `target_depth`, blocking bad-reaching CTIs,
// propagating frames to syntactic fixedpoint, and promoting 1-inductive lemmas!
PdrBurstResult BoundedPdrStrengthener::run_burst(uint32_t target_depth,
                         int64_t slice_ms,
                         uint32_t max_blocks_in_burst,
                         bool block_non_ind_frame) {
    PdrBurstResult out;
    if (is_timed_out(parent_timeout_) || ts_.trans.empty()) return out;

    int64_t eff_ms = compute_slice_ms(parent_timeout_, slice_ms, 25, 2);
    auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(eff_ms);
    auto burst_expired = [&]() -> bool {
        return is_timed_out(parent_timeout_) ||
               std::chrono::steady_clock::now() >= deadline;
    };
    auto remaining_burst_ms = [&]() -> int64_t {
        auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(
                       deadline - std::chrono::steady_clock::now())
                       .count();
        return std::max<int64_t>(1, rem);
    };

    auto set_worker_slice = [&](ChcWorkerSolver& w) {
        w.set_timeout_ms(remaining_burst_ms());
    };

    const uint32_t depth_cap = std::min<uint32_t>(target_depth, max_frames_ - 1);
    uint32_t blocks_done = 0;

    auto get_step_solver = [&](uint32_t lvl) -> ChcWorkerSolver& {
        if (!step_solvers_[lvl]) {
            step_solvers_[lvl] = std::make_unique<ChcWorkerSolver>(
                th_, ts_.worker_mode(), 0, parent_timeout_, sat_solver_);
            Term* tr_i = ts_.instantiate_trans(
                ts_.x, ts_.xp, &step_tr_sels_[lvl], "bpdr_st_" + std::to_string(lvl));
            step_tr_formulas_[lvl] = tr_i;
            step_solvers_[lvl]->assert_formula(tr_i);
            for (Term* g : global_inv_list_) step_solvers_[lvl]->assert_formula(g);
            if (lvl == 0) {
                step_solvers_[lvl]->assert_formula(
                    ts_.instantiate_init(ts_.x, &step0_init_sels_, "bpdr_si0"));
            }
            for (Term* lem : frames_[lvl]) step_solvers_[lvl]->assert_formula(lem);
        }
        return *step_solvers_[lvl];
    };

    // Shrink `lits` via UNSAT core against `F[lvl-1] /\ !cube /\ T /\ lits'` unioned with
    // `Init /\ lits`, followed by fast MIC greedy literal dropping on small cores!
    auto generalize_blocked_cube = [&](ChcWorkerSolver& sw,
                                       uint32_t lvl,
                                       const std::vector<Term*>& lits,
                                       const std::vector<Term*>& primed_lits,
                                       std::vector<Term*>& out_kept) -> bool {
        if (lits.empty() || lits.size() > 512 || burst_expired()) return false;

        std::vector<Term*> w_assumps;
        w_assumps.reserve(primed_lits.size());
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> w2idx;
        for (size_t i = 0; i < primed_lits.size(); ++i) {
            Term* wl = sw.to_worker(primed_lits[i]);
            w_assumps.push_back(wl);
            w2idx[wl] = i;
        }
        set_worker_slice(sw);
        sw.push(1);
        sw.assert_formula(th_.mk_not(mk_conj(th_, lits)));
        LBool r = sw.check_sat_assuming_worker(w_assumps);
        if (r != LBool::UNSAT) {
            sw.pop(1);
            return false;
        }
        auto core = sw.get_unsat_assumptions_worker();
        sw.pop(1);

        std::vector<bool> in_core(lits.size(), false);
        for (Term* wc : core) {
            if (auto it = w2idx.find(wc); it != w2idx.end()) in_core[it->second] = true;
        }

        // Ensure `Init /\ core` is UNSAT; if not, union with `Init /\ lits` UNSAT core!
        std::vector<Term*> init_assumps;
        for (size_t i = 0; i < lits.size(); ++i) {
            if (in_core[i]) init_assumps.push_back(init_w_->to_worker(lits[i]));
        }
        set_worker_slice(*init_w_);
        if (init_assumps.empty() ||
            init_w_->check_sat_assuming_worker(init_assumps) != LBool::UNSAT) {
            init_assumps.clear();
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> iw2idx;
            for (size_t i = 0; i < lits.size(); ++i) {
                Term* wl = init_w_->to_worker(lits[i]);
                init_assumps.push_back(wl);
                iw2idx[wl] = i;
            }
            set_worker_slice(*init_w_);
            if (init_w_->check_sat_assuming_worker(init_assumps) != LBool::UNSAT) return false;
            for (Term* wc : init_w_->get_unsat_assumptions_worker()) {
                if (auto it = iw2idx.find(wc); it != iw2idx.end()) in_core[it->second] = true;
            }
        }

        out_kept.clear();
        std::vector<Term*> kept_primed;
        for (size_t i = 0; i < lits.size(); ++i) {
            if (in_core[i]) {
                out_kept.push_back(lits[i]);
                kept_primed.push_back(primed_lits[i]);
            }
        }
        if (out_kept.empty()) return false;

        // Fast MIC greedy literal drop when core is compact (2..14 literals)
        if (out_kept.size() >= 2 && out_kept.size() <= 14 && !burst_expired()) {
            for (size_t idx = 0; idx < out_kept.size() && out_kept.size() > 1 && !burst_expired();) {
                std::vector<Term*> sub, sub_p;
                sub.reserve(out_kept.size() - 1);
                sub_p.reserve(out_kept.size() - 1);
                for (size_t j = 0; j < out_kept.size(); ++j) {
                    if (j == idx) continue;
                    sub.push_back(out_kept[j]);
                    sub_p.push_back(kept_primed[j]);
                }
                // 1) Check Init /\ sub UNSAT
                std::vector<Term*> ia;
                ia.reserve(sub.size());
                for (Term* s : sub) ia.push_back(init_w_->to_worker(s));
                set_worker_slice(*init_w_);
                if (init_w_->check_sat_assuming_worker(ia) != LBool::UNSAT) {
                    ++idx;
                    continue;
                }
                // 2) Check F[lvl-1] /\ !sub /\ T /\ sub' UNSAT
                std::vector<Term*> sa;
                sa.reserve(sub_p.size());
                for (Term* sp : sub_p) sa.push_back(sw.to_worker(sp));
                set_worker_slice(sw);
                sw.push(1);
                sw.assert_formula(th_.mk_not(mk_conj(th_, sub)));
                LBool sr = sw.check_sat_assuming_worker(sa);
                sw.pop(1);
                if (sr == LBool::UNSAT) {
                    out_kept = std::move(sub);
                    kept_primed = std::move(sub_p);
                    // Stay at same `idx` since elements shifted left
                } else {
                    ++idx;
                }
            }
        }

        // Arithmetic generalization (equality -> halfspace & threshold widening to 0):
        // prevents LRA/LIA arithmetic divergence (e.g. Q <= -1, -2, -3 -> Q < 0 / Q >= 0)!
        if (!ts_.pure_bv && out_kept.size() <= 6 && !burst_expired()) {
            auto try_replace_lit = [&](size_t idx, Term* cand_lit) -> bool {
                if (!cand_lit || cand_lit == out_kept[idx] || burst_expired()) return false;
                std::vector<Term*> sub = out_kept;
                sub[idx] = cand_lit;
                Term* sub_conj = mk_conj(th_, sub);
                set_worker_slice(*init_w_);
                init_w_->push(1);
                init_w_->assert_formula(sub_conj);
                LBool ri = init_w_->check_sat();
                init_w_->pop(1);
                if (ri != LBool::UNSAT) return false;

                std::vector<Term*> sub_p = kept_primed;
                sub_p[idx] = rename_state_vars(th_, cand_lit, ts_.x, ts_.xp);
                set_worker_slice(sw);
                sw.push(1);
                sw.assert_formula(th_.mk_not(sub_conj));
                sw.assert_formula(mk_conj(th_, sub_p));
                LBool sr = sw.check_sat();
                sw.pop(1);
                if (sr == LBool::UNSAT) {
                    out_kept[idx] = cand_lit;
                    kept_primed[idx] = sub_p[idx];
                    return true;
                }
                return false;
            };

            for (size_t idx = 0; idx < out_kept.size() && !burst_expired(); ++idx) {
                Term* lit = out_kept[idx];
                if (!lit || !lit->is_application()) continue;
                auto* app = lit->as_app();
                std::string_view fn = app->function()->name();

                // 1) Equality `(= a b)` on Int/Real -> try weakening to `(<= a b)` or `(<= b a)`
                if (fn == smtlib::EQUALS && app->num_params() == 2) {
                    Term* a = app->param(0);
                    Term* b = app->param(1);
                    Sort* rs = a->sort()->real_sort();
                    if (rs->is_int_sort() || rs->is_real_sort()) {
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* leq = th_.get_function(smtlib::LEQ, s2);
                        if (try_replace_lit(idx, th_.term(leq, a, b))) {
                            lit = out_kept[idx];
                            app = lit->as_app();
                            fn = app->function()->name();
                        } else if (try_replace_lit(idx, th_.term(leq, b, a))) {
                            lit = out_kept[idx];
                            app = lit->as_app();
                            fn = app->function()->name();
                        }
                    }
                }

                // 2) Threshold widening to 0: `(<= a c)` with `c < 0` -> `(< a 0)` / `(<= a 0)`
                //    and `(<= c a)` with `c > 0` -> `(> a 0)` / `(<= 0 a)`
                if ((fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
                     fn == smtlib::GT) && app->num_params() == 2) {
                    Term* a = app->param(0);
                    Term* b = app->param(1);
                    Sort* rs = a->sort()->real_sort();
                    if (rs->is_int_sort() || rs->is_real_sort()) {
                        Sort* s2[2] = {rs, rs};
                        Term* zero = rs->is_int_sort() ? th_.numeral(0, rs)
                                                       : th_.constant(Rational::zero(), rs);
                        FunctionSymbol* leq = th_.get_function(smtlib::LEQ, s2);
                        Rational rc;
                        // Normalize direction: is `a <= c` (upper bound) or `c <= a` (lower bound)?
                        bool upper = (fn == smtlib::LEQ || fn == smtlib::LT);
                        if (extract_const_rational(b, rc)) {
                            if (upper && rc.signum() < 0) {
                                if (!try_replace_lit(idx, th_.mk_not(th_.term(leq, zero, a)))) {
                                    (void)try_replace_lit(idx, th_.term(leq, a, zero));
                                }
                            } else if (!upper && rc.signum() > 0) {
                                if (!try_replace_lit(idx, th_.mk_not(th_.term(leq, a, zero)))) {
                                    (void)try_replace_lit(idx, th_.term(leq, zero, a));
                                }
                            }
                        } else if (extract_const_rational(a, rc)) {
                            if (upper && rc.signum() > 0) {
                                if (!try_replace_lit(idx, th_.mk_not(th_.term(leq, b, zero)))) {
                                    (void)try_replace_lit(idx, th_.term(leq, zero, b));
                                }
                            } else if (!upper && rc.signum() < 0) {
                                if (!try_replace_lit(idx, th_.mk_not(th_.term(leq, zero, b)))) {
                                    (void)try_replace_lit(idx, th_.term(leq, b, zero));
                                }
                            }
                        }
                    }
                }
            }
        }
        (void)lvl;
        return !out_kept.empty();
    };

    // Check if a newly learned lemma `!kept` is already globally 1-step relatively inductive
    // with `global_inv_list_` (so ChcKind can immediately inject it into BMC & k-Ind!).
    auto check_and_record_1ind = [&](Term* lem, const std::vector<Term*>& kept_lits) {
        if (!lem || global_invs_.count(lem) || burst_expired()) return;
        ChcWorkerSolver& sw = get_step_solver(frontier_);
        // Quick check against F[frontier_] only if frontier_ == 1 and only global_invs are needed,
        // OR check explicitly against a tiny 1-step check if global_inv_list_ is small:
        if (kept_lits.size() > 16) return;
        if (!ind1_w_) {
            ind1_w_ = std::make_unique<ChcWorkerSolver>(
                th_, ts_.worker_mode(), 0, parent_timeout_, sat_solver_);
            ind1_w_->assert_formula(tr_formula_);
            for (Term* g : global_inv_list_) ind1_w_->assert_formula(g);
        }
        set_worker_slice(*ind1_w_);
        ind1_w_->push(1);
        ind1_w_->assert_formula(lem);
        ind1_w_->assert_formula(rename_state_vars(th_, mk_conj(th_, kept_lits), ts_.x, ts_.xp));
        LBool r = ind1_w_->check_sat();
        ind1_w_->pop(1);
        if (r == LBool::UNSAT) {
            global_invs_.insert(lem);
            global_inv_list_.push_back(lem);
            ind1_w_->assert_formula(lem);
            out.promoted_1ind.push_back(lem);
        }
        (void)sw;
    };

    // Recursive obligation blocker:
    // Returns 1 if blocked, 0 if budget/failed, -1 if concrete CEX found (populates `out.cex_*`)!
    std::function<int(Term*, uint32_t, std::vector<size_t>&)> block_cube =
        [&](Term* cube, uint32_t lvl, std::vector<size_t>& cex_rev_tr) -> int {
        if (burst_expired() || blocks_done >= max_blocks_in_burst || total_blocked_ >= 256) {
            return 0;
        }
        std::vector<Term*> raw_lits, lits;
        flatten_conjunction(cube, raw_lits);
        for (Term* l : raw_lits) {
            if (l && l != th_.true_term()) lits.push_back(l);
        }
        if (lits.empty() || lits.size() > 512) return 0;

        // Base intersection check with Init (F[0])
        set_worker_slice(*init_w_);
        init_w_->push(1);
        init_w_->assert_formula(cube);
        LBool ri = init_w_->check_sat();
        if (ri == LBool::SAT) {
            out.cex_fact_idx = pick_firing_index(th_, *init_w_, init_sels_, ts_.facts.size());
            init_w_->pop(1);
            return -1; // Concrete CEX reached Init!
        }
        init_w_->pop(1);
        if (ri != LBool::UNSAT) return 0;
        if (lvl == 0) return 1;

        std::vector<Term*> primed_lits;
        primed_lits.reserve(lits.size());
        for (Term* l : lits) primed_lits.push_back(rename_state_vars(th_, l, ts_.x, ts_.xp));
        Term* primed_cube = mk_conj(th_, primed_lits);

        for (uint32_t iter = 0; iter < 20 && !burst_expired(); ++iter) {
            ChcWorkerSolver& sw = get_step_solver(lvl - 1);
            std::vector<Term*> kept;
            if (generalize_blocked_cube(sw, lvl, lits, primed_lits, kept)) {
                Term* lem = simplify_chc_term(th_, th_.mk_not(mk_conj(th_, kept)));
                add_frame_lemma(lvl, lem);
                ++blocks_done;
                ++total_blocked_;
                check_and_record_1ind(lem, kept);
                return 1;
            }
            if (burst_expired()) return 0;

            // SAT: extract predecessor cube and block at `lvl - 1`!
            set_worker_slice(sw);
            sw.push(1);
            sw.assert_formula(th_.mk_not(cube));
            sw.assert_formula(primed_cube);
            LBool r = sw.check_sat();
            if (r != LBool::SAT) {
                sw.pop(1);
                return 0;
            }
            size_t tidx = pick_firing_index(th_, sw, step_tr_sels_[lvl - 1], ts_.trans.size());
            if (lvl == 1) {
                // lvl - 1 == 0 means `Init(x) /\ T(x, x') /\ cube(x')` is SAT -> concrete CEX!
                out.cex_fact_idx = pick_firing_index(
                    th_, sw, step0_init_sels_, ts_.facts.size());
                sw.pop(1);
                cex_rev_tr.push_back(tidx);
                return -1;
            }
            Term* pred_cube = extract_mbp_state_cube(
                ts_, sw, ts_.x,
                use_mbp_ ? std::vector<Term*>{step_tr_formulas_[lvl - 1], primed_cube}
                         : std::vector<Term*>{},
                use_mbp_);
            sw.pop(1);
            if (!pred_cube) return 0;

            cex_rev_tr.push_back(tidx);
            int sub_res = block_cube(pred_cube, lvl - 1, cex_rev_tr);
            if (sub_res == -1) return -1;
            cex_rev_tr.pop_back();
            if (sub_res == 0) return 0;
        }
        return 0;
    };

    // Main frontier loop: advance `frontier_` up to `depth_cap`
    while (frontier_ <= depth_cap && !burst_expired() &&
           blocks_done < max_blocks_in_burst && total_blocked_ < 256) {
        const uint32_t d = frontier_;

        // 1. Block all bad-reaching CTIs at frame `d`: `F[d](x) /\ T(x, x') /\ Bad(x')`
        bool bad_clean = false;
        for (uint32_t round = 0; round < 24 && !burst_expired() &&
                                 blocks_done < max_blocks_in_burst;
             ++round) {
            ChcWorkerSolver& sw = get_step_solver(d);
            set_worker_slice(sw);
            sw.push(1);
            sw.assert_formula(bad_xp_);
            LBool r = sw.check_sat();
            if (r == LBool::UNSAT) {
                sw.pop(1);
                bad_clean = true;
                break;
            }
            if (r != LBool::SAT) {
                sw.pop(1);
                break;
            }
            size_t tidx = pick_firing_index(th_, sw, step_tr_sels_[d], ts_.trans.size());
            size_t bidx = pick_firing_index(th_, sw, bad_xp_sels_, ts_.bads.size());
            Term* cti_cube = extract_mbp_state_cube(
                ts_, sw, ts_.x,
                use_mbp_ ? std::vector<Term*>{step_tr_formulas_[d], bad_xp_}
                         : std::vector<Term*>{},
                use_mbp_);
            sw.pop(1);
            if (!cti_cube) break;

            std::vector<size_t> cex_rev_tr;
            cex_rev_tr.push_back(tidx);
            out.cex_bad_idx = bidx;
            int br = block_cube(cti_cube, d, cex_rev_tr);
            if (br == -1) {
                std::reverse(cex_rev_tr.begin(), cex_rev_tr.end());
                out.cex_trans_idxs = std::move(cex_rev_tr);
                out.outcome = PdrOutcome::Unsafe;
                return out;
            }
            if (br == 0) break;
        }
        if (!bad_clean) break;

        // Optional: in k-ind synthesis mode (`block_non_ind_frame`), also block CTIs of `!F[d]'`
        if (block_non_ind_frame && !burst_expired()) {
            for (uint32_t round = 0; round < 12 && !burst_expired() &&
                                     blocks_done < max_blocks_in_burst;
                 ++round) {
                Term* cur_fd = simplify_chc_term(th_, mk_conj(th_, frames_[d]));
                Term* neg_fd_p = th_.mk_not(rename_state_vars(th_, cur_fd, ts_.x, ts_.xp));
                ChcWorkerSolver& sw = get_step_solver(d);
                set_worker_slice(sw);
                sw.push(1);
                sw.assert_formula(neg_fd_p);
                LBool r = sw.check_sat();
                if (r == LBool::UNSAT) {
                    sw.pop(1);
                    if (check_ts_1inductive(ts_, cur_fd, parent_timeout_, sat_solver_)) {
                        out.outcome = PdrOutcome::Safe;
                        out.invariant = cur_fd;
                        return out;
                    }
                    break;
                }
                if (r != LBool::SAT) {
                    sw.pop(1);
                    break;
                }
                Term* cti_cube = extract_mbp_state_cube(
                    ts_, sw, ts_.x,
                    use_mbp_ ? std::vector<Term*>{step_tr_formulas_[d], neg_fd_p}
                             : std::vector<Term*>{},
                    use_mbp_);
                sw.pop(1);
                if (!cti_cube) break;
                std::vector<size_t> dummy_tr;
                int br = block_cube(cti_cube, d, dummy_tr);
                if (br != 1) break;
            }
        }

        // 2. Propagate lemmas forward across ALL frames `j = 1 .. d` and check syntactic fixedpoint!
        for (uint32_t j = 1; j <= d && !burst_expired(); ++j) {
            bool all_pushed = !frames_[j].empty();
            ChcWorkerSolver& sw = get_step_solver(j);
            for (Term* lem : frames_[j]) {
                if (frame_sets_[j + 1].count(lem)) continue;
                if (burst_expired()) {
                    all_pushed = false;
                    break;
                }
                set_worker_slice(sw);
                sw.push(1);
                sw.assert_formula(th_.mk_not(rename_state_vars(th_, lem, ts_.x, ts_.xp)));
                LBool pr = sw.check_sat();
                sw.pop(1);
                if (pr == LBool::UNSAT) {
                    add_frame_lemma(j + 1, lem);
                } else {
                    all_pushed = false;
                }
            }
            if (all_pushed) {
                Term* cand = simplify_chc_term(th_, mk_conj(th_, frames_[j]));
                if (check_ts_1inductive(ts_, cand, parent_timeout_, sat_solver_)) {
                    out.outcome = PdrOutcome::Safe;
                    out.invariant = cand;
                    return out;
                }
            }
        }

        ++frontier_;
    }

    return out;
}

void BoundedPdrStrengthener::add_frame_lemma(uint32_t up_to, Term* lem) {
    if (!lem || lem == th_.true_term()) return;
    for (uint32_t l = 1; l <= up_to && l <= max_frames_; ++l) {
        if (frame_sets_[l].insert(lem).second) {
            frames_[l].push_back(lem);
            if (step_solvers_[l]) step_solvers_[l]->assert_formula(lem);
        }
    }
}


} // namespace helix::chc::ts_detail
