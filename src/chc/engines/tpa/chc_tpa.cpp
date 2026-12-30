#include "chc/engines/tpa/chc_tpa.hpp"

#include "chc/engines/ts_common/chc_linear_ts.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc {

namespace {

using namespace ts_detail;

// =========================================================================
// Split-TPA Engine (Unary Reachability U_k + Exact Transition Powers E_k)
// =========================================================================

class SplitTpaEngine {
public:
    SplitTpaEngine(const ChcProblem& prob,
                   const LinearTS& ts,
                   const TpaConfig& cfg,
                   const TimeoutHandler* timeout)
        : prob_(prob),
          ts_(ts),
          th_(*ts.th),
          cfg_(cfg),
          timeout_(timeout) {
        x0_ = ts_.x;
        x1_ = ts_.xp;
        x2_ = ts_.make_fresh_state("tpa_x2");

        x0_set_.insert(x0_.begin(), x0_.end());
        x1_set_.insert(x1_.begin(), x1_.end());
        x2_set_.insert(x2_.begin(), x2_.end());
        x01_set_ = x0_set_;
        x01_set_.insert(x1_.begin(), x1_.end());
        x02_set_ = x0_set_;
        x02_set_.insert(x2_.begin(), x2_.end());

        x01_vec_.reserve(x0_.size() + x1_.size());
        x01_vec_.insert(x01_vec_.end(), x0_.begin(), x0_.end());
        x01_vec_.insert(x01_vec_.end(), x1_.begin(), x1_.end());

        x02_vec_.reserve(x0_.size() + x2_.size());
        x02_vec_.insert(x02_vec_.end(), x0_.begin(), x0_.end());
        x02_vec_.insert(x02_vec_.end(), x2_.begin(), x2_.end());
    }

    TpaResult run() {
        return run_until(cfg_.max_level, cfg_.max_refinements);
    }

    TpaResult run_until(uint32_t max_level, uint32_t max_refinements) {
        TpaResult res;
        cfg_.max_level = max_level;
        cfg_.max_refinements = max_refinements;
        res.max_level_reached = max_level_reached_;
        res.refinements = refinements_;
        res.power_lemmas = total_power_lemmas();

        if (is_timed_out(timeout_)) {
            res.reason_unknown = "timeout";
            return res;
        }

        if (!initialized_) {
            // 1. Discover Houdini-verified 1-inductive auxiliary invariants (guarded on huge TS)
            AuxInvResult aux;
            aux.conjunction = th_.true_term();
            if (cfg_.use_karr_invariants) {
                aux = discover_aux_invariants(ts_, /*use_karr=*/true, /*use_interval=*/true,
                                              timeout_, cfg_.sat_solver);
            } else if (ts_.loc_enc == LocEncoding::IntLoc || ts_.loc_enc == LocEncoding::RealLoc) {
                aux.conjunction = ts_.loc_domain_formula(x0_);
            }
            if (is_timed_out(timeout_)) {
                res.reason_unknown = "timeout";
                return res;
            }
            aux_inv_ = aux.conjunction;
            aux_inv_x1_ = rename_state_vars(th_, aux_inv_, x0_, x1_);

            // Immediate safety check with Aux alone
            if (aux_inv_ != th_.true_term()) {
                ChcWorkerSolver w(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
                w.assert_formula(aux_inv_);
                w.assert_formula(ts_.instantiate_bad(x0_, nullptr, "tpa_aux_b"));
                if (w.check_sat() == LBool::UNSAT) {
                    if (try_finalize_sat(aux_inv_, res)) return res;
                }
            }

            // Build effective Init, Trans, Bad restricted to verified 1-inductive Aux
            init_eff_ = simplify_chc_term(
                th_, mk_conj(th_, std::vector<Term*>{
                                      aux_inv_, ts_.instantiate_init(x0_, nullptr, "tpa_init")}));
            bad_eff_ = simplify_chc_term(
                th_, mk_conj(th_, std::vector<Term*>{
                                      aux_inv_, ts_.instantiate_bad(x0_, nullptr, "tpa_bad")}));
            trans_eff_ = simplify_chc_term(
                th_, mk_conj(th_, std::vector<Term*>{
                                      aux_inv_,
                                      ts_.instantiate_trans(x0_, x1_, nullptr, "tpa_tr"),
                                      aux_inv_x1_}));
            large_ts_ = (x0_.size() > 36 || dag_size(trans_eff_) > 600);

            // 2. Initialize persistent Init, Base-Trans (exact 1-step!), and Inductiveness solvers
            init_persistent_solvers();

            // 3. Check 0-step reachability: Init_eff(X0) /\ Bad_eff(X0)
            {
                std::vector<Term*> bad_sels;
                init_solver_->push(1);
                init_solver_->assert_formula(ts_.instantiate_bad(x0_, &bad_sels, "tpa0_b"));
                LBool r0 = init_solver_->check_sat();
                if (r0 == LBool::SAT) {
                    size_t ii = pick_firing_index(th_, *init_solver_, init_fact_sels_, ts_.facts.size());
                    size_t bi = pick_firing_index(th_, *init_solver_, bad_sels, ts_.bads.size());
                    init_solver_->pop(1);
                    if (auto cex = ts_.build_cex(ii, {}, bi, timeout_, cfg_.sat_solver)) {
                        if (try_finalize_unsat(std::move(*cex), res)) return res;
                    }
                    res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "cex-verification-failed";
                    return res;
                }
                init_solver_->pop(1);
                if (r0 != LBool::UNSAT) {
                    res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "init-bad-unknown";
                    return res;
                }
            }

            if (ts_.trans.empty()) {
                // 0-transition system with verified UNSAT Init /\ Bad
                if (ts_.bad_qf_exact) {
                    Term* cand = simplify_chc_term(
                        th_, mk_conj(th_, std::vector<Term*>{
                                              aux_inv_, th_.mk_not(ts_.instantiate_bad_qf(x0_))}));
                    if (try_finalize_sat(cand, res)) return res;
                }
                if (Term* itp0 = compute_clean_interpolant(
                        th_, init_eff_, bad_eff_, x0_, ItpStrength::Weak, timeout_, cfg_.sat_solver, 250)) {
                    Term* cand = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{aux_inv_, itp0}));
                    if (try_finalize_sat(cand, res)) return res;
                }
                res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "empty-trans-invariant-failed";
                return res;
            }

            // 3b. Immediate 1-inductiveness check for `Aux /\ !Bad_qf` (1 SMT call!)
            if (cfg_.use_karr_invariants && ts_.bad_qf_exact && !ts_.trans.empty() &&
                !is_timed_out(timeout_)) {
                Term* prop_p = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{
                                          aux_inv_, th_.mk_not(ts_.instantiate_bad_qf(x0_))}));
                Term* prop_p_x1 = rename_state_vars(th_, prop_p, x0_, x1_);
                ind_check_solver_->push(1);
                ind_check_solver_->assert_formula(prop_p);
                ind_check_solver_->assert_formula(th_.mk_not(prop_p_x1));
                LBool r1 = ind_check_solver_->check_sat();
                ind_check_solver_->pop(1);
                if (r1 == LBool::UNSAT) {
                    if (try_finalize_sat(prop_p, res)) return res;
                }
            }

            // 4. Batch-mine frame equalities, monotonicity, and exact constant step deltas (3-8 SMT calls!)
            mine_transition_invariants();
            initialized_ = true;
        }

        // 5. Main Split-TPA Loop: resume from `cur_k_` up to `cfg_.max_level`
        //    Level k covers ALL step counts in [0, 2^k - 1] via unary U_k(x) and exact powers E_j(x, x')!
        for (; cur_k_ <= cfg_.max_level; ++cur_k_) {
            const uint32_t k = cur_k_;
            if (is_timed_out(timeout_)) {
                res.max_level_reached = max_level_reached_;
                res.refinements = refinements_;
                res.power_lemmas = total_power_lemmas();
                res.reason_unknown = "timeout";
                return res;
            }
            if (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements) {
                res.max_level_reached = max_level_reached_;
                res.refinements = refinements_;
                res.power_lemmas = total_power_lemmas();
                res.reason_unknown = "refinement-limit";
                return res;
            }
            max_level_reached_ = std::max(max_level_reached_, k);
            res.max_level_reached = max_level_reached_;
            ensure_reach_level(k);
            if (k > 0) ensure_exact_level(k - 1);

            ConcreteTrace trace;
            ProbeBudget root_budget{0, 0};
            PowerStatus st = check_reach(k, bad_eff_, /*probe=*/false, root_budget, trace);
            res.refinements = refinements_;
            res.power_lemmas = total_power_lemmas();

            if (st == PowerStatus::Reachable) {
                if (trace.trans_indices.size() <= cfg_.max_cex_steps) {
                    ChcCounterexample cex;
                    if (build_verified_trace_cex(trace, cex) &&
                        try_finalize_unsat(std::move(cex), res)) {
                        return res;
                    }
                }
                res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "cex-exceeds-verifier-limit";
                return res;
            }
            if (st == PowerStatus::BudgetExceeded) {
                res.reason_unknown = "cex-step-budget-exceeded";
                return res;
            }
            if (st == PowerStatus::Failed) {
                res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "interpolation-failed";
                return res;
            }

            // st == PowerStatus::Unreachable:
            // U_k(X0) /\ Bad_eff(X0) is UNSAT and Init_eff(X0) => U_k(X0)!
            // Check 1-inductiveness, run bounded CTI/PDR strengthening, and check fixedpoint extraction!
            if (try_extract_inductive_invariant(k, res)) return res;
            if (is_timed_out(timeout_)) {
                res.reason_unknown = "timeout";
                return res;
            }
        }

        res.max_level_reached = max_level_reached_;
        res.refinements = refinements_;
        res.power_lemmas = total_power_lemmas();
        res.reason_unknown = "max-level-reached";
        return res;
    }

private:
    enum class PowerStatus : uint8_t {
        Unreachable = 0,
        Reachable = 1,
        BudgetExceeded = 2,
        Failed = 3,
    };

    struct ProbeBudget {
        int leaf_budget = 0;
        int node_budget = 0;
    };

    struct ConcreteTrace {
        std::vector<Term*> start_vals;
        std::vector<Term*> end_vals;
        std::vector<size_t> trans_indices;
    };

    struct ReachLevel {
        std::vector<Term*> lemmas; // Unary lemmas over x0_
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> lemma_set;

        // Persistent solver for `U_k(X0) /\ Target(X0)`
        std::unique_ptr<ChcWorkerSolver> reach_solver;
        size_t reach_synced = 0;

        // Persistent solver for `U_{k-1}(X0) /\ (k==1 ? T_eff : E_{k-1})(X0, X1) /\ Target(X1)` (k >= 1)
        std::unique_ptr<ChcWorkerSolver> step_solver;
        std::vector<Term*> step_trans_sels; // Populated for k == 1 (exact T_eff!)
        size_t step_u_synced = 0;
        size_t step_e_synced = 0;
    };

    struct ExactLevel {
        std::vector<Term*> lemmas; // Binary relational lemmas over (x0_, x1_) (unused for k == 0)
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> lemma_set;

        // Persistent solver for `From(X0) /\ E_k(X0, X1) /\ To(X1)` (k >= 1)
        std::unique_ptr<ChcWorkerSolver> reach_solver;
        size_t reach_synced = 0;

        // Persistent solver for `From(X0) /\ (k==1 ? T : E_{k-1})(X0,X1) /\ (k==1 ? T : E_{k-1})(X1,X2) /\ To(X2)`
        std::unique_ptr<ChcWorkerSolver> comp_solver;
        std::vector<Term*> comp_sels_01; // Populated for k == 1 (exact T_eff 0->1!)
        std::vector<Term*> comp_sels_12; // Populated for k == 1 (exact T_eff 1->2!)
        size_t comp_synced = 0;
    };

    struct ConstantDelta {
        size_t var_idx = 0;
        Rational delta;
        bool is_int = false;
    };

    void init_persistent_solvers() {
        // Persistent Init solver (over x0_)
        init_solver_ = std::make_unique<ChcWorkerSolver>(
            th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
        init_fact_sels_.clear();
        if (aux_inv_ != th_.true_term()) init_solver_->assert_formula(aux_inv_);
        init_solver_->assert_formula(ts_.instantiate_init(x0_, &init_fact_sels_, "stpa_i"));

        // Persistent exact 1-step transition solver (over x0_, x1_ — NO identity disjunct!)
        base_trans_solver_ = std::make_unique<ChcWorkerSolver>(
            th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
        base_trans_sels_.clear();
        if (aux_inv_ != th_.true_term()) {
            base_trans_solver_->assert_formula(aux_inv_);
            base_trans_solver_->assert_formula(aux_inv_x1_);
        }
        base_trans_solver_->assert_formula(
            ts_.instantiate_trans(x0_, x1_, &base_trans_sels_, "stpa_t"));

        // Persistent 1-inductiveness check solver (`T_eff(x0, x1)` asserted once!)
        ind_check_solver_ = std::make_unique<ChcWorkerSolver>(
            th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
        ind_check_solver_->assert_formula(trans_eff_);
    }

    // Fast batch-Houdini mining of frame equalities (`x' = x`), global monotonicity (`x' >= x` / `<=`),
    // and exact constant step deltas (`x' - x = c`, which seed `x' - x = 2^k * c` into E_k!).
    void mine_transition_invariants() {
        global_transitive_lemmas_.clear();
        constant_deltas_.clear();
        if (ts_.trans.empty() || is_timed_out(timeout_)) return;

        ScopedSliceTimeout tmo(timeout_, compute_slice_ms(timeout_, large_ts_ ? 70 : 120, 25, 6));
        ChcWorkerSolver w(th_, WorkerMode::Standard, 0, &tmo, cfg_.sat_solver);
        w.assert_formula(trans_eff_);

        const size_t n = x0_.size();
        // 1. Batch check frame equalities `x0[i] = x1[i]` (3-6 SMT calls even for n = 200!)
        std::vector<bool> eq_alive(n, true);
        std::vector<Term*> eq_terms(n, nullptr);
        size_t eq_cnt = 0;
        for (size_t i = 0; i < n; ++i) {
            eq_terms[i] = th_.mk_eq(x0_[i], x1_[i]);
            ++eq_cnt;
        }
        // Check a single SAT model first to also gather candidate constant deltas!
        std::vector<Rational> sample_deltas(n, Rational::zero());
        std::vector<bool> has_sample_delta(n, false);
        bool trans_sat = false;
        if (w.check_sat() == LBool::SAT) {
            trans_sat = true;
            for (size_t i = 0; i < n; ++i) {
                Term* v0 = w.eval(x0_[i]);
                Term* v1 = w.eval(x1_[i]);
                if (v0 && v1 && v0 != v1) {
                    eq_alive[i] = false;
                    --eq_cnt;
                    Sort* rs = x0_[i]->sort()->real_sort();
                    if (rs->is_int_sort() || rs->is_real_sort()) {
                        Rational r0, r1;
                        if (extract_const_rational(v0, r0) && extract_const_rational(v1, r1)) {
                            Rational d = r1 - r0;
                            if (!d.is_zero() && d.is_rational()) {
                                sample_deltas[i] = d;
                                has_sample_delta[i] = true;
                            }
                        }
                    }
                }
            }
        } else {
            return; // Empty/UNSAT transition relation -> nothing to mine
        }

        // Batch refine surviving frame equalities
        for (uint32_t round = 0; round < 12 && eq_cnt > 0 && !is_timed_out(&tmo); ++round) {
            std::vector<Term*> negs;
            negs.reserve(eq_cnt);
            for (size_t i = 0; i < n; ++i) {
                if (eq_alive[i]) negs.push_back(th_.mk_not(eq_terms[i]));
            }
            w.push(1);
            w.assert_formula(mk_disj(th_, negs));
            LBool r = w.check_sat();
            if (r == LBool::UNSAT) {
                w.pop(1);
                for (size_t i = 0; i < n; ++i) {
                    if (eq_alive[i]) global_transitive_lemmas_.emplace_back(0u, eq_terms[i]);
                }
                break;
            }
            if (r == LBool::SAT) {
                size_t dropped = 0;
                for (size_t i = 0; i < n; ++i) {
                    if (!eq_alive[i]) continue;
                    if (w.eval(eq_terms[i]) == th_.false_term()) {
                        eq_alive[i] = false;
                        --eq_cnt;
                        ++dropped;
                    }
                }
                w.pop(1);
                if (dropped == 0) break;
            } else {
                w.pop(1);
                break;
            }
        }

        if (!trans_sat || is_timed_out(&tmo)) return;

        // 2. Batch check exact constant deltas `x1[i] = x0[i] + d_i` (super fast for counters!)
        std::vector<size_t> delta_vars;
        std::vector<Term*> delta_eqs;
        for (size_t i = 0; i < n; ++i) {
            if (!eq_alive[i] && has_sample_delta[i]) {
                Sort* rs = x0_[i]->sort()->real_sort();
                Sort* s2[2] = {rs, rs};
                Term* dt = rs->is_int_sort()
                               ? th_.numeral(sample_deltas[i].numerator(), rs)
                               : th_.constant(sample_deltas[i], rs);
                Term* rhs = th_.term(th_.get_function(smtlib::PLUS, s2), x0_[i], dt);
                delta_vars.push_back(i);
                delta_eqs.push_back(th_.mk_eq(x1_[i], rhs));
            }
        }
        std::vector<bool> delta_alive(delta_vars.size(), true);
        size_t delta_cnt = delta_vars.size();
        for (uint32_t round = 0; round < 8 && delta_cnt > 0 && !is_timed_out(&tmo); ++round) {
            std::vector<Term*> negs;
            negs.reserve(delta_cnt);
            for (size_t j = 0; j < delta_vars.size(); ++j) {
                if (delta_alive[j]) negs.push_back(th_.mk_not(delta_eqs[j]));
            }
            w.push(1);
            w.assert_formula(mk_disj(th_, negs));
            LBool r = w.check_sat();
            if (r == LBool::UNSAT) {
                w.pop(1);
                for (size_t j = 0; j < delta_vars.size(); ++j) {
                    if (delta_alive[j]) {
                        size_t vi = delta_vars[j];
                        bool is_i = x0_[vi]->sort()->real_sort()->is_int_sort();
                        constant_deltas_.push_back(ConstantDelta{vi, sample_deltas[vi], is_i});
                        // Also record monotonicity globally!
                        Sort* rs = x0_[vi]->sort()->real_sort();
                        Sort* s2[2] = {rs, rs};
                        FunctionSymbol* leq = th_.get_function(smtlib::LEQ, s2);
                        Term* mono = (sample_deltas[vi].signum() > 0)
                                         ? th_.term(leq, x0_[vi], x1_[vi])
                                         : th_.term(leq, x1_[vi], x0_[vi]);
                        global_transitive_lemmas_.emplace_back(0u, mono);
                    }
                }
                break;
            }
            if (r == LBool::SAT) {
                size_t dropped = 0;
                for (size_t j = 0; j < delta_vars.size(); ++j) {
                    if (!delta_alive[j]) continue;
                    if (w.eval(delta_eqs[j]) == th_.false_term()) {
                        delta_alive[j] = false;
                        --delta_cnt;
                        ++dropped;
                    }
                }
                w.pop(1);
                if (dropped == 0) break;
            } else {
                w.pop(1);
                break;
            }
        }

        // 3. Batch check monotonicity (`x0[i] <= x1[i]` and `x1[i] <= x0[i]`) for remaining numeric vars
        if (!is_timed_out(&tmo) && n <= 64) {
            std::vector<Term*> mono_cands;
            std::unordered_set<size_t> delta_var_set;
            for (const auto& cd : constant_deltas_) delta_var_set.insert(cd.var_idx);
            for (size_t i = 0; i < n; ++i) {
                if (eq_alive[i] || delta_var_set.count(i)) continue;
                Sort* rs = x0_[i]->sort()->real_sort();
                if (!rs->is_int_sort() && !rs->is_real_sort()) continue;
                Sort* s2[2] = {rs, rs};
                FunctionSymbol* leq = th_.get_function(smtlib::LEQ, s2);
                mono_cands.push_back(th_.term(leq, x0_[i], x1_[i]));
                mono_cands.push_back(th_.term(leq, x1_[i], x0_[i]));
            }
            std::vector<bool> m_alive(mono_cands.size(), true);
            size_t m_cnt = mono_cands.size();
            for (uint32_t round = 0; round < 8 && m_cnt > 0 && !is_timed_out(&tmo); ++round) {
                std::vector<Term*> negs;
                negs.reserve(m_cnt);
                for (size_t j = 0; j < mono_cands.size(); ++j) {
                    if (m_alive[j]) negs.push_back(th_.mk_not(mono_cands[j]));
                }
                w.push(1);
                w.assert_formula(mk_disj(th_, negs));
                LBool r = w.check_sat();
                if (r == LBool::UNSAT) {
                    w.pop(1);
                    for (size_t j = 0; j < mono_cands.size(); ++j) {
                        if (m_alive[j]) global_transitive_lemmas_.emplace_back(0u, mono_cands[j]);
                    }
                    break;
                }
                if (r == LBool::SAT) {
                    size_t dropped = 0;
                    for (size_t j = 0; j < mono_cands.size(); ++j) {
                        if (!m_alive[j]) continue;
                        if (w.eval(mono_cands[j]) == th_.false_term()) {
                            m_alive[j] = false;
                            --m_cnt;
                            ++dropped;
                        }
                    }
                    w.pop(1);
                    if (dropped == 0) break;
                } else {
                    w.pop(1);
                    break;
                }
            }
        }
    }

    void ensure_reach_level(uint32_t k) {
        while (reach_levels_.size() <= k) {
            auto rl = std::make_unique<ReachLevel>();
            if (aux_inv_ != th_.true_term()) {
                std::vector<Term*> ac;
                flatten_conjunction(aux_inv_, ac);
                for (Term* c : ac) {
                    if (c && c != th_.true_term() && rl->lemma_set.insert(c).second) {
                        rl->lemmas.push_back(c);
                    }
                }
            }
            reach_levels_.push_back(std::move(rl));
        }
    }

    void ensure_exact_level(uint32_t k) {
        while (exact_levels_.size() <= k) {
            uint32_t cur_lvl = static_cast<uint32_t>(exact_levels_.size());
            auto el = std::make_unique<ExactLevel>();
            if (aux_inv_ != th_.true_term()) {
                if (el->lemma_set.insert(aux_inv_).second) el->lemmas.push_back(aux_inv_);
                if (el->lemma_set.insert(aux_inv_x1_).second) el->lemmas.push_back(aux_inv_x1_);
            }
            for (const auto& [min_lvl, gl] : global_transitive_lemmas_) {
                if (cur_lvl >= min_lvl && el->lemma_set.insert(gl).second) {
                    el->lemmas.push_back(gl);
                }
            }
            // Seed exact 2^cur_lvl * delta equalities (`x1[i] = x0[i] + 2^cur_lvl * c_i`)!
            if (cur_lvl <= 28) {
                BigInt pow2(1);
                pow2 = pow2 << cur_lvl;
                for (const ConstantDelta& cd : constant_deltas_) {
                    Rational scaled = cd.delta.mul(pow2);
                    if (!scaled.is_rational()) continue;
                    Sort* rs = x0_[cd.var_idx]->sort()->real_sort();
                    Sort* s2[2] = {rs, rs};
                    Term* dt = cd.is_int ? th_.numeral(scaled.numerator(), rs)
                                         : th_.constant(scaled, rs);
                    Term* eq = th_.mk_eq(
                        x1_[cd.var_idx],
                        th_.term(th_.get_function(smtlib::PLUS, s2), x0_[cd.var_idx], dt));
                    if (el->lemma_set.insert(eq).second) el->lemmas.push_back(eq);
                }
            }
            exact_levels_.push_back(std::move(el));
        }
    }

    void sync_reach_solver(uint32_t k) {
        ReachLevel& rl = *reach_levels_[k];
        if (!rl.reach_solver) {
            rl.reach_solver = std::make_unique<ChcWorkerSolver>(
                th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            rl.reach_synced = 0;
        }
        while (rl.reach_synced < rl.lemmas.size()) {
            rl.reach_solver->assert_formula(rl.lemmas[rl.reach_synced++]);
        }
    }

    void sync_reach_step_solver(uint32_t k) {
        ReachLevel& rl = *reach_levels_[k];
        const ReachLevel& prev_u = *reach_levels_[k - 1];
        if (!rl.step_solver) {
            rl.step_solver = std::make_unique<ChcWorkerSolver>(
                th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            rl.step_u_synced = 0;
            rl.step_e_synced = 0;
            if (k == 1) {
                // Exact E_0 == T_eff(X0, X1) directly (ZERO binary E_0 abstraction overhead!)
                rl.step_trans_sels.clear();
                if (aux_inv_ != th_.true_term()) {
                    rl.step_solver->assert_formula(aux_inv_);
                    rl.step_solver->assert_formula(aux_inv_x1_);
                }
                rl.step_solver->assert_formula(
                    ts_.instantiate_trans(x0_, x1_, &rl.step_trans_sels, "stpa_rs1_t"));
            }
        }
        while (rl.step_u_synced < prev_u.lemmas.size()) {
            rl.step_solver->assert_formula(prev_u.lemmas[rl.step_u_synced++]);
        }
        if (k >= 2) {
            const ExactLevel& prev_e = *exact_levels_[k - 1];
            while (rl.step_e_synced < prev_e.lemmas.size()) {
                rl.step_solver->assert_formula(prev_e.lemmas[rl.step_e_synced++]);
            }
        }
    }

    void sync_exact_reach_solver(uint32_t k) {
        ExactLevel& el = *exact_levels_[k];
        if (!el.reach_solver) {
            el.reach_solver = std::make_unique<ChcWorkerSolver>(
                th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            el.reach_synced = 0;
        }
        while (el.reach_synced < el.lemmas.size()) {
            el.reach_solver->assert_formula(el.lemmas[el.reach_synced++]);
        }
    }

    void sync_exact_comp_solver(uint32_t k) {
        ExactLevel& el = *exact_levels_[k];
        if (!el.comp_solver) {
            el.comp_solver = std::make_unique<ChcWorkerSolver>(
                th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            el.comp_synced = 0;
            if (k == 1) {
                // Exact E_0 o E_0 == T_eff(X0, X1) /\ T_eff(X1, X2) directly!
                el.comp_sels_01.clear();
                el.comp_sels_12.clear();
                if (aux_inv_ != th_.true_term()) {
                    el.comp_solver->assert_formula(aux_inv_);
                    el.comp_solver->assert_formula(aux_inv_x1_);
                    el.comp_solver->assert_formula(rename_state_vars(th_, aux_inv_, x0_, x2_));
                }
                el.comp_solver->assert_formula(
                    ts_.instantiate_trans(x0_, x1_, &el.comp_sels_01, "stpa_ec1_t0"));
                el.comp_solver->assert_formula(
                    ts_.instantiate_trans(x1_, x2_, &el.comp_sels_12, "stpa_ec1_t1"));
            }
        }
        if (k >= 2) {
            const ExactLevel& prev = *exact_levels_[k - 1];
            while (el.comp_synced < prev.lemmas.size()) {
                Term* lem01 = prev.lemmas[el.comp_synced++];
                Term* lem12 = rename_state_and_primed(th_, lem01, x0_, x1_, x1_, x2_);
                el.comp_solver->assert_formula(lem01);
                el.comp_solver->assert_formula(lem12);
            }
        }
    }

    Term* reach_formula(uint32_t k) const {
        if (k >= reach_levels_.size() || reach_levels_[k]->lemmas.empty()) return th_.true_term();
        return simplify_chc_term(th_, mk_conj(th_, reach_levels_[k]->lemmas));
    }

    Term* exact_formula(uint32_t k) const {
        if (k == 0) return trans_eff_;
        if (k >= exact_levels_.size() || exact_levels_[k]->lemmas.empty()) return th_.true_term();
        return simplify_chc_term(th_, mk_conj(th_, exact_levels_[k]->lemmas));
    }

    uint32_t total_power_lemmas() const noexcept {
        uint32_t n = 0;
        for (const auto& rl : reach_levels_) n += static_cast<uint32_t>(rl->lemmas.size());
        for (const auto& el : exact_levels_) n += static_cast<uint32_t>(el->lemmas.size());
        return n;
    }

    uint32_t reach_lemma_cap() const noexcept {
        return std::max<uint32_t>(cfg_.max_lemmas_per_level, 256u);
    }

    uint32_t exact_lemma_cap() const noexcept {
        return std::max<uint32_t>(cfg_.max_lemmas_per_level, 128u);
    }

    bool add_reach_lemma(uint32_t k, Term* raw_itp) {
        if (!raw_itp) return false;
        ReachLevel& rl = *reach_levels_[k];
        const uint32_t rcap = reach_lemma_cap();
        std::vector<Term*> conjs;
        flatten_conjunction(simplify_chc_term(th_, raw_itp), conjs);
        std::vector<Term*> added;
        for (Term* c : conjs) {
            if (!c || c == th_.true_term()) continue;
            if (!is_pure_over_vars(c, x0_set_)) continue;
            if (rl.lemmas.size() >= rcap) break;
            if (rl.lemma_set.insert(c).second) {
                rl.lemmas.push_back(c);
                added.push_back(c);
            }
        }
        if (added.empty()) return false;

        // Push compact unary lemmas down to lower reach levels j < k ONLY when lower level isn't full
        for (uint32_t j = 0; j < k; ++j) {
            ReachLevel& lower = *reach_levels_[j];
            if (lower.lemmas.size() >= 48) continue;
            for (Term* c : added) {
                if (dag_size(c) <= 96 && lower.lemmas.size() < 48 &&
                    lower.lemma_set.insert(c).second) {
                    lower.lemmas.push_back(c);
                }
            }
        }
        // Push upward to existing higher reach levels m > k when `U_{m-1} o E_{m-1} => c(x1)` holds!
        for (Term* c : added) {
            if (is_timed_out(timeout_) || dag_size(c) > 96) continue;
            Term* c_x1 = rename_state_vars(th_, c, x0_, x1_);
            for (uint32_t m = k + 1; m < reach_levels_.size() && !is_timed_out(timeout_); ++m) {
                if (m - 1 >= exact_levels_.size()) break;
                ReachLevel& ml = *reach_levels_[m];
                if (ml.lemma_set.count(c)) continue;
                if (ml.lemmas.size() >= rcap) break;
                sync_reach_step_solver(m);
                ChcWorkerSolver& sw = *ml.step_solver;
                sw.push(1);
                sw.assert_formula(th_.mk_not(c_x1));
                LBool pr = sw.check_sat();
                sw.pop(1);
                if (pr == LBool::UNSAT) {
                    ml.lemma_set.insert(c);
                    ml.lemmas.push_back(c);
                } else {
                    break;
                }
            }
        }
        return true;
    }

    bool add_exact_lemma(uint32_t k, Term* raw_itp) {
        if (!raw_itp) return false;
        ExactLevel& el = *exact_levels_[k];
        const uint32_t ecap = exact_lemma_cap();
        std::vector<Term*> conjs;
        flatten_conjunction(simplify_chc_term(th_, raw_itp), conjs);
        std::vector<Term*> added;
        for (Term* c : conjs) {
            if (!c || c == th_.true_term()) continue;
            if (!is_pure_over_vars(c, x01_set_)) continue;
            if (el.lemmas.size() >= ecap) break;
            if (el.lemma_set.insert(c).second) {
                el.lemmas.push_back(c);
                added.push_back(c);
            }
        }
        if (added.empty()) return false;

        // Self-transitive & upward promotion across higher exact power levels!
        for (Term* c : added) {
            if (is_timed_out(timeout_) || dag_size(c) > 64) continue;
            Term* c12 = rename_state_and_primed(th_, c, x0_, x1_, x1_, x2_);
            Term* c02 = rename_state_vars(th_, c, x1_, x2_);
            bool self_trans = false;
            {
                ScopedSliceTimeout ttmo(timeout_, 25);
                ChcWorkerSolver tw(th_, WorkerMode::Standard, 0, &ttmo, cfg_.sat_solver);
                tw.assert_formula(c);
                tw.assert_formula(c12);
                tw.assert_formula(th_.mk_not(c02));
                self_trans = (tw.check_sat() == LBool::UNSAT);
            }
            if (self_trans) {
                global_transitive_lemmas_.emplace_back(k, c);
                for (uint32_t m = k + 1; m < exact_levels_.size(); ++m) {
                    ExactLevel& ml = *exact_levels_[m];
                    if (ml.lemmas.size() < ecap && ml.lemma_set.insert(c).second) {
                        ml.lemmas.push_back(c);
                    }
                }
            } else {
                for (uint32_t m = k + 1; m < exact_levels_.size() && !is_timed_out(timeout_); ++m) {
                    ExactLevel& ml = *exact_levels_[m];
                    if (ml.lemma_set.count(c)) continue;
                    if (ml.lemmas.size() >= ecap) break;
                    sync_exact_comp_solver(m);
                    ChcWorkerSolver& cw = *ml.comp_solver;
                    cw.push(1);
                    cw.assert_formula(th_.mk_not(c02));
                    LBool pr = cw.check_sat();
                    cw.pop(1);
                    if (pr == LBool::UNSAT) {
                        ml.lemma_set.insert(c);
                        ml.lemmas.push_back(c);
                    } else {
                        break;
                    }
                }
            }
        }
        return true;
    }

    Term* mk_point_formula(const std::vector<Term*>& vals) const {
        std::vector<Term*> eqs;
        eqs.reserve(x0_.size());
        for (size_t i = 0; i < x0_.size() && i < vals.size(); ++i) {
            if (vals[i]) eqs.push_back(th_.mk_eq(x0_[i], vals[i]));
        }
        return simplify_chc_term(th_, mk_conj(th_, eqs));
    }

    bool eval_state_vector(ChcWorkerSolver& w,
                           const std::vector<TermVariable*>& vars,
                           std::vector<Term*>& out_vals) const {
        out_vals.clear();
        out_vals.reserve(vars.size());
        for (TermVariable* v : vars) {
            Term* ev = w.eval(v);
            if (!ev || !ev->free_vars().empty()) return false;
            out_vals.push_back(ev);
        }
        return true;
    }

    std::vector<TermVariable*> state_locals(Term* f) const {
        std::vector<TermVariable*> locs;
        if (!f) return locs;
        for (TermVariable* fv : f->free_vars()) {
            if (!x0_set_.count(fv)) locs.push_back(fv);
        }
        return locs;
    }

    Term* project_state_cube(ChcWorkerSolver& w,
                             const std::vector<TermVariable*>& keep_vars,
                             const std::vector<Term*>& formulas) const {
        if (!cfg_.use_mbp || formulas.empty()) return nullptr;
        mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return w.eval(t); };
        return project_implicant_mbp(th_, eval_fn, formulas, keep_vars, x0_, 256, false);
    }

    static ConcreteTrace stitch_traces(const ConcreteTrace& a, const ConcreteTrace& b) {
        ConcreteTrace out;
        out.start_vals = a.start_vals;
        out.end_vals = b.end_vals;
        out.trans_indices.reserve(a.trans_indices.size() + b.trans_indices.size());
        out.trans_indices.insert(out.trans_indices.end(),
                                 a.trans_indices.begin(), a.trans_indices.end());
        out.trans_indices.insert(out.trans_indices.end(),
                                 b.trans_indices.begin(), b.trans_indices.end());
        return out;
    }

    // =====================================================================
    // Exact Power Query: Can `from_x0` reach `to_x0` in EXACTLY 2^level steps?
    // =====================================================================
    PowerStatus check_exact(uint32_t level,
                            Term* from_x0,
                            Term* to_x0,
                            bool probe,
                            ProbeBudget& budget,
                            ConcreteTrace& out_trace) {
        if (is_timed_out(timeout_) ||
            (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements)) {
            return PowerStatus::Failed;
        }
        if (probe) {
            if (budget.leaf_budget <= 0 || budget.node_budget <= 0) {
                return PowerStatus::BudgetExceeded;
            }
            --budget.node_budget;
        }

        ensure_exact_level(level);
        const auto from_locs = state_locals(from_x0);
        const auto to_locs = state_locals(to_x0);

        // Base case level == 0: exact 1-step transition T_eff(X0, X1) — ZERO E_0 abstraction!
        if (level == 0) {
            Term* fi = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "ebf");
            Term* ti = rename_state_vars(th_, to_x0, x0_, x1_, to_locs, "ebt");
            base_trans_solver_->push(1);
            base_trans_solver_->assert_formula(fi);
            base_trans_solver_->assert_formula(ti);
            LBool r = base_trans_solver_->check_sat();
            if (r == LBool::SAT) {
                out_trace.trans_indices.clear();
                bool ok_s = eval_state_vector(*base_trans_solver_, x0_, out_trace.start_vals);
                bool ok_e = eval_state_vector(*base_trans_solver_, x1_, out_trace.end_vals);
                size_t tidx = pick_firing_index(th_, *base_trans_solver_, base_trans_sels_,
                                                ts_.trans.size());
                out_trace.trans_indices.push_back(tidx);
                base_trans_solver_->pop(1);
                if (probe) --budget.leaf_budget;
                return (ok_s && ok_e) ? PowerStatus::Reachable : PowerStatus::Failed;
            }
            base_trans_solver_->pop(1);
            return (r == LBool::UNSAT) ? PowerStatus::Unreachable : PowerStatus::Failed;
        }

        // Quick abstract check against current E_level(X0, X1) (level >= 1)
        {
            sync_exact_reach_solver(level);
            ChcWorkerSolver& rw = *exact_levels_[level]->reach_solver;
            Term* fi = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "erf");
            Term* ti = rename_state_vars(th_, to_x0, x0_, x1_, to_locs, "ert");
            rw.push(1);
            rw.assert_formula(fi);
            rw.assert_formula(ti);
            LBool r = rw.check_sat();
            rw.pop(1);
            if (r == LBool::UNSAT) return PowerStatus::Unreachable;
            if (r == LBool::UNKNOWN) return PowerStatus::Failed;
        }

        // Exact 2-step base composition level == 1: `From(X0) /\ T_eff(X0, X1) /\ T_eff(X1, X2) /\ To(X2)`
        if (level == 1) {
            sync_exact_comp_solver(1);
            ExactLevel& el1 = *exact_levels_[1];
            ChcWorkerSolver& cw = *el1.comp_solver;
            Term* fi = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "ec1f");
            Term* ti = rename_state_vars(th_, to_x0, x0_, x2_, to_locs, "ec1t");
            cw.push(1);
            cw.assert_formula(fi);
            cw.assert_formula(ti);
            LBool r = cw.check_sat();
            if (r == LBool::SAT) {
                out_trace.trans_indices.clear();
                bool ok_s = eval_state_vector(cw, x0_, out_trace.start_vals);
                bool ok_e = eval_state_vector(cw, x2_, out_trace.end_vals);
                size_t tidx0 = pick_firing_index(th_, cw, el1.comp_sels_01, ts_.trans.size());
                size_t tidx1 = pick_firing_index(th_, cw, el1.comp_sels_12, ts_.trans.size());
                out_trace.trans_indices.push_back(tidx0);
                out_trace.trans_indices.push_back(tidx1);
                cw.pop(1);
                if (probe) --budget.leaf_budget;
                return (ok_s && ok_e) ? PowerStatus::Reachable : PowerStatus::Failed;
            }
            cw.pop(1);
            if (r != LBool::UNSAT) return PowerStatus::Failed;

            Term* t01 = ts_.instantiate_trans(x0_, x1_, nullptr, "e1_itp0");
            Term* t12 = ts_.instantiate_trans(x1_, x2_, nullptr, "e1_itp1");
            Term* aux_x2 = rename_state_vars(th_, aux_inv_, x0_, x2_);
            Term* fa = simplify_chc_term(
                th_, mk_conj(th_, std::vector<Term*>{aux_inv_, t01, aux_inv_x1_, t12, aux_x2}));
            Term* fb = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{fi, ti}));
            ItpStrength st = large_ts_ ? ItpStrength::Weak : ItpStrength::Strong;
            Term* itp1 = compute_clean_interpolant(
                th_, fa, fb, x02_vec_, st, timeout_, cfg_.sat_solver, 260);
            if (!itp1) return PowerStatus::Failed;
            ++refinements_;
            (void)add_exact_lemma(1, rename_state_vars(th_, itp1, x2_, x1_));
            return PowerStatus::Unreachable;
        }

        // Recursive case level >= 2: `From(X0) /\ E_{k-1}(X0, X1) /\ E_{k-1}(X1, X2) /\ To(X2)`
        const uint32_t max_iters = probe ? 20u : 56u;
        for (uint32_t iter = 0; iter < max_iters; ++iter) {
            if (is_timed_out(timeout_) ||
            (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements)) {
                return PowerStatus::Failed;
            }
            if (probe && (budget.leaf_budget <= 0 || budget.node_budget <= 0)) {
                return PowerStatus::BudgetExceeded;
            }
            if (iter > 0) {
                sync_exact_reach_solver(level);
                ChcWorkerSolver& rw = *exact_levels_[level]->reach_solver;
                Term* fi = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "erf2");
                Term* ti = rename_state_vars(th_, to_x0, x0_, x1_, to_locs, "ert2");
                rw.push(1);
                rw.assert_formula(fi);
                rw.assert_formula(ti);
                LBool rr = rw.check_sat();
                rw.pop(1);
                if (rr == LBool::UNSAT) return PowerStatus::Unreachable;
                if (rr == LBool::UNKNOWN) return PowerStatus::Failed;
            }

            sync_exact_comp_solver(level);
            ChcWorkerSolver& cw = *exact_levels_[level]->comp_solver;
            Term* fi = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "ecf");
            Term* ti = rename_state_vars(th_, to_x0, x0_, x2_, to_locs, "ect");
            cw.push(1);
            cw.assert_formula(fi);
            cw.assert_formula(ti);
            LBool r = cw.check_sat();

            if (r == LBool::UNSAT) {
                cw.pop(1);
                Term* ep01 = exact_formula(level - 1);
                Term* ep12 = rename_state_and_primed(th_, ep01, x0_, x1_, x1_, x2_);
                Term* fa = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{ep01, ep12}));
                Term* fb = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{fi, ti}));
                ItpStrength st = (large_ts_ && to_x0 == bad_eff_) ? ItpStrength::Direct : ItpStrength::Strong;
                Term* itpk = compute_clean_interpolant(
                    th_, fa, fb, x02_vec_, st, timeout_, cfg_.sat_solver, 260);
                if (!itpk) return PowerStatus::Failed;
                Term* canon = rename_state_vars(th_, itpk, x2_, x1_);
                ++refinements_;
                (void)add_exact_lemma(level, canon);
                return PowerStatus::Unreachable;
            }
            if (r != LBool::SAT) {
                cw.pop(1);
                return PowerStatus::Failed;
            }

            std::vector<Term*> mid_vals;
            bool got_mid = eval_state_vector(cw, x1_, mid_vals);
            Term* mid_pt = got_mid ? mk_point_formula(mid_vals) : nullptr;
            Term* mid_l = nullptr;
            Term* mid_r = nullptr;
            if (!probe && cfg_.use_mbp) {
                Term* ep01 = exact_formula(level - 1);
                Term* ep12 = rename_state_and_primed(th_, ep01, x0_, x1_, x1_, x2_);
                mid_l = project_state_cube(cw, x1_, {fi, ep01});
                mid_r = project_state_cube(cw, x1_, {ep12, ti});
            }
            cw.pop(1);
            if (!mid_pt) return PowerStatus::Failed;

            const size_t prev_lemmas = exact_levels_[level - 1]->lemmas.size();
            auto try_half = [&](Term* sf, Term* st_to, ConcreteTrace& tr) -> PowerStatus {
                if (probe) {
                    ProbeBudget sb{1, budget.node_budget};
                    PowerStatus s = check_exact(level - 1, sf, st_to, true, sb, tr);
                    budget.node_budget = sb.node_budget;
                    if (s == PowerStatus::Reachable && budget.leaf_budget > 0) --budget.leaf_budget;
                    return s;
                }
                int ki = static_cast<int>(std::min<uint32_t>(level, 1000u));
                ProbeBudget fb{2, ki * (ki + 3) + 40};
                return check_exact(level - 1, sf, st_to, true, fb, tr);
            };

            if (!probe && mid_r && mid_r != mid_pt) {
                ConcreteTrace t1;
                PowerStatus s1 = try_half(from_x0, mid_r, t1);
                if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
                if (s1 == PowerStatus::Failed) return PowerStatus::Failed;
                if (s1 == PowerStatus::Reachable && !t1.end_vals.empty()) {
                    Term* ept = mk_point_formula(t1.end_vals);
                    ConcreteTrace t2;
                    PowerStatus s2 = try_half(ept, to_x0, t2);
                    if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
                    if (s2 == PowerStatus::Reachable) {
                        out_trace = stitch_traces(t1, t2);
                        return PowerStatus::Reachable;
                    }
                    if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
                }
            }
            if (!probe && mid_l && mid_l != mid_pt) {
                ConcreteTrace t2;
                PowerStatus s2 = try_half(mid_l, to_x0, t2);
                if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
                if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
            }

            // Pure midpoint bisection
            if (!probe || (budget.leaf_budget > 0 && budget.node_budget > 0)) {
                ConcreteTrace t1, t2;
                PowerStatus s1 = try_half(from_x0, mid_pt, t1);
                if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
                if (s1 == PowerStatus::Unreachable) {
                    return probe ? PowerStatus::BudgetExceeded : PowerStatus::Failed;
                }
                if (s1 == PowerStatus::Failed) return PowerStatus::Failed;

                if (!probe || budget.node_budget > 0) {
                    PowerStatus s2 = try_half(mid_pt, to_x0, t2);
                    if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
                    if (s2 == PowerStatus::Unreachable) {
                        return probe ? PowerStatus::BudgetExceeded : PowerStatus::Failed;
                    }
                    if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
                    if (s1 == PowerStatus::Reachable && s2 == PowerStatus::Reachable) {
                        out_trace = stitch_traces(t1, t2);
                        return PowerStatus::Reachable;
                    }
                }
            }

            if (probe) return PowerStatus::BudgetExceeded;

            // Root concrete confirmation
            ConcreteTrace ex1, ex2;
            const int cap_steps = static_cast<int>(std::min<uint32_t>(cfg_.max_cex_steps, 100000u));
            int b1 = cap_steps;
            PowerStatus es1 = check_exact_concrete(level - 1, from_x0, mid_pt, b1, ex1);
            if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
            if (es1 == PowerStatus::Unreachable || es1 == PowerStatus::Failed) return PowerStatus::Failed;
            int b2 = (es1 == PowerStatus::Reachable)
                         ? (cap_steps - static_cast<int>(std::min<size_t>(ex1.trans_indices.size(), 100000u)))
                         : cap_steps;
            if (b2 >= 0) {
                PowerStatus es2 = check_exact_concrete(level - 1, mid_pt, to_x0, b2, ex2);
                if (exact_levels_[level - 1]->lemmas.size() > prev_lemmas) continue;
                if (es2 == PowerStatus::Unreachable || es2 == PowerStatus::Failed) return PowerStatus::Failed;
                if (es1 == PowerStatus::Reachable && es2 == PowerStatus::Reachable) {
                    out_trace = stitch_traces(ex1, ex2);
                    return PowerStatus::Reachable;
                }
            }
            return PowerStatus::BudgetExceeded;
        }
        return probe ? PowerStatus::BudgetExceeded : PowerStatus::Failed;
    }

    PowerStatus check_exact_concrete(uint32_t level,
                                     Term* from_x0,
                                     Term* to_x0,
                                     int& step_budget,
                                     ConcreteTrace& out_trace) {
        if (is_timed_out(timeout_)) return PowerStatus::Failed;
        if (step_budget < 0) return PowerStatus::BudgetExceeded;
        if (level <= 1) {
            ProbeBudget dummy{1, 1};
            PowerStatus s = check_exact(level, from_x0, to_x0, false, dummy, out_trace);
            if (s == PowerStatus::Reachable) {
                step_budget -= static_cast<int>(out_trace.trans_indices.size());
                if (step_budget < 0) return PowerStatus::BudgetExceeded;
            }
            return s;
        }
        ensure_exact_level(level);
        const auto from_locs = state_locals(from_x0);
        const auto to_locs = state_locals(to_x0);
        for (uint32_t iter = 0; iter < 32; ++iter) {
            if (is_timed_out(timeout_) ||
            (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements)) {
                return PowerStatus::Failed;
            }
            sync_exact_comp_solver(level);
            ChcWorkerSolver& cw = *exact_levels_[level]->comp_solver;
            Term* fi = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "xecf");
            Term* ti = rename_state_vars(th_, to_x0, x0_, x2_, to_locs, "xect");
            cw.push(1);
            cw.assert_formula(fi);
            cw.assert_formula(ti);
            LBool r = cw.check_sat();
            if (r == LBool::UNSAT) {
                cw.pop(1);
                Term* ep01 = exact_formula(level - 1);
                Term* ep12 = rename_state_and_primed(th_, ep01, x0_, x1_, x1_, x2_);
                Term* fa = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{ep01, ep12}));
                Term* fb = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{fi, ti}));
                Term* itpk = compute_clean_interpolant(
                    th_, fa, fb, x02_vec_, ItpStrength::Direct, timeout_, cfg_.sat_solver, 260);
                if (!itpk) return PowerStatus::Failed;
                ++refinements_;
                (void)add_exact_lemma(level, rename_state_vars(th_, itpk, x2_, x1_));
                return PowerStatus::Unreachable;
            }
            if (r != LBool::SAT) {
                cw.pop(1);
                return PowerStatus::Failed;
            }
            std::vector<Term*> mid_vals;
            bool ok = eval_state_vector(cw, x1_, mid_vals);
            cw.pop(1);
            if (!ok) return PowerStatus::Failed;
            Term* mid_pt = mk_point_formula(mid_vals);

            const size_t prev_cnt = exact_levels_[level - 1]->lemmas.size();
            ConcreteTrace t1, t2;
            PowerStatus s1 = check_exact_concrete(level - 1, from_x0, mid_pt, step_budget, t1);
            if (exact_levels_[level - 1]->lemmas.size() > prev_cnt) continue;
            if (s1 == PowerStatus::Unreachable) return PowerStatus::Failed;
            if (s1 != PowerStatus::Reachable) return s1;

            PowerStatus s2 = check_exact_concrete(level - 1, mid_pt, to_x0, step_budget, t2);
            if (exact_levels_[level - 1]->lemmas.size() > prev_cnt) continue;
            if (s2 == PowerStatus::Unreachable) return PowerStatus::Failed;
            if (s2 != PowerStatus::Reachable) return s2;

            out_trace = stitch_traces(t1, t2);
            return PowerStatus::Reachable;
        }
        return PowerStatus::Failed;
    }

    // =====================================================================
    // Reachability Query: Can Init reach `target_x0` in STRICTLY LESS THAN 2^level steps?
    //   Reach_{<1}   = Init
    //   Reach_{<2^k} = Reach_{<2^{k-1}}  U  (Reach_{<2^{k-1}} o T^{=2^{k-1}})
    // =====================================================================
    PowerStatus check_reach(uint32_t level,
                            Term* target_x0,
                            bool probe,
                            ProbeBudget& budget,
                            ConcreteTrace& out_trace) {
        if (is_timed_out(timeout_) ||
            (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements)) {
            return PowerStatus::Failed;
        }
        if (probe) {
            if (budget.leaf_budget <= 0 || budget.node_budget <= 0) {
                return PowerStatus::BudgetExceeded;
            }
            --budget.node_budget;
        }

        ensure_reach_level(level);
        const auto tgt_locs = state_locals(target_x0);

        // Quick abstract check against current unary U_level(X0)
        {
            sync_reach_solver(level);
            ChcWorkerSolver& rw = *reach_levels_[level]->reach_solver;
            Term* ti = rename_state_vars(th_, target_x0, x0_, x0_, tgt_locs, "urt");
            rw.push(1);
            rw.assert_formula(ti);
            LBool r = rw.check_sat();
            rw.pop(1);
            if (r == LBool::UNSAT) return PowerStatus::Unreachable;
            if (r == LBool::UNKNOWN) return PowerStatus::Failed;
        }

        // Base case level == 0 (< 1 step = 0 steps = Init_eff(X0)!)
        if (level == 0) {
            Term* ti = rename_state_vars(th_, target_x0, x0_, x0_, tgt_locs, "ubt");
            init_solver_->push(1);
            init_solver_->assert_formula(ti);
            LBool r = init_solver_->check_sat();
            if (r == LBool::SAT) {
                out_trace.trans_indices.clear();
                bool ok_s = eval_state_vector(*init_solver_, x0_, out_trace.start_vals);
                out_trace.end_vals = out_trace.start_vals;
                init_solver_->pop(1);
                if (probe) --budget.leaf_budget;
                return ok_s ? PowerStatus::Reachable : PowerStatus::Failed;
            }
            init_solver_->pop(1);
            if (r != LBool::UNSAT) return PowerStatus::Failed;

            // Unary Craig interpolation between A = Init_eff(X0) and B = Target(X0)!
            // Always use Strong (shadowed Farkas) on midpoint cubes/points so we generalize!
            ItpStrength st = (target_x0 == bad_eff_ && large_ts_) ? ItpStrength::Weak : ItpStrength::Strong;
            Term* itp0 = compute_clean_interpolant(
                th_, init_eff_, ti, x0_, st, timeout_, cfg_.sat_solver, 220);
            if (!itp0) return PowerStatus::Failed;
            ++refinements_;
            (void)add_reach_lemma(0, itp0);
            return PowerStatus::Unreachable;
        }

        // Recursive case level >= 1:
        ensure_exact_level(level - 1);
        const uint32_t max_iters = probe ? 20u : 56u;

        for (uint32_t iter = 0; iter < max_iters; ++iter) {
            if (is_timed_out(timeout_) ||
            (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements)) {
                return PowerStatus::Failed;
            }
            if (probe && (budget.leaf_budget <= 0 || budget.node_budget <= 0)) {
                return PowerStatus::BudgetExceeded;
            }
            if (iter > 0) {
                sync_reach_solver(level);
                ChcWorkerSolver& rw = *reach_levels_[level]->reach_solver;
                Term* ti = rename_state_vars(th_, target_x0, x0_, x0_, tgt_locs, "urt2");
                rw.push(1);
                rw.assert_formula(ti);
                LBool rr = rw.check_sat();
                rw.pop(1);
                if (rr == LBool::UNSAT) return PowerStatus::Unreachable;
                if (rr == LBool::UNKNOWN) return PowerStatus::Failed;
            }

            // Branch 1: Ensure `Reach_{<2^{k-1}} /\ Target` is UNSAT first!
            {
                ConcreteTrace b1_tr;
                PowerStatus b1_st;
                if (probe) {
                    ProbeBudget sb{1, budget.node_budget};
                    b1_st = check_reach(level - 1, target_x0, true, sb, b1_tr);
                    budget.node_budget = sb.node_budget;
                    if (b1_st == PowerStatus::Reachable && budget.leaf_budget > 0) {
                        --budget.leaf_budget;
                    }
                } else {
                    ProbeBudget dummy{0, 0};
                    b1_st = check_reach(level - 1, target_x0, false, dummy, b1_tr);
                }
                if (b1_st == PowerStatus::Reachable) {
                    out_trace = std::move(b1_tr);
                    return PowerStatus::Reachable;
                }
                if (b1_st != PowerStatus::Unreachable) return b1_st;
            }

            // Branch 2: Check `U_{k-1}(X0) /\ E_{k-1}(X0, X1) /\ Target(X1)`
            sync_reach_step_solver(level);
            ChcWorkerSolver& sw = *reach_levels_[level]->step_solver;
            Term* ti1 = rename_state_vars(th_, target_x0, x0_, x1_, tgt_locs, "ust");
            sw.push(1);
            sw.assert_formula(ti1);
            LBool r = sw.check_sat();

            if (r == LBool::UNSAT) {
                sw.pop(1);
                // BOTH U_{k-1}(X1) /\ Target(X1) AND U_{k-1}(X0) /\ E_{k-1}(X0, X1) /\ Target(X1)
                // are UNSAT! Extract unary interpolant over X1!
                Term* u_prev0 = reach_formula(level - 1);
                Term* e_prev01 = exact_formula(level - 1);
                Term* step_a = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{u_prev0, e_prev01}));
                ItpStrength st = (target_x0 == bad_eff_ && large_ts_) ? ItpStrength::Weak
                                                                      : ItpStrength::Strong;
                Term* itp2 = compute_clean_interpolant(
                    th_, step_a, ti1, x1_, st, timeout_, cfg_.sat_solver, 260);
                if (!itp2) return PowerStatus::Failed;

                Term* itp2_x0 = rename_state_vars(th_, itp2, x1_, x0_);
                // Check if `U_{k-1}(X0) => itp2_x0` already holds (avoids unnecessary disjunction!)
                bool u_implies_itp2 = false;
                {
                    sync_reach_solver(level - 1);
                    ChcWorkerSolver& urw = *reach_levels_[level - 1]->reach_solver;
                    urw.push(1);
                    urw.assert_formula(th_.mk_not(itp2_x0));
                    u_implies_itp2 = (urw.check_sat() == LBool::UNSAT);
                    urw.pop(1);
                }

                Term* final_lem = nullptr;
                if (u_implies_itp2) {
                    final_lem = itp2_x0;
                } else {
                    // Try monolithic interpolant of `(U_{k-1}(X1) \/ (U_{k-1}(X0) /\ E_{k-1}(X0, X1)), Target(X1))`
                    Term* u_prev1 = rename_state_vars(th_, u_prev0, x0_, x1_);
                    Term* union_a = simplify_chc_term(th_, th_.mk_or(u_prev1, step_a));
                    if (Term* itp_u = compute_clean_interpolant(
                            th_, union_a, ti1, x1_, st, timeout_, cfg_.sat_solver, 220)) {
                        final_lem = rename_state_vars(th_, itp_u, x1_, x0_);
                    } else {
                        // Sound disjunction fallback: I_1 \/ I_2 where U_{k-1} => I_1 and I_1 /\ Target UNSAT
                        Term* ti0 = rename_state_vars(th_, target_x0, x0_, x0_, tgt_locs, "ut0");
                        Term* itp1 = compute_clean_interpolant(
                            th_, u_prev0, ti0, x0_, st, timeout_, cfg_.sat_solver, 180);
                        if (!itp1) itp1 = u_prev0; // U_{k-1} itself is always pure over x0_ and blocks Target!
                        final_lem = simplify_disj_subsumption(
                            th_, std::vector<Term*>{itp1, itp2_x0}, timeout_, cfg_.sat_solver);
                    }
                }
                if (!final_lem) return PowerStatus::Failed;
                ++refinements_;
                (void)add_reach_lemma(level, final_lem);
                return PowerStatus::Unreachable;
            }
            if (r != LBool::SAT) {
                sw.pop(1);
                return PowerStatus::Failed;
            }

            // SAT: extract midpoint X0 (and concrete 1-step end/tidx for level == 1!)
            std::vector<Term*> mid_vals;
            bool got_mid = eval_state_vector(sw, x0_, mid_vals);
            Term* mid_pt = got_mid ? mk_point_formula(mid_vals) : nullptr;
            std::vector<Term*> lvl1_end_vals;
            size_t lvl1_tidx = 0;
            bool lvl1_ok = false;
            if (level == 1) {
                lvl1_ok = eval_state_vector(sw, x1_, lvl1_end_vals);
                lvl1_tidx = pick_firing_index(
                    th_, sw, reach_levels_[1]->step_trans_sels, ts_.trans.size());
            }
            Term* mid_l = nullptr;
            Term* mid_r = nullptr;
            if (!probe && cfg_.use_mbp) {
                if (level == 1) {
                    if (!large_ts_) mid_r = project_state_cube(sw, x0_, {trans_eff_, ti1});
                } else {
                    Term* e_prev01 = exact_formula(level - 1);
                    mid_l = reach_formula(level - 1);
                    mid_r = project_state_cube(sw, x0_, {e_prev01, ti1});
                }
            }
            sw.pop(1);
            if (!mid_pt) return PowerStatus::Failed;

            const size_t prev_u_lemmas = reach_levels_[level - 1]->lemmas.size();
            const size_t prev_e_lemmas =
                (level >= 2) ? exact_levels_[level - 1]->lemmas.size() : 0u;
            auto progressed = [&]() -> bool {
                return reach_levels_[level - 1]->lemmas.size() > prev_u_lemmas ||
                       (level >= 2 && exact_levels_[level - 1]->lemmas.size() > prev_e_lemmas);
            };

            auto try_reach_half = [&](Term* tgt, ConcreteTrace& tr) -> PowerStatus {
                if (probe) {
                    ProbeBudget sb{1, budget.node_budget};
                    PowerStatus s = check_reach(level - 1, tgt, true, sb, tr);
                    budget.node_budget = sb.node_budget;
                    if (s == PowerStatus::Reachable && budget.leaf_budget > 0) --budget.leaf_budget;
                    return s;
                }
                int ki = static_cast<int>(std::min<uint32_t>(level, 1000u));
                ProbeBudget fb{2, ki * (ki + 3) + 40};
                return check_reach(level - 1, tgt, true, fb, tr);
            };
            auto try_exact_half = [&](Term* sf, Term* st_to, ConcreteTrace& tr) -> PowerStatus {
                if (probe) {
                    ProbeBudget sb{1, budget.node_budget};
                    PowerStatus s = check_exact(level - 1, sf, st_to, true, sb, tr);
                    budget.node_budget = sb.node_budget;
                    if (s == PowerStatus::Reachable && budget.leaf_budget > 0) --budget.leaf_budget;
                    return s;
                }
                int ki = static_cast<int>(std::min<uint32_t>(level, 1000u));
                ProbeBudget fb{2, ki * (ki + 3) + 40};
                return check_exact(level - 1, sf, st_to, true, fb, tr);
            };

            // Fast exact level == 1 path: E_0 == T_eff is ALREADY exact!
            // We only need to check whether mid_r / mid_pt is reachable in 0 steps (Init)!
            if (level == 1) {
                if (!probe && mid_r && mid_r != mid_pt) {
                    ConcreteTrace t1;
                    PowerStatus s1 = try_reach_half(mid_r, t1);
                    if (progressed()) continue;
                    if (s1 == PowerStatus::Failed) return PowerStatus::Failed;
                    if (s1 == PowerStatus::Reachable && !t1.end_vals.empty()) {
                        ConcreteTrace t2;
                        PowerStatus s2 = try_exact_half(mk_point_formula(t1.end_vals), target_x0, t2);
                        if (s2 == PowerStatus::Reachable) {
                            out_trace = stitch_traces(t1, t2);
                            return PowerStatus::Reachable;
                        }
                        if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
                    }
                }
                ConcreteTrace t1;
                PowerStatus s1 = try_reach_half(mid_pt, t1);
                if (progressed()) continue;
                if (s1 == PowerStatus::Reachable && lvl1_ok) {
                    out_trace.start_vals = mid_vals;
                    out_trace.end_vals = std::move(lvl1_end_vals);
                    out_trace.trans_indices = {lvl1_tidx};
                    return PowerStatus::Reachable;
                }
                if (s1 == PowerStatus::BudgetExceeded) return PowerStatus::BudgetExceeded;
                return PowerStatus::Failed;
            }

            // For level >= 2 when E_{k-1} is still sparse, test `U_{k-1} -> Target` in 1 shot first!
            if (!probe && mid_l && mid_l != th_.true_term() &&
                exact_levels_[level - 1]->lemmas.size() <= 4) {
                ConcreteTrace t2;
                PowerStatus s2 = try_exact_half(mid_l, target_x0, t2);
                if (progressed()) continue;
                if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
            }

            // At root, try MBP-generalized `mid_r` first for sharper unary reach lemmas!
            if (!probe && mid_r && mid_r != mid_pt) {
                ConcreteTrace t1;
                PowerStatus s1 = try_reach_half(mid_r, t1);
                if (progressed()) continue;
                if (s1 == PowerStatus::Failed) return PowerStatus::Failed;
                if (s1 == PowerStatus::Reachable && !t1.end_vals.empty()) {
                    Term* ept = mk_point_formula(t1.end_vals);
                    ConcreteTrace t2;
                    PowerStatus s2 = try_exact_half(ept, target_x0, t2);
                    if (progressed()) continue;
                    if (s2 == PowerStatus::Reachable) {
                        out_trace = stitch_traces(t1, t2);
                        return PowerStatus::Reachable;
                    }
                    if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
                }
            }
            if (!probe && mid_l && mid_l != th_.true_term() &&
                exact_levels_[level - 1]->lemmas.size() > 4) {
                ConcreteTrace t2;
                PowerStatus s2 = try_exact_half(mid_l, target_x0, t2);
                if (progressed()) continue;
                if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
            }

            // Pure midpoint bisection: `Reach_{<2^{k-1}} -> mid_pt` AND `mid_pt ->_{=2^{k-1}} Target`
            if (!probe || (budget.leaf_budget > 0 && budget.node_budget > 0)) {
                ConcreteTrace t1, t2;
                PowerStatus s1 = try_reach_half(mid_pt, t1);
                if (progressed()) continue;
                if (s1 == PowerStatus::Unreachable) {
                    return probe ? PowerStatus::BudgetExceeded : PowerStatus::Failed;
                }
                if (s1 == PowerStatus::Failed) return PowerStatus::Failed;

                if (!probe || budget.node_budget > 0) {
                    PowerStatus s2 = try_exact_half(mid_pt, target_x0, t2);
                    if (progressed()) continue;
                    if (s2 == PowerStatus::Unreachable) {
                        return probe ? PowerStatus::BudgetExceeded : PowerStatus::Failed;
                    }
                    if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
                    if (s1 == PowerStatus::Reachable && s2 == PowerStatus::Reachable) {
                        out_trace = stitch_traces(t1, t2);
                        return PowerStatus::Reachable;
                    }
                }
            }

            if (probe) return PowerStatus::BudgetExceeded;

            // Root concrete CEX confirmation
            ConcreteTrace ex1, ex2;
            const int cap_steps = static_cast<int>(std::min<uint32_t>(cfg_.max_cex_steps, 100000u));
            int b1 = cap_steps;
            PowerStatus es1 = check_reach_concrete(level - 1, mid_pt, b1, ex1);
            if (progressed()) continue;
            if (es1 == PowerStatus::Unreachable || es1 == PowerStatus::Failed) return PowerStatus::Failed;
            int b2 = (es1 == PowerStatus::Reachable)
                         ? (cap_steps - static_cast<int>(std::min<size_t>(ex1.trans_indices.size(), 100000u)))
                         : cap_steps;
            if (b2 >= 0) {
                PowerStatus es2 = check_exact_concrete(level - 1, mid_pt, target_x0, b2, ex2);
                if (progressed()) continue;
                if (es2 == PowerStatus::Unreachable || es2 == PowerStatus::Failed) return PowerStatus::Failed;
                if (es1 == PowerStatus::Reachable && es2 == PowerStatus::Reachable) {
                    out_trace = stitch_traces(ex1, ex2);
                    return PowerStatus::Reachable;
                }
            }
            return PowerStatus::BudgetExceeded;
        }
        return probe ? PowerStatus::BudgetExceeded : PowerStatus::Failed;
    }

    PowerStatus check_reach_concrete(uint32_t level,
                                     Term* target_x0,
                                     int& step_budget,
                                     ConcreteTrace& out_trace) {
        if (is_timed_out(timeout_)) return PowerStatus::Failed;
        if (step_budget < 0) return PowerStatus::BudgetExceeded;
        if (level <= 1) {
            ProbeBudget dummy{1, 1};
            PowerStatus s = check_reach(level, target_x0, false, dummy, out_trace);
            if (s == PowerStatus::Reachable) {
                step_budget -= static_cast<int>(out_trace.trans_indices.size());
                if (step_budget < 0) return PowerStatus::BudgetExceeded;
            }
            return s;
        }
        ensure_reach_level(level);
        ensure_exact_level(level - 1);
        const auto tgt_locs = state_locals(target_x0);

        for (uint32_t iter = 0; iter < 32; ++iter) {
            if (is_timed_out(timeout_) ||
            (cfg_.max_refinements > 0 && refinements_ >= cfg_.max_refinements)) {
                return PowerStatus::Failed;
            }
            // Check < 2^{k-1} first
            int save_b = step_budget;
            ConcreteTrace b1_tr;
            PowerStatus b1_st = check_reach_concrete(level - 1, target_x0, step_budget, b1_tr);
            if (b1_st == PowerStatus::Reachable) {
                out_trace = std::move(b1_tr);
                return PowerStatus::Reachable;
            }
            if (b1_st != PowerStatus::Unreachable) {
                step_budget = save_b;
                return b1_st;
            }

            sync_reach_step_solver(level);
            ChcWorkerSolver& sw = *reach_levels_[level]->step_solver;
            Term* ti1 = rename_state_vars(th_, target_x0, x0_, x1_, tgt_locs, "xust");
            sw.push(1);
            sw.assert_formula(ti1);
            LBool r = sw.check_sat();
            if (r == LBool::UNSAT) {
                sw.pop(1);
                Term* u_prev0 = reach_formula(level - 1);
                Term* e_prev01 = exact_formula(level - 1);
                Term* step_a = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{u_prev0, e_prev01}));
                Term* itp2 = compute_clean_interpolant(
                    th_, step_a, ti1, x1_, ItpStrength::Weak, timeout_, cfg_.sat_solver, 220);
                if (!itp2) return PowerStatus::Failed;
                Term* itp2_x0 = rename_state_vars(th_, itp2, x1_, x0_);
                Term* lem = simplify_disj_subsumption(
                    th_, std::vector<Term*>{u_prev0, itp2_x0}, timeout_, cfg_.sat_solver);
                ++refinements_;
                (void)add_reach_lemma(level, lem);
                return PowerStatus::Unreachable;
            }
            if (r != LBool::SAT) {
                sw.pop(1);
                return PowerStatus::Failed;
            }
            std::vector<Term*> mid_vals;
            bool ok = eval_state_vector(sw, x0_, mid_vals);
            sw.pop(1);
            if (!ok) return PowerStatus::Failed;
            Term* mid_pt = mk_point_formula(mid_vals);

            const size_t pu = reach_levels_[level - 1]->lemmas.size();
            const size_t pe = exact_levels_[level - 1]->lemmas.size();
            ConcreteTrace t1, t2;
            PowerStatus s1 = check_reach_concrete(level - 1, mid_pt, step_budget, t1);
            if (reach_levels_[level - 1]->lemmas.size() > pu ||
                exact_levels_[level - 1]->lemmas.size() > pe) {
                step_budget = save_b;
                continue;
            }
            if (s1 == PowerStatus::Unreachable) return PowerStatus::Failed;
            if (s1 != PowerStatus::Reachable) return s1;

            PowerStatus s2 = check_exact_concrete(level - 1, mid_pt, target_x0, step_budget, t2);
            if (reach_levels_[level - 1]->lemmas.size() > pu ||
                exact_levels_[level - 1]->lemmas.size() > pe) {
                step_budget = save_b;
                continue;
            }
            if (s2 == PowerStatus::Unreachable) return PowerStatus::Failed;
            if (s2 != PowerStatus::Reachable) return s2;

            out_trace = stitch_traces(t1, t2);
            return PowerStatus::Reachable;
        }
        return PowerStatus::Failed;
    }

    // =====================================================================
    // Fixedpoint Detection, Bounded CTI Strengthening & Multi-Phase Invariant Extraction
    // Returns true if `res` has been finalized (SAT or UNSAT).
    // =====================================================================
    bool try_extract_inductive_invariant(uint32_t k, TpaResult& res) {
        if (is_timed_out(timeout_)) return false;

        // 1. Direct 1-inductiveness check of U_k(x) using persistent `ind_check_solver_`
        //    plus bounded CTI-driven strengthening at level k!
        ScopedSliceTimeout fp_tmo(timeout_, compute_slice_ms(timeout_, 220, 60, 3));
        const uint32_t max_cti_rounds = (k == 0) ? 5u : (k <= 2 ? 7u : 8u);

        for (uint32_t cti = 0; cti <= max_cti_rounds && !is_timed_out(&fp_tmo); ++cti) {
            Term* uk = reach_formula(k);
            Term* uk_x1 = rename_state_vars(th_, uk, x0_, x1_);
            ind_check_solver_->push(1);
            ind_check_solver_->assert_formula(uk);
            ind_check_solver_->assert_formula(th_.mk_not(uk_x1));
            LBool r = ind_check_solver_->check_sat();
            if (r == LBool::UNSAT) {
                ind_check_solver_->pop(1);
                // U_k is 1-inductive, Init => U_k, and U_k /\ Bad is UNSAT!
                Term* inv = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{aux_inv_, uk}));
                if (try_finalize_sat(inv, res)) return true;
                break;
            }
            if (r != LBool::SAT || cti == max_cti_rounds) {
                ind_check_solver_->pop(1);
                break;
            }

            // Extract CTI state X0 (and MBP predecessor cube of `T_eff /\ !U_k(X1)`)
            std::vector<Term*> cti_vals;
            bool got_pt = eval_state_vector(*ind_check_solver_, x0_, cti_vals);
            Term* cti_cube = nullptr;
            if (cfg_.use_mbp && !large_ts_) {
                cti_cube = project_state_cube(*ind_check_solver_, x0_, {trans_eff_, th_.mk_not(uk_x1)});
            }
            ind_check_solver_->pop(1);

            if (!cti_cube && got_pt) cti_cube = mk_point_formula(cti_vals);
            if (!cti_cube) break;

            // Fast 1-step relative-induction CTI check (learns globally 1-inductive lemmas in ~2ms!)
            {
                std::vector<Term*> clits_raw, clits;
                flatten_conjunction(cti_cube, clits_raw);
                for (Term* l : clits_raw) {
                    if (l && l != th_.true_term()) clits.push_back(l);
                }
                if (!clits.empty() && clits.size() <= 512) {
                    std::vector<Term*> i_assumps;
                    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> iw2i;
                    for (size_t i = 0; i < clits.size(); ++i) {
                        Term* wl = init_solver_->to_worker(clits[i]);
                        i_assumps.push_back(wl);
                        iw2i[wl] = i;
                    }
                    if (init_solver_->check_sat_assuming_worker(i_assumps) == LBool::UNSAT) {
                        auto icore = init_solver_->get_unsat_assumptions_worker();
                        std::vector<Term*> s_assumps;
                        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> sw2i;
                        for (size_t i = 0; i < clits.size(); ++i) {
                            Term* wl = ind_check_solver_->to_worker(
                                rename_state_vars(th_, clits[i], x0_, x1_));
                            s_assumps.push_back(wl);
                            sw2i[wl] = i;
                        }
                        ind_check_solver_->push(1);
                        ind_check_solver_->assert_formula(uk);
                        ind_check_solver_->assert_formula(th_.mk_not(cti_cube));
                        LBool sr = ind_check_solver_->check_sat_assuming_worker(s_assumps);
                        if (sr == LBool::UNSAT) {
                            auto score = ind_check_solver_->get_unsat_assumptions_worker();
                            ind_check_solver_->pop(1);
                            std::vector<bool> keep(clits.size(), false);
                            for (Term* wc : icore) {
                                if (auto it = iw2i.find(wc); it != iw2i.end()) keep[it->second] = true;
                            }
                            for (Term* wc : score) {
                                if (auto it = sw2i.find(wc); it != sw2i.end()) keep[it->second] = true;
                            }
                            std::vector<Term*> shrunk;
                            for (size_t i = 0; i < clits.size(); ++i) {
                                if (keep[i]) shrunk.push_back(clits[i]);
                            }
                            if (!shrunk.empty()) {
                                Term* sc = simplify_chc_term(th_, mk_conj(th_, shrunk));
                                Term* lem = simplify_chc_term(th_, th_.mk_not(sc));
                                if (shrunk.size() < clits.size()) {
                                    ind_check_solver_->push(1);
                                    ind_check_solver_->assert_formula(uk);
                                    ind_check_solver_->assert_formula(lem);
                                    ind_check_solver_->assert_formula(
                                        rename_state_vars(th_, sc, x0_, x1_));
                                    LBool vr = ind_check_solver_->check_sat();
                                    ind_check_solver_->pop(1);
                                    if (vr != LBool::UNSAT) {
                                        lem = simplify_chc_term(th_, th_.mk_not(cti_cube));
                                    }
                                }
                                // Safe to add to U_k (holds on Init and preserved under U_k /\ lem /\ T!)
                                if (add_reach_lemma(k, lem)) continue;
                            }
                        } else {
                            ind_check_solver_->pop(1);
                        }
                    }
                }
            }

            // Try to refute CTI cube within < 2^k steps (fast bounded probe!)
            const size_t lemmas_before = reach_levels_[k]->lemmas.size();
            ConcreteTrace dummy_tr;
            int ki = static_cast<int>(std::min<uint32_t>(k, 64u));
            ProbeBudget pb{1, ki * (ki + 2) + 24};
            PowerStatus ps = check_reach(k, cti_cube, /*probe=*/true, pb, dummy_tr);
            if (ps == PowerStatus::Unreachable && reach_levels_[k]->lemmas.size() > lemmas_before) {
                continue; // U_k strengthened! Re-check 1-inductiveness immediately!
            }
            // CTI is genuinely reachable in < 2^k steps (or budget hit) -> advance to k + 1!
            break;
        }

        // 2. Check if a 1-inductive Houdini subset of U_k's lemmas already blocks Bad!
        if (k >= 1 && !is_timed_out(timeout_)) {
            const auto& u_lems = reach_levels_[k]->lemmas;
            if (u_lems.size() >= 2 && u_lems.size() <= 48) {
                ScopedSliceTimeout htmo(timeout_, compute_slice_ms(timeout_, 100, 30, 5));
                std::vector<bool> alive(u_lems.size(), true);
                size_t cnt = u_lems.size();
                std::vector<Term*> primed(u_lems.size(), nullptr);
                for (size_t i = 0; i < u_lems.size(); ++i) {
                    primed[i] = rename_state_vars(th_, u_lems[i], x0_, x1_);
                }
                ChcWorkerSolver hw(th_, WorkerMode::Standard, 0, &htmo, cfg_.sat_solver);
                hw.assert_formula(trans_eff_);
                std::vector<Term*> act(u_lems.size(), nullptr);
                for (size_t i = 0; i < u_lems.size(); ++i) {
                    act[i] = th_.create_fresh_term_variable("fph_" + std::to_string(i), th_.bool_sort());
                    hw.assert_formula(th_.mk_implies(act[i], u_lems[i]));
                }
                bool conv = false;
                while (cnt > 0 && !is_timed_out(&htmo)) {
                    std::vector<Term*> assumps, negp;
                    for (size_t i = 0; i < u_lems.size(); ++i) {
                        if (alive[i]) {
                            assumps.push_back(act[i]);
                            negp.push_back(th_.mk_not(primed[i]));
                        }
                    }
                    hw.push(1);
                    hw.assert_formula(mk_disj(th_, negp));
                    LBool hr = hw.check_sat_assuming(assumps);
                    if (hr == LBool::UNSAT) {
                        hw.pop(1);
                        conv = true;
                        break;
                    }
                    if (hr == LBool::SAT) {
                        size_t dropped = 0;
                        for (size_t i = 0; i < u_lems.size(); ++i) {
                            if (alive[i] && hw.eval(primed[i]) == th_.false_term()) {
                                alive[i] = false;
                                --cnt;
                                ++dropped;
                            }
                        }
                        hw.pop(1);
                        if (dropped == 0) break;
                    } else {
                        hw.pop(1);
                        break;
                    }
                }
                if (conv && cnt > 0) {
                    std::vector<Term*> kept;
                    if (aux_inv_ != th_.true_term()) kept.push_back(aux_inv_);
                    for (size_t i = 0; i < u_lems.size(); ++i) {
                        if (alive[i]) kept.push_back(u_lems[i]);
                    }
                    Term* cand = simplify_chc_term(th_, mk_conj(th_, kept));
                    ChcWorkerSolver bw(th_, WorkerMode::Standard, 0, &htmo, cfg_.sat_solver);
                    bw.assert_formula(cand);
                    bw.assert_formula(bad_eff_);
                    if (bw.check_sat() == LBool::UNSAT) {
                        if (try_finalize_sat(cand, res)) return true;
                    }
                }
            }
        }

        // 3. Multi-phase / concurrent mutual-CTI acceleration via bounded persistent IC3/PDR burst
        //    at shallow levels k = 1..2 (catches stuttering/oscillating invariants & shallow CEXs
        //    fast while leaving exponential binary powers untouched for deep counters!)
        if (cfg_.use_karr_invariants && (k == 1 || k == 2) && !is_timed_out(timeout_)) {
            if (!pdr_) {
                pdr_ = std::make_unique<BoundedPdrStrengthener>(
                    ts_, aux_inv_, timeout_, cfg_.sat_solver, 12u);
            }
            const uint32_t max_seed_frame = (1u << k) - 1u; // U_k covers <= 2^k - 1 steps
            pdr_->seed_frame_lemmas(max_seed_frame, reach_levels_[k]->lemmas);
            int64_t burst_ms = (k == 1) ? (large_ts_ ? 160 : 120) : (large_ts_ ? 240 : 160);
            uint32_t tdepth = (k == 1) ? 4u : 8u;
            PdrBurstResult pr = pdr_->run_burst(tdepth, burst_ms, /*max_blocks=*/48, false);
            if (pr.outcome == PdrOutcome::Safe && pr.invariant) {
                if (try_finalize_sat(pr.invariant, res)) return true;
            }
            if (pr.outcome == PdrOutcome::Unsafe &&
                pr.cex_trans_idxs.size() <= cfg_.max_cex_steps) {
                if (auto cex = ts_.build_cex(pr.cex_fact_idx, pr.cex_trans_idxs, pr.cex_bad_idx,
                                             timeout_, cfg_.sat_solver)) {
                    if (try_finalize_unsat(std::move(*cex), res)) return true;
                }
            }
            for (Term* lem : pr.promoted_1ind) {
                if (!lem || lem == th_.true_term()) continue;
                (void)add_reach_lemma(k, lem);
                ind_check_solver_->assert_formula(lem);
            }
        }

        return false;
    }

    bool build_verified_trace_cex(const ConcreteTrace& trace, ChcCounterexample& out_cex) const {
        if (trace.start_vals.empty() || trace.end_vals.empty()) return false;
        size_t fact_idx = 0;
        if (ts_.facts.size() > 1) {
            ChcWorkerSolver wi(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            std::vector<Term*> sels;
            wi.assert_formula(mk_point_formula(trace.start_vals));
            wi.assert_formula(ts_.instantiate_init(x0_, &sels, "tpa_ci"));
            if (wi.check_sat() != LBool::SAT) return false;
            fact_idx = pick_firing_index(th_, wi, sels, ts_.facts.size());
        }
        size_t bad_idx = 0;
        if (ts_.bads.size() > 1) {
            ChcWorkerSolver wb(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            std::vector<Term*> sels;
            wb.assert_formula(mk_point_formula(trace.end_vals));
            wb.assert_formula(ts_.instantiate_bad(x0_, &sels, "tpa_cb"));
            if (wb.check_sat() != LBool::SAT) return false;
            bad_idx = pick_firing_index(th_, wb, sels, ts_.bads.size());
        }
        auto cex = ts_.build_cex(fact_idx, trace.trans_indices, bad_idx, timeout_, cfg_.sat_solver);
        if (!cex.has_value()) return false;
        out_cex = std::move(*cex);
        return true;
    }

    bool try_finalize_sat(Term* ts_inv, TpaResult& res) const {
        if (!ts_inv || !is_pure_over_vars(ts_inv, ts_.x_set)) return false;
        if (dag_size(ts_inv) > 16384) return false;
        if (bounded_tree_size(ts_inv, 24000) > 24000) {
            Term* comp = compress_via_atom_cover(th_, ts_inv, th_.mk_not(ts_inv), ts_inv,
                                                 ts_.x_set, timeout_, cfg_.sat_solver, 48, 200);
            if (!comp) return false;
            ts_inv = comp;
        }
        auto sol = ts_.build_solution(ts_inv, timeout_, cfg_.sat_solver);
        if (!sol.has_value()) return false;
        if (cfg_.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_solution(prob_, *sol, err, timeout_, cfg_.sat_solver)) {
                return false;
            }
        }
        res.status = LBool::SAT;
        res.solution = std::move(*sol);
        res.reason_unknown.clear();
        return true;
    }

    bool try_finalize_unsat(ChcCounterexample cex, TpaResult& res) const {
        if (cfg_.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_counterexample(prob_, cex, err, timeout_, cfg_.sat_solver, &cex)) {
                return false;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(cex);
        res.reason_unknown.clear();
        return true;
    }

    const ChcProblem& prob_;
    const LinearTS& ts_;
    Theory& th_;
    TpaConfig cfg_;
    const TimeoutHandler* timeout_ = nullptr;

    std::vector<TermVariable*> x0_, x1_, x2_;
    std::unordered_set<TermVariable*> x0_set_, x1_set_, x2_set_, x01_set_, x02_set_;
    std::vector<TermVariable*> x01_vec_, x02_vec_;

    Term* aux_inv_ = nullptr;
    Term* aux_inv_x1_ = nullptr;
    Term* init_eff_ = nullptr;
    Term* bad_eff_ = nullptr;
    Term* trans_eff_ = nullptr;
    bool large_ts_ = false;

    std::vector<std::pair<uint32_t, Term*>> global_transitive_lemmas_;
    std::vector<ConstantDelta> constant_deltas_;

    std::unique_ptr<ChcWorkerSolver> init_solver_;
    std::vector<Term*> init_fact_sels_;
    std::unique_ptr<ChcWorkerSolver> base_trans_solver_;
    std::vector<Term*> base_trans_sels_;
    std::unique_ptr<ChcWorkerSolver> ind_check_solver_;

    std::vector<std::unique_ptr<ReachLevel>> reach_levels_;
    std::vector<std::unique_ptr<ExactLevel>> exact_levels_;
    std::unique_ptr<BoundedPdrStrengthener> pdr_;
    uint32_t refinements_ = 0;
    bool initialized_ = false;
    uint32_t cur_k_ = 0;
    uint32_t max_level_reached_ = 0;
};

} // namespace

// =========================================================================
// ChcTpaSession (Resumable Split-TPA Session)
// =========================================================================

struct ChcTpaSession::Impl {
    const ChcProblem& prob;
    TpaConfig cfg;
    SessionTimeoutProxy timeout_proxy;

    bool built = false;
    bool inapplicable = false;
    std::string reject_reason;
    bool finished = false;
    TpaResult terminal_res;

    ts_detail::LinearTS ts;
    std::unique_ptr<SplitTpaEngine> engine;

    Impl(const ChcProblem& p, const TpaConfig& c) : prob(p), cfg(c) {}

    TpaResult run_slice(uint32_t max_level,
                        uint32_t max_refinements,
                        const TimeoutHandler* timeout) {
        using namespace ts_detail;
        if (finished) return terminal_res;

        SessionTimeoutGuard guard(timeout_proxy, timeout);
        const TimeoutHandler* tmo = &timeout_proxy;
        cfg.max_level = max_level;
        cfg.max_refinements = max_refinements;

        TpaResult res;
        if (is_timed_out(tmo)) {
            res.reason_unknown = "timeout";
            return res;
        }

        if (!built) {
            if (!LinearTS::build(prob, /*allow_bv=*/false, cfg.inline_chains, tmo, cfg.sat_solver, ts)) {
                inapplicable = true;
                reject_reason = ts.reject_reason.empty() ? "unsupported-chc" : ts.reject_reason;
                finished = true;
                terminal_res.status = LBool::UNKNOWN;
                terminal_res.reason_unknown = reject_reason;
                return terminal_res;
            }
            if (ts.trivial_sat) {
                if (cfg.verify_solution) {
                    std::string err;
                    if (!ChcVerifier::verify_solution(prob, ts.trivial_solution, err, tmo, cfg.sat_solver)) {
                        res.reason_unknown = "verification-failed: " + err;
                        return res;
                    }
                }
                res.status = LBool::SAT;
                res.solution = std::move(ts.trivial_solution);
                finished = true;
                terminal_res = res;
                return res;
            }
            if (ts.trivial_unsat) {
                if (cfg.verify_solution) {
                    std::string err;
                    if (!ChcVerifier::verify_counterexample(prob, ts.trivial_cex, err, tmo,
                                                            cfg.sat_solver, &ts.trivial_cex)) {
                        res.reason_unknown = "cex-verification-failed: " + err;
                        return res;
                    }
                }
                res.status = LBool::UNSAT;
                res.cex = std::move(ts.trivial_cex);
                finished = true;
                terminal_res = res;
                return res;
            }
            engine = std::make_unique<SplitTpaEngine>(prob, ts, cfg, tmo);
            built = true;
        }

        if (inapplicable || !engine) {
            res.reason_unknown = reject_reason;
            return res;
        }

        TpaResult r = engine->run_until(max_level, max_refinements);
        if (r.status == LBool::SAT || r.status == LBool::UNSAT) {
            finished = true;
            terminal_res = r;
        }
        return r;
    }
};

ChcTpaSession::ChcTpaSession(const ChcProblem& prob, const TpaConfig& cfg)
    : impl_(std::make_unique<Impl>(prob, cfg)) {}

ChcTpaSession::~ChcTpaSession() = default;

TpaResult ChcTpaSession::run(uint32_t max_level,
                             uint32_t max_refinements,
                             const TimeoutHandler* timeout) {
    if (!impl_) return {};
    return impl_->run_slice(max_level, max_refinements, timeout);
}

// =========================================================================
// ChcTpa::solve
// =========================================================================

TpaResult ChcTpa::solve(const ChcProblem& prob,
                        const TpaConfig& cfg,
                        const TimeoutHandler* timeout) {
    ChcTpaSession session(prob, cfg);
    return session.run(cfg.max_level, cfg.max_refinements, timeout);
}

} // namespace helix::chc
