#include "chc/engines/kind/chc_kind.hpp"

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

namespace helix::chc {

namespace {

using namespace ts_detail;

// =========================================================================
// ChcKind: Generalized 1-Inductive Invariant Synthesis for k >= 1
// =========================================================================

// Method 1: Exact bounded weakest-preimage conjunction W_{k-1} for piecewise-functional transitions.
// Upgraded: supports up to 32 branches, BV/Arith offset inversion, DAG cap 16384.
Term* synthesize_functional_kind_invariant(const LinearTS& ts,
                                           uint32_t k,
                                           Term* aux_inv,
                                           Term* prop_p,
                                           const TimeoutHandler* timeout,
                                           const std::string& sat_solver) {
    if (k == 0 || !prop_p) return nullptr;
    Theory& th = *ts.th;
    std::vector<FunctionalBranch> branches;
    if (!ts.extract_functional_branches(branches, 32)) return nullptr;

    Term* cur = simplify_chc_term(th, prop_p);
    constexpr size_t kMaxDagSize = 16384;
    for (uint32_t step = 1; step < k; ++step) {
        if (is_timed_out(timeout)) return nullptr;
        std::vector<Term*> parts;
        parts.reserve(branches.size() + 1);
        parts.push_back(prop_p);
        for (const FunctionalBranch& br : branches) {
            std::unordered_map<TermVariable*, Term*> subst;
            subst.reserve(ts.x.size() * 2 + 1);
            for (size_t i = 0; i < ts.x.size(); ++i) subst[ts.x[i]] = br.next[i];
            Term* wp_br = substitute_term(th, cur, subst);
            Term* guarded = (br.guard == th.true_term()) ? wp_br : th.mk_implies(br.guard, wp_br);
            parts.push_back(guarded);
        }
        cur = simplify_chc_term(th, mk_conj(th, parts));
        if (dag_size(cur) > kMaxDagSize || bounded_tree_size(cur, 40000) > 40000) return nullptr;
    }
    Term* full = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{aux_inv, cur}));
    if (check_ts_1inductive(ts, full, timeout, sat_solver)) return full;
    return nullptr;
}

// Method 2: Forward & Backward Sequential Craig-Interpolated 1-Inductive Invariant Synthesis.
// Uses upgraded linear-size ITE/div/mod flattening + dual-polarity interpolation!
Term* synthesize_interpolated_kind_invariant(const LinearTS& ts,
                                             uint32_t k,
                                             Term* aux_inv,
                                             Term* prop_p,
                                             const TimeoutHandler* timeout,
                                             const std::string& sat_solver) {
    if (k == 0 || !prop_p || ts.pure_bv) return nullptr;
    Theory& th = *ts.th;

    std::vector<std::vector<TermVariable*>> states(k + 1);
    for (uint32_t i = 0; i <= k; ++i) {
        states[i] = ts.make_fresh_state("ki_" + std::to_string(i));
    }

    std::vector<Term*> step_f(k, nullptr);
    for (uint32_t m = 0; m < k; ++m) {
        Term* pm = rename_state_vars(th, prop_p, ts.x, states[m]);
        Term* tm = ts.instantiate_trans(states[m], states[m + 1], nullptr,
                                        "ki_tr_" + std::to_string(m));
        step_f[m] = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{pm, tm}));
    }
    Term* bad_k = simplify_chc_term(
        th, mk_conj(th, std::vector<Term*>{
                            rename_state_vars(th, aux_inv, ts.x, states[k]),
                            ts.instantiate_bad(states[k], nullptr, "ki_bad")}));

    // Try forward direct, forward weak, and forward strong polarities
    for (ItpStrength strength : {ItpStrength::Direct, ItpStrength::Weak, ItpStrength::Strong}) {
        if (is_timed_out(timeout)) return nullptr;
        std::vector<Term*> j_list;
        j_list.reserve(k);
        Term* j_prev = prop_p;
        bool ok = true;

        for (uint32_t j = 1; j <= k; ++j) {
            if (is_timed_out(timeout)) {
                ok = false;
                break;
            }
            Term* init_j = ts.instantiate_init(states[j], nullptr, "ki_init_" + std::to_string(j));
            Term* prev_step = simplify_chc_term(
                th, mk_conj(th, std::vector<Term*>{
                                    rename_state_vars(th, j_prev, ts.x, states[j - 1]),
                                    step_f[j - 1]}));
            Term* formula_a = simplify_chc_term(th, th.mk_or(init_j, prev_step));

            std::vector<Term*> b_parts;
            b_parts.reserve(k - j + 1);
            for (uint32_t m = j; m < k; ++m) b_parts.push_back(step_f[m]);
            b_parts.push_back(bad_k);
            Term* formula_b = simplify_chc_term(th, mk_conj(th, b_parts));

            Term* itp_j = compute_clean_interpolant(
                th, formula_a, formula_b, states[j], strength, timeout, sat_solver, 320,
                /*require_small_tree=*/false);
            if (!itp_j) {
                ok = false;
                break;
            }
            // Per-frame Pudlák DAG compression: shrink huge shared-DAG interpolants individually
            // before conjoining across frames!
            if (bounded_tree_size(itp_j, 8000) > 8000) {
                std::unordered_set<TermVariable*> sj_set(states[j].begin(), states[j].end());
                if (Term* comp = compress_via_atom_cover(
                        th, formula_a, formula_b, itp_j, sj_set, timeout, sat_solver, 56, 200)) {
                    itp_j = comp;
                }
            }
            Term* j_canon = rename_state_vars(th, itp_j, states[j], ts.x);
            if (!is_pure_over_vars(j_canon, ts.x_set)) {
                ok = false;
                break;
            }
            j_list.push_back(j_canon);
            j_prev = j_canon;

            if (j < k && dag_size(j_canon) <= 512) {
                std::vector<Term*> cand_parts;
                cand_parts.reserve(j_list.size() + 1);
                if (aux_inv != th.true_term()) cand_parts.push_back(aux_inv);
                for (Term* jc : j_list) cand_parts.push_back(jc);
                Term* cand = simplify_chc_term(th, mk_conj(th, cand_parts));
                if (check_ts_consecution(ts, cand, nullptr, nullptr, timeout, sat_solver)) {
                    ChcWorkerSolver bw(th, ts.worker_mode(), 0, timeout, sat_solver);
                    bw.assert_formula(cand);
                    bw.assert_formula(ts.instantiate_bad(ts.x, nullptr, "ki_early_b"));
                    if (bw.check_sat() == LBool::UNSAT) return cand;
                }
            }
        }
        if (!ok) continue;

        std::vector<Term*> all_parts;
        all_parts.reserve(j_list.size() + 2);
        if (aux_inv != th.true_term()) all_parts.push_back(aux_inv);
        for (Term* jc : j_list) all_parts.push_back(jc);
        Term* full = simplify_chc_term(th, mk_conj(th, all_parts));
        if (check_ts_1inductive(ts, full, timeout, sat_solver)) return full;

        all_parts.push_back(prop_p);
        Term* full_p = simplify_chc_term(th, mk_conj(th, all_parts));
        if (check_ts_1inductive(ts, full_p, timeout, sat_solver)) return full_p;
    }

    return nullptr;
}


// non-deterministic transitions, AND `use_simple_path`!).
Term* synthesize_mbp_pdr_kind_invariant(const LinearTS& ts,
                                        uint32_t k,
                                        Term* aux_inv,
                                        Term* prop_p,
                                        const TimeoutHandler* timeout,
                                        const std::string& sat_solver) {
    if (k == 0 || !prop_p || is_timed_out(timeout)) return nullptr;
    Theory& th = *ts.th;

    // 3a. Small pure-LRA exact backward QE preimage W_{k-1}
    if (!ts.prob->has_ints() && !ts.prob->has_bv() && k <= 4 && ts.x.size() <= 8) {
        Term* tr01 = ts.instantiate_trans(ts.x, ts.xp, nullptr, "qe_tr");
        if (dag_size(tr01) <= 128 && !term_contains_quantifier(tr01)) {
            std::vector<TermVariable*> elim_v;
            bool all_real = true;
            for (TermVariable* fv : tr01->free_vars()) {
                if (!ts.x_set.count(fv)) {
                    if (!fv->sort()->real_sort()->is_real_sort()) {
                        all_real = false;
                        break;
                    }
                    elim_v.push_back(fv);
                }
            }
            if (all_real && !elim_v.empty() && elim_v.size() <= 8) {
                Term* cur = prop_p;
                bool ok = true;
                for (uint32_t step = 1; step < k && !is_timed_out(timeout); ++step) {
                    Term* neg_next = th.mk_not(rename_state_vars(th, cur, ts.x, ts.xp));
                    Term* pre_bad_raw = simplify_chc_term(th, th.mk_and(tr01, neg_next));
                    bool changed = false;
                    Term* pre_bad = mbp::eliminate_lra_quantifiers(
                        th, th.exists(elim_v, pre_bad_raw), changed);
                    if (!pre_bad || term_contains_quantifier(pre_bad) ||
                        !is_pure_over_vars(pre_bad, ts.x_set) || dag_size(pre_bad) > 2048) {
                        ok = false;
                        break;
                    }
                    cur = simplify_chc_term(th, th.mk_and(prop_p, th.mk_not(pre_bad)));
                }
                if (ok) {
                    Term* cand = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{aux_inv, cur}));
                    if (check_ts_1inductive(ts, cand, timeout, sat_solver)) return cand;
                }
            }
        }
    }

    // 3b. Universal Bounded IC3 / MBP CTI Blocker (works for BV, LRA, LIA, Bool!)
    const uint32_t max_f = std::min<uint32_t>(k + 3, 18u);
    BoundedPdrStrengthener pdr(ts, aux_inv, timeout, sat_solver, max_f);
    std::vector<Term*> p_conjs;
    flatten_conjunction(prop_p, p_conjs);
    pdr.seed_frame_lemmas(max_f, p_conjs);
    PdrBurstResult pr = pdr.run_burst(max_f - 1, /*slice_ms=*/520, /*max_blocks=*/128,
                                      /*block_non_ind_frame=*/true);
    if (pr.outcome == PdrOutcome::Safe && pr.invariant) return pr.invariant;
    return nullptr;
}

} // namespace

// =========================================================================
// ChcKindSession (Resumable PD-KIND / k-Induction Session)
// =========================================================================

struct ChcKindSession::Impl {
    const ChcProblem& prob;
    KindConfig cfg;
    Theory& th;
    SessionTimeoutProxy timeout_proxy;

    bool initialized = false;
    bool inapplicable = false;
    std::string reject_reason;
    bool finished = false;
    KindResult terminal_res;

    ts_detail::LinearTS ts;
    Term* aux_inv = nullptr;
    Term* not_bad_qf = nullptr;
    Term* prop_p = nullptr;
    uint32_t aux_invariants_used = 0;

    std::unique_ptr<ChcWorkerSolver> bmc_w;
    std::unique_ptr<ChcWorkerSolver> ind_w;
    std::unique_ptr<ts_detail::BoundedPdrStrengthener> pdr;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> learned_cti_set;
    uint32_t total_cti_lemmas = 0;

    bool large_kind_ts = false;
    bool cti_allowed_at_k1 = false;

    std::vector<std::vector<TermVariable*>> bmc_states;
    std::vector<std::vector<TermVariable*>> ind_states;
    std::vector<Term*> init_sels;
    std::vector<std::vector<Term*>> bmc_trans_sels;

    uint32_t cur_k = 0;
    uint32_t unrolled_k = 0;
    bool base_checked_cur_k = false;
    uint32_t k_reached = 0;

    Impl(const ChcProblem& p, const KindConfig& c)
        : prob(p), cfg(c), th(*p.th) {}

    bool finalize_sat(ChcSolution sol, KindResult& res) {
        if (cfg.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_solution(prob, sol, err, &timeout_proxy, cfg.sat_solver)) {
                res.reason_unknown = "verification-failed: " + err;
                return false;
            }
        }
        res.status = LBool::SAT;
        res.solution = std::move(sol);
        res.reason_unknown.clear();
        res.k_reached = k_reached;
        res.aux_invariants_used = aux_invariants_used;
        finished = true;
        terminal_res = res;
        return true;
    }

    bool finalize_ts_inv(Term* inv, KindResult& res) {
        using namespace ts_detail;
        if (!inv || dag_size(inv) > 16384) return false;
        if (bounded_tree_size(inv, 24000) > 24000) {
            Term* comp = compress_via_atom_cover(th, inv, th.mk_not(inv), inv, ts.x_set,
                                                 &timeout_proxy, cfg.sat_solver, 48, 220);
            if (!comp) return false;
            inv = comp;
        }
        auto sol = ts.build_solution(inv, &timeout_proxy, cfg.sat_solver);
        if (!sol.has_value()) return false;
        return finalize_sat(std::move(*sol), res);
    }

    bool finalize_unsat(ChcCounterexample cex, KindResult& res) {
        if (cfg.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_counterexample(prob, cex, err, &timeout_proxy, cfg.sat_solver, &cex)) {
                res.reason_unknown = "cex-verification-failed: " + err;
                return false;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(cex);
        res.reason_unknown.clear();
        res.k_reached = k_reached;
        res.aux_invariants_used = aux_invariants_used;
        finished = true;
        terminal_res = res;
        return true;
    }

    void assert_learned_lemma(Term* lem) {
        using namespace ts_detail;
        if (!lem || lem == th.true_term() || !learned_cti_set.insert(lem).second) return;
        aux_inv = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{aux_inv, lem}));
        prop_p = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{prop_p, lem}));
        ++aux_invariants_used;
        ++total_cti_lemmas;
        for (const auto& st : bmc_states) {
            bmc_w->assert_formula(rename_state_vars(th, lem, ts.x, st));
        }
        for (const auto& st : ind_states) {
            ind_w->assert_formula(rename_state_vars(th, lem, ts.x, st));
        }
        if (pdr) pdr->seed_global_invariant(lem);
    }

    void advance_to(uint32_t target_k) {
        using namespace ts_detail;
        while (unrolled_k < target_k) {
            const uint32_t k = unrolled_k;
            auto bmc_next = ts.make_fresh_state("bmc_" + std::to_string(k + 1));
            std::vector<Term*> tsels;
            bmc_w->assert_formula(ts.instantiate_trans(
                bmc_states[k], bmc_next, &tsels, "bmc_tr_" + std::to_string(k)));
            if (aux_inv != th.true_term()) {
                bmc_w->assert_formula(rename_state_vars(th, aux_inv, ts.x, bmc_next));
            }
            bmc_trans_sels.push_back(std::move(tsels));
            bmc_states.push_back(std::move(bmc_next));

            if (k >= 1 && not_bad_qf != th.true_term()) {
                ind_w->assert_formula(rename_state_vars(th, not_bad_qf, ts.x, ind_states[k]));
            }
            auto ind_next = ts.make_fresh_state("ind_" + std::to_string(k + 1));
            ind_w->assert_formula(ts.instantiate_trans(
                ind_states[k], ind_next, nullptr, "ind_tr_" + std::to_string(k)));
            if (aux_inv != th.true_term()) {
                ind_w->assert_formula(rename_state_vars(th, aux_inv, ts.x, ind_next));
            }
            if (cfg.use_simple_path) {
                for (uint32_t j = 0; j <= k; ++j) {
                    ind_w->assert_formula(th.mk_not(mk_state_eq(th, ind_states[j], ind_next)));
                }
            }
            ind_states.push_back(std::move(ind_next));
            ++unrolled_k;
        }
    }

    KindResult run_slice(uint32_t max_k, const TimeoutHandler* timeout) {
        using namespace ts_detail;
        if (finished) return terminal_res;

        SessionTimeoutGuard guard(timeout_proxy, timeout);
        const TimeoutHandler* tmo = &timeout_proxy;
        cfg.max_k = max_k;

        KindResult res;
        res.k_reached = k_reached;
        res.aux_invariants_used = aux_invariants_used;

        if (is_timed_out(tmo)) {
            res.reason_unknown = "timeout";
            return res;
        }

        if (!initialized) {
            if (!LinearTS::build(prob, /*allow_bv=*/true, cfg.inline_chains, tmo, cfg.sat_solver, ts)) {
                inapplicable = true;
                reject_reason = ts.reject_reason.empty() ? "unsupported-chc" : ts.reject_reason;
                finished = true;
                terminal_res.status = LBool::UNKNOWN;
                terminal_res.reason_unknown = reject_reason;
                return terminal_res;
            }

            if (ts.trivial_sat) {
                (void)finalize_sat(std::move(ts.trivial_solution), res);
                return res;
            }
            if (ts.trivial_unsat) {
                (void)finalize_unsat(std::move(ts.trivial_cex), res);
                return res;
            }

            // 1. Discover Houdini-verified 1-inductive auxiliary invariants (Karr + Interval + Init)
            AuxInvResult aux;
            aux.conjunction = th.true_term();
            if (cfg.use_karr_invariants || cfg.use_interval_bounds) {
                aux = discover_aux_invariants(ts, cfg.use_karr_invariants, cfg.use_interval_bounds,
                                              tmo, cfg.sat_solver);
                aux_invariants_used = static_cast<uint32_t>(aux.invariants.size());
                res.aux_invariants_used = aux_invariants_used;
            } else if (ts.loc_enc == LocEncoding::IntLoc || ts.loc_enc == LocEncoding::RealLoc) {
                aux.conjunction = ts.loc_domain_formula(ts.x);
            }
            if (is_timed_out(tmo)) {
                res.reason_unknown = "timeout";
                return res;
            }
            aux_inv = aux.conjunction;

            // 2. Check k = 0 safety with Aux alone (`Aux(X) /\ Bad(X)` UNSAT)
            if (aux_inv != th.true_term()) {
                ChcWorkerSolver w0(th, ts.worker_mode(), 0, tmo, cfg.sat_solver);
                w0.assert_formula(aux_inv);
                w0.assert_formula(ts.instantiate_bad(ts.x, nullptr, "k0_bad"));
                if (w0.check_sat() == LBool::UNSAT) {
                    if (finalize_ts_inv(aux_inv, res)) return res;
                }
            }

            // 3. Incremental BMC solver + incremental k-inductive step solver
            not_bad_qf = simplify_chc_term(th, th.mk_not(ts.instantiate_bad_qf(ts.x)));
            prop_p = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{aux_inv, not_bad_qf}));

            bmc_w = std::make_unique<ChcWorkerSolver>(th, ts.worker_mode(), 0, tmo, cfg.sat_solver);
            ind_w = std::make_unique<ChcWorkerSolver>(th, ts.worker_mode(), 0, tmo, cfg.sat_solver);

            size_t total_tr_dag = 0;
            for (const TransEntry& te : ts.trans) total_tr_dag += dag_size(te.formula);
            large_kind_ts = (ts.x.size() > 48 || total_tr_dag > 1200);
            cti_allowed_at_k1 =
                cfg.use_cti_strengthening && (cfg.use_karr_invariants || cfg.use_interval_bounds) &&
                ts.x.size() <= 160;

            bmc_states.push_back(ts.make_fresh_state("bmc_0"));
            bmc_w->assert_formula(ts.instantiate_init(bmc_states[0], &init_sels, "bmc_init"));
            if (aux_inv != th.true_term()) {
                bmc_w->assert_formula(rename_state_vars(th, aux_inv, ts.x, bmc_states[0]));
            }

            ind_states.push_back(ts.make_fresh_state("ind_0"));
            if (prop_p != th.true_term()) {
                ind_w->assert_formula(rename_state_vars(th, prop_p, ts.x, ind_states[0]));
            }

            initialized = true;
        }

        if (inapplicable) {
            res.reason_unknown = reject_reason;
            return res;
        }

        int64_t pdr_ms_used = 0;
        const int64_t pdr_ms_cap = (tmo && tmo->has_timeout())
                                       ? std::max<int64_t>(160, (tmo->remaining_ms() * 32) / 100)
                                       : 1000;

        for (; cur_k <= cfg.max_k; ++cur_k) {
            const uint32_t k = cur_k;
            if (is_timed_out(tmo)) {
                res.k_reached = k_reached;
                res.aux_invariants_used = aux_invariants_used;
                res.reason_unknown = "timeout";
                return res;
            }
            advance_to(k);
            k_reached = std::max(k_reached, k);
            res.k_reached = k_reached;

            // 3a. Base check at depth k (skipped if already passed in a previous slice!)
            if (!base_checked_cur_k) {
                std::vector<Term*> bad_sels;
                Term* bad_k = ts.instantiate_bad(bmc_states[k], &bad_sels,
                                                 "bmc_bad_" + std::to_string(k));
                bmc_w->push(1);
                bmc_w->assert_formula(bad_k);
                LBool br = bmc_w->check_sat();
                if (br == LBool::SAT) {
                    size_t ii = pick_firing_index(th, *bmc_w, init_sels, ts.facts.size());
                    size_t bi = pick_firing_index(th, *bmc_w, bad_sels, ts.bads.size());
                    std::vector<size_t> tr_idxs;
                    tr_idxs.reserve(k);
                    for (uint32_t step = 0; step < k; ++step) {
                        tr_idxs.push_back(
                            pick_firing_index(th, *bmc_w, bmc_trans_sels[step], ts.trans.size()));
                    }
                    bmc_w->pop(1);
                    if (auto cex = ts.build_cex(ii, tr_idxs, bi, tmo, cfg.sat_solver)) {
                        if (finalize_unsat(std::move(*cex), res)) return res;
                    }
                    if (res.reason_unknown.empty()) res.reason_unknown = "cex-build-failed";
                    res.aux_invariants_used = aux_invariants_used;
                    return res;
                }
                bmc_w->pop(1);
                if (br != LBool::UNSAT) {
                    res.reason_unknown = is_timed_out(tmo) ? "timeout" : "bmc-solver-unknown";
                    res.aux_invariants_used = aux_invariants_used;
                    return res;
                }
                if (not_bad_qf != th.true_term()) {
                    bmc_w->assert_formula(rename_state_vars(th, not_bad_qf, ts.x, bmc_states[k]));
                }
                base_checked_cur_k = true;
            }

            // 3b. Inductive step check for k >= 1 (with true persistent PD-KIND frame strengthening!)
            if (k >= 1) {
                const bool pdr_schedule = (k == 1 || k == 2 || k == 4 || k == 8 || k == 16 || k == 32);
                const bool do_pdkind = cfg.use_cti_strengthening && !cfg.use_simple_path &&
                                       !ts.trans.empty() && pdr_ms_used < pdr_ms_cap &&
                                       pdr_schedule && (cti_allowed_at_k1 || k >= 4);

                for (uint32_t cti_it = 0; cti_it < 2; ++cti_it) {
                    if (is_timed_out(tmo)) {
                        res.reason_unknown = "timeout";
                        res.aux_invariants_used = aux_invariants_used;
                        return res;
                    }
                    Term* ind_bad_k = ts.instantiate_bad(
                        ind_states[k], nullptr,
                        "ind_bad_" + std::to_string(k) + "_" + std::to_string(cti_it));
                    ind_w->push(1);
                    ind_w->assert_formula(ind_bad_k);
                    LBool ir = ind_w->check_sat();
                    ind_w->pop(1);

                    if (ir == LBool::UNSAT) {
                        if (k == 1 && ts.bad_qf_exact && !cfg.use_simple_path) {
                            if (finalize_ts_inv(prop_p, res)) return res;
                        }

                        if (cfg.use_inductive_strengthening) {
                            Term* inv = nullptr;
                            if (!cfg.use_simple_path) {
                                inv = synthesize_functional_kind_invariant(
                                    ts, k, aux_inv, prop_p, tmo, cfg.sat_solver);
                            }
                            if (!inv && !ts.pure_bv && !cfg.use_simple_path) {
                                inv = synthesize_interpolated_kind_invariant(
                                    ts, k, aux_inv, prop_p, tmo, cfg.sat_solver);
                            }
                            if (!inv && cfg.use_mbp_synthesis) {
                                inv = synthesize_mbp_pdr_kind_invariant(
                                    ts, k, aux_inv, prop_p, tmo, cfg.sat_solver);
                            }
                            if (inv && finalize_ts_inv(inv, res)) return res;
                        }

                        res.reason_unknown = is_timed_out(tmo)
                                                 ? "timeout"
                                                 : "kind-invariant-synthesis-failed";
                        res.aux_invariants_used = aux_invariants_used;
                        return res;
                    }

                    if (ir == LBool::UNKNOWN) {
                        res.reason_unknown = is_timed_out(tmo) ? "timeout" : "ind-solver-unknown";
                        res.aux_invariants_used = aux_invariants_used;
                        return res;
                    }

                    // ir == LBool::SAT (CTI found!): run a bounded persistent PD-KIND burst once per k!
                    if (!do_pdkind || cti_it > 0 || pdr_ms_used >= pdr_ms_cap || is_timed_out(tmo)) {
                        break;
                    }

                    if (!pdr) {
                        pdr = std::make_unique<BoundedPdrStrengthener>(
                            ts, aux_inv, tmo, cfg.sat_solver, 16u);
                    }
                    int64_t want_ms = (k == 1) ? (ts.pure_bv ? 50 : 65)
                                      : (k == 2) ? (large_kind_ts ? 95 : 85)
                                      : (k == 4) ? 130
                                                 : 160;
                    int64_t burst_ms = std::min<int64_t>(pdr_ms_cap - pdr_ms_used, want_ms);
                    if (burst_ms < 20) break;

                    auto t0 = std::chrono::steady_clock::now();
                    uint32_t tdepth = std::min<uint32_t>(k + 2, 14u);
                    PdrBurstResult pr = pdr->run_burst(tdepth, burst_ms, /*max_blocks=*/40, false);
                    pdr_ms_used += std::chrono::duration_cast<std::chrono::milliseconds>(
                                       std::chrono::steady_clock::now() - t0)
                                       .count();

                    if (pr.outcome == PdrOutcome::Safe && pr.invariant) {
                        if (finalize_ts_inv(pr.invariant, res)) return res;
                    }
                    if (pr.outcome == PdrOutcome::Unsafe) {
                        k_reached = std::max<uint32_t>(
                            k_reached, static_cast<uint32_t>(pr.cex_trans_idxs.size()));
                        res.k_reached = k_reached;
                        if (auto cex = ts.build_cex(pr.cex_fact_idx, pr.cex_trans_idxs, pr.cex_bad_idx,
                                                    tmo, cfg.sat_solver)) {
                            if (finalize_unsat(std::move(*cex), res)) return res;
                        }
                    }
                    if (pr.promoted_1ind.empty()) break;
                    for (Term* lem : pr.promoted_1ind) assert_learned_lemma(lem);
                }
            }

            base_checked_cur_k = false;
        }

        res.k_reached = k_reached;
        res.aux_invariants_used = aux_invariants_used;
        res.reason_unknown = "max-k-reached";
        return res;
    }
};

ChcKindSession::ChcKindSession(const ChcProblem& prob, const KindConfig& cfg)
    : impl_(std::make_unique<Impl>(prob, cfg)) {}

ChcKindSession::~ChcKindSession() = default;

KindResult ChcKindSession::run(uint32_t max_k, const TimeoutHandler* timeout) {
    if (!impl_) return {};
    return impl_->run_slice(max_k, timeout);
}

// =========================================================================
// ChcKind::solve
// =========================================================================

KindResult ChcKind::solve(const ChcProblem& prob,
                          const KindConfig& cfg,
                          const TimeoutHandler* timeout) {
    ChcKindSession session(prob, cfg);
    return session.run(cfg.max_k, timeout);
}

} // namespace helix::chc
