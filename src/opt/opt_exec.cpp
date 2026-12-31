#include "opt/opt_context.hpp"
#include "opt/bv_box_parallel.hpp"
#include "opt/opt_preprocess.hpp"
#include "opt/opt_translator.hpp"
#include "opt/opt_worker.hpp"
#include "opt/sat_maxsat.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <fstream>
#include <unordered_set>

namespace helix::opt {

namespace {

void append_unique_terms(const std::vector<Term*>& src, std::vector<Term*>& dst) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(dst.begin(), dst.end());
    for (Term* t : src) {
        if (seen.insert(t).second) dst.push_back(t);
    }
}

} // namespace

void OptContext::build_eff_hard_assumps(const std::vector<Term*>& assumptions,
                                        std::vector<Term*>& eff_hard,
                                        std::vector<Term*>& eff_assumps) const {
    for (const auto& [tf, tl] : tracked_) {
        eff_hard.push_back(th_.mk_implies(tl, tf));
        eff_assumps.push_back(tl);
    }
    for (size_t i = 0; i < hard_.size(); ++i) {
        if (i < hard_is_tracked_.size() && hard_is_tracked_[i]) continue;
        eff_hard.push_back(hard_[i]);
    }
    for (Term* a : assumptions) eff_assumps.push_back(a);
}

bool OptContext::try_solve_direct_sat_fast_path(const std::vector<Term*>& assumptions,
                                                bool need_assumps,
                                                LBool& out_res) {
    if (!params_.enable_sat || params_.incremental || params_.priority == "pareto" ||
        params_.rlimit != 0) {
        return false;
    }
    if (objectives_.size() > 1) return false;

    std::vector<Term*> eff_hard;
    std::vector<Term*> eff_assumps;
    build_eff_hard_assumps(assumptions, eff_hard, eff_assumps);

    if (objectives_.empty()) {
        if (!is_pure_propositional_problem(eff_hard, {}) ||
            !is_pure_propositional_problem(eff_assumps, {})) {
            return false;
        }
        while (true) {
            ++stats_.solver_checks;
            auto fr = solve_sat_feasibility(th_, eff_hard, eff_assumps,
                                            params_.sat_solver, params_.sat_profile,
                                            params_.timeout_ms);
            if (fr.status == LBool::UNSAT) {
                append_unique_terms(fr.unsat_assumptions, unsat_core_);
                model_.available = false;
                out_res = LBool::UNSAT;
                return true;
            }
            if (fr.status == LBool::SAT) {
                model_ = std::move(fr.model);
                emit_model_hooks(model_);
                if (!callback_extra_hard_.empty()) {
                    bool fallback_to_smt = false;
                    std::vector<Term*> extra;
                    extra.swap(callback_extra_hard_);
                    for (Term* ef : extra) {
                        if (!is_pure_propositional_problem(std::span<Term* const>(&ef, 1), {})) {
                            fallback_to_smt = true;
                        } else {
                            eff_hard.push_back(ef);
                        }
                    }
                    if (fallback_to_smt) return false;
                    continue;
                }
                out_res = LBool::SAT;
                return true;
            }
            reason_unknown_ = fr.reason_unknown;
            model_.available = false;
            out_res = fr.status;
            return true;
        }
    }

    auto& obj = objectives_[0];
    std::vector<SoftConstraint> direct_softs;
    Rational pb_offset = Rational::zero();
    bool pb_negate = false;
    bool is_pb_sum = false;

    if (obj.kind == ObjKind::MaxSmt) {
        direct_softs = obj.softs;
    } else if (params_.elim_01 && !on_model_cb_) {
        std::vector<Term*> all_h = hard_;
        all_h.insert(all_h.end(), assumptions.begin(), assumptions.end());
        if (!try_extract_pb_sum(th_, obj.term, obj.kind == ObjKind::Maximize,
                                all_h, direct_softs, pb_offset, pb_negate)) {
            return false;
        }
        is_pb_sum = true;
    } else {
        return false;
    }

    if (!is_pure_propositional_problem(eff_hard, direct_softs) ||
        !is_pure_propositional_problem(eff_assumps, {})) {
        return false;
    }

    // Check feasibility under assumptions first so UNSAT yields exact unsat cores.
    if (need_assumps) {
        ++stats_.solver_checks;
        auto fr = solve_sat_feasibility(th_, eff_hard, eff_assumps,
                                        params_.sat_solver, params_.sat_profile,
                                        params_.timeout_ms);
        if (fr.status == LBool::UNSAT) {
            append_unique_terms(fr.unsat_assumptions, unsat_core_);
            model_.available = false;
            out_res = LBool::UNSAT;
            return true;
        }
        if (fr.status == LBool::UNKNOWN) {
            reason_unknown_ = fr.reason_unknown;
            model_.available = false;
            out_res = LBool::UNKNOWN;
            return true;
        }
    }

    std::vector<Term*> sat_hard = eff_hard;
    sat_hard.insert(sat_hard.end(), eff_assumps.begin(), eff_assumps.end());
    MaxSmtConfig sat_cfg;
    sat_cfg.maxlex_enable = params_.maxlex_enable;
    sat_cfg.enable_core_rotate = params_.enable_core_rotate;
    sat_cfg.lp_relaxation = params_.maxres_lp_relaxation;
    sat_cfg.lp_relaxation_rlimit = params_.lp_relaxation_rlimit;
    sat_cfg.elim_01 = params_.elim_01;
    sat_cfg.enable_sat = true;
    sat_cfg.enable_lns = params_.enable_lns;
    sat_cfg.lns_conflicts = params_.lns_conflicts;
    sat_cfg.enable_sls = params_.enable_sls;
    sat_cfg.incremental = params_.incremental;
    sat_cfg.sat_solver = params_.sat_solver;
    sat_cfg.sat_profile = params_.sat_profile;
    sat_cfg.timeout_ms = params_.timeout_ms;
    sat_cfg.rlimit = params_.rlimit;
    sat_cfg.random_seed = params_.random_seed;
    if (on_model_cb_ || params_.dump_models || !params_.solution_prefix.empty()) {
        sat_cfg.on_model = [this](const OptModelSnapshot& snap) {
            emit_model_hooks(snap);
        };
        sat_cfg.drain_extra_hard = [this]() {
            std::vector<Term*> out;
            out.swap(callback_extra_hard_);
            return out;
        };
    }

    ++stats_.solver_checks;
    bool fallback_to_smt = false;
    std::vector<Term*> extra_hard;
    auto mr = solve_sat_maxsmt(th_, sat_hard, direct_softs,
                               params_.maxsat_engine, sat_cfg,
                               fallback_to_smt, extra_hard);
    if (fallback_to_smt) return false;

    if (is_pb_sum) {
        if (pb_negate) {
            obj.lower = mr.upper.negate().add_rational(pb_offset);
            obj.upper = mr.lower.negate().add_rational(pb_offset);
        } else {
            obj.lower = mr.lower.add_rational(pb_offset);
            obj.upper = mr.upper.add_rational(pb_offset);
        }
    } else {
        obj.lower = mr.lower;
        obj.upper = mr.upper;
    }

    if (mr.status == LBool::UNSAT) {
        model_.available = false;
    } else {
        model_ = snapshot_from_maxsmt_res(mr);
        if (mr.status == LBool::UNKNOWN) reason_unknown_ = mr.reason_unknown;
        if (params_.priority == "box") {
            box_models_.assign(1, model_);
            box_statuses_.assign(1, mr.status);
            box_active_ = false; // Match Z3: 1-obj box does not enter cross-check iteration.
            box_index_ = 0;
            box_assumps_ = assumptions;
        }
    }
    out_res = mr.status;
    return true;
}

bool OptContext::try_solve_bv_box_bit_level(WorkerState* ws,
                                            const std::vector<Term*>& assumptions,
                                            int64_t timeout_ms,
                                            std::vector<bool>* pre_solved,
                                            LBool& overall) {
    if (params_.bv_box_engine != "bit_level" || params_.priority != "box" ||
        on_model_cb_ || params_.rlimit != 0 || objectives_.empty()) {
        return false;
    }
    const bool direct = (ws == nullptr);
    if (direct && (!assumptions.empty() || !tracked_.empty())) return false;

    std::vector<BoxObjectiveSpec> bv_specs;
    std::vector<size_t> bv_to_obj;
    bv_specs.reserve(objectives_.size());
    bv_to_obj.reserve(objectives_.size());
    for (size_t i = 0; i < objectives_.size(); ++i) {
        const auto& obj = objectives_[i];
        if (obj.kind == ObjKind::MaxSmt || !obj.term ||
            !obj.term->sort()->real_sort()->is_bitvec_sort()) {
            if (direct) return false;
            continue;
        }
        Term* ot = direct ? obj.term : ws->tr.translate_term(obj.term);
        bv_specs.push_back({ot, obj.kind == ObjKind::Maximize, false, std::nullopt});
        bv_to_obj.push_back(i);
    }
    if (bv_specs.empty()) return false;

    Theory& target_th = direct ? th_ : ws->solver->theory();
    std::vector<Term*> base_asserts = direct ? hard_ : ws->solver->get_assertions();
    if (!is_pure_qfbv_box_problem(base_asserts, bv_specs)) return false;

    BvBoxParallelConfig bv_cfg;
    bv_cfg.threads = params_.bv_box_threads;
    bv_cfg.chunk_bits = params_.bv_box_chunk_bits;
    bv_cfg.timeout_ms = timeout_ms;
    bv_cfg.sat_profile = params_.sat_profile;

    bool fallback = false;
    uint64_t sat_calls = 0;
    auto br = optimize_box_bv_parallel(target_th, base_asserts, bv_specs, bv_cfg, fallback, &sat_calls);
    if (fallback) return false;

    stats_.solver_checks += std::max<uint64_t>(1, sat_calls);
    if (direct) {
        box_models_.assign(objectives_.size(), OptModelSnapshot{});
        box_statuses_.assign(objectives_.size(), LBool::UNKNOWN);
    }
    for (size_t k = 0; k < bv_to_obj.size(); ++k) {
        const size_t oi = bv_to_obj[k];
        objectives_[oi].lower = br.results[k].lower;
        objectives_[oi].upper = br.results[k].upper;
        box_statuses_[oi] = br.results[k].status;
        if (direct) {
            box_models_[oi] = std::move(br.results[k].model);
        } else if (br.results[k].model.available) {
            box_models_[oi] = translate_model_snapshot(*ws->solver, br.results[k].model);
        }
        if (pre_solved) (*pre_solved)[oi] = true;
    }

    if (br.overall == LBool::UNSAT) {
        if (direct) model_.available = false;
        overall = LBool::UNSAT;
        return true;
    }
    if (br.overall == LBool::UNKNOWN) {
        overall = LBool::UNKNOWN;
        reason_unknown_ = br.reason_unknown;
    } else if (direct) {
        overall = LBool::SAT;
    }

    if (direct && !box_models_.empty()) {
        if (box_models_[0].available) {
            model_ = box_models_[0];
        } else {
            for (const auto& bm : box_models_) {
                if (bm.available) { model_ = bm; break; }
            }
        }
        box_active_ = (overall == LBool::SAT && objectives_.size() > 1);
        box_index_ = box_active_ ? 1 : 0;
        box_assumps_ = assumptions;
        if (model_.available) emit_model_hooks(model_);
    }
    return true;
}

LBool OptContext::optimize(const std::vector<Term*>& assumptions) {
    LBool r = optimize_impl(assumptions);
    if (params_.validate) {
        validate_result(r, assumptions);
    }
    return r;
}

LBool OptContext::optimize_impl(const std::vector<Term*>& assumptions) {
    auto t0 = std::chrono::steady_clock::now();
    auto finish = [&](LBool st) {
        last_result_ = st;
        stats_.last_time_sec = std::chrono::duration<double>(
            std::chrono::steady_clock::now() - t0).count();
        return st;
    };

    ++stats_.check_calls;
    unsat_core_.clear();
    reason_unknown_.clear();
    callback_extra_hard_.clear();

    if (params_.dump_benchmarks) {
        std::string fname = "opt_benchmark_" + std::to_string(bench_dump_counter_++) + ".smt2";
        std::ofstream ofs(fname);
        if (ofs) ofs << to_string();
    }

    // Box cross-check iteration: yield box_models_[1..n-1] and then UNSAT.
    const bool reusing_box = (params_.priority == "box" &&
                              box_active_ &&
                              box_assumps_ == assumptions &&
                              !objectives_.empty());
    if (reusing_box) {
        if (box_index_ < box_models_.size()) {
            model_ = box_models_[box_index_];
            LBool st = (box_index_ < box_statuses_.size()) ? box_statuses_[box_index_] : LBool::SAT;
            if (!model_.available && st == LBool::SAT) st = LBool::UNKNOWN;
            ++box_index_;
            return finish(st);
        }
        box_active_ = false;
        box_index_ = 0;
        model_.available = false;
        return finish(LBool::UNSAT);
    }
    reset_box();

    // Reset Pareto state whenever priority leaves pareto or per-call assumptions change.
    if (pareto_active_ && (params_.priority != "pareto" || pareto_assumps_ != assumptions)) {
        reset_pareto();
    }
    // Single-objective Pareto (matching Z3): call 1 solves via lex, call 2 returns UNSAT.
    if (params_.priority == "pareto" && objectives_.size() == 1 && pareto1_done_) {
        pareto1_done_ = false;
        pareto_active_ = false;
        pareto_assumps_.clear();
        reset_objective_bounds();
        model_.available = false;
        return finish(LBool::UNSAT);
    }

    reset_objective_bounds();

    const bool need_assumps = !assumptions.empty() || !tracked_.empty();

    // Fast path 1: pre-worker direct external SAT for pure propositional 0-obj / 1-obj MaxSAT.
    LBool fast_res = LBool::UNKNOWN;
    if (try_solve_direct_sat_fast_path(assumptions, need_assumps, fast_res)) {
        return finish(fast_res);
    }

    // Fast path 2: explicit pre-worker bit-level QF_BV boxed engine (`:opt.bv_box_engine bit_level`).
    if (try_solve_bv_box_bit_level(nullptr, assumptions, params_.timeout_ms, nullptr, fast_res)) {
        return finish(fast_res);
    }

    refresh_hard_feature_cache();
    bool has_maxsmt = false;
    bool any_lin = false;
    const bool any_quant_hard = params_.elim_quantifiers && hard_cache_.has_quant;
    bool assumps_linear = hard_cache_.all_linear;
    if (assumps_linear) {
        for (Term* a : assumptions) {
            if (!is_pure_linear_term(a)) { assumps_linear = false; break; }
        }
    }
    for (const auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            has_maxsmt = true;
        } else if (params_.priority != "pareto" || objectives_.size() == 1) {
            const bool obj_lin = assumps_linear && obj.term &&
                                 obj.term->sort()->real_sort()->is_numeric_sort() &&
                                 is_pure_linear_term(obj.term);
            if (obj_lin || any_quant_hard) any_lin = true;
        }
    }

    WorkerState& ws = ensure_worker(any_lin, has_maxsmt, assumptions);
    const bool reusing_pareto = (params_.priority == "pareto" &&
                                 objectives_.size() > 1 &&
                                 pareto_active_ &&
                                 ws.pareto_blocks_active &&
                                 ws.pareto_epoch == pareto_epoch_ &&
                                 ws.pareto_assumps == assumptions);
    if (!reusing_pareto) {
        unwind_worker_pareto();
    }

    // Unified base satisfiability check on the worker solver (when not continuing Pareto).
    if (!reusing_pareto) {
        model_.available = false;
        std::vector<Term*> all_a;
        all_a.reserve(tracked_.size() + assumptions.size());
        for (const auto& [_, tl] : tracked_) all_a.push_back(ws.tr.translate_term(tl));
        for (Term* a : assumptions) all_a.push_back(ws.tr.translate_term(a));
        ++stats_.solver_checks;
        LBool r0 = all_a.empty() ? ws.solver->check_sat() : ws.solver->check_sat_assuming(all_a);
        if (r0 == LBool::UNSAT) {
            capture_worker_unsat_core(ws, assumptions, need_assumps);
            return finish(LBool::UNSAT);
        }
        if (r0 == LBool::UNKNOWN) {
            reason_unknown_ = reason_str(ws.solver->reason_unknown());
            return finish(LBool::UNKNOWN);
        }
        if (objectives_.empty()) {
            std::vector<std::pair<FunctionSymbol*, Term*>> wc;
            std::string wm;
            std::vector<ModelBuilder::FuncInterpData> wfis;
            std::vector<std::pair<Sort*, std::vector<Term*>>> wunivs;
            std::vector<ModelBuilder::DivZeroEntry> wdz;
            std::vector<ModelBuilder::FpPartialEntry> wfp;
            std::vector<FunctionSymbol*> wunmat;
            capture_solver_model(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp, wunmat);
            copy_model_from(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp, wunmat);
            emit_model_hooks(model_);
            if (!callback_extra_hard_.empty()) {
                WorkerState::ScopedTempPop tmp_sc(ws);
                while (!callback_extra_hard_.empty()) {
                    (void)ws.tr.clone_declarations();
                    std::vector<Term*> extra;
                    extra.swap(callback_extra_hard_);
                    for (Term* ef : extra) {
                        ws.solver->assert_term(apply_lra_qe_if_needed(
                            ws.solver->theory(), ws.tr.translate_term(ef), ws.elim_quantifiers));
                    }
                    ++stats_.solver_checks;
                    LBool rn = all_a.empty() ? ws.solver->check_sat() : ws.solver->check_sat_assuming(all_a);
                    if (rn == LBool::UNSAT) {
                        capture_worker_unsat_core(ws, assumptions, need_assumps);
                        model_.available = false;
                        return finish(LBool::UNSAT);
                    }
                    if (rn == LBool::UNKNOWN) {
                        reason_unknown_ = reason_str(ws.solver->reason_unknown());
                        model_.available = false;
                        return finish(LBool::UNKNOWN);
                    }
                    capture_solver_model(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp, wunmat);
                    copy_model_from(*ws.solver, wc, wm, wfis, wunivs, wdz, wfp, wunmat);
                    emit_model_hooks(model_);
                }
            }
            return finish(LBool::SAT);
        }
    }

    LBool res = LBool::UNKNOWN;
    if (params_.priority == "box") {
        res = execute_box(ws, assumptions);
    } else if (params_.priority == "pareto") {
        if (objectives_.size() == 1) {
            res = execute_lex(ws, assumptions);
            if (res == LBool::SAT) {
                pareto_active_ = true;
                pareto1_done_ = true;
                pareto_assumps_ = assumptions;
            }
        } else {
            res = execute_pareto(ws, assumptions);
        }
    } else {
        res = execute_lex(ws, assumptions);
    }
    return finish(res);
}

LBool OptContext::solve_lex_maxsmt_after_unbounded(
    WorkerState& ws,
    size_t obj_idx,
    const std::vector<SoftConstraint>& wsofts,
    const std::vector<std::pair<Term*, bool>>& w_unb_objs,
    bool is_last,
    bool& have_any_model) {
    HelixSolver& w = *ws.solver;
    auto& obj = objectives_[obj_idx];
    if (wsofts.empty()) {
        obj.lower = OptValue::zero();
        obj.upper = OptValue::zero();
        return LBool::SAT;
    }
    BigInt denom_lcm = BigInt::one();
    for (const auto& sw : wsofts) {
        denom_lcm = BigInt::lcm(denom_lcm, sw.weight.denominator());
    }
    BigInt total = BigInt::zero();
    for (const auto& sw : wsofts) {
        total += sw.weight.mul(Rational::value_of(denom_lcm)).numerator();
    }
    OptSmtConfig probe_cfg;
    probe_cfg.bisect_rounds = params_.bisect_rounds;
    probe_cfg.engine = params_.optsmt_engine;
    Term* cost_term = build_soft_cost_term(w.theory(), wsofts);
    Sort* cs = cost_term->sort();
    Sort* cs2[2] = {cs, cs};

    OptSmtResult best_witness;
    auto reaches_inf = [&](const BigInt& cap) -> LBool {
        w.push(1);
        Rational cap_r = Rational::value_of(cap, denom_lcm);
        w.assert_term(w.theory().term(w.theory().get_function(smtlib::LEQ, cs2),
                                      cost_term, w.theory().constant(cap_r, cs)));
        OptSmtResult pr;
        bool is_unb = false;
        if (w_unb_objs.size() == 1) {
            Term* u0 = w_unb_objs[0].first;
            bool u0_pos = w_unb_objs[0].second;
            bool pure_lin_u = is_pure_linear_problem(w.get_assertions(), u0);
            pr = optimize_objective(w, u0, u0_pos, probe_cfg, false, pure_lin_u);
            is_unb = (pr.status == LBool::SAT) &&
                     (u0_pos ? pr.upper.is_pos_inf() : pr.lower.is_neg_inf());
        } else {
            Theory& wth = w.theory();
            bool any_real = false;
            for (const auto& [ut, _] : w_unb_objs) {
                if (ut->sort()->real_sort()->is_real_sort()) { any_real = true; break; }
            }
            Sort* t_sort = any_real ? wth.real_sort() : wth.int_sort();
            static std::atomic<uint64_t> soft_unb_t_ctr{0};
            Term* t_var = wth.term(wth.get_or_create_fresh_aux_fun(
                "@opt_unb_soft_t_" + std::to_string(soft_unb_t_ctr.fetch_add(1, std::memory_order_relaxed)),
                {}, t_sort));
            Sort* ts2[2] = {t_sort, t_sort};
            Sort* i1[1] = {wth.int_sort()};
            for (const auto& [ut, upos] : w_unb_objs) {
                Term* u_signed = ut;
                if (!upos) {
                    Sort* u1[1] = {ut->sort()};
                    u_signed = wth.term(wth.get_function(smtlib::MINUS, u1), ut);
                }
                if (!u_signed->sort()->real_sort()->equals_sort(t_sort)) {
                    u_signed = wth.term(wth.get_function(smtlib::TO_REAL, i1), u_signed);
                }
                w.assert_term(wth.term(wth.get_function(smtlib::LEQ, ts2), t_var, u_signed));
            }
            bool pure_lin_t = is_pure_linear_problem(w.get_assertions(), t_var);
            pr = optimize_objective(w, t_var, true, probe_cfg, false, pure_lin_t);
            is_unb = (pr.status == LBool::SAT) && pr.upper.is_pos_inf();
        }
        w.pop(1);
        if (pr.status == LBool::UNKNOWN) return LBool::UNKNOWN;
        if (is_unb) {
            best_witness = std::move(pr);
            return LBool::SAT;
        }
        return LBool::UNSAT;
    };

    BigInt lo = BigInt::zero();
    BigInt hi = total;
    LBool r0 = reaches_inf(BigInt::zero());
    if (r0 == LBool::SAT) {
        hi = BigInt::zero();
    } else if (r0 == LBool::UNKNOWN) {
        reason_unknown_ = "lex_after_unbounded maxsmt probe unknown";
        return LBool::UNKNOWN;
    } else {
        while (lo + BigInt::one() < hi) {
            BigInt mid = (lo + hi) / BigInt(2);
            LBool rm = reaches_inf(mid);
            if (rm == LBool::SAT) hi = mid;
            else if (rm == LBool::UNSAT) lo = mid;
            else {
                reason_unknown_ = "lex_after_unbounded maxsmt probe unknown";
                return LBool::UNKNOWN;
            }
        }
        if (!best_witness.have_model) reaches_inf(hi);
    }

    Rational opt_r = Rational::value_of(hi, denom_lcm);
    obj.lower = OptValue::from_rational(opt_r);
    obj.upper = OptValue::from_rational(opt_r);
    if (best_witness.have_model) {
        copy_model_from(w, best_witness.const_model, best_witness.model_string,
                        best_witness.func_interps, best_witness.sort_universes,
                        best_witness.div_zero_interps, best_witness.fp_partial_interps,
                        best_witness.unmaterialized_strings);
        have_any_model = true;
    }
    if (!is_last) {
        w.assert_term(w.theory().term(w.theory().get_function(smtlib::LEQ, cs2),
                                      cost_term, w.theory().constant(opt_r, cs)));
    }
    return LBool::SAT;
}

LBool OptContext::execute_lex(WorkerState& ws, const std::vector<Term*>& assumptions) {
    HelixSolver& w = *ws.solver;
    OptSmtConfig cfg = make_optsmt_cfg(ws, true);
    MaxSmtConfig ms_cfg = make_maxsmt_cfg(ws, true);

    bool all_maxsmt = !objectives_.empty();
    for (const auto& o : objectives_) {
        if (o.kind != ObjKind::MaxSmt) { all_maxsmt = false; break; }
    }
    if (all_maxsmt && params_.maxsat_engine == "maxres" && !on_model_cb_ && !params_.incremental) {
        ms_cfg.preserve_clauses = true;
    }

    LBool overall = LBool::SAT;
    constexpr uint32_t kMaxLexRestarts = 64;
    for (uint32_t lex_round = 0; lex_round < kMaxLexRestarts; ++lex_round) {
        overall = LBool::SAT;
        bool need_restart = false;
        {
            WorkerState::ScopedTempPop sc(ws);
            for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
            for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));

            bool have_any_model = false;
            std::vector<std::pair<Term*, bool>> w_unb_objs;

            auto leave_unrestricted_from = [&](size_t start_idx) {
                for (size_t k = start_idx; k < objectives_.size(); ++k) {
                    auto& ko = objectives_[k];
                    if (ko.kind == ObjKind::MaxSmt) {
                        Rational tot = Rational::zero();
                        for (const auto& sc_it : ko.softs) tot = tot.add(sc_it.weight);
                        ko.lower = OptValue::zero();
                        ko.upper = OptValue::from_rational(tot);
                    } else if (ko.term && ko.term->sort()->real_sort()->is_bitvec_sort()) {
                        uint32_t bw = ko.term->sort()->real_sort()->bitvec_width();
                        ko.lower = OptValue::zero();
                        ko.upper = OptValue::from_rational(Rational::value_of(BigInt::pow2(bw) - BigInt::one()));
                    } else {
                        ko.lower = OptValue::neg_inf();
                        ko.upper = OptValue::pos_inf();
                    }
                }
            };

            auto apply_optsmt_res = [&](Objective& obj, const OptSmtResult& or_res) -> bool {
                obj.lower = or_res.lower;
                obj.upper = or_res.upper;
                if (or_res.status == LBool::UNSAT) {
                    overall = LBool::UNSAT;
                    return false;
                }
                if (or_res.have_model && (or_res.status == LBool::SAT || !have_any_model)) {
                    copy_model_from(w, or_res.const_model, or_res.model_string,
                                    or_res.func_interps, or_res.sort_universes,
                                    or_res.div_zero_interps, or_res.fp_partial_interps,
                                    or_res.unmaterialized_strings);
                    have_any_model = true;
                }
                if (or_res.status == LBool::UNKNOWN) {
                    overall = LBool::UNKNOWN;
                    reason_unknown_ = or_res.reason_unknown;
                    return false;
                }
                return true;
            };

            for (size_t i = 0; i < objectives_.size(); ++i) {
                auto& obj = objectives_[i];
                const bool is_last = (i + 1 == objectives_.size());
                const size_t hard_before = hard_.size();
                ++stats_.solver_checks;

                if (!w_unb_objs.empty() && !params_.lex_after_unbounded) {
                    leave_unrestricted_from(i);
                    break;
                }

                if (obj.kind == ObjKind::MaxSmt) {
                    std::vector<SoftConstraint> wsofts;
                    wsofts.reserve(obj.softs.size());
                    for (const auto& sc_item : obj.softs) {
                        wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
                    }
                    if (!w_unb_objs.empty() && params_.lex_after_unbounded) {
                        LBool ms_r = solve_lex_maxsmt_after_unbounded(
                            ws, i, wsofts, w_unb_objs, is_last, have_any_model);
                        if (ms_r != LBool::SAT) { overall = ms_r; break; }
                        continue;
                    }
                    auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, !is_last, nullptr, ms_cfg);
                    if (i > 0 && hard_.size() > hard_before) { need_restart = true; break; }
                    obj.lower = mr.lower;
                    obj.upper = mr.upper;
                    if (mr.status == LBool::UNSAT) { overall = LBool::UNSAT; break; }
                    if (mr.status == LBool::SAT || !mr.const_model.empty()) {
                        copy_model_from(w, mr.const_model, mr.model_string,
                                        mr.func_interps, mr.sort_universes,
                                        mr.div_zero_interps, mr.fp_partial_interps,
                                        mr.unmaterialized_strings);
                        have_any_model = true;
                    }
                    if (mr.status == LBool::UNKNOWN) {
                        overall = LBool::UNKNOWN;
                        reason_unknown_ = mr.reason_unknown;
                        break;
                    }
                    continue;
                }

                Term* wobj = ws.tr.translate_term(obj.term);
                const bool is_max = (obj.kind == ObjKind::Maximize);

                if (!w_unb_objs.empty() && params_.lex_after_unbounded) {
                    auto or_res = optimize_lex_after_unbounded(w, w_unb_objs, wobj, is_max, cfg, !is_last);
                    if (!apply_optsmt_res(obj, or_res)) break;
                    if (!is_last && obj.lower != obj.upper) {
                        leave_unrestricted_from(i + 1);
                        break;
                    }
                    if (!is_last && !obj.lower.is_finite()) {
                        w_unb_objs.emplace_back(wobj, obj.upper.is_pos_inf());
                    }
                    continue;
                }

                if (params_.elim_01 && !params_.incremental && !on_model_cb_) {
                    OptSmtResult e01_res;
                    if (try_solve_elim01_objective(w, wobj, is_max, params_.maxsat_engine,
                                                   ms_cfg, !is_last, e01_res)) {
                        if (!apply_optsmt_res(obj, e01_res)) break;
                        continue;
                    }
                }

                bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj);
                auto or_res = optimize_objective(w, wobj, is_max, cfg, !is_last, pure_lin);
                if (i > 0 && hard_.size() > hard_before) { need_restart = true; break; }
                if (!apply_optsmt_res(obj, or_res)) break;

                if (w_unb_objs.empty() &&
                    ((is_max && obj.upper.is_pos_inf()) || (!is_max && obj.lower.is_neg_inf()))) {
                    w_unb_objs.emplace_back(wobj, is_max);
                }
            }
        }
        callback_extra_hard_.clear();
        if (ws.synced_hard_count < hard_.size()) {
            ws.sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
        }
        if (!need_restart) break;
        model_.available = false;
    }
    return overall;
}

LBool OptContext::execute_box(WorkerState& ws, const std::vector<Term*>& assumptions) {
    HelixSolver& w = *ws.solver;
    WorkerState::ScopedTempPop base_sc(ws);
    for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
    for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));

    OptSmtConfig cfg = make_optsmt_cfg(ws, true);
    MaxSmtConfig ms_cfg = make_maxsmt_cfg(ws, true);
    const auto box_start = std::chrono::steady_clock::now();
    struct ScopedBoxTimeoutRestore {
        HelixSolver& s;
        int64_t orig_ms = 0;
        bool active = false;
        ScopedBoxTimeoutRestore(HelixSolver& solver, int64_t orig) : s(solver), orig_ms(orig) {}
        ~ScopedBoxTimeoutRestore() {
            if (active) s.set_option(":timeout", orig_ms);
        }
    } box_tmo_restore(w, params_.timeout_ms);
    auto clamp_box_budget = [&]() -> bool {
        if (params_.timeout_ms <= 0) return true;
        int64_t elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - box_start).count();
        int64_t rem = params_.timeout_ms - elapsed;
        if (rem <= 0) return false;
        cfg.timeout_ms = rem;
        ms_cfg.timeout_ms = rem;
        w.set_option(":timeout", rem);
        box_tmo_restore.active = true;
        return true;
    };

    const size_t n_obj = objectives_.size();
    box_models_.assign(n_obj, OptModelSnapshot{});
    box_statuses_.assign(n_obj, LBool::UNKNOWN);
    box_active_ = false;
    box_index_ = 0;
    box_assumps_ = assumptions;
    LBool overall = LBool::SAT;

    auto finalize_box_state = [&]() {
        if (overall != LBool::UNSAT && !box_models_.empty()) {
            if (box_models_[0].available) {
                model_ = box_models_[0];
            } else {
                for (const auto& bm : box_models_) {
                    if (bm.available) { model_ = bm; break; }
                }
            }
            box_active_ = (overall == LBool::SAT && n_obj > 1);
            box_index_ = box_active_ ? 1 : 0;
        }
    };

    auto record_box_optsmt = [&](size_t i, const OptSmtResult& r) -> bool {
        objectives_[i].lower = r.lower;
        objectives_[i].upper = r.upper;
        box_statuses_[i] = r.status;
        if (r.status == LBool::UNSAT) return false;
        if (r.have_model) {
            box_models_[i] = translate_model_from(w, r.const_model, r.model_string,
                                                  r.func_interps, r.sort_universes,
                                                  r.div_zero_interps, r.fp_partial_interps,
                                                  r.unmaterialized_strings);
        }
        if (r.status == LBool::UNKNOWN) {
            overall = LBool::UNKNOWN;
            reason_unknown_ = r.reason_unknown;
        }
        return true;
    };

    auto solve_box_maxsmt_obj = [&](size_t i) -> bool {
        auto& obj = objectives_[i];
        std::vector<SoftConstraint> wsofts;
        wsofts.reserve(obj.softs.size());
        for (const auto& sc_item : obj.softs) {
            wsofts.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
        }
        auto mr = solve_maxsmt(w, wsofts, params_.maxsat_engine, false, nullptr, ms_cfg);
        obj.lower = mr.lower;
        obj.upper = mr.upper;
        box_statuses_[i] = mr.status;
        if (mr.status == LBool::UNSAT) return false;
        if (!mr.const_model.empty() || !mr.model_string.empty()) {
            box_models_[i] = translate_model_from(w, mr.const_model, mr.model_string,
                                                  mr.func_interps, mr.sort_universes,
                                                  mr.div_zero_interps, mr.fp_partial_interps,
                                                  mr.unmaterialized_strings);
        }
        if (mr.status == LBool::UNKNOWN) {
            overall = LBool::UNKNOWN;
            reason_unknown_ = mr.reason_unknown;
        }
        return true;
    };

    // Unified bit-level pure QF_BV boxed engine inside execute_box (handles tracked
    // assertions, per-call assumptions, and mixed BV + MaxSMT box problems).
    std::vector<bool> pre_solved(n_obj, false);
    if (params_.bv_box_engine == "bit_level" && !on_model_cb_ && params_.rlimit == 0) {
        if (!clamp_box_budget()) {
            overall = LBool::UNKNOWN;
            reason_unknown_ = "timeout";
            finalize_box_state();
            return overall;
        }
        if (try_solve_bv_box_bit_level(&ws, assumptions, cfg.timeout_ms, &pre_solved, overall)) {
            if (overall == LBool::UNSAT) return LBool::UNSAT;
            bool all_done = true;
            for (size_t i = 0; i < n_obj; ++i) {
                if (!pre_solved[i]) { all_done = false; break; }
            }
            if (all_done) {
                finalize_box_state();
                return overall;
            }
        }
    }

    // Symba cooperative solving for >=2 non-MaxSMT objectives on the shared worker.
    if (params_.optsmt_engine == "symba" && !on_model_cb_) {
        std::vector<BoxObjectiveSpec> specs;
        std::vector<size_t> spec_to_obj;
        auto base_asserts = w.get_assertions();
        for (size_t i = 0; i < n_obj; ++i) {
            if (pre_solved[i]) continue;
            const auto& obj = objectives_[i];
            if (obj.kind == ObjKind::MaxSmt) continue;
            Term* wobj = ws.tr.translate_term(obj.term);
            bool pure_lin = is_pure_linear_problem(base_asserts, wobj);
            specs.push_back({wobj, obj.kind == ObjKind::Maximize, pure_lin, std::nullopt});
            spec_to_obj.push_back(i);
        }
        if (specs.size() >= 2) {
            if (!clamp_box_budget()) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = "timeout";
                finalize_box_state();
                return overall;
            }
            ++stats_.solver_checks;
            auto sr = optimize_box_symba(w, specs, cfg);
            OptModelSnapshot fallback_snap;
            if (sr.have_model) {
                fallback_snap = translate_model_from(w, sr.const_model, sr.model_string,
                                                     sr.func_interps, sr.sort_universes,
                                                     sr.div_zero_interps, sr.fp_partial_interps,
                                                     sr.unmaterialized_strings);
            }
            for (size_t k = 0; k < spec_to_obj.size(); ++k) {
                size_t oi = spec_to_obj[k];
                auto& obj = objectives_[oi];
                obj.lower = sr.results[k].lower;
                obj.upper = sr.results[k].upper;
                box_statuses_[oi] = sr.results[k].status;
                if (sr.results[k].model.available) {
                    box_models_[oi] = translate_model_snapshot(w, sr.results[k].model);
                } else if (fallback_snap.available) {
                    box_models_[oi] = fallback_snap;
                }
            }
            if (sr.overall == LBool::UNSAT) return LBool::UNSAT;
            if (sr.overall == LBool::UNKNOWN) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = sr.reason_unknown;
            }
            for (size_t i = 0; i < n_obj; ++i) {
                if (objectives_[i].kind != ObjKind::MaxSmt) continue;
                if (!clamp_box_budget()) {
                    overall = LBool::UNKNOWN;
                    reason_unknown_ = "timeout";
                    break;
                }
                const size_t hard_before = hard_.size();
                {
                    WorkerState::ScopedTempPop obj_sc(ws);
                    ++stats_.solver_checks;
                    if (!solve_box_maxsmt_obj(i)) return LBool::UNSAT;
                }
                for (size_t hi = hard_before; hi < hard_.size(); ++hi) {
                    ws.tr.clone_declarations();
                    w.assert_term(apply_lra_qe_if_needed(w.theory(), ws.tr.translate_term(hard_[hi]), ws.elim_quantifiers));
                }
            }
            finalize_box_state();
            return overall;
        }
    }

    const LBool pre_overall = overall;
    const std::string pre_reason = reason_unknown_;
    constexpr uint32_t kMaxBoxRestarts = 64;
    bool exhausted_restarts = true;
    for (uint32_t box_round = 0; box_round < kMaxBoxRestarts; ++box_round) {
        overall = pre_overall;
        reason_unknown_ = pre_reason;
        bool need_restart = false;
        for (size_t i = 0; i < n_obj; ++i) {
            if (pre_solved[i]) continue;
            if (!clamp_box_budget()) {
                overall = LBool::UNKNOWN;
                reason_unknown_ = "timeout";
                break;
            }
            auto& obj = objectives_[i];
            const size_t hard_before = hard_.size();
            {
                WorkerState::ScopedTempPop obj_sc(ws);
                ++stats_.solver_checks;

                if (obj.kind == ObjKind::MaxSmt) {
                    if (!solve_box_maxsmt_obj(i)) return LBool::UNSAT;
                } else {
                    Term* wobj = ws.tr.translate_term(obj.term);
                    const bool is_max = (obj.kind == ObjKind::Maximize);
                    OptSmtResult or_res;
                    bool solved_via_rewrite = false;
                    if (params_.elim_01 && !params_.incremental && !on_model_cb_) {
                        solved_via_rewrite = try_solve_elim01_objective(
                            w, wobj, is_max, params_.maxsat_engine, ms_cfg, false, or_res);
                    }
                    if (!solved_via_rewrite) {
                        bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj);
                        or_res = optimize_objective(w, wobj, is_max, cfg, false, pure_lin);
                    }
                    if (!record_box_optsmt(i, or_res)) return LBool::UNSAT;
                }
            }
            if (hard_.size() > hard_before) {
                (void)ws.tr.clone_declarations();
                for (size_t hi = hard_before; hi < hard_.size(); ++hi) {
                    w.assert_term(apply_lra_qe_if_needed(w.theory(), ws.tr.translate_term(hard_[hi]), ws.elim_quantifiers));
                }
                callback_extra_hard_.clear();
                if (i > 0) {
                    model_.available = false;
                    box_models_.assign(n_obj, OptModelSnapshot{});
                    box_statuses_.assign(n_obj, LBool::UNKNOWN);
                    need_restart = true;
                    break;
                }
            }
        }
        if (!need_restart) {
            exhausted_restarts = false;
            break;
        }
    }
    if (exhausted_restarts) {
        overall = LBool::UNKNOWN;
        reason_unknown_ = "box callback restart limit reached";
    }

    finalize_box_state();
    return overall;
}

LBool OptContext::execute_pareto(WorkerState& ws, const std::vector<Term*>& assumptions) {
    HelixSolver& w = *ws.solver;
    std::vector<Term*> scan_terms;
    scan_terms.reserve(hard_.size() + assumptions.size() + objectives_.size());
    for (Term* hf : hard_) scan_terms.push_back(hf);
    for (Term* a : assumptions) scan_terms.push_back(a);
    std::vector<SoftConstraint> all_softs;
    for (const auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            for (const auto& sc : obj.softs) all_softs.push_back(sc);
        } else if (obj.term) {
            scan_terms.push_back(th_.mk_eq(obj.term, obj.term));
        }
    }
    const bool use_bv_cost = terms_use_bv_cost(th_, scan_terms, all_softs);
    bool has_real_obj = false;
    for (const auto& obj : objectives_) {
        if (obj.kind != ObjKind::MaxSmt && obj.term && obj.term->sort()->real_sort()->is_real_sort()) {
            has_real_obj = true;
            break;
        }
    }

    OptSmtConfig opt_cfg = make_optsmt_cfg(ws, false);
    MaxSmtConfig ms_cfg = make_maxsmt_cfg(ws, false);
    const auto pareto_start = std::chrono::steady_clock::now();
    auto pareto_timed_out = [&]() -> bool {
        if (params_.timeout_ms <= 0) return false;
        int64_t elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - pareto_start).count();
        if (elapsed >= params_.timeout_ms) return true;
        int64_t rem = params_.timeout_ms - elapsed;
        opt_cfg.timeout_ms = rem;
        ms_cfg.timeout_ms = rem;
        return false;
    };

    constexpr uint32_t kMaxParetoCallbackRestarts = 64;
    for (uint32_t cb_round = 0; cb_round < kMaxParetoCallbackRestarts; ++cb_round) {
        if (!ws.pareto_blocks_active ||
            ws.pareto_epoch != pareto_epoch_ ||
            ws.pareto_assumps != assumptions) {
            unwind_worker_pareto();
            if (ws.synced_hard_count < hard_.size() ||
                ws.synced_tracked_count < tracked_.size() ||
                ws.synced_init_count < init_vals_.size()) {
                ws.sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
            }
            ws.push_temp();
            ws.pareto_blocks_active = true;
            ws.pareto_blocked_count = 0;
            ws.pareto_epoch = pareto_epoch_;
            ws.pareto_assumps = assumptions;
            for (const auto& [_, tl] : tracked_) w.assert_term(ws.tr.translate_term(tl));
            for (Term* a : assumptions) w.assert_term(ws.tr.translate_term(a));
        }

        std::vector<Objective> w_objs;
        w_objs.reserve(objectives_.size());
        for (const auto& obj : objectives_) {
            Objective wobj = obj;
            if (obj.kind == ObjKind::MaxSmt) {
                wobj.softs.clear();
                wobj.softs.reserve(obj.softs.size());
                for (const auto& sc_item : obj.softs) {
                    wobj.softs.push_back({ws.tr.translate_term(sc_item.formula), sc_item.weight});
                }
            } else {
                wobj.term = ws.tr.translate_term(obj.term);
            }
            w_objs.push_back(std::move(wobj));
        }

        // Incrementally assert only newly discovered Pareto-optimal blocking clauses.
        while (ws.pareto_blocked_count < pareto_points_.size()) {
            const auto& pt = pareto_points_[ws.pareto_blocked_count++];
            std::vector<Term*> disj;
            disj.reserve(w_objs.size());
            for (size_t i = 0; i < w_objs.size(); ++i) {
                disj.push_back(mk_strict_better(w.theory(), w_objs[i], pt[i], use_bv_cost));
            }
            if (disj.empty()) {
                w.assert_term(w.theory().false_term());
            } else if (disj.size() == 1) {
                w.assert_term(disj[0]);
            } else {
                w.assert_term(w.theory().mk_or(disj));
            }
        }

        ++stats_.solver_checks;
        LBool r = w.check_sat();
        if (r == LBool::UNSAT) {
            reset_pareto();
            model_.available = false;
            return LBool::UNSAT;
        }
        if (r == LBool::UNKNOWN) {
            reason_unknown_ = reason_str(w.reason_unknown());
            return LBool::UNKNOWN;
        }

        // Guided Improvement Algorithm (GIA): climb from feasible point until non-dominated.
        std::vector<OptValue> cur;
        cur.reserve(w_objs.size());
        auto eval_all = [&]() -> bool {
            cur.clear();
            for (const auto& wobj : w_objs) {
                auto ov = eval_objective_val(w, wobj);
                if (!ov) return false;
                cur.push_back(*ov);
            }
            return true;
        };

        if (!eval_all()) {
            reason_unknown_ = "could not evaluate Pareto objective as rational constant";
            return LBool::UNKNOWN;
        }
        std::vector<std::pair<FunctionSymbol*, Term*>> best_c;
        std::string best_ms;
        std::vector<ModelBuilder::FuncInterpData> best_fis;
        std::vector<std::pair<Sort*, std::vector<Term*>>> best_univs;
        std::vector<ModelBuilder::DivZeroEntry> best_dz;
        std::vector<ModelBuilder::FpPartialEntry> best_fp;
        std::vector<FunctionSymbol*> best_unmat;
        capture_solver_model(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp, best_unmat);

        // Generalized dominating-cone jump (matching Z3's `maximize_in_cone` across
        // Int, Real, BV, and MaxSMT objectives): inside `{ x : forall i, f_i(x) >= cur[i] }`,
        // sequentially maximize each objective to jump straight onto the Pareto frontier.
        enum class ConeOutcome : uint8_t { Ok, Unbounded, OpenSupremum, Unknown };
        std::string cone_unknown_reason;
        auto run_cone_step = [&]() -> ConeOutcome {
            if (!params_.pareto_cone_step || w_objs.empty()) return ConeOutcome::Ok;
            if (pareto_timed_out()) {
                cone_unknown_reason = "timeout";
                return ConeOutcome::Unknown;
            }
            ConeOutcome outcome = ConeOutcome::Ok;
            w.push(1);
            for (size_t i = 0; i < w_objs.size(); ++i) {
                w.assert_term(mk_no_worse(w.theory(), w_objs[i], cur[i], use_bv_cost));
            }
            for (size_t i = 0; i < w_objs.size(); ++i) {
                if (pareto_timed_out()) {
                    cone_unknown_reason = "timeout";
                    outcome = ConeOutcome::Unknown;
                    break;
                }
                const auto& wobj = w_objs[i];
                ++stats_.solver_checks;
                if (wobj.kind == ObjKind::MaxSmt) {
                    auto mr = solve_maxsmt(w, wobj.softs, params_.maxsat_engine, true, nullptr, ms_cfg);
                    if (mr.status == LBool::SAT && mr.upper.is_finite()) {
                        cur[i] = mr.upper;
                        best_c = std::move(mr.const_model);
                        best_ms = std::move(mr.model_string);
                        best_fis = std::move(mr.func_interps);
                        best_univs = std::move(mr.sort_universes);
                        best_dz = std::move(mr.div_zero_interps);
                        best_fp = std::move(mr.fp_partial_interps);
                        best_unmat = std::move(mr.unmaterialized_strings);
                    } else {
                        if (mr.status == LBool::UNKNOWN) {
                            cone_unknown_reason = mr.reason_unknown;
                            outcome = ConeOutcome::Unknown;
                        }
                        break;
                    }
                    continue;
                }
                bool pure_lin = is_pure_linear_problem(w.get_assertions(), wobj.term);
                bool is_max = (wobj.kind == ObjKind::Maximize);
                auto or_res = optimize_objective(w, wobj.term, is_max, opt_cfg, true, pure_lin);
                if (or_res.status == LBool::UNKNOWN) {
                    const OptValue& opt_v = is_max ? or_res.upper : or_res.lower;
                    if (opt_v.has_eps()) {
                        // Objective reached an unattained open supremum inside the dominating cone.
                        outcome = ConeOutcome::OpenSupremum;
                        continue;
                    }
                    cone_unknown_reason = or_res.reason_unknown;
                    outcome = ConeOutcome::Unknown;
                    break;
                }
                if (or_res.status != LBool::SAT) break;
                const OptValue& opt_v = is_max ? or_res.upper : or_res.lower;
                if (!opt_v.is_finite()) {
                    outcome = ConeOutcome::Unbounded;
                    break;
                }
                if (opt_v.has_eps()) {
                    outcome = ConeOutcome::OpenSupremum;
                    continue;
                }
                cur[i] = opt_v;
                if (or_res.have_model) {
                    best_c = std::move(or_res.const_model);
                    best_ms = std::move(or_res.model_string);
                    best_fis = std::move(or_res.func_interps);
                    best_univs = std::move(or_res.sort_universes);
                    best_dz = std::move(or_res.div_zero_interps);
                    best_fp = std::move(or_res.fp_partial_interps);
                    best_unmat = std::move(or_res.unmaterialized_strings);
                }
            }
            w.pop(1);
            return outcome;
        };

        ConeOutcome last_cone = ConeOutcome::Ok;
        if (has_real_obj) {
            last_cone = run_cone_step();
            if (last_cone == ConeOutcome::Unbounded) {
                reason_unknown_ = "pareto frontier is unbounded";
                return LBool::UNKNOWN;
            }
            if (last_cone == ConeOutcome::Unknown) {
                reason_unknown_ = cone_unknown_reason.empty() ? "incomplete" : cone_unknown_reason;
                return LBool::UNKNOWN;
            }
        }

        constexpr uint32_t kMaxClimb = 10000;
        bool proven_optimal = false;
        for (uint32_t step = 0; step < kMaxClimb; ++step) {
            if (pareto_timed_out()) {
                reason_unknown_ = "timeout";
                return LBool::UNKNOWN;
            }
            std::vector<Term*> no_worse;
            std::vector<Term*> strict;
            no_worse.reserve(w_objs.size());
            strict.reserve(w_objs.size());
            for (size_t i = 0; i < w_objs.size(); ++i) {
                no_worse.push_back(mk_no_worse(w.theory(), w_objs[i], cur[i], use_bv_cost));
                strict.push_back(mk_strict_better(w.theory(), w_objs[i], cur[i], use_bv_cost));
            }
            w.push(1);
            for (Term* nw : no_worse) w.assert_term(nw);
            if (strict.size() == 1) w.assert_term(strict[0]);
            else if (strict.size() > 1) w.assert_term(w.theory().mk_or(strict));
            ++stats_.solver_checks;
            LBool cr = w.check_sat();
            if (cr == LBool::SAT) {
                if (last_cone == ConeOutcome::OpenSupremum) {
                    w.pop(1);
                    reason_unknown_ = "pareto frontier has an unattained open supremum";
                    return LBool::UNKNOWN;
                }
                if (!eval_all()) {
                    w.pop(1);
                    reason_unknown_ = "could not evaluate Pareto objective as rational constant";
                    return LBool::UNKNOWN;
                }
                capture_solver_model(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp, best_unmat);
                w.pop(1);
                // Match Z3's GIA: once a model is dominated, jump straight onto the
                // Pareto frontier inside the dominating cone (for Int, Real, BV, MaxSMT).
                if (has_real_obj || step == 0) {
                    last_cone = run_cone_step();
                    if (last_cone == ConeOutcome::Unbounded) {
                        reason_unknown_ = "pareto frontier is unbounded";
                        return LBool::UNKNOWN;
                    }
                    if (last_cone == ConeOutcome::Unknown) {
                        reason_unknown_ = cone_unknown_reason.empty() ? "incomplete" : cone_unknown_reason;
                        return LBool::UNKNOWN;
                    }
                }
                continue;
            }
            w.pop(1);
            if (cr == LBool::UNSAT) {
                proven_optimal = true;
                break;
            }
            reason_unknown_ = reason_str(w.reason_unknown());
            return LBool::UNKNOWN;
        }

        if (!proven_optimal) {
            reason_unknown_ = "pareto improvement limit reached";
            return LBool::UNKNOWN;
        }

        for (size_t i = 0; i < objectives_.size(); ++i) {
            objectives_[i].lower = cur[i];
            objectives_[i].upper = cur[i];
        }
        copy_model_from(w, best_c, best_ms, best_fis, best_univs, best_dz, best_fp, best_unmat);
        emit_model_hooks(model_);

        if (!callback_extra_hard_.empty()) {
            std::vector<Term*> extra;
            extra.swap(callback_extra_hard_);
            bool model_violated = false;
            for (Term* ef : extra) {
                if (evaluate_in_model(ef) != th_.true_term()) {
                    model_violated = true;
                    break;
                }
            }
            // Unwind the temporary Pareto scope before syncing callback-injected hard
            // constraints into the base scope so they are never lost on a subsequent pop.
            unwind_worker_pareto();
            ws.sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
            if (model_violated) {
                model_.available = false;
                continue;
            }
        }

        pareto_active_ = true;
        pareto_assumps_ = assumptions;
        pareto_points_.push_back(cur);
        return LBool::SAT;
    }

    reason_unknown_ = "pareto callback restart limit reached";
    return LBool::UNKNOWN;
}


} // namespace helix::opt
