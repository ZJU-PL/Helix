#include "chc/chc_solver.hpp"

#include "chc/chc_bv_encoding.hpp"
#include "chc/chc_cegar.hpp"
#include "chc/chc_parser.hpp"
#include "chc/chc_preprocessor.hpp"
#include "chc/chc_spacer.hpp"
#include "chc/chc_symex.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <chrono>
#include <sstream>

namespace helix::chc {

ChcParams ChcParams::from_option_map(const OptionMap& opts) {
    ChcParams p;
    p.engine = opts.chc_engine();
    p.preprocess = opts.chc_preprocess();
    p.template_interp = opts.chc_template_interp();
    p.bv_encoding = opts.chc_bv_encoding();
    p.verify_solution = opts.chc_verify_solution();
    p.max_iterations = static_cast<uint32_t>(opts.chc_max_iterations());
    p.symex_max_depth = static_cast<uint32_t>(opts.chc_symex_max_depth());
    p.symex_timeout_ms = opts.chc_symex_timeout_ms();
    p.array_split = opts.chc_array_split();
    p.adt_expand = opts.chc_adt_expand();
    p.timeout_ms = opts.timeout_ms();
    p.sat_solver = opts.sat_solver();
    return p;
}

ChcSolver::ChcSolver(Theory& th) : th_(th) {}

ChcSolveResult ChcSolver::solve_core_non_bv(
    const ChcProblem& prob,
    const std::unordered_map<uint32_t, std::vector<Term*>>& seed_preds,
    const std::unordered_map<uint32_t, std::vector<Term*>>& spacer_covers,
    const TimeoutHandler* timeout) {
    ChcSolveResult out;

    auto run_symex = [&](uint32_t depth, int64_t ms, bool dfs) -> bool {
        SymexConfig sc;
        sc.max_depth = depth;
        sc.max_states = (params_.engine == "symex") ? 4096u : 512u;
        sc.timeout_ms = ms;
        sc.use_dfs = dfs;
        sc.sat_solver = params_.sat_solver;
        SymexResult sr = ChcSymex::solve(prob, sc, timeout);
        out.stats.symex_states += sr.states_explored;
        if (sr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(sr.cex);
            return true;
        }
        if (sr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(sr.solution);
            return true;
        }
        return false;
    };

    auto run_cegar = [&](bool use_tmpl, uint32_t max_iters) -> bool {
        CegarConfig cc;
        cc.use_template_interp = use_tmpl;
        cc.use_interval_mining = true;
        cc.max_iterations = max_iters;
        cc.sat_solver = params_.sat_solver;
        cc.initial_preds = seed_preds;
        CegarResult cr = ChcCegar::solve(prob, cc, timeout);
        out.stats.cegar_refinements += cr.refinements;
        out.stats.cegar_preds = std::max<uint64_t>(out.stats.cegar_preds, cr.total_preds);
        if (cr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(cr.solution);
            return true;
        }
        if (cr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(cr.cex);
            return true;
        }
        if (!cr.reason_unknown.empty()) out.reason_unknown = cr.reason_unknown;
        return false;
    };

    auto run_spacer = [&](uint32_t max_lvl, uint32_t max_pobs) -> bool {
        SpacerConfig sc;
        sc.max_level = max_lvl;
        sc.max_pobs = max_pobs;
        sc.use_mbp = true;
        sc.use_interp_gen = true;
        sc.sat_solver = params_.sat_solver;
        // Pass properly renamed caller-seeded covers mapped to `prob` canonical params
        sc.initial_lemmas = spacer_covers;
        SpacerResult sr = ChcSpacer::solve(prob, sc, timeout);
        out.stats.spacer_lemmas += sr.lemmas_learned;
        out.stats.spacer_max_level = std::max<uint64_t>(out.stats.spacer_max_level, sr.max_level_reached);
        out.spacer_frames = std::move(sr.frames);
        if (sr.status == LBool::SAT) {
            out.status = LBool::SAT;
            out.solution = std::move(sr.solution);
            return true;
        }
        if (sr.status == LBool::UNSAT) {
            out.status = LBool::UNSAT;
            out.cex = std::move(sr.cex);
            return true;
        }
        if (!sr.reason_unknown.empty()) out.reason_unknown = sr.reason_unknown;
        return false;
    };

    if (params_.engine == "symex") {
        uint32_t d = params_.symex_max_depth > 0 ? params_.symex_max_depth : 64u;
        int64_t ms = params_.timeout_ms > 0 ? params_.timeout_ms : 0;
        if (!run_symex(d, ms, false)) {
            out.status = LBool::UNKNOWN;
            if (out.reason_unknown.empty()) out.reason_unknown = "symex-depth-limit";
        }
        return out;
    }

    if (params_.engine == "cegar") {
        if (!run_cegar(params_.template_interp, params_.max_iterations)) {
            out.status = LBool::UNKNOWN;
        }
        return out;
    }

    if (params_.engine == "spacer") {
        uint32_t ml = params_.max_iterations > 0 ? params_.max_iterations : 64u;
        if (!run_spacer(ml, 4000u)) {
            out.status = LBool::UNKNOWN;
        }
        return out;
    }

    // "auto" or "portfolio" mode:
    // Stage 1: Fast shallow BFS symex for quick UNSAT counterexamples (and tiny finite-state SAT).
    if (params_.symex_max_depth > 0 && params_.symex_timeout_ms > 0) {
        int64_t quick_ms = std::min<int64_t>(params_.symex_timeout_ms, 250);
        if (run_symex(std::min<uint32_t>(params_.symex_max_depth, 10u), quick_ms, false)) {
            return out;
        }
    }

    // Stage 2: Cooperative Portfolio — CEGAR (+ Template Interpolation) first, then Spacer-PDR!
    const bool portfolio = (params_.engine == "portfolio");
    uint32_t cegar_budget1 = params_.max_iterations > 0
                                 ? params_.max_iterations
                                 : (portfolio ? 24u : 48u);
    if (run_cegar(params_.template_interp, cegar_budget1)) {
        return out;
    }
    if (timeout && timeout->is_termination_requested()) {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
        return out;
    }

    // Stage 3: Spacer-PDR with MBP generalization!
    uint32_t spacer_lvls = params_.max_iterations > 0 ? params_.max_iterations : 48u;
    if (run_spacer(spacer_lvls, portfolio ? 2500u : 1500u)) {
        return out;
    }
    if (timeout && timeout->is_termination_requested()) {
        out.status = LBool::UNKNOWN;
        out.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
        return out;
    }

    // Stage 4: Resume CEGAR without template overhead (or deeper symex fallback for deep unsat)
    if (params_.max_iterations == 0) {
        if (run_cegar(false, 128u)) {
            return out;
        }
        if (!timeout || !timeout->is_termination_requested()) {
            if (run_symex(48u, std::max<int64_t>(params_.symex_timeout_ms, 500), true)) {
                return out;
            }
        }
    }

    out.status = LBool::UNKNOWN;
    if (out.reason_unknown.empty()) out.reason_unknown = "incomplete";
    return out;
}

ChcSolveResult ChcSolver::solve_problem(const ChcProblem& prob,
                                        const TimeoutHandler* external_timeout) {
    auto t0 = std::chrono::steady_clock::now();
    ++stats_.solve_calls;

    TimeoutHandler local_timeout;
    const TimeoutHandler* eff_timeout = external_timeout;
    if (params_.timeout_ms > 0) {
        int64_t ms = params_.timeout_ms;
        if (external_timeout && external_timeout->has_timeout()) {
            ms = std::min(ms, external_timeout->remaining_ms());
        }
        local_timeout.set_timeout_ms(ms);
        eff_timeout = &local_timeout;
    }

    ChcSolveResult res;
    auto finish = [&](ChcSolveResult r) -> ChcSolveResult {
        auto t1 = std::chrono::steady_clock::now();
        r.stats.solve_calls = stats_.solve_calls;
        r.stats.last_time_sec = std::chrono::duration<double>(t1 - t0).count();
        stats_.cegar_refinements += r.stats.cegar_refinements;
        stats_.cegar_preds = std::max(stats_.cegar_preds, r.stats.cegar_preds);
        stats_.symex_states += r.stats.symex_states;
        stats_.spacer_lemmas += r.stats.spacer_lemmas;
        stats_.spacer_max_level = std::max(stats_.spacer_max_level, r.stats.spacer_max_level);
        stats_.last_time_sec = r.stats.last_time_sec;

        last_problem_ = std::make_unique<ChcProblem>(prob);
        last_status_ = r.status;
        last_solution_ = r.solution;
        last_cex_ = r.cex;
        last_frames_ = r.spacer_frames;
        last_reason_unknown_ = r.reason_unknown;
        return r;
    };

    if (prob.has_quantifiers_in_constraints()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "quantified-constraint";
        return finish(std::move(res));
    }

    if (!prob.has_queries()) {
        ChcSolution sol;
        for (const RelSym& r : prob.rels) {
            sol.set(r.id, r.fn, r.canonical_params, th_.true_term());
        }
        std::string verr;
        if (!params_.verify_solution ||
            ChcVerifier::verify_solution(prob, sol, verr, eff_timeout, params_.sat_solver)) {
            res.status = LBool::SAT;
            res.solution = std::move(sol);
            return finish(std::move(res));
        }
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "verification-failed: " + verr;
        return finish(std::move(res));
    }

    // 1. Preprocessing with exact BackTranslatorStack
    const ChcProblem* work_prob = &prob;
    PreprocResult pp_res;
    std::unordered_map<uint32_t, std::vector<Term*>> seed_preds;

    auto collect_mapped_covers = [&](const ChcProblem& target_prob)
        -> std::unordered_map<uint32_t, std::vector<Term*>> {
        std::unordered_map<uint32_t, std::vector<Term*>> mapped;
        if (fp_covers_.empty()) return mapped;
        for (const CoverEntry& ce : fp_covers_) {
            if (!ce.pred || !ce.property) continue;
            auto rid = target_prob.find_rel(ce.pred);
            if (!rid) continue;
            const auto& cparams = target_prob.rels[*rid].canonical_params;
            if (cparams.size() != ce.pred->num_params()) continue; // signature altered by preproc
            bool sorts_match = true;
            for (size_t i = 0; i < cparams.size(); ++i) {
                if (!cparams[i]->sort()->real_sort()->equals_sort(ce.pred->param_sorts()[i]->real_sort())) {
                    sorts_match = false;
                    break;
                }
            }
            if (!sorts_match) continue;

            Term* prop = ce.property;
            std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
            if (!ce.formal_vars.empty()) {
                std::unordered_map<TermVariable*, Term*> subst;
                for (size_t i = 0; i < ce.formal_vars.size() && i < cparams.size(); ++i) {
                    if (ce.formal_vars[i]) subst[ce.formal_vars[i]] = cparams[i];
                }
                prop = simplify_chc_term(th_, substitute_term(th_, prop, subst));
            } else {
                std::vector<TermVariable*> fvs;
                collect_free_vars_ordered(prop, fvs);
                if (fvs.size() == cparams.size()) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    bool ok = true;
                    for (size_t i = 0; i < fvs.size(); ++i) {
                        if (!fvs[i]->sort()->real_sort()->equals_sort(cparams[i]->sort()->real_sort())) {
                            ok = false;
                            break;
                        }
                        subst[fvs[i]] = cparams[i];
                    }
                    if (!ok) continue;
                    prop = simplify_chc_term(th_, substitute_term(th_, prop, subst));
                }
            }
            bool pure = !term_has_leaked_aux_symbol(prop);
            for (TermVariable* fv : prop->free_vars()) {
                if (!allowed.count(fv)) { pure = false; break; }
            }
            if (pure) mapped[*rid].push_back(prop);
        }
        return mapped;
    };

    auto inject_user_covers = [&](const ChcProblem& target_prob,
                                  std::unordered_map<uint32_t, std::vector<Term*>>& out_spacer_covers) {
        out_spacer_covers = collect_mapped_covers(target_prob);
        for (const auto& [rid, props] : out_spacer_covers) {
            auto& dst = seed_preds[rid];
            dst.insert(dst.end(), props.begin(), props.end());
        }
    };

    if (params_.preprocess) {
        PreprocConfig pcfg;
        pcfg.enable_array_split = params_.array_split;
        pcfg.enable_unique_ctor_expand = params_.adt_expand;
        pcfg.enable_size_extend = params_.adt_expand;
        pcfg.sat_solver = params_.sat_solver;
        pp_res = ChcPreprocessor::run(prob, pcfg, eff_timeout);
        if (pp_res.solved_trivially_sat) {
            std::string verr;
            if (!params_.verify_solution ||
                ChcVerifier::verify_solution(prob, pp_res.trivial_solution, verr, eff_timeout, params_.sat_solver)) {
                res.status = LBool::SAT;
                res.solution = std::move(pp_res.trivial_solution);
                return finish(std::move(res));
            }
        }
        if (pp_res.solved_trivially_unsat) {
            std::string verr;
            ChcCounterexample orig_cex = std::move(pp_res.trivial_cex);
            if (!params_.verify_solution ||
                ChcVerifier::verify_counterexample(prob, orig_cex, verr, eff_timeout,
                                                   params_.sat_solver, &orig_cex)) {
                res.status = LBool::UNSAT;
                res.cex = std::move(orig_cex);
                return finish(std::move(res));
            }
        }
        if (pp_res.problem) {
            work_prob = pp_res.problem.get();
            seed_preds = std::move(pp_res.seed_preds);
        }
    }

    auto verify_and_return_sat = [&](ChcSolution inner_sol, ChcSolveResult& out_r) -> bool {
        ChcSolution orig_sol = params_.preprocess
                                   ? pp_res.back_translators.translate_solution(th_, std::move(inner_sol))
                                   : std::move(inner_sol);
        if (params_.verify_solution) {
            std::string verr;
            if (!ChcVerifier::verify_solution(prob, orig_sol, verr, eff_timeout, params_.sat_solver)) {
                out_r.reason_unknown = "verification-failed: " + verr;
                return false;
            }
        }
        out_r.status = LBool::SAT;
        out_r.solution = std::move(orig_sol);
        return true;
    };

    auto verify_and_return_unsat = [&](ChcCounterexample inner_cex, ChcSolveResult& out_r) -> bool {
        ChcCounterexample orig_cex = params_.preprocess
                                         ? pp_res.back_translators.translate_cex(th_, std::move(inner_cex))
                                         : std::move(inner_cex);
        if (params_.verify_solution) {
            std::string verr;
            if (!ChcVerifier::verify_counterexample(prob, orig_cex, verr, eff_timeout,
                                                    params_.sat_solver, &orig_cex)) {
                out_r.reason_unknown = "cex-verification-failed: " + verr;
                return false;
            }
        } else if (params_.preprocess || prob.has_bv()) {
            // Without verification re-evaluation, clear potentially stale preprocessed instances
            for (CexNode& cn : orig_cex.nodes) cn.head_instance.reset();
        }
        out_r.status = LBool::UNSAT;
        out_r.cex = std::move(orig_cex);
        return true;
    };

    auto back_translate_frames = [&](const ChcProblem& wp,
                                     const std::vector<std::vector<std::vector<Term*>>>& wframes)
        -> std::vector<std::vector<std::vector<Term*>>> {
        if (wframes.empty()) return {};
        if (!params_.preprocess || pp_res.back_translators.empty()) return wframes;
        size_t max_lvls = 0;
        for (const auto& rf : wframes) max_lvls = std::max(max_lvls, rf.size());
        std::vector<std::vector<std::vector<Term*>>> out_frames(prob.rels.size());
        for (auto& rf : out_frames) rf.resize(max_lvls);
        for (size_t lvl = 1; lvl < max_lvls; ++lvl) {
            ChcSolution lvl_sol;
            for (size_t r = 0; r < wp.rels.size(); ++r) {
                Term* body = th_.true_term();
                if (r < wframes.size() && lvl < wframes[r].size() && !wframes[r][lvl].empty()) {
                    body = simplify_chc_term(th_, mk_conj(th_, wframes[r][lvl]));
                }
                lvl_sol.set(wp.rels[r].id, wp.rels[r].fn, wp.rels[r].canonical_params, body);
            }
            ChcSolution orig_lvl = pp_res.back_translators.translate_solution(th_, std::move(lvl_sol));
            for (const RelSym& r : prob.rels) {
                const RelInvariant* inv = orig_lvl.find(r.id);
                if (!inv) inv = orig_lvl.find_by_fn(r.fn);
                if (!inv || !inv->body || inv->body == th_.true_term()) continue;
                Term* aligned = inv->body;
                if (inv->params != r.canonical_params) {
                    std::unordered_map<TermVariable*, Term*> ren;
                    for (size_t k = 0; k < inv->params.size() && k < r.canonical_params.size(); ++k) {
                        ren[inv->params[k]] = r.canonical_params[k];
                    }
                    aligned = simplify_chc_term(th_, substitute_term(th_, aligned, ren));
                }
                if (!term_has_leaked_aux_symbol(aligned)) {
                    std::vector<Term*> parts;
                    flatten_conjunction(aligned, parts);
                    for (Term* pt : parts) {
                        if (pt && pt != th_.true_term()) out_frames[r.id][lvl].push_back(pt);
                    }
                }
            }
        }
        return out_frames;
    };

    // 2. BV CHC path: fast native-BV Symex (CaDiCaL) + word-level BV-to-Int with lazy UF refinement!
    if (work_prob->has_bv() && params_.bv_encoding != "native") {
        // Fast native-BV Symex pass using BvTheory (CaDiCaL) for quick shallow/medium BV UNSAT
        if (params_.engine != "cegar" && params_.engine != "spacer") {
            SymexConfig sc;
            sc.max_depth = (params_.engine == "symex")
                               ? (params_.max_iterations > 0 ? params_.max_iterations : 64u)
                               : std::max<uint32_t>(params_.symex_max_depth, 20u);
            sc.max_states = (params_.engine == "symex") ? 4096u : 512u;
            sc.timeout_ms = (params_.engine == "symex")
                                ? params_.timeout_ms
                                : std::max<int64_t>(params_.symex_timeout_ms, 500);
            sc.sat_solver = params_.sat_solver;
            SymexResult sr = ChcSymex::solve(*work_prob, sc, eff_timeout);
            res.stats.symex_states += sr.states_explored;
            if (sr.status == LBool::UNSAT && verify_and_return_unsat(std::move(sr.cex), res)) {
                return finish(std::move(res));
            }
            if (sr.status == LBool::SAT && verify_and_return_sat(std::move(sr.solution), res)) {
                return finish(std::move(res));
            }
            if (params_.engine == "symex") {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "symex-depth-limit";
                return finish(std::move(res));
            }
        }

        // Word-level BV-to-Int solving with lazy UF refinement & native BV CEX verification!
        auto int_solver_cb = [&](const ChcProblem& int_prob)
            -> std::tuple<LBool, ChcSolution, ChcCounterexample> {
            ChcSolveResult ir = solve_core_non_bv(int_prob, {}, {}, eff_timeout);
            res.stats.cegar_refinements += ir.stats.cegar_refinements;
            res.stats.cegar_preds = std::max(res.stats.cegar_preds, ir.stats.cegar_preds);
            res.stats.symex_states += ir.stats.symex_states;
            res.stats.spacer_lemmas += ir.stats.spacer_lemmas;
            res.stats.spacer_max_level = std::max(res.stats.spacer_max_level, ir.stats.spacer_max_level);
            if (ir.status == LBool::UNKNOWN && !ir.reason_unknown.empty()) {
                res.reason_unknown = ir.reason_unknown;
            }
            return {ir.status, std::move(ir.solution), std::move(ir.cex)};
        };

        auto [bstatus, bsol, bcex] = ChcBvEncoding::solve_with_refinement(
            *work_prob, int_solver_cb, eff_timeout, params_.sat_solver);
        if (bstatus == LBool::SAT && verify_and_return_sat(std::move(bsol), res)) {
            return finish(std::move(res));
        }
        if (bstatus == LBool::UNSAT && verify_and_return_unsat(std::move(bcex), res)) {
            return finish(std::move(res));
        }
        // Fallback: deeper native-BV DFS Symex if word-level encoding was incomplete
        if (!eff_timeout || !eff_timeout->is_termination_requested()) {
            SymexConfig sc;
            sc.max_depth = 48u;
            sc.max_states = 1024u;
            sc.timeout_ms = 500;
            sc.use_dfs = true;
            sc.sat_solver = params_.sat_solver;
            SymexResult sr = ChcSymex::solve(*work_prob, sc, eff_timeout);
            res.stats.symex_states += sr.states_explored;
            if (sr.status == LBool::UNSAT && verify_and_return_unsat(std::move(sr.cex), res)) {
                return finish(std::move(res));
            }
        }
        res.status = LBool::UNKNOWN;
        if (res.reason_unknown.empty()) res.reason_unknown = "bv-chc-incomplete";
        return finish(std::move(res));
    }

    // 3. Non-BV (or native BV) CHC solving
    std::unordered_map<uint32_t, std::vector<Term*>> spacer_covers;
    inject_user_covers(*work_prob, spacer_covers);
    ChcSolveResult core_r = solve_core_non_bv(*work_prob, seed_preds, spacer_covers, eff_timeout);
    res.stats = core_r.stats;
    res.spacer_frames = back_translate_frames(*work_prob, core_r.spacer_frames);
    if (core_r.status == LBool::SAT) {
        if (verify_and_return_sat(std::move(core_r.solution), res)) {
            return finish(std::move(res));
        }
        // If verification failed on preprocessed solution, retry once without preprocessing!
        if (params_.preprocess && (!eff_timeout || !eff_timeout->is_termination_requested())) {
            auto raw_covers = collect_mapped_covers(prob);
            ChcSolveResult raw_r = solve_core_non_bv(prob, raw_covers, raw_covers, eff_timeout);
            res.spacer_frames = std::move(raw_r.spacer_frames);
            if (raw_r.status == LBool::SAT) {
                std::string verr;
                if (!params_.verify_solution ||
                    ChcVerifier::verify_solution(prob, raw_r.solution, verr, eff_timeout, params_.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = std::move(raw_r.solution);
                    return finish(std::move(res));
                }
            }
        }
        res.status = LBool::UNKNOWN;
        return finish(std::move(res));
    }
    if (core_r.status == LBool::UNSAT) {
        if (verify_and_return_unsat(std::move(core_r.cex), res)) {
            return finish(std::move(res));
        }
        // If CEX verification failed on preprocessed problem, retry once without preprocessing!
        if (params_.preprocess && (!eff_timeout || !eff_timeout->is_termination_requested())) {
            auto raw_covers = collect_mapped_covers(prob);
            ChcSolveResult raw_r = solve_core_non_bv(prob, raw_covers, raw_covers, eff_timeout);
            res.spacer_frames = std::move(raw_r.spacer_frames);
            if (raw_r.status == LBool::SAT) {
                std::string verr;
                if (!params_.verify_solution ||
                    ChcVerifier::verify_solution(prob, raw_r.solution, verr, eff_timeout, params_.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = std::move(raw_r.solution);
                    return finish(std::move(res));
                }
            } else if (raw_r.status == LBool::UNSAT) {
                std::string verr;
                if (!params_.verify_solution ||
                    ChcVerifier::verify_counterexample(prob, raw_r.cex, verr, eff_timeout,
                                                       params_.sat_solver, &raw_r.cex)) {
                    res.status = LBool::UNSAT;
                    res.cex = std::move(raw_r.cex);
                    return finish(std::move(res));
                }
            }
        }
        res.status = LBool::UNKNOWN;
        return finish(std::move(res));
    }

    res.status = LBool::UNKNOWN;
    res.reason_unknown = core_r.reason_unknown.empty() ? "incomplete" : core_r.reason_unknown;
    return finish(std::move(res));
}

ChcSolveResult ChcSolver::solve_assertions(std::span<Term* const> assertions,
                                           const TimeoutHandler* timeout) {
    ChcParseResult pr = ChcParser::parse_assertions(th_, assertions);
    if (!pr.ok || !pr.problem) {
        ChcSolveResult res;
        res.status = LBool::UNKNOWN;
        res.reason_unknown = pr.error.empty() ? "parse-error" : pr.error;
        last_problem_.reset();
        last_status_ = LBool::UNKNOWN;
        last_reason_unknown_ = res.reason_unknown;
        return res;
    }
    last_was_fp_query_ = false;
    return solve_problem(*pr.problem, timeout);
}

std::string ChcSolver::format_last_model() const {
    if (last_status_ != LBool::SAT || !last_problem_) return "(\n)";
    return last_solution_.format_model(th_, *last_problem_);
}

// =========================================================================
// Incremental Fixedpoint / CHC Context API
// =========================================================================

void ChcSolver::push() {
    scope_marks_.push_back(ScopeMark{
        reg_rels_order_.size(),
        fp_rules_.size(),
        fp_axioms_.size(),
        fp_covers_.size(),
    });
}

void ChcSolver::pop(uint32_t levels) {
    for (uint32_t i = 0; i < levels && !scope_marks_.empty(); ++i) {
        ScopeMark m = scope_marks_.back();
        scope_marks_.pop_back();
        while (reg_rels_order_.size() > m.rels_size) {
            reg_rels_.erase(reg_rels_order_.back());
            reg_rels_order_.pop_back();
        }
        fp_rules_.resize(m.rules_size);
        fp_axioms_.resize(m.axioms_size);
        fp_covers_.resize(m.covers_size);
    }
    last_status_ = LBool::UNKNOWN;
    last_fp_result_ = LBool::UNKNOWN;
}

void ChcSolver::reset() {
    reg_rels_order_.clear();
    reg_rels_.clear();
    fp_rules_.clear();
    fp_axioms_.clear();
    fp_covers_.clear();
    scope_marks_.clear();
    last_problem_.reset();
    last_status_ = LBool::UNKNOWN;
    last_fp_result_ = LBool::UNKNOWN;
    last_reason_unknown_.clear();
    last_solution_ = {};
    last_cex_ = {};
    last_frames_.clear();
}

void ChcSolver::register_relation(FunctionSymbol* fn) {
    if (!fn) return;
    if (reg_rels_.insert(fn).second) {
        reg_rels_order_.push_back(fn);
    }
}

void ChcSolver::add_rule(Term* rule, std::string_view name) {
    if (!rule) return;
    fp_rules_.push_back(RuleEntry{rule, std::string(name)});
}

void ChcSolver::update_rule(Term* rule, std::string_view name) {
    if (!rule) return;
    if (!name.empty()) {
        for (auto& re : fp_rules_) {
            if (re.name == name) {
                re.term = rule;
                return;
            }
        }
    }
    add_rule(rule, name);
}

void ChcSolver::add_fact(FunctionSymbol* rel, std::span<Term* const> args) {
    if (!rel) return;
    register_relation(rel);
    Term* fact = th_.term(rel, args);
    add_rule(fact, "");
}

void ChcSolver::assert_axiom(Term* axiom) {
    if (!axiom) return;
    fp_axioms_.push_back(axiom);
}

LBool ChcSolver::query(Term* query_expr, const TimeoutHandler* timeout) {
    last_was_fp_query_ = true;
    std::vector<Term*> all_assertions;
    all_assertions.reserve(fp_rules_.size() + fp_axioms_.size() + 1);
    for (const auto& re : fp_rules_) all_assertions.push_back(re.term);
    for (Term* ax : fp_axioms_) all_assertions.push_back(ax);

    // Fixedpoint query(q): asks if `q` is derivable!
    // Encode as CHC query clause: forall free_vars(q). (=> q false).
    if (query_expr) {
        std::vector<TermVariable*> fvs;
        collect_free_vars_ordered(query_expr, fvs);
        Term* q_clause = th_.mk_implies(query_expr, th_.false_term());
        if (!fvs.empty()) q_clause = th_.forall(fvs, q_clause);
        all_assertions.push_back(q_clause);
    }

    ChcParseResult pr = ChcParser::parse_assertions(th_, all_assertions, reg_rels_);
    if (!pr.ok || !pr.problem) {
        last_status_ = LBool::UNKNOWN;
        last_fp_result_ = LBool::UNKNOWN;
        last_reason_unknown_ = pr.error.empty() ? "parse-error" : pr.error;
        return LBool::UNKNOWN;
    }

    ChcSolveResult r = solve_problem(*pr.problem, timeout);
    // Polarity translation:
    //   CHC SAT   (invariants exist, query NOT derivable) => Fixedpoint UNSAT
    //   CHC UNSAT (counterexample exists, query IS derivable) => Fixedpoint SAT
    if (r.status == LBool::SAT) {
        last_fp_result_ = LBool::UNSAT;
    } else if (r.status == LBool::UNSAT) {
        last_fp_result_ = LBool::SAT;
    } else {
        last_fp_result_ = LBool::UNKNOWN;
    }
    return last_fp_result_;
}

LBool ChcSolver::query_relations(std::span<FunctionSymbol* const> rels,
                                 const TimeoutHandler* timeout) {
    std::vector<Term*> q_disj;
    for (FunctionSymbol* fn : rels) {
        if (!fn) continue;
        register_relation(fn);
        std::vector<Term*> args;
        args.reserve(fn->num_params());
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            args.push_back(th_.create_fresh_term_variable("q_" + std::to_string(i), fn->param_sorts()[i]));
        }
        q_disj.push_back(th_.term(fn, args));
    }
    if (q_disj.empty()) {
        last_was_fp_query_ = true;
        last_fp_result_ = LBool::UNSAT;
        last_status_ = LBool::SAT;
        return LBool::UNSAT;
    }
    return query(mk_disj(th_, q_disj), timeout);
}

Term* ChcSolver::get_answer() const {
    if (last_status_ == LBool::SAT && last_problem_) {
        // Safe: return conjunction of all relation invariants (or true if none)
        std::vector<Term*> invs;
        for (const RelSym& r : last_problem_->rels) {
            if (!r.fn || r.fn->is_intern()) continue;
            const RelInvariant* inv = last_solution_.find(r.id);
            if (!inv) inv = last_solution_.find_by_fn(r.fn);
            if (!inv || !inv->body) continue;
            std::vector<Term*> pterms(inv->params.begin(), inv->params.end());
            Term* app = th_.term(r.fn, pterms);
            Term* eq = th_.mk_eq(app, inv->body);
            invs.push_back(inv->params.empty() ? eq : static_cast<Term*>(th_.forall(inv->params, eq)));
        }
        return invs.empty() ? static_cast<Term*>(th_.true_term()) : mk_conj(th_, invs);
    }
    if (last_status_ == LBool::UNSAT && last_problem_) {
        return last_cex_.to_answer_term(th_, *last_problem_);
    }
    return th_.true_term();
}

uint32_t ChcSolver::get_num_levels(FunctionSymbol* pred) const {
    if (!pred || !last_problem_) return 0;
    auto rid = last_problem_->find_rel(pred);
    if (!rid || *rid >= last_frames_.size()) {
        return (last_status_ == LBool::SAT) ? 1u : 0u;
    }
    return static_cast<uint32_t>(last_frames_[*rid].size());
}

Term* ChcSolver::get_cover_delta(int level, FunctionSymbol* pred) const {
    if (!pred) return th_.true_term();
    if (level < 0) {
        // Infinity / inductive invariant level
        const RelInvariant* inv = last_solution_.find_by_fn(pred);
        if (!inv && last_problem_) {
            if (auto rid = last_problem_->find_rel(pred)) {
                inv = last_solution_.find(*rid);
            }
        }
        if (inv && inv->body) return inv->body;
        return th_.true_term();
    }
    if (last_problem_) {
        if (auto rid = last_problem_->find_rel(pred)) {
            if (*rid < last_frames_.size() && static_cast<size_t>(level) < last_frames_[*rid].size()) {
                const auto& lemmas = last_frames_[*rid][static_cast<size_t>(level)];
                if (lemmas.empty()) return th_.true_term();
                return mk_conj(th_, lemmas);
            }
        }
    }
    return th_.true_term();
}

void ChcSolver::add_cover(int level, FunctionSymbol* pred, Term* property,
                          std::vector<TermVariable*> formal_vars) {
    if (!pred || !property) return;
    register_relation(pred);
    fp_covers_.push_back(CoverEntry{pred, level, property, std::move(formal_vars)});
}

std::vector<Term*> ChcSolver::get_rules() const {
    std::vector<Term*> out;
    out.reserve(fp_rules_.size());
    for (const auto& re : fp_rules_) out.push_back(re.term);
    return out;
}

std::vector<Term*> ChcSolver::get_assertions() const {
    return fp_axioms_;
}

std::string ChcSolver::to_string(std::span<Term* const> queries) const {
    std::ostringstream os;
    os << "(set-logic HORN)\n";
    for (FunctionSymbol* fn : reg_rels_order_) {
        os << "(declare-fun " << print_term::quote_identifier(fn->name()) << " (";
        for (uint32_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            os << fn->param_sorts()[i]->to_string();
        }
        os << ") " << fn->return_sort()->to_string() << ")\n";
    }
    for (const auto& re : fp_rules_) {
        os << "(assert " << print_term::format_term(re.term, false) << ")\n";
    }
    for (Term* ax : fp_axioms_) {
        os << "(assert " << print_term::format_term(ax, false) << ")\n";
    }
    for (Term* q : queries) {
        std::vector<TermVariable*> fvs;
        collect_free_vars_ordered(q, fvs);
        Term* qc = th_.mk_implies(q, th_.false_term());
        if (!fvs.empty()) qc = th_.forall(fvs, qc);
        os << "(assert " << print_term::format_term(qc, false) << ")\n";
    }
    os << "(check-sat)\n";
    return os.str();
}

} // namespace helix::chc
