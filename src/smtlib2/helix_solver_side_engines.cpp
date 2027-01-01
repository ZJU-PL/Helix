#include "smtlib2/helix_solver.hpp"
#include "logic/exceptions.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "theory/fp/fp_rewriter.hpp"

#include <algorithm>
#include <sstream>

namespace helix {

// =========================================================================
// Section 1: In-Core Standalone Theory Fast-Path Dispatch Helpers
//            (FastBV / BvQuant, DiffLogic, LRA-QE, NiaBv, MCSAT)
// =========================================================================

std::optional<LBool> HelixSolver::try_check_sat_fast_bv(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool bypass_quant_pre_engines,
    SygusInstSetting sygus_inst_setting,
    bool& activate_sygus_inst) {
    const bool bv_prefix_synced =
        bv_theory_ && bv_theory_->cur_level() == assertion_marks_.size() &&
        bv_theory_->is_prefix_synced(assertions_);
    bool scanned_has_quant = false;
    bool scanned_bv_valid = false;

    auto all_logic_is_pure_bv = [&]() -> bool {
        const Logics& lg = theory_.logic();
        const bool is_all = (lg.name() == "ALL");
        const bool is_fp_arith = (!is_all && lg.is_floating_point() && lg.is_arithmetic());
        std::span<Term* const> assump_span = has_assumptions ? assumptions : std::span<Term* const>{};
        if (bv_prefix_synced) {
            auto suffix = std::span<Term* const>(assertions_).subspan(bv_theory_->synced_assertion_count());
            if (suffix.empty() && assump_span.empty()) {
                scanned_has_quant = false;
                scanned_bv_valid = true;
                return true;
            }
            auto scan = fp::scan_pure_bv_fp(suffix, assump_span,
                                            /*allow_quant=*/true, /*allow_lambda=*/true);
            scanned_has_quant = scan.saw_quant;
            scanned_bv_valid = true;
            if (!scan.supported) return false;
            if (scan.saw_quant && (options_.produce_unsat_cores() || options_.produce_unsat_assumptions())) {
                return false;
            }
            return true;
        }
        if (!is_all && !is_fp_arith) return true;
        if (assertions_.empty() && assump_span.empty()) {
            return is_fp_arith;
        }
        auto scan = fp::scan_pure_bv_fp(assertions_, assump_span,
                                        /*allow_quant=*/true, /*allow_lambda=*/true);
        scanned_has_quant = scan.saw_quant;
        scanned_bv_valid = true;
        if (!scan.supported || !scan.saw_bv_or_fp) return false;
        if (scan.saw_quant && (options_.produce_unsat_cores() || options_.produce_unsat_assumptions())) {
            return false;
        }
        return true;
    };

    const bool pure_bv_or_fp = !bypass_quant_pre_engines && can_use_fast_bv() && all_logic_is_pure_bv();
    if (pure_bv_or_fp &&
        (bv_deferred_ || !assertions_.empty() ||
         theory_.logic().is_floating_point() || (has_assumptions && !assumptions.empty()))) {
        if (bv_theory_->cur_level() != assertion_marks_.size()) {
            bv_theory_->reset();
            for (size_t i = 0; i < assertion_marks_.size(); ++i) bv_theory_->push();
        }
        backend_.clear_unsat_core();
        backend_.clear_unsat_assump();
        backend_.clear_proof();
        const bool track_cores = options_.produce_unsat_cores();
        const bool track_assumps = options_.produce_unsat_assumptions();
        bool fell_back_to_sygus_inst = false;
        const bool try_bv_quant =
            theory_.logic().is_quantified() &&
            (!scanned_bv_valid || scanned_has_quant) &&
            bv::BvQuantSolver::can_handle(theory_, assertions_, assumptions);
        if (try_bv_quant) {
            bv::BvResult bqr;
            {
                auto st = stats_.scope_state(sid_.st_bv_quant);
                auto tm = stats_.scope_timer(sid_.time_bv_quant);
                bqr = bv_quant_->solve(assertions_, assertion_marks_, assertion_names_,
                                       assumptions, options_.sat_solver(),
                                       track_cores, track_assumps);
            }
            if (bqr == bv::BvResult::UNSAT) {
                last_result_ = LBool::UNSAT;
                if (track_cores) backend_.set_unsat_core(ActiveUnsatCoreBackend::BvQuant);
                if (track_assumps) backend_.set_unsat_assump(ActiveUnsatAssumpBackend::BvQuant);
                return LBool::UNSAT;
            }
            if (bqr == bv::BvResult::SAT) {
                last_result_ = LBool::SAT;
                backend_.set_model(ActiveModelBackend::BvQuant);
                model_valid_ = true;
                verify_active_model(has_assumptions, assumptions);
                return LBool::SAT;
            }
            if (bqr == bv::BvResult::UNKNOWN) {
                if (!timeout_.is_termination_requested() &&
                    (sygus_inst_setting == SygusInstSetting::AUTO ||
                     sygus_inst_setting == SygusInstSetting::ON)) {
                    bv_quant_->reset();
                    bv_theory_->reset();
                    activate_sygus_inst = true;
                    fell_back_to_sygus_inst = true;
                } else {
                    last_result_ = LBool::UNKNOWN;
                    reason_unknown_ = unknown_reason_from_timeout();
                    return LBool::UNKNOWN;
                }
            } else {
                bv_quant_->reset();
            }
        }
        if (!fell_back_to_sygus_inst) {
            bv_theory_->set_elim_bvudiv(options_.pp_elim_bvudiv());
            bv_theory_->set_sat_profile(options_.sat_profile());
            const bool want_lrat = (options_.proof_format() == "lrat") &&
                                   (options_.effective_proof_mode() != ProofMode::NONE) &&
                                   theory_.logic().name() == "QF_BV";
            bv_theory_->set_lrat_mode(want_lrat);
            bv::BvResult bvr;
            {
                auto st = stats_.scope_state(sid_.st_bv);
                auto tm = stats_.scope_timer(sid_.time_bv);
                bvr = bv_theory_->solve(assertions_, assertion_marks_, assertion_names_, assumptions,
                                        options_.sat_solver(), track_cores, track_assumps);
            }
            if (bvr == bv::BvResult::UNSAT) {
                last_result_ = LBool::UNSAT;
                if (track_cores) backend_.set_unsat_core(ActiveUnsatCoreBackend::FastBv);
                if (track_assumps) backend_.set_unsat_assump(ActiveUnsatAssumpBackend::FastBv);
                if (want_lrat && bv_theory_->lrat_mode()) {
                    backend_.set_proof(ActiveProofBackend::FastBvLrat);
                }
                if (backend_.is_proof(ActiveProofBackend::FastBvLrat) && options_.proof_check_mode()) {
                    verify_bv_lrat_proof();
                }
                return LBool::UNSAT;
            }
            if (bvr == bv::BvResult::SAT) {
                last_result_ = LBool::SAT;
                backend_.set_model(ActiveModelBackend::FastBv);
                model_valid_ = true;
                verify_active_model(has_assumptions, assumptions);
                return LBool::SAT;
            }
            if (bvr == bv::BvResult::UNKNOWN) {
                last_result_ = LBool::UNKNOWN;
                reason_unknown_ = unknown_reason_from_timeout();
                return LBool::UNKNOWN;
            }
            // UNSUPPORTED -> fall back cleanly to bv_to_int + DPLLEngine (after FP soundness guard)
            bv_theory_->reset();
        }
    } else if (bv_theory_ && bv_theory_->has_synced_state()) {
        bv_theory_->reset();
    }
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_diff_logic(
    bool has_assumptions,
    std::span<Term* const> assumptions) {
    // Fast path: incremental Floyd-Warshall for pure QF_IDL / QF_RDL
    // (supports push/pop, check-sat-assuming, and unsat assumptions; falls back on proofs/cores/interpolants/on_clause).
    if (!(options_.diff_logic_fast() && dl_solver_ && dl::DiffLogicSolver::can_handle(theory_) &&
          !on_clause_cb_ && !has_user_propagator() &&
          !options_.produce_proofs() && !options_.proof_check_mode() &&
          !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    backend_.clear_unsat_assump();
    dl_solver_->set_random_seed(static_cast<uint64_t>(options_.random_seed()));
    dl_solver_->set_resource_limit(options_.resource_limit() > 0
                                       ? static_cast<uint64_t>(options_.resource_limit())
                                       : 0ULL);
    dl_solver_->set_theory_aware_branching(options_.theory_aware_branching());
    {
        std::vector<Term*> dl_prefs;
        dl_prefs.reserve(preferred_formulas_.size() + initial_values_.size());
        for (Term* pf : preferred_formulas_) dl_prefs.push_back(pf);
        for (const auto& [var, val] : initial_values_) {
            if (var->sort()->real_sort()->is_bool_sort()) {
                dl_prefs.push_back(val == theory_.true_term() ? var : theory_.mk_not(var));
            } else {
                dl_prefs.push_back(theory_.mk_eq(var, val));
            }
        }
        dl_solver_->set_preferred_terms(dl_prefs);
    }
    const bool is_int_dl = (theory_.logic().name() == "QF_IDL");
    const bool track_assumps = options_.produce_unsat_assumptions();
    dl::DlResult dlr;
    {
        auto st = stats_.scope_state(sid_.st_dl);
        auto tm = stats_.scope_timer(sid_.time_dl);
        dlr = dl_solver_->solve(assertions_, assertion_marks_, assumptions, is_int_dl);
    }
    if (dlr == dl::DlResult::UNSAT) {
        last_result_ = LBool::UNSAT;
        if (track_assumps && has_assumptions) {
            backend_.set_unsat_assump(ActiveUnsatAssumpBackend::DiffLogic);
        }
        return LBool::UNSAT;
    }
    if (dlr == dl::DlResult::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::DiffLogic);
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
        return LBool::SAT;
    }
    if (dlr == dl::DlResult::UNKNOWN) {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = unknown_reason_from_timeout();
        return LBool::UNKNOWN;
    }
    dl_solver_->reset();
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_lra_qe(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool bypass_quant_pre_engines) {
    // Exact LRA quantifier elimination (handles nested/alternating ForAll/Exists in LRA/ALL).
    // Safe even when :produce-unsat-assumptions is enabled as long as no assumptions are passed.
    if (bypass_quant_pre_engines || has_user_propagator() ||
        stack_level_ != 0 || (has_assumptions && !assumptions.empty()) ||
        options_.produce_proofs() || options_.proof_check_mode() ||
        options_.produce_interpolants() || options_.produce_unsat_cores() ||
        options_.effective_proof_mode() != ProofMode::NONE) {
        return std::nullopt;
    }
    bool has_any_quant = false;
    for (Term* a : assertions_) {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{a};
        while (!stk.empty() && !has_any_quant) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_quantified()) { has_any_quant = true; break; }
            if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
            else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            } else if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
        if (has_any_quant) break;
    }
    if (!has_any_quant) return std::nullopt;

    bool any_changed = false;
    bool any_false = false;
    std::vector<Term*> qf_assertions;
    qf_assertions.reserve(assertions_.size());
    for (Term* a : assertions_) {
        bool ch = false;
        Term* qf = mbp::eliminate_lra_quantifiers(theory_, a, ch);
        if (ch) any_changed = true;
        if (qf == theory_.false_term()) { any_false = true; break; }
        if (qf != theory_.true_term()) qf_assertions.push_back(qf);
    }
    if (any_false) {
        last_result_ = LBool::UNSAT;
        return LBool::UNSAT;
    }
    if (any_changed) {
        auto saved_a = assertions_;
        auto saved_n = assertion_names_;
        auto saved_na = named_assertions_;
        init_engine();
        assertions_ = std::move(saved_a);
        assertion_names_ = std::move(saved_n);
        named_assertions_ = std::move(saved_na);
        core_deferred_ = false;
        core_preproc_applied_ = true;
        for (Term* qf : qf_assertions) {
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>("", qf);
            clausifier_->add_formula(qf, src);
        }
    }
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_nia_bv(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    int64_t max_budget_ms,
    int64_t timeout_div,
    bool require_no_callbacks,
    bool& attempted) {
    if (!nia_bv_solver_ ||
        stack_level_ != 0 || (has_assumptions && !assumptions.empty()) ||
        (require_no_callbacks && (on_clause_cb_ || has_user_propagator())) ||
        options_.produce_proofs() || options_.proof_check_mode() ||
        options_.produce_interpolants() || options_.produce_unsat_cores() ||
        options_.produce_unsat_assumptions() ||
        options_.effective_proof_mode() != ProofMode::NONE ||
        !nia::NiaBvApproxSolver::can_handle(theory_, assertions_, assumptions)) {
        return std::nullopt;
    }
    attempted = true;
    int64_t budget_ms = max_budget_ms;
    if (options_.timeout_ms() > 0) {
        budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(1, options_.timeout_ms() / timeout_div));
    }
    nia::NiaBvResult nr;
    {
        auto st = stats_.scope_state(sid_.st_nia_bv);
        auto tm = stats_.scope_timer(sid_.time_nia_bv);
        nr = nia_bv_solver_->solve(assertions_, options_.sat_solver(), budget_ms);
    }
    if (nr == nia::NiaBvResult::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::NiaBv);
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
        return LBool::SAT;
    }
    nia_bv_solver_->reset();
    return std::nullopt;
}

#ifdef HELIX_HAS_LIBPOLY
std::optional<LBool> HelixSolver::try_check_sat_mcsat(
    bool has_assumptions,
    std::span<Term* const> assumptions) {
    if (!(options_.mcsat_mode() != "off" && mcsat_bridge_ &&
          !on_clause_cb_ && !has_user_propagator() &&
          !options_.produce_proofs() && !options_.proof_check_mode() &&
          !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
          options_.effective_proof_mode() == ProofMode::NONE &&
          mcsat::HelixMcsatBridge::can_handle(theory_, assertions_, assumptions, options_.mcsat_mode()))) {
        return std::nullopt;
    }
    backend_.clear_unsat_assump();
    auto& mo = mcsat_bridge_->options();
    mo.na_mgcd = options_.mcsat_na_mgcd();
    mo.na_nlsat = options_.mcsat_na_nlsat();
    mo.na_bound = options_.mcsat_na_bound();
    mo.na_bound_min = static_cast<int32_t>(options_.mcsat_na_bound_min());
    mo.na_bound_max = static_cast<int32_t>(options_.mcsat_na_bound_max());
    mo.l2o = options_.mcsat_l2o();
    mo.partial_restart = options_.mcsat_partial_restart();
    mo.random_seed = static_cast<uint64_t>(options_.random_seed());
    mo.resource_limit = options_.resource_limit() > 0
                            ? static_cast<uint64_t>(options_.resource_limit())
                            : 0ULL;
    mcsat::BridgeResult mr;
    {
        auto st = stats_.scope_state(sid_.st_mcsat);
        auto tm = stats_.scope_timer(sid_.time_mcsat);
        mr = mcsat_bridge_->solve(assertions_, assertion_marks_, assumptions);
    }
    if (mr == mcsat::BridgeResult::UNSAT) {
        last_result_ = LBool::UNSAT;
        if (options_.produce_unsat_assumptions() && has_assumptions) {
            backend_.set_unsat_assump(ActiveUnsatAssumpBackend::Mcsat);
        }
        return LBool::UNSAT;
    }
    if (mr == mcsat::BridgeResult::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Mcsat);
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
        return LBool::SAT;
    }
    if (mr == mcsat::BridgeResult::UNKNOWN) {
        // In auto mode, if MCSAT aborted due to CAD projection complexity (not timeout/cancel/rlimit),
        // fall through to the CDCL(T) nonlinear solver (which combines Simplex, Groebner, ICP, and GCD).
        if (options_.mcsat_mode() == "auto" &&
            !timeout_.is_cancelled() && !timeout_.is_termination_requested() &&
            options_.resource_limit() == 0) {
            mcsat_bridge_->reset();
        } else {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = timeout_.is_cancelled() ? ReasonUnknown::CANCELLED
                              : (timeout_.is_termination_requested() ? ReasonUnknown::TIMEOUT
                                 : (options_.resource_limit() > 0 ? ReasonUnknown::RESOURCE_OUT
                                                                  : ReasonUnknown::INCOMPLETE));
            return LBool::UNKNOWN;
        }
    } else {
        mcsat_bridge_->reset();
    }
    return std::nullopt;
}
#endif

// =========================================================================
// Section 2: Pluggable Side Engines (Dispatched via SideEngineHooks)
//            (CHC, Opt, Induct, FMB, FO, EF, QSAT, SyGuS, Abduct, FindSynth)
// =========================================================================

bool HelixSolver::fo_supports_unsat_cores() noexcept {
    const auto& hooks = side_engine_hooks();
    return hooks.fo_supports_unsat_cores ? hooks.fo_supports_unsat_cores() : false;
}

bool HelixSolver::induct_supports_unsat_cores() noexcept {
    const auto& hooks = side_engine_hooks();
    return hooks.induct_supports_unsat_cores ? hooks.induct_supports_unsat_cores() : false;
}

// -------------------------------------------------------------------------
// CHC / Fixedpoint
// -------------------------------------------------------------------------

bool HelixSolver::can_use_chc() const {
    if (has_user_propagator()) return false;
    if (current_formula_features().has_special_relations) return false;
    if (!theory_.has_logic() || theory_.logic().name() != "HORN") return false;
    if (options_.produce_interpolants() || options_.produce_unsat_cores() ||
        options_.produce_unsat_assumptions()) {
        return false;
    }
    const bool wants_proof = options_.produce_proofs() ||
                             options_.effective_proof_mode() != ProofMode::NONE;
    if (wants_proof) {
        const std::string& pf = options_.proof_format();
        if (pf == "alethe" || pf == "lrat") {
            return false;
        }
    }
    return true;
}

void HelixSolver::replay_chc_deferred_to_clausifier() {
    if (!chc_deferred_) return;
    chc_deferred_ = false;
    std::vector<Term*> saved_assertions = assertions_;
    std::vector<std::string> saved_names = assertion_names_;
    std::vector<size_t> saved_marks = assertion_marks_;
    init_engine();
    size_t pos = 0;
    for (size_t lvl = 0; lvl <= saved_marks.size(); ++lvl) {
        size_t end = (lvl < saved_marks.size()) ? saved_marks[lvl] : saved_assertions.size();
        while (pos < end) {
            Term* t = saved_assertions[pos];
            const std::string& lbl = (pos < saved_names.size()) ? saved_names[pos] : std::string{};
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(lbl, t);
            clausifier_->add_formula(t, src);
            ++pos;
        }
        if (lvl < saved_marks.size()) {
            engine_->push();
            clausifier_->push();
            bv_theory_->push();
        }
    }
    if (!rec_fun_defs_.empty()) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> already(
            saved_assertions.begin(), saved_assertions.end());
        for (const RecFunDef& d : rec_fun_defs_) {
            if (!d.fn || !d.body) continue;
            std::vector<Term*> args(d.params.begin(), d.params.end());
            Term* lhs = args.empty() ? theory_.term(d.fn) : theory_.term(d.fn, args);
            Term* eq = theory_.mk_eq(lhs, d.body);
            Term* ax = d.params.empty() ? eq : static_cast<Term*>(theory_.forall(d.params, eq));
            if (already.insert(ax).second) {
                const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>("", ax);
                clausifier_->add_formula(ax, src);
            }
        }
    }
}

void HelixSolver::register_fp_rel(FunctionSymbol* fn) {
    ensure_logic();
    if (!fn) return;
    if (fp_rels_.insert(fn).second) {
        fp_rels_order_.push_back(fn);
    }
}

void HelixSolver::add_fp_rule(Term* rule, std::string_view name) {
    ensure_logic();
    if (!rule || !rule->sort()->is_bool_sort()) {
        throw SMTLIBException("Fixedpoint rule must have sort Bool");
    }
    if (options_.strict_logic_check()) {
        theory_.validate_term_for_logic(rule);
    }
    fp_rules_.push_back(FpRuleEntry{rule, std::string(name)});
    backend_.clear_all_active();
    model_valid_ = false;
    model_available_ = false;
    invalidate_abduct_and_find_synth();
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
}

void HelixSolver::record_fp_query(Term* query_term) {
    if (!query_term) return;
    fp_recorded_queries_.push_back(query_term);
}

LBool HelixSolver::fp_query(Term* query_term) {
    stats_.inc(sid_.check_sat_calls);
    auto wt = stats_.scope_timer(sid_.time_total);
    auto ct = stats_.scope_timer(sid_.cpu_time);
    ensure_logic();
    if (query_term && !query_term->sort()->is_bool_sort()) {
        throw SMTLIBException("Fixedpoint query must have sort Bool");
    }

    model_.reset();
    model_valid_ = false;
    model_available_ = false;
    timeout_core_model_solver_.reset();
    backend_.clear_all_active();
    backend_.last_was_chc_query = true;
    reason_unknown_ = ReasonUnknown::NONE;

    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    const auto& hooks = side_engine_hooks();
    if (!hooks.chc_solve) {
        throw UnsupportedOperationException("CHC engine is not registered");
    }

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> rec_ax_set(
        rec_fun_axioms_.begin(), rec_fun_axioms_.end());
    auto mentions_fp_rel = [&](const Term* root) -> bool {
        if (!root || fp_rels_.empty()) return false;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                if (fp_rels_.count(t->as_app()->function())) return true;
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            } else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            } else if (t->is_quantified()) {
                stk.push_back(t->as_quant()->subformula());
            } else if (t->is_annotated()) {
                stk.push_back(t->as_annot()->subterm());
            } else if (t->is_lambda()) {
                stk.push_back(t->as_lambda()->subterm());
            } else if (t->is_match()) {
                stk.push_back(t->as_match()->data_term());
                for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
            }
        }
        return false;
    };
    std::vector<Term*> all_assertions;
    all_assertions.reserve(fp_rules_.size() + assertions_.size() + 1);
    for (const auto& re : fp_rules_) all_assertions.push_back(re.term);
    for (Term* a : assertions_) {
        if (!a || rec_ax_set.count(a)) continue;
        if (fp_rules_.empty() || mentions_fp_rel(a)) {
            all_assertions.push_back(a);
        }
    }
    if (query_term) {
        // Peel top-level existential quantifiers (alpha-freshening their bound vars) so both
        // relational and relation-free existential queries lower to quantifier-free Horn query clauses.
        Term* q_body = strip_annotations(query_term);
        while (q_body && q_body->is_quantified() && q_body->as_quant()->is_exists()) {
            auto* ex = q_body->as_quant();
            std::unordered_map<TermVariable*, Term*> subst;
            subst.reserve(ex->variables().size() * 2 + 1);
            for (TermVariable* v : ex->variables()) {
                subst[v] = theory_.create_fresh_term_variable(v->name(), v->sort());
            }
            q_body = strip_annotations(substitute_term(theory_, ex->subformula(), subst));
        }
        Term* q_clause = theory_.mk_implies(q_body, theory_.false_term());
        all_assertions.push_back(q_clause);
    }

    ChcHookResult cr = hooks.chc_solve(
        chc_solver_, theory_, options_, all_assertions, fp_rels_, rec_fun_defs_,
        &timeout_, &stats_, sid_.st_chc, sid_.time_chc);
    if (!cr.parsed) {
        options_.logger().debug("Fixedpoint query parse failed: " + cr.parse_error);
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return record_check_sat_result(LBool::UNKNOWN);
    }
    if (cr.status == LBool::SAT) {
        // CHC SAT => invariants exist => query unreachable => Fixedpoint UNSAT
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Chc);
        model_valid_ = true;
        return record_check_sat_result(LBool::UNSAT);
    }
    if (cr.status == LBool::UNSAT) {
        // CHC UNSAT => counterexample exists => query reachable => Fixedpoint SAT
        last_result_ = LBool::UNSAT;
        return record_check_sat_result(LBool::SAT);
    }
    last_result_ = LBool::UNKNOWN;
    if (timeout_.is_cancelled()) reason_unknown_ = ReasonUnknown::CANCELLED;
    else if (timeout_.is_termination_requested()) reason_unknown_ = ReasonUnknown::TIMEOUT;
    else reason_unknown_ = ReasonUnknown::INCOMPLETE;
    return record_check_sat_result(LBool::UNKNOWN);
}

std::optional<LBool> HelixSolver::try_check_sat_chc(
    bool has_assumptions,
    std::span<Term* const> assumptions) {
    const auto& hooks = side_engine_hooks();
    if (!hooks.chc_solve || !can_use_chc() || has_objectives()) {
        return std::nullopt;
    }
    std::vector<Term*> all_a = assertions_;
    if (has_assumptions && !assumptions.empty()) {
        all_a.insert(all_a.end(), assumptions.begin(), assumptions.end());
    }
    static const std::unordered_set<FunctionSymbol*> kEmptyRels;
    ChcHookResult cr = hooks.chc_solve(
        chc_solver_, theory_, options_, all_a, kEmptyRels, rec_fun_defs_,
        &timeout_, &stats_, sid_.st_chc, sid_.time_chc);
    if (!cr.parsed) {
        options_.logger().debug("CHC parse failed: " + cr.parse_error);
        if (!rec_fun_defs_.empty()) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
            backend_.last_was_chc_query = true;
            return LBool::UNKNOWN;
        }
        return std::nullopt;
    }
    if (cr.status == LBool::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Chc);
        backend_.last_was_chc_query = true;
        model_valid_ = true;
        return LBool::SAT;
    }
    if (cr.status == LBool::UNSAT) {
        last_result_ = LBool::UNSAT;
        if (cr.has_proof) {
            backend_.set_proof(ActiveProofBackend::Chc);
        }
        backend_.last_was_chc_query = true;
        return LBool::UNSAT;
    }
    options_.logger().debug("CHC returned unknown: " + cr.reason_unknown +
                            " (refinements=" + std::to_string(cr.cegar_refinements) +
                            ", preds=" + std::to_string(cr.cegar_preds) +
                            ", spacer_lemmas=" + std::to_string(cr.spacer_lemmas) + ")");
    // Fall through to CDCL(T) when input isn't relational Horn clauses (parse error,
    // quantified background constraints, or zero relation symbols) and no define-fun-rec
    // definitions were withheld from assertions; otherwise return UNKNOWN.
    if (!rec_fun_defs_.empty() ||
        (!cr.no_rels &&
         cr.reason_unknown.find("Non-Horn") == std::string::npos &&
         cr.reason_unknown.find("parse-error") == std::string::npos &&
         cr.reason_unknown.find("quantified-constraint") == std::string::npos)) {
        last_result_ = LBool::UNKNOWN;
        backend_.last_was_chc_query = true;
        if (timeout_.is_cancelled()) reason_unknown_ = ReasonUnknown::CANCELLED;
        else if (timeout_.is_termination_requested()) reason_unknown_ = ReasonUnknown::TIMEOUT;
        else reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }
    return std::nullopt;
}

// -------------------------------------------------------------------------
// Optimization Modulo Theories (OMT / MaxSMT)
// -------------------------------------------------------------------------

void HelixSolver::ensure_opt_ctx() {
    if (opt_ctx_) return;
    const auto& hooks = side_engine_hooks();
    if (!hooks.opt_create) {
        throw UnsupportedOperationException("Opt engine is not registered");
    }
    hooks.opt_create(opt_ctx_, theory_);
    const bool track_opt_cores = options_.produce_unsat_cores();
    size_t pos = 0;
    size_t iv_pos = 0;
    for (size_t lvl = 0; lvl <= stack_level_; ++lvl) {
        size_t end = (lvl < assertion_marks_.size()) ? assertion_marks_[lvl] : assertions_.size();
        while (pos < end) {
            Term* a = assertions_[pos];
            const std::string& lbl = (pos < assertion_names_.size()) ? assertion_names_[pos] : std::string{};
            if (track_opt_cores && !lbl.empty()) {
                Term* lt = theory_.term(
                    theory_.get_or_create_instantiated_fun(lbl, {}, {}, theory_.bool_sort(), 0));
                hooks.opt_add_hard(opt_ctx_, a, lt);
            } else {
                hooks.opt_add_hard(opt_ctx_, a, nullptr);
            }
            ++pos;
        }
        size_t iv_end = (lvl < initial_value_marks_.size()) ? initial_value_marks_[lvl] : initial_values_.size();
        while (iv_pos < iv_end) {
            hooks.opt_set_initial_value(opt_ctx_, initial_values_[iv_pos].first, initial_values_[iv_pos].second);
            ++iv_pos;
        }
        if (lvl < stack_level_) hooks.opt_push(opt_ctx_);
    }
}

void HelixSolver::assert_soft(Term* term, const Rational& weight, std::string_view id) {
    ensure_logic();
    ensure_opt_ctx();
    side_engine_hooks().opt_add_soft(opt_ctx_, term, weight, id);
    backend_.clear_all_active();
    model_available_ = false;
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
}

unsigned HelixSolver::maximize(Term* term) {
    ensure_logic();
    ensure_opt_ctx();
    backend_.clear_all_active();
    model_available_ = false;
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
    return side_engine_hooks().opt_add_objective(opt_ctx_, term, true);
}

unsigned HelixSolver::minimize(Term* term) {
    ensure_logic();
    ensure_opt_ctx();
    backend_.clear_all_active();
    model_available_ = false;
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
    return side_engine_hooks().opt_add_objective(opt_ctx_, term, false);
}

std::string HelixSolver::get_objectives() const {
    const auto& hooks = side_engine_hooks();
    if (!opt_ctx_ || !hooks.opt_display_assignment) return "(objectives\n)\n";
    return hooks.opt_display_assignment(opt_ctx_);
}

bool HelixSolver::has_objectives() const noexcept {
    const auto& hooks = side_engine_hooks();
    return opt_ctx_ && hooks.opt_num_objectives && hooks.opt_num_objectives(opt_ctx_) > 0;
}

std::optional<LBool> HelixSolver::try_check_sat_opt(
    bool has_assumptions,
    std::span<Term* const> assumptions) {
    const auto& hooks = side_engine_hooks();
    if (!hooks.opt_optimize || !has_objectives()) {
        return std::nullopt;
    }
    const bool track_opt_cores = options_.produce_unsat_cores() && !named_assertions_.empty();
    OptSolveResult ores = hooks.opt_optimize(opt_ctx_, theory_, options_, assumptions);
    LBool r = ores.status;
    last_result_ = r;
    if (r == LBool::SAT) {
        if (ores.model_available) {
            backend_.set_model(ActiveModelBackend::Opt);
            model_valid_ = true;
            verify_active_model(has_assumptions, assumptions);
        } else {
            backend_.set_model(ActiveModelBackend::FoSatNoModel);
        }
    } else if (r == LBool::UNSAT) {
        if (track_opt_cores) backend_.set_unsat_core(ActiveUnsatCoreBackend::Opt);
        if (has_assumptions && options_.produce_unsat_assumptions()) {
            backend_.set_unsat_assump(ActiveUnsatAssumpBackend::Opt);
        }
    } else if (r == LBool::UNKNOWN) {
        if (ores.model_available) {
            backend_.set_model(ActiveModelBackend::Opt);
            model_valid_ = true;
        } else {
            backend_.set_model(ActiveModelBackend::FoSatNoModel);
        }
        const std::string& ru = ores.reason_unknown;
        if (ru.find("rlimit") != std::string::npos ||
            ru.find("resource") != std::string::npos) {
            reason_unknown_ = ReasonUnknown::RESOURCE_OUT;
        } else if (ru.find("timeout") != std::string::npos) {
            reason_unknown_ = (options_.resource_limit() > 0 &&
                               options_.timeout_ms() <= 0 &&
                               !timeout_.is_termination_requested())
                                  ? ReasonUnknown::RESOURCE_OUT
                                  : ReasonUnknown::TIMEOUT;
        } else if (ru.find("cancel") != std::string::npos) {
            reason_unknown_ = ReasonUnknown::CANCELLED;
        } else if (ru.find("memout") != std::string::npos) {
            reason_unknown_ = ReasonUnknown::MEMOUT;
        } else if (ru.find("crash") != std::string::npos) {
            reason_unknown_ = ReasonUnknown::CRASHED;
        } else if (timeout_.is_cancelled()) {
            reason_unknown_ = ReasonUnknown::CANCELLED;
        } else if (timeout_.is_termination_requested()) {
            reason_unknown_ = unknown_reason_from_timeout();
        } else {
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
        }
    }
    return r;
}

// -------------------------------------------------------------------------
// Induct, FMB, FO Superposition, EF, QSAT Dispatch Helpers
// -------------------------------------------------------------------------

std::optional<LBool> HelixSolver::try_check_sat_induct(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool formula_has_quant) {
    // Black-box structural/integer induction (:induct-mode = off|try|only, default OFF).
    // Strictly UNSAT-only and skipped when proofs/interpolants/push-pop/assumptions are active
    // (or when :produce-unsat-cores is active without InductSolver::used_assertion_indices()).
    const auto& hooks = side_engine_hooks();
    if (!hooks.induct_solve) return std::nullopt;
    const SideEngineMode induct_mode = options_.induct_mode();
    const bool induct_cores_ok = !options_.produce_unsat_cores() || induct_supports_unsat_cores();
    if (!(induct_mode != SideEngineMode::OFF &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          (formula_has_quant || !rec_fun_defs_.empty()) &&
          induct_cores_ok &&
          !options_.produce_proofs() &&
          !options_.produce_interpolants() && !options_.proof_check_mode() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    InductSolveResult ires = hooks.induct_solve(
        induct_solver_, *this, assertions_, rec_fun_defs_, rec_fun_axioms_, &timeout_,
        tptp_proof_trace_, options_.produce_unsat_cores());
    if (ires.status == LBool::UNSAT) {
        last_result_ = LBool::UNSAT;
        backend_.set_proof(ActiveProofBackend::InductTstp);
        reason_unknown_ = ReasonUnknown::NONE;
        if (options_.produce_unsat_cores() && ires.has_used_indices) {
            backend_.set_side_engine_unsat_core(
                ActiveUnsatCoreBackend::Induct,
                collect_unsat_core_names_from_indices(ires.used_assertion_indices));
        }
        return LBool::UNSAT;
    }
    if (induct_mode == SideEngineMode::ONLY) {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_termination_requested()
                              ? unknown_reason_from_timeout()
                              : ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_fmb(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool formula_has_quant) {
    // Standalone Finite Model Builder (:fmb-mode = off|try|only, default OFF).
    // Strictly SAT-only with exhaustive verification against all original assertions.
    // Skipped when proofs/interpolants/push-pop/assumptions/user-propagator are active.
    const auto& hooks = side_engine_hooks();
    if (!hooks.fmb_solve) return std::nullopt;
    const SideEngineMode fmb_mode = options_.fmb_mode();
    if (!(fmb_mode != SideEngineMode::OFF &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          formula_has_quant && !has_user_propagator() &&
          rec_fun_defs_.size() == rec_fun_axioms_.size() &&
          !options_.produce_proofs() &&
          !options_.produce_interpolants() && !options_.proof_check_mode() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    LBool fmb_res = hooks.fmb_solve(fmb_solver_, theory_, assertions_, &timeout_);
    if (fmb_res == LBool::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Fmb);
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
        return LBool::SAT;
    }
    if (fmb_mode == SideEngineMode::ONLY) {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_termination_requested()
                              ? unknown_reason_from_timeout()
                              : ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_fo(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool formula_has_quant) {
    // Standalone First-Order Superposition + AVATAR (:fo-sup-mode = off|try|only, default OFF).
    // Strictly UNSAT-only (unless tptp_allow_fo_sat_) and skipped when proofs/interpolants/push-pop/assumptions
    // are active (or when :produce-unsat-cores is active without FoSolver::used_assertion_indices()).
    const auto& hooks = side_engine_hooks();
    if (!hooks.fo_solve) return std::nullopt;
    const SideEngineMode fo_mode = options_.fo_sup_mode();
    const bool fo_cores_ok = !options_.produce_unsat_cores() || fo_supports_unsat_cores();
    if (!(fo_mode != SideEngineMode::OFF &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          formula_has_quant &&
          fo_cores_ok &&
          !options_.produce_proofs() &&
          !options_.produce_interpolants() && !options_.proof_check_mode() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    const bool allow_fo_sat =
        tptp_allow_fo_sat_ &&
        !options_.produce_models() &&
        !options_.model_check_mode() &&
        !options_.produce_assignments();
    FoSolveResult fres = hooks.fo_solve(
        fo_solver_, theory_, assertions_, options_.fo_sine(), &timeout_,
        tptp_proof_trace_, allow_fo_sat, options_.produce_unsat_cores());
    if (fres.status == LBool::UNSAT) {
        last_result_ = LBool::UNSAT;
        backend_.set_proof(ActiveProofBackend::FoTstp);
        reason_unknown_ = ReasonUnknown::NONE;
        if (options_.produce_unsat_cores() && fres.has_used_indices) {
            backend_.set_side_engine_unsat_core(
                ActiveUnsatCoreBackend::Fo,
                collect_unsat_core_names_from_indices(fres.used_assertion_indices));
        }
        return LBool::UNSAT;
    }
    if (fres.status == LBool::SAT && allow_fo_sat) {
        last_result_ = LBool::SAT;
        reason_unknown_ = ReasonUnknown::NONE;
        model_valid_ = false;
        model_available_ = false;
        backend_.set_model(ActiveModelBackend::FoSatNoModel);
        return LBool::SAT;
    }
    if (fo_mode == SideEngineMode::ONLY) {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_termination_requested()
                              ? unknown_reason_from_timeout()
                              : ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_ef(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool bypass_quant_pre_engines,
    SygusInstSetting sygus_inst_setting,
    bool& activate_sygus_inst) {
    // Tier 2 fast path: Exists-Forall CEGAR solver with MBP generalization (non-proof/non-core/level-0).
    const auto& hooks = side_engine_hooks();
    if (!(!bypass_quant_pre_engines && options_.ef_solver() != "off" &&
          hooks.ef_can_handle && hooks.ef_solve &&
          hooks.ef_can_handle(theory_) &&
          !has_user_propagator() &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          !options_.produce_proofs() && !options_.proof_check_mode() &&
          !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
          !options_.produce_unsat_assumptions() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    SideSolveStatus efr;
    {
        auto st = stats_.scope_state(sid_.st_ef);
        auto tm = stats_.scope_timer(sid_.time_ef);
        efr = hooks.ef_solve(ef_solver_, theory_, options_.logger(), &timeout_,
                             assertions_, options_.ef_gen_mode());
    }
    if (efr == SideSolveStatus::UNSAT) {
        last_result_ = LBool::UNSAT;
        return LBool::UNSAT;
    }
    if (efr == SideSolveStatus::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Ef);
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
        return LBool::SAT;
    }
    if (efr == SideSolveStatus::UNKNOWN && options_.ef_solver() == "on") {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_cancelled() ? ReasonUnknown::CANCELLED
                          : (timeout_.is_termination_requested() ? ReasonUnknown::TIMEOUT
                                                                 : ReasonUnknown::INCOMPLETE);
        return LBool::UNKNOWN;
    }
    if (efr == SideSolveStatus::UNKNOWN && !timeout_.is_termination_requested() &&
        (sygus_inst_setting == SygusInstSetting::AUTO ||
         sygus_inst_setting == SygusInstSetting::ON)) {
        activate_sygus_inst = true;
    }
    if (hooks.ef_reset && ef_solver_) hooks.ef_reset(ef_solver_);
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_qsat(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool bypass_quant_pre_engines) {
    // Tier 2B: Game-theoretic arbitrary-alternation QSAT solver powered by multi-theory MBP!
    const auto& hooks = side_engine_hooks();
    if (!(!bypass_quant_pre_engines && options_.qsat_solver() != "off" &&
          hooks.qsat_can_handle && hooks.qsat_solve &&
          hooks.qsat_can_handle(theory_) &&
          !has_user_propagator() &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          !options_.produce_proofs() && !options_.proof_check_mode() &&
          !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
          !options_.produce_unsat_assumptions() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    SideSolveStatus qr;
    {
        auto st = stats_.scope_state(sid_.st_ef);
        auto tm = stats_.scope_timer(sid_.time_ef);
        const uint32_t qsat_iters = (options_.qsat_solver() == "on") ? 256u : 64u;
        qr = hooks.qsat_solve(qsat_solver_, theory_, options_.logger(), &timeout_,
                              assertions_, qsat_iters, options_.sat_solver());
    }
    if (qr == SideSolveStatus::UNSAT) {
        last_result_ = LBool::UNSAT;
        return LBool::UNSAT;
    }
    if (qr == SideSolveStatus::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Qsat);
        model_valid_ = true;
        return LBool::SAT;
    }
    if (qr == SideSolveStatus::UNKNOWN && options_.qsat_solver() == "on") {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_cancelled() ? ReasonUnknown::CANCELLED
                          : (timeout_.is_termination_requested() ? ReasonUnknown::TIMEOUT
                                                                 : ReasonUnknown::INCOMPLETE);
        return LBool::UNKNOWN;
    }
    if (hooks.qsat_reset && qsat_solver_) hooks.qsat_reset(qsat_solver_);
    return std::nullopt;
}

// -------------------------------------------------------------------------
// SyGuS-Inference, SyGuS, Abduction, and FindSynth Script Overrides
// -------------------------------------------------------------------------

void HelixSolver::invalidate_abduct_and_find_synth() noexcept {
    abduct_solver_.reset();
    find_synth_solver_.reset();
}

bool HelixSolver::try_sygus_inference(std::span<Term* const> all_assertions, int64_t budget_ms) {
    if (all_assertions.empty()) return false;
    if (timeout_.is_termination_requested()) return false;

    const auto& hooks = side_engine_hooks();
    if (!hooks.sygus_inf_try) return false;

    std::vector<SygusInfModelEntry> entries;
    if (!hooks.sygus_inf_try(theory_, options_, &timeout_, all_assertions, rec_fun_axioms_,
                             budget_ms, entries)) {
        return false;
    }

    backend_.set_sygus_inf_model(std::move(entries));
    last_result_ = LBool::SAT;
    model_valid_ = true;
    return true;
}

bool HelixSolver::try_check_sat_sygus_inf_pre(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool formula_has_quant,
    std::vector<Term*>& sygus_inf_assertions) {
    // SyGuS Inference (:sygus-inference = off|try|on):
    // Prove SAT for quantified formulas containing free uninterpreted functions by
    // synthesizing and strictly verifying closed-form definitions.
    const SygusInferenceMode sygus_inf_mode = options_.sygus_inference();
    if (sygus_inf_mode == SygusInferenceMode::OFF || !formula_has_quant) {
        return false;
    }
    sygus_inf_assertions = assertions_;
    if (has_assumptions && !assumptions.empty()) {
        for (Term* a : assumptions) {
            if (options_.strict_logic_check()) {
                theory_.validate_term_for_logic(a);
            }
            sygus_inf_assertions.push_back(a);
        }
    }
    int64_t pre_budget_ms = (sygus_inf_mode == SygusInferenceMode::ON) ? 2500 : 600;
    if (options_.timeout_ms() > 0) {
        pre_budget_ms = std::min<int64_t>(pre_budget_ms, std::max<int64_t>(50, timeout_.remaining_ms()));
    }
    return try_sygus_inference(sygus_inf_assertions, pre_budget_ms);
}

bool HelixSolver::try_check_sat_sygus_inf_fallback(
    bool formula_has_quant,
    const std::vector<Term*>& sygus_inf_assertions) {
    // Fallback SyGuS inference attempt in :sygus-inference=try mode when normal solving
    // returned UNKNOWN (and timeout/cancellation was not triggered).
    if (options_.sygus_inference() != SygusInferenceMode::TRY ||
        !formula_has_quant || sygus_inf_assertions.empty() ||
        timeout_.is_termination_requested()) {
        return false;
    }
    int64_t fb_budget_ms = 2000;
    if (options_.timeout_ms() > 0) {
        fb_budget_ms = std::min<int64_t>(fb_budget_ms, std::max<int64_t>(50, timeout_.remaining_ms()));
    }
    return try_sygus_inference(sygus_inf_assertions, fb_budget_ms);
}

void HelixSolver::ensure_sygus_solver_slot() {
    ensure_logic();
    const auto& hooks = side_engine_hooks();
    if (!hooks.sygus_ensure) {
        throw UnsupportedOperationException("SyGuS engine is not registered");
    }
    hooks.sygus_ensure(sygus_solver_, theory_, options_, &timeout_, stack_level_);
}

void HelixSolver::synth_fun(std::string_view name,
                            std::span<TermVariable* const> params,
                            Sort* ret_sort,
                            const sygus::SygusGrammar* grammar) {
    // SygusSolver::synth_fun declares `fn` directly on `theory_`, bypassing `strict_logic_check_`
    // UF restrictions so non-UF SyGuS logics (LIA, BV, SLIA, QF_LIA, QF_BV, ...) work seamlessly.
    ensure_sygus_solver_slot();
    side_engine_hooks().sygus_synth_fun(sygus_solver_, name, params, ret_sort, grammar);
}

void HelixSolver::synth_inv(std::string_view name,
                            std::span<TermVariable* const> params,
                            const sygus::SygusGrammar* grammar) {
    ensure_sygus_solver_slot();
    side_engine_hooks().sygus_synth_inv(sygus_solver_, name, params, grammar);
}

void HelixSolver::declare_sygus_var(TermVariable* var) {
    ensure_sygus_solver_slot();
    side_engine_hooks().sygus_declare_var(sygus_solver_, var);
}

void HelixSolver::add_sygus_constraint(Term* constraint) {
    if (constraint && theory_.has_defined_funs()) {
        constraint = expand_definitions(theory_, constraint);
    }
    ensure_sygus_solver_slot();
    side_engine_hooks().sygus_add_constraint(sygus_solver_, constraint);
}

void HelixSolver::add_sygus_assume(Term* assumption) {
    if (assumption && theory_.has_defined_funs()) {
        assumption = expand_definitions(theory_, assumption);
    }
    ensure_sygus_solver_slot();
    side_engine_hooks().sygus_add_assume(sygus_solver_, assumption);
}

void HelixSolver::add_inv_constraint(FunctionSymbol* inv_fn,
                                     FunctionSymbol* pre_fn,
                                     FunctionSymbol* trans_fn,
                                     FunctionSymbol* post_fn) {
    ensure_sygus_solver_slot();
    side_engine_hooks().sygus_add_inv_constraint(sygus_solver_, inv_fn, pre_fn, trans_fn, post_fn);
}

void HelixSolver::set_sygus_feature(std::string_view feature, bool enabled) {
    ensure_sygus_solver_slot();
    if (!side_engine_hooks().sygus_set_feature(sygus_solver_, feature, enabled)) {
        throw UnsupportedOperationException("Unsupported SyGuS feature: " + std::string(feature));
    }
}

SynthResult HelixSolver::check_synth() {
    ensure_sygus_solver_slot();
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    std::vector<Term*> all_axioms;
    std::span<Term* const> axiom_span;
    if (rec_fun_axioms_.size() == rec_fun_defs_.size()) {
        axiom_span = rec_fun_axioms_;
    } else {
        all_axioms = rec_fun_axioms_;
        for (size_t i = rec_fun_axioms_.size(); i < rec_fun_defs_.size(); ++i) {
            const auto& d = rec_fun_defs_[i];
            std::vector<Term*> args(d.params.begin(), d.params.end());
            Term* lhs = args.empty() ? theory_.term(d.fn) : theory_.term(d.fn, args);
            Term* eq = theory_.mk_eq(lhs, d.body);
            all_axioms.push_back(d.params.empty() ? eq : static_cast<Term*>(theory_.forall(d.params, eq)));
        }
        axiom_span = all_axioms;
    }

    SynthResult res = side_engine_hooks().sygus_check_synth(
        sygus_solver_, &timeout_, axiom_span, /*next=*/false);
    if (res.status == SynthStatus::UNKNOWN) {
        reason_unknown_ = unknown_reason_from_timeout();
        if (reason_unknown_ == ReasonUnknown::NONE) {
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
        }
    }
    return res;
}

SynthResult HelixSolver::check_synth_next() {
    ensure_sygus_solver_slot();
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    std::vector<Term*> all_axioms;
    std::span<Term* const> axiom_span;
    if (rec_fun_axioms_.size() == rec_fun_defs_.size()) {
        axiom_span = rec_fun_axioms_;
    } else {
        all_axioms = rec_fun_axioms_;
        for (size_t i = rec_fun_axioms_.size(); i < rec_fun_defs_.size(); ++i) {
            const auto& d = rec_fun_defs_[i];
            std::vector<Term*> args(d.params.begin(), d.params.end());
            Term* lhs = args.empty() ? theory_.term(d.fn) : theory_.term(d.fn, args);
            Term* eq = theory_.mk_eq(lhs, d.body);
            all_axioms.push_back(d.params.empty() ? eq : static_cast<Term*>(theory_.forall(d.params, eq)));
        }
        axiom_span = all_axioms;
    }

    SynthResult res = side_engine_hooks().sygus_check_synth(
        sygus_solver_, &timeout_, axiom_span, /*next=*/true);
    if (res.status == SynthStatus::UNKNOWN) {
        reason_unknown_ = unknown_reason_from_timeout();
        if (reason_unknown_ == ReasonUnknown::NONE) {
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
        }
    }
    return res;
}

AbductResult HelixSolver::get_abduct(std::string_view name,
                                     Term* goal,
                                     const sygus::SygusGrammar* grammar) {
    ensure_logic();
    const auto& hooks = side_engine_hooks();
    if (!hooks.abduct_get) {
        throw UnsupportedOperationException("SyGuS abduction engine is not registered");
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    AbductResult res = hooks.abduct_get(
        abduct_solver_, theory_, options_,
        sygus_filter_sol_explicit_, sygus_grammar_use_disj_explicit_,
        &timeout_, name, assertions_, goal, grammar);
    if (res.status == LBool::UNKNOWN) {
        reason_unknown_ = unknown_reason_from_timeout();
        if (reason_unknown_ == ReasonUnknown::NONE) {
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
        }
    }
    return res;
}

AbductResult HelixSolver::get_abduct_next() {
    ensure_logic();
    const auto& hooks = side_engine_hooks();
    if (!abduct_solver_ || !hooks.abduct_get_next) {
        return AbductResult{LBool::UNSAT, "", nullptr};
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    AbductResult res = hooks.abduct_get_next(abduct_solver_);
    if (res.status == LBool::UNKNOWN) {
        reason_unknown_ = unknown_reason_from_timeout();
        if (reason_unknown_ == ReasonUnknown::NONE) {
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
        }
    }
    return res;
}

Term* HelixSolver::find_synth(std::string_view target,
                              const sygus::SygusGrammar* grammar) {
    ensure_logic();
    const auto& hooks = side_engine_hooks();
    if (!hooks.find_synth_run) {
        throw UnsupportedOperationException("FindSynth engine is not registered");
    }
    if (hooks.find_synth_valid_target && !hooks.find_synth_valid_target(target)) {
        throw SMTLIBException("Invalid find-synth target: " + std::string(target));
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    return hooks.find_synth_run(
        find_synth_solver_, theory_, options_, &timeout_, target, grammar, assertions_);
}

Term* HelixSolver::find_synth_next() {
    ensure_logic();
    const auto& hooks = side_engine_hooks();
    if (!find_synth_solver_ || !hooks.find_synth_next) {
        return nullptr;
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());
    return hooks.find_synth_next(find_synth_solver_);
}

} // namespace helix
