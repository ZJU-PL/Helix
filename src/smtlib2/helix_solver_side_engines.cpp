#include "smtlib2/helix_solver.hpp"
#include "chc/chc_parser.hpp"
#include "chc/chc_solver.hpp"
#include "fmb/fmb_solver.hpp"
#include "fo/fo_solver.hpp"
#include "induct/induct_solver.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_parse.hpp"
#include "sygus/find_synth.hpp"
#include "sygus/sygus_abduct.hpp"
#include "sygus/sygus_inference.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_solver.hpp"
#include "theory/fp/fp_rewriter.hpp"

#include <concepts>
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
    auto all_logic_is_pure_bv = [&]() -> bool {
        const Logics& lg = theory_.logic();
        const bool is_all = (lg.name() == "ALL");
        const bool is_fp_arith = (!is_all && lg.is_floating_point() && lg.is_arithmetic());
        if (!is_all && !is_fp_arith) return true;
        if (assertions_.empty() && (!has_assumptions || assumptions.empty())) {
            return is_fp_arith;
        }
        std::span<Term* const> assump_span = has_assumptions ? assumptions : std::span<Term* const>{};
        auto scan = fp::scan_pure_bv_fp(assertions_, assump_span,
                                        /*allow_quant=*/true, /*allow_lambda=*/true);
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
        if (theory_.logic().is_quantified() &&
            bv::BvQuantSolver::can_handle(theory_, assertions_, assumptions)) {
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
// Section 2: Pluggable Side Engines (Stage 2 SideEngineHooks Boundary)
//            (CHC, Opt, Induct, FMB, FO, EF, QSAT, SyGuS, Abduct, FindSynth)
// =========================================================================

namespace {

template <typename T>
concept HasUsedAssertionIndices = requires(const T& s) {
    { std::span<const uint32_t>(s.used_assertion_indices()) };
};

template <typename SolverT>
bool extract_side_engine_used_indices(const SolverT& s, std::vector<uint32_t>& out) {
    if constexpr (HasUsedAssertionIndices<SolverT>) {
        const auto& idx = s.used_assertion_indices();
        out.assign(idx.begin(), idx.end());
        return true;
    } else {
        (void)s;
        out.clear();
        return false;
    }
}

template <typename SolverT>
void configure_side_engine_proof_trace(SolverT& s, bool enable) {
    if constexpr (requires(SolverT& x, bool b) { x.config().enable_proof_trace = b; }) {
        s.config().enable_proof_trace = enable;
    } else {
        (void)s;
        (void)enable;
    }
}

template <typename ConfigT>
void configure_fo_allow_sat(ConfigT& cfg, bool enable) noexcept {
    if constexpr (requires(ConfigT& c) { c.allow_sat_on_complete_saturation = true; }) {
        cfg.allow_sat_on_complete_saturation = enable;
    } else {
        (void)cfg;
        (void)enable;
    }
}

sygus::RewriteLevel map_sygus_rewriter_mode(SygusRewriterMode mode) noexcept {
    switch (mode) {
        case SygusRewriterMode::NONE:     return sygus::RewriteLevel::NONE;
        case SygusRewriterMode::BASIC:    return sygus::RewriteLevel::BASIC;
        case SygusRewriterMode::EXTENDED: return sygus::RewriteLevel::EXTENDED;
    }
    return sygus::RewriteLevel::EXTENDED;
}

} // namespace

bool HelixSolver::fo_supports_unsat_cores() noexcept {
    return HasUsedAssertionIndices<fo::FoSolver>;
}

bool HelixSolver::induct_supports_unsat_cores() noexcept {
    return HasUsedAssertionIndices<induct::InductSolver>;
}

// -------------------------------------------------------------------------
// CHC / Fixedpoint
// -------------------------------------------------------------------------

bool HelixSolver::can_use_chc() const {
    if (has_user_propagator()) return false;
    if (!theory_.has_logic() || theory_.logic().name() != "HORN") return false;
    if (options_.produce_proofs() || options_.proof_check_mode() ||
        options_.produce_interpolants() || options_.produce_unsat_cores() ||
        options_.produce_unsat_assumptions() ||
        options_.effective_proof_mode() != ProofMode::NONE) {
        return false;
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

    if (!chc_solver_) {
        chc_solver_ = std::make_unique<chc::ChcSolver>(theory_);
    }
    chc_solver_->params() = chc::ChcParams::from_option_map(options_);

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

    chc::ChcParseResult pr = chc::ChcParser::parse_assertions(
        theory_, all_assertions, fp_rels_, rec_fun_defs_);
    if (!pr.ok || !pr.problem) {
        options_.logger().debug("Fixedpoint query parse failed: " + pr.error);
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return record_check_sat_result(LBool::UNKNOWN);
    }

    chc::ChcSolveResult cr;
    {
        auto st = stats_.scope_state(sid_.st_chc);
        auto tm = stats_.scope_timer(sid_.time_chc);
        cr = chc_solver_->solve_problem(*pr.problem, &timeout_);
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
    if (!(can_use_chc() && (!opt_ctx_ || opt_ctx_->num_objectives() == 0))) {
        return std::nullopt;
    }
    if (!chc_solver_) {
        chc_solver_ = std::make_unique<chc::ChcSolver>(theory_);
    }
    chc_solver_->params() = chc::ChcParams::from_option_map(options_);
    std::vector<Term*> all_a = assertions_;
    if (has_assumptions && !assumptions.empty()) {
        all_a.insert(all_a.end(), assumptions.begin(), assumptions.end());
    }
    chc::ChcParseResult pr = chc::ChcParser::parse_assertions(
        theory_, all_a, {}, rec_fun_defs_);
    if (!pr.ok || !pr.problem) {
        options_.logger().debug("CHC parse failed: " + pr.error);
        if (!rec_fun_defs_.empty()) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
            backend_.last_was_chc_query = true;
            return LBool::UNKNOWN;
        }
        return std::nullopt;
    }

    chc::ChcSolveResult cr;
    {
        auto st = stats_.scope_state(sid_.st_chc);
        auto tm = stats_.scope_timer(sid_.time_chc);
        cr = chc_solver_->solve_problem(*pr.problem, &timeout_);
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
        backend_.last_was_chc_query = true;
        return LBool::UNSAT;
    }
    options_.logger().debug("CHC returned unknown: " + cr.reason_unknown +
                            " (refinements=" + std::to_string(cr.stats.cegar_refinements) +
                            ", preds=" + std::to_string(cr.stats.cegar_preds) +
                            ", spacer_lemmas=" + std::to_string(cr.stats.spacer_lemmas) + ")");
    // Fall through to CDCL(T) when input isn't relational Horn clauses (parse error,
    // quantified background constraints, or zero relation symbols) and no define-fun-rec
    // definitions were withheld from assertions; otherwise return UNKNOWN.
    const bool no_rels = chc_solver_->last_problem() && chc_solver_->last_problem()->rels.empty();
    if (!rec_fun_defs_.empty() ||
        (!no_rels &&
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
    opt_ctx_ = std::make_unique<opt::OptContext>(theory_);
    const bool track_opt_cores = options_.produce_unsat_cores();
    size_t pos = 0;
    for (size_t lvl = 0; lvl <= stack_level_; ++lvl) {
        size_t end = (lvl < assertion_marks_.size()) ? assertion_marks_[lvl] : assertions_.size();
        while (pos < end) {
            Term* a = assertions_[pos];
            const std::string& lbl = (pos < assertion_names_.size()) ? assertion_names_[pos] : std::string{};
            if (track_opt_cores && !lbl.empty()) {
                Term* lt = theory_.term(
                    theory_.get_or_create_instantiated_fun(lbl, {}, {}, theory_.bool_sort(), 0));
                opt_ctx_->add_hard_tracked(a, lt);
            } else {
                opt_ctx_->add_hard(a);
            }
            ++pos;
        }
        if (lvl < stack_level_) opt_ctx_->push();
    }
    for (const auto& [v, val] : initial_values_) opt_ctx_->set_initial_value(v, val);
}

void HelixSolver::assert_soft(Term* term, const Rational& weight, std::string_view id) {
    ensure_logic();
    ensure_opt_ctx();
    opt_ctx_->add_soft(term, weight, id);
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
    return opt_ctx_->add_objective(term, true);
}

unsigned HelixSolver::minimize(Term* term) {
    ensure_logic();
    ensure_opt_ctx();
    backend_.clear_all_active();
    model_available_ = false;
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
    return opt_ctx_->add_objective(term, false);
}

std::string HelixSolver::get_objectives() const {
    if (!opt_ctx_) return "(objectives\n)\n";
    std::ostringstream os;
    opt_ctx_->display_assignment(os);
    return os.str();
}

bool HelixSolver::has_objectives() const noexcept {
    return opt_ctx_ && opt_ctx_->num_objectives() > 0;
}

std::optional<LBool> HelixSolver::try_check_sat_opt(
    bool has_assumptions,
    std::span<Term* const> assumptions) {
    if (!(opt_ctx_ && opt_ctx_->num_objectives() > 0)) {
        return std::nullopt;
    }
    opt::apply_option_map_to_opt(*opt_ctx_, options_);
    auto& p = opt_ctx_->params();
    if (theory_.has_logic() && theory_.logic().name() != "ALL") {
        p.logic = theory_.logic().name();
    } else {
        p.logic.clear();
    }
    const bool track_opt_cores = options_.produce_unsat_cores() && !named_assertions_.empty();
    std::vector<Term*> as(assumptions.begin(), assumptions.end());
    LBool r = opt_ctx_->optimize(as);
    last_result_ = r;
    if (r == LBool::SAT) {
        if (opt_ctx_->get_model().available) {
            backend_.set_model(ActiveModelBackend::Opt);
        }
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
    } else if (r == LBool::UNSAT) {
        if (track_opt_cores) backend_.set_unsat_core(ActiveUnsatCoreBackend::Opt);
        if (has_assumptions && options_.produce_unsat_assumptions()) {
            backend_.set_unsat_assump(ActiveUnsatAssumpBackend::Opt);
        }
    } else if (r == LBool::UNKNOWN) {
        const std::string& ru = opt_ctx_->reason_unknown();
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
    if (!induct_solver_) {
        induct_solver_ = std::make_unique<induct::InductSolver>();
    }
    configure_side_engine_proof_trace(*induct_solver_, tptp_proof_trace_);
    LBool ind_res = induct_solver_->solve(*this, assertions_, rec_fun_defs_, rec_fun_axioms_, &timeout_);
    if (ind_res == LBool::UNSAT) {
        last_result_ = LBool::UNSAT;
        backend_.set_proof(ActiveProofBackend::InductTstp);
        reason_unknown_ = ReasonUnknown::NONE;
        if (options_.produce_unsat_cores()) {
            std::vector<uint32_t> used_idx;
            if (extract_side_engine_used_indices(*induct_solver_, used_idx)) {
                backend_.set_side_engine_unsat_core(
                    ActiveUnsatCoreBackend::Induct,
                    collect_unsat_core_names_from_indices(used_idx));
            }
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
    if (!fmb_solver_) {
        fmb_solver_ = std::make_unique<fmb::FmbSolver>();
    }
    LBool fmb_res = fmb_solver_->solve(theory_, assertions_, &timeout_);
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
    if (!fo_solver_) {
        fo_solver_ = std::make_unique<fo::FoSolver>();
    }
    configure_side_engine_proof_trace(*fo_solver_, tptp_proof_trace_);
    const bool allow_fo_sat =
        tptp_allow_fo_sat_ &&
        !options_.produce_models() &&
        !options_.model_check_mode() &&
        !options_.produce_assignments();
    configure_fo_allow_sat(fo_solver_->config(), allow_fo_sat);
    LBool fo_res = fo_solver_->solve(theory_, assertions_, options_.fo_sine(), &timeout_);
    if (fo_res == LBool::UNSAT) {
        last_result_ = LBool::UNSAT;
        backend_.set_proof(ActiveProofBackend::FoTstp);
        reason_unknown_ = ReasonUnknown::NONE;
        if (options_.produce_unsat_cores()) {
            std::vector<uint32_t> used_idx;
            if (extract_side_engine_used_indices(*fo_solver_, used_idx)) {
                backend_.set_side_engine_unsat_core(
                    ActiveUnsatCoreBackend::Fo,
                    collect_unsat_core_names_from_indices(used_idx));
            }
        }
        return LBool::UNSAT;
    }
    if (fo_res == LBool::SAT && allow_fo_sat) {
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
    if (!(!bypass_quant_pre_engines && options_.ef_solver() != "off" && ef_solver_ &&
          ef::EfSolver::can_handle(theory_) &&
          !has_user_propagator() &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          !options_.produce_proofs() && !options_.proof_check_mode() &&
          !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
          !options_.produce_unsat_assumptions() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    ef::EfResult efr;
    {
        auto st = stats_.scope_state(sid_.st_ef);
        auto tm = stats_.scope_timer(sid_.time_ef);
        efr = ef_solver_->solve(assertions_, options_.ef_gen_mode());
    }
    if (efr == ef::EfResult::UNSAT) {
        last_result_ = LBool::UNSAT;
        return LBool::UNSAT;
    }
    if (efr == ef::EfResult::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Ef);
        model_valid_ = true;
        verify_active_model(has_assumptions, assumptions);
        return LBool::SAT;
    }
    if (efr == ef::EfResult::UNKNOWN && options_.ef_solver() == "on") {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_cancelled() ? ReasonUnknown::CANCELLED
                          : (timeout_.is_termination_requested() ? ReasonUnknown::TIMEOUT
                                                                 : ReasonUnknown::INCOMPLETE);
        return LBool::UNKNOWN;
    }
    if (efr == ef::EfResult::UNKNOWN && !timeout_.is_termination_requested() &&
        (sygus_inst_setting == SygusInstSetting::AUTO ||
         sygus_inst_setting == SygusInstSetting::ON)) {
        activate_sygus_inst = true;
    }
    ef_solver_->reset();
    return std::nullopt;
}

std::optional<LBool> HelixSolver::try_check_sat_qsat(
    bool has_assumptions,
    std::span<Term* const> assumptions,
    bool bypass_quant_pre_engines) {
    // Tier 2B: Game-theoretic arbitrary-alternation QSAT solver powered by multi-theory MBP!
    if (!(!bypass_quant_pre_engines && options_.qsat_solver() != "off" && qsat_solver_ &&
          ef::QsatSolver::can_handle(theory_) &&
          !has_user_propagator() &&
          stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
          !options_.produce_proofs() && !options_.proof_check_mode() &&
          !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
          !options_.produce_unsat_assumptions() &&
          options_.effective_proof_mode() == ProofMode::NONE)) {
        return std::nullopt;
    }
    ef::QsatResult qr;
    {
        auto st = stats_.scope_state(sid_.st_ef);
        auto tm = stats_.scope_timer(sid_.time_ef);
        const uint32_t qsat_iters = (options_.qsat_solver() == "on") ? 256u : 64u;
        qr = qsat_solver_->solve(assertions_, qsat_iters, options_.sat_solver());
    }
    if (qr == ef::QsatResult::UNSAT) {
        last_result_ = LBool::UNSAT;
        return LBool::UNSAT;
    }
    if (qr == ef::QsatResult::SAT) {
        last_result_ = LBool::SAT;
        backend_.set_model(ActiveModelBackend::Qsat);
        model_valid_ = true;
        return LBool::SAT;
    }
    if (qr == ef::QsatResult::UNKNOWN && options_.qsat_solver() == "on") {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = timeout_.is_cancelled() ? ReasonUnknown::CANCELLED
                          : (timeout_.is_termination_requested() ? ReasonUnknown::TIMEOUT
                                                                 : ReasonUnknown::INCOMPLETE);
        return LBool::UNKNOWN;
    }
    qsat_solver_->reset();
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

    sygus::SygusInferenceOptions iopts;
    iopts.mode = options_.sygus_inference();
    iopts.timeout_ms = budget_ms;
    iopts.rewrite_level = map_sygus_rewriter_mode(options_.sygus_rewriter());
    iopts.sat_solver = options_.sat_solver();
    iopts.timeout = &timeout_;

    sygus::SygusInferenceSolver inf_solver(theory_, std::move(iopts));
    if (!inf_solver.is_applicable(all_assertions)) {
        return false;
    }

    sygus::SygusInferenceResult res = inf_solver.infer(all_assertions, rec_fun_axioms_);
    if (res.status != LBool::SAT || res.functions.size() != res.solutions.size()) {
        return false;
    }

    std::vector<SygusInfModelEntry> entries;
    entries.reserve(res.functions.size());
    for (size_t i = 0; i < res.functions.size(); ++i) {
        entries.push_back(SygusInfModelEntry{res.functions[i], std::move(res.solutions[i])});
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

sygus::SygusSolver& HelixSolver::ensure_sygus_solver() {
    ensure_logic();
    if (!sygus_solver_) {
        sygus_solver_ = std::make_unique<sygus::SygusSolver>(theory_, options_, &timeout_);
        if (stack_level_ > 0) {
            sygus_solver_->push(stack_level_);
        }
    }
    return *sygus_solver_;
}

void HelixSolver::synth_fun(std::string_view name,
                            std::span<TermVariable* const> params,
                            Sort* ret_sort,
                            const sygus::SygusGrammar* grammar) {
    // SygusSolver::synth_fun declares `fn` directly on `theory_`, bypassing `strict_logic_check_`
    // UF restrictions so non-UF SyGuS logics (LIA, BV, SLIA, QF_LIA, QF_BV, ...) work seamlessly.
    ensure_sygus_solver().synth_fun(name, params, ret_sort, grammar);
}

void HelixSolver::synth_inv(std::string_view name,
                            std::span<TermVariable* const> params,
                            const sygus::SygusGrammar* grammar) {
    ensure_sygus_solver().synth_inv(name, params, grammar);
}

void HelixSolver::declare_sygus_var(TermVariable* var) {
    ensure_sygus_solver().declare_sygus_var(var);
}

void HelixSolver::add_sygus_constraint(Term* constraint) {
    if (constraint && theory_.has_defined_funs()) {
        constraint = expand_definitions(theory_, constraint);
    }
    ensure_sygus_solver().add_constraint(constraint);
}

void HelixSolver::add_sygus_assume(Term* assumption) {
    if (assumption && theory_.has_defined_funs()) {
        assumption = expand_definitions(theory_, assumption);
    }
    ensure_sygus_solver().add_assume(assumption);
}

void HelixSolver::add_inv_constraint(FunctionSymbol* inv_fn,
                                     FunctionSymbol* pre_fn,
                                     FunctionSymbol* trans_fn,
                                     FunctionSymbol* post_fn) {
    ensure_sygus_solver().add_inv_constraint(inv_fn, pre_fn, trans_fn, post_fn);
}

void HelixSolver::set_sygus_feature(std::string_view feature, bool enabled) {
    if (!ensure_sygus_solver().set_feature(feature, enabled)) {
        throw UnsupportedOperationException("Unsupported SyGuS feature: " + std::string(feature));
    }
}

SynthResult HelixSolver::check_synth() {
    auto& sy = ensure_sygus_solver();
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());
    sy.set_timeout_handler(&timeout_);

    if (rec_fun_axioms_.size() == rec_fun_defs_.size()) {
        sy.set_rec_fun_axioms(rec_fun_axioms_);
    } else {
        std::vector<Term*> all_axioms = rec_fun_axioms_;
        for (size_t i = rec_fun_axioms_.size(); i < rec_fun_defs_.size(); ++i) {
            const auto& d = rec_fun_defs_[i];
            std::vector<Term*> args(d.params.begin(), d.params.end());
            Term* lhs = args.empty() ? theory_.term(d.fn) : theory_.term(d.fn, args);
            Term* eq = theory_.mk_eq(lhs, d.body);
            all_axioms.push_back(d.params.empty() ? eq : static_cast<Term*>(theory_.forall(d.params, eq)));
        }
        sy.set_rec_fun_axioms(all_axioms);
    }

    SynthResult res = sy.check_synth();
    if (res.status == SynthStatus::UNKNOWN) {
        reason_unknown_ = unknown_reason_from_timeout();
        if (reason_unknown_ == ReasonUnknown::NONE) {
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
        }
    }
    return res;
}

SynthResult HelixSolver::check_synth_next() {
    auto& sy = ensure_sygus_solver();
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());
    sy.set_timeout_handler(&timeout_);

    if (rec_fun_axioms_.size() == rec_fun_defs_.size()) {
        sy.set_rec_fun_axioms(rec_fun_axioms_);
    } else {
        std::vector<Term*> all_axioms = rec_fun_axioms_;
        for (size_t i = rec_fun_axioms_.size(); i < rec_fun_defs_.size(); ++i) {
            const auto& d = rec_fun_defs_[i];
            std::vector<Term*> args(d.params.begin(), d.params.end());
            Term* lhs = args.empty() ? theory_.term(d.fn) : theory_.term(d.fn, args);
            Term* eq = theory_.mk_eq(lhs, d.body);
            all_axioms.push_back(d.params.empty() ? eq : static_cast<Term*>(theory_.forall(d.params, eq)));
        }
        sy.set_rec_fun_axioms(all_axioms);
    }

    SynthResult res = sy.check_synth_next();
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
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    sygus::SygusAbductOptions aopts;
    aopts.filter_mode = (sygus_filter_sol_explicit_ ||
                         options_.sygus_filter_sol() != SygusFilterSolMode::NONE)
                            ? options_.sygus_filter_sol()
                            : SygusFilterSolMode::STRONG;
    aopts.use_disj = sygus_grammar_use_disj_explicit_ ? options_.sygus_grammar_use_disj() : false;
    aopts.check_abducts = options_.check_abducts();
    aopts.add_const_grammar = options_.sygus_add_const_grammar();
    aopts.min_grammar = options_.sygus_min_grammar();
    aopts.rewriter_level = map_sygus_rewriter_mode(options_.sygus_rewriter());
    aopts.max_size = options_.sygus_max_size() > 0
                         ? static_cast<uint32_t>(options_.sygus_max_size())
                         : 0u;
    aopts.timeout = &timeout_;

    abduct_solver_ = std::make_unique<sygus::SygusAbductSolver>(theory_, std::move(aopts));
    AbductResult res = abduct_solver_->get_abduct(name, assertions_, goal, grammar);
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
    if (!abduct_solver_) {
        return AbductResult{LBool::UNSAT, "", nullptr};
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    AbductResult res = abduct_solver_->get_abduct_next();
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
    sygus::FindSynthTarget ft = sygus::FindSynthTarget::ENUM;
    if (!sygus::parse_find_synth_target(target, ft)) {
        throw SMTLIBException("Invalid find-synth target: " + std::string(target));
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    sygus::FindSynthOptions fopts;
    if (options_.random_seed() != 0) {
        fopts.seed = static_cast<uint64_t>(options_.random_seed());
    }
    fopts.max_size = options_.sygus_max_size() > 0
                         ? static_cast<uint32_t>(options_.sygus_max_size())
                         : 0u;
    fopts.rewriter_level = map_sygus_rewriter_mode(options_.sygus_rewriter());
    fopts.timeout = &timeout_;

    find_synth_solver_ = std::make_unique<sygus::FindSynthSolver>(theory_, std::move(fopts));
    return find_synth_solver_->find_synth(ft, grammar, assertions_);
}

Term* HelixSolver::find_synth_next() {
    ensure_logic();
    if (!find_synth_solver_) {
        return nullptr;
    }
    reason_unknown_ = ReasonUnknown::NONE;
    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());
    return find_synth_solver_->find_synth_next();
}

} // namespace helix
