#include "smtlib2/helix_solver.hpp"
#include "model/model_diagnostics.hpp"
#include "chc/chc_parser.hpp"
#include "chc/chc_solver.hpp"
#include "convert/core_preproc.hpp"
#include "convert/lambda_lift.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "interpolate/aux_function_remover.hpp"
#include "interpolate/interpolator.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "opt/opt_context.hpp"
#include "opt/opt_parse.hpp"
#include "proof/model_prover.hpp"
#include "proof/alethe_proof.hpp"
#include "proof/proof_engine.hpp"
#include "sat/lrat_proof.hpp"
#include "sat/sat_solver_factory.hpp"
#include "sygus/find_synth.hpp"
#include "sygus/sygus_abduct.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_inference.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_solver.hpp"
#include "sygus/sygus_verifier.hpp"
#include "induct/induct_solver.hpp"
#include "fmb/fmb_solver.hpp"
#include "fo/fo_solver.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/strings/string_rewriter.hpp"

#include <concepts>
#include <limits>
#include <sstream>

namespace helix {

HelixSolver::HelixSolver()
    : owned_logger_(std::make_unique<NullLogger>()),
      owned_options_(std::make_unique<OptionMap>(*owned_logger_)),
      options_(*owned_options_) {
    info_map_[smtlib::SMT_LIB_VERSION] = "2.6";
    info_map_[smtlib::NAME] = "\"Helix\"";
    info_map_[smtlib::VERSION] = "\"cpp-port\"";
    info_map_[smtlib::AUTHORS] = "\"Juergen Christ, Jochen Hoenicke, Matthias Heizmann, Tanja Schindler\"";
    init_stats();
    init_engine();
}

HelixSolver::HelixSolver(OptionMap& options) : options_(options) {
    info_map_[smtlib::SMT_LIB_VERSION] = "2.6";
    info_map_[smtlib::NAME] = "\"Helix\"";
    info_map_[smtlib::VERSION] = "\"cpp-port\"";
    info_map_[smtlib::AUTHORS] = "\"Juergen Christ, Jochen Hoenicke, Matthias Heizmann, Tanja Schindler\"";
    init_stats();
    init_engine();
}

HelixSolver::~HelixSolver() = default;

void HelixSolver::init_stats() {
    sid_.check_sat_calls = stats_.new_counter("check_sat_calls", "total check-sat(-assuming) calls");
    sid_.sat_results = stats_.new_counter("sat_results", "sat answers returned");
    sid_.unsat_results = stats_.new_counter("unsat_results", "unsat answers returned");
    sid_.unknown_results = stats_.new_counter("unknown_results", "unknown answers returned");
    sid_.core_preproc_runs = stats_.new_counter("core_preproc_runs", "level-0 core preprocessing invocations");
    sid_.core_preproc_factored_disj = stats_.new_counter("core_preproc_factored_disj", "factored disjunctions");
    sid_.core_preproc_tidied_quants = stats_.new_counter("core_preproc_tidied_quants", "tidied quantifier batches");
    sid_.core_preproc_elim_vars = stats_.new_counter("core_preproc_elim_vars", "eliminated variables");
    sid_.core_preproc_cond_defs = stats_.new_counter("core_preproc_cond_defs", "conditional linear definitions");
    sid_.core_preproc_learned_eqs = stats_.new_counter("core_preproc_learned_eqs", "implied equalities learned");
    sid_.core_preproc_sym_clauses = stats_.new_counter("core_preproc_sym_clauses", "symmetry-breaking clauses");

    sid_.time_total = stats_.new_timer("time_total", "total check-sat wall time", TimerMode::WALL);
    sid_.cpu_time = stats_.new_timer("cpu_time", "total check-sat CPU time", TimerMode::CPU_SELF);
    sid_.time_bv_quant = stats_.new_timer("time_bv_quant", "quantified BV solver", TimerMode::WALL);
    sid_.time_bv = stats_.new_timer("time_bv", "BV bit-blast/SLS solver", TimerMode::WALL);
    sid_.time_dl = stats_.new_timer("time_dl", "difference-logic fast path", TimerMode::WALL);
    sid_.time_ef = stats_.new_timer("time_ef", "exists-forall CEGAR solver", TimerMode::WALL);
    sid_.time_mcsat = stats_.new_timer("time_mcsat", "MCSAT nonlinear arithmetic solver", TimerMode::WALL);
    sid_.time_nia_bv = stats_.new_timer("time_nia_bv", "QF_NIA BV under-approx", TimerMode::WALL);
    sid_.time_core_preproc = stats_.new_timer("time_core_preproc", "core preprocessing", TimerMode::WALL);
    sid_.time_clausify = stats_.new_timer("time_clausify", "clausification", TimerMode::WALL);
    sid_.time_solve = stats_.new_timer("time_solve", "CDCL(T) search", TimerMode::WALL);
    sid_.time_chc = stats_.new_timer("time_chc", "CHC solver", TimerMode::WALL);
    sid_.time_proof_check = stats_.new_timer("time_proof_check", "internal proof checking", TimerMode::WALL);
    sid_.time_model_check = stats_.new_timer("time_model_check", "internal model checking", TimerMode::WALL);

    sid_.st_init = stats_.new_state("init");
    sid_.st_bv_quant = stats_.new_state("bv_quant");
    sid_.st_bv = stats_.new_state("bv");
    sid_.st_dl = stats_.new_state("diff_logic");
    sid_.st_ef = stats_.new_state("ef");
    sid_.st_mcsat = stats_.new_state("mcsat");
    sid_.st_nia_bv = stats_.new_state("nia_bv");
    sid_.st_core_preproc = stats_.new_state("core_preproc");
    sid_.st_clausify = stats_.new_state("clausify");
    sid_.st_cdcl_t = stats_.new_state("cdcl_t");
    sid_.st_chc = stats_.new_state("chc");
    sid_.st_proof_check = stats_.new_state("proof_check");
    sid_.st_model_check = stats_.new_state("model_check");
    sid_.st_done = stats_.new_state("done");
    stats_.enter_state(sid_.st_init);
}

ReasonUnknown HelixSolver::unknown_reason_from_timeout() const noexcept {
    return timeout_.is_cancelled() ? ReasonUnknown::CANCELLED : ReasonUnknown::TIMEOUT;
}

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

template <typename SolverT>
std::string format_side_engine_tstp_proof(const SolverT& s, std::string_view problem_name) {
    if constexpr (requires(const SolverT& x, std::string_view name) {
                      { x.has_proof_trace() } -> std::convertible_to<bool>;
                      { x.format_tstp_proof(name) } -> std::convertible_to<std::string>;
                  }) {
        if (s.has_proof_trace()) {
            return s.format_tstp_proof(problem_name);
        }
        return {};
    } else {
        (void)s;
        (void)problem_name;
        return {};
    }
}

} // namespace

bool HelixSolver::fo_supports_unsat_cores() noexcept {
    return HasUsedAssertionIndices<fo::FoSolver>;
}

bool HelixSolver::induct_supports_unsat_cores() noexcept {
    return HasUsedAssertionIndices<induct::InductSolver>;
}

std::string HelixSolver::last_side_engine_tstp_proof(std::string_view problem_name) const {
    if (last_result_ != LBool::UNSAT) return {};
    if (last_unsat_side_engine_ == LastUnsatSideEngine::Fo && fo_solver_) {
        return format_side_engine_tstp_proof(*fo_solver_, problem_name);
    }
    if (last_unsat_side_engine_ == LastUnsatSideEngine::Induct && induct_solver_) {
        return format_side_engine_tstp_proof(*induct_solver_, problem_name);
    }
    return {};
}

std::vector<std::string> HelixSolver::collect_unsat_core_names_from_indices(
    std::span<const uint32_t> indices) const {
    std::vector<uint32_t> valid;
    valid.reserve(indices.size());
    for (uint32_t idx : indices) {
        if (idx < assertion_names_.size()) {
            valid.push_back(idx);
        }
    }
    std::sort(valid.begin(), valid.end());
    valid.erase(std::unique(valid.begin(), valid.end()), valid.end());

    std::vector<std::string> names;
    std::unordered_set<std::string> seen;
    bool saw_any_valid_index = false;
    bool saw_unnamed_used = false;
    for (uint32_t idx : valid) {
        saw_any_valid_index = true;
        const std::string& lbl = assertion_names_[idx];
        if (lbl.empty()) {
            saw_unnamed_used = true;
        } else if (seen.insert(lbl).second) {
            names.push_back(lbl);
        }
    }
    // Conservative soundness fallback: if no valid assertion index was reported
    // while named assertions exist, return all named assertions rather than an
    // unsound empty core.
    if (!saw_any_valid_index && !saw_unnamed_used && !named_assertions_.empty()) {
        names.reserve(named_assertions_.size());
        for (const auto& [lbl, _] : named_assertions_) {
            if (!lbl.empty() && seen.insert(lbl).second) {
                names.push_back(lbl);
            }
        }
    }
    return names;
}

LBool HelixSolver::record_check_sat_result(LBool r) {
    model_available_ = !fo_sat_no_model_ && (last_result_ == LBool::SAT || last_result_ == LBool::UNKNOWN);
    if (r == LBool::SAT) stats_.inc(sid_.sat_results);
    else if (r == LBool::UNSAT) stats_.inc(sid_.unsat_results);
    else stats_.inc(sid_.unknown_results);
    stats_.enter_state(sid_.st_done);
    return r;
}

void HelixSolver::init_engine() {
    engine_ = std::make_unique<DPLLEngine>(theory_, options_.logger(), &timeout_);
    engine_->set_random_seed(static_cast<uint64_t>(options_.random_seed()));
    if (options_.resource_limit() > 0) {
        engine_->set_resource_limit(static_cast<uint64_t>(options_.resource_limit()));
    }
    bool need_proof = (options_.effective_proof_mode() != ProofMode::NONE) ||
                      options_.produce_proofs() ||
                      options_.produce_interpolants();
    engine_->set_produce_proofs(need_proof);
    engine_->set_produce_unsat_cores(options_.produce_unsat_cores());
    if (record_farkas_) engine_->set_record_la_annots(true);

    cc_ = std::make_unique<CClosure>(*engine_);
    arr_ = std::make_unique<ArrayTheory>(*cc_);
    dt_ = std::make_unique<DataTypeTheory>(*cc_);
    linar_ = std::make_unique<LinArSolve>(*engine_, cc_.get());
    linar_->set_diophantine_enabled(options_.la_diophantine());
    linar_->set_transitive_prop(options_.la_transitive_prop());
    if (record_farkas_) linar_->set_record_farkas(true);
    clausifier_ = std::make_unique<Clausifier>(*engine_, *cc_, *arr_, *dt_, *linar_);
    strings_ = std::make_unique<strings::StringTheory>(*engine_, *cc_, *linar_, *clausifier_);
    {
        strings::StringConfig scfg;
        scfg.strings_exp = options_.strings_exp();
        scfg.strings_parikh = options_.strings_parikh();
        scfg.strings_periodic = options_.strings_periodic();
        scfg.strings_len_abs = options_.strings_len_abs();
        scfg.split_limit = options_.strings_split_limit();
        scfg.strings_fmf = options_.strings_fmf();
        scfg.strings_sat_bmc = options_.strings_sat_bmc();
        strings_->set_config(scfg);
    }
    clausifier_->set_string_theory(strings_.get());
    quant_ = std::make_unique<QuantifierTheory>(*engine_, *cc_, *linar_, *clausifier_);
    user_prop_ = std::make_unique<UserPropagatorTheory>(*engine_, *cc_, *linar_, *clausifier_);
    cc_->set_offset_equalities(options_.offset_equalities());
    engine_->set_check_type(static_cast<uint8_t>(options_.check_type()));
    engine_->set_simplify_check_type(static_cast<uint8_t>(options_.simplify_check_type()));
    engine_->set_partial_restarts(options_.partial_restarts());
    engine_->set_theory_aware_branching(options_.theory_aware_branching());
    quant_->set_unknown_term_dawgs(options_.unknown_term_dawgs());
    quant_->set_propagate_unknown_terms(options_.propagate_unknown_terms());
    quant_->set_propagate_unknown_aux(options_.propagate_unknown_aux());
    quant_->set_instantiation_method(static_cast<uint8_t>(options_.instantiation_method()));
    quant_->set_rl_order(options_.quant_rl_order());
    quant_->set_enum_inst(options_.quant_enum_inst());
    quant_->set_sygus_inst_setting(options_.sygus_inst());
    quant_->set_sygus_inst_mode(options_.sygus_inst_mode());
    quant_->set_sygus_inst_scope(options_.sygus_inst_scope());
    quant_->set_sygus_inst_term_sel(options_.sygus_inst_term_sel());
    bv_theory_ = std::make_unique<bv::BvTheory>(theory_, options_.logger(), &timeout_);
    bv_quant_ = std::make_unique<bv::BvQuantSolver>(theory_, options_.logger(), &timeout_);
    dl_solver_ = std::make_unique<dl::DiffLogicSolver>(theory_, options_.logger(), &timeout_);
    ef_solver_ = std::make_unique<ef::EfSolver>(theory_, options_.logger(), &timeout_);
    qsat_solver_ = std::make_unique<ef::QsatSolver>(theory_, options_.logger(), &timeout_);
    nia_bv_solver_ = std::make_unique<nia::NiaBvApproxSolver>(theory_, options_.logger(), &timeout_);
#ifdef HELIX_HAS_LIBPOLY
    mcsat_bridge_ = std::make_unique<mcsat::HelixMcsatBridge>(theory_, options_.logger(), &timeout_);
#endif
    clausifier_->set_pattern_map(&pattern_map_);
    clausifier_->set_ite_flattening(options_.ite_flattening());

    // Theory order matters: CC, LinAr, Array, DataType, String, Quantifier, UserPropagator
    engine_->add_theory(cc_.get());
    engine_->add_theory(linar_.get());
    engine_->add_theory(arr_.get());
    engine_->add_theory(dt_.get());
    engine_->add_theory(strings_.get());
    engine_->add_theory(quant_.get());
    engine_->add_theory(user_prop_.get());
    model_.reset();
    timeout_core_model_solver_.reset();
    model_valid_ = false;
    model_available_ = false;
    bv_deferred_ = false;
    chc_deferred_ = false;
    core_deferred_ = false;
    core_preproc_applied_ = false;
    core_elim_defs_.clear();
    core_unc_model_steps_.clear();
    bv_model_active_ = false;
    dl_model_active_ = false;
    dl_unsat_assump_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    mcsat_unsat_assump_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    bv_quant_unsat_core_active_ = false;
    bv_quant_unsat_assump_active_ = false;
    bv_unsat_core_active_ = false;
    bv_unsat_assump_active_ = false;
    bv_lrat_active_ = false;
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    attach_on_clause_to_engine();
    reapply_user_prop_to_engine();
}

void HelixSolver::reapply_user_prop_to_engine() {
    if (!user_prop_ || !saved_uprop_.active) return;
    user_prop_->init(saved_uprop_.user_ctx, saved_uprop_.cb_handle,
                     saved_uprop_.push_eh, saved_uprop_.pop_eh);
    if (saved_uprop_.fixed_eh) user_prop_->set_fixed_cb(saved_uprop_.fixed_eh);
    if (saved_uprop_.final_eh) user_prop_->set_final_cb(saved_uprop_.final_eh);
    if (saved_uprop_.eq_eh) user_prop_->set_eq_cb(saved_uprop_.eq_eh);
    if (saved_uprop_.diseq_eh) user_prop_->set_diseq_cb(saved_uprop_.diseq_eh);
    if (saved_uprop_.created_eh) user_prop_->set_created_cb(saved_uprop_.created_eh);
    if (saved_uprop_.decide_eh) user_prop_->set_decide_cb(saved_uprop_.decide_eh);
    for (FunctionSymbol* fn : saved_uprop_.created_funs) user_prop_->register_created_fun(fn);
    for (Term* e : saved_uprop_.watched_exprs) user_prop_->register_expr(e);
}

void HelixSolver::init_user_propagator(void* user_ctx,
                                       void* cb_handle,
                                       UserPropagatorTheory::PushCallback push_eh,
                                       UserPropagatorTheory::PopCallback pop_eh) {
    if (chc_deferred_) replay_chc_deferred_to_clausifier();
    if (bv_deferred_) replay_bv_deferred_to_clausifier();
    if (core_deferred_) flush_core_deferred(false);
    saved_uprop_.active = true;
    saved_uprop_.user_ctx = user_ctx;
    saved_uprop_.cb_handle = cb_handle;
    saved_uprop_.push_eh = std::move(push_eh);
    saved_uprop_.pop_eh = std::move(pop_eh);
    if (user_prop_) {
        user_prop_->init(saved_uprop_.user_ctx, saved_uprop_.cb_handle,
                         saved_uprop_.push_eh, saved_uprop_.pop_eh);
    }
}

void HelixSolver::set_user_prop_fixed(UserPropagatorTheory::FixedCallback cb) {
    saved_uprop_.fixed_eh = std::move(cb);
    if (user_prop_) user_prop_->set_fixed_cb(saved_uprop_.fixed_eh);
}

void HelixSolver::set_user_prop_final(UserPropagatorTheory::FinalCallback cb) {
    saved_uprop_.final_eh = std::move(cb);
    if (user_prop_) user_prop_->set_final_cb(saved_uprop_.final_eh);
}

void HelixSolver::set_user_prop_eq(UserPropagatorTheory::EqCallback cb) {
    saved_uprop_.eq_eh = std::move(cb);
    if (user_prop_) user_prop_->set_eq_cb(saved_uprop_.eq_eh);
}

void HelixSolver::set_user_prop_diseq(UserPropagatorTheory::DiseqCallback cb) {
    saved_uprop_.diseq_eh = std::move(cb);
    if (user_prop_) user_prop_->set_diseq_cb(saved_uprop_.diseq_eh);
}

void HelixSolver::set_user_prop_created(UserPropagatorTheory::CreatedCallback cb) {
    saved_uprop_.created_eh = std::move(cb);
    if (user_prop_) user_prop_->set_created_cb(saved_uprop_.created_eh);
}

void HelixSolver::set_user_prop_decide(UserPropagatorTheory::DecideCallback cb) {
    saved_uprop_.decide_eh = std::move(cb);
    if (user_prop_) user_prop_->set_decide_cb(saved_uprop_.decide_eh);
}

void HelixSolver::register_user_prop_expr(Term* e) {
    if (!e) return;
    if (chc_deferred_) replay_chc_deferred_to_clausifier();
    if (bv_deferred_) replay_bv_deferred_to_clausifier();
    if (core_deferred_) flush_core_deferred(false);
    saved_uprop_.watched_exprs.push_back(e);
    if (user_prop_) user_prop_->register_expr(e);
}

void HelixSolver::register_user_prop_created_fun(FunctionSymbol* fn) {
    if (!fn) return;
    saved_uprop_.created_funs.push_back(fn);
    if (user_prop_) user_prop_->register_created_fun(fn);
}

void HelixSolver::attach_on_clause_to_engine() {
    if (!engine_) return;
    if (!on_clause_cb_) {
        engine_->set_on_clause_callback(nullptr);
        return;
    }
    engine_->set_on_clause_callback([this](std::span<const Literal> lits, std::span<const uint32_t> deps) {
        std::vector<Term*> terms;
        terms.reserve(lits.size());
        for (Literal l : lits) {
            Term* f = l.get_smt_formula(theory_);
            if (!f) return;
            terms.push_back(f);
        }
        on_clause_cb_(terms, deps);
    });
}

void HelixSolver::set_on_clause_callback(OnClauseCallback cb) {
    on_clause_cb_ = std::move(cb);
    attach_on_clause_to_engine();
}

bool HelixSolver::can_use_fast_bv() const {
    if (has_user_propagator()) return false;
    if (!theory_.has_logic()) return false;
    const Logics& l = theory_.logic();
    if (l.name() == "HORN") return false;
    if (!l.is_bit_vector() && !l.is_floating_point()) return false;
    const bool allow_lrat = (options_.proof_format() == "lrat") &&
                            !options_.produce_interpolants() &&
                            l.name() == "QF_BV" &&
                            has_cadical_backend();
    if (!allow_lrat && (options_.produce_proofs() || options_.proof_check_mode() ||
                        options_.produce_interpolants() || options_.proof_level() != ProofMode::NONE)) {
        return false;
    }
    if (allow_lrat && options_.produce_interpolants()) return false;
    if (l.name() == "ALL") {
        // Defer ALL-logic scripts until check_sat_internal() inspects whether assertions are pure BV/FP
        // (and rejects quantified ALL scripts when unsat cores/assumptions are requested).
        return true;
    }
    if (l.is_floating_point()) {
        // Defer FP logics (including QF_FPLRA where Reals may be constant literals inside to_fp)
        // until check_sat_internal() inspects the assertions.
        if (l.is_datatype()) return false;
        return true;
    }
    if (l.is_arithmetic() || l.is_datatype()) return false;
    if (l.is_string() && l.name() != "ALL" && l.name() != "HORN") return false;
    // Defer quantified BV logics with unsat-core/assumption tracking until check_sat_internal()
    // inspects whether any quantifier actually appears in assertions (saw_quant).
    return true;
}

bool HelixSolver::assertions_contain_strings(bool has_assumptions,
                                             std::span<Term* const> assumptions) const {
    auto sort_has_str = [](auto&& self, const Sort* s) -> bool {
        if (!s) return false;
        const Sort* rs = s->real_sort();
        if (rs->is_string_sort() || rs->is_reglan_sort()) return true;
        for (const Sort* a : rs->args()) {
            if (self(self, a)) return true;
        }
        return false;
    };
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk(assertions_.begin(), assertions_.end());
    if (has_assumptions) stk.insert(stk.end(), assumptions.begin(), assumptions.end());
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (sort_has_str(sort_has_str, t->sort())) return true;
        if (t->is_constant() && t->as_const()->is_string()) return true;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            for (TermVariable* tv : t->as_quant()->variables()) {
                if (sort_has_str(sort_has_str, tv->sort())) return true;
            }
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_application()) {
            const auto* app = t->as_app();
            const FunctionSymbol* fn = app->function();
            if (!fn->is_uninterpreted() && strings::StringState::is_string_or_regex_op_name(fn->name())) {
                return true;
            }
            if (fn->is_defined() && fn->definition()) stk.push_back(fn->definition());
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_lambda()) {
            for (TermVariable* tv : t->as_lambda()->variables()) {
                if (sort_has_str(sort_has_str, tv->sort())) return true;
            }
            stk.push_back(t->as_lambda()->subterm());
        } else if (t->is_match()) {
            stk.push_back(t->as_match()->data_term());
            for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
        }
    }
    return false;
}

bool HelixSolver::can_use_core_preproc() const {
    if (has_user_propagator()) return false;
    if (!options_.core_preproc()) return false;
    if (theory_.has_logic() && theory_.logic().name() == "HORN") return false;
    // Skip core_preproc variable substitution for String logics to avoid exponential
    // blowup on chained str.++ definitions.
    if (theory_.has_logic() && theory_.logic().is_string() &&
        theory_.logic().name() != "ALL" && theory_.logic().name() != "HORN") {
        return false;
    }
    if (options_.produce_proofs() || options_.proof_check_mode() ||
        options_.produce_interpolants() || options_.produce_unsat_cores() ||
        options_.produce_unsat_assumptions() ||
        options_.effective_proof_mode() != ProofMode::NONE) {
        return false;
    }
    return true;
}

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

void HelixSolver::flush_core_deferred(bool apply_preproc) {
    if (!core_deferred_) return;
    core_deferred_ = false;
    std::vector<Term*> work = assertions_;
    std::vector<std::string> names = assertion_names_;
    core_elim_defs_.clear();
    core_unc_model_steps_.clear();
    core_preproc_applied_ = false;
    SharedTermMap shared_map;
    if (apply_preproc && can_use_core_preproc() && !work.empty() && !assertions_contain_strings()) {
        auto st = stats_.scope_state(sid_.st_core_preproc);
        auto tm = stats_.scope_timer(sid_.time_core_preproc);
        const bool need_models = options_.produce_models() || options_.model_check_mode();
        CorePreprocStats pst = run_core_preproc(
            theory_, work, core_elim_defs_, options_.symmetry_breaking(),
            /*enable_unconstrained_simp=*/true,
            need_models ? &core_unc_model_steps_ : nullptr);
        stats_.inc(sid_.core_preproc_runs);
        stats_.inc(sid_.core_preproc_factored_disj, static_cast<int64_t>(pst.factored_disj));
        stats_.inc(sid_.core_preproc_tidied_quants, static_cast<int64_t>(pst.tidied_quants));
        stats_.inc(sid_.core_preproc_elim_vars, static_cast<int64_t>(pst.eliminated_vars));
        stats_.inc(sid_.core_preproc_cond_defs, static_cast<int64_t>(pst.cond_defs));
        stats_.inc(sid_.core_preproc_learned_eqs, static_cast<int64_t>(pst.learned_eqs));
        stats_.inc(sid_.core_preproc_sym_clauses, static_cast<int64_t>(pst.sym_clauses));
        core_preproc_applied_ = !core_elim_defs_.empty() || pst.unconstrained_elims > 0 ||
                                work.size() != assertions_.size();
        // If core_preproc transformed assertions, update names vector safely (no cores in this mode).
        names.assign(work.size(), "");
        shared_map.add_terms(work);
        clausifier_->set_shared_terms(&shared_map.shared_set());
    }
    {
        auto st = stats_.scope_state(sid_.st_clausify);
        auto tm = stats_.scope_timer(sid_.time_clausify);
        for (size_t i = 0; i < work.size(); ++i) {
            const std::string& lbl = (i < names.size()) ? names[i] : std::string{};
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(lbl, work[i]);
            clausifier_->add_formula(work[i], src);
        }
    }
    clausifier_->set_shared_terms(nullptr);
}

void HelixSolver::replay_bv_deferred_to_clausifier() {
    if (!bv_deferred_) return;
    bv_deferred_ = false;
    bv_model_active_ = false;
    bv_quant_model_active_ = false;
    bv_unsat_core_active_ = false;
    bv_unsat_assump_active_ = false;
    bv_quant_unsat_core_active_ = false;
    bv_quant_unsat_assump_active_ = false;
    std::vector<Term*> saved_assertions = assertions_;
    std::vector<size_t> saved_marks = assertion_marks_;
    std::vector<std::pair<std::string, Term*>> saved_named = named_assertions_;
    // Reset engine/clausifier cleanly without touching Theory declarations or assertion stacks
    const bool prev_tab = engine_ ? engine_->theory_aware_branching() : options_.theory_aware_branching();
    init_engine();
    if (prev_tab) engine_->set_theory_aware_branching(true);
    size_t pos = 0;
    size_t named_pos = 0;
    for (size_t lvl = 0; lvl <= saved_marks.size(); ++lvl) {
        size_t end = (lvl < saved_marks.size()) ? saved_marks[lvl] : saved_assertions.size();
        while (pos < end) {
            Term* t = saved_assertions[pos++];
            std::string label;
            extract_named_annotations(t, label);
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(label, t);
            clausifier_->add_formula(t, src);
        }
        if (lvl < saved_marks.size()) {
            engine_->push();
            clausifier_->push();
            bv_theory_->push();
        }
    }
    (void)saved_named;
    (void)named_pos;
}

void HelixSolver::ensure_logic() {
    if (!theory_.has_logic()) {
        set_logic("ALL");
    }
}

void HelixSolver::set_logic(const std::string& logic) {
    Logics l = Logics::value_of(logic);
    if (!l.is_supported_by_helix()) {
        throw SMTLIBException("Unsupported logic: " + logic);
    }
    invalidate_abduct_and_find_synth();
    clear_sygus_inf_model();
    theory_.set_logic(l);
}

void HelixSolver::set_option(std::string_view opt, const OptionValue& value) {
    options_.set(opt, value);
    if (opt == smtlib::SYGUS_FILTER_SOL) {
        sygus_filter_sol_explicit_ = true;
    } else if (opt == smtlib::SYGUS_GRAMMAR_USE_DISJ) {
        sygus_grammar_use_disj_explicit_ = true;
    }
    if (opt == smtlib::GLOBAL_DECLARATIONS) {
        theory_.set_global_declarations(options_.global_declarations());
    } else if (opt == smtlib::RANDOM_SEED && engine_) {
        engine_->set_random_seed(static_cast<uint64_t>(options_.random_seed()));
    } else if (opt == smtlib::REPRODUCIBLE_RESOURCE_LIMIT && engine_) {
        engine_->set_resource_limit(options_.resource_limit() > 0
            ? static_cast<uint64_t>(options_.resource_limit()) : 0ULL);
    } else if (opt == smtlib::OFFSET_EQUALITIES && cc_) {
        cc_->set_offset_equalities(options_.offset_equalities());
    } else if (opt == smtlib::CHECK_TYPE && engine_) {
        engine_->set_check_type(static_cast<uint8_t>(options_.check_type()));
    } else if (opt == smtlib::SIMPLIFY_CHECK_TYPE && engine_) {
        engine_->set_simplify_check_type(static_cast<uint8_t>(options_.simplify_check_type()));
    } else if (opt == ":partial-restarts" && engine_) {
        engine_->set_partial_restarts(options_.partial_restarts());
    } else if (opt == ":theory-aware-branching" && engine_) {
        engine_->set_theory_aware_branching(options_.theory_aware_branching());
    } else if (opt == ":ite-flattening" && clausifier_) {
        clausifier_->set_ite_flattening(options_.ite_flattening());
    } else if (opt == ":la-diophantine" && linar_) {
        linar_->set_diophantine_enabled(options_.la_diophantine());
    } else if (opt == ":la-transitive-prop" && linar_) {
        linar_->set_transitive_prop(options_.la_transitive_prop());
    } else if (opt == ":quant-rl-order" && quant_) {
        quant_->set_rl_order(options_.quant_rl_order());
    } else if (opt == ":quant-enum-inst" && quant_) {
        quant_->set_enum_inst(options_.quant_enum_inst());
    } else if (opt == smtlib::INSTANTIATION_METHOD && quant_) {
        quant_->set_instantiation_method(static_cast<uint8_t>(options_.instantiation_method()));
    } else if (opt == smtlib::UNKNOWN_TERM_DAWGS && quant_) {
        quant_->set_unknown_term_dawgs(options_.unknown_term_dawgs());
    } else if (opt == smtlib::PROPAGATE_UNKNOWN_TERMS && quant_) {
        quant_->set_propagate_unknown_terms(options_.propagate_unknown_terms());
    } else if (opt == smtlib::PROPAGATE_UNKNOWN_AUX && quant_) {
        quant_->set_propagate_unknown_aux(options_.propagate_unknown_aux());
    } else if (opt == smtlib::SYGUS_INST && quant_) {
        quant_->set_sygus_inst_setting(options_.sygus_inst());
    } else if (opt == smtlib::SYGUS_INST_MODE && quant_) {
        quant_->set_sygus_inst_mode(options_.sygus_inst_mode());
    } else if (opt == smtlib::SYGUS_INST_SCOPE && quant_) {
        quant_->set_sygus_inst_scope(options_.sygus_inst_scope());
    } else if (opt == smtlib::SYGUS_INST_TERM_SEL && quant_) {
        quant_->set_sygus_inst_term_sel(options_.sygus_inst_term_sel());
    } else if ((opt == smtlib::STRINGS_EXP || opt == smtlib::STRINGS_PARIKH ||
                opt == smtlib::STRINGS_PERIODIC || opt == smtlib::STRINGS_LEN_ABS ||
                opt == smtlib::STRINGS_SPLIT_LIMIT || opt == smtlib::STRINGS_FMF ||
                opt == smtlib::STRINGS_SAT_BMC) && strings_) {
        strings::StringConfig scfg;
        scfg.strings_exp = options_.strings_exp();
        scfg.strings_parikh = options_.strings_parikh();
        scfg.strings_periodic = options_.strings_periodic();
        scfg.strings_len_abs = options_.strings_len_abs();
        scfg.split_limit = options_.strings_split_limit();
        scfg.strings_fmf = options_.strings_fmf();
        scfg.strings_sat_bmc = options_.strings_sat_bmc();
        strings_->set_config(scfg);
    } else if (opt == smtlib::PRODUCE_PROOFS || opt == smtlib::PRODUCE_INTERPOLANTS ||
               opt == smtlib::PRODUCE_UNSAT_CORES ||
               opt == smtlib::PROOF_LEVEL || opt == smtlib::PROOF_CHECK_MODE) {
        if (engine_) {
            bool need = (options_.effective_proof_mode() != ProofMode::NONE) ||
                        options_.produce_proofs() ||
                        options_.produce_interpolants();
            engine_->set_produce_proofs(need);
            engine_->set_produce_unsat_cores(options_.produce_unsat_cores());
        }
    }
}

OptionValue HelixSolver::get_option(std::string_view opt) const {
    return options_.get(opt);
}

void HelixSolver::set_info(std::string_view info, const std::string& value) {
    info_map_[std::string(info)] = value;
}

std::string HelixSolver::get_info(std::string_view info) const {
    if (info == smtlib::ALL_STATISTICS) return all_statistics();
    if (info == smtlib::ASSERTION_STACK_LEVELS) return std::to_string(stack_level_);
    if (info == smtlib::REASON_UNKNOWN) {
        switch (reason_unknown_) {
            case ReasonUnknown::MEMOUT: return "memout";
            case ReasonUnknown::TIMEOUT: return "timeout";
            case ReasonUnknown::INCOMPLETE: return "incomplete";
            case ReasonUnknown::CANCELLED: return "cancelled";
            case ReasonUnknown::CRASHED: return "crashed";
            case ReasonUnknown::RESOURCE_OUT: return "resource-out";
            default: return "incomplete";
        }
    }
    auto it = info_map_.find(std::string(info));
    if (it != info_map_.end()) return it->second;
    return "unsupported";
}

void HelixSolver::declare_sort(std::string_view sort, uint32_t arity) {
    ensure_logic();
    if (options_.strict_logic_check() && theory_.has_logic()) {
        const Logics& l = theory_.logic();
        if (arity > 0 && !l.is_uf()) {
            throw SMTLIBException("Parametric sort declaration '" + std::string(sort) +
                                  "' is not allowed in logic " + l.name());
        }
        if (arity == 0 && !l.is_uf() && !l.is_array()) {
            throw SMTLIBException("Uninterpreted sort declaration '" + std::string(sort) +
                                  "' is not allowed in logic " + l.name());
        }
    }
    theory_.declare_sort(sort, arity);
}

void HelixSolver::define_sort(std::string_view sort, std::span<Sort* const> params, Sort* def) {
    ensure_logic();
    if (options_.strict_logic_check()) {
        theory_.validate_sort_for_logic(def, "define-sort " + std::string(sort));
    }
    theory_.define_sort(sort, params, def);
}

void HelixSolver::declare_datatypes(const std::vector<Theory::RawDatatypeDecl>& decls) {
    ensure_logic();
    if (options_.strict_logic_check()) {
        theory_.validate_datatype_for_logic(decls);
    }
    theory_.declare_datatypes(decls);
}

void HelixSolver::declare_fun(std::string_view fun, std::span<Sort* const> param_sorts, Sort* result_sort) {
    ensure_logic();
    if (options_.strict_logic_check()) {
        theory_.validate_fun_decl_for_logic(fun, param_sorts, result_sort);
    }
    theory_.declare_fun(fun, param_sorts, result_sort);
}

void HelixSolver::define_fun(std::string_view fun, std::span<TermVariable* const> params,
                             Sort* result_sort, Term* definition) {
    ensure_logic();
    if (options_.strict_logic_check()) {
        for (TermVariable* v : params) {
            theory_.validate_sort_for_logic(v->sort(), "define-fun " + std::string(fun));
        }
        theory_.validate_sort_for_logic(result_sort, "define-fun " + std::string(fun));
        // Allow SyGuS helper define-funs to reference synthesized functions in non-UF logics.
        if (!(sygus_solver_ && sygus_solver_->has_synth_funs())) {
            theory_.validate_term_for_logic(definition);
        }
    }
    theory_.define_fun(fun, params, result_sort, definition);
}

void HelixSolver::define_fun_rec(FunctionSymbol* fn, std::span<TermVariable* const> params, Term* body) {
    ensure_logic();
    if (!fn || !body) throw SMTLIBException("Invalid define-fun-rec definition");
    const bool in_sygus = sygus_solver_ && sygus_solver_->has_synth_funs();
    if (options_.strict_logic_check() && !in_sygus) {
        theory_.validate_term_for_logic(body);
    }
    if (theory_.is_ira() && fn->return_sort()->real_sort()->is_real_sort() &&
        body->sort()->real_sort()->is_int_sort()) {
        body = theory_.promote_to_real(body);
    }
    std::vector<Term*> args(params.begin(), params.end());
    Term* lhs = args.empty() ? theory_.term(fn) : theory_.term(fn, args);
    Term* eq = theory_.mk_eq(lhs, body);
    rec_fun_defs_.push_back(RecFunDef{fn, std::vector<TermVariable*>(params.begin(), params.end()), body});
    invalidate_abduct_and_find_synth();
    if (!can_use_chc()) {
        Term* ax = params.empty() ? eq : static_cast<Term*>(theory_.forall(params, eq));
        if (!in_sygus) {
            assert_term(ax);
        }
        rec_fun_axioms_.push_back(ax);
    } else {
        chc_model_active_ = false;
        fmb_model_active_ = false;
        clear_side_engine_unsat_core();
        clear_sygus_inf_model();
        model_valid_ = false;
        model_available_ = false;
        timeout_core_model_solver_.reset();
        last_result_ = LBool::UNKNOWN;
        last_was_chc_query_ = false;
    }
}

void HelixSolver::define_funs_rec(std::span<const RecFunDef> defs) {
    for (const RecFunDef& d : defs) {
        define_fun_rec(d.fn, d.params, d.body);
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
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    model_valid_ = false;
    model_available_ = false;
    invalidate_abduct_and_find_synth();
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
    last_was_chc_query_ = false;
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
    bv_model_active_ = false;
    dl_model_active_ = false;
    dl_unsat_assump_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    mcsat_unsat_assump_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = true;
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
        chc_model_active_ = true;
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

void HelixSolver::register_named_term(std::string_view name, Term* term) {
    std::string key(name);
    named_terms_[key] = term;
    named_term_order_.push_back(key);
}

Term* HelixSolver::lookup_named_term(std::string_view name) const {
    auto it = named_terms_.find(std::string(name));
    return it == named_terms_.end() ? nullptr : it->second;
}

void HelixSolver::register_pattern(Term* quant, const std::vector<std::vector<Term*>>& patterns) {
    auto& dst = pattern_map_[quant];
    for (const auto& p : patterns) dst.push_back(p);
}

void HelixSolver::extract_named_annotations(Term* t, std::string& out_name) {
    if (t->is_annotated()) {
        for (const auto& a : t->as_annot()->annotations()) {
            if (a.key == smtlib::NAMED && std::holds_alternative<std::string_view>(a.value)) {
                out_name = std::string(std::get<std::string_view>(a.value));
                return;
            }
        }
    }
}

void HelixSolver::push(uint32_t levels) {
    ensure_logic();
    engine_->clear_assumptions();
    if (core_deferred_) {
        flush_core_deferred(false);
    } else if (core_preproc_applied_) {
        // Re-sync original assertions cleanly before entering an incremental scope.
        auto saved_a = assertions_;
        auto saved_n = assertion_names_;
        auto saved_na = named_assertions_;
        init_engine();
        assertions_ = std::move(saved_a);
        assertion_names_ = std::move(saved_n);
        named_assertions_ = std::move(saved_na);
        for (size_t i = 0; i < assertions_.size(); ++i) {
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(assertion_names_[i], assertions_[i]);
            clausifier_->add_formula(assertions_[i], src);
        }
    }
    for (uint32_t i = 0; i < levels; ++i) {
        theory_.push();
        engine_->push();
        clausifier_->push();
        if (bv_theory_) bv_theory_->push();
        if (dl_solver_) dl_solver_->push();
#ifdef HELIX_HAS_LIBPOLY
        if (mcsat_bridge_) mcsat_bridge_->push();
#endif
        if (opt_ctx_) opt_ctx_->push();
        if (sygus_solver_) sygus_solver_->push(1);
        assertion_marks_.push_back(assertions_.size());
        named_assertion_marks_.push_back(named_assertions_.size());
        named_term_marks_.push_back(named_term_order_.size());
        rec_fun_def_marks_.push_back(rec_fun_defs_.size());
        rec_fun_axiom_marks_.push_back(rec_fun_axioms_.size());
        fp_rel_marks_.push_back(fp_rels_order_.size());
        fp_rule_marks_.push_back(fp_rules_.size());
        fp_query_marks_.push_back(fp_recorded_queries_.size());
        ++stack_level_;
    }
    model_valid_ = false;
    model_available_ = false;
    invalidate_abduct_and_find_synth();
    timeout_core_model_solver_.reset();
    bv_model_active_ = false;
    dl_model_active_ = false;
    dl_unsat_assump_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    mcsat_unsat_assump_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    bv_quant_unsat_core_active_ = false;
    bv_quant_unsat_assump_active_ = false;
    bv_unsat_core_active_ = false;
    bv_unsat_assump_active_ = false;
    bv_lrat_active_ = false;
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    last_result_ = LBool::UNKNOWN;
}

void HelixSolver::pop(uint32_t levels) {
    if (levels > stack_level_) throw SMTLIBException("Cannot pop beyond assertion stack level 0");
    engine_->clear_assumptions();
    for (uint32_t i = 0; i < levels; ++i) {
        --stack_level_;
        clausifier_->pop();
        engine_->pop(1);
        theory_.pop();
        if (bv_theory_) bv_theory_->pop(1);
        if (dl_solver_) dl_solver_->pop(1);
#ifdef HELIX_HAS_LIBPOLY
        if (mcsat_bridge_) mcsat_bridge_->pop_to(stack_level_);
#endif
        if (opt_ctx_) opt_ctx_->pop(1);
        if (sygus_solver_) sygus_solver_->pop(1);
        assertions_.resize(assertion_marks_.back());
        assertion_names_.resize(assertion_marks_.back());
        assertion_marks_.pop_back();
        named_assertions_.resize(named_assertion_marks_.back());
        named_assertion_marks_.pop_back();
        size_t ntm = named_term_marks_.back();
        if (assertion_error_level_ >= 0 && stack_level_ < static_cast<uint32_t>(assertion_error_level_)) {
            assertion_error_level_ = -1;
        }
        named_term_marks_.pop_back();
        while (named_term_order_.size() > ntm) {
            if (!options_.global_declarations()) {
                named_terms_.erase(named_term_order_.back());
            }
            named_term_order_.pop_back();
        }
        size_t rdm = rec_fun_def_marks_.back();
        rec_fun_def_marks_.pop_back();
        if (!options_.global_declarations()) {
            rec_fun_defs_.resize(rdm);
        }
        rec_fun_axioms_.resize(rec_fun_axiom_marks_.back());
        rec_fun_axiom_marks_.pop_back();
        size_t frm = fp_rel_marks_.back();
        fp_rel_marks_.pop_back();
        if (!options_.global_declarations()) {
            while (fp_rels_order_.size() > frm) {
                fp_rels_.erase(fp_rels_order_.back());
                fp_rels_order_.pop_back();
            }
        }
        fp_rules_.resize(fp_rule_marks_.back());
        fp_rule_marks_.pop_back();
        fp_recorded_queries_.resize(fp_query_marks_.back());
        fp_query_marks_.pop_back();
    }
    model_valid_ = false;
    model_available_ = false;
    invalidate_abduct_and_find_synth();
    timeout_core_model_solver_.reset();
    bv_model_active_ = false;
    dl_model_active_ = false;
    dl_unsat_assump_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    mcsat_unsat_assump_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    bv_quant_unsat_core_active_ = false;
    bv_quant_unsat_assump_active_ = false;
    bv_unsat_core_active_ = false;
    bv_unsat_assump_active_ = false;
    bv_lrat_active_ = false;
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    last_result_ = LBool::UNKNOWN;
}

LBool HelixSolver::assert_term(Term* term) {
    ensure_logic();
    if (!term->sort()->is_bool_sort()) {
        throw SMTLIBException("Asserted term must have sort Bool");
    }
    if (options_.strict_logic_check()) {
        try {
            theory_.validate_term_for_logic(term);
        } catch (...) {
            if (assertion_error_level_ < 0 || static_cast<int32_t>(stack_level_) < assertion_error_level_) {
                assertion_error_level_ = static_cast<int32_t>(stack_level_);
            }
            throw;
        }
    }
    engine_->clear_assumptions();
    assertions_.push_back(term);
    std::string label;
    extract_named_annotations(term, label);
    assertion_names_.push_back(label);
    if (!label.empty()) {
        named_assertions_.emplace_back(label, term);
    }
    if (opt_ctx_) {
        if (options_.produce_unsat_cores() && !label.empty()) {
            Term* lt = theory_.term(
                theory_.get_or_create_instantiated_fun(label, {}, {}, theory_.bool_sort(), 0));
            opt_ctx_->add_hard_tracked(term, lt);
        } else {
            opt_ctx_->add_hard(term);
        }
    }
    model_valid_ = false;
    model_available_ = false;
    invalidate_abduct_and_find_synth();
    timeout_core_model_solver_.reset();
    bv_model_active_ = false;
    dl_model_active_ = false;
    dl_unsat_assump_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    mcsat_unsat_assump_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    bv_quant_unsat_core_active_ = false;
    bv_quant_unsat_assump_active_ = false;
    bv_unsat_core_active_ = false;
    bv_unsat_assump_active_ = false;
    bv_lrat_active_ = false;
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    last_result_ = LBool::UNKNOWN;
    if (theory_.logic().is_finite_field() && !theory_.logic().is_quantified() &&
        theory_.logic().name() != "ALL" && theory_.logic().name() != "QF_ALL") {
        return LBool::UNKNOWN;
    }
    if (can_use_chc()) {
        chc_deferred_ = true;
        return LBool::UNKNOWN;
    }
    if (chc_deferred_) {
        replay_chc_deferred_to_clausifier();
        return LBool::UNKNOWN;
    }
    if (core_preproc_applied_) {
        auto saved_a = assertions_;
        auto saved_n = assertion_names_;
        auto saved_na = named_assertions_;
        init_engine();
        assertions_ = std::move(saved_a);
        assertion_names_ = std::move(saved_n);
        named_assertions_ = std::move(saved_na);
        for (size_t i = 0; i + 1 < assertions_.size(); ++i) {
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(assertion_names_[i], assertions_[i]);
            clausifier_->add_formula(assertions_[i], src);
        }
    }
    if (can_use_fast_bv() && (bv_deferred_ || assertions_.size() == 1)) {
        bv_deferred_ = true;
        return LBool::UNKNOWN;
    }
    if (bv_deferred_) replay_bv_deferred_to_clausifier();
    if (stack_level_ == 0 && can_use_core_preproc() && (core_deferred_ || assertions_.size() == 1)) {
        core_deferred_ = true;
        return LBool::UNKNOWN;
    }
    if (core_deferred_) flush_core_deferred(false);
    const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(label, term);
    clausifier_->add_formula(term, src);
    return engine_->is_unsat() ? LBool::UNSAT : LBool::UNKNOWN;
}

void HelixSolver::set_initial_value(Term* var, Term* value) {
    ensure_logic();
    if (!var || !value) throw SMTLIBException("initial value requires a variable and a value");
    if (!var->sort()->real_sort()->equals_sort(value->sort()->real_sort())) {
        throw SMTLIBException("initial value sort does not match variable sort");
    }
    for (auto& [v, x] : initial_values_) {
        if (v == var) {
            x = value;
            if (opt_ctx_) opt_ctx_->set_initial_value(var, value);
            return;
        }
    }
    initial_values_.emplace_back(var, value);
    if (opt_ctx_) opt_ctx_->set_initial_value(var, value);
}

LBool HelixSolver::check_sat_internal(bool has_assumptions, std::span<Term* const> assumptions) {
    ensure_logic();
    model_.reset();
    model_valid_ = false;
    model_available_ = false;
    timeout_core_model_solver_.reset();
    bv_model_active_ = false;
    dl_model_active_ = false;
    dl_unsat_assump_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    mcsat_unsat_assump_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    reason_unknown_ = ReasonUnknown::NONE;
    engine_->clear_assumptions();
    assump_lit_to_term_.clear();
    last_assumptions_.assign(assumptions.begin(), assumptions.end());

    timeout_.reset_cancel();
    timeout_.set_timeout_ms(options_.timeout_ms());

    // Reject proof / interpolant generation when String / RegLan theory is used,
    // and enable theory-aware branching so StringTheory::select_polarity() runs
    // without perturbing non-string logics.
    {
        const bool has_strings = (theory_.has_logic() && theory_.logic().is_string() &&
                                  theory_.logic().name() != "ALL" &&
                                  theory_.logic().name() != "HORN") ||
                                 assertions_contain_strings(has_assumptions, assumptions);
        if (has_strings && (options_.produce_proofs() || options_.produce_interpolants() ||
                            options_.proof_check_mode() ||
                            options_.effective_proof_mode() != ProofMode::NONE)) {
            throw SMTLIBException("Proof/interpolant generation is not supported for String theory");
        }
        engine_->set_theory_aware_branching(has_strings ? true : options_.theory_aware_branching());
    }

    // Native CHC solver route for `(set-logic HORN)`
    if (can_use_chc() && (!opt_ctx_ || opt_ctx_->num_objectives() == 0)) {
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
                last_was_chc_query_ = true;
                return LBool::UNKNOWN;
            }
        } else {
            chc::ChcSolveResult cr;
            {
                auto st = stats_.scope_state(sid_.st_chc);
                auto tm = stats_.scope_timer(sid_.time_chc);
                cr = chc_solver_->solve_problem(*pr.problem, &timeout_);
            }
            if (cr.status == LBool::SAT) {
                last_result_ = LBool::SAT;
                chc_model_active_ = true;
                last_was_chc_query_ = true;
                model_valid_ = true;
                return LBool::SAT;
            }
            if (cr.status == LBool::UNSAT) {
                last_result_ = LBool::UNSAT;
                last_was_chc_query_ = true;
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
                last_was_chc_query_ = true;
                if (timeout_.is_cancelled()) reason_unknown_ = ReasonUnknown::CANCELLED;
                else if (timeout_.is_termination_requested()) reason_unknown_ = ReasonUnknown::TIMEOUT;
                else reason_unknown_ = ReasonUnknown::INCOMPLETE;
                return LBool::UNKNOWN;
            }
        }
    }
    if (chc_deferred_) {
        replay_chc_deferred_to_clausifier();
    }

    if (opt_ctx_ && opt_ctx_->num_objectives() > 0) {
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
            opt_model_active_ = opt_ctx_->get_model().available;
            model_valid_ = true;
            if (options_.model_check_mode() && opt_model_active_ && assertion_error_level_ < 0) {
                for (Term* a : assertions_) {
                    if (opt_ctx_->evaluate_in_model(a) != theory_.true_term()) {
                        options_.logger().error("OMT model check failed on assertion");
                        break;
                    }
                }
            }
        } else if (r == LBool::UNSAT) {
            opt_unsat_core_active_ = track_opt_cores;
            opt_unsat_assump_active_ = has_assumptions && options_.produce_unsat_assumptions();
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

    // Classify quantified assertions for :sygus-inst dispatch coordination.
    const SygusInstSetting sygus_inst_setting = options_.sygus_inst();
    const bool sygus_inst_only = (sygus_inst_setting == SygusInstSetting::ONLY);
    bool formula_has_quant = false;
    bool formula_has_nia = false;
    bool formula_has_fp_term = false;
    {
        auto sort_has_fp_local = [](auto&& self, const Sort* s) -> bool {
            if (!s) return false;
            const Sort* rs = s->real_sort();
            if (rs->is_fp_sort() || rs->is_rm_sort()) return true;
            for (const Sort* arg : rs->args()) {
                if (self(self, arg)) return true;
            }
            return false;
        };
        std::unordered_set<const Term*> vis_si;
        std::vector<const Term*> stk_si(assertions_.begin(), assertions_.end());
        if (has_assumptions) stk_si.insert(stk_si.end(), assumptions.begin(), assumptions.end());
        while (!stk_si.empty()) {
            const Term* t = stk_si.back();
            stk_si.pop_back();
            if (!t || !vis_si.insert(t).second) continue;
            if (!formula_has_fp_term && sort_has_fp_local(sort_has_fp_local, t->sort())) {
                formula_has_fp_term = true;
            }
            if (t->is_quantified()) {
                formula_has_quant = true;
                for (TermVariable* tv : t->as_quant()->variables()) {
                    if (!formula_has_fp_term && sort_has_fp_local(sort_has_fp_local, tv->sort())) {
                        formula_has_fp_term = true;
                    }
                }
                stk_si.push_back(t->as_quant()->subformula());
            } else if (t->is_annotated()) {
                stk_si.push_back(t->as_annot()->subterm());
            } else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk_si.push_back(v);
                stk_si.push_back(t->as_let()->subterm());
            } else if (t->is_application()) {
                const auto* app = t->as_app();
                const FunctionSymbol* fn = app->function();
                if (!formula_has_fp_term && fn->is_intern() && fp::is_fp_operator_name(fn->name())) {
                    formula_has_fp_term = true;
                }
                if (!formula_has_nia && fn->is_intern() &&
                    (fn->name() == smtlib::MUL || fn->name() == smtlib::DIV ||
                     fn->name() == smtlib::MOD) &&
                    app->sort()->real_sort()->is_int_sort()) {
                    size_t non_const_args = 0;
                    for (Term* p : app->parameters()) {
                        if (!p->is_constant()) ++non_const_args;
                    }
                    if (non_const_args >= 2 || fn->name() == smtlib::DIV ||
                        fn->name() == smtlib::MOD) {
                        formula_has_nia = true;
                    }
                }
                if (fn->is_defined() && fn->definition()) stk_si.push_back(fn->definition());
                for (Term* p : app->parameters()) stk_si.push_back(p);
            } else if (t->is_lambda()) {
                for (TermVariable* tv : t->as_lambda()->variables()) {
                    if (!formula_has_fp_term && sort_has_fp_local(sort_has_fp_local, tv->sort())) {
                        formula_has_fp_term = true;
                    }
                }
                stk_si.push_back(t->as_lambda()->subterm());
            }
        }
    }
    const bool bypass_quant_pre_engines = sygus_inst_only && formula_has_quant;
    const Logics& cur_lg = theory_.logic();
    const bool is_all_lg = (cur_lg.name() == "ALL");
    const bool auto_quant_nia =
        formula_has_quant &&
        ((!is_all_lg && cur_lg.is_quantified() && cur_lg.is_nonlinear_arithmetic() &&
          cur_lg.is_has_integers()) ||
         (is_all_lg && formula_has_nia));
    const bool auto_quant_fp =
        formula_has_quant &&
        ((!is_all_lg && cur_lg.is_quantified() && cur_lg.is_floating_point()) ||
         (is_all_lg && formula_has_fp_term));
    bool activate_sygus_inst =
        (sygus_inst_setting == SygusInstSetting::ON) ||
        sygus_inst_only ||
        (sygus_inst_setting == SygusInstSetting::AUTO && (auto_quant_nia || auto_quant_fp));

    // SyGuS Inference (:sygus-inference = off|try|on):
    // Prove SAT for quantified formulas containing free uninterpreted functions by
    // synthesizing and strictly verifying closed-form definitions.
    const SygusInferenceMode sygus_inf_mode = options_.sygus_inference();
    std::vector<Term*> sygus_inf_assertions;
    if (sygus_inf_mode != SygusInferenceMode::OFF && formula_has_quant) {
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
        if (try_sygus_inference(sygus_inf_assertions, pre_budget_ms)) {
            return LBool::SAT;
        }
    }

    // Black-box structural/integer induction (:induct-mode = off|try|only, default OFF).
    // Strictly UNSAT-only and skipped when proofs/interpolants/push-pop/assumptions are active
    // (or when :produce-unsat-cores is active without InductSolver::used_assertion_indices()).
    const SideEngineMode induct_mode = options_.induct_mode();
    const bool induct_cores_ok = !options_.produce_unsat_cores() || induct_supports_unsat_cores();
    if (induct_mode != SideEngineMode::OFF &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        (formula_has_quant || !rec_fun_defs_.empty()) &&
        induct_cores_ok &&
        !options_.produce_proofs() &&
        !options_.produce_interpolants() && !options_.proof_check_mode() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
        if (!induct_solver_) {
            induct_solver_ = std::make_unique<induct::InductSolver>();
        }
        configure_side_engine_proof_trace(*induct_solver_, tptp_proof_trace_);
        LBool ind_res = induct_solver_->solve(*this, assertions_, rec_fun_defs_, rec_fun_axioms_, &timeout_);
        if (ind_res == LBool::UNSAT) {
            last_result_ = LBool::UNSAT;
            last_unsat_side_engine_ = LastUnsatSideEngine::Induct;
            reason_unknown_ = ReasonUnknown::NONE;
            if (options_.produce_unsat_cores()) {
                std::vector<uint32_t> used_idx;
                if (extract_side_engine_used_indices(*induct_solver_, used_idx)) {
                    side_engine_unsat_core_names_ =
                        collect_unsat_core_names_from_indices(used_idx);
                    induct_unsat_core_active_ = true;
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
    }

    // Standalone Finite Model Builder (:fmb-mode = off|try|only, default OFF).
    // Strictly SAT-only with exhaustive verification against all original assertions.
    // Skipped when proofs/interpolants/push-pop/assumptions/user-propagator are active.
    const SideEngineMode fmb_mode = options_.fmb_mode();
    if (fmb_mode != SideEngineMode::OFF &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        formula_has_quant && !has_user_propagator() &&
        rec_fun_defs_.size() == rec_fun_axioms_.size() &&
        !options_.produce_proofs() &&
        !options_.produce_interpolants() && !options_.proof_check_mode() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
        if (!fmb_solver_) {
            fmb_solver_ = std::make_unique<fmb::FmbSolver>();
        }
        LBool fmb_res = fmb_solver_->solve(theory_, assertions_, &timeout_);
        if (fmb_res == LBool::SAT) {
            last_result_ = LBool::SAT;
            fmb_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode() && assertion_error_level_ < 0) {
                std::string err;
                if (!fmb_solver_->check_assertions(theory_, assertions_, err)) {
                    options_.logger().error(err);
                }
            }
            return LBool::SAT;
        }
        if (fmb_mode == SideEngineMode::ONLY) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = timeout_.is_termination_requested()
                                  ? unknown_reason_from_timeout()
                                  : ReasonUnknown::INCOMPLETE;
            return LBool::UNKNOWN;
        }
    }

    // Standalone First-Order Superposition + AVATAR (:fo-sup-mode = off|try|only, default OFF).
    // Strictly UNSAT-only and skipped when proofs/interpolants/push-pop/assumptions are active
    // (or when :produce-unsat-cores is active without FoSolver::used_assertion_indices()).
    const SideEngineMode fo_mode = options_.fo_sup_mode();
    const bool fo_cores_ok = !options_.produce_unsat_cores() || fo_supports_unsat_cores();
    if (fo_mode != SideEngineMode::OFF &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        formula_has_quant &&
        fo_cores_ok &&
        !options_.produce_proofs() &&
        !options_.produce_interpolants() && !options_.proof_check_mode() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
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
            last_unsat_side_engine_ = LastUnsatSideEngine::Fo;
            reason_unknown_ = ReasonUnknown::NONE;
            if (options_.produce_unsat_cores()) {
                std::vector<uint32_t> used_idx;
                if (extract_side_engine_used_indices(*fo_solver_, used_idx)) {
                    side_engine_unsat_core_names_ =
                        collect_unsat_core_names_from_indices(used_idx);
                    fo_unsat_core_active_ = true;
                }
            }
            return LBool::UNSAT;
        }
        if (fo_res == LBool::SAT && allow_fo_sat) {
            last_result_ = LBool::SAT;
            reason_unknown_ = ReasonUnknown::NONE;
            model_valid_ = false;
            model_available_ = false;
            fo_sat_no_model_ = true;
            return LBool::SAT;
        }
        if (fo_mode == SideEngineMode::ONLY) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = timeout_.is_termination_requested()
                                  ? unknown_reason_from_timeout()
                                  : ReasonUnknown::INCOMPLETE;
            return LBool::UNKNOWN;
        }
    }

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
        bv_unsat_core_active_ = false;
        bv_unsat_assump_active_ = false;
        bv_lrat_active_ = false;
        bv_quant_unsat_core_active_ = false;
        bv_quant_unsat_assump_active_ = false;
        bool track_cores = options_.produce_unsat_cores();
        bool track_assumps = options_.produce_unsat_assumptions();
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
                bv_quant_unsat_core_active_ = track_cores;
                bv_quant_unsat_assump_active_ = track_assumps;
                return LBool::UNSAT;
            }
            if (bqr == bv::BvResult::SAT) {
                last_result_ = LBool::SAT;
                bv_quant_model_active_ = true;
                model_valid_ = true;
                if (options_.model_check_mode()) {
                    std::string err;
                    if (!bv_quant_->check_assertions(assertions_, err)) {
                        options_.logger().error(err);
                    } else if (has_assumptions && !assumptions.empty()) {
                        std::vector<Term*> assump_vec(assumptions.begin(), assumptions.end());
                        if (!bv_quant_->check_assertions(assump_vec, err)) {
                            options_.logger().error(err);
                        }
                    }
                }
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
            bv_unsat_core_active_ = track_cores;
            bv_unsat_assump_active_ = track_assumps;
            bv_lrat_active_ = want_lrat && bv_theory_->lrat_mode();
            if (bv_lrat_active_ && options_.proof_check_mode()) {
                auto st = stats_.scope_state(sid_.st_proof_check);
                auto tm = stats_.scope_timer(sid_.time_proof_check);
                std::string err;
                LratStats lstats;
                if (!verify_lrat_indexed(bv_theory_->traced_original_clauses(),
                                         bv_theory_->last_lrat_proof(),
                                         bv_theory_->last_sat_assumptions(),
                                         err, &lstats)) {
                    options_.logger().error("LRAT proof check failed: " + err);
                }
            }
            return LBool::UNSAT;
        }
        if (bvr == bv::BvResult::SAT) {
            last_result_ = LBool::SAT;
            bv_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode()) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                std::string err;
                if (!bv_theory_->check_assertions(assertions_, err)) {
                    options_.logger().error(err);
                } else if (has_assumptions && !assumptions.empty()) {
                    std::vector<Term*> assump_vec(assumptions.begin(), assumptions.end());
                    if (!bv_theory_->check_assertions(assump_vec, err)) {
                        options_.logger().error(err);
                    }
                }
            }
            return LBool::SAT;
        }
        if (bvr == bv::BvResult::UNKNOWN) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = unknown_reason_from_timeout();
            return LBool::UNKNOWN;
        }
        // UNSUPPORTED -> fall back cleanly to bv_to_int + DPLLEngine (after FP soundness guard below)
        bv_theory_->reset();
        }
    } else if (bv_theory_ && bv_theory_->has_synced_state()) {
        bv_theory_->reset();
    }

    // Soundness guard: if a formula contains FloatingPoint / RoundingMode terms that could not
    // be handled by BvTheory / BvQuantSolver (e.g. mixed FP + symbolic Real/Int/Datatypes,
    // symbolic fp.to_real, lambdas over FP, or proofs/interpolants on FP), return UNKNOWN instead
    // of falling through to DPLLEngine (which would treat FP operators as uninterpreted!).
    // When SyGuS-Inst is active on quantified FP, allow DPLLEngine in UNSAT-only mode so exact
    // rewritten ground FP counterexamples can prove UNSAT while never claiming unsound SAT.
    bool fp_dpll_unsat_only = false;
    {
        bool saw_fp = formula_has_fp_term;
        if (saw_fp) {
            if (formula_has_quant && activate_sygus_inst) {
                fp_dpll_unsat_only = true;
            } else {
                last_result_ = LBool::UNKNOWN;
                reason_unknown_ = ReasonUnknown::INCOMPLETE;
                return LBool::UNKNOWN;
            }
        }
    }

    if (bv_deferred_) {
        replay_bv_deferred_to_clausifier();
    }

    // Fast path: incremental Floyd-Warshall for pure QF_IDL / QF_RDL
    // (supports push/pop, check-sat-assuming, and unsat assumptions; falls back on proofs/cores/interpolants/on_clause).
    if (options_.diff_logic_fast() && dl_solver_ && dl::DiffLogicSolver::can_handle(theory_) &&
        !on_clause_cb_ && !has_user_propagator() &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
        dl_unsat_assump_active_ = false;
        dl_solver_->set_random_seed(static_cast<uint64_t>(options_.random_seed()));
        dl_solver_->set_resource_limit(options_.resource_limit() > 0
                                           ? static_cast<uint64_t>(options_.resource_limit())
                                           : 0ULL);
        dl_solver_->set_theory_aware_branching(options_.theory_aware_branching());
        bool is_int_dl = (theory_.logic().name() == "QF_IDL");
        bool track_assumps = options_.produce_unsat_assumptions();
        dl::DlResult dlr;
        {
            auto st = stats_.scope_state(sid_.st_dl);
            auto tm = stats_.scope_timer(sid_.time_dl);
            dlr = dl_solver_->solve(assertions_, assertion_marks_, assumptions, is_int_dl);
        }
        if (dlr == dl::DlResult::UNSAT) {
            last_result_ = LBool::UNSAT;
            dl_unsat_assump_active_ = track_assumps && has_assumptions;
            return LBool::UNSAT;
        }
        if (dlr == dl::DlResult::SAT) {
            last_result_ = LBool::SAT;
            dl_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode()) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                std::string err;
                if (!dl_solver_->check_assertions(assertions_, err)) {
                    options_.logger().error(err);
                } else if (has_assumptions && !assumptions.empty()) {
                    std::vector<Term*> assump_vec(assumptions.begin(), assumptions.end());
                    if (!dl_solver_->check_assertions(assump_vec, err)) {
                        options_.logger().error(err);
                    }
                }
            }
            return LBool::SAT;
        }
        if (dlr == dl::DlResult::UNKNOWN) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = unknown_reason_from_timeout();
            return LBool::UNKNOWN;
        }
        dl_solver_->reset();
    }

    // Tier 2 fast path: Exists-Forall CEGAR solver with MBP generalization (non-proof/non-core/level-0).
    if (!bypass_quant_pre_engines && options_.ef_solver() != "off" && ef_solver_ && ef::EfSolver::can_handle(theory_) &&
        !has_user_propagator() &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        !options_.produce_unsat_assumptions() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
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
            ef_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode()) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                std::string err;
                if (!ef_solver_->check_assertions(assertions_, err)) {
                    options_.logger().error(err);
                }
            }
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
    }

    // Tier 2B: Game-theoretic arbitrary-alternation QSAT solver powered by multi-theory MBP!
    if (!bypass_quant_pre_engines && options_.qsat_solver() != "off" && qsat_solver_ && ef::QsatSolver::can_handle(theory_) &&
        !has_user_propagator() &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        !options_.produce_unsat_assumptions() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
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
            qsat_model_active_ = true;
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
    }

    // Exact LRA quantifier elimination (handles nested/alternating ForAll/Exists in LRA/ALL).
    // Safe even when :produce-unsat-assumptions is enabled as long as no assumptions are passed.
    if (!bypass_quant_pre_engines && !has_user_propagator() && stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        options_.effective_proof_mode() == ProofMode::NONE) {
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
        if (has_any_quant) {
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
        }
    }

    bool nia_bv_attempted = false;
#ifdef HELIX_HAS_LIBPOLY
    // SAT-only fast pre-pass for small bounded QF_NIA formulas in auto mode:
    // under-approximates to QF_BV with exact BigInt verification before invoking MCSAT.
    if (options_.mcsat_mode() == "auto" && options_.resource_limit() == 0 && nia_bv_solver_ &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        !on_clause_cb_ && !has_user_propagator() &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        !options_.produce_unsat_assumptions() &&
        options_.effective_proof_mode() == ProofMode::NONE &&
        nia::NiaBvApproxSolver::can_handle(theory_, assertions_, assumptions)) {
        nia_bv_attempted = true;
        int64_t budget_ms = 80;
        if (options_.timeout_ms() > 0) {
            budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(1, options_.timeout_ms() / 10));
        }
        nia::NiaBvResult nr;
        {
            auto st = stats_.scope_state(sid_.st_nia_bv);
            auto tm = stats_.scope_timer(sid_.time_nia_bv);
            nr = nia_bv_solver_->solve(assertions_, options_.sat_solver(), budget_ms);
        }
        if (nr == nia::NiaBvResult::SAT) {
            last_result_ = LBool::SAT;
            nia_bv_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode()) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                std::string err;
                if (!nia_bv_solver_->check_assertions(assertions_, err)) {
                    options_.logger().error(err);
                }
            }
            return LBool::SAT;
        }
        nia_bv_solver_->reset();
    }

    // Independent MCSAT engine for QF_NRA, QF_NIA, QF_NIRA (and pure Bool/Int/Real ALL).
    if (options_.mcsat_mode() != "off" && mcsat_bridge_ &&
        !on_clause_cb_ && !has_user_propagator() &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        options_.effective_proof_mode() == ProofMode::NONE &&
        mcsat::HelixMcsatBridge::can_handle(theory_, assertions_, assumptions, options_.mcsat_mode())) {
        mcsat_unsat_assump_active_ = false;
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
            mcsat_unsat_assump_active_ = options_.produce_unsat_assumptions() && has_assumptions;
            return LBool::UNSAT;
        }
        if (mr == mcsat::BridgeResult::SAT) {
            last_result_ = LBool::SAT;
            mcsat_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode()) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                std::string err;
                if (!mcsat_bridge_->check_assertions(assertions_, err)) {
                    options_.logger().error(err);
                } else if (has_assumptions && !assumptions.empty()) {
                    std::vector<Term*> assump_vec(assumptions.begin(), assumptions.end());
                    if (!mcsat_bridge_->check_assertions(assump_vec, err)) {
                        options_.logger().error(err);
                    }
                }
            }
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
    }
#endif

    // Finite fields require the MCSAT FF plugin; return unknown instead of falling through
    // to DPLLEngine (which would treat ff.* as uninterpreted functions).
    if (theory_.logic().is_finite_field() && !theory_.logic().is_quantified() &&
        theory_.logic().name() != "ALL" && theory_.logic().name() != "QF_ALL") {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }
    {
        bool saw_ff = false;
        std::unordered_set<const Term*> vis_ff;
        std::vector<const Term*> stk_ff(assertions_.begin(), assertions_.end());
        if (has_assumptions) stk_ff.insert(stk_ff.end(), assumptions.begin(), assumptions.end());
        while (!stk_ff.empty() && !saw_ff) {
            const Term* t = stk_ff.back();
            stk_ff.pop_back();
            if (!t || !vis_ff.insert(t).second) continue;
            if (t->sort()->real_sort()->is_finite_field_sort()) { saw_ff = true; break; }
            if (t->is_annotated()) stk_ff.push_back(t->as_annot()->subterm());
            else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk_ff.push_back(v);
                stk_ff.push_back(t->as_let()->subterm());
            } else if (t->is_quantified()) {
                for (TermVariable* tv : t->as_quant()->variables()) {
                    if (tv->sort()->real_sort()->is_finite_field_sort()) { saw_ff = true; break; }
                }
                stk_ff.push_back(t->as_quant()->subformula());
            } else if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk_ff.push_back(p);
            }
        }
        if (saw_ff) {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
            return LBool::UNKNOWN;
        }
    }

    // SAT-only fast path: bounded QF_NIA -> QF_BV under-approximation with exact BigInt verification.
    if (!nia_bv_attempted && nia_bv_solver_ &&
        stack_level_ == 0 && (!has_assumptions || assumptions.empty()) &&
        !options_.produce_proofs() && !options_.proof_check_mode() &&
        !options_.produce_interpolants() && !options_.produce_unsat_cores() &&
        !options_.produce_unsat_assumptions() &&
        options_.effective_proof_mode() == ProofMode::NONE &&
        nia::NiaBvApproxSolver::can_handle(theory_, assertions_, assumptions)) {
        int64_t budget_ms = 250;
        if (options_.timeout_ms() > 0) {
            budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(1, options_.timeout_ms() / 4));
        }
        nia::NiaBvResult nr;
        {
            auto st = stats_.scope_state(sid_.st_nia_bv);
            auto tm = stats_.scope_timer(sid_.time_nia_bv);
            nr = nia_bv_solver_->solve(assertions_, options_.sat_solver(), budget_ms);
        }
        if (nr == nia::NiaBvResult::SAT) {
            last_result_ = LBool::SAT;
            nia_bv_model_active_ = true;
            model_valid_ = true;
            if (options_.model_check_mode()) {
                auto st = stats_.scope_state(sid_.st_model_check);
                auto tm = stats_.scope_timer(sid_.time_model_check);
                std::string err;
                if (!nia_bv_solver_->check_assertions(assertions_, err)) {
                    options_.logger().error(err);
                }
            }
            return LBool::SAT;
        }
        nia_bv_solver_->reset();
    }

    if (core_deferred_) {
        flush_core_deferred(!has_assumptions || assumptions.empty());
    } else if (core_preproc_applied_ && has_assumptions && !assumptions.empty()) {
        auto saved_a = assertions_;
        auto saved_n = assertion_names_;
        auto saved_na = named_assertions_;
        init_engine();
        assertions_ = std::move(saved_a);
        assertion_names_ = std::move(saved_n);
        named_assertions_ = std::move(saved_na);
        for (size_t i = 0; i < assertions_.size(); ++i) {
            const SourceAnnotation* src = engine_->own_annotation<SourceAnnotation>(assertion_names_[i], assertions_[i]);
            clausifier_->add_formula(assertions_[i], src);
        }
    }

    if (has_assumptions && !assumptions.empty()) {
        std::vector<Literal> lits;
        lits.reserve(assumptions.size());
        for (Term* a : assumptions) {
            if (options_.strict_logic_check()) {
                theory_.validate_term_for_logic(a);
            }
            Literal l = clausifier_->to_assumption_literal(a);
            lits.push_back(l);
            assump_lit_to_term_[l] = a;
        }
        engine_->set_assumptions(std::move(lits));
    }

    for (const auto& [var, val] : initial_values_) {
        Term* hint = var->sort()->is_bool_sort() ? var : theory_.mk_eq(var, val);
        Literal l = clausifier_->to_literal(hint);
        if (l.is_null()) continue;
        bool want_true = !var->sort()->is_bool_sort() || val == theory_.true_term();
        // preferred_sign == true selects the negative polarity of the atom.
        engine_->set_preferred_sign(l.get_atom(), want_true ? l.is_negated() : !l.is_negated());
    }

    if (quant_) {
        quant_->set_sygus_inst_active(activate_sygus_inst);
        quant_->set_sygus_inst_only(sygus_inst_only);
    }

    engine_->set_completeness(DPLLEngine::COMPLETE);

    bool sat;
    {
        auto st = stats_.scope_state(sid_.st_cdcl_t);
        auto tm = stats_.scope_timer(sid_.time_solve);
        sat = engine_->solve();
    }
    if (!sat) {
        last_result_ = LBool::UNSAT;
        if (options_.proof_check_mode()) {
            auto st = stats_.scope_state(sid_.st_proof_check);
            auto tm = stats_.scope_timer(sid_.time_proof_check);
            std::string err;
            if (!ProofEngine::check_proof(theory_, engine_->get_proof(), err, linar_.get())) {
                options_.logger().error("Proof check failed: " + err);
            } else if (options_.effective_proof_mode() == ProofMode::FULL) {
                Term* pf = ProofEngine::build_proof_term(theory_, engine_->get_proof(),
                                                         options_.proof_transformation(),
                                                         ProofMode::FULL);
                const auto aux_defs = clausifier_ ? clausifier_->aux_definitions()
                                                  : std::vector<std::pair<Term*, Term*>>{};
                std::vector<Term*> allowed = assertions_;
                allowed.insert(allowed.end(), last_assumptions_.begin(), last_assumptions_.end());
                const std::vector<Term*>* prov_ptr = &allowed;
                if (theory_.logic().is_bit_vector()) {
                    for (Term* t : allowed) {
                        std::vector<Term*> st{t};
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
                        while (!st.empty()) {
                            Term* x = st.back(); st.pop_back();
                            if (!x || !vis.insert(x).second) continue;
                            if (BvToIntUtils::sort_has_bv(x->sort())) { prov_ptr = nullptr; break; }
                            if (x->is_application()) for (Term* p : x->as_app()->parameters()) st.push_back(p);
                            else if (x->is_quantified()) st.push_back(x->as_quant()->subformula());
                            else if (x->is_let()) { st.push_back(x->as_let()->subterm()); for (Term* v : x->as_let()->values()) st.push_back(v); }
                            else if (x->is_annotated()) st.push_back(x->as_annot()->subterm());
                        }
                        if (!prov_ptr) break;
                    }
                }
                if (!ProofEngine::check_resolute_proof(theory_, pf, err, nullptr, true, &aux_defs, prov_ptr)) {
                    options_.logger().error("Resolute proof check failed: " + err);
                }
            }
        }
        return LBool::UNSAT;
    }

    int comp = engine_->get_completeness();
    if (fp_dpll_unsat_only) {
        comp = DPLLEngine::INCOMPLETE_THEORY;
    } else if (quant_->has_active_quantifiers() && !quant_->is_verified()) {
        comp = DPLLEngine::INCOMPLETE_QUANTIFIER;
    } else if (clausifier_->saw_nonquant_incomplete() && comp == DPLLEngine::COMPLETE) {
        comp = DPLLEngine::INCOMPLETE_THEORY;
    } else if (clausifier_->saw_incomplete() && !quant_->is_verified() && comp == DPLLEngine::COMPLETE) {
        comp = DPLLEngine::INCOMPLETE_THEORY;
    }

    if (comp != DPLLEngine::COMPLETE) {
        // Fallback SyGuS inference attempt in :sygus-inference=try mode when normal solving
        // returned UNKNOWN (and timeout/cancellation was not triggered).
        if (sygus_inf_mode == SygusInferenceMode::TRY && formula_has_quant &&
            !sygus_inf_assertions.empty() && !timeout_.is_termination_requested()) {
            int64_t fb_budget_ms = 2000;
            if (options_.timeout_ms() > 0) {
                fb_budget_ms = std::min<int64_t>(fb_budget_ms, std::max<int64_t>(50, timeout_.remaining_ms()));
            }
            if (try_sygus_inference(sygus_inf_assertions, fb_budget_ms)) {
                return LBool::SAT;
            }
        }
        last_result_ = LBool::UNKNOWN;
        if (comp == DPLLEngine::INCOMPLETE_TIMEOUT) reason_unknown_ = ReasonUnknown::TIMEOUT;
        else if (comp == DPLLEngine::INCOMPLETE_MEMOUT) reason_unknown_ = ReasonUnknown::MEMOUT;
        else if (comp == DPLLEngine::INCOMPLETE_CANCELLED) reason_unknown_ = ReasonUnknown::CANCELLED;
        else reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }

    last_result_ = LBool::SAT;
    if (options_.model_check_mode()) {
        auto st = stats_.scope_state(sid_.st_model_check);
        auto tm = stats_.scope_timer(sid_.time_model_check);
        ensure_model_built();
        std::string err;
        if (!model_->check_assertions(assertions_, err)) {
            options_.logger().error(err);
        } else if (has_assumptions && !assumptions.empty()) {
            std::vector<Term*> assump_vec(assumptions.begin(), assumptions.end());
            if (!model_->check_assertions(assump_vec, err)) {
                options_.logger().error(err);
            }
        }
        if (options_.proof_check_mode()) {
            Term* mp = model_->build_model_proof(assertions_);
            if (!ModelProver::check_model_proof(theory_, assertions_, mp, err)) {
                options_.logger().error(err);
            }
        }
    }
    return LBool::SAT;
}

LBool HelixSolver::check_sat() {
    stats_.inc(sid_.check_sat_calls);
    auto wt = stats_.scope_timer(sid_.time_total);
    auto ct = stats_.scope_timer(sid_.cpu_time);
    LBool r = check_sat_internal(false, {});
    if (r == LBool::SAT && assertion_error_level_ >= 0) {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = ReasonUnknown::INCOMPLETE;
        model_valid_ = false;
        return record_check_sat_result(LBool::UNKNOWN);
    }
    return record_check_sat_result(r);
}

LBool HelixSolver::check_sat_assuming(std::span<Term* const> assumptions) {
    stats_.inc(sid_.check_sat_calls);
    auto wt = stats_.scope_timer(sid_.time_total);
    auto ct = stats_.scope_timer(sid_.cpu_time);
    LBool r = check_sat_internal(true, assumptions);
    if (r == LBool::SAT && assertion_error_level_ >= 0) {
        last_result_ = LBool::UNKNOWN;
        reason_unknown_ = ReasonUnknown::INCOMPLETE;
        model_valid_ = false;
        return record_check_sat_result(LBool::UNKNOWN);
    }
    return record_check_sat_result(r);
}

std::vector<Term*> HelixSolver::get_assertions() const {
    if (!options_.produce_assertions()) {
        throw SMTLIBException("Option :produce-assertions is not enabled");
    }
    return assertions_;
}

Term* HelixSolver::get_proof() {
    if (options_.effective_proof_mode() == ProofMode::NONE) {
        throw SMTLIBException("Option :produce-proofs is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No proof available (formula is not unsat)");
    }
    return ProofEngine::build_proof_term(theory_, engine_->get_proof(),
                                         options_.proof_transformation(),
                                         options_.effective_proof_mode());
}

const Clause* HelixSolver::last_unsat_proof_clause() const noexcept {
    return (last_result_ == LBool::UNSAT && engine_) ? engine_->get_proof() : nullptr;
}

void HelixSolver::set_record_farkas(bool enable) noexcept {
    record_farkas_ = enable;
    if (engine_) engine_->set_record_la_annots(enable);
    if (linar_) linar_->set_record_farkas(enable);
}

const std::vector<std::unique_ptr<LAAnnotation>>& HelixSolver::recent_farkas() const noexcept {
    static const std::vector<std::unique_ptr<LAAnnotation>> kEmpty;
    return linar_ ? linar_->recent_farkas() : kEmpty;
}

const std::vector<const LAAnnotation*>& HelixSolver::recent_farkas_ptrs() const noexcept {
    static const std::vector<const LAAnnotation*> kEmpty;
    return linar_ ? linar_->recent_farkas_ptrs() : kEmpty;
}

const std::vector<const IAnnotation*>& HelixSolver::conflict_la_annots() const noexcept {
    static const std::vector<const IAnnotation*> kEmpty;
    return engine_ ? engine_->conflict_la_annots() : kEmpty;
}

SMTAffineTerm HelixSolver::linvar_to_affine(const LinVar* v) const {
    return linar_ ? linar_->linvar_to_affine(v) : SMTAffineTerm{};
}

AletheExportContext HelixSolver::alethe_export_context() const {
    AletheExportContext ctx;
    ctx.assertions = assertions_;
    ctx.assumptions = last_assumptions_;
    for (const auto& [name, term] : named_assertions_) {
        if (!term) continue;
        Term* raw = term;
        while (raw && raw->is_annotated()) raw = raw->as_annot()->subterm();
        if (raw) ctx.assertion_names.emplace(raw, name);
    }
    if (clausifier_) {
        ctx.aux_defs = clausifier_->aux_definitions();
    }
    return ctx;
}

std::string HelixSolver::get_proof_string() {
    if (options_.effective_proof_mode() == ProofMode::NONE) {
        throw SMTLIBException("Option :produce-proofs is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No proof available (formula is not unsat)");
    }
    if (options_.proof_format() == "lrat" && bv_lrat_active_) {
        return bv_theory_->last_lrat_proof();
    }
    if (options_.proof_format() == "alethe") {
        Term* resolute = ProofEngine::build_proof_term(theory_, engine_->get_proof(),
                                                       options_.proof_transformation(),
                                                       ProofMode::FULL);
        AletheExportContext ctx = alethe_export_context();
        return AletheProof::export_from_resolute(theory_, resolute, nullptr, &ctx);
    }
    return print_term::format_term(get_proof(), options_.print_terms_cse());
}

void HelixSolver::clone_declarations_to(HelixSolver& checker, bool include_rec_fun_defs) {
    ensure_logic();
    checker.set_logic(theory_.logic().name());
    std::unordered_map<SortSymbol*, SortSymbol*> dt_sym_map;
    std::unordered_map<SortSymbol*, Sort*> dt_var_map;
    std::vector<SortSymbol*> defined_sorts;
    for (const auto& e : theory_.declared_sorts()) {
        SortSymbol* ss = e.value;
        if (ss->is_internal()) continue;
        if (ss->is_defined()) {
            defined_sorts.push_back(ss);
            continue;
        }
        if (ss->is_datatype()) {
            dt_sym_map[ss] = checker.theory().declare_datatype_symbol(ss->name(), ss->num_params());
        } else {
            checker.declare_sort(ss->name(), ss->num_params());
        }
    }
    std::function<Sort*(Sort*)> clone_sort = [&](Sort* s) -> Sort* {
        Sort* rs = s->real_sort();
        if (rs->symbol()->is_sort_variable()) {
            if (auto vit = dt_var_map.find(rs->symbol()); vit != dt_var_map.end()) return vit->second;
        }
        std::vector<Sort*> cargs;
        cargs.reserve(rs->num_args());
        for (Sort* a : rs->args()) cargs.push_back(clone_sort(a));
        return checker.theory().get_sort(rs->name(), rs->indices(), cargs);
    };
    for (const auto& [old_sym, new_sym] : dt_sym_map) {
        std::vector<Sort*> new_params;
        dt_var_map.clear();
        for (uint32_t pi = 0; pi < old_sym->dt_params().size(); ++pi) {
            Sort* op = old_sym->dt_params()[pi];
            Sort* np = checker.theory().create_sort_variable(op->name(), pi);
            dt_var_map[op->symbol()] = np;
            new_params.push_back(np);
        }
        std::vector<DataTypeConstructor> new_ctors;
        for (const auto& oc : old_sym->dt_constructors()) {
            DataTypeConstructor nc;
            nc.name = checker.theory().intern_string(oc.name);
            for (size_t si = 0; si < oc.selectors.size(); ++si) {
                nc.selectors.push_back(checker.theory().intern_string(oc.selectors[si]));
                nc.selector_sorts.push_back(clone_sort(oc.selector_sorts[si]));
            }
            new_ctors.push_back(std::move(nc));
        }
        checker.theory().register_datatype_constructors(new_sym, new_params, new_ctors);
    }
    dt_var_map.clear();
    for (SortSymbol* ds : defined_sorts) {
        if (ds->num_params() == 0 && ds->definition()) {
            checker.define_sort(ds->name(), {}, clone_sort(ds->definition()));
        }
    }
    std::unordered_set<const FunctionSymbol*> rec_fns;
    if (include_rec_fun_defs && !rec_fun_defs_.empty()) {
        rec_fns.reserve(rec_fun_defs_.size() * 2 + 1);
        for (const RecFunDef& d : rec_fun_defs_) {
            if (d.fn) rec_fns.insert(d.fn);
        }
    }
    for (FunctionSymbol* fsym : theory_.all_declared_funs_order()) {
        if (!fsym->is_uninterpreted() || fsym->is_defined() ||
            fsym->is_constructor() || fsym->is_selector() || fsym->is_tester()) continue;
        if (rec_fns.count(fsym)) continue;
        std::vector<Sort*> ps;
        for (Sort* s : fsym->param_sorts()) ps.push_back(clone_sort(s));
        checker.declare_fun(fsym->name(), ps, clone_sort(fsym->return_sort()));
    }
    if (include_rec_fun_defs && !rec_fun_defs_.empty()) {
        std::ostringstream ss;
        ss << "(define-funs-rec (";
        for (const RecFunDef& d : rec_fun_defs_) {
            if (!d.fn || !d.body) continue;
            ss << "(" << print_term::quote_identifier(d.fn->name()) << " (";
            for (TermVariable* p : d.params) {
                ss << "(" << print_term::quote_identifier(p->name()) << " "
                   << p->sort()->to_string() << ")";
            }
            ss << ") " << d.fn->return_sort()->to_string() << ")";
        }
        ss << ") (";
        for (const RecFunDef& d : rec_fun_defs_) {
            if (!d.fn || !d.body) continue;
            ss << print_term::format_term(d.body, false) << " ";
        }
        ss << "))\n";
        std::ostringstream silent_out;
        SMTLIB2Parser parser(checker, checker.options(), silent_out);
        std::istringstream iss(ss.str());
        parser.parse_stream(iss);
    }
}

std::vector<Term*> HelixSolver::get_unsat_core() {
    if (!options_.produce_unsat_cores()) {
        throw SMTLIBException("Option :produce-unsat-cores is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No unsat core available (formula is not unsat)");
    }
    if (opt_unsat_core_active_ && opt_ctx_) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> tracked_labels;
        tracked_labels.reserve(named_assertions_.size() * 2 + 1);
        for (const auto& [lbl, _] : named_assertions_) {
            tracked_labels.insert(theory_.term(
                theory_.get_or_create_instantiated_fun(lbl, {}, {}, theory_.bool_sort(), 0)));
        }
        std::vector<Term*> core;
        for (Term* c : opt_ctx_->get_unsat_core()) {
            if (tracked_labels.count(c)) core.push_back(c);
        }
        return core;
    }
    std::vector<std::string> names = (induct_unsat_core_active_ || fo_unsat_core_active_)
        ? side_engine_unsat_core_names_
        : (bv_quant_unsat_core_active_
               ? bv_quant_->unsat_core_names()
               : (bv_unsat_core_active_
                      ? bv_theory_->unsat_core_names()
                      : (engine_->is_proof_generation_enabled()
                             ? ProofEngine::collect_unsat_core_names(engine_->get_proof())
                             : engine_->get_unsat_core_names())));
    if (options_.core_minimize() && names.size() > 1) {
        std::vector<std::string> dedup;
        std::unordered_set<std::string> core_set;
        for (const auto& n : names) {
            if (core_set.insert(n).second) dedup.push_back(n);
        }
        if (dedup.size() > 1) {
            DefaultLogger silent;
            silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
            OptionMap opts(silent, false);
            opts.set(":produce-unsat-assumptions", true);
            opts.set(":core.minimize", false);
            if (options_.timeout_ms() > 0) {
                opts.set(smtlib::TIMEOUT, options_.timeout_ms());
            }
            HelixSolver checker(opts);
            clone_declarations_to(checker);
            std::unordered_map<std::string, Term*> lbl_to_act;
            uint64_t act_ctr = 0;
            for (const auto& n : dedup) {
                FunctionSymbol* fn = checker.theory().get_or_create_fresh_aux_fun(
                    "@mus_act." + std::to_string(act_ctr++), {}, checker.theory().bool_sort());
                lbl_to_act[n] = checker.theory().term(fn);
            }
            SMTLIB2Parser parser(checker, opts, std::cerr);
            for (Term* a : assertions_) {
                std::string lbl;
                extract_named_annotations(a, lbl);
                if (lbl.empty()) {
                    checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
                } else if (auto it = lbl_to_act.find(lbl); it != lbl_to_act.end()) {
                    Term* parsed_a = parser.parse_term_from_string(print_term::format_term(a, false));
                    checker.assert_term(checker.theory().mk_implies(it->second, parsed_a));
                }
            }
            for (Term* a : last_assumptions_) {
                checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
            std::vector<std::string> req_names;
            std::vector<std::string> unk_names = dedup;
            while (!unk_names.empty()) {
                std::string cand = std::move(unk_names.back());
                unk_names.pop_back();
                std::vector<Term*> assumps;
                assumps.reserve(req_names.size() + unk_names.size());
                for (const auto& n : req_names) assumps.push_back(lbl_to_act[n]);
                for (const auto& n : unk_names) assumps.push_back(lbl_to_act[n]);
                LBool r = checker.check_sat_assuming(assumps);
                if (r == LBool::SAT) {
                    req_names.push_back(std::move(cand));
                } else if (r == LBool::UNSAT) {
                    std::unordered_set<Term*> failed;
                    for (Term* ft : checker.get_unsat_assumptions()) failed.insert(ft);
                    std::vector<std::string> next_unk;
                    next_unk.reserve(unk_names.size());
                    for (auto& n : unk_names) {
                        if (failed.count(lbl_to_act[n])) next_unk.push_back(std::move(n));
                    }
                    unk_names = std::move(next_unk);
                } else {
                    req_names.push_back(std::move(cand));
                    for (auto& n : unk_names) req_names.push_back(std::move(n));
                    unk_names.clear();
                    break;
                }
            }
            names = std::move(req_names);
        }
    }
    std::vector<Term*> core;
    for (const auto& n : names) {
        core.push_back(theory_.term(theory_.get_or_create_instantiated_fun(n, {}, {}, theory_.bool_sort(), 0)));
    }
    if (options_.unsat_core_check_mode() && !bv_unsat_core_active_ && !bv_quant_unsat_core_active_) {
        std::unordered_set<std::string> core_set(names.begin(), names.end());
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        if (options_.timeout_ms() > 0) {
            opts.set(smtlib::TIMEOUT, options_.timeout_ms());
        }
        if (fo_unsat_core_active_) {
            opts.set(smtlib::FO_SUP_MODE,
                     std::string(options_.fo_sup_mode() == SideEngineMode::ONLY ? "only" : "try"));
            opts.set(smtlib::FO_SINE, options_.fo_sine());
        } else if (induct_unsat_core_active_) {
            opts.set(smtlib::INDUCT_MODE,
                     std::string(options_.induct_mode() == SideEngineMode::ONLY ? "only" : "try"));
        }
        HelixSolver checker(opts);
        const bool clone_recs = !rec_fun_defs_.empty();
        clone_declarations_to(checker, clone_recs);
        std::unordered_set<Term*> cloned_rec_axioms;
        if (clone_recs && !rec_fun_axioms_.empty()) {
            cloned_rec_axioms.insert(rec_fun_axioms_.begin(), rec_fun_axioms_.end());
        }
        for (Term* a : assertions_) {
            if (cloned_rec_axioms.count(a)) continue;
            std::string lbl;
            extract_named_annotations(a, lbl);
            if (lbl.empty() || core_set.count(lbl)) {
                SMTLIB2Parser parser(checker, opts, std::cerr);
                checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
        }
        LBool chk_res = LBool::UNKNOWN;
        if (last_assumptions_.empty()) {
            chk_res = checker.check_sat();
        } else {
            std::vector<Term*> re_assumps;
            re_assumps.reserve(last_assumptions_.size());
            for (Term* a : last_assumptions_) {
                SMTLIB2Parser parser(checker, opts, std::cerr);
                re_assumps.push_back(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
            chk_res = checker.check_sat_assuming(re_assumps);
        }
        if (chk_res != LBool::UNSAT) {
            options_.logger().error("Unsat core check failed: core is not unsatisfiable");
        }
    }
    return core;
}

std::vector<Term*> HelixSolver::get_unsat_assumptions() {
    if (!options_.produce_unsat_assumptions()) {
        throw SMTLIBException("Option :produce-unsat-assumptions is not enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("No unsat assumptions available");
    }
    std::vector<Term*> res;
    if (opt_unsat_assump_active_ && opt_ctx_) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> assump_set(
            last_assumptions_.begin(), last_assumptions_.end());
        for (Term* c : opt_ctx_->get_unsat_core()) {
            if (assump_set.count(c)) res.push_back(c);
        }
    } else if (bv_quant_unsat_assump_active_) {
        res = bv_quant_->unsat_assumptions();
    } else if (bv_unsat_assump_active_) {
        res = bv_theory_->unsat_assumptions();
    } else if (dl_unsat_assump_active_) {
        res = dl_solver_->unsat_assumptions();
#ifdef HELIX_HAS_LIBPOLY
    } else if (mcsat_unsat_assump_active_ && mcsat_bridge_) {
        res = mcsat_bridge_->unsat_assumptions();
#endif
    } else {
        for (Literal l : engine_->get_unsat_assumptions()) {
            auto it = assump_lit_to_term_.find(l);
            if (it != assump_lit_to_term_.end()) res.push_back(it->second);
            else res.push_back(l.get_smt_formula(theory_));
        }
    }
    if (options_.core_minimize() && !res.empty()) {
        std::vector<Term*> dedup;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        for (Term* a : res) {
            if (a && seen.insert(a).second) dedup.push_back(a);
        }
        if (!dedup.empty()) {
            DefaultLogger silent;
            silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
            OptionMap opts(silent, false);
            opts.set(":produce-unsat-assumptions", true);
            opts.set(":core.minimize", false);
            if (options_.timeout_ms() > 0) {
                opts.set(smtlib::TIMEOUT, options_.timeout_ms());
            }
            HelixSolver checker(opts);
            clone_declarations_to(checker);
            SMTLIB2Parser parser(checker, opts, std::cerr);
            for (Term* a : assertions_) {
                checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
            }
            std::vector<std::pair<Term*, Term*>> unk;
            unk.reserve(dedup.size());
            std::unordered_map<Term*, Term*> parsed_to_orig;
            for (Term* a : dedup) {
                Term* pa = parser.parse_term_from_string(print_term::format_term(a, false));
                unk.emplace_back(a, pa);
                parsed_to_orig[pa] = a;
            }
            std::vector<std::pair<Term*, Term*>> req;
            while (!unk.empty()) {
                auto cand = unk.back();
                unk.pop_back();
                std::vector<Term*> assumps;
                assumps.reserve(req.size() + unk.size());
                for (const auto& [_, pa] : req) assumps.push_back(pa);
                for (const auto& [_, pa] : unk) assumps.push_back(pa);
                LBool r = checker.check_sat_assuming(assumps);
                if (r == LBool::SAT) {
                    req.push_back(cand);
                } else if (r == LBool::UNSAT) {
                    std::unordered_set<Term*> failed;
                    for (Term* ft : checker.get_unsat_assumptions()) failed.insert(ft);
                    std::vector<std::pair<Term*, Term*>> next_unk;
                    next_unk.reserve(unk.size());
                    for (const auto& p : unk) {
                        if (failed.count(p.second)) next_unk.push_back(p);
                    }
                    unk = std::move(next_unk);
                } else {
                    req.push_back(cand);
                    for (const auto& p : unk) req.push_back(p);
                    unk.clear();
                    break;
                }
            }
            res.clear();
            res.reserve(req.size());
            for (const auto& [orig, _] : req) res.push_back(orig);
        }
    }
    if (options_.unsat_assumptions_check_mode()) {
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        HelixSolver checker(opts);
        clone_declarations_to(checker);
        for (Term* a : assertions_) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            checker.assert_term(parser.parse_term_from_string(print_term::format_term(a, false)));
        }
        std::vector<Term*> re_assumps;
        re_assumps.reserve(res.size());
        for (Term* a : res) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            re_assumps.push_back(parser.parse_term_from_string(print_term::format_term(a, false)));
        }
        if (checker.check_sat_assuming(re_assumps) != LBool::UNSAT) {
            options_.logger().error("Unsat assumptions check failed: subset is not unsatisfiable");
        }
    }
    return res;
}

void HelixSolver::ensure_model_built() {
    if (model_valid_ && model_) return;
    model_ = std::make_unique<ModelBuilder>(theory_, *engine_, *cc_, *linar_, *clausifier_,
                                            options_.models_partial());
    if (strings_) {
        model_->set_string_theory(strings_.get());
    }
    if (!core_unc_model_steps_.empty()) {
        model_->set_unc_model_steps(core_unc_model_steps_);
    }
    if (!core_elim_defs_.empty()) {
        model_->set_elim_defs(core_elim_defs_);
    }
    model_->build();
    model_valid_ = true;
}

std::vector<GetValueResult> HelixSolver::get_value(std::span<Term* const> terms) {
    bool any_lambda = false;
    for (Term* t : terms) {
        if (term_contains_lambda(t)) { any_lambda = true; break; }
    }
    if (!any_lambda) return get_value_impl(terms);
    std::vector<Term*> reduced;
    reduced.reserve(terms.size());
    for (Term* t : terms) reduced.push_back(beta_reduce_selects(theory_, t));
    auto res = get_value_impl(reduced);
    for (size_t i = 0; i < res.size() && i < terms.size(); ++i) res[i].term = terms[i];
    return res;
}

std::vector<GetValueResult> HelixSolver::get_value_impl(std::span<Term* const> terms) {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (timeout_core_model_solver_) {
        SMTLIB2Parser sub_parser(*timeout_core_model_solver_, timeout_core_model_solver_->options(), std::cerr);
        std::vector<Term*> sub_terms;
        sub_terms.reserve(terms.size());
        for (Term* t : terms) {
            Term* norm = theory_.has_defined_funs() ? expand_definitions(theory_, formula_unlet(t)) : formula_unlet(t);
            sub_terms.push_back(sub_parser.parse_term_from_string(print_term::format_term(norm, false)));
        }
        auto sub_vals = timeout_core_model_solver_->get_value(sub_terms);
        SMTLIB2Parser local_parser(*this, options_, std::cerr);
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (size_t i = 0; i < terms.size(); ++i) {
            Term* sv = sub_vals[i].value;
            Term* lv = clone_value_term(theory_, sv);
            if (!lv) {
                lv = local_parser.parse_term_from_string(print_term::format_term(sv, false));
            }
            res.push_back({terms[i], lv});
        }
        return res;
    }
    if (opt_model_active_ && opt_ctx_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, opt_ctx_->evaluate_in_model(t)});
        }
        return res;
    }
    if (sygus_inf_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, eval_in_sygus_inf_model(t)});
        }
        return res;
    }
    if (bv_quant_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, bv_quant_->evaluate(t)});
        }
        return res;
    }
    if (ef_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, ef_solver_->evaluate(t)});
        }
        return res;
    }
    if (qsat_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, qsat_solver_->evaluate(t)});
        }
        return res;
    }
#ifdef HELIX_HAS_LIBPOLY
    if (mcsat_model_active_ && mcsat_bridge_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, mcsat_bridge_->evaluate(t)});
        }
        return res;
    }
#endif
    if (nia_bv_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, nia_bv_solver_->evaluate(t)});
        }
        return res;
    }
    if (dl_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, dl_solver_->evaluate(t)});
        }
        return res;
    }
    if (fmb_model_active_ && fmb_solver_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, fmb_solver_->evaluate(theory_, t)});
        }
        return res;
    }
    if (bv_model_active_) {
        std::vector<GetValueResult> res;
        res.reserve(terms.size());
        for (Term* t : terms) {
            res.push_back({t, bv_theory_->evaluate(t)});
        }
        return res;
    }
    ensure_model_built();
    std::vector<GetValueResult> res;
    res.reserve(terms.size());
    for (Term* t : terms) {
        res.push_back({t, model_->evaluate(t)});
    }
    return res;
}

bool HelixSolver::is_verified_true(Term* term) {
    if (!term) return false;
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) return false;
    if (opt_model_active_ || sygus_inf_model_active_ || fmb_model_active_ ||
        bv_quant_model_active_ || ef_model_active_ ||
        qsat_model_active_ || mcsat_model_active_ ||
        nia_bv_model_active_ || dl_model_active_ || bv_model_active_) {
        Term* arr[1] = {term};
        return get_value(arr)[0].value == theory_.true_term();
    }
    ensure_model_built();
    return model_->is_verified_true(term);
}

std::vector<std::pair<std::string, bool>> HelixSolver::get_assignment() {
    if (!options_.produce_assignments()) {
        throw SMTLIBException("Option :produce-assignments is not enabled");
    }
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) {
        throw SMTLIBException("No assignment available");
    }
    if (!opt_model_active_ && !sygus_inf_model_active_ && !fmb_model_active_ && !bv_model_active_ && !bv_quant_model_active_ &&
        !dl_model_active_ && !mcsat_model_active_ && !nia_bv_model_active_) ensure_model_built();
    std::vector<std::pair<std::string, bool>> res;
    for (const auto& [name, term] : named_assertions_) {
        if (term->sort()->is_bool_sort()) {
            Term* v = sygus_inf_model_active_ ? eval_in_sygus_inf_model(term)
                    : (fmb_model_active_ && fmb_solver_ ? fmb_solver_->evaluate(theory_, term)
                    : (opt_model_active_ && opt_ctx_ ? opt_ctx_->evaluate_in_model(term)
                    : (bv_quant_model_active_ ? bv_quant_->evaluate(term)
                    : (dl_model_active_ ? dl_solver_->evaluate(term)
#ifdef HELIX_HAS_LIBPOLY
                    : (mcsat_model_active_ && mcsat_bridge_ ? mcsat_bridge_->evaluate(term)
#endif
                    : (nia_bv_model_active_ ? nia_bv_solver_->evaluate(term)
                    : (bv_model_active_ ? bv_theory_->evaluate(term) : model_->evaluate(term)))
#ifdef HELIX_HAS_LIBPOLY
                    )
#endif
                    ))));
            res.emplace_back(name, v == theory_.true_term());
        }
    }
    return res;
}

std::string HelixSolver::get_model_string() {
    if (chc_model_active_ && chc_solver_ && last_result_ == LBool::SAT) {
        return chc_solver_->format_last_model();
    }
    if (last_was_chc_query_) {
        throw SMTLIBException("No model available");
    }
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (sygus_inf_model_active_) {
        return format_sygus_inf_model();
    }
    if (fmb_model_active_ && fmb_solver_) {
        return fmb_solver_->format_model(theory_);
    }
    if (options_.model_cores_mode() != ModelCoresMode::NONE) {
        return format_model_core_string(*this, assertions_, last_assumptions_, options_.model_cores_mode());
    }
    if (timeout_core_model_solver_) {
        return timeout_core_model_solver_->get_model_string();
    }
    if (opt_model_active_ && opt_ctx_) {
        return opt_ctx_->get_model().model_string;
    }
    if (bv_quant_model_active_) {
        return bv_quant_->format_model(assertions_);
    }
    if (ef_model_active_) {
        return ef_solver_->format_model();
    }
    if (qsat_model_active_) {
        return qsat_solver_->format_model();
    }
#ifdef HELIX_HAS_LIBPOLY
    if (mcsat_model_active_ && mcsat_bridge_) {
        return mcsat_bridge_->format_model();
    }
#endif
    if (nia_bv_model_active_) {
        return nia_bv_solver_->format_model();
    }
    if (dl_model_active_) {
        std::ostringstream os;
        os << "(\n";
        for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
            if (!fn->is_uninterpreted() || fn->is_defined() || fn->num_params() != 0) continue;
            Term* ft = theory_.term(fn);
            Term* val = dl_solver_->evaluate(ft);
            if (val) {
                os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " () "
                   << fn->return_sort()->to_string() << " "
                   << print_term::format_term(val, false) << ")\n";
            }
        }
        os << ")";
        return os.str();
    }
    if (bv_model_active_) {
        return bv_theory_->format_model(assertions_);
    }
    ensure_model_built();
    return model_->format_model();
}

std::string HelixSolver::get_model_core_string(ModelCoresMode mode_override) {
    if (last_was_chc_query_) {
        throw SMTLIBException("No model available");
    }
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    ModelCoresMode eff = (mode_override != ModelCoresMode::NONE)
        ? mode_override
        : ((options_.model_cores_mode() != ModelCoresMode::NONE)
               ? options_.model_cores_mode()
               : ModelCoresMode::SIMPLE);
    return format_model_core_string(*this, assertions_, last_assumptions_, eff);
}

void HelixSolver::block_model(BlockModelsMode mode) {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    Term* blocker = compute_model_blocker(*this, assertions_, last_assumptions_, mode, {});
    assert_term(blocker);
}

void HelixSolver::block_model_values(std::span<Term* const> terms) {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (terms.empty()) {
        throw SMTLIBException("block-model-values requires at least one term");
    }
    Term* blocker = compute_model_blocker(*this, assertions_, last_assumptions_,
                                          BlockModelsMode::VALUES, terms);
    assert_term(blocker);
}

TimeoutCoreResult HelixSolver::get_timeout_core(std::span<Term* const> assumptions) {
    ensure_logic();
    model_.reset();
    timeout_core_model_solver_.reset();
    model_valid_ = false;
    model_available_ = false;
    bv_model_active_ = false;
    dl_model_active_ = false;
    ef_model_active_ = false;
    qsat_model_active_ = false;
    mcsat_model_active_ = false;
    nia_bv_model_active_ = false;
    bv_quant_model_active_ = false;
    opt_model_active_ = false;
    chc_model_active_ = false;
    fmb_model_active_ = false;
    fo_sat_no_model_ = false;
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    last_assumptions_.assign(assumptions.begin(), assumptions.end());

    std::unique_ptr<HelixSolver> sat_sub;
    TimeoutCoreResult res = compute_timeout_core(
        *this, assertions_, assertion_names_, assumptions, sat_sub);

    last_result_ = res.status;
    reason_unknown_ = res.reason;
    if (res.status == LBool::SAT && sat_sub) {
        timeout_core_model_solver_ = std::move(sat_sub);
        model_available_ = true;
    }
    return res;
}

std::vector<ModelBuilder::FuncInterpData> HelixSolver::get_model_func_interps() {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (!model_available_ || (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN)) {
        throw SMTLIBException("No model available");
    }
    if (timeout_core_model_solver_) {
        std::vector<ModelBuilder::FuncInterpData> out;
        auto sub_fis = timeout_core_model_solver_->get_model_func_interps();
        std::unordered_map<std::string_view, FunctionSymbol*> by_name;
        for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
            if (fn->is_uninterpreted() && !fn->is_defined() && fn->num_params() > 0) {
                by_name[fn->name()] = fn;
            }
        }
        for (const auto& sfi : sub_fis) {
            if (!sfi.fun) continue;
            auto it = by_name.find(sfi.fun->name());
            if (it == by_name.end()) continue;
            ModelBuilder::FuncInterpData d;
            d.fun = it->second;
            d.else_val = sfi.else_val ? clone_value_term(theory_, sfi.else_val) : nullptr;
            for (const auto& e : sfi.entries) {
                std::vector<Term*> args;
                args.reserve(e.args.size());
                bool ok = true;
                for (Term* a : e.args) {
                    Term* ca = clone_value_term(theory_, a);
                    if (!ca) { ok = false; break; }
                    args.push_back(ca);
                }
                Term* cr = clone_value_term(theory_, e.ret);
                if (ok && cr) d.entries.push_back({std::move(args), cr});
            }
            out.push_back(std::move(d));
        }
        return out;
    }
    auto from_bv = [&](bv::BvTheory* bv) {
        std::vector<ModelBuilder::FuncInterpData> out;
        if (!bv) return out;
        const auto& tables = bv->model_uf_tables();
        for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
            if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() ||
                fn->is_selector() || fn->is_tester() || fn->num_params() == 0) {
                continue;
            }
            ModelBuilder::FuncInterpData d;
            d.fun = fn;
            if (auto it = tables.find(fn); it != tables.end()) {
                for (const auto& [args, rv] : it->second) {
                    bool seen = false;
                    for (const auto& e : d.entries) {
                        if (e.args == args) { seen = true; break; }
                    }
                    if (!seen) d.entries.push_back({args, rv});
                }
            }
            d.else_val = bv->default_value_for(fn->return_sort());
            out.push_back(std::move(d));
        }
        return out;
    };
    if (opt_model_active_ && opt_ctx_) {
        return opt_ctx_->get_model().func_interps;
    }
    if (fmb_model_active_ && fmb_solver_) return fmb_solver_->get_model_func_interps(theory_);
    if (chc_model_active_ || sygus_inf_model_active_) return {};
    if (bv_quant_model_active_) return from_bv(bv_quant_->parent_bv());
    if (bv_model_active_) return from_bv(bv_theory_.get());
#ifdef HELIX_HAS_LIBPOLY
    if (mcsat_model_active_ && mcsat_bridge_) return mcsat_bridge_->get_model_func_interps();
#endif
    if (ef_model_active_ || qsat_model_active_ || mcsat_model_active_ || nia_bv_model_active_ || dl_model_active_) return {};
    ensure_model_built();
    return model_->get_func_interps();
}

std::vector<std::pair<Sort*, std::vector<Term*>>> HelixSolver::get_model_sort_universes() {
    if (!options_.produce_models() && !options_.model_check_mode()) {
        throw SMTLIBException("Option :produce-models is not enabled");
    }
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) {
        throw SMTLIBException("No model available");
    }
    auto from_bv = [&](bv::BvTheory* bv) {
        std::vector<std::pair<Sort*, std::vector<Term*>>> out;
        if (!bv) return out;
        std::unordered_map<Sort*, std::unordered_set<Term*>> seen;
        std::unordered_map<Sort*, std::vector<Term*>> vals;
        std::vector<Sort*> sorts;
        std::unordered_set<Sort*> sort_set;
        for (const auto& e : theory_.declared_sorts()) {
            SortSymbol* ss = e.value;
            if (ss->is_internal() || ss->is_datatype() || ss->num_params() != 0) continue;
            Sort* s = theory_.get_sort(ss, {}, {})->real_sort();
            if (sort_set.insert(s).second) sorts.push_back(s);
        }
        if (sorts.empty()) return out;
        auto add = [&](Term* t) {
            if (!t) return;
            Sort* rs = t->sort()->real_sort();
            if (sort_set.count(rs) && seen[rs].insert(t).second) vals[rs].push_back(t);
        };
        for (Term* c : bv->declared_consts()) add(bv->evaluate(c));
        for (const auto& [_, tbl] : bv->model_uf_tables()) {
            for (const auto& [args, rv] : tbl) {
                for (Term* a : args) add(a);
                add(rv);
            }
        }
        for (Sort* s : sorts) {
            auto& u = vals[s];
            if (u.empty()) u.push_back(bv->default_value_for(s));
            std::sort(u.begin(), u.end(), [](Term* a, Term* b) {
                return a->to_string() < b->to_string();
            });
            out.emplace_back(s, std::move(u));
        }
        return out;
    };
    if (opt_model_active_ && opt_ctx_) {
        return opt_ctx_->get_model().sort_universes;
    }
    if (fmb_model_active_ && fmb_solver_) return fmb_solver_->get_model_sort_universes();
    if (chc_model_active_ || sygus_inf_model_active_) return {};
    if (bv_quant_model_active_) return from_bv(bv_quant_->parent_bv());
    if (bv_model_active_) return from_bv(bv_theory_.get());
#ifdef HELIX_HAS_LIBPOLY
    if (mcsat_model_active_ && mcsat_bridge_) return mcsat_bridge_->get_model_sort_universes();
#endif
    if (ef_model_active_ || qsat_model_active_ || mcsat_model_active_ || nia_bv_model_active_ || dl_model_active_) return {};
    ensure_model_built();
    return model_->get_sort_universes();
}

std::vector<ModelBuilder::DivZeroEntry> HelixSolver::get_model_div_zero_interps() {
    if (!options_.produce_models() && !options_.model_check_mode()) return {};
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) return {};
    if (opt_model_active_ && opt_ctx_) {
        return opt_ctx_->get_model().div_zero_interps;
    }
#ifdef HELIX_HAS_LIBPOLY
    if (mcsat_model_active_ && mcsat_bridge_) return mcsat_bridge_->get_model_div_zero_interps();
#endif
    if (bv_quant_model_active_ || bv_model_active_ || ef_model_active_ || qsat_model_active_ ||
        mcsat_model_active_ || nia_bv_model_active_ || dl_model_active_ ||
        sygus_inf_model_active_ || chc_model_active_ || fmb_model_active_) return {};
    ensure_model_built();
    return model_->div_zero_table();
}

std::vector<ModelBuilder::FpPartialEntry> HelixSolver::get_model_fp_partial_interps() {
    if (!options_.produce_models() && !options_.model_check_mode()) return {};
    if (last_result_ != LBool::SAT && last_result_ != LBool::UNKNOWN) return {};
    if (opt_model_active_ && opt_ctx_) {
        return opt_ctx_->get_model().fp_partial_interps;
    }
    auto from_bv = [](const bv::BvTheory* bv) {
        std::vector<ModelBuilder::FpPartialEntry> out;
        if (!bv) return out;
        const auto& tables = bv->model_uf_tables();
        auto emit = [&](ModelBuilder::FpPartialEntry::Op op,
                        uint32_t eb, uint32_t sb, uint32_t bv_w,
                        FunctionSymbol* fn) {
            auto it = tables.find(fn);
            if (it == tables.end()) return;
            for (const auto& [args, rv] : it->second) {
                if (args.size() != 2 || !args[0] || !args[1] || !rv ||
                    !args[0]->is_constant() || !args[1]->is_constant() || !rv->is_constant()) {
                    continue;
                }
                ModelBuilder::FpPartialEntry e;
                e.op = op;
                e.eb = eb;
                e.sb = sb;
                e.bv_width = bv_w;
                e.arg0 = args[0]->as_const()->as_bigint();
                e.arg1 = args[1]->as_const()->as_bigint();
                e.result = rv->as_const()->as_bigint();
                out.push_back(std::move(e));
            }
        };
        bv->word_blaster().for_each_partial_uf(
            [&](bool is_min, uint32_t eb, uint32_t sb, FunctionSymbol* fn) {
                emit(is_min ? ModelBuilder::FpPartialEntry::Op::Min
                            : ModelBuilder::FpPartialEntry::Op::Max,
                     eb, sb, 0, fn);
            },
            [&](bool is_signed, uint32_t eb, uint32_t sb, uint32_t bv_w, FunctionSymbol* fn) {
                emit(is_signed ? ModelBuilder::FpPartialEntry::Op::ToSbv
                               : ModelBuilder::FpPartialEntry::Op::ToUbv,
                     eb, sb, bv_w, fn);
            });
        return out;
    };
    if (bv_quant_model_active_) return from_bv(bv_quant_->parent_bv());
    if (bv_model_active_) return from_bv(bv_theory_.get());
    return {};
}

Term* HelixSolver::congruence_root(Term* t) const {
    if (!t || !cc_ || bv_model_active_ || bv_quant_model_active_) return t;
    CCTerm* ct = cc_->get_cc_term(t);
    if (!ct) return t;
    CCTerm* rep = ct->rep();
    return (rep && rep->flat_term()) ? rep->flat_term() : t;
}

Term* HelixSolver::congruence_next(Term* t) const {
    if (!t || !cc_ || bv_model_active_ || bv_quant_model_active_) return t;
    CCTerm* ct = cc_->get_cc_term(t);
    if (!ct) return t;
    CCTerm* rep = ct->rep();
    if (!rep || rep->members.size() <= 1) return t;
    const auto& members = rep->members;
    for (size_t i = 0; i < members.size(); ++i) {
        if (members[i] == ct) {
            CCTerm* nxt = members[(i + 1) % members.size()];
            return (nxt && nxt->flat_term()) ? nxt->flat_term() : t;
        }
    }
    return t;
}

Term* HelixSolver::congruence_explain(Term* a, Term* b) {
    if (!a || !b) return theory_.false_term();
    if (a == b) return theory_.true_term();
    if (!cc_ || bv_model_active_ || bv_quant_model_active_) return theory_.false_term();
    CCTerm* ca = cc_->get_cc_term(a);
    CCTerm* cb = cc_->get_cc_term(b);
    if (!ca || !cb || ca->rep() != cb->rep()) return theory_.false_term();
    std::vector<Literal> reasons;
    cc_->explain_eq(ca, cb, reasons);
    if (reasons.empty()) return theory_.true_term();
    std::vector<Term*> formulas;
    formulas.reserve(reasons.size());
    for (Literal l : reasons) {
        formulas.push_back(l.get_smt_formula(theory_));
    }
    return formulas.size() == 1 ? formulas[0] : theory_.mk_and(formulas);
}

std::vector<Term*> HelixSolver::get_units() {
    if (!engine_ || bv_model_active_ || bv_quant_model_active_) return {};
    std::vector<Term*> out;
    std::unordered_set<Term*> seen;
    int base = engine_->get_base_level();
    for (Literal l : engine_->trail()) {
        DPLLAtom* a = l.get_atom();
        if (!a || a->decide_level > base) continue;
        Term* f = l.get_smt_formula(theory_);
        if (f && f != theory_.true_term() && seen.insert(f).second) out.push_back(f);
    }
    return out;
}

std::vector<Term*> HelixSolver::get_non_units() {
    if (!engine_ || bv_model_active_ || bv_quant_model_active_) return {};
    std::vector<Term*> out;
    std::vector<Term*> lits;
    for (Clause* cls : engine_->clauses()) {
        if (!cls || cls->size() < 2) continue;
        lits.clear();
        bool ok = true;
        for (Literal l : cls->literals()) {
            Term* f = l.get_smt_formula(theory_);
            if (!f) { ok = false; break; }
            lits.push_back(f);
        }
        if (ok && lits.size() >= 2) out.push_back(theory_.mk_or(lits));
    }
    return out;
}

std::vector<Term*> HelixSolver::get_trail() {
    if (!engine_ || bv_model_active_ || bv_quant_model_active_) return {};
    std::vector<Term*> out;
    out.reserve(engine_->trail().size());
    for (Literal l : engine_->trail()) {
        Term* f = l.get_smt_formula(theory_);
        if (f && f != theory_.true_term()) out.push_back(f);
    }
    return out;
}

std::vector<unsigned> HelixSolver::get_trail_levels(std::span<Term* const> literals) {
    std::vector<unsigned> out(literals.size(), std::numeric_limits<unsigned>::max());
    if (!engine_ || bv_model_active_ || bv_quant_model_active_ || literals.empty()) return out;
    std::unordered_map<Term*, unsigned> lvl_map;
    lvl_map.reserve(engine_->trail().size());
    for (Literal l : engine_->trail()) {
        DPLLAtom* a = l.get_atom();
        if (!a) continue;
        Term* f = l.get_smt_formula(theory_);
        if (!f) continue;
        unsigned lvl = a->decide_level < 0 ? 0u : static_cast<unsigned>(a->decide_level);
        lvl_map.emplace(f, lvl);
    }
    for (size_t i = 0; i < literals.size(); ++i) {
        if (auto it = lvl_map.find(literals[i]); it != lvl_map.end()) {
            out[i] = it->second;
        }
    }
    return out;
}

bool HelixSolver::verify_interpolants(std::span<Term* const> partition,
                                      std::span<const int> start_of_subtree,
                                      std::span<Term* const> unpartitioned,
                                      const std::vector<Term*>& itps,
                                      std::string& out_error) {
    // 1. Craig symbol condition: every non-global uninterpreted symbol
    //    appearing in itps[i] must occur both in subtree A_i = [start_i, i] and outside it (B_i).
    {
        std::unordered_set<FunctionSymbol*> globals;
        for (Term* u : unpartitioned) Interpolator::collect_symbols(u, globals);
        std::vector<std::unordered_set<FunctionSymbol*>> part_syms(partition.size());
        std::unordered_map<FunctionSymbol*, int> all_occ;
        for (size_t k = 0; k < partition.size(); ++k) {
            Interpolator::collect_symbols(partition[k], part_syms[k]);
            for (FunctionSymbol* fn : part_syms[k]) ++all_occ[fn];
        }
        for (size_t i = 0; i < itps.size(); ++i) {
            int start = (i < start_of_subtree.size()) ? start_of_subtree[i] : 0;
            std::unordered_map<FunctionSymbol*, int> sub_occ;
            for (int k = start; k <= static_cast<int>(i) && k < static_cast<int>(partition.size()); ++k) {
                for (FunctionSymbol* fn : part_syms[k]) ++sub_occ[fn];
            }
            std::unordered_set<FunctionSymbol*> itp_syms;
            Interpolator::collect_symbols(itps[i], itp_syms);
            for (FunctionSymbol* fn : itp_syms) {
                if (globals.count(fn)) continue;
                auto ait = all_occ.find(fn);
                if (ait == all_occ.end()) {
                    out_error = "Interpolant symbol check failed at index " + std::to_string(i) +
                                ": unknown symbol " + std::string(fn->name());
                    return false;
                }
                int in_a = sub_occ.count(fn) ? sub_occ[fn] : 0;
                if (in_a == 0) {
                    out_error = "Interpolant symbol check failed at index " + std::to_string(i) +
                                ": B-local symbol " + std::string(fn->name());
                    return false;
                }
                if (ait->second - in_a <= 0) {
                    out_error = "Interpolant symbol check failed at index " + std::to_string(i) +
                                ": A-local symbol " + std::string(fn->name());
                    return false;
                }
            }
        }
    }

    auto check_unsat = [&](const std::vector<Term*>& fs) -> bool {
        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        HelixSolver checker(opts);
        clone_declarations_to(checker);
        for (Term* u : unpartitioned) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            Term* re = parser.parse_term_from_string(print_term::format_term(u, false));
            checker.assert_term(re);
        }
        for (Term* f : fs) {
            SMTLIB2Parser parser(checker, opts, std::cerr);
            Term* re = parser.parse_term_from_string(print_term::format_term(f, false));
            checker.assert_term(re);
        }
        return checker.check_sat() == LBool::UNSAT;
    };

    auto collect_children = [&](size_t i, std::vector<Term*>& fs) {
        int start = (i < start_of_subtree.size()) ? start_of_subtree[i] : 0;
        int j = static_cast<int>(i) - 1;
        while (j >= start) {
            if (j < static_cast<int>(itps.size())) fs.push_back(itps[j]);
            int js = (j < static_cast<int>(start_of_subtree.size())) ? start_of_subtree[j] : 0;
            j = js - 1;
        }
    };

    for (size_t i = 0; i < itps.size(); ++i) {
        std::vector<Term*> fs;
        collect_children(i, fs);
        fs.push_back(partition[i]);
        fs.push_back(theory_.mk_not(itps[i]));
        if (!check_unsat(fs)) {
            out_error = "Interpolant entailment check failed at index " + std::to_string(i);
            return false;
        }
    }
    if (!itps.empty()) {
        std::vector<Term*> fs;
        collect_children(partition.size() - 1, fs);
        fs.push_back(partition.back());
        if (!check_unsat(fs)) {
            out_error = "Final interpolant inconsistency check failed";
            return false;
        }
    }
    return true;
}

std::vector<Term*> HelixSolver::get_interpolants(std::span<Term* const> partition,
                                                 std::span<const int> start_of_subtree) {
    if (!options_.produce_interpolants() && !options_.produce_proofs()) {
        throw SMTLIBException("Neither :produce-interpolants nor :produce-proofs is enabled");
    }
    if (last_result_ != LBool::UNSAT) {
        throw SMTLIBException("Cannot compute interpolants (formula is not unsat)");
    }
    // Map assertion label -> partition index (including conjuncts of `(and name1 name2 ...)`)
    std::unordered_map<std::string, int> part_map;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> partitioned_bare;
    std::function<Term*(Term*)> resolve_named = [&](Term* node) -> Term* {
        if (!node) return nullptr;
        Term* bare = strip_annotations(node);
        if (bare->is_application() && bare->as_app()->num_params() == 0 &&
            bare->as_app()->function()->is_uninterpreted()) {
            std::string sym_nm(bare->as_app()->function()->name());
            for (const auto& [name, term] : named_assertions_) {
                if (name == sym_nm) return term;
            }
        }
        if (bare->is_application() && bare->as_app()->function()->name() == smtlib::AND) {
            bool changed = false;
            std::vector<Term*> args;
            args.reserve(bare->as_app()->num_params());
            for (Term* p : bare->as_app()->parameters()) {
                Term* rp = resolve_named(p);
                if (rp != p) changed = true;
                args.push_back(rp);
            }
            if (changed) return theory_.mk_and(args);
        }
        return node;
    };
    std::vector<Term*> resolved_partition;
    resolved_partition.reserve(partition.size());
    for (Term* p : partition) resolved_partition.push_back(resolve_named(p));

    std::function<void(Term*, int)> register_part = [&](Term* node, int pidx) {
        if (!node) return;
        std::string pname;
        extract_named_annotations(node, pname);
        if (!pname.empty()) part_map[pname] = pidx;
        Term* bare = strip_annotations(node);
        partitioned_bare.insert(bare);
        for (const auto& [name, term] : named_assertions_) {
            Term* nb = strip_annotations(term);
            if (nb == bare || term == node) {
                part_map[name] = pidx;
            }
        }
        if (bare->is_application() && bare->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : bare->as_app()->parameters()) register_part(p, pidx);
        }
    };
    for (size_t i = 0; i < resolved_partition.size(); ++i) {
        register_part(resolved_partition[i], static_cast<int>(i));
    }
    // Collect unpartitioned assertions (background formulas)
    std::vector<Term*> unpartitioned;
    for (Term* a : assertions_) {
        if (!a) continue;
        std::string aname;
        extract_named_annotations(a, aname);
        if (!aname.empty() && part_map.count(aname)) continue;
        if (partitioned_bare.count(strip_annotations(a))) continue;
        unpartitioned.push_back(a);
    }

    Interpolator interp(theory_, engine_->get_proof(), part_map,
                        static_cast<int>(resolved_partition.size()), start_of_subtree, resolved_partition);
    auto itps = interp.compute_interpolants();
    for (Term*& itp : itps) {
        itp = AuxFunctionRemover::remove(theory_, itp);
        if (options_.simplify_interpolants()) {
            Term* cur = itp;
            for (int r = 0; r < 8; ++r) {
                Term* nxt = simplify_term_rec(cur);
                if (nxt == cur) break;
                cur = nxt;
            }
            itp = cur;
        }
    }
    if (options_.interpolant_check_mode()) {
        std::string err;
        try {
            if (!verify_interpolants(resolved_partition, start_of_subtree, unpartitioned, itps, err)) {
                options_.logger().error(err);
            }
        } catch (const std::exception& ex) {
            options_.logger().warn(std::string("Interpolant self-check skipped: ") + ex.what());
        }
    }
    return itps;
}

Term* HelixSolver::simplify_term_rec(Term* t) {
    t = expand_definitions(theory_, t);
    t = formula_unlet(t);
    t = strip_annotations(t);
    if (theory_.has_logic() && theory_.logic().is_string()) {
        bool run_str_rw = (theory_.logic().name() != "ALL" && theory_.logic().name() != "HORN");
        if (!run_str_rw) {
            std::unordered_set<const Term*> vis;
            std::vector<const Term*> stk{t};
            while (!stk.empty() && !run_str_rw) {
                const Term* cur = stk.back();
                stk.pop_back();
                if (!cur || !vis.insert(cur).second) continue;
                const Sort* rs = cur->sort()->real_sort();
                if (rs->is_string_sort() || rs->is_reglan_sort() ||
                    (cur->is_constant() && cur->as_const()->is_string())) {
                    run_str_rw = true;
                    break;
                }
                if (cur->is_application()) {
                    auto* a = cur->as_app();
                    if (!a->function()->is_uninterpreted() &&
                        strings::StringState::is_string_or_regex_op_name(a->function()->name())) {
                        run_str_rw = true;
                        break;
                    }
                    for (Term* p : a->parameters()) stk.push_back(p);
                } else if (cur->is_annotated()) {
                    stk.push_back(cur->as_annot()->subterm());
                } else if (cur->is_quantified()) {
                    stk.push_back(cur->as_quant()->subformula());
                }
            }
        }
        if (run_str_rw) {
            strings::RegexMatchFn rfn = strings_ ? strings_->regex_match_fn() : nullptr;
            strings::StringRewriter rw(theory_, std::move(rfn));
            t = rw.rewrite(t);
        }
    }
    return transform_term(theory_, t, [&](Term* cur) -> Term* {
        if (!cur->is_application()) return cur;
        auto* app = cur->as_app();
        if (app->function()->is_uninterpreted()) return cur;
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::NOT && ps.size() == 1) return theory_.mk_not(ps[0]);
        if (fn == smtlib::AND) return theory_.mk_and(ps);
        if (fn == smtlib::OR) return theory_.mk_or(ps);
        if (fn == smtlib::IMPLIES && ps.size() == 2) return theory_.mk_implies(ps[0], ps[1]);
        if (fn == smtlib::ITE && ps.size() == 3) return theory_.mk_ite(ps[0], ps[1], ps[2]);
        if (fn == smtlib::EQUALS && ps.size() == 2) {
            const Sort* s0 = ps[0]->sort()->real_sort();
            if (s0->is_fp_sort() || s0->is_rm_sort()) {
                if (Term* r = fp::rewrite_fp_eq(theory_, ps[0], ps[1])) return r;
            }
            return theory_.mk_eq(ps[0], ps[1]);
        }
        if (app->function()->is_intern() && fp::is_fp_operator_name(fn)) {
            if (Term* r = fp::rewrite_fp_app(theory_, app->function(), ps)) return r;
        }
        if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL) {
            if (cur->sort()->is_numeric_sort()) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(cur);
                if (aff.is_constant()) return theory_.constant(aff.constant(), cur->sort());
            }
        }
        return cur;
    });
}

Term* HelixSolver::simplify(Term* term) {
    if (!options_.simplify_repeatedly()) {
        return simplify_term_rec(term);
    }
    Term* cur = term;
    for (int r = 0; r < 16; ++r) {
        Term* nxt = simplify_term_rec(cur);
        if (nxt == cur) break;
        cur = nxt;
    }
    return cur;
}

std::vector<std::vector<Term*>> HelixSolver::check_all_sat(std::span<Term* const> predicates) {
    std::vector<std::vector<Term*>> models;
    push(1);
    while (check_sat() == LBool::SAT) {
        std::vector<Term*> model_lits;
        std::vector<Term*> block_lits;
        if (!mcsat_model_active_) ensure_model_built();
        for (Term* p : predicates) {
            Term* pv = nullptr;
#ifdef HELIX_HAS_LIBPOLY
            if (mcsat_model_active_ && mcsat_bridge_) pv = mcsat_bridge_->evaluate(p);
            else
#endif
                pv = model_->evaluate(p);
            bool val = (pv == theory_.true_term());
            Term* lit = val ? p : theory_.mk_not(p);
            model_lits.push_back(lit);
            block_lits.push_back(theory_.mk_not(lit));
        }
        models.push_back(std::move(model_lits));
        assert_term(theory_.mk_or(block_lits));
    }
    pop(1);
    return models;
}

std::vector<std::vector<Term*>> HelixSolver::find_implied_equality(std::span<Term* const> x,
                                                                   std::span<Term* const> y) {
    // Partition x union y into equivalence classes implied equal by current assertions
    std::vector<Term*> all(x.begin(), x.end());
    all.insert(all.end(), y.begin(), y.end());
    std::vector<bool> used(all.size(), false);
    std::vector<std::vector<Term*>> classes;
    for (size_t i = 0; i < all.size(); ++i) {
        if (used[i]) continue;
        std::vector<Term*> cls{all[i]};
        used[i] = true;
        for (size_t j = i + 1; j < all.size(); ++j) {
            if (used[j] || !all[i]->sort()->equals_sort(all[j]->sort())) continue;
            push(1);
            assert_term(theory_.mk_not(theory_.mk_eq(all[i], all[j])));
            bool implied = (check_sat() == LBool::UNSAT);
            pop(1);
            if (implied) {
                cls.push_back(all[j]);
                used[j] = true;
            }
        }
        classes.push_back(std::move(cls));
    }
    return classes;
}

void HelixSolver::reset() {
    initial_values_.clear();
    assertions_.clear();
    assertion_names_.clear();
    assertion_marks_.clear();
    named_assertions_.clear();
    named_assertion_marks_.clear();
    named_terms_.clear();
    named_term_order_.clear();
    named_term_marks_.clear();
    pattern_map_.clear();
    last_assumptions_.clear();
    assump_lit_to_term_.clear();
    stack_level_ = 0;
    assertion_error_level_ = -1;
    last_result_ = LBool::UNKNOWN;
    model_available_ = false;
    timeout_core_model_solver_.reset();
    reason_unknown_ = ReasonUnknown::NONE;
    opt_ctx_.reset();
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_solver_.reset();
    chc_model_active_ = false;
    fmb_model_active_ = false;
    tptp_proof_trace_ = false;
    induct_solver_.reset();
    fmb_solver_.reset();
    fo_solver_.reset();
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    sygus_solver_.reset();
    invalidate_abduct_and_find_synth();
    sygus_filter_sol_explicit_ = false;
    sygus_grammar_use_disj_explicit_ = false;
    rec_fun_defs_.clear();
    rec_fun_def_marks_.clear();
    rec_fun_axioms_.clear();
    rec_fun_axiom_marks_.clear();
    fp_rels_order_.clear();
    fp_rels_.clear();
    fp_rel_marks_.clear();
    fp_rules_.clear();
    fp_rule_marks_.clear();
    fp_recorded_queries_.clear();
    fp_query_marks_.clear();
    theory_.reset();
    options_.reset();
    stats_.reset_values();
    stats_.enter_state(sid_.st_init);
    init_engine();
}

void HelixSolver::reset_assertions() {
    assertions_.clear();
    assertion_names_.clear();
    assertion_marks_.clear();
    named_assertions_.clear();
    named_assertion_marks_.clear();
    last_assumptions_.clear();
    assump_lit_to_term_.clear();
    stack_level_ = 0;
    assertion_error_level_ = -1;
    last_result_ = LBool::UNKNOWN;
    model_available_ = false;
    timeout_core_model_solver_.reset();
    reason_unknown_ = ReasonUnknown::NONE;
    opt_ctx_.reset();
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    chc_solver_.reset();
    chc_model_active_ = false;
    fmb_model_active_ = false;
    induct_solver_.reset();
    fmb_solver_.reset();
    fo_solver_.reset();
    clear_side_engine_unsat_core();
    clear_sygus_inf_model();
    last_was_chc_query_ = false;
    if (sygus_solver_) sygus_solver_->reset();
    invalidate_abduct_and_find_synth();
    rec_fun_def_marks_.clear();
    rec_fun_axioms_.clear();
    rec_fun_axiom_marks_.clear();
    fp_rel_marks_.clear();
    fp_rules_.clear();
    fp_rule_marks_.clear();
    fp_recorded_queries_.clear();
    fp_query_marks_.clear();
    init_engine();
}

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
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    clear_side_engine_unsat_core();
    model_available_ = false;
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
}

unsigned HelixSolver::maximize(Term* term) {
    ensure_logic();
    ensure_opt_ctx();
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    clear_side_engine_unsat_core();
    model_available_ = false;
    timeout_core_model_solver_.reset();
    last_result_ = LBool::UNKNOWN;
    return opt_ctx_->add_objective(term, true);
}

unsigned HelixSolver::minimize(Term* term) {
    ensure_logic();
    ensure_opt_ctx();
    opt_model_active_ = false;
    opt_unsat_core_active_ = false;
    opt_unsat_assump_active_ = false;
    clear_side_engine_unsat_core();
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

std::string HelixSolver::all_statistics() const {
    std::ostringstream os;
    os << "(:decisions " << engine_->num_decisions()
       << " :conflicts " << engine_->num_conflicts()
       << " :propagations " << engine_->num_propagations()
       << " :restarts " << engine_->num_restarts()
       << " :theory-conflicts " << engine_->num_theory_conflicts()
       << " :theory-propagations " << engine_->num_theory_props()
       << " :pivots " << linar_->num_pivots()
       << " :cuts " << linar_->num_cuts()
       << " :terms " << theory_.num_terms();
    std::string extra = stats_.format_smtlib_fields();
    if (!extra.empty()) os << ' ' << extra;
    os << ")";
    return os.str();
}

std::string HelixSolver::statistics_report() const {
    std::ostringstream os;
    os << stats_.format_report("Helix Statistics");
    os << "Engine:\n"
       << "  decisions            : " << engine_->num_decisions() << "\n"
       << "  conflicts            : " << engine_->num_conflicts() << "\n"
       << "  propagations         : " << engine_->num_propagations() << "\n"
       << "  restarts             : " << engine_->num_restarts() << "\n"
       << "  theory_conflicts     : " << engine_->num_theory_conflicts() << "\n"
       << "  theory_propagations  : " << engine_->num_theory_props() << "\n"
       << "  pivots               : " << linar_->num_pivots() << "\n"
       << "  cuts                 : " << linar_->num_cuts() << "\n"
       << "  terms                : " << theory_.num_terms() << "\n";
    return os.str();
}

std::string HelixSolver::format_statistics_short() const {
    std::ostringstream os;
    os << "decisions=" << engine_->num_decisions()
       << " conflicts=" << engine_->num_conflicts()
       << " props=" << engine_->num_propagations()
       << " terms=" << theory_.num_terms()
       << ' ' << stats_.format_short();
    return os.str();
}

// =========================================================================
// SyGuS, Abduction, and FindSynth Script Overrides
// =========================================================================

namespace {

sygus::RewriteLevel map_sygus_rewriter_mode(SygusRewriterMode mode) noexcept {
    switch (mode) {
        case SygusRewriterMode::NONE:     return sygus::RewriteLevel::NONE;
        case SygusRewriterMode::BASIC:    return sygus::RewriteLevel::BASIC;
        case SygusRewriterMode::EXTENDED: return sygus::RewriteLevel::EXTENDED;
    }
    return sygus::RewriteLevel::EXTENDED;
}

} // namespace

void HelixSolver::invalidate_abduct_and_find_synth() noexcept {
    abduct_solver_.reset();
    find_synth_solver_.reset();
}

void HelixSolver::clear_sygus_inf_model() noexcept {
    sygus_inf_model_active_ = false;
    sygus_inf_model_.clear();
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

    sygus_inf_model_.clear();
    sygus_inf_model_.reserve(res.functions.size());
    for (size_t i = 0; i < res.functions.size(); ++i) {
        sygus_inf_model_.push_back(SygusInfModelEntry{res.functions[i], std::move(res.solutions[i])});
    }
    sygus_inf_model_active_ = true;
    last_result_ = LBool::SAT;
    model_valid_ = true;
    return true;
}

Term* HelixSolver::eval_in_sygus_inf_model(Term* term) {
    if (!term) return nullptr;
    Term* norm = formula_unlet(term);
    if (theory_.has_defined_funs()) {
        norm = expand_definitions(theory_, norm);
    }

    std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>> defs;
    defs.reserve(sygus_inf_model_.size() * 2 + 8);
    for (const auto& entry : sygus_inf_model_) {
        if (entry.fn && entry.solution.body) {
            defs.emplace(entry.fn, std::make_pair(entry.solution.params, entry.solution.body));
        }
    }
    // Provide default values for any other declared uninterpreted symbols not synthesized.
    for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
        if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
            defs.count(fn)) {
            continue;
        }
        std::vector<TermVariable*> dummy_params;
        dummy_params.reserve(fn->num_params());
        for (size_t i = 0; i < fn->num_params(); ++i) {
            dummy_params.push_back(theory_.create_term_variable(
                "__inf_u_" + std::to_string(i), fn->param_sorts()[i]));
        }
        Term* def_val = sygus::default_term_value_for_sort(theory_, fn->return_sort());
        if (def_val) {
            defs.emplace(fn, std::make_pair(std::move(dummy_params), def_val));
        }
    }

    Term* substituted = sygus::substitute_synth_funs(theory_, norm, defs);

    sygus::SygusEvaluator ev(theory_);
    sygus::ConcreteValue cv = ev.eval_ground(substituted);
    if (cv.is_valid()) {
        if (Term* val = ev.to_term(cv, substituted->sort())) {
            return val;
        }
    }

    sygus::SygusRewriter rw(theory_, sygus::RewriteLevel::EXTENDED);
    Term* simp = rw.rewrite(substituted);
    return simp ? simplify(simp) : substituted;
}

std::string HelixSolver::format_sygus_inf_model() const {
    std::ostringstream os;
    os << "(\n";
    std::unordered_set<const FunctionSymbol*> emitted;
    for (const auto& entry : sygus_inf_model_) {
        if (!entry.fn) continue;
        emitted.insert(entry.fn);
        const auto& sol = entry.solution;
        os << "  (define-fun " << print_term::quote_identifier(entry.fn->name()) << " (";
        for (size_t i = 0; i < sol.params.size(); ++i) {
            if (i > 0) os << " ";
            os << "(" << print_term::quote_identifier(sol.params[i]->name()) << " "
               << sol.params[i]->sort()->to_string() << ")";
        }
        os << ") "
           << (sol.ret_sort ? sol.ret_sort->to_string() : entry.fn->return_sort()->to_string())
           << " "
           << (sol.body ? print_term::format_term(sol.body, options_.print_terms_cse()) : "true")
           << ")\n";
    }
    // Emit default definitions for any declared uninterpreted symbols unused in the assertions.
    for (FunctionSymbol* fn : theory_.all_declared_funs_order()) {
        if (!fn || !fn->is_uninterpreted() || fn->is_defined() ||
            fn->is_constructor() || fn->is_selector() || fn->is_tester() ||
            emitted.count(fn)) {
            continue;
        }
        Term* def_val = sygus::default_term_value_for_sort(
            const_cast<Theory&>(theory_), fn->return_sort());
        if (!def_val) continue;
        os << "  (define-fun " << print_term::quote_identifier(fn->name()) << " (";
        for (size_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << " "
           << print_term::format_term(def_val, false) << ")\n";
    }
    os << ")";
    return os.str();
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
