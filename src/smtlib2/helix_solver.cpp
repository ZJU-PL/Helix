#include "smtlib2/helix_solver.hpp"
#include "convert/core_preproc.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "sat/sat_solver_factory.hpp"
#include "theory/fp/fp_rewriter.hpp"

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

LBool HelixSolver::record_check_sat_result(LBool r) {
    model_available_ = !backend_.is_model(ActiveModelBackend::FoSatNoModel) &&
                       (last_result_ == LBool::SAT || last_result_ == LBool::UNKNOWN);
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
    ef_solver_.reset();
    qsat_solver_.reset();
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
    backend_.clear_all_active();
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
    backend_.clear_all_active();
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

void HelixSolver::resync_assertions_to_engine(size_t count) {
    auto saved_a = assertions_;
    auto saved_n = assertion_names_;
    auto saved_na = named_assertions_;
    init_engine();
    assertions_ = std::move(saved_a);
    assertion_names_ = std::move(saved_n);
    named_assertions_ = std::move(saved_na);
    for (size_t i = 0; i < count; ++i) {
        const SourceAnnotation* src =
            engine_->own_annotation<SourceAnnotation>(assertion_names_[i], assertions_[i]);
        clausifier_->add_formula(assertions_[i], src);
    }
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
    backend_.clear_sygus_inf_model();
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
        const auto& hooks = side_engine_hooks();
        const bool in_sygus = sygus_solver_ && hooks.sygus_has_synth_funs &&
                              hooks.sygus_has_synth_funs(sygus_solver_);
        if (!in_sygus) {
            theory_.validate_term_for_logic(definition);
        }
    }
    theory_.define_fun(fun, params, result_sort, definition);
}

void HelixSolver::define_fun_rec(FunctionSymbol* fn, std::span<TermVariable* const> params, Term* body) {
    ensure_logic();
    if (!fn || !body) throw SMTLIBException("Invalid define-fun-rec definition");
    const auto& hooks = side_engine_hooks();
    const bool in_sygus = sygus_solver_ && hooks.sygus_has_synth_funs &&
                          hooks.sygus_has_synth_funs(sygus_solver_);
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
        backend_.clear_all_active();
        model_valid_ = false;
        model_available_ = false;
        timeout_core_model_solver_.reset();
        last_result_ = LBool::UNKNOWN;
    }
}

void HelixSolver::define_funs_rec(std::span<const RecFunDef> defs) {
    for (const RecFunDef& d : defs) {
        define_fun_rec(d.fn, d.params, d.body);
    }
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
        resync_assertions_to_engine(assertions_.size());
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
        const auto& hooks = side_engine_hooks();
        if (opt_ctx_ && hooks.opt_push) hooks.opt_push(opt_ctx_);
        if (sygus_solver_ && hooks.sygus_push) hooks.sygus_push(sygus_solver_, 1);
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
    backend_.clear_all_active();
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
        const auto& hooks = side_engine_hooks();
        if (opt_ctx_ && hooks.opt_pop) hooks.opt_pop(opt_ctx_, 1);
        if (sygus_solver_ && hooks.sygus_pop) hooks.sygus_pop(sygus_solver_, 1);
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
    backend_.clear_all_active();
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
        const auto& hooks = side_engine_hooks();
        if (hooks.opt_add_hard) {
            if (options_.produce_unsat_cores() && !label.empty()) {
                Term* lt = theory_.term(
                    theory_.get_or_create_instantiated_fun(label, {}, {}, theory_.bool_sort(), 0));
                hooks.opt_add_hard(opt_ctx_, term, lt);
            } else {
                hooks.opt_add_hard(opt_ctx_, term, nullptr);
            }
        }
    }
    model_valid_ = false;
    model_available_ = false;
    invalidate_abduct_and_find_synth();
    timeout_core_model_solver_.reset();
    backend_.clear_all_active();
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
        resync_assertions_to_engine(assertions_.size() - 1);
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
    const auto& hooks = side_engine_hooks();
    for (auto& [v, x] : initial_values_) {
        if (v == var) {
            x = value;
            if (opt_ctx_ && hooks.opt_set_initial_value) hooks.opt_set_initial_value(opt_ctx_, var, value);
            return;
        }
    }
    initial_values_.emplace_back(var, value);
    if (opt_ctx_ && hooks.opt_set_initial_value) hooks.opt_set_initial_value(opt_ctx_, var, value);
}

LBool HelixSolver::check_sat_internal(bool has_assumptions, std::span<Term* const> assumptions) {
    ensure_logic();
    model_.reset();
    model_valid_ = false;
    model_available_ = false;
    timeout_core_model_solver_.reset();
    backend_.clear_all_active();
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
    if (auto r = try_check_sat_chc(has_assumptions, assumptions)) return *r;
    if (chc_deferred_) {
        replay_chc_deferred_to_clausifier();
    }

    // Optimization Modulo Theories (OMT / MaxSMT) route
    if (auto r = try_check_sat_opt(has_assumptions, assumptions)) return *r;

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

    // SyGuS Inference pre-pass, black-box Induction, Finite Model Builder, and FO Superposition
    std::vector<Term*> sygus_inf_assertions;
    if (try_check_sat_sygus_inf_pre(has_assumptions, assumptions, formula_has_quant, sygus_inf_assertions)) {
        return LBool::SAT;
    }
    if (auto r = try_check_sat_induct(has_assumptions, assumptions, formula_has_quant)) return *r;
    if (auto r = try_check_sat_fmb(has_assumptions, assumptions, formula_has_quant)) return *r;
    if (auto r = try_check_sat_fo(has_assumptions, assumptions, formula_has_quant)) return *r;

    // Standalone bit-blasting BV / Quantified-BV / FP fast path
    if (auto r = try_check_sat_fast_bv(has_assumptions, assumptions, bypass_quant_pre_engines,
                                       sygus_inst_setting, activate_sygus_inst)) {
        return *r;
    }

    // Soundness guard: if a formula contains FloatingPoint / RoundingMode terms that could not
    // be handled by BvTheory / BvQuantSolver (e.g. mixed FP + symbolic Real/Int/Datatypes,
    // symbolic fp.to_real, lambdas over FP, or proofs/interpolants on FP), return UNKNOWN instead
    // of falling through to DPLLEngine (which would treat FP operators as uninterpreted!).
    // When SyGuS-Inst is active on quantified FP, allow DPLLEngine in UNSAT-only mode so exact
    // rewritten ground FP counterexamples can prove UNSAT while never claiming unsound SAT.
    bool fp_dpll_unsat_only = false;
    if (formula_has_fp_term) {
        if (formula_has_quant && activate_sygus_inst) {
            fp_dpll_unsat_only = true;
        } else {
            last_result_ = LBool::UNKNOWN;
            reason_unknown_ = ReasonUnknown::INCOMPLETE;
            return LBool::UNKNOWN;
        }
    }

    if (bv_deferred_) {
        replay_bv_deferred_to_clausifier();
    }

    // Fast path: incremental Floyd-Warshall for pure QF_IDL / QF_RDL
    if (auto r = try_check_sat_diff_logic(has_assumptions, assumptions)) return *r;

    // Tier 2 / 2B: Exists-Forall CEGAR and QSAT solvers, plus exact LRA quantifier elimination
    if (auto r = try_check_sat_ef(has_assumptions, assumptions, bypass_quant_pre_engines,
                                  sygus_inst_setting, activate_sygus_inst)) {
        return *r;
    }
    if (auto r = try_check_sat_qsat(has_assumptions, assumptions, bypass_quant_pre_engines)) return *r;
    if (auto r = try_check_sat_lra_qe(has_assumptions, assumptions, bypass_quant_pre_engines)) return *r;

    bool nia_bv_attempted = false;
#ifdef HELIX_HAS_LIBPOLY
    // SAT-only fast pre-pass for small bounded QF_NIA formulas in auto mode before invoking MCSAT.
    if (options_.mcsat_mode() == "auto" && options_.resource_limit() == 0) {
        if (auto r = try_check_sat_nia_bv(has_assumptions, assumptions, 80, 10,
                                          /*require_no_callbacks=*/true, nia_bv_attempted)) {
            return *r;
        }
    }
    // Independent MCSAT engine for QF_NRA, QF_NIA, QF_NIRA (and pure Bool/Int/Real ALL).
    if (auto r = try_check_sat_mcsat(has_assumptions, assumptions)) return *r;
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
    if (!nia_bv_attempted) {
        if (auto r = try_check_sat_nia_bv(has_assumptions, assumptions, 250, 4,
                                          /*require_no_callbacks=*/false, nia_bv_attempted)) {
            return *r;
        }
    }

    if (core_deferred_) {
        flush_core_deferred(!has_assumptions || assumptions.empty());
    } else if (core_preproc_applied_ && has_assumptions && !assumptions.empty()) {
        resync_assertions_to_engine(assertions_.size());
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
        backend_.set_unsat_core(ActiveUnsatCoreBackend::Core);
        backend_.set_unsat_assump(ActiveUnsatAssumpBackend::Core);
        backend_.set_proof(ActiveProofBackend::Core);
        if (options_.proof_check_mode()) {
            verify_core_proof();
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
        if (try_check_sat_sygus_inf_fallback(formula_has_quant, sygus_inf_assertions)) {
            return LBool::SAT;
        }
        last_result_ = LBool::UNKNOWN;
        if (comp == DPLLEngine::INCOMPLETE_TIMEOUT) reason_unknown_ = ReasonUnknown::TIMEOUT;
        else if (comp == DPLLEngine::INCOMPLETE_MEMOUT) reason_unknown_ = ReasonUnknown::MEMOUT;
        else if (comp == DPLLEngine::INCOMPLETE_CANCELLED) reason_unknown_ = ReasonUnknown::CANCELLED;
        else reason_unknown_ = ReasonUnknown::INCOMPLETE;
        return LBool::UNKNOWN;
    }

    last_result_ = LBool::SAT;
    backend_.set_model(ActiveModelBackend::Core);
    if (options_.model_check_mode()) {
        verify_active_model(has_assumptions, assumptions);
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
    chc_solver_.reset();
    tptp_proof_trace_ = false;
    induct_solver_.reset();
    fmb_solver_.reset();
    fo_solver_.reset();
    backend_.clear_all_active();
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
    chc_solver_.reset();
    induct_solver_.reset();
    fmb_solver_.reset();
    fo_solver_.reset();
    backend_.clear_all_active();
    if (sygus_solver_) {
        const auto& hooks = side_engine_hooks();
        if (hooks.sygus_reset) hooks.sygus_reset(sygus_solver_);
    }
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

} // namespace helix
