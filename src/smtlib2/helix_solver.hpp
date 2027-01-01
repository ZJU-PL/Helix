#pragma once

#include "convert/clausifier.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/formula_features.hpp"
#include "logic/script.hpp"
#include "model/model.hpp"
#include "option/option_map.hpp"
#include "proof/alethe_proof.hpp"
#include "theory/bv/bv_quant.hpp"
#include "theory/bv/bv_theory.hpp"
#include "theory/cclosure/array_theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/datatype_theory.hpp"
#include "theory/difflogic/diff_logic_theory.hpp"
#include "theory/user_propagator.hpp"
#include "theory/linar/linar_solve.hpp"
#include "theory/nl/nia_bv_approx.hpp"
#include "theory/quant/quantifier_theory.hpp"
#include "theory/specrels/special_relations_theory.hpp"
#include "theory/strings/string_theory.hpp"
#ifdef HELIX_HAS_LIBPOLY
#include "mcsat/helix_mcsat_bridge.hpp"
#endif
#include "smtlib2/side_engine_hooks.hpp"
#include "smtlib2/solver_backend_state.hpp"
#include "util/statistics.hpp"
#include "util/timeout.hpp"

#include <csignal>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix {

namespace ef {
class EfSolver;
class QsatSolver;
} // namespace ef
namespace opt { class OptContext; }
namespace chc { class ChcSolver; }
namespace sygus {
class SygusSolver;
class SygusAbductSolver;
class FindSynthSolver;
} // namespace sygus
namespace induct { class InductSolver; }
namespace fmb { class FmbSolver; }
namespace fo { class FoSolver; }

struct RecFunDef {
    FunctionSymbol* fn = nullptr;
    std::vector<TermVariable*> params;
    Term* body = nullptr;
};

class HelixSolver : public Script {
public:
    // Self-contained owning constructor (manages its own NullLogger and OptionMap).
    HelixSolver();
    explicit HelixSolver(OptionMap& options);
    ~HelixSolver() override;

    HelixSolver(const HelixSolver&) = delete;
    HelixSolver& operator=(const HelixSolver&) = delete;

    OptionMap& options() noexcept { return options_; }
    const OptionMap& options() const noexcept { return options_; }
    LogProxy& logger() noexcept { return options_.logger(); }
    Theory& theory() override { return theory_; }
    void set_logic(const std::string& logic) override;
    void set_option(std::string_view opt, const OptionValue& value) override;
    OptionValue get_option(std::string_view opt) const override;
    void set_info(std::string_view info, const std::string& value) override;
    std::string get_info(std::string_view info) const override;

    void declare_sort(std::string_view sort, uint32_t arity) override;
    void define_sort(std::string_view sort, std::span<Sort* const> params, Sort* def) override;
    void declare_datatypes(const std::vector<Theory::RawDatatypeDecl>& decls) override;
    void declare_fun(std::string_view fun, std::span<Sort* const> param_sorts, Sort* result_sort) override;
    void define_fun(std::string_view fun, std::span<TermVariable* const> params,
                    Sort* result_sort, Term* definition) override;
    void define_fun_rec(FunctionSymbol* fn, std::span<TermVariable* const> params, Term* body);
    void define_funs_rec(std::span<const RecFunDef> defs);
    const std::vector<RecFunDef>& rec_fun_defs() const noexcept { return rec_fun_defs_; }
    const std::vector<Term*>& rec_fun_axioms() const noexcept { return rec_fun_axioms_; }

    struct FpRuleEntry {
        Term* term = nullptr;
        std::string name;
    };
    void register_fp_rel(FunctionSymbol* fn);
    bool is_fp_rel(const FunctionSymbol* fn) const noexcept {
        return fn && fp_rels_.count(const_cast<FunctionSymbol*>(fn)) != 0;
    }
    const std::vector<FunctionSymbol*>& fp_rels_order() const noexcept { return fp_rels_order_; }
    const std::unordered_set<FunctionSymbol*>& fp_rels() const noexcept { return fp_rels_; }
    void add_fp_rule(Term* rule, std::string_view name = "");
    const std::vector<FpRuleEntry>& fp_rules() const noexcept { return fp_rules_; }
    void record_fp_query(Term* query_term);
    const std::vector<Term*>& fp_recorded_queries() const noexcept { return fp_recorded_queries_; }
    LBool fp_query(Term* query_term);

    void push(uint32_t levels = 1) override;
    void pop(uint32_t levels = 1) override;
    LBool assert_term(Term* term) override;
    void assert_soft(Term* term, const Rational& weight, std::string_view id) override;
    unsigned maximize(Term* term) override;
    unsigned minimize(Term* term) override;
    std::string get_objectives() const override;
    bool has_objectives() const noexcept override;
    opt::OptContext* opt_context() const noexcept { return opt_ctx_.as<opt::OptContext>(); }
    void ensure_opt_ctx();
    chc::ChcSolver* chc_solver() const noexcept { return chc_solver_.as<chc::ChcSolver>(); }
    sygus::SygusSolver* sygus_solver() const noexcept { return sygus_solver_.as<sygus::SygusSolver>(); }
    // Initial-value & preferred-formula (phase/decision) hints for the next check-sat calls.
    // Hints are search guidance only and never change satisfiability.
    void set_initial_value(Term* var, Term* value) override;
    void clear_initial_values() noexcept { initial_values_.clear(); }
    size_t num_initial_values() const noexcept { return initial_values_.size(); }
    void prefer(Term* formula) override;
    void reset_preferences() override;
    size_t num_preferences() const noexcept { return preferred_formulas_.size(); }
    LBool check_sat() override;
    LBool check_sat_assuming(std::span<Term* const> assumptions) override;
    std::vector<Term*> get_assertions() const override;
    const std::vector<Term*>& asserted_terms() const noexcept { return assertions_; }
    Term* get_proof() override;
    std::string get_proof_string() override;
    const Clause* last_unsat_proof_clause() const noexcept;
    void set_record_farkas(bool enable) noexcept;
    const std::vector<std::unique_ptr<LAAnnotation>>& recent_farkas() const noexcept;
    const std::vector<const LAAnnotation*>& recent_farkas_ptrs() const noexcept;
    const std::vector<const IAnnotation*>& conflict_la_annots() const noexcept;
    SMTAffineTerm linvar_to_affine(const LinVar* v) const;
    AletheExportContext alethe_export_context() const;
    std::vector<Term*> get_unsat_core() override;
    std::vector<Term*> get_unsat_assumptions() override;
    using OnClauseCallback = std::function<void(std::span<Term* const>, std::span<const uint32_t>)>;
    void set_on_clause_callback(OnClauseCallback cb);
    // User Propagator theory plugin (API-level custom theory callbacks).
    UserPropagatorTheory* user_propagator() noexcept { return user_prop_.get(); }
    bool has_user_propagator() const noexcept { return user_prop_ && user_prop_->is_active(); }
    void init_user_propagator(void* user_ctx,
                              void* cb_handle,
                              UserPropagatorTheory::PushCallback push_eh,
                              UserPropagatorTheory::PopCallback pop_eh);
    void set_user_prop_fixed(UserPropagatorTheory::FixedCallback cb);
    void set_user_prop_final(UserPropagatorTheory::FinalCallback cb);
    void set_user_prop_eq(UserPropagatorTheory::EqCallback cb);
    void set_user_prop_diseq(UserPropagatorTheory::DiseqCallback cb);
    void set_user_prop_created(UserPropagatorTheory::CreatedCallback cb);
    void set_user_prop_decide(UserPropagatorTheory::DecideCallback cb);
    void set_user_prop_on_binding(UserPropagatorTheory::OnBindingCallback cb);
    void register_user_prop_expr(Term* e);
    void register_user_prop_created_fun(FunctionSymbol* fn);
    std::vector<GetValueResult> get_value(std::span<Term* const> terms) override;
    bool is_verified_true(Term* term);
    std::vector<std::pair<std::string, bool>> get_assignment() override;
    std::string get_model_string() override;
    std::string get_model_core_string(ModelCoresMode mode_override = ModelCoresMode::NONE) override;
    void block_model(BlockModelsMode mode) override;
    void block_model_values(std::span<Term* const> terms) override;
    TimeoutCoreResult get_timeout_core(std::span<Term* const> assumptions = {}) override;
    void synth_fun(std::string_view name,
                   std::span<TermVariable* const> params,
                   Sort* ret_sort,
                   const sygus::SygusGrammar* grammar = nullptr) override;
    void synth_inv(std::string_view name,
                   std::span<TermVariable* const> params,
                   const sygus::SygusGrammar* grammar = nullptr) override;
    void declare_sygus_var(TermVariable* var) override;
    void add_sygus_constraint(Term* constraint) override;
    void add_sygus_assume(Term* assumption) override;
    void add_inv_constraint(FunctionSymbol* inv_fn,
                            FunctionSymbol* pre_fn,
                            FunctionSymbol* trans_fn,
                            FunctionSymbol* post_fn) override;
    SynthResult check_synth() override;
    SynthResult check_synth_next() override;
    void set_sygus_feature(std::string_view feature, bool enabled) override;
    AbductResult get_abduct(std::string_view name,
                            Term* goal,
                            const sygus::SygusGrammar* grammar = nullptr) override;
    AbductResult get_abduct_next() override;
    Term* find_synth(std::string_view target,
                     const sygus::SygusGrammar* grammar = nullptr) override;
    Term* find_synth_next() override;
    void clone_declarations_to(HelixSolver& checker, bool include_rec_fun_defs = false);
    std::vector<ModelBuilder::FuncInterpData> get_model_func_interps();
    std::vector<std::pair<Sort*, std::vector<Term*>>> get_model_sort_universes();
    std::vector<ModelBuilder::DivZeroEntry> get_model_div_zero_interps();
    std::vector<ModelBuilder::FpPartialEntry> get_model_fp_partial_interps();
    std::vector<specrels::SpecialRelationsTheory::RelModelData> get_model_specrel_interps();
    std::vector<FunctionSymbol*> get_model_unmaterialized_string_funs();
    Term* congruence_root(Term* t) const;
    Term* congruence_next(Term* t) const;
    Term* congruence_explain(Term* a, Term* b);
    std::vector<Term*> get_units();
    std::vector<Term*> get_non_units();
    std::vector<Term*> get_trail();
    std::vector<unsigned> get_trail_levels(std::span<Term* const> literals);
    std::vector<Term*> get_interpolants(std::span<Term* const> partition,
                                        std::span<const int> start_of_subtree) override;
    Term* simplify(Term* term) override;
    std::vector<std::vector<Term*>> check_all_sat(std::span<Term* const> predicates) override;
    std::vector<std::vector<Term*>> find_implied_equality(std::span<Term* const> x,
                                                          std::span<Term* const> y) override;
    LBool get_consequences(std::span<Term* const> assumptions,
                           std::span<Term* const> variables,
                           std::vector<Term*>& out_consequences) override;
    // White-box lookahead cubing on the core CDCL(T) engine (Z3 smt_lookahead equivalent).
    // Returns std::nullopt when the active logic requires a non-Core fallback (e.g. FastBV/FP).
    // Otherwise returns true if satisfiable cubes were generated, or false if UNSAT.
    std::optional<bool> generate_cubes(std::span<Term* const> vars,
                                       uint32_t cutoff,
                                       std::vector<std::vector<Term*>>& out_cubes,
                                       std::vector<Term*>* out_split_vars = nullptr);
    void reset() override;
    void reset_assertions() override;
    void register_named_term(std::string_view name, Term* term) override;
    Term* lookup_named_term(std::string_view name) const override;
    void register_pattern(Term* quant, const std::vector<std::vector<Term*>>& patterns) override;

    ReasonUnknown reason_unknown() const override { return reason_unknown_; }
    std::string all_statistics() const override;
    std::string statistics_report() const;
    std::string format_statistics_short() const;
    const StatsRegistry& stats() const noexcept { return stats_; }
    bv::BvTheory* bv_theory() const noexcept { return bv_theory_.get(); }
    LinArSolve* linar() const noexcept { return linar_.get(); }
    strings::StringTheory* string_theory() const noexcept { return strings_.get(); }
    specrels::SpecialRelationsTheory* special_relations_theory() const noexcept { return specrels_.get(); }
    const SolverBackendState& backend_state() const noexcept { return backend_; }
    bool has_simplex_model() const noexcept {
        return last_result_ == LBool::SAT && linar_ &&
               backend_.is_model(ActiveModelBackend::Core) &&
               (!quant_ || !quant_->has_active_quantifiers()) &&
               !linar_->nl_has_constraints();
    }
    static bool fo_supports_unsat_cores() noexcept;
    static bool induct_supports_unsat_cores() noexcept;
    const fmb::FmbSolver* active_fmb_solver() const noexcept {
        return backend_.is_model(ActiveModelBackend::Fmb) ? fmb_solver_.as<fmb::FmbSolver>() : nullptr;
    }
    void set_tptp_proof_trace(bool enable) noexcept { tptp_proof_trace_ = enable; }
    bool tptp_proof_trace() const noexcept { return tptp_proof_trace_; }
    void set_tptp_allow_fo_sat(bool enable) noexcept { tptp_allow_fo_sat_ = enable; }
    bool tptp_allow_fo_sat() const noexcept { return tptp_allow_fo_sat_; }
    std::string last_side_engine_tstp_proof(std::string_view problem_name = "") const;
    void invalidate_model() noexcept { model_valid_ = false; }
    void attach_signal_flags(const volatile std::sig_atomic_t* cancel_flag,
                             const volatile std::sig_atomic_t* timeout_flag) noexcept {
        timeout_.set_external_flags(cancel_flag, timeout_flag);
    }
    void request_cancel() noexcept { timeout_.request_cancel(); }
    bool is_cancelled() const noexcept { return timeout_.is_cancelled(); }
    uint64_t last_resource_used() const noexcept;
    uint32_t stack_level() const override { return stack_level_; }

private:
    struct SolverStatIds {
        // Counters
        uint32_t check_sat_calls = StatsRegistry::INVALID_ID;
        uint32_t sat_results = StatsRegistry::INVALID_ID;
        uint32_t unsat_results = StatsRegistry::INVALID_ID;
        uint32_t unknown_results = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_runs = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_factored_disj = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_tidied_quants = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_elim_vars = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_cond_defs = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_learned_eqs = StatsRegistry::INVALID_ID;
        uint32_t core_preproc_sym_clauses = StatsRegistry::INVALID_ID;
        // Timers
        uint32_t time_total = StatsRegistry::INVALID_ID;
        uint32_t cpu_time = StatsRegistry::INVALID_ID;
        uint32_t time_bv_quant = StatsRegistry::INVALID_ID;
        uint32_t time_bv = StatsRegistry::INVALID_ID;
        uint32_t time_dl = StatsRegistry::INVALID_ID;
        uint32_t time_ef = StatsRegistry::INVALID_ID;
        uint32_t time_mcsat = StatsRegistry::INVALID_ID;
        uint32_t time_nia_bv = StatsRegistry::INVALID_ID;
        uint32_t time_core_preproc = StatsRegistry::INVALID_ID;
        uint32_t time_clausify = StatsRegistry::INVALID_ID;
        uint32_t time_solve = StatsRegistry::INVALID_ID;
        uint32_t time_chc = StatsRegistry::INVALID_ID;
        uint32_t time_proof_check = StatsRegistry::INVALID_ID;
        uint32_t time_model_check = StatsRegistry::INVALID_ID;
        // States
        uint32_t st_init = StatsRegistry::INVALID_ID;
        uint32_t st_bv_quant = StatsRegistry::INVALID_ID;
        uint32_t st_bv = StatsRegistry::INVALID_ID;
        uint32_t st_dl = StatsRegistry::INVALID_ID;
        uint32_t st_ef = StatsRegistry::INVALID_ID;
        uint32_t st_mcsat = StatsRegistry::INVALID_ID;
        uint32_t st_nia_bv = StatsRegistry::INVALID_ID;
        uint32_t st_core_preproc = StatsRegistry::INVALID_ID;
        uint32_t st_clausify = StatsRegistry::INVALID_ID;
        uint32_t st_cdcl_t = StatsRegistry::INVALID_ID;
        uint32_t st_chc = StatsRegistry::INVALID_ID;
        uint32_t st_proof_check = StatsRegistry::INVALID_ID;
        uint32_t st_model_check = StatsRegistry::INVALID_ID;
        uint32_t st_done = StatsRegistry::INVALID_ID;
    };

    void init_stats();
    ReasonUnknown unknown_reason_from_timeout() const noexcept;
    LBool record_check_sat_result(LBool r);
    void init_engine();
    void attach_on_clause_to_engine();
    void ensure_logic();
    void extract_named_annotations(Term* t, std::string& out_name);
    void ensure_model_built();
    bool can_use_fast_bv() const;
    bool can_use_core_preproc() const;
    bool can_use_chc() const;
    FormulaFeatures current_formula_features(bool has_assumptions = false,
                                             std::span<Term* const> assumptions = {}) const;
    bool assertions_contain_strings(bool has_assumptions = false,
                                    std::span<Term* const> assumptions = {}) const;
    void replay_bv_deferred_to_clausifier();
    void replay_chc_deferred_to_clausifier();
    void flush_core_deferred(bool apply_preproc);
    void resync_assertions_to_engine(size_t count);
    void verify_active_model(bool has_assumptions, std::span<Term* const> assumptions);
    void verify_core_proof();
    void verify_bv_lrat_proof();
    std::optional<LBool> try_check_sat_chc(bool has_assumptions, std::span<Term* const> assumptions);
    std::optional<LBool> try_check_sat_opt(bool has_assumptions, std::span<Term* const> assumptions);
    bool try_check_sat_sygus_inf_pre(bool has_assumptions,
                                     std::span<Term* const> assumptions,
                                     bool formula_has_quant,
                                     std::vector<Term*>& sygus_inf_assertions);
    bool try_check_sat_sygus_inf_fallback(bool formula_has_quant,
                                          const std::vector<Term*>& sygus_inf_assertions);
    std::optional<LBool> try_check_sat_induct(bool has_assumptions,
                                              std::span<Term* const> assumptions,
                                              bool formula_has_quant);
    std::optional<LBool> try_check_sat_fmb(bool has_assumptions,
                                           std::span<Term* const> assumptions,
                                           bool formula_has_quant);
    std::optional<LBool> try_check_sat_fo(bool has_assumptions,
                                          std::span<Term* const> assumptions,
                                          bool formula_has_quant);
    std::optional<LBool> try_check_sat_fast_bv(bool has_assumptions,
                                               std::span<Term* const> assumptions,
                                               bool bypass_quant_pre_engines,
                                               SygusInstSetting sygus_inst_setting,
                                               bool& activate_sygus_inst);
    std::optional<LBool> try_check_sat_diff_logic(bool has_assumptions,
                                                  std::span<Term* const> assumptions);
    std::optional<LBool> try_check_sat_ef(bool has_assumptions,
                                          std::span<Term* const> assumptions,
                                          bool bypass_quant_pre_engines,
                                          SygusInstSetting sygus_inst_setting,
                                          bool& activate_sygus_inst);
    std::optional<LBool> try_check_sat_qsat(bool has_assumptions,
                                            std::span<Term* const> assumptions,
                                            bool bypass_quant_pre_engines);
    std::optional<LBool> try_check_sat_lra_qe(bool has_assumptions,
                                              std::span<Term* const> assumptions,
                                              bool bypass_quant_pre_engines);
    std::optional<LBool> try_check_sat_nia_bv(bool has_assumptions,
                                              std::span<Term* const> assumptions,
                                              int64_t max_budget_ms,
                                              int64_t timeout_div,
                                              bool require_no_callbacks,
                                              bool& attempted);
#ifdef HELIX_HAS_LIBPOLY
    std::optional<LBool> try_check_sat_mcsat(bool has_assumptions,
                                             std::span<Term* const> assumptions);
#endif
    bool verify_interpolants(std::span<Term* const> partition,
                             std::span<const int> start_of_subtree,
                             std::span<Term* const> unpartitioned,
                             const std::vector<Term*>& itps,
                             std::string& out_error);
    LBool check_sat_internal(bool has_assumptions, std::span<Term* const> assumptions);
    Term* simplify_term_rec(Term* t);
    void ensure_sygus_solver_slot();
    void invalidate_abduct_and_find_synth() noexcept;
    std::vector<std::string> collect_unsat_core_names_from_indices(
        std::span<const uint32_t> indices) const;
    bool try_sygus_inference(std::span<Term* const> all_assertions, int64_t budget_ms);
    Term* eval_in_sygus_inf_model(Term* term);
    std::string format_sygus_inf_model() const;

    std::unique_ptr<LogProxy> owned_logger_;
    std::unique_ptr<OptionMap> owned_options_;
    OptionMap& options_;
    Theory theory_;
    TimeoutHandler timeout_;
    ResourceLimit res_limit_;
    StatsRegistry stats_;
    SolverStatIds sid_;

    std::unique_ptr<DPLLEngine> engine_;
    std::unique_ptr<CClosure> cc_;
    std::unique_ptr<ArrayTheory> arr_;
    std::unique_ptr<DataTypeTheory> dt_;
    std::unique_ptr<LinArSolve> linar_;
    std::unique_ptr<Clausifier> clausifier_;
    std::unique_ptr<strings::StringTheory> strings_;
    std::unique_ptr<specrels::SpecialRelationsTheory> specrels_;
    std::unique_ptr<QuantifierTheory> quant_;
    std::unique_ptr<UserPropagatorTheory> user_prop_;
    std::unique_ptr<bv::BvTheory> bv_theory_;
    std::unique_ptr<bv::BvQuantSolver> bv_quant_;
    std::unique_ptr<dl::DiffLogicSolver> dl_solver_;
    ErasedEngineSlot ef_solver_;
    ErasedEngineSlot qsat_solver_;
    std::unique_ptr<nia::NiaBvApproxSolver> nia_bv_solver_;
#ifdef HELIX_HAS_LIBPOLY
    std::unique_ptr<mcsat::HelixMcsatBridge> mcsat_bridge_;
#endif
    ErasedEngineSlot opt_ctx_;
    ErasedEngineSlot chc_solver_;
    ErasedEngineSlot sygus_solver_;
    ErasedEngineSlot abduct_solver_;
    ErasedEngineSlot find_synth_solver_;
    ErasedEngineSlot induct_solver_;
    ErasedEngineSlot fmb_solver_;
    ErasedEngineSlot fo_solver_;
    std::unique_ptr<ModelBuilder> model_;
    std::unique_ptr<HelixSolver> timeout_core_model_solver_;
    OnClauseCallback on_clause_cb_;

    bool bv_deferred_ = false;
    bool chc_deferred_ = false;
    bool core_deferred_ = false;
    bool core_preproc_applied_ = false;
    std::vector<std::pair<Term*, Term*>> core_elim_defs_;
    std::vector<UnconstrainedModelStep> core_unc_model_steps_;
    SolverBackendState backend_;
    bool tptp_proof_trace_ = false;
    bool tptp_allow_fo_sat_ = false;
    bool record_farkas_ = false;
    bool model_valid_ = false;
    bool model_available_ = false;
    bool sygus_filter_sol_explicit_ = false;
    bool sygus_grammar_use_disj_explicit_ = false;
    LBool last_result_ = LBool::UNKNOWN;
    ReasonUnknown reason_unknown_ = ReasonUnknown::NONE;
    uint32_t stack_level_ = 0;
    int32_t assertion_error_level_ = -1;

    std::unordered_map<std::string, std::string> info_map_;
    std::vector<Term*> assertions_;
    std::vector<std::string> assertion_names_;
    std::vector<size_t> assertion_marks_;
    mutable size_t feature_scan_idx_ = 0;
    mutable FormulaFeatures cached_assertion_features_{};
    std::vector<std::pair<size_t, FormulaFeatures>> feature_marks_;
    std::vector<std::pair<std::string, Term*>> named_assertions_;
    std::vector<size_t> named_assertion_marks_;
    std::unordered_map<std::string, Term*> named_terms_;
    std::vector<std::string> named_term_order_;
    std::vector<size_t> named_term_marks_;
    std::unordered_map<Term*, std::vector<std::vector<Term*>>> pattern_map_;

    // Saved UserPropagator config so it survives deferred replay / init_engine()
    struct SavedUserPropConfig {
        bool active = false;
        void* user_ctx = nullptr;
        void* cb_handle = nullptr;
        UserPropagatorTheory::PushCallback push_eh;
        UserPropagatorTheory::PopCallback pop_eh;
        UserPropagatorTheory::FixedCallback fixed_eh;
        UserPropagatorTheory::FinalCallback final_eh;
        UserPropagatorTheory::EqCallback eq_eh;
        UserPropagatorTheory::DiseqCallback diseq_eh;
        UserPropagatorTheory::CreatedCallback created_eh;
        UserPropagatorTheory::DecideCallback decide_eh;
        UserPropagatorTheory::OnBindingCallback on_binding_eh;
        std::vector<Term*> watched_exprs;
        std::vector<FunctionSymbol*> created_funs;
    };
    SavedUserPropConfig saved_uprop_;
    void reapply_user_prop_to_engine();
    std::vector<Term*> last_assumptions_;
    std::unordered_map<Literal, Term*, LiteralHash> assump_lit_to_term_;
    std::vector<std::pair<Term*, Term*>> initial_values_;
    std::vector<size_t> initial_value_marks_;
    std::vector<Term*> preferred_formulas_;
    std::vector<size_t> preferred_marks_;
    std::vector<RecFunDef> rec_fun_defs_;
    std::vector<size_t> rec_fun_def_marks_;
    std::vector<Term*> rec_fun_axioms_;
    std::vector<size_t> rec_fun_axiom_marks_;
    std::vector<FunctionSymbol*> fp_rels_order_;
    std::unordered_set<FunctionSymbol*> fp_rels_;
    std::vector<size_t> fp_rel_marks_;
    std::vector<FpRuleEntry> fp_rules_;
    std::vector<size_t> fp_rule_marks_;
    std::vector<Term*> fp_recorded_queries_;
    std::vector<size_t> fp_query_marks_;
    std::vector<GetValueResult> get_value_impl(std::span<Term* const> terms);
};

} // namespace helix
