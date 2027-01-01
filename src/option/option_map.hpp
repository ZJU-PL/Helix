#pragma once

#include "logic/exceptions.hpp"
#include "logic/logics.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/logger.hpp"

#include <cstdint>
#include <string>
#include <string_view>
#include <unordered_map>
#include <variant>
#include <vector>

namespace helix {

enum class LBool : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
};

inline const char* lbool_to_string(LBool r) noexcept {
    switch (r) {
        case LBool::SAT: return "sat";
        case LBool::UNSAT: return "unsat";
        case LBool::UNKNOWN: return "unknown";
    }
    return "unknown";
}

enum class ProofMode : uint8_t {
    NONE = 0,
    CLAUSES = 1,
    FULL = 2,
    LOWLEVEL = 3,
};

enum class CheckType : uint8_t {
    FULL = 0,
    PROPAGATION = 1,
    QUICK = 2,
};

enum class AvailableTransformations : uint8_t {
    NONE = 0,
    LU = 1,
    RPI = 2,
    RPI_LU = 3,
    LU_RPI = 4,
    RPILU = 5,
    LURPI = 6,
};

enum class InstantiationMethod : uint8_t {
    AUF_CONFLICT = 0,
    E_MATCHING_CONFLICT = 1,
    E_MATCHING_EAGER = 2,
    E_MATCHING_LAZY = 3,
};

enum class ReasonUnknown : uint8_t {
    NONE = 0,
    MEMOUT = 1,
    TIMEOUT = 2,
    INCOMPLETE = 3,
    CANCELLED = 4,
    CRASHED = 5,
    RESOURCE_OUT = 6,
};

enum class BlockModelsMode : uint8_t {
    LITERALS = 0,
    VALUES = 1,
};

enum class ModelCoresMode : uint8_t {
    NONE = 0,
    SIMPLE = 1,
    NON_IMPLIED = 2,
};

enum class SygusRewriterMode : uint8_t {
    NONE = 0,
    BASIC = 1,
    EXTENDED = 2,
};

enum class SygusFilterSolMode : uint8_t {
    NONE = 0,
    STRONG = 1,
    WEAK = 2,
};

enum class SygusEnumMode : uint8_t {
    AUTO = 0,
    FAST = 1,
    SMART = 2,
};

enum class SygusInstSetting : uint8_t {
    OFF = 0,
    AUTO = 1,
    ON = 2,
    ONLY = 3,
};

enum class SygusInstMode : uint8_t {
    PRIORITY_INST = 0,
    PRIORITY_EVAL = 1,
    INTERLEAVE = 2,
};

enum class SygusInstScope : uint8_t {
    IN = 0,
    OUT = 1,
    BOTH = 2,
};

enum class SygusInstTermSel : uint8_t {
    MIN = 0,
    MAX = 1,
    BOTH = 2,
};

enum class SygusInferenceMode : uint8_t {
    OFF = 0,
    TRY = 1,
    ON = 2,
};

enum class SideEngineMode : uint8_t {
    OFF = 0,
    TRY = 1,
    ONLY = 2,
};

enum class SynthStatus : uint8_t {
    SOLUTION = 0,
    NO_SOLUTION = 1,
    UNKNOWN = 2,
};

inline const char* synth_status_to_string(SynthStatus s) noexcept {
    switch (s) {
        case SynthStatus::SOLUTION: return "solution";
        case SynthStatus::NO_SOLUTION: return "infeasible";
        case SynthStatus::UNKNOWN: return "unknown";
    }
    return "unknown";
}

using OptionValue = std::variant<bool, int64_t, double, std::string>;

class OptionMap {
public:
    explicit OptionMap(LogProxy& logger, bool frontend_active = true);

    void set(std::string_view key, const OptionValue& value);
    void set_from_string(std::string_view key, std::string_view raw_val);
    OptionValue get(std::string_view key) const;
    bool has_option(std::string_view key) const;
    void started() { started_ = true; }
    bool is_started() const noexcept { return started_; }
    void reset();

    // Cached fast getters matching SolverOptions & FrontEndOptions
    bool print_success() const noexcept { return print_success_; }
    bool print_terms_cse() const noexcept { return print_terms_cse_; }
    bool continue_on_error() const noexcept { return continue_on_error_; }
    std::string regular_output_channel() const { return regular_out_; }
    bool global_declarations() const noexcept { return global_declarations_; }
    bool produce_assertions() const noexcept { return produce_assertions_; }
    bool produce_models() const noexcept { return produce_models_; }
    bool produce_assignments() const noexcept { return produce_assignments_; }
    bool produce_proofs() const noexcept { return produce_proofs_; }
    bool produce_interpolants() const noexcept { return produce_interpolants_; }
    bool produce_unsat_cores() const noexcept { return produce_unsat_cores_; }
    bool produce_unsat_assumptions() const noexcept { return produce_unsat_assumptions_; }
    bool models_partial() const noexcept { return models_partial_; }
    ModelCoresMode model_cores_mode() const noexcept { return model_cores_mode_; }
    const std::string& model_cores() const noexcept { return model_cores_; }
    int64_t timeout_core_timeout_ms() const noexcept { return timeout_core_timeout_ms_; }
    bool print_cores_full() const noexcept { return print_cores_full_; }
    bool model_check_mode() const noexcept { return model_check_mode_; }
    bool proof_check_mode() const noexcept { return proof_check_mode_; }
    bool interpolant_check_mode() const noexcept { return interpolant_check_mode_; }
    bool unsat_core_check_mode() const noexcept { return unsat_core_check_mode_; }
    bool core_minimize() const noexcept { return core_minimize_; }
    bool unsat_assumptions_check_mode() const noexcept { return unsat_assumptions_check_mode_; }
    bool simplify_interpolants() const noexcept { return simplify_interpolants_; }
    bool simplify_repeatedly() const noexcept { return simplify_repeatedly_; }
    bool offset_equalities() const noexcept { return offset_equalities_; }
    bool strict_logic_check() const noexcept { return strict_logic_check_; }
    bool epr_mode() const noexcept { return epr_mode_; }
    bool unknown_term_dawgs() const noexcept { return unknown_term_dawgs_; }
    bool propagate_unknown_terms() const noexcept { return propagate_unknown_terms_; }
    bool propagate_unknown_aux() const noexcept { return propagate_unknown_aux_; }
    int64_t timeout_ms() const noexcept { return timeout_ms_; }
    int64_t resource_limit() const noexcept { return resource_limit_; }
    int64_t random_seed() const noexcept { return random_seed_; }
    int verbosity() const noexcept { return verbosity_; }
    CheckType check_type() const noexcept { return check_type_; }
    CheckType simplify_check_type() const noexcept { return simplify_check_type_; }
    ProofMode proof_level() const noexcept { return proof_level_; }
    ProofMode effective_proof_mode() const noexcept;
    AvailableTransformations proof_transformation() const noexcept { return proof_trans_; }
    InstantiationMethod instantiation_method() const noexcept { return inst_method_; }
    const std::string& sat_solver() const noexcept { return sat_solver_; }
    const std::string& sat_profile() const noexcept { return sat_profile_; }
    const std::string& proof_format() const noexcept { return proof_format_; }

    // Solver heuristic & preprocessing feature flags
    bool partial_restarts() const noexcept { return partial_restarts_; }
    bool theory_aware_branching() const noexcept { return theory_aware_branching_; }
    bool core_preproc() const noexcept { return core_preproc_; }
    bool ite_flattening() const noexcept { return ite_flattening_; }
    bool symmetry_breaking() const noexcept { return symmetry_breaking_; }
    bool la_transitive_prop() const noexcept { return la_transitive_prop_; }
    bool la_diophantine() const noexcept { return la_diophantine_; }
    bool diff_logic_fast() const noexcept { return diff_logic_fast_; }
    bool quant_rl_order() const noexcept { return quant_rl_order_; }
    bool quant_enum_inst() const noexcept { return quant_enum_inst_; }
    bool pp_elim_bvudiv() const noexcept { return pp_elim_bvudiv_; }
    const std::string& ef_solver() const noexcept { return ef_solver_; }
    const std::string& ef_gen_mode() const noexcept { return ef_gen_mode_; }
    const std::string& qsat_solver() const noexcept { return qsat_solver_; }
    const std::string& mcsat_mode() const noexcept { return mcsat_mode_; }
    bool mcsat_na_mgcd() const noexcept { return mcsat_na_mgcd_; }
    bool mcsat_na_nlsat() const noexcept { return mcsat_na_nlsat_; }
    bool mcsat_na_bound() const noexcept { return mcsat_na_bound_; }
    int64_t mcsat_na_bound_min() const noexcept { return mcsat_na_bound_min_; }
    int64_t mcsat_na_bound_max() const noexcept { return mcsat_na_bound_max_; }
    bool mcsat_l2o() const noexcept { return mcsat_l2o_; }
    bool mcsat_partial_restart() const noexcept { return mcsat_partial_restart_; }
    const std::string& opt_priority() const noexcept { return opt_priority_; }
    const std::string& opt_maxsat_engine() const noexcept { return opt_maxsat_engine_; }
    const std::string& opt_optsmt_engine() const noexcept { return opt_optsmt_engine_; }
    int64_t opt_bisect_rounds() const noexcept { return opt_bisect_rounds_; }
    const std::string& opt_bv_box_engine() const noexcept { return opt_bv_box_engine_; }
    int64_t opt_bv_box_threads() const noexcept { return opt_bv_box_threads_; }
    int64_t opt_bv_box_chunk_bits() const noexcept { return opt_bv_box_chunk_bits_; }
    bool opt_elim_quantifiers() const noexcept { return opt_elim_quantifiers_; }
    bool opt_maxlex_enable() const noexcept { return opt_maxlex_enable_; }
    bool opt_enable_core_rotate() const noexcept { return opt_enable_core_rotate_; }
    bool opt_maxres_lp_relaxation() const noexcept { return opt_maxres_lp_relaxation_; }
    int64_t opt_maxres_lp_relaxation_rlimit() const noexcept { return opt_maxres_lp_relaxation_rlimit_; }
    bool opt_elim_01() const noexcept { return opt_elim_01_; }
    bool opt_pareto_cone_step() const noexcept { return opt_pareto_cone_step_; }
    bool opt_enable_sat() const noexcept { return opt_enable_sat_; }
    bool opt_enable_lns() const noexcept { return opt_enable_lns_; }
    int64_t opt_lns_conflicts() const noexcept { return opt_lns_conflicts_; }
    bool opt_enable_sls() const noexcept { return opt_enable_sls_; }
    bool opt_lex_after_unbounded() const noexcept { return opt_lex_after_unbounded_; }
    bool opt_dump_models() const noexcept { return opt_dump_models_; }
    bool opt_dump_benchmarks() const noexcept { return opt_dump_benchmarks_; }
    const std::string& opt_solution_prefix() const noexcept { return opt_solution_prefix_; }
    bool opt_incremental() const noexcept { return opt_incremental_; }
    bool opt_validate() const noexcept { return opt_validate_; }

    // CHC (Constrained Horn Clause) solver options
    const std::string& chc_engine() const noexcept { return chc_engine_; }
    bool chc_preprocess() const noexcept { return chc_preprocess_; }
    bool chc_template_interp() const noexcept { return chc_template_interp_; }
    bool chc_accel() const noexcept { return chc_accel_; }
    const std::string& chc_bv_encoding() const noexcept { return chc_bv_encoding_; }
    bool chc_verify_solution() const noexcept { return chc_verify_solution_; }
    int64_t chc_max_iterations() const noexcept { return chc_max_iterations_; }
    int64_t chc_symex_max_depth() const noexcept { return chc_symex_max_depth_; }
    int64_t chc_symex_timeout_ms() const noexcept { return chc_symex_timeout_ms_; }
    bool chc_array_split() const noexcept { return chc_array_split_; }
    bool chc_adt_expand() const noexcept { return chc_adt_expand_; }
    bool chc_global_guidance() const noexcept { return chc_global_guidance_; }
    bool chc_bit_ic3() const noexcept { return chc_bit_ic3_; }
    bool chc_quic3() const noexcept { return chc_quic3_; }
    bool chc_tpa() const noexcept { return chc_tpa_; }
    bool chc_kind() const noexcept { return chc_kind_; }
    bool chc_ice() const noexcept { return chc_ice_; }
    bool chc_ice_sfa() const noexcept { return chc_ice_sfa_; }
    bool chc_ice_sfa_joint() const noexcept { return chc_ice_sfa_joint_; }
    bool chc_str_exact_teacher() const noexcept { return chc_str_exact_teacher_; }
    int64_t chc_ice_sfa_max_states_per_rel() const noexcept { return chc_ice_sfa_max_states_per_rel_; }
    int64_t chc_ice_sfa_max_total_states() const noexcept { return chc_ice_sfa_max_total_states_; }
    int64_t chc_ice_sfa_max_minterms() const noexcept { return chc_ice_sfa_max_minterms_; }
    bool chc_symabs() const noexcept { return chc_symabs_; }
    const std::string& chc_symabs_domain() const noexcept { return chc_symabs_domain_; }
    bool chc_symabs_lbe() const noexcept { return chc_symabs_lbe_; }
    int64_t chc_symabs_widening_delay() const noexcept { return chc_symabs_widening_delay_; }
    int64_t chc_symabs_narrowing_iters() const noexcept { return chc_symabs_narrowing_iters_; }
    int64_t chc_symabs_max_oct_cluster() const noexcept { return chc_symabs_max_oct_cluster_; }
    int64_t chc_symabs_partition_bits() const noexcept { return chc_symabs_partition_bits_; }
    bool chc_share_hints() const noexcept { return chc_share_hints_; }
    int64_t chc_portfolio_max_rounds() const noexcept { return chc_portfolio_max_rounds_; }

    // String theory options
    bool strings_exp() const noexcept { return strings_exp_; }
    bool strings_parikh() const noexcept { return strings_parikh_; }
    bool strings_periodic() const noexcept { return strings_periodic_; }
    bool strings_len_abs() const noexcept { return strings_len_abs_; }
    int64_t strings_split_limit() const noexcept { return strings_split_limit_; }
    bool strings_fmf() const noexcept { return strings_fmf_; }
    bool strings_sat_bmc() const noexcept { return strings_sat_bmc_; }

    // SyGuS, abduction, and SyGuS-based quantifier instantiation options
    bool sygus_add_const_grammar() const noexcept { return sygus_add_const_grammar_; }
    bool sygus_min_grammar() const noexcept { return sygus_min_grammar_; }
    SygusRewriterMode sygus_rewriter() const noexcept { return sygus_rewriter_; }
    bool sygus_repair_const() const noexcept { return sygus_repair_const_; }
    bool sygus_stream() const noexcept { return sygus_stream_; }
    int64_t sygus_max_size() const noexcept { return sygus_max_size_; }
    bool sygus_pbe() const noexcept { return sygus_pbe_; }
    bool sygus_unif() const noexcept { return sygus_unif_; }
    bool sygus_si() const noexcept { return sygus_si_; }
    bool sygus_inv_chc() const noexcept { return sygus_inv_chc_; }
    bool sygus_grammar_use_disj() const noexcept { return sygus_grammar_use_disj_; }
    SygusFilterSolMode sygus_filter_sol() const noexcept { return sygus_filter_sol_; }
    SygusEnumMode sygus_enum() const noexcept { return sygus_enum_; }
    bool check_synth_sol() const noexcept { return check_synth_sol_; }
    bool produce_abducts() const noexcept { return produce_abducts_; }
    bool check_abducts() const noexcept { return check_abducts_; }
    SygusInstSetting sygus_inst() const noexcept { return sygus_inst_; }
    SygusInstMode sygus_inst_mode() const noexcept { return sygus_inst_mode_; }
    SygusInstScope sygus_inst_scope() const noexcept { return sygus_inst_scope_; }
    SygusInstTermSel sygus_inst_term_sel() const noexcept { return sygus_inst_term_sel_; }
    SygusInferenceMode sygus_inference() const noexcept { return sygus_inference_; }
    SideEngineMode induct_mode() const noexcept { return induct_mode_; }
    SideEngineMode fmb_mode() const noexcept { return fmb_mode_; }
    SideEngineMode fo_sup_mode() const noexcept { return fo_sup_mode_; }
    bool fo_sine() const noexcept { return fo_sine_; }

    LogProxy& logger() const noexcept { return logger_; }

private:
    void init_defaults();
    static bool parse_bool(std::string_view s);

    LogProxy& logger_;
    [[maybe_unused]] bool frontend_active_;
    bool started_ = false;

    bool print_success_ = false;
    bool print_terms_cse_ = true;
    bool continue_on_error_ = true;
    std::string regular_out_ = "stdout";
    std::string diag_out_ = "stderr";
    bool global_declarations_ = false;
    bool produce_assertions_ = false;
    bool produce_models_ = false;
    bool produce_assignments_ = false;
    bool produce_proofs_ = false;
    bool produce_interpolants_ = false;
    bool produce_unsat_cores_ = false;
    bool produce_unsat_assumptions_ = false;
    bool models_partial_ = false;
    ModelCoresMode model_cores_mode_ = ModelCoresMode::NONE;
    std::string model_cores_ = "none";
    int64_t timeout_core_timeout_ms_ = 1000;
    bool print_cores_full_ = false;
    bool model_check_mode_ = false;
    bool proof_check_mode_ = false;
    bool interpolant_check_mode_ = false;
    bool unsat_core_check_mode_ = false;
    bool core_minimize_ = false;
    bool unsat_assumptions_check_mode_ = false;
    bool simplify_interpolants_ = false;
    bool simplify_repeatedly_ = true;
    bool offset_equalities_ = true;
    bool strict_logic_check_ = true;
    bool epr_mode_ = false;
    bool unknown_term_dawgs_ = true;
    bool propagate_unknown_terms_ = false;
    bool propagate_unknown_aux_ = false;
    int64_t timeout_ms_ = 0;
    int64_t resource_limit_ = 0;
    int64_t random_seed_ = 11350294LL;
    int verbosity_ = LogProxy::LOGLEVEL_INFO;
    CheckType check_type_ = CheckType::FULL;
    CheckType simplify_check_type_ = CheckType::QUICK;
    ProofMode proof_level_ = ProofMode::NONE;
    AvailableTransformations proof_trans_ = AvailableTransformations::NONE;
    InstantiationMethod inst_method_ = InstantiationMethod::E_MATCHING_CONFLICT;
    std::string sat_solver_ = "auto";
    std::string sat_profile_ = "default";
    std::string proof_format_ = "resolute";
    bool partial_restarts_ = true;
    bool theory_aware_branching_ = false;
    bool core_preproc_ = true;
    bool ite_flattening_ = true;
    bool symmetry_breaking_ = true;
    bool la_transitive_prop_ = false;
    bool la_diophantine_ = true;
    bool diff_logic_fast_ = true;
    bool quant_rl_order_ = false;
    bool quant_enum_inst_ = false;
    bool pp_elim_bvudiv_ = false;
    std::string ef_solver_ = "auto";
    std::string ef_gen_mode_ = "auto";
    std::string qsat_solver_ = "off";
    std::string mcsat_mode_ = "auto";
    bool mcsat_na_mgcd_ = false;
    bool mcsat_na_nlsat_ = false;
    bool mcsat_na_bound_ = false;
    int64_t mcsat_na_bound_min_ = -1;
    int64_t mcsat_na_bound_max_ = -1;
    bool mcsat_l2o_ = false;
    bool mcsat_partial_restart_ = true;
    std::string opt_priority_ = "lex";
    std::string opt_maxsat_engine_ = "maxres";
    std::string opt_optsmt_engine_ = "basic";
    int64_t opt_bisect_rounds_ = 64;
    std::string opt_bv_box_engine_ = "basic";
    int64_t opt_bv_box_threads_ = 1;
    int64_t opt_bv_box_chunk_bits_ = 1;
    bool opt_elim_quantifiers_ = true;
    bool opt_maxlex_enable_ = true;
    bool opt_enable_core_rotate_ = true;
    bool opt_maxres_lp_relaxation_ = true;
    int64_t opt_maxres_lp_relaxation_rlimit_ = 1000000;
    bool opt_elim_01_ = true;
    bool opt_pareto_cone_step_ = true;
    bool opt_enable_sat_ = true;
    bool opt_enable_lns_ = false;
    int64_t opt_lns_conflicts_ = 1000;
    bool opt_enable_sls_ = false;
    bool opt_lex_after_unbounded_ = true;
    bool opt_dump_models_ = false;
    bool opt_dump_benchmarks_ = false;
    std::string opt_solution_prefix_;
    bool opt_incremental_ = false;
    bool opt_validate_ = false;
    std::string chc_engine_ = "auto";
    bool chc_preprocess_ = true;
    bool chc_template_interp_ = true;
    bool chc_accel_ = true;
    std::string chc_bv_encoding_ = "auto";
    bool chc_verify_solution_ = true;
    int64_t chc_max_iterations_ = 0;
    int64_t chc_symex_max_depth_ = 0;
    int64_t chc_symex_timeout_ms_ = 500;
    bool chc_array_split_ = true;
    bool chc_adt_expand_ = true;
    bool chc_global_guidance_ = true;
    bool chc_bit_ic3_ = true;
    bool chc_quic3_ = true;
    bool chc_tpa_ = true;
    bool chc_kind_ = true;
    bool chc_ice_ = true;
    bool chc_ice_sfa_ = true;
    bool chc_ice_sfa_joint_ = true;
    bool chc_str_exact_teacher_ = true;
    int64_t chc_ice_sfa_max_states_per_rel_ = 6;
    int64_t chc_ice_sfa_max_total_states_ = 12;
    int64_t chc_ice_sfa_max_minterms_ = 16;
    bool chc_symabs_ = false;
    std::string chc_symabs_domain_ = "auto";
    bool chc_symabs_lbe_ = true;
    int64_t chc_symabs_widening_delay_ = 2;
    int64_t chc_symabs_narrowing_iters_ = 4;
    int64_t chc_symabs_max_oct_cluster_ = 8;
    int64_t chc_symabs_partition_bits_ = 3;
    bool chc_share_hints_ = true;
    int64_t chc_portfolio_max_rounds_ = 6;
    bool strings_exp_ = true;
    bool strings_parikh_ = true;
    bool strings_periodic_ = true;
    bool strings_len_abs_ = true;
    int64_t strings_split_limit_ = 5000;
    bool strings_fmf_ = false;
    bool strings_sat_bmc_ = false;
    bool sygus_add_const_grammar_ = true;
    bool sygus_min_grammar_ = true;
    SygusRewriterMode sygus_rewriter_ = SygusRewriterMode::EXTENDED;
    bool sygus_repair_const_ = true;
    bool sygus_stream_ = false;
    int64_t sygus_max_size_ = 0;
    bool sygus_pbe_ = true;
    bool sygus_unif_ = true;
    bool sygus_si_ = true;
    bool sygus_inv_chc_ = true;
    bool sygus_grammar_use_disj_ = true;
    SygusFilterSolMode sygus_filter_sol_ = SygusFilterSolMode::NONE;
    SygusEnumMode sygus_enum_ = SygusEnumMode::AUTO;
    bool check_synth_sol_ = false;
    bool produce_abducts_ = false;
    bool check_abducts_ = false;
    SygusInstSetting sygus_inst_ = SygusInstSetting::AUTO;
    SygusInstMode sygus_inst_mode_ = SygusInstMode::PRIORITY_INST;
    SygusInstScope sygus_inst_scope_ = SygusInstScope::IN;
    SygusInstTermSel sygus_inst_term_sel_ = SygusInstTermSel::MIN;
    SygusInferenceMode sygus_inference_ = SygusInferenceMode::OFF;
    SideEngineMode induct_mode_ = SideEngineMode::OFF;
    SideEngineMode fmb_mode_ = SideEngineMode::OFF;
    SideEngineMode fo_sup_mode_ = SideEngineMode::OFF;
    bool fo_sine_ = false;
};

} // namespace helix
