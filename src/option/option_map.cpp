#include "option/option_map.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <cctype>

namespace helix {

namespace {

std::string to_lower_copy(std::string_view sv) {
    std::string r(sv);
    for (char& c : r) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    return r;
}

std::string to_upper_copy(std::string_view sv) {
    std::string r(sv);
    for (char& c : r) c = static_cast<char>(std::toupper(static_cast<unsigned char>(c)));
    return r;
}

} // namespace

OptionMap::OptionMap(LogProxy& logger, bool frontend_active)
    : logger_(logger), frontend_active_(frontend_active) {
    init_defaults();
}

void OptionMap::init_defaults() {
    print_success_ = false;
    print_terms_cse_ = true;
    continue_on_error_ = true;
    regular_out_ = "stdout";
    diag_out_ = "stderr";
    global_declarations_ = false;
    produce_assertions_ = false;
    produce_models_ = false;
    produce_assignments_ = false;
    produce_proofs_ = false;
    produce_interpolants_ = false;
    produce_unsat_cores_ = false;
    produce_unsat_assumptions_ = false;
    models_partial_ = false;
    model_cores_mode_ = ModelCoresMode::NONE;
    model_cores_ = "none";
    timeout_core_timeout_ms_ = 1000;
    print_cores_full_ = false;
    model_check_mode_ = false;
    proof_check_mode_ = false;
    interpolant_check_mode_ = false;
    unsat_core_check_mode_ = false;
    core_minimize_ = false;
    unsat_assumptions_check_mode_ = false;
    simplify_interpolants_ = false;
    simplify_repeatedly_ = true;
    offset_equalities_ = true;
    strict_logic_check_ = true;
    epr_mode_ = false;
    unknown_term_dawgs_ = true;
    propagate_unknown_terms_ = false;
    propagate_unknown_aux_ = false;
    timeout_ms_ = 0;
    resource_limit_ = 0;
    random_seed_ = 11350294LL;
    verbosity_ = LogProxy::LOGLEVEL_INFO;
    sat_solver_ = "auto";
    sat_profile_ = "default";
    proof_format_ = "resolute";
    partial_restarts_ = true;
    theory_aware_branching_ = false;
    core_preproc_ = true;
    ite_flattening_ = true;
    symmetry_breaking_ = true;
    la_transitive_prop_ = false;
    la_diophantine_ = true;
    diff_logic_fast_ = true;
    quant_rl_order_ = false;
    quant_enum_inst_ = false;
    pp_elim_bvudiv_ = false;
    ef_solver_ = "auto";
    ef_gen_mode_ = "auto";
    qsat_solver_ = "off";
    mcsat_mode_ = "auto";
    mcsat_na_mgcd_ = false;
    mcsat_na_nlsat_ = false;
    mcsat_na_bound_ = false;
    mcsat_na_bound_min_ = -1;
    mcsat_na_bound_max_ = -1;
    mcsat_l2o_ = false;
    mcsat_partial_restart_ = true;
    opt_priority_ = "lex";
    opt_maxsat_engine_ = "maxres";
    opt_optsmt_engine_ = "basic";
    opt_bisect_rounds_ = 64;
    opt_bv_box_threads_ = 1;
    opt_bv_box_chunk_bits_ = 1;
    opt_elim_quantifiers_ = true;
    opt_maxlex_enable_ = true;
    opt_enable_core_rotate_ = true;
    opt_maxres_lp_relaxation_ = true;
    opt_maxres_lp_relaxation_rlimit_ = 1000000;
    opt_elim_01_ = true;
    opt_pareto_cone_step_ = true;
    opt_enable_sat_ = true;
    opt_enable_lns_ = false;
    opt_lns_conflicts_ = 1000;
    opt_enable_sls_ = false;
    opt_lex_after_unbounded_ = true;
    opt_dump_models_ = false;
    opt_dump_benchmarks_ = false;
    opt_solution_prefix_.clear();
    opt_incremental_ = false;
    chc_engine_ = "auto";
    chc_preprocess_ = true;
    chc_template_interp_ = true;
    chc_accel_ = true;
    chc_bv_encoding_ = "auto";
    chc_verify_solution_ = true;
    chc_max_iterations_ = 0;
    chc_symex_max_depth_ = 0;
    chc_symex_timeout_ms_ = 500;
    chc_array_split_ = true;
    chc_adt_expand_ = true;
    chc_global_guidance_ = true;
    chc_bit_ic3_ = true;
    chc_quic3_ = true;
    chc_tpa_ = true;
    chc_kind_ = true;
    chc_ice_ = true;
    chc_share_hints_ = true;
    chc_portfolio_max_rounds_ = 6;
    strings_exp_ = true;
    strings_parikh_ = true;
    strings_periodic_ = true;
    strings_len_abs_ = true;
    strings_split_limit_ = 5000;
    strings_fmf_ = false;
    strings_sat_bmc_ = false;
    sygus_add_const_grammar_ = true;
    sygus_min_grammar_ = true;
    sygus_rewriter_ = SygusRewriterMode::EXTENDED;
    sygus_repair_const_ = true;
    sygus_stream_ = false;
    sygus_max_size_ = 0;
    sygus_pbe_ = true;
    sygus_unif_ = true;
    sygus_si_ = true;
    sygus_inv_chc_ = true;
    sygus_grammar_use_disj_ = true;
    sygus_filter_sol_ = SygusFilterSolMode::NONE;
    sygus_enum_ = SygusEnumMode::AUTO;
    check_synth_sol_ = false;
    produce_abducts_ = false;
    check_abducts_ = false;
    sygus_inst_ = SygusInstSetting::AUTO;
    sygus_inst_mode_ = SygusInstMode::PRIORITY_INST;
    sygus_inst_scope_ = SygusInstScope::IN;
    sygus_inst_term_sel_ = SygusInstTermSel::MIN;
    sygus_inference_ = SygusInferenceMode::OFF;
    induct_mode_ = SideEngineMode::OFF;
    fmb_mode_ = SideEngineMode::OFF;
    fo_sup_mode_ = SideEngineMode::OFF;
    fo_sine_ = false;
    logger_.set_loglevel(verbosity_);
    check_type_ = CheckType::FULL;
    simplify_check_type_ = CheckType::QUICK;
    proof_level_ = ProofMode::NONE;
    proof_trans_ = AvailableTransformations::NONE;
    inst_method_ = InstantiationMethod::E_MATCHING_CONFLICT;
}

void OptionMap::reset() {
    started_ = false;
    init_defaults();
}

bool OptionMap::parse_bool(std::string_view s) {
    std::string l = to_lower_copy(s);
    if (l == "true" || l == "1") return true;
    if (l == "false" || l == "0") return false;
    throw SMTLIBException("Invalid boolean option value: " + std::string(s));
}

ProofMode OptionMap::effective_proof_mode() const noexcept {
    if (proof_level_ != ProofMode::NONE) return proof_level_;
    if (produce_proofs_ || proof_check_mode_) {
        return (proof_format_ == "alethe") ? ProofMode::FULL : ProofMode::LOWLEVEL;
    }
    if (produce_interpolants_) return ProofMode::CLAUSES;
    return ProofMode::NONE;
}

bool OptionMap::has_option(std::string_view key) const {
    return key == smtlib::VERBOSITY ||
           key == smtlib::TIMEOUT ||
           key == smtlib::REPRODUCIBLE_RESOURCE_LIMIT ||
           key == smtlib::RANDOM_SEED ||
           key == smtlib::PRODUCE_ASSERTIONS ||
           key == smtlib::INTERACTIVE_MODE ||
           key == smtlib::PRODUCE_MODELS ||
           key == smtlib::MODELS_PARTIAL ||
           key == smtlib::MODEL_CORES ||
           key == smtlib::TIMEOUT_CORE_TIMEOUT ||
           key == smtlib::PRINT_CORES_FULL ||
           key == smtlib::MODEL_CHECK_MODE ||
           key == smtlib::PRODUCE_ASSIGNMENTS ||
           key == smtlib::PRODUCE_PROOFS ||
           key == smtlib::PROOF_TRANSFORMATION ||
           key == smtlib::PROOF_CHECK_MODE ||
           key == smtlib::PROOF_LEVEL ||
           key == smtlib::PRODUCE_INTERPOLANTS ||
           key == smtlib::INTERPOLANT_CHECK_MODE ||
           key == smtlib::SIMPLIFY_INTERPOLANTS ||
           key == smtlib::PRODUCE_UNSAT_CORES ||
           key == smtlib::UNSAT_CORE_CHECK_MODE ||
           key == smtlib::CORE_MINIMIZE ||
           key == smtlib::PRODUCE_UNSAT_ASSUMPTIONS ||
           key == smtlib::UNSAT_ASSUMPTIONS_CHECK_MODE ||
           key == smtlib::CHECK_TYPE ||
           key == smtlib::EPR ||
           key == smtlib::INSTANTIATION_METHOD ||
           key == smtlib::UNKNOWN_TERM_DAWGS ||
           key == smtlib::PROPAGATE_UNKNOWN_TERMS ||
           key == smtlib::PROPAGATE_UNKNOWN_AUX ||
           key == smtlib::OFFSET_EQUALITIES ||
           key == smtlib::STRICT_LOGIC_CHECK ||
           key == smtlib::SIMPLIFY_CHECK_TYPE ||
           key == smtlib::SIMPLIFY_REPEATEDLY ||
           key == smtlib::GLOBAL_DECLARATIONS ||
           key == smtlib::PRINT_SUCCESS ||
           key == smtlib::REGULAR_OUTPUT_CHANNEL ||
           key == smtlib::DIAGNOSTIC_OUTPUT_CHANNEL ||
           key == smtlib::PRINT_TERMS_CSE ||
           key == smtlib::CONTINUE_ON_ERROR ||
           key == ":sat-solver" ||
           key == ":sat-profile" ||
           key == ":proof-format" ||
           key == ":partial-restarts" ||
           key == ":theory-aware-branching" ||
           key == ":core-preproc" ||
           key == ":ite-flattening" ||
           key == ":symmetry-breaking" ||
           key == ":la-transitive-prop" ||
           key == ":la-diophantine" ||
           key == ":diff-logic-fast" ||
           key == ":quant-rl-order" ||
           key == ":quant-enum-inst" ||
           key == ":pp-elim-bvudiv" ||
           key == ":ef-solver" ||
           key == ":ef-gen-mode" ||
           key == ":qsat-solver" ||
           key == ":mcsat" ||
           key == ":mcsat-na-mgcd" ||
           key == ":mcsat-na-nlsat" ||
           key == ":mcsat-na-bound" ||
           key == ":mcsat-na-bound-min" ||
           key == ":mcsat-na-bound-max" ||
           key == ":mcsat-l2o" ||
           key == ":mcsat-partial-restart" ||
           key == ":opt.priority" ||
           key == ":opt.maxsat_engine" ||
           key == ":opt.optsmt_engine" ||
           key == ":opt.optsmt_bisect_rounds" ||
           key == ":opt.bv_box_threads" ||
           key == ":opt.bv_box_chunk_bits" ||
           key == ":opt.elim_quantifiers" ||
           key == ":opt.maxlex_enable" ||
           key == ":opt.enable_core_rotate" ||
           key == ":opt.maxres_lp_relaxation" ||
           key == ":opt.maxres_lp_relaxation_rlimit" ||
           key == ":opt.elim_01" ||
           key == ":opt.pareto_cone_step" ||
           key == ":opt.enable_sat" ||
           key == ":opt.enable_lns" ||
           key == ":opt.lns_conflicts" ||
           key == ":opt.enable_sls" ||
           key == ":opt.optsmt_lex_after_unbounded" ||
           key == ":opt.dump_models" ||
           key == ":opt.dump_benchmarks" ||
           key == ":opt.solution_prefix" ||
           key == ":opt.incremental" ||
           key == ":chc.engine" ||
           key == ":chc.preprocess" ||
           key == ":chc.template-interp" ||
           key == ":chc.accel" ||
           key == ":chc.bv-encoding" ||
           key == ":chc.verify-solution" ||
           key == ":chc.max-iterations" ||
           key == ":chc.symex-max-depth" ||
           key == ":chc.symex-timeout-ms" ||
           key == ":chc.array-split" ||
           key == ":chc.adt-expand" ||
           key == ":chc.global-guidance" ||
           key == ":chc.bit-ic3" ||
           key == ":chc.quic3" ||
           key == ":chc.tpa" ||
           key == ":chc.kind" ||
           key == ":chc.ice" ||
           key == ":chc.share-hints" ||
           key == ":chc.portfolio-max-rounds" ||
           key == smtlib::STRINGS_EXP ||
           key == smtlib::STRINGS_PARIKH ||
           key == smtlib::STRINGS_PERIODIC ||
           key == smtlib::STRINGS_LEN_ABS ||
           key == smtlib::STRINGS_SPLIT_LIMIT ||
           key == smtlib::STRINGS_FMF ||
           key == smtlib::STRINGS_SAT_BMC ||
           key == smtlib::SYGUS_ADD_CONST_GRAMMAR ||
           key == smtlib::SYGUS_MIN_GRAMMAR ||
           key == smtlib::SYGUS_REWRITER ||
           key == smtlib::SYGUS_REPAIR_CONST ||
           key == smtlib::SYGUS_STREAM ||
           key == smtlib::SYGUS_MAX_SIZE ||
           key == smtlib::SYGUS_PBE ||
           key == smtlib::SYGUS_UNIF ||
           key == smtlib::SYGUS_SI ||
           key == smtlib::SYGUS_INV_CHC ||
           key == smtlib::SYGUS_GRAMMAR_USE_DISJ ||
           key == smtlib::SYGUS_FILTER_SOL ||
           key == smtlib::OPT_SYGUS_ENUM ||
           key == smtlib::CHECK_SYNTH_SOL ||
           key == smtlib::PRODUCE_ABDUCTS ||
           key == smtlib::CHECK_ABDUCTS ||
           key == smtlib::SYGUS_INST ||
           key == smtlib::SYGUS_INST_MODE ||
           key == smtlib::SYGUS_INST_SCOPE ||
           key == smtlib::SYGUS_INST_TERM_SEL ||
           key == smtlib::SYGUS_INFERENCE ||
           key == smtlib::INDUCT_MODE ||
           key == smtlib::FMB_MODE ||
           key == smtlib::FO_SUP_MODE ||
           key == smtlib::FO_SINE;
}

void OptionMap::set_from_string(std::string_view key, std::string_view raw) {
    if (key == smtlib::VERBOSITY || key == smtlib::TIMEOUT ||
        key == smtlib::TIMEOUT_CORE_TIMEOUT ||
        key == smtlib::REPRODUCIBLE_RESOURCE_LIMIT || key == smtlib::RANDOM_SEED ||
        key == ":mcsat-na-bound-min" || key == ":mcsat-na-bound-max" ||
        key == ":opt.optsmt_bisect_rounds" ||
        key == ":opt.bv_box_threads" ||
        key == ":opt.bv_box_chunk_bits" ||
        key == ":opt.maxres_lp_relaxation_rlimit" ||
        key == ":opt.lns_conflicts" ||
        key == ":chc.max-iterations" ||
        key == ":chc.symex-max-depth" ||
        key == ":chc.symex-timeout-ms" ||
        key == ":chc.portfolio-max-rounds" ||
        key == smtlib::STRINGS_SPLIT_LIMIT ||
        key == smtlib::SYGUS_MAX_SIZE) {
        set(key, static_cast<int64_t>(std::stoll(std::string(raw))));
    } else if (key == smtlib::REGULAR_OUTPUT_CHANNEL || key == smtlib::DIAGNOSTIC_OUTPUT_CHANNEL ||
               key == smtlib::PROOF_TRANSFORMATION || key == smtlib::PROOF_LEVEL ||
               key == smtlib::CHECK_TYPE || key == smtlib::SIMPLIFY_CHECK_TYPE ||
               key == smtlib::MODEL_CORES ||
               key == smtlib::INSTANTIATION_METHOD || key == ":sat-solver" ||
               key == ":sat-profile" ||
               key == ":proof-format" ||
               key == ":ef-solver" || key == ":ef-gen-mode" ||
               key == ":qsat-solver" ||
               key == ":mcsat" ||
               key == ":opt.priority" || key == ":opt.maxsat_engine" ||
               key == ":opt.optsmt_engine" || key == ":opt.solution_prefix" ||
               key == ":chc.engine" || key == ":chc.bv-encoding" ||
               key == smtlib::SYGUS_REWRITER ||
               key == smtlib::SYGUS_FILTER_SOL ||
               key == smtlib::OPT_SYGUS_ENUM ||
               key == smtlib::SYGUS_INST ||
               key == smtlib::SYGUS_INST_MODE ||
               key == smtlib::SYGUS_INST_SCOPE ||
               key == smtlib::SYGUS_INST_TERM_SEL ||
               key == smtlib::SYGUS_INFERENCE ||
               key == smtlib::INDUCT_MODE ||
               key == smtlib::FMB_MODE ||
               key == smtlib::FO_SUP_MODE) {
        set(key, std::string(raw));
    } else if (has_option(key)) {
        set(key, parse_bool(raw));
    } else {
        throw UnsupportedOperationException("Unknown option " + std::string(key));
    }
}

void OptionMap::set(std::string_view key, const OptionValue& val) {
    auto as_bool = [&]() {
        if (std::holds_alternative<bool>(val)) return std::get<bool>(val);
        if (std::holds_alternative<std::string>(val)) return parse_bool(std::get<std::string>(val));
        throw SMTLIBException("Expected boolean for option " + std::string(key));
    };
    auto as_i64 = [&]() {
        if (std::holds_alternative<int64_t>(val)) return std::get<int64_t>(val);
        if (std::holds_alternative<std::string>(val)) return static_cast<int64_t>(std::stoll(std::get<std::string>(val)));
        throw SMTLIBException("Expected integer for option " + std::string(key));
    };
    auto as_str = [&]() {
        if (std::holds_alternative<std::string>(val)) return std::get<std::string>(val);
        if (std::holds_alternative<bool>(val)) return std::string(std::get<bool>(val) ? "true" : "false");
        if (std::holds_alternative<int64_t>(val)) return std::to_string(std::get<int64_t>(val));
        return std::to_string(std::get<double>(val));
    };

    if (key == smtlib::PRINT_SUCCESS) { print_success_ = as_bool(); return; }
    if (key == smtlib::PRINT_TERMS_CSE) { print_terms_cse_ = as_bool(); return; }
    if (key == smtlib::CONTINUE_ON_ERROR) { continue_on_error_ = as_bool(); return; }
    if (key == smtlib::REGULAR_OUTPUT_CHANNEL) { regular_out_ = as_str(); return; }
    if (key == smtlib::DIAGNOSTIC_OUTPUT_CHANNEL) {
        diag_out_ = as_str();
        if (logger_.can_change_destination()) logger_.change_destination(diag_out_);
        return;
    }
    if (key == smtlib::VERBOSITY) {
        verbosity_ = static_cast<int>(as_i64());
        logger_.set_loglevel(verbosity_);
        return;
    }
    if (key == smtlib::TIMEOUT) { timeout_ms_ = as_i64(); return; }
    if (key == smtlib::REPRODUCIBLE_RESOURCE_LIMIT) { resource_limit_ = as_i64(); return; }
    if (key == smtlib::RANDOM_SEED) { random_seed_ = as_i64(); return; }
    if (key == smtlib::PRODUCE_ASSERTIONS || key == smtlib::INTERACTIVE_MODE) { produce_assertions_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_MODELS) { produce_models_ = as_bool(); return; }
    if (key == smtlib::MODELS_PARTIAL) { models_partial_ = as_bool(); return; }
    if (key == smtlib::MODEL_CORES) {
        std::string l = to_lower_copy(as_str());
        if (l == "none") { model_cores_mode_ = ModelCoresMode::NONE; model_cores_ = "none"; }
        else if (l == "simple") { model_cores_mode_ = ModelCoresMode::SIMPLE; model_cores_ = "simple"; }
        else if (l == "non-implied") { model_cores_mode_ = ModelCoresMode::NON_IMPLIED; model_cores_ = "non-implied"; }
        else throw SMTLIBException("Invalid :model-cores mode: " + l + " (expected none, simple, or non-implied)");
        return;
    }
    if (key == smtlib::TIMEOUT_CORE_TIMEOUT) {
        int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid :timeout-core-timeout: must be non-negative");
        timeout_core_timeout_ms_ = v;
        return;
    }
    if (key == smtlib::PRINT_CORES_FULL) { print_cores_full_ = as_bool(); return; }
    if (key == smtlib::MODEL_CHECK_MODE) { model_check_mode_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_ASSIGNMENTS) { produce_assignments_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_PROOFS) { produce_proofs_ = as_bool(); return; }
    if (key == smtlib::PROOF_CHECK_MODE) { proof_check_mode_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_INTERPOLANTS) { produce_interpolants_ = as_bool(); return; }
    if (key == smtlib::INTERPOLANT_CHECK_MODE) { interpolant_check_mode_ = as_bool(); return; }
    if (key == smtlib::SIMPLIFY_INTERPOLANTS) { simplify_interpolants_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_UNSAT_CORES) { produce_unsat_cores_ = as_bool(); return; }
    if (key == smtlib::UNSAT_CORE_CHECK_MODE) { unsat_core_check_mode_ = as_bool(); return; }
    if (key == smtlib::CORE_MINIMIZE) { core_minimize_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_UNSAT_ASSUMPTIONS) { produce_unsat_assumptions_ = as_bool(); return; }
    if (key == smtlib::UNSAT_ASSUMPTIONS_CHECK_MODE) { unsat_assumptions_check_mode_ = as_bool(); return; }
    if (key == smtlib::EPR) { epr_mode_ = as_bool(); return; }
    if (key == smtlib::UNKNOWN_TERM_DAWGS) { unknown_term_dawgs_ = as_bool(); return; }
    if (key == smtlib::PROPAGATE_UNKNOWN_TERMS) { propagate_unknown_terms_ = as_bool(); return; }
    if (key == smtlib::PROPAGATE_UNKNOWN_AUX) { propagate_unknown_aux_ = as_bool(); return; }
    if (key == smtlib::OFFSET_EQUALITIES) { offset_equalities_ = as_bool(); return; }
    if (key == smtlib::STRICT_LOGIC_CHECK) { strict_logic_check_ = as_bool(); return; }
    if (key == smtlib::SIMPLIFY_REPEATEDLY) { simplify_repeatedly_ = as_bool(); return; }
    if (key == smtlib::GLOBAL_DECLARATIONS) { global_declarations_ = as_bool(); return; }

    if (key == smtlib::CHECK_TYPE || key == smtlib::SIMPLIFY_CHECK_TYPE) {
        std::string u = to_upper_copy(as_str());
        CheckType ct;
        if (u == "FULL") ct = CheckType::FULL;
        else if (u == "PROPAGATION") ct = CheckType::PROPAGATION;
        else if (u == "QUICK") ct = CheckType::QUICK;
        else throw SMTLIBException("Invalid check type: " + u);
        if (key == smtlib::CHECK_TYPE) check_type_ = ct;
        else simplify_check_type_ = ct;
        return;
    }
    if (key == smtlib::PROOF_LEVEL) {
        std::string u = to_upper_copy(as_str());
        if (u == "NONE") proof_level_ = ProofMode::NONE;
        else if (u == "CLAUSES") proof_level_ = ProofMode::CLAUSES;
        else if (u == "FULL") proof_level_ = ProofMode::FULL;
        else if (u == "LOWLEVEL") proof_level_ = ProofMode::LOWLEVEL;
        else throw SMTLIBException("Invalid proof level: " + u);
        return;
    }
    if (key == smtlib::PROOF_TRANSFORMATION) {
        std::string u = to_upper_copy(as_str());
        if (u == "NONE") proof_trans_ = AvailableTransformations::NONE;
        else if (u == "LU") proof_trans_ = AvailableTransformations::LU;
        else if (u == "RPI") proof_trans_ = AvailableTransformations::RPI;
        else if (u == "RPI_LU" || u == "RPILU") proof_trans_ = AvailableTransformations::RPI_LU;
        else if (u == "LU_RPI" || u == "LURPI") proof_trans_ = AvailableTransformations::LU_RPI;
        else throw SMTLIBException("Invalid proof transformation: " + u);
        return;
    }
    if (key == smtlib::INSTANTIATION_METHOD) {
        std::string u = to_upper_copy(as_str());
        if (u == "AUF_CONFLICT") inst_method_ = InstantiationMethod::AUF_CONFLICT;
        else if (u == "E_MATCHING_CONFLICT") inst_method_ = InstantiationMethod::E_MATCHING_CONFLICT;
        else if (u == "E_MATCHING_EAGER") inst_method_ = InstantiationMethod::E_MATCHING_EAGER;
        else if (u == "E_MATCHING_LAZY") inst_method_ = InstantiationMethod::E_MATCHING_LAZY;
        else throw SMTLIBException("Invalid instantiation method: " + u);
        return;
    }
    if (key == ":sat-solver") {
        std::string l = to_lower_copy(as_str());
        if (l != "cadical" && l != "kissat" &&
            l != "cms" && l != "cryptominisat" && l != "auto") {
            throw SMTLIBException("Invalid sat-solver backend: " + l);
        }
        if (l == "cryptominisat") sat_solver_ = "cms";
        else sat_solver_ = l;
        return;
    }
    if (key == ":sat-profile") {
        std::string l = to_lower_copy(as_str());
        if (l != "default" && l != "sat" && l != "unsat") {
            throw SMTLIBException("Invalid sat-profile: " + l + " (expected default, sat, or unsat)");
        }
        sat_profile_ = l;
        return;
    }
    if (key == ":proof-format") {
        std::string l = to_lower_copy(as_str());
        if (l != "resolute" && l != "alethe" && l != "lrat") {
            throw SMTLIBException("Invalid proof-format: " + l + " (expected resolute, alethe, or lrat)");
        }
        proof_format_ = l;
        return;
    }
    if (key == ":partial-restarts") { partial_restarts_ = as_bool(); return; }
    if (key == ":theory-aware-branching") { theory_aware_branching_ = as_bool(); return; }
    if (key == ":core-preproc") { core_preproc_ = as_bool(); return; }
    if (key == ":ite-flattening") { ite_flattening_ = as_bool(); return; }
    if (key == ":symmetry-breaking") { symmetry_breaking_ = as_bool(); return; }
    if (key == ":la-transitive-prop") { la_transitive_prop_ = as_bool(); return; }
    if (key == ":la-diophantine") { la_diophantine_ = as_bool(); return; }
    if (key == ":diff-logic-fast") { diff_logic_fast_ = as_bool(); return; }
    if (key == ":quant-rl-order") { quant_rl_order_ = as_bool(); return; }
    if (key == ":quant-enum-inst") { quant_enum_inst_ = as_bool(); return; }
    if (key == ":pp-elim-bvudiv") { pp_elim_bvudiv_ = as_bool(); return; }
    if (key == ":ef-solver") {
        std::string l = to_lower_copy(as_str());
        if (l != "auto" && l != "on" && l != "off") {
            throw SMTLIBException("Invalid ef-solver mode: " + l);
        }
        ef_solver_ = l;
        return;
    }
    if (key == ":ef-gen-mode") {
        std::string l = to_lower_copy(as_str());
        if (l != "auto" && l != "subst" && l != "proj" && l != "proj-wide") {
            throw SMTLIBException("Invalid ef-gen-mode: " + l);
        }
        ef_gen_mode_ = l;
        return;
    }
    if (key == ":qsat-solver") {
        std::string l = to_lower_copy(as_str());
        if (l != "auto" && l != "on" && l != "off") {
            throw SMTLIBException("Invalid qsat-solver mode: " + l);
        }
        qsat_solver_ = l;
        return;
    }
    if (key == ":mcsat") {
        std::string l = to_lower_copy(as_str());
        if (l != "auto" && l != "on" && l != "off") {
            throw SMTLIBException("Invalid mcsat mode: " + l + " (expected auto, on, or off)");
        }
        mcsat_mode_ = l;
        return;
    }
    if (key == ":mcsat-na-mgcd") { mcsat_na_mgcd_ = as_bool(); return; }
    if (key == ":mcsat-na-nlsat") { mcsat_na_nlsat_ = as_bool(); return; }
    if (key == ":mcsat-na-bound") { mcsat_na_bound_ = as_bool(); return; }
    if (key == ":mcsat-na-bound-min") {
        const int64_t v = as_i64();
        if (v < -1 || v > INT32_MAX) {
            throw SMTLIBException("Invalid mcsat-na-bound-min: " + std::to_string(v));
        }
        mcsat_na_bound_min_ = v;
        return;
    }
    if (key == ":mcsat-na-bound-max") {
        const int64_t v = as_i64();
        if (v < -1 || v > INT32_MAX) {
            throw SMTLIBException("Invalid mcsat-na-bound-max: " + std::to_string(v));
        }
        mcsat_na_bound_max_ = v;
        return;
    }
    if (key == ":mcsat-l2o") { mcsat_l2o_ = as_bool(); return; }
    if (key == ":mcsat-partial-restart") { mcsat_partial_restart_ = as_bool(); return; }
    if (key == ":opt.priority") {
        std::string l = to_lower_copy(as_str());
        if (l != "lex" && l != "box" && l != "pareto") {
            throw SMTLIBException("Invalid opt.priority: " + l + " (expected lex, box, or pareto)");
        }
        opt_priority_ = l;
        return;
    }
    if (key == ":opt.maxsat_engine") {
        std::string l = to_lower_copy(as_str());
        if (l != "maxres" && l != "rc2" && l != "linear" &&
            l != "maxresw" && l != "pd-maxres" && l != "maxres-bin" && l != "rc2bin") {
            throw SMTLIBException("Invalid opt.maxsat_engine: " + l +
                                  " (expected maxres, rc2, linear, maxresw, pd-maxres, maxres-bin, or rc2bin)");
        }
        opt_maxsat_engine_ = l;
        return;
    }
    if (key == ":opt.optsmt_engine") {
        std::string l = to_lower_copy(as_str());
        if (l != "basic" && l != "symba") {
            throw SMTLIBException("Invalid opt.optsmt_engine: " + l + " (expected basic or symba)");
        }
        opt_optsmt_engine_ = l;
        return;
    }
    if (key == ":opt.optsmt_bisect_rounds") { opt_bisect_rounds_ = as_i64(); return; }
    if (key == ":opt.bv_box_threads") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid opt.bv_box_threads: must be non-negative");
        opt_bv_box_threads_ = v;
        return;
    }
    if (key == ":opt.bv_box_chunk_bits") {
        const int64_t v = as_i64();
        if (v < 1) throw SMTLIBException("Invalid opt.bv_box_chunk_bits: must be >= 1");
        opt_bv_box_chunk_bits_ = v;
        return;
    }
    if (key == ":opt.elim_quantifiers") { opt_elim_quantifiers_ = as_bool(); return; }
    if (key == ":opt.maxlex_enable") { opt_maxlex_enable_ = as_bool(); return; }
    if (key == ":opt.enable_core_rotate") { opt_enable_core_rotate_ = as_bool(); return; }
    if (key == ":opt.maxres_lp_relaxation") { opt_maxres_lp_relaxation_ = as_bool(); return; }
    if (key == ":opt.maxres_lp_relaxation_rlimit") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid opt.maxres_lp_relaxation_rlimit: must be non-negative");
        opt_maxres_lp_relaxation_rlimit_ = v;
        return;
    }
    if (key == ":opt.elim_01") { opt_elim_01_ = as_bool(); return; }
    if (key == ":opt.pareto_cone_step") { opt_pareto_cone_step_ = as_bool(); return; }
    if (key == ":opt.enable_sat") { opt_enable_sat_ = as_bool(); return; }
    if (key == ":opt.enable_lns") { opt_enable_lns_ = as_bool(); return; }
    if (key == ":opt.lns_conflicts") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid opt.lns_conflicts: must be non-negative");
        opt_lns_conflicts_ = v;
        return;
    }
    if (key == ":opt.enable_sls") { opt_enable_sls_ = as_bool(); return; }
    if (key == ":opt.optsmt_lex_after_unbounded") { opt_lex_after_unbounded_ = as_bool(); return; }
    if (key == ":opt.dump_models") { opt_dump_models_ = as_bool(); return; }
    if (key == ":opt.dump_benchmarks") { opt_dump_benchmarks_ = as_bool(); return; }
    if (key == ":opt.solution_prefix") { opt_solution_prefix_ = as_str(); return; }
    if (key == ":opt.incremental") { opt_incremental_ = as_bool(); return; }
    if (key == ":chc.engine") {
        std::string l = to_lower_copy(as_str());
        if (l == "bit_ic3") l = "bit-ic3";
        if (l != "auto" && l != "cegar" && l != "symex" && l != "spacer" &&
            l != "portfolio" && l != "kind" && l != "tpa" &&
            l != "bit-ic3" && l != "quic3" && l != "ice") {
            throw SMTLIBException("Invalid chc.engine: " + l +
                                  " (expected auto, portfolio, cegar, spacer, symex, kind, tpa, bit-ic3, quic3, or ice)");
        }
        chc_engine_ = l;
        return;
    }
    if (key == ":chc.preprocess") { chc_preprocess_ = as_bool(); return; }
    if (key == ":chc.template-interp") { chc_template_interp_ = as_bool(); return; }
    if (key == ":chc.accel") { chc_accel_ = as_bool(); return; }
    if (key == ":chc.bv-encoding") {
        std::string l = to_lower_copy(as_str());
        if (l != "auto" && l != "int" && l != "native") {
            throw SMTLIBException("Invalid chc.bv-encoding: " + l +
                                  " (expected auto, int, or native)");
        }
        chc_bv_encoding_ = l;
        return;
    }
    if (key == ":chc.verify-solution") { chc_verify_solution_ = as_bool(); return; }
    if (key == ":chc.max-iterations") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid chc.max-iterations: must be non-negative");
        chc_max_iterations_ = v;
        return;
    }
    if (key == ":chc.symex-max-depth") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid chc.symex-max-depth: must be non-negative");
        chc_symex_max_depth_ = v;
        return;
    }
    if (key == ":chc.symex-timeout-ms") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid chc.symex-timeout-ms: must be non-negative");
        chc_symex_timeout_ms_ = v;
        return;
    }
    if (key == ":chc.array-split") { chc_array_split_ = as_bool(); return; }
    if (key == ":chc.adt-expand") { chc_adt_expand_ = as_bool(); return; }
    if (key == ":chc.global-guidance") { chc_global_guidance_ = as_bool(); return; }
    if (key == ":chc.bit-ic3") { chc_bit_ic3_ = as_bool(); return; }
    if (key == ":chc.quic3") { chc_quic3_ = as_bool(); return; }
    if (key == ":chc.tpa") { chc_tpa_ = as_bool(); return; }
    if (key == ":chc.kind") { chc_kind_ = as_bool(); return; }
    if (key == ":chc.ice") { chc_ice_ = as_bool(); return; }
    if (key == ":chc.share-hints") { chc_share_hints_ = as_bool(); return; }
    if (key == ":chc.portfolio-max-rounds") {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid chc.portfolio-max-rounds: must be non-negative");
        chc_portfolio_max_rounds_ = v;
        return;
    }
    if (key == smtlib::STRINGS_EXP) { strings_exp_ = as_bool(); return; }
    if (key == smtlib::STRINGS_PARIKH) { strings_parikh_ = as_bool(); return; }
    if (key == smtlib::STRINGS_PERIODIC) { strings_periodic_ = as_bool(); return; }
    if (key == smtlib::STRINGS_LEN_ABS) { strings_len_abs_ = as_bool(); return; }
    if (key == smtlib::STRINGS_SPLIT_LIMIT) {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid strings-split-limit: must be non-negative");
        strings_split_limit_ = v;
        return;
    }
    if (key == smtlib::STRINGS_FMF) { strings_fmf_ = as_bool(); return; }
    if (key == smtlib::STRINGS_SAT_BMC) { strings_sat_bmc_ = as_bool(); return; }
    if (key == smtlib::SYGUS_ADD_CONST_GRAMMAR) { sygus_add_const_grammar_ = as_bool(); return; }
    if (key == smtlib::SYGUS_MIN_GRAMMAR) { sygus_min_grammar_ = as_bool(); return; }
    if (key == smtlib::SYGUS_REWRITER) {
        std::string l = to_lower_copy(as_str());
        if (l == "extended") sygus_rewriter_ = SygusRewriterMode::EXTENDED;
        else if (l == "basic") sygus_rewriter_ = SygusRewriterMode::BASIC;
        else if (l == "none") sygus_rewriter_ = SygusRewriterMode::NONE;
        else throw SMTLIBException("Invalid :sygus-rewriter mode: " + l +
                                   " (expected extended, basic, or none)");
        return;
    }
    if (key == smtlib::SYGUS_REPAIR_CONST) { sygus_repair_const_ = as_bool(); return; }
    if (key == smtlib::SYGUS_STREAM) { sygus_stream_ = as_bool(); return; }
    if (key == smtlib::SYGUS_MAX_SIZE) {
        const int64_t v = as_i64();
        if (v < 0) throw SMTLIBException("Invalid :sygus-max-size: must be non-negative");
        sygus_max_size_ = v;
        return;
    }
    if (key == smtlib::SYGUS_PBE) { sygus_pbe_ = as_bool(); return; }
    if (key == smtlib::SYGUS_UNIF) { sygus_unif_ = as_bool(); return; }
    if (key == smtlib::SYGUS_SI) { sygus_si_ = as_bool(); return; }
    if (key == smtlib::SYGUS_INV_CHC) { sygus_inv_chc_ = as_bool(); return; }
    if (key == smtlib::SYGUS_GRAMMAR_USE_DISJ) { sygus_grammar_use_disj_ = as_bool(); return; }
    if (key == smtlib::SYGUS_FILTER_SOL) {
        std::string l = to_lower_copy(as_str());
        if (l == "none") sygus_filter_sol_ = SygusFilterSolMode::NONE;
        else if (l == "strong") sygus_filter_sol_ = SygusFilterSolMode::STRONG;
        else if (l == "weak") sygus_filter_sol_ = SygusFilterSolMode::WEAK;
        else throw SMTLIBException("Invalid :sygus-filter-sol mode: " + l +
                                   " (expected none, strong, or weak)");
        return;
    }
    if (key == smtlib::OPT_SYGUS_ENUM) {
        std::string l = to_lower_copy(as_str());
        if (l == "auto") sygus_enum_ = SygusEnumMode::AUTO;
        else if (l == "fast") sygus_enum_ = SygusEnumMode::FAST;
        else if (l == "smart") sygus_enum_ = SygusEnumMode::SMART;
        else throw SMTLIBException("Invalid :sygus-enum mode: " + l +
                                   " (expected auto, fast, or smart)");
        return;
    }
    if (key == smtlib::CHECK_SYNTH_SOL) { check_synth_sol_ = as_bool(); return; }
    if (key == smtlib::PRODUCE_ABDUCTS) { produce_abducts_ = as_bool(); return; }
    if (key == smtlib::CHECK_ABDUCTS) { check_abducts_ = as_bool(); return; }
    if (key == smtlib::SYGUS_INST) {
        std::string l = to_lower_copy(as_str());
        if (l == "off") sygus_inst_ = SygusInstSetting::OFF;
        else if (l == "auto") sygus_inst_ = SygusInstSetting::AUTO;
        else if (l == "on") sygus_inst_ = SygusInstSetting::ON;
        else if (l == "only") sygus_inst_ = SygusInstSetting::ONLY;
        else throw SMTLIBException("Invalid :sygus-inst setting: " + l +
                                   " (expected off, auto, on, or only)");
        return;
    }
    if (key == smtlib::SYGUS_INST_MODE) {
        std::string l = to_lower_copy(as_str());
        if (l == "priority-inst") sygus_inst_mode_ = SygusInstMode::PRIORITY_INST;
        else if (l == "priority-eval") sygus_inst_mode_ = SygusInstMode::PRIORITY_EVAL;
        else if (l == "interleave") sygus_inst_mode_ = SygusInstMode::INTERLEAVE;
        else throw SMTLIBException("Invalid :sygus-inst-mode: " + l +
                                   " (expected priority-inst, priority-eval, or interleave)");
        return;
    }
    if (key == smtlib::SYGUS_INST_SCOPE) {
        std::string l = to_lower_copy(as_str());
        if (l == "in") sygus_inst_scope_ = SygusInstScope::IN;
        else if (l == "out") sygus_inst_scope_ = SygusInstScope::OUT;
        else if (l == "both") sygus_inst_scope_ = SygusInstScope::BOTH;
        else throw SMTLIBException("Invalid :sygus-inst-scope: " + l +
                                   " (expected in, out, or both)");
        return;
    }
    if (key == smtlib::SYGUS_INST_TERM_SEL) {
        std::string l = to_lower_copy(as_str());
        if (l == "min") sygus_inst_term_sel_ = SygusInstTermSel::MIN;
        else if (l == "max") sygus_inst_term_sel_ = SygusInstTermSel::MAX;
        else if (l == "both") sygus_inst_term_sel_ = SygusInstTermSel::BOTH;
        else throw SMTLIBException("Invalid :sygus-inst-term-sel: " + l +
                                   " (expected min, max, or both)");
        return;
    }
    if (key == smtlib::SYGUS_INFERENCE) {
        std::string l = to_lower_copy(as_str());
        if (l == "off") sygus_inference_ = SygusInferenceMode::OFF;
        else if (l == "try") sygus_inference_ = SygusInferenceMode::TRY;
        else if (l == "on") sygus_inference_ = SygusInferenceMode::ON;
        else throw SMTLIBException("Invalid :sygus-inference mode: " + l +
                                   " (expected off, try, or on)");
        return;
    }
    auto parse_side_mode = [&](std::string_view opt_name) -> SideEngineMode {
        std::string l = to_lower_copy(as_str());
        if (l == "off" || l == "false") return SideEngineMode::OFF;
        if (l == "try" || l == "on" || l == "true") return SideEngineMode::TRY;
        if (l == "only") return SideEngineMode::ONLY;
        throw SMTLIBException("Invalid " + std::string(opt_name) + " mode: " + l +
                              " (expected off, try, or only)");
    };
    if (key == smtlib::INDUCT_MODE) { induct_mode_ = parse_side_mode(key); return; }
    if (key == smtlib::FMB_MODE) { fmb_mode_ = parse_side_mode(key); return; }
    if (key == smtlib::FO_SUP_MODE) { fo_sup_mode_ = parse_side_mode(key); return; }
    if (key == smtlib::FO_SINE) { fo_sine_ = as_bool(); return; }

    throw UnsupportedOperationException("Unknown option " + std::string(key));
}

OptionValue OptionMap::get(std::string_view key) const {
    if (key == smtlib::PRINT_SUCCESS) return print_success_;
    if (key == smtlib::PRINT_TERMS_CSE) return print_terms_cse_;
    if (key == smtlib::CONTINUE_ON_ERROR) return continue_on_error_;
    if (key == smtlib::REGULAR_OUTPUT_CHANNEL) return regular_out_;
    if (key == smtlib::DIAGNOSTIC_OUTPUT_CHANNEL) return diag_out_;
    if (key == smtlib::VERBOSITY) return static_cast<int64_t>(verbosity_);
    if (key == smtlib::TIMEOUT) return timeout_ms_;
    if (key == smtlib::REPRODUCIBLE_RESOURCE_LIMIT) return resource_limit_;
    if (key == smtlib::RANDOM_SEED) return random_seed_;
    if (key == smtlib::PRODUCE_ASSERTIONS || key == smtlib::INTERACTIVE_MODE) return produce_assertions_;
    if (key == smtlib::PRODUCE_MODELS) return produce_models_;
    if (key == smtlib::MODELS_PARTIAL) return models_partial_;
    if (key == smtlib::MODEL_CORES) return model_cores_;
    if (key == smtlib::TIMEOUT_CORE_TIMEOUT) return timeout_core_timeout_ms_;
    if (key == smtlib::PRINT_CORES_FULL) return print_cores_full_;
    if (key == smtlib::MODEL_CHECK_MODE) return model_check_mode_;
    if (key == smtlib::PRODUCE_ASSIGNMENTS) return produce_assignments_;
    if (key == smtlib::PRODUCE_PROOFS) return produce_proofs_;
    if (key == smtlib::PROOF_CHECK_MODE) return proof_check_mode_;
    if (key == smtlib::PRODUCE_INTERPOLANTS) return produce_interpolants_;
    if (key == smtlib::INTERPOLANT_CHECK_MODE) return interpolant_check_mode_;
    if (key == smtlib::SIMPLIFY_INTERPOLANTS) return simplify_interpolants_;
    if (key == smtlib::PRODUCE_UNSAT_CORES) return produce_unsat_cores_;
    if (key == smtlib::UNSAT_CORE_CHECK_MODE) return unsat_core_check_mode_;
    if (key == smtlib::CORE_MINIMIZE) return core_minimize_;
    if (key == smtlib::PRODUCE_UNSAT_ASSUMPTIONS) return produce_unsat_assumptions_;
    if (key == smtlib::UNSAT_ASSUMPTIONS_CHECK_MODE) return unsat_assumptions_check_mode_;
    if (key == smtlib::EPR) return epr_mode_;
    if (key == smtlib::UNKNOWN_TERM_DAWGS) return unknown_term_dawgs_;
    if (key == smtlib::PROPAGATE_UNKNOWN_TERMS) return propagate_unknown_terms_;
    if (key == smtlib::PROPAGATE_UNKNOWN_AUX) return propagate_unknown_aux_;
    if (key == smtlib::OFFSET_EQUALITIES) return offset_equalities_;
    if (key == smtlib::STRICT_LOGIC_CHECK) return strict_logic_check_;
    if (key == smtlib::SIMPLIFY_REPEATEDLY) return simplify_repeatedly_;
    if (key == smtlib::GLOBAL_DECLARATIONS) return global_declarations_;
    if (key == smtlib::CHECK_TYPE) {
        return std::string(check_type_ == CheckType::FULL ? "FULL" : (check_type_ == CheckType::PROPAGATION ? "PROPAGATION" : "QUICK"));
    }
    if (key == smtlib::SIMPLIFY_CHECK_TYPE) {
        return std::string(simplify_check_type_ == CheckType::FULL ? "FULL" : (simplify_check_type_ == CheckType::PROPAGATION ? "PROPAGATION" : "QUICK"));
    }
    if (key == smtlib::PROOF_LEVEL) {
        switch (proof_level_) {
            case ProofMode::NONE: return std::string("NONE");
            case ProofMode::CLAUSES: return std::string("CLAUSES");
            case ProofMode::FULL: return std::string("FULL");
            case ProofMode::LOWLEVEL: return std::string("LOWLEVEL");
        }
    }
    if (key == smtlib::PROOF_TRANSFORMATION) {
        switch (proof_trans_) {
            case AvailableTransformations::NONE: return std::string("NONE");
            case AvailableTransformations::LU: return std::string("LU");
            case AvailableTransformations::RPI: return std::string("RPI");
            case AvailableTransformations::RPI_LU: return std::string("RPI_LU");
            case AvailableTransformations::LU_RPI: return std::string("LU_RPI");
            case AvailableTransformations::RPILU: return std::string("RPILU");
            case AvailableTransformations::LURPI: return std::string("LURPI");
        }
    }
    if (key == smtlib::INSTANTIATION_METHOD) {
        switch (inst_method_) {
            case InstantiationMethod::AUF_CONFLICT: return std::string("AUF_CONFLICT");
            case InstantiationMethod::E_MATCHING_CONFLICT: return std::string("E_MATCHING_CONFLICT");
            case InstantiationMethod::E_MATCHING_EAGER: return std::string("E_MATCHING_EAGER");
            case InstantiationMethod::E_MATCHING_LAZY: return std::string("E_MATCHING_LAZY");
        }
    }
    if (key == ":sat-solver") return sat_solver_;
    if (key == ":sat-profile") return sat_profile_;
    if (key == ":proof-format") return proof_format_;
    if (key == ":partial-restarts") return partial_restarts_;
    if (key == ":theory-aware-branching") return theory_aware_branching_;
    if (key == ":core-preproc") return core_preproc_;
    if (key == ":ite-flattening") return ite_flattening_;
    if (key == ":symmetry-breaking") return symmetry_breaking_;
    if (key == ":la-transitive-prop") return la_transitive_prop_;
    if (key == ":la-diophantine") return la_diophantine_;
    if (key == ":diff-logic-fast") return diff_logic_fast_;
    if (key == ":quant-rl-order") return quant_rl_order_;
    if (key == ":quant-enum-inst") return quant_enum_inst_;
    if (key == ":pp-elim-bvudiv") return pp_elim_bvudiv_;
    if (key == ":ef-solver") return ef_solver_;
    if (key == ":ef-gen-mode") return ef_gen_mode_;
    if (key == ":qsat-solver") return qsat_solver_;
    if (key == ":mcsat") return mcsat_mode_;
    if (key == ":mcsat-na-mgcd") return mcsat_na_mgcd_;
    if (key == ":mcsat-na-nlsat") return mcsat_na_nlsat_;
    if (key == ":mcsat-na-bound") return mcsat_na_bound_;
    if (key == ":mcsat-na-bound-min") return mcsat_na_bound_min_;
    if (key == ":mcsat-na-bound-max") return mcsat_na_bound_max_;
    if (key == ":mcsat-l2o") return mcsat_l2o_;
    if (key == ":mcsat-partial-restart") return mcsat_partial_restart_;
    if (key == ":opt.priority") return opt_priority_;
    if (key == ":opt.maxsat_engine") return opt_maxsat_engine_;
    if (key == ":opt.optsmt_engine") return opt_optsmt_engine_;
    if (key == ":opt.optsmt_bisect_rounds") return opt_bisect_rounds_;
    if (key == ":opt.bv_box_threads") return opt_bv_box_threads_;
    if (key == ":opt.bv_box_chunk_bits") return opt_bv_box_chunk_bits_;
    if (key == ":opt.elim_quantifiers") return opt_elim_quantifiers_;
    if (key == ":opt.maxlex_enable") return opt_maxlex_enable_;
    if (key == ":opt.enable_core_rotate") return opt_enable_core_rotate_;
    if (key == ":opt.maxres_lp_relaxation") return opt_maxres_lp_relaxation_;
    if (key == ":opt.maxres_lp_relaxation_rlimit") return opt_maxres_lp_relaxation_rlimit_;
    if (key == ":opt.elim_01") return opt_elim_01_;
    if (key == ":opt.pareto_cone_step") return opt_pareto_cone_step_;
    if (key == ":opt.enable_sat") return opt_enable_sat_;
    if (key == ":opt.enable_lns") return opt_enable_lns_;
    if (key == ":opt.lns_conflicts") return opt_lns_conflicts_;
    if (key == ":opt.enable_sls") return opt_enable_sls_;
    if (key == ":opt.optsmt_lex_after_unbounded") return opt_lex_after_unbounded_;
    if (key == ":opt.dump_models") return opt_dump_models_;
    if (key == ":opt.dump_benchmarks") return opt_dump_benchmarks_;
    if (key == ":opt.solution_prefix") return opt_solution_prefix_;
    if (key == ":opt.incremental") return opt_incremental_;
    if (key == ":chc.engine") return chc_engine_;
    if (key == ":chc.preprocess") return chc_preprocess_;
    if (key == ":chc.template-interp") return chc_template_interp_;
    if (key == ":chc.accel") return chc_accel_;
    if (key == ":chc.bv-encoding") return chc_bv_encoding_;
    if (key == ":chc.verify-solution") return chc_verify_solution_;
    if (key == ":chc.max-iterations") return chc_max_iterations_;
    if (key == ":chc.symex-max-depth") return chc_symex_max_depth_;
    if (key == ":chc.symex-timeout-ms") return chc_symex_timeout_ms_;
    if (key == ":chc.array-split") return chc_array_split_;
    if (key == ":chc.adt-expand") return chc_adt_expand_;
    if (key == ":chc.global-guidance") return chc_global_guidance_;
    if (key == ":chc.bit-ic3") return chc_bit_ic3_;
    if (key == ":chc.quic3") return chc_quic3_;
    if (key == ":chc.tpa") return chc_tpa_;
    if (key == ":chc.kind") return chc_kind_;
    if (key == ":chc.ice") return chc_ice_;
    if (key == ":chc.share-hints") return chc_share_hints_;
    if (key == ":chc.portfolio-max-rounds") return chc_portfolio_max_rounds_;
    if (key == smtlib::STRINGS_EXP) return strings_exp_;
    if (key == smtlib::STRINGS_PARIKH) return strings_parikh_;
    if (key == smtlib::STRINGS_PERIODIC) return strings_periodic_;
    if (key == smtlib::STRINGS_LEN_ABS) return strings_len_abs_;
    if (key == smtlib::STRINGS_SPLIT_LIMIT) return strings_split_limit_;
    if (key == smtlib::STRINGS_FMF) return strings_fmf_;
    if (key == smtlib::STRINGS_SAT_BMC) return strings_sat_bmc_;
    if (key == smtlib::SYGUS_ADD_CONST_GRAMMAR) return sygus_add_const_grammar_;
    if (key == smtlib::SYGUS_MIN_GRAMMAR) return sygus_min_grammar_;
    if (key == smtlib::SYGUS_REWRITER) {
        switch (sygus_rewriter_) {
            case SygusRewriterMode::NONE: return std::string("none");
            case SygusRewriterMode::BASIC: return std::string("basic");
            case SygusRewriterMode::EXTENDED: return std::string("extended");
        }
        return std::string("extended");
    }
    if (key == smtlib::SYGUS_REPAIR_CONST) return sygus_repair_const_;
    if (key == smtlib::SYGUS_STREAM) return sygus_stream_;
    if (key == smtlib::SYGUS_MAX_SIZE) return sygus_max_size_;
    if (key == smtlib::SYGUS_PBE) return sygus_pbe_;
    if (key == smtlib::SYGUS_UNIF) return sygus_unif_;
    if (key == smtlib::SYGUS_SI) return sygus_si_;
    if (key == smtlib::SYGUS_INV_CHC) return sygus_inv_chc_;
    if (key == smtlib::SYGUS_GRAMMAR_USE_DISJ) return sygus_grammar_use_disj_;
    if (key == smtlib::SYGUS_FILTER_SOL) {
        switch (sygus_filter_sol_) {
            case SygusFilterSolMode::NONE: return std::string("none");
            case SygusFilterSolMode::STRONG: return std::string("strong");
            case SygusFilterSolMode::WEAK: return std::string("weak");
        }
        return std::string("none");
    }
    if (key == smtlib::OPT_SYGUS_ENUM) {
        switch (sygus_enum_) {
            case SygusEnumMode::AUTO: return std::string("auto");
            case SygusEnumMode::FAST: return std::string("fast");
            case SygusEnumMode::SMART: return std::string("smart");
        }
        return std::string("auto");
    }
    if (key == smtlib::CHECK_SYNTH_SOL) return check_synth_sol_;
    if (key == smtlib::PRODUCE_ABDUCTS) return produce_abducts_;
    if (key == smtlib::CHECK_ABDUCTS) return check_abducts_;
    if (key == smtlib::SYGUS_INST) {
        switch (sygus_inst_) {
            case SygusInstSetting::OFF: return std::string("off");
            case SygusInstSetting::AUTO: return std::string("auto");
            case SygusInstSetting::ON: return std::string("on");
            case SygusInstSetting::ONLY: return std::string("only");
        }
        return std::string("auto");
    }
    if (key == smtlib::SYGUS_INST_MODE) {
        switch (sygus_inst_mode_) {
            case SygusInstMode::PRIORITY_INST: return std::string("priority-inst");
            case SygusInstMode::PRIORITY_EVAL: return std::string("priority-eval");
            case SygusInstMode::INTERLEAVE: return std::string("interleave");
        }
        return std::string("priority-inst");
    }
    if (key == smtlib::SYGUS_INST_SCOPE) {
        switch (sygus_inst_scope_) {
            case SygusInstScope::IN: return std::string("in");
            case SygusInstScope::OUT: return std::string("out");
            case SygusInstScope::BOTH: return std::string("both");
        }
        return std::string("in");
    }
    if (key == smtlib::SYGUS_INST_TERM_SEL) {
        switch (sygus_inst_term_sel_) {
            case SygusInstTermSel::MIN: return std::string("min");
            case SygusInstTermSel::MAX: return std::string("max");
            case SygusInstTermSel::BOTH: return std::string("both");
        }
        return std::string("min");
    }
    if (key == smtlib::SYGUS_INFERENCE) {
        switch (sygus_inference_) {
            case SygusInferenceMode::OFF: return std::string("off");
            case SygusInferenceMode::TRY: return std::string("try");
            case SygusInferenceMode::ON: return std::string("on");
        }
        return std::string("off");
    }
    auto side_mode_str = [](SideEngineMode m) -> std::string {
        switch (m) {
            case SideEngineMode::OFF: return "off";
            case SideEngineMode::TRY: return "try";
            case SideEngineMode::ONLY: return "only";
        }
        return "off";
    };
    if (key == smtlib::INDUCT_MODE) return side_mode_str(induct_mode_);
    if (key == smtlib::FMB_MODE) return side_mode_str(fmb_mode_);
    if (key == smtlib::FO_SUP_MODE) return side_mode_str(fo_sup_mode_);
    if (key == smtlib::FO_SINE) return fo_sine_;
    throw UnsupportedOperationException("Unknown option " + std::string(key));
}

} // namespace helix
