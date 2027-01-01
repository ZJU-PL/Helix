#include "option/option_registry.hpp"
#include "logic/smtlib_constants.hpp"
#include "option/option_map.hpp"

#include <algorithm>
#include <cctype>
#include <iomanip>
#include <sstream>
#include <unordered_map>

namespace helix {

namespace {

std::string normalize_token(std::string_view raw) {
    if (!raw.empty() && raw.front() == ':') raw.remove_prefix(1);
    std::string out;
    out.reserve(raw.size());
    for (char c : raw) {
        if (c == '-') out.push_back('_');
        else out.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(c))));
    }
    return out;
}

std::string format_option_value(const OptionValue& v) {
    if (std::holds_alternative<bool>(v)) return std::get<bool>(v) ? "true" : "false";
    if (std::holds_alternative<int64_t>(v)) return std::to_string(std::get<int64_t>(v));
    if (std::holds_alternative<double>(v)) {
        std::ostringstream os;
        os << std::get<double>(v);
        return os.str();
    }
    return std::get<std::string>(v);
}

const std::vector<OptionModuleInfo>& module_table() {
    static const std::vector<OptionModuleInfo> kModules = {
        {"core",    "Core CDCL(T), congruence closure, and preprocessing"},
        {"arith",   "Linear, difference, and Diophantine arithmetic"},
        {"sat",     "External SAT backends for bit-vector solving"},
        {"proof",   "Proof production, format, and transformation"},
        {"quant",   "Quantifier instantiation and EPR"},
        {"ef",      "Exists-Forall (EFSMT) and QSAT engines"},
        {"mcsat",   "Nonlinear arithmetic via LibPoly MCSAT"},
        {"strings", "Strings and regular language theory solver"},
        {"opt",     "Optimization Modulo Theories (MaxSMT and OMT)"},
        {"chc",     "Constrained Horn Clause (CHC / Horn) solver"},
        {"sygus",   "SyGuS synthesis, abduction, and SyGuS-based instantiation"},
        {"fo",      "Standalone quantified side engines (induction, FMB, superposition)"},
    };
    return kModules;
}

const std::vector<OptionDescriptor>& descriptor_table() {
    using K = OptionKind;
    static const std::vector<OptionDescriptor> kDescs = {
        // ---- Global options ----
        {"", "timeout", smtlib::TIMEOUT, K::Int, "0",
         "per check-sat wall-clock timeout in milliseconds (0 = no timeout)", {}},
        {"", "rlimit", smtlib::REPRODUCIBLE_RESOURCE_LIMIT, K::Int, "0",
         "reproducible resource limit per check-sat (0 = unlimited)", {"reproducible-resource-limit"}},
        {"", "random_seed", smtlib::RANDOM_SEED, K::Int, "11350294",
         "random seed for deterministic solver heuristics", {}},
        {"", "verbosity", smtlib::VERBOSITY, K::Int, "4",
         "log verbosity level (0=off, 1=fatal, 2=error, 3=warn, 4=info, 5=debug, 6=trace)", {}},
        {"", "print_success", smtlib::PRINT_SUCCESS, K::Bool, "false",
         "print 'success' after SMT-LIB2 commands", {}},
        {"", "print_terms_cse", smtlib::PRINT_TERMS_CSE, K::Bool, "true",
         "use let-sharing when printing large SMT-LIB2 terms", {}},
        {"", "continue_on_error", smtlib::CONTINUE_ON_ERROR, K::Bool, "true",
         "continue executing SMT-LIB2 script after an error", {}},
        {"", "regular_output_channel", smtlib::REGULAR_OUTPUT_CHANNEL, K::String, "stdout",
         "destination channel for regular solver output", {}},
        {"", "diagnostic_output_channel", smtlib::DIAGNOSTIC_OUTPUT_CHANNEL, K::String, "stderr",
         "destination channel for diagnostic and log output", {}},
        {"", "global_declarations", smtlib::GLOBAL_DECLARATIONS, K::Bool, "false",
         "keep declarations persistent across push/pop scopes", {}},
        {"", "produce_assertions", smtlib::PRODUCE_ASSERTIONS, K::Bool, "false",
         "enable get-assertions tracking", {"interactive-mode"}},
        {"", "produce_models", smtlib::PRODUCE_MODELS, K::Bool, "false",
         "enable model generation (get-model / get-value)", {"model"}},
        {"", "produce_assignments", smtlib::PRODUCE_ASSIGNMENTS, K::Bool, "false",
         "enable get-assignment for :named boolean terms", {}},
        {"", "produce_proofs", smtlib::PRODUCE_PROOFS, K::Bool, "false",
         "enable proof production (get-proof)", {"proof"}},
        {"", "produce_interpolants", smtlib::PRODUCE_INTERPOLANTS, K::Bool, "false",
         "enable Craig interpolant computation (get-interpolants)", {"interpolants"}},
        {"", "produce_unsat_cores", smtlib::PRODUCE_UNSAT_CORES, K::Bool, "false",
         "enable unsat core extraction (get-unsat-core)", {"unsat-core"}},
        {"", "core_minimize", smtlib::CORE_MINIMIZE, K::Bool, "false",
         "minimize extracted UNSAT cores to subset-minimal cores", {"core-minimize", "opt.core_minimize"}},
        {"", "produce_unsat_assumptions", smtlib::PRODUCE_UNSAT_ASSUMPTIONS, K::Bool, "false",
         "enable unsat assumption extraction (get-unsat-assumptions)", {"unsat-assumptions"}},
        {"", "models_partial", smtlib::MODELS_PARTIAL, K::Bool, "false",
         "omit unconstrained symbols from models", {}},
        {"", "model_cores", smtlib::MODEL_CORES, K::Enum, "none",
         "model core filtering mode: none, simple, or non-implied", {}},
        {"", "timeout_core_timeout", smtlib::TIMEOUT_CORE_TIMEOUT, K::Int, "1000",
         "per-subsolver timeout in ms for get-timeout-core", {}},
        {"", "print_cores_full", smtlib::PRINT_CORES_FULL, K::Bool, "false",
         "print full assertion terms instead of :named labels in timeout cores", {}},
        {"", "model_check_mode", smtlib::MODEL_CHECK_MODE, K::Bool, "false",
         "internally validate generated models against all assertions", {"model-validate"}},
        {"", "proof_check_mode", smtlib::PROOF_CHECK_MODE, K::Bool, "false",
         "internally verify generated proofs", {}},
        {"", "interpolant_check_mode", smtlib::INTERPOLANT_CHECK_MODE, K::Bool, "false",
         "internally validate generated interpolants", {}},
        {"", "unsat_core_check_mode", smtlib::UNSAT_CORE_CHECK_MODE, K::Bool, "false",
         "internally validate extracted unsat cores", {}},
        {"", "unsat_assumptions_check_mode", smtlib::UNSAT_ASSUMPTIONS_CHECK_MODE, K::Bool, "false",
         "internally validate extracted unsat assumptions", {}},
        {"", "simplify_interpolants", smtlib::SIMPLIFY_INTERPOLANTS, K::Bool, "false",
         "simplify computed Craig interpolants", {}},
        {"", "simplify_repeatedly", smtlib::SIMPLIFY_REPEATEDLY, K::Bool, "true",
         "iterate formula simplification until fixpoint", {}},
        {"", "strict_logic_check", smtlib::STRICT_LOGIC_CHECK, K::Bool, "true",
         "reject sorts and symbols outside the declared set-logic", {}},
        {"", "check_type", smtlib::CHECK_TYPE, K::Enum, "FULL",
         "theory check strength during solving: FULL, PROPAGATION, or QUICK", {}},
        {"", "simplify_check_type", smtlib::SIMPLIFY_CHECK_TYPE, K::Enum, "QUICK",
         "theory check strength during simplify: FULL, PROPAGATION, or QUICK", {}},

        // ---- core ----
        {"core", "preproc", ":core-preproc", K::Bool, "true",
         "enable level-0 core preprocessing", {"core-preproc"}},
        {"core", "minimize", smtlib::CORE_MINIMIZE, K::Bool, "false",
         "minimize extracted unsat cores", {}},
        {"core", "partial_restarts", ":partial-restarts", K::Bool, "true",
         "enable partial trail restarts in CDCL(T)", {"partial-restarts"}},
        {"core", "theory_aware_branching", ":theory-aware-branching", K::Bool, "false",
         "bias CDCL branching decisions using theory hints", {"theory-aware-branching"}},
        {"core", "ite_flattening", ":ite-flattening", K::Bool, "true",
         "flatten nested ite terms during preprocessing", {"ite-flattening"}},
        {"core", "symmetry_breaking", ":symmetry-breaking", K::Bool, "true",
         "emit symmetry-breaking clauses for uninterpreted sorts", {"symmetry-breaking"}},
        {"core", "offset_equalities", smtlib::OFFSET_EQUALITIES, K::Bool, "true",
         "track affine offset equalities in congruence closure", {"offset-equalities"}},
        {"core", "elim_bvudiv", ":pp-elim-bvudiv", K::Bool, "false",
         "eliminate bvudiv during BV preprocessing", {"pp-elim-bvudiv"}},

        // ---- arith ----
        {"arith", "transitive_prop", ":la-transitive-prop", K::Bool, "false",
         "enable transitive bound propagation in linear arithmetic", {"la-transitive-prop"}},
        {"arith", "diophantine", ":la-diophantine", K::Bool, "true",
         "enable Diophantine / GCD reasoning in integer arithmetic", {"la-diophantine"}},
        {"arith", "diff_logic_fast", ":diff-logic-fast", K::Bool, "true",
         "use dedicated difference-logic fast path (QF_IDL / QF_RDL)", {"diff-logic-fast"}},

        // ---- sat ----
        {"sat", "solver", ":sat-solver", K::Enum, "auto",
         "external SAT backend for BV: auto, cadical, kissat, or cms", {"sat-solver"}},
        {"sat", "profile", ":sat-profile", K::Enum, "default",
         "tuning profile for external SAT backend: default, sat, or unsat", {"sat-profile"}},

        // ---- proof ----
        {"proof", "format", ":proof-format", K::Enum, "resolute",
         "proof output format: resolute, alethe, or lrat", {"proof-format"}},
        {"proof", "level", smtlib::PROOF_LEVEL, K::Enum, "NONE",
         "override proof detail level: NONE, CLAUSES, FULL, or LOWLEVEL", {"proof-level"}},
        {"proof", "transformation", smtlib::PROOF_TRANSFORMATION, K::Enum, "NONE",
         "proof simplification pipeline: NONE, LU, RPI, RPI_LU, LU_RPI, RPILU, or LURPI",
         {"proof-transformation"}},

        // ---- quant ----
        {"quant", "instantiation_method", smtlib::INSTANTIATION_METHOD, K::Enum, "E_MATCHING_CONFLICT",
         "quantifier instantiation mode: AUF_CONFLICT, E_MATCHING_CONFLICT, E_MATCHING_EAGER, or E_MATCHING_LAZY",
         {"instantiation-method"}},
        {"quant", "epr", smtlib::EPR, K::Bool, "false",
         "enable Effectively Propositional (EPR) mode", {"epr"}},
        {"quant", "unknown_term_dawgs", smtlib::UNKNOWN_TERM_DAWGS, K::Bool, "true",
         "store unknown trigger matches in hash-consed DAWGs", {"unknown-term-dawgs"}},
        {"quant", "propagate_unknown_terms", smtlib::PROPAGATE_UNKNOWN_TERMS, K::Bool, "false",
         "propagate unknown terms during E-matching", {"propagate-unknown-terms"}},
        {"quant", "propagate_unknown_aux", smtlib::PROPAGATE_UNKNOWN_AUX, K::Bool, "false",
         "propagate auxiliary unknown terms during E-matching", {"propagate-unknown-aux"}},
        {"quant", "rl_order", ":quant-rl-order", K::Bool, "false",
         "use RL-based quantifier ordering heuristic", {"quant-rl-order"}},
        {"quant", "enum_inst", ":quant-enum-inst", K::Bool, "false",
         "enable enumerative quantifier instantiation fallback", {"quant-enum-inst"}},

        // ---- ef ----
        {"ef", "solver", ":ef-solver", K::Enum, "auto",
         "Exists-Forall CEGAR solver mode: auto, on, or off", {"ef-solver"}},
        {"ef", "gen_mode", ":ef-gen-mode", K::Enum, "auto",
         "EF model-based projection generalization mode: auto, subst, proj, or proj-wide",
         {"ef-gen-mode"}},
        {"ef", "qsat_solver", ":qsat-solver", K::Enum, "off",
         "quantified linear arithmetic QSAT solver: auto, on, or off", {"qsat-solver"}},

        // ---- mcsat ----
        {"mcsat", "mode", ":mcsat", K::Enum, "auto",
         "LibPoly MCSAT nonlinear arithmetic engine: auto, on, or off", {"mcsat"}},
        {"mcsat", "na_mgcd", ":mcsat-na-mgcd", K::Bool, "false",
         "use multivariate GCD projection in CAD", {"mcsat-na-mgcd"}},
        {"mcsat", "na_nlsat", ":mcsat-na-nlsat", K::Bool, "false",
         "enable NLSAT-style conflict learning heuristics", {"mcsat-na-nlsat"}},
        {"mcsat", "na_bound", ":mcsat-na-bound", K::Bool, "false",
         "enable value bound search in nonlinear arithmetic", {"mcsat-na-bound"}},
        {"mcsat", "na_bound_min", ":mcsat-na-bound-min", K::Int, "-1",
         "minimum bound parameter for MCSAT bound search (-1 = disabled)", {"mcsat-na-bound-min"}},
        {"mcsat", "na_bound_max", ":mcsat-na-bound-max", K::Int, "-1",
         "maximum bound parameter for MCSAT bound search (-1 = disabled)", {"mcsat-na-bound-max"}},
        {"mcsat", "l2o", ":mcsat-l2o", K::Bool, "false",
         "enable learning-to-order variable ordering in MCSAT", {"mcsat-l2o"}},
        {"mcsat", "partial_restart", ":mcsat-partial-restart", K::Bool, "true",
         "enable partial trail restarts in MCSAT", {"mcsat-partial-restart"}},

        // ---- strings ----
        {"strings", "exp", smtlib::STRINGS_EXP, K::Bool, "true",
         "enable extended string operator reductions", {"strings-exp"}},
        {"strings", "parikh", smtlib::STRINGS_PARIKH, K::Bool, "true",
         "enable Parikh-image length/count refutation", {"strings-parikh"}},
        {"strings", "periodic", smtlib::STRINGS_PERIODIC, K::Bool, "true",
         "enable periodic word-equation rewriting", {"strings-periodic"}},
        {"strings", "len_abs", smtlib::STRINGS_LEN_ABS, K::Bool, "true",
         "enable regular-expression length abstraction", {"strings-len-abs"}},
        {"strings", "split_limit", smtlib::STRINGS_SPLIT_LIMIT, K::Int, "5000",
         "maximum branching split budget for string solver (>= 0)", {"strings-split-limit"}},
        {"strings", "fmf", smtlib::STRINGS_FMF, K::Bool, "false",
         "enable length-bounded finite model finding for strings", {"strings-fmf"}},
        {"strings", "sat_bmc", smtlib::STRINGS_SAT_BMC, K::Bool, "false",
         "enable CaDiCaL bounded SAT solver for word equations", {"strings-sat-bmc"}},

        // ---- opt ----
        {"opt", "priority", ":opt.priority", K::Enum, "lex",
         "multi-objective priority: lex, box, or pareto", {}},
        {"opt", "maxsat_engine", ":opt.maxsat_engine", K::Enum, "maxres",
         "MaxSAT/MaxSMT engine: maxres, rc2, linear, maxresw, pd-maxres, maxres-bin, or rc2bin", {}},
        {"opt", "optsmt_engine", ":opt.optsmt_engine", K::Enum, "basic",
         "arithmetic OMT engine: basic or symba", {}},
        {"opt", "optsmt_bisect_rounds", ":opt.optsmt_bisect_rounds", K::Int, "64",
         "max bisection rounds for non-linear Real objectives", {}},
        {"opt", "bv_box_engine", ":opt.bv_box_engine", K::Enum, "basic",
         "QF_BV boxed optimization engine: basic or bit_level", {}},
        {"opt", "bv_box_threads", ":opt.bv_box_threads", K::Int, "1",
         "worker threads for opt.bv_box_engine=bit_level (1=single-threaded, 0=auto, >=2=parallel)", {}},
        {"opt", "bv_box_chunk_bits", ":opt.bv_box_chunk_bits", K::Int, "1",
         "SAT bit-decision steps per objective checkout in opt.bv_box_engine=bit_level (>= 1)", {}},
        {"opt", "elim_quantifiers", ":opt.elim_quantifiers", K::Bool, "true",
         "eliminate LRA quantifiers on hard constraints before optimizing", {}},
        {"opt", "maxlex_enable", ":opt.maxlex_enable", K::Bool, "true",
         "use lexicographic weight decomposition for super-increasing MaxSMT weights", {}},
        {"opt", "enable_core_rotate", ":opt.enable_core_rotate", K::Bool, "true",
         "enable core rotation / model tightening in core-guided MaxSMT", {}},
        {"opt", "maxres_lp_relaxation", ":opt.maxres_lp_relaxation", K::Bool, "true",
         "compute LP relaxation lower bound in core-guided MaxSMT", {}},
        {"opt", "maxres_lp_relaxation_rlimit", ":opt.maxres_lp_relaxation_rlimit", K::Int, "1000000",
         "resource limit for LP relaxation (>= 0)", {}},
        {"opt", "elim_01", ":opt.elim_01", K::Bool, "true",
         "eliminate 0-1 integer variables and fold constant/complementary softs", {}},
        {"opt", "pareto_cone_step", ":opt.pareto_cone_step", K::Bool, "true",
         "use dominating-cone stepping during continuous Real Pareto enumeration", {}},
        {"opt", "enable_sat", ":opt.enable_sat", K::Bool, "true",
         "route pure propositional/PB MaxSAT to external SAT backends", {}},
        {"opt", "enable_lns", ":opt.enable_lns", K::Bool, "false",
         "enable Large Neighborhood Search upper-bound improvement in MaxSMT", {}},
        {"opt", "lns_conflicts", ":opt.lns_conflicts", K::Int, "1000",
         "per-iteration conflict budget for LNS (>= 0)", {}},
        {"opt", "enable_sls", ":opt.enable_sls", K::Bool, "false",
         "enable stochastic local search seeding for pure propositional MaxSAT", {}},
        {"opt", "optsmt_lex_after_unbounded", ":opt.optsmt_lex_after_unbounded", K::Bool, "true",
         "compute limit of later lex objectives after an unbounded objective", {}},
        {"opt", "dump_models", ":opt.dump_models", K::Bool, "false",
         "dump improving models to stdout during optimization", {}},
        {"opt", "dump_benchmarks", ":opt.dump_benchmarks", K::Bool, "false",
         "dump optimization benchmarks as SMT-LIB2 files on check", {}},
        {"opt", "solution_prefix", ":opt.solution_prefix", K::String, "",
         "filename prefix for dumping improving model files (empty = disabled)", {}},
        {"opt", "incremental", ":opt.incremental", K::Bool, "false",
         "disable destructive preprocessing/hardening for incremental callbacks (push/pop worker reuse is always active)", {}},
        {"opt", "validate", ":opt.validate", K::Bool, "false",
         "validate models, objective bounds, box witnesses, and Pareto non-domination after optimize()", {}},

        // ---- chc ----
        {"chc", "engine", ":chc.engine", K::Enum, "auto",
         "CHC engine: auto, portfolio, cegar, spacer, symex, kind, tpa, bit-ic3, quic3, ice, or symabs", {}},
        {"chc", "preprocess", ":chc.preprocess", K::Bool, "true",
         "enable CHC preprocessing (slicing, inlining, redundant arg elimination)", {}},
        {"chc", "template_interp", ":chc.template-interp", K::Bool, "true",
         "enable template-based interpolation in CEGAR", {}},
        {"chc", "accel", ":chc.accel", K::Bool, "true",
         "enable loop acceleration in CHC engines", {}},
        {"chc", "bv_encoding", ":chc.bv-encoding", K::Enum, "auto",
         "BV encoding for CHC: auto, int, or native", {}},
        {"chc", "verify_solution", ":chc.verify-solution", K::Bool, "true",
         "independently verify synthesized CHC invariants", {}},
        {"chc", "max_iterations", ":chc.max-iterations", K::Int, "0",
         "maximum solver iterations for CHC engines (0 = uncapped)", {}},
        {"chc", "symex_max_depth", ":chc.symex-max-depth", K::Int, "0",
         "maximum unrolling depth for CHC symbolic execution (0 = uncapped)", {}},
        {"chc", "symex_timeout_ms", ":chc.symex-timeout-ms", K::Int, "500",
         "symbolic execution time budget in milliseconds (>= 0)", {}},
        {"chc", "array_split", ":chc.array-split", K::Bool, "true",
         "enable array cell splitting in CHC preprocessing", {}},
        {"chc", "adt_expand", ":chc.adt-expand", K::Bool, "true",
         "enable algebraic datatype expansion in CHC", {}},
        {"chc", "global_guidance", ":chc.global-guidance", K::Bool, "true",
         "enable global guidance in Spacer", {}},
        {"chc", "bit_ic3", ":chc.bit-ic3", K::Bool, "true",
         "enable bit-level IC3 engine in CHC portfolio", {}},
        {"chc", "quic3", ":chc.quic3", K::Bool, "true",
         "enable quantified IC3 (QuIC3) engine in CHC portfolio", {}},
        {"chc", "tpa", ":chc.tpa", K::Bool, "true",
         "enable Transition Power Abstraction (TPA) engine in CHC portfolio", {}},
        {"chc", "kind", ":chc.kind", K::Bool, "true",
         "enable k-induction engine in CHC portfolio", {}},
        {"chc", "ice", ":chc.ice", K::Bool, "true",
         "enable ICE-learning engine in CHC portfolio", {}},
        {"chc", "ice_sfa", ":chc.ice-sfa", K::Bool, "true",
         "enable symbolic finite automaton learning inside CHC(Strings) ICE-DT", {}},
        {"chc", "ice_sfa_joint", ":chc.ice-sfa-joint", K::Bool, "true",
         "enable joint multi-predicate minimal-K SFA synthesis for CHC(Strings)", {}},
        {"chc", "str_exact_teacher", ":chc.str-exact-teacher", K::Bool, "true",
         "enable exact SFT/concat/rewrite automata teacher for CHC(Strings)", {}},
        {"chc", "ice_sfa_max_states_per_rel", ":chc.ice-sfa-max-states-per-rel", K::Int, "6",
         "max DFA states per relation in CHC(Strings) SFA-ICE (>= 1)", {}},
        {"chc", "ice_sfa_max_total_states", ":chc.ice-sfa-max-total-states", K::Int, "12",
         "max total DFA states across joint CHC(Strings) SFA-ICE synthesis (>= 1)", {}},
        {"chc", "ice_sfa_max_minterms", ":chc.ice-sfa-max-minterms", K::Int, "16",
         "max adaptive alphabet minterms in CHC(Strings) SFA-ICE (>= 2)", {}},
        {"chc", "symabs", ":chc.symabs", K::Bool, "false",
         "enable symbolic abstraction (symabs) engine in CHC portfolio", {}},
        {"chc", "symabs_domain", ":chc.symabs-domain", K::Enum, "auto",
         "symbolic abstraction domain: auto, interval, zone, octagon, or poly", {}},
        {"chc", "symabs_lbe", ":chc.symabs-lbe", K::Bool, "true",
         "enable cutpoint large-block encoding in symabs", {}},
        {"chc", "symabs_widening_delay", ":chc.symabs-widening-delay", K::Int, "2",
         "join iterations before widening in symabs (>= 0)", {}},
        {"chc", "symabs_narrowing_iters", ":chc.symabs-narrowing-iters", K::Int, "4",
         "descending narrowing passes in symabs (>= 0)", {}},
        {"chc", "symabs_max_oct_cluster", ":chc.symabs-max-oct-cluster", K::Int, "8",
         "max numeric variables per Zone/Octagon cluster in symabs (>= 1)", {}},
        {"chc", "symabs_partition_bits", ":chc.symabs-partition-bits", K::Int, "3",
         "max state-partitioning bits (Bool params + demand-driven guards) in symabs (0..6, 0 = off)", {}},
        {"chc", "share_hints", ":chc.share-hints", K::Bool, "true",
         "allow hint sharing across CHC portfolio engines", {}},
        {"chc", "portfolio_max_rounds", ":chc.portfolio-max-rounds", K::Int, "6",
         "maximum outer scheduling rounds in CHC portfolio (>= 0)", {}},

        // ---- sygus ----
        {"sygus", "add_const_grammar", smtlib::SYGUS_ADD_CONST_GRAMMAR, K::Bool, "true",
         "automatically add problem constants to SyGuS grammars", {"sygus-add-const-grammar"}},
        {"sygus", "min_grammar", smtlib::SYGUS_MIN_GRAMMAR, K::Bool, "true",
         "minimize redundant rules in SyGuS grammars", {"sygus-min-grammar"}},
        {"sygus", "rewriter", smtlib::SYGUS_REWRITER, K::Enum, "extended",
         "SyGuS candidate equivalence rewriter: extended, basic, or none", {"sygus-rewriter"}},
        {"sygus", "repair_const", smtlib::SYGUS_REPAIR_CONST, K::Bool, "true",
         "enable constant repair for SyGuS candidate expressions", {"sygus-repair-const"}},
        {"sygus", "stream", smtlib::SYGUS_STREAM, K::Bool, "false",
         "stream multiple SyGuS solutions", {"sygus-stream"}},
        {"sygus", "max_size", smtlib::SYGUS_MAX_SIZE, K::Int, "0",
         "maximum AST size for SyGuS enumeration (0 = unlimited)", {"sygus-max-size"}},
        {"sygus", "pbe", smtlib::SYGUS_PBE, K::Bool, "true",
         "enable Programming-By-Examples (decision-tree) fast path", {"sygus-pbe"}},
        {"sygus", "unif", smtlib::SYGUS_UNIF, K::Bool, "true",
         "enable unification-based divide-and-conquer SyGuS", {"sygus-unif"}},
        {"sygus", "si", smtlib::SYGUS_SI, K::Bool, "true",
         "enable single-invocation SyGuS solver", {"sygus-si"}},
        {"sygus", "inv_chc", smtlib::SYGUS_INV_CHC, K::Bool, "true",
         "delegate invariant synthesis problems to CHC solver", {"sygus-inv-chc"}},
        {"sygus", "grammar_use_disj", smtlib::SYGUS_GRAMMAR_USE_DISJ, K::Bool, "true",
         "allow disjunctive splitting in SyGuS grammars", {"sygus-grammar-use-disj"}},
        {"sygus", "filter_sol", smtlib::SYGUS_FILTER_SOL, K::Enum, "none",
         "solution filtering mode in SyGuS streaming: none, strong, or weak", {"sygus-filter-sol"}},
        {"sygus", "enum", smtlib::OPT_SYGUS_ENUM, K::Enum, "auto",
         "SyGuS AST enumerator mode: auto, fast, or smart", {"sygus-enum"}},
        {"sygus", "check_synth_sol", smtlib::CHECK_SYNTH_SOL, K::Bool, "false",
         "independently verify every synthesized SyGuS solution", {"check-synth-sol"}},
        {"sygus", "produce_abducts", smtlib::PRODUCE_ABDUCTS, K::Bool, "false",
         "enable abduction generation (get-abduct / get-abduct-next)", {"produce-abducts"}},
        {"sygus", "check_abducts", smtlib::CHECK_ABDUCTS, K::Bool, "false",
         "independently verify every produced abduct", {"check-abducts"}},
        {"sygus", "inst", smtlib::SYGUS_INST, K::Enum, "auto",
         "SyGuS-based quantifier instantiation: off, auto, on, or only", {"sygus-inst"}},
        {"sygus", "inst_mode", smtlib::SYGUS_INST_MODE, K::Enum, "priority-inst",
         "SyGuS instantiation mode: priority-inst, priority-eval, or interleave", {"sygus-inst-mode"}},
        {"sygus", "inst_scope", smtlib::SYGUS_INST_SCOPE, K::Enum, "in",
         "SyGuS instantiation scope: in, out, or both", {"sygus-inst-scope"}},
        {"sygus", "inst_term_sel", smtlib::SYGUS_INST_TERM_SEL, K::Enum, "min",
         "SyGuS instantiation term selection: min, max, or both", {"sygus-inst-term-sel"}},
        {"sygus", "inference", smtlib::SYGUS_INFERENCE, K::Enum, "off",
         "SyGuS function inference mode: off, try, or on", {"sygus-inference"}},

        // ---- fo ----
        {"fo", "induct", smtlib::INDUCT_MODE, K::Enum, "off",
         "standalone structural/integer induction engine: off, try, or only",
         {"induct-mode", "fo.induct_mode"}},
        {"fo", "fmb", smtlib::FMB_MODE, K::Enum, "off",
         "standalone Finite Model Builder engine: off, try, or only",
         {"fmb-mode", "fo.fmb_mode"}},
        {"fo", "sup", smtlib::FO_SUP_MODE, K::Enum, "off",
         "standalone Superposition + AVATAR engine: off, try, or only",
         {"fo-sup-mode", "fo.sup_mode"}},
        {"fo", "sine", smtlib::FO_SINE, K::Bool, "false",
         "enable SInE premise selection inside superposition", {"fo-sine"}},
    };
    return kDescs;
}

const std::unordered_map<std::string, size_t>& lookup_index() {
    static const std::unordered_map<std::string, size_t> kIndex = []() {
        std::unordered_map<std::string, size_t> m;
        const auto& descs = descriptor_table();
        m.reserve(descs.size() * 4);
        for (size_t i = 0; i < descs.size(); ++i) {
            const auto& d = descs[i];
            m.emplace(normalize_token(d.canonical_key), i);
            m.emplace(normalize_token(d.qualified_name()), i);
            for (std::string_view a : d.aliases) {
                m.emplace(normalize_token(a), i);
            }
        }
        return m;
    }();
    return kIndex;
}

void display_option_line(std::ostream& out,
                         const OptionDescriptor& d,
                         const OptionMap& opts,
                         bool qualified,
                         bool include_descr) {
    const std::string name = qualified ? d.qualified_name() : std::string(d.param_name);
    const std::string cur = format_option_value(opts.get(d.canonical_key));
    if (!include_descr) {
        out << "    " << name << " = " << cur << "\n";
    } else {
        out << "    " << name << " (" << OptionRegistry::kind_to_string(d.kind)
            << ") " << d.description << " (default: " << d.default_value << ")\n";
    }
}

} // namespace

std::string OptionDescriptor::qualified_name() const {
    if (module.empty()) return std::string(param_name);
    std::string out;
    out.reserve(module.size() + 1 + param_name.size());
    out.append(module);
    out.push_back('.');
    out.append(param_name);
    return out;
}

std::span<const OptionModuleInfo> OptionRegistry::modules() {
    return module_table();
}

std::span<const OptionDescriptor> OptionRegistry::descriptors() {
    return descriptor_table();
}

const OptionModuleInfo* OptionRegistry::find_module(std::string_view name) {
    std::string norm = normalize_token(name);
    for (const auto& m : module_table()) {
        if (m.name == norm) return &m;
    }
    return nullptr;
}

const OptionDescriptor* OptionRegistry::find(std::string_view name) {
    const auto& idx = lookup_index();
    auto it = idx.find(normalize_token(name));
    if (it == idx.end()) return nullptr;
    return &descriptor_table()[it->second];
}

std::string_view OptionRegistry::resolve_key(std::string_view name) {
    const OptionDescriptor* d = find(name);
    return d ? d->canonical_key : std::string_view{};
}

std::string_view OptionRegistry::kind_to_string(OptionKind kind) noexcept {
    switch (kind) {
        case OptionKind::Bool:   return "bool";
        case OptionKind::Int:    return "int";
        case OptionKind::Enum:   return "symbol";
        case OptionKind::String: return "string";
    }
    return "string";
}

std::string OptionRegistry::format_unknown_error(std::string_view raw_name) {
    std::string clean(raw_name);
    if (!clean.empty() && clean.front() == ':') clean.erase(0, 1);

    std::ostringstream os;
    size_t dot = clean.find('.');
    if (dot != std::string::npos) {
        std::string mod = clean.substr(0, dot);
        std::string param = clean.substr(dot + 1);
        const OptionModuleInfo* mi = find_module(mod);
        if (!mi) {
            os << "unknown parameter module '" << mod << "'\n";
            os << "Available modules:";
            for (const auto& m : module_table()) os << " " << m.name;
            os << "\nUse 'helix -pm' to list modules or 'helix -p' to list all parameters.";
            return os.str();
        }
        os << "unknown parameter '" << param << "' in module '" << mi->name << "'\n";
        os << "Legal parameters in module '" << mi->name << "' are:\n";
        for (const auto& d : descriptor_table()) {
            if (d.module == mi->name) {
                os << "  " << d.param_name << " (" << kind_to_string(d.kind)
                   << ", default: " << d.default_value << ")\n";
            }
        }
        return os.str();
    }
    os << "unknown parameter '" << clean << "'\n";
    os << "Use 'helix -p' to list all parameters or 'helix -pm' to list parameter modules.";
    return os.str();
}

void OptionRegistry::display_all(std::ostream& out, const OptionMap& opts, bool include_descr) {
    out << "Global parameters:\n";
    for (const auto& d : descriptor_table()) {
        if (d.module.empty()) {
            display_option_line(out, d, opts, /*qualified=*/false, include_descr);
        }
    }
    out << "\n";
    for (const auto& m : module_table()) {
        out << "[module] " << m.name;
        if (!m.description.empty()) out << ", description: " << m.description;
        out << "\n";
        for (const auto& d : descriptor_table()) {
            if (d.module == m.name) {
                display_option_line(out, d, opts, /*qualified=*/false, include_descr);
            }
        }
    }
}

void OptionRegistry::display_modules(std::ostream& out) {
    out << "Available parameter modules:\n";
    for (const auto& m : module_table()) {
        out << "  " << std::left << std::setw(10) << m.name << m.description << "\n";
    }
    out << std::right;
    out << "\nUse 'helix -pm:<module>' to display all parameters in a module.\n";
}

bool OptionRegistry::display_module(std::ostream& out,
                                    std::string_view module_name,
                                    const OptionMap& opts,
                                    bool markdown) {
    std::string norm = normalize_token(module_name);
    if (norm == "global") {
        if (markdown) {
            out << "| Parameter | Type | Default | Description |\n";
            out << "|---|---|---|---|\n";
            for (const auto& d : descriptor_table()) {
                if (d.module.empty()) {
                    out << "| `" << d.param_name << "` | " << kind_to_string(d.kind)
                        << " | `" << d.default_value << "` | " << d.description << " |\n";
                }
            }
        } else {
            out << "[module] global, description: Top-level solver and SMT-LIB2 parameters\n";
            for (const auto& d : descriptor_table()) {
                if (d.module.empty()) {
                    display_option_line(out, d, opts, /*qualified=*/false, /*include_descr=*/true);
                }
            }
        }
        return true;
    }

    const OptionModuleInfo* mi = find_module(norm);
    if (!mi) return false;

    if (markdown) {
        out << "## Module `" << mi->name << "`\n\n";
        out << mi->description << "\n\n";
        out << "| Parameter | SMT-LIB2 Key | Type | Default | Description |\n";
        out << "|---|---|---|---|---|\n";
        for (const auto& d : descriptor_table()) {
            if (d.module == mi->name) {
                out << "| `" << d.qualified_name() << "` | `" << d.canonical_key << "` | "
                    << kind_to_string(d.kind) << " | `" << d.default_value << "` | "
                    << d.description << " |\n";
            }
        }
    } else {
        out << "[module] " << mi->name << ", description: " << mi->description << "\n";
        for (const auto& d : descriptor_table()) {
            if (d.module == mi->name) {
                display_option_line(out, d, opts, /*qualified=*/false, /*include_descr=*/true);
            }
        }
    }
    return true;
}

bool OptionRegistry::display_parameter(std::ostream& out,
                                       std::string_view name,
                                       const OptionMap& opts) {
    if (const OptionModuleInfo* mi = find_module(name)) {
        return display_module(out, mi->name, opts, /*markdown=*/false);
    }
    const OptionDescriptor* d = find(name);
    if (!d) return false;
    out << d->qualified_name() << " (" << kind_to_string(d->kind) << ")\n";
    out << "  SMT-LIB2 key : " << d->canonical_key << "\n";
    if (!d->module.empty()) out << "  module       : " << d->module << "\n";
    out << "  default      : " << d->default_value << "\n";
    out << "  current      : " << format_option_value(opts.get(d->canonical_key)) << "\n";
    out << "  description  : " << d->description << "\n";
    if (!d->aliases.empty()) {
        out << "  aliases      :";
        for (std::string_view a : d->aliases) out << " " << a;
        out << "\n";
    }
    return true;
}

} // namespace helix
