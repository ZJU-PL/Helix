#pragma once

namespace helix::smtlib {

inline constexpr const char* BOOL = "Bool";
inline constexpr const char* NOT = "not";
inline constexpr const char* AND = "and";
inline constexpr const char* OR = "or";
inline constexpr const char* IMPLIES = "=>";
inline constexpr const char* EQUALS = "=";
inline constexpr const char* DISTINCT = "distinct";
inline constexpr const char* XOR = "xor";
inline constexpr const char* ITE = "ite";
inline constexpr const char* AT_LEAST = "at-least";
inline constexpr const char* AT_MOST = "at-most";
inline constexpr const char* PBLE = "pble";
inline constexpr const char* PBGE = "pbge";
inline constexpr const char* PBEQ = "pbeq";
inline constexpr const char* TRUE_SYM = "true";
inline constexpr const char* FALSE_SYM = "false";
inline constexpr const char* FUNC = "->";

// Arithmetic
inline constexpr const char* INT = "Int";
inline constexpr const char* REAL = "Real";
inline constexpr const char* PLUS = "+";
inline constexpr const char* MINUS = "-";
inline constexpr const char* MUL = "*";
inline constexpr const char* DIVIDE = "/";
inline constexpr const char* DIV = "div";
inline constexpr const char* MOD = "mod";
inline constexpr const char* DIVISIBLE = "divisible";
inline constexpr const char* ABS = "abs";
inline constexpr const char* GT = ">";
inline constexpr const char* GEQ = ">=";
inline constexpr const char* LT = "<";
inline constexpr const char* LEQ = "<=";
inline constexpr const char* TO_REAL = "to_real";
inline constexpr const char* TO_INT = "to_int";
inline constexpr const char* IS_INT = "is_int";

// Arrays
inline constexpr const char* ARRAY = "Array";
inline constexpr const char* STORE = "store";
inline constexpr const char* SELECT = "select";
inline constexpr const char* CONST_SYM = "const";
inline constexpr const char* ARRAYOF = ".arrayof";
inline constexpr const char* DIFF = "@diff";

// Datatypes
inline constexpr const char* IS = "is";

// Bitvector
inline constexpr const char* BITVEC = "BitVec";
inline constexpr const char* CONCAT = "concat";
inline constexpr const char* EXTRACT = "extract";
inline constexpr const char* BVNOT = "bvnot";
inline constexpr const char* BVAND = "bvand";
inline constexpr const char* BVOR = "bvor";
inline constexpr const char* BVNEG = "bvneg";
inline constexpr const char* BVADD = "bvadd";
inline constexpr const char* BVMUL = "bvmul";
inline constexpr const char* BVUDIV = "bvudiv";
inline constexpr const char* BVUREM = "bvurem";
inline constexpr const char* BVSHL = "bvshl";
inline constexpr const char* BVLSHR = "bvlshr";
inline constexpr const char* BVNAND = "bvnand";
inline constexpr const char* BVNOR = "bvnor";
inline constexpr const char* BVXOR = "bvxor";
inline constexpr const char* BVXNOR = "bvxnor";
inline constexpr const char* BVCOMP = "bvcomp";
inline constexpr const char* BVSUB = "bvsub";
inline constexpr const char* BVSDIV = "bvsdiv";
inline constexpr const char* BVSREM = "bvsrem";
inline constexpr const char* BVSMOD = "bvsmod";
inline constexpr const char* BVASHR = "bvashr";
inline constexpr const char* REPEAT = "repeat";
inline constexpr const char* ZERO_EXTEND = "zero_extend";
inline constexpr const char* SIGN_EXTEND = "sign_extend";
inline constexpr const char* ROTATE_LEFT = "rotate_left";
inline constexpr const char* ROTATE_RIGHT = "rotate_right";
inline constexpr const char* BVULT = "bvult";
inline constexpr const char* BVULE = "bvule";
inline constexpr const char* BVUGT = "bvugt";
inline constexpr const char* BVUGE = "bvuge";
inline constexpr const char* BVSLT = "bvslt";
inline constexpr const char* BVSLE = "bvsle";
inline constexpr const char* BVSGT = "bvsgt";
inline constexpr const char* BVSGE = "bvsge";
inline constexpr const char* UBV_TO_INT = "ubv_to_int";
inline constexpr const char* SBV_TO_INT = "sbv_to_int";
inline constexpr const char* INT_TO_BV = "int_to_bv";
inline constexpr const char* NAT2BV = "nat2bv";
inline constexpr const char* BV2NAT = "bv2nat";
inline constexpr const char* INTAND = "&";
inline constexpr const char* INTPOW2 = "pow2";
inline constexpr const char* INTLOG2 = "log2";
inline constexpr const char* BVNEGO = "bvnego";
inline constexpr const char* BVUADDO = "bvuaddo";
inline constexpr const char* BVSADDO = "bvsaddo";
inline constexpr const char* BVUMULO = "bvumulo";
inline constexpr const char* BVSMULO = "bvsmulo";
inline constexpr const char* BVUSUBO = "bvusubo";
inline constexpr const char* BVSSUBO = "bvssubo";
inline constexpr const char* BVSDIVO = "bvsdivo";

// Finite fields
inline constexpr const char* FINITE_FIELD = "FiniteField";
inline constexpr const char* FF_ADD = "ff.add";
inline constexpr const char* FF_MUL = "ff.mul";
inline constexpr const char* FF_NEG = "ff.neg";
inline constexpr const char* FF_SUB = "ff.sub";
inline constexpr const char* FF_BITSUM = "ff.bitsum";

// FloatingPoint (IEEE-754 / SMT-LIB 2.6)
inline constexpr const char* FLOATINGPOINT = "FloatingPoint";
inline constexpr const char* ROUNDINGMODE = "RoundingMode";
inline constexpr const char* FLOAT16 = "Float16";
inline constexpr const char* FLOAT32 = "Float32";
inline constexpr const char* FLOAT64 = "Float64";
inline constexpr const char* FLOAT128 = "Float128";
inline constexpr const char* RNE = "RNE";
inline constexpr const char* RNA = "RNA";
inline constexpr const char* RTP = "RTP";
inline constexpr const char* RTN = "RTN";
inline constexpr const char* RTZ = "RTZ";
inline constexpr const char* ROUND_NEAREST_TIES_TO_EVEN = "roundNearestTiesToEven";
inline constexpr const char* ROUND_NEAREST_TIES_TO_AWAY = "roundNearestTiesToAway";
inline constexpr const char* ROUND_TOWARD_POSITIVE = "roundTowardPositive";
inline constexpr const char* ROUND_TOWARD_NEGATIVE = "roundTowardNegative";
inline constexpr const char* ROUND_TOWARD_ZERO = "roundTowardZero";
inline constexpr const char* FP_POS_ZERO = "+zero";
inline constexpr const char* FP_NEG_ZERO = "-zero";
inline constexpr const char* FP_POS_INF = "+oo";
inline constexpr const char* FP_NEG_INF = "-oo";
inline constexpr const char* FP_LIT_NAN = "NaN";
inline constexpr const char* FP = "fp";
inline constexpr const char* FP_ABS = "fp.abs";
inline constexpr const char* FP_NEG = "fp.neg";
inline constexpr const char* FP_ADD = "fp.add";
inline constexpr const char* FP_SUB = "fp.sub";
inline constexpr const char* FP_MUL = "fp.mul";
inline constexpr const char* FP_DIV = "fp.div";
inline constexpr const char* FP_FMA = "fp.fma";
inline constexpr const char* FP_SQRT = "fp.sqrt";
inline constexpr const char* FP_REM = "fp.rem";
inline constexpr const char* FP_RTI = "fp.roundToIntegral";
inline constexpr const char* FP_MIN = "fp.min";
inline constexpr const char* FP_MAX = "fp.max";
inline constexpr const char* FP_LEQ = "fp.leq";
inline constexpr const char* FP_LT = "fp.lt";
inline constexpr const char* FP_GEQ = "fp.geq";
inline constexpr const char* FP_GT = "fp.gt";
inline constexpr const char* FP_EQ = "fp.eq";
inline constexpr const char* FP_IS_NORMAL = "fp.isNormal";
inline constexpr const char* FP_IS_SUBNORMAL = "fp.isSubnormal";
inline constexpr const char* FP_IS_ZERO = "fp.isZero";
inline constexpr const char* FP_IS_INFINITE = "fp.isInfinite";
inline constexpr const char* FP_IS_NAN = "fp.isNaN";
inline constexpr const char* FP_IS_NEGATIVE = "fp.isNegative";
inline constexpr const char* FP_IS_POSITIVE = "fp.isPositive";
inline constexpr const char* TO_FP = "to_fp";
inline constexpr const char* TO_FP_UNSIGNED = "to_fp_unsigned";
inline constexpr const char* FP_TO_UBV = "fp.to_ubv";
inline constexpr const char* FP_TO_SBV = "fp.to_sbv";
inline constexpr const char* FP_TO_REAL = "fp.to_real";

// Strings & Regular Languages (SMT-LIB 2.6)
inline constexpr const char* STRING = "String";
inline constexpr const char* REGLAN = "RegLan";
inline constexpr const char* STR_CONCAT = "str.++";
inline constexpr const char* STR_LEN = "str.len";
inline constexpr const char* STR_LT = "str.<";
inline constexpr const char* STR_LEQ = "str.<=";
inline constexpr const char* STR_AT = "str.at";
inline constexpr const char* STR_SUBSTR = "str.substr";
inline constexpr const char* STR_PREFIXOF = "str.prefixof";
inline constexpr const char* STR_SUFFIXOF = "str.suffixof";
inline constexpr const char* STR_CONTAINS = "str.contains";
inline constexpr const char* STR_INDEXOF = "str.indexof";
inline constexpr const char* STR_REPLACE = "str.replace";
inline constexpr const char* STR_REPLACE_ALL = "str.replace_all";
inline constexpr const char* STR_REPLACE_RE = "str.replace_re";
inline constexpr const char* STR_REPLACE_RE_ALL = "str.replace_re_all";
inline constexpr const char* STR_IS_DIGIT = "str.is_digit";
inline constexpr const char* STR_TO_CODE = "str.to_code";
inline constexpr const char* STR_FROM_CODE = "str.from_code";
inline constexpr const char* STR_TO_INT = "str.to_int";
inline constexpr const char* STR_FROM_INT = "str.from_int";
inline constexpr const char* STR_IN_RE = "str.in_re";
inline constexpr const char* STR_TO_RE = "str.to_re";

// Regular expression operators (SMT-LIB 2.6)
inline constexpr const char* RE_NONE = "re.none";
inline constexpr const char* RE_ALL = "re.all";
inline constexpr const char* RE_ALLCHAR = "re.allchar";
inline constexpr const char* RE_CONCAT = "re.++";
inline constexpr const char* RE_UNION = "re.union";
inline constexpr const char* RE_INTER = "re.inter";
inline constexpr const char* RE_DIFF = "re.diff";
inline constexpr const char* RE_STAR = "re.*";
inline constexpr const char* RE_PLUS = "re.+";
inline constexpr const char* RE_OPT = "re.opt";
inline constexpr const char* RE_COMP = "re.comp";
inline constexpr const char* RE_RANGE = "re.range";
inline constexpr const char* RE_POWER = "re.^";
inline constexpr const char* RE_LOOP = "re.loop";

// Legacy SMT-LIB string/regex aliases
inline constexpr const char* STR_IN_RE_LEGACY = "str.in.re";
inline constexpr const char* STR_TO_RE_LEGACY = "str.to.re";
inline constexpr const char* STR_TO_INT_LEGACY = "str.to.int";
inline constexpr const char* STR_FROM_INT_LEGACY = "int.to.str";
inline constexpr const char* RE_NOSTR_LEGACY = "re.nostr";

// Attributes
inline constexpr const char* NAMED = ":named";
inline constexpr const char* PATTERN = ":pattern";

// Command responses
inline constexpr const char* ERROR = "error";
inline constexpr const char* UNSUPPORTED = "unsupported";
inline constexpr const char* SUCCESS = "success";
inline constexpr const char* SAT = "sat";
inline constexpr const char* UNKNOWN = "unknown";
inline constexpr const char* UNSAT = "unsat";
inline constexpr const char* INFEASIBLE = "infeasible";

// Info keys
inline constexpr const char* SMT_LIB_VERSION = ":smt-lib-version";
inline constexpr const char* ERROR_BEHAVIOR = ":error-behavior";
inline constexpr const char* CONTINUED_EXECUTION = "continued-execution";
inline constexpr const char* IMMEDIATE_EXIT = "immediate-exit";
inline constexpr const char* NAME = ":name";
inline constexpr const char* VERSION = ":version";
inline constexpr const char* AUTHORS = ":authors";
inline constexpr const char* STATUS = ":status";
inline constexpr const char* ALL_STATISTICS = ":all-statistics";
inline constexpr const char* REASON_UNKNOWN = ":reason-unknown";
inline constexpr const char* ASSERTION_STACK_LEVELS = ":assertion-stack-levels";

// Option keys
inline constexpr const char* DIAGNOSTIC_OUTPUT_CHANNEL = ":diagnostic-output-channel";
inline constexpr const char* GLOBAL_DECLARATIONS = ":global-declarations";
inline constexpr const char* INTERACTIVE_MODE = ":interactive-mode";
inline constexpr const char* PRINT_SUCCESS = ":print-success";
inline constexpr const char* PRODUCE_ASSERTIONS = ":produce-assertions";
inline constexpr const char* PRODUCE_ASSIGNMENTS = ":produce-assignments";
inline constexpr const char* PRODUCE_MODELS = ":produce-models";
inline constexpr const char* PRODUCE_PROOFS = ":produce-proofs";
inline constexpr const char* PRODUCE_UNSAT_ASSUMPTIONS = ":produce-unsat-assumptions";
inline constexpr const char* PRODUCE_UNSAT_CORES = ":produce-unsat-cores";
inline constexpr const char* RANDOM_SEED = ":random-seed";
inline constexpr const char* REGULAR_OUTPUT_CHANNEL = ":regular-output-channel";
inline constexpr const char* REPRODUCIBLE_RESOURCE_LIMIT = ":reproducible-resource-limit";
inline constexpr const char* VERBOSITY = ":verbosity";
inline constexpr const char* STDOUT = "stdout";
inline constexpr const char* STDERR = "stderr";

// Special relations (Z3 extension)
inline constexpr const char* PARTIAL_ORDER = "partial-order";
inline constexpr const char* LINEAR_ORDER = "linear-order";
inline constexpr const char* PIECEWISE_LINEAR_ORDER = "piecewise-linear-order";
inline constexpr const char* TREE_ORDER = "tree-order";
inline constexpr const char* TRANSITIVE_CLOSURE = "transitive-closure";

// Solver-specific options
inline constexpr const char* PRINT_TERMS_CSE = ":print-terms-cse";
inline constexpr const char* CONTINUE_ON_ERROR = ":continue-on-error";
inline constexpr const char* TIMEOUT = ":timeout";
inline constexpr const char* PRODUCE_INTERPOLANTS = ":produce-interpolants";
inline constexpr const char* MODELS_PARTIAL = ":models-partial";
inline constexpr const char* MODEL_CORES = ":model-cores";
inline constexpr const char* TIMEOUT_CORE_TIMEOUT = ":timeout-core-timeout";
inline constexpr const char* PRINT_CORES_FULL = ":print-cores-full";
inline constexpr const char* PROOF_TRANSFORMATION = ":proof-transformation";
inline constexpr const char* MODEL_CHECK_MODE = ":model-check-mode";
inline constexpr const char* PROOF_CHECK_MODE = ":proof-check-mode";
inline constexpr const char* PROOF_LEVEL = ":proof-level";
inline constexpr const char* INTERPOLANT_CHECK_MODE = ":interpolant-check-mode";
inline constexpr const char* UNSAT_CORE_CHECK_MODE = ":unsat-core-check-mode";
inline constexpr const char* CORE_MINIMIZE = ":core.minimize";
inline constexpr const char* UNSAT_ASSUMPTIONS_CHECK_MODE = ":unsat-assumptions-check-mode";
inline constexpr const char* SIMPLIFY_INTERPOLANTS = ":simplify-interpolants";
inline constexpr const char* CHECK_TYPE = ":check-type";
inline constexpr const char* SIMPLIFY_CHECK_TYPE = ":simplify-check-type";
inline constexpr const char* EPR = ":epr";
inline constexpr const char* INSTANTIATION_METHOD = ":instantiation-method";
inline constexpr const char* UNKNOWN_TERM_DAWGS = ":unknown-term-dawgs";
inline constexpr const char* PROPAGATE_UNKNOWN_TERMS = ":propagate-unknown-terms";
inline constexpr const char* PROPAGATE_UNKNOWN_AUX = ":propagate-unknown-aux";
inline constexpr const char* SIMPLIFY_REPEATEDLY = ":simplify-repeatedly";
inline constexpr const char* OFFSET_EQUALITIES = ":offset-equalities";
inline constexpr const char* STRICT_LOGIC_CHECK = ":strict-logic-check";
inline constexpr const char* STRINGS_EXP = ":strings-exp";
inline constexpr const char* STRINGS_PARIKH = ":strings-parikh";
inline constexpr const char* STRINGS_PERIODIC = ":strings-periodic";
inline constexpr const char* STRINGS_LEN_ABS = ":strings-len-abs";
inline constexpr const char* STRINGS_SPLIT_LIMIT = ":strings-split-limit";
inline constexpr const char* STRINGS_FMF = ":strings-fmf";
inline constexpr const char* STRINGS_SAT_BMC = ":strings-sat-bmc";

// SyGuS, abduction, and SyGuS-based quantifier instantiation options
inline constexpr const char* SYGUS_ADD_CONST_GRAMMAR = ":sygus-add-const-grammar";
inline constexpr const char* SYGUS_MIN_GRAMMAR = ":sygus-min-grammar";
inline constexpr const char* SYGUS_REWRITER = ":sygus-rewriter";
inline constexpr const char* SYGUS_REPAIR_CONST = ":sygus-repair-const";
inline constexpr const char* SYGUS_STREAM = ":sygus-stream";
inline constexpr const char* SYGUS_MAX_SIZE = ":sygus-max-size";
inline constexpr const char* SYGUS_PBE = ":sygus-pbe";
inline constexpr const char* SYGUS_UNIF = ":sygus-unif";
inline constexpr const char* SYGUS_SI = ":sygus-si";
inline constexpr const char* SYGUS_INV_CHC = ":sygus-inv-chc";
inline constexpr const char* SYGUS_GRAMMAR_USE_DISJ = ":sygus-grammar-use-disj";
inline constexpr const char* SYGUS_FILTER_SOL = ":sygus-filter-sol";
inline constexpr const char* OPT_SYGUS_ENUM = ":sygus-enum";
inline constexpr const char* SYGUS_ENUM = OPT_SYGUS_ENUM;
inline constexpr const char* CHECK_SYNTH_SOL = ":check-synth-sol";
inline constexpr const char* PRODUCE_ABDUCTS = ":produce-abducts";
inline constexpr const char* CHECK_ABDUCTS = ":check-abducts";
inline constexpr const char* SYGUS_INST = ":sygus-inst";
inline constexpr const char* SYGUS_INST_MODE = ":sygus-inst-mode";
inline constexpr const char* SYGUS_INST_SCOPE = ":sygus-inst-scope";
inline constexpr const char* SYGUS_INST_TERM_SEL = ":sygus-inst-term-sel";
inline constexpr const char* SYGUS_INFERENCE = ":sygus-inference";

// Standalone quantified side-engine options (default OFF)
inline constexpr const char* INDUCT_MODE = ":induct-mode";
inline constexpr const char* FMB_MODE = ":fmb-mode";
inline constexpr const char* FO_SUP_MODE = ":fo-sup-mode";
inline constexpr const char* FO_SINE = ":fo-sine";

} // namespace helix::smtlib
