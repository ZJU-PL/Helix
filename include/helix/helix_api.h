#pragma once

/*
 * Helix C API
 *
 * Thread-Safety Contract (context-confined model, matching Z3):
 *   1. One context per thread: independent Helix_context instances and all
 *      handles derived from them (ASTs, sorts, func_decls, solvers, models,
 *      goals, tactics, probes, containers) may be used
 *      concurrently from different threads without external locking.
 *   2. No concurrent access to a shared context: calling API functions on the
 *      same Helix_context (or handles belonging to it) from multiple threads
 *      simultaneously is undefined behavior.
 *   3. Cross-context transfer: moving handles across contexts/threads requires
 *      explicit translation (Helix_translate, Helix_solver_translate,
 *      Helix_model_translate, etc.) while neither source nor destination
 *      context is being mutated concurrently. Mixing handles from different
 *      contexts directly is invalid.
 *   4. Allowed cross-thread exceptions:
 *        - Helix_interrupt(ctx) / Helix_solver_interrupt(ctx, s) may be called
 *          from another thread to cancel an in-progress check.
 *        - Global parameter/trace configuration (Helix_global_param_*,
 *          Helix_enable_trace / Helix_disable_trace) is internally synchronized.
 *        - When Helix_enable_concurrent_dec_ref(ctx) is enabled (for managed
 *          runtimes whose GC finalizers run on arbitrary threads), *_dec_ref
 *          calls may arrive from another thread and are deferred to the owning
 *          context thread.
 */

#include <stdbool.h>
#include <stdint.h>
#include "helix_macros.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Opaque Handle Types (matching Z3's opaque pointer model)
 * ========================================================================= */

HELIX_DEFINE_TYPE(Helix_config);
HELIX_DEFINE_TYPE(Helix_context);
HELIX_DEFINE_TYPE(Helix_symbol);
HELIX_DEFINE_TYPE(Helix_sort);
HELIX_DEFINE_TYPE(Helix_func_decl);
HELIX_DEFINE_TYPE(Helix_ast);
HELIX_DEFINE_TYPE(Helix_app);
HELIX_DEFINE_TYPE(Helix_pattern);
HELIX_DEFINE_TYPE(Helix_constructor);
HELIX_DEFINE_TYPE(Helix_constructor_list);
HELIX_DEFINE_TYPE(Helix_params);
HELIX_DEFINE_TYPE(Helix_solver);
HELIX_DEFINE_TYPE(Helix_model);
HELIX_DEFINE_TYPE(Helix_func_interp);
HELIX_DEFINE_TYPE(Helix_func_entry);
HELIX_DEFINE_TYPE(Helix_stats);
HELIX_DEFINE_TYPE(Helix_ast_vector);
HELIX_DEFINE_TYPE(Helix_ast_map);
HELIX_DEFINE_TYPE(Helix_parser_context);
HELIX_DEFINE_TYPE(Helix_param_descrs);
HELIX_DEFINE_TYPE(Helix_goal);
HELIX_DEFINE_TYPE(Helix_tactic);
HELIX_DEFINE_TYPE(Helix_probe);
HELIX_DEFINE_TYPE(Helix_apply_result);
HELIX_DEFINE_TYPE(Helix_optimize);
HELIX_DEFINE_TYPE(Helix_fixedpoint);
HELIX_DEFINE_TYPE(Helix_sygus);
HELIX_DEFINE_TYPE(Helix_sygus_grammar);

typedef const char* Helix_string;
typedef const char* Helix_char_ptr;

/* =========================================================================
 * Core Enumerations (values match Z3 conventions)
 * ========================================================================= */

typedef enum {
    HELIX_L_FALSE = -1,
    HELIX_L_UNDEF =  0,
    HELIX_L_TRUE  =  1
} Helix_lbool;

typedef enum {
    HELIX_SYNTH_UNKNOWN     = 0,
    HELIX_SYNTH_SOLUTION    = 1,
    HELIX_SYNTH_NO_SOLUTION = 2
} Helix_synth_status;

typedef enum {
    HELIX_BLOCK_MODELS_LITERALS = 0,
    HELIX_BLOCK_MODELS_VALUES   = 1
} Helix_block_models_mode;

typedef enum {
    HELIX_MODEL_CORES_NONE        = 0,
    HELIX_MODEL_CORES_SIMPLE      = 1,
    HELIX_MODEL_CORES_NON_IMPLIED = 2
} Helix_model_cores_mode;

typedef enum {
    HELIX_INT_SYMBOL,
    HELIX_STRING_SYMBOL
} Helix_symbol_kind;

typedef enum {
    HELIX_PARAMETER_INT,
    HELIX_PARAMETER_DOUBLE,
    HELIX_PARAMETER_RATIONAL,
    HELIX_PARAMETER_SYMBOL,
    HELIX_PARAMETER_SORT,
    HELIX_PARAMETER_AST,
    HELIX_PARAMETER_FUNC_DECL
} Helix_parameter_kind;

typedef enum {
    HELIX_UNINTERPRETED_SORT,
    HELIX_BOOL_SORT,
    HELIX_INT_SORT,
    HELIX_REAL_SORT,
    HELIX_BV_SORT,
    HELIX_ARRAY_SORT,
    HELIX_DATATYPE_SORT,
    HELIX_FINITE_FIELD_SORT,
    HELIX_FLOATING_POINT_SORT,
    HELIX_ROUNDING_MODE_SORT,
    HELIX_TYPE_VAR,
    HELIX_UNKNOWN_SORT = 1000
} Helix_sort_kind;

typedef enum {
    HELIX_NUMERAL_AST,
    HELIX_APP_AST,
    HELIX_VAR_AST,
    HELIX_QUANTIFIER_AST,
    HELIX_SORT_AST,
    HELIX_FUNC_DECL_AST,
    HELIX_LET_AST,
    HELIX_ANNOTATED_AST,
    HELIX_UNKNOWN_AST = 1000
} Helix_ast_kind;

typedef enum {
    /* Basic / Boolean */
    HELIX_OP_TRUE = 0x100,
    HELIX_OP_FALSE,
    HELIX_OP_EQ,
    HELIX_OP_DISTINCT,
    HELIX_OP_ITE,
    HELIX_OP_AND,
    HELIX_OP_OR,
    HELIX_OP_IFF,
    HELIX_OP_XOR,
    HELIX_OP_NOT,
    HELIX_OP_IMPLIES,

    /* Arithmetic */
    HELIX_OP_ANUM = 0x200,
    HELIX_OP_LE,
    HELIX_OP_GE,
    HELIX_OP_LT,
    HELIX_OP_GT,
    HELIX_OP_ADD,
    HELIX_OP_SUB,
    HELIX_OP_UMINUS,
    HELIX_OP_MUL,
    HELIX_OP_DIV,
    HELIX_OP_IDIV,
    HELIX_OP_MOD,
    HELIX_OP_ABS,
    HELIX_OP_DIVISIBLE,
    HELIX_OP_TO_REAL,
    HELIX_OP_TO_INT,
    HELIX_OP_IS_INT,

    /* Arrays */
    HELIX_OP_STORE = 0x300,
    HELIX_OP_SELECT,
    HELIX_OP_CONST_ARRAY,
    HELIX_OP_ARRAY_EXT,

    /* Bit-vectors */
    HELIX_OP_BNUM = 0x400,
    HELIX_OP_BNEG,
    HELIX_OP_BADD,
    HELIX_OP_BSUB,
    HELIX_OP_BMUL,
    HELIX_OP_BSDIV,
    HELIX_OP_BUDIV,
    HELIX_OP_BSREM,
    HELIX_OP_BUREM,
    HELIX_OP_BSMOD,
    HELIX_OP_ULEQ,
    HELIX_OP_SLEQ,
    HELIX_OP_UGEQ,
    HELIX_OP_SGEQ,
    HELIX_OP_ULT,
    HELIX_OP_SLT,
    HELIX_OP_UGT,
    HELIX_OP_SGT,
    HELIX_OP_BAND,
    HELIX_OP_BOR,
    HELIX_OP_BNOT,
    HELIX_OP_BXOR,
    HELIX_OP_BNAND,
    HELIX_OP_BNOR,
    HELIX_OP_BXNOR,
    HELIX_OP_CONCAT,
    HELIX_OP_SIGN_EXT,
    HELIX_OP_ZERO_EXT,
    HELIX_OP_EXTRACT,
    HELIX_OP_REPEAT,
    HELIX_OP_BSHL,
    HELIX_OP_BLSHR,
    HELIX_OP_BASHR,
    HELIX_OP_ROTATE_LEFT,
    HELIX_OP_ROTATE_RIGHT,
    HELIX_OP_BCOMP,
    HELIX_OP_BV2INT,
    HELIX_OP_SBV2INT,
    HELIX_OP_INT2BV,
    HELIX_OP_BNEGO,
    HELIX_OP_BUADDO,
    HELIX_OP_BSADDO,
    HELIX_OP_BUSUBO,
    HELIX_OP_BSSUBO,
    HELIX_OP_BUMULO,
    HELIX_OP_BSMULO,
    HELIX_OP_BSDIVO,

    /* Datatypes */
    HELIX_OP_DT_CONSTRUCTOR = 0x500,
    HELIX_OP_DT_RECOGNISER,
    HELIX_OP_DT_ACCESSOR,

    /* Floating-point arithmetic (IEEE-754) */
    HELIX_OP_FPA_RM_NEAREST_TIES_TO_EVEN = 0x600,
    HELIX_OP_FPA_RM_NEAREST_TIES_TO_AWAY,
    HELIX_OP_FPA_RM_TOWARD_POSITIVE,
    HELIX_OP_FPA_RM_TOWARD_NEGATIVE,
    HELIX_OP_FPA_RM_TOWARD_ZERO,
    HELIX_OP_FPA_NUM,
    HELIX_OP_FPA_PLUS_INF,
    HELIX_OP_FPA_MINUS_INF,
    HELIX_OP_FPA_NAN,
    HELIX_OP_FPA_PLUS_ZERO,
    HELIX_OP_FPA_MINUS_ZERO,
    HELIX_OP_FPA_ADD,
    HELIX_OP_FPA_SUB,
    HELIX_OP_FPA_NEG,
    HELIX_OP_FPA_MUL,
    HELIX_OP_FPA_DIV,
    HELIX_OP_FPA_REM,
    HELIX_OP_FPA_ABS,
    HELIX_OP_FPA_MIN,
    HELIX_OP_FPA_MAX,
    HELIX_OP_FPA_FMA,
    HELIX_OP_FPA_SQRT,
    HELIX_OP_FPA_ROUND_TO_INTEGRAL,
    HELIX_OP_FPA_EQ,
    HELIX_OP_FPA_LT,
    HELIX_OP_FPA_GT,
    HELIX_OP_FPA_LE,
    HELIX_OP_FPA_GE,
    HELIX_OP_FPA_IS_NAN,
    HELIX_OP_FPA_IS_INF,
    HELIX_OP_FPA_IS_ZERO,
    HELIX_OP_FPA_IS_NORMAL,
    HELIX_OP_FPA_IS_SUBNORMAL,
    HELIX_OP_FPA_IS_NEGATIVE,
    HELIX_OP_FPA_IS_POSITIVE,
    HELIX_OP_FPA_FP,
    HELIX_OP_FPA_TO_FP,
    HELIX_OP_FPA_TO_FP_UNSIGNED,
    HELIX_OP_FPA_TO_UBV,
    HELIX_OP_FPA_TO_SBV,
    HELIX_OP_FPA_TO_REAL,

    /* Finite Fields */
    HELIX_OP_FF_NUM = 0x700,
    HELIX_OP_FF_ADD,
    HELIX_OP_FF_SUB,
    HELIX_OP_FF_NEG,
    HELIX_OP_FF_MUL,
    HELIX_OP_FF_BITSUM,

    /* Special Relations */
    HELIX_OP_SPECIAL_RELATION_LO = 0x800,
    HELIX_OP_SPECIAL_RELATION_PO,
    HELIX_OP_SPECIAL_RELATION_PLO,
    HELIX_OP_SPECIAL_RELATION_TO,
    HELIX_OP_SPECIAL_RELATION_TC,

    /* Other */
    HELIX_OP_UNINTERPRETED = 0x1000,
    HELIX_OP_INTERNAL
} Helix_decl_kind;

typedef enum {
    HELIX_OK = 0,
    HELIX_SORT_ERROR,
    HELIX_IOB,
    HELIX_INVALID_ARG,
    HELIX_PARSER_ERROR,
    HELIX_NO_PARSER,
    HELIX_INVALID_PATTERN,
    HELIX_MEMOUT_FAIL,
    HELIX_FILE_ACCESS_ERROR,
    HELIX_INTERNAL_FATAL,
    HELIX_INVALID_USAGE,
    HELIX_DEC_REF_ERROR,
    HELIX_EXCEPTION
} Helix_error_code;

typedef enum {
    HELIX_PK_UINT,
    HELIX_PK_BOOL,
    HELIX_PK_DOUBLE,
    HELIX_PK_SYMBOL,
    HELIX_PK_STRING,
    HELIX_PK_OTHER,
    HELIX_PK_INVALID
} Helix_param_kind;

typedef enum {
    HELIX_GOAL_PRECISE,
    HELIX_GOAL_UNDER,
    HELIX_GOAL_OVER,
    HELIX_GOAL_UNDER_OVER
} Helix_goal_prec;

typedef enum {
    HELIX_PRINT_SMTLIB2_COMPLIANT = 0,
    HELIX_PRINT_SMTLIB2_CSE       = 1
} Helix_ast_print_mode;

HELIX_DECLARE_CLOSURE(Helix_error_handler, void, (Helix_context c, Helix_error_code e));

/* =========================================================================
 * Version & Global Utilities
 * ========================================================================= */

HELIX_API Helix_string helix_version_string(void);
HELIX_API void Helix_get_version(unsigned* major, unsigned* minor,
                                 unsigned* build_number, unsigned* revision_number);
HELIX_API Helix_string Helix_get_full_version(void);

/* =========================================================================
 * Error Handling
 * ========================================================================= */

HELIX_API Helix_error_code Helix_get_error_code(Helix_context c);
HELIX_API void Helix_set_error(Helix_context c, Helix_error_code e);
HELIX_API void Helix_set_error_handler(Helix_context c, Helix_error_handler h);
HELIX_API Helix_string Helix_get_error_msg(Helix_context c, Helix_error_code err);
HELIX_API void Helix_context_reset_error_code(Helix_context c);

/* =========================================================================
 * Configuration & Context
 * ========================================================================= */

HELIX_API Helix_config Helix_mk_config(void);
HELIX_API void Helix_del_config(Helix_config c);
HELIX_API void Helix_set_param_value(Helix_config c, Helix_string param_id,
                                     Helix_string param_value);
HELIX_API void Helix_global_param_set(Helix_string param_id, Helix_string param_value);
HELIX_API void Helix_global_param_reset_all(void);
HELIX_API bool Helix_global_param_get(Helix_string param_id, Helix_string* param_value);

HELIX_API Helix_context Helix_mk_context(Helix_config c);
HELIX_API Helix_context Helix_mk_context_rc(Helix_config c);
HELIX_API void Helix_del_context(Helix_context c);
HELIX_API void Helix_enable_concurrent_dec_ref(Helix_context c);

HELIX_API void Helix_inc_ref(Helix_context c, Helix_ast a);
HELIX_API void Helix_dec_ref(Helix_context c, Helix_ast a);

HELIX_API void Helix_update_param_value(Helix_context c, Helix_string param_id,
                                        Helix_string param_value);
HELIX_API void Helix_interrupt(Helix_context c);
HELIX_API void Helix_set_ast_print_mode(Helix_context c, Helix_ast_print_mode mode);
HELIX_API Helix_ast_print_mode Helix_get_ast_print_mode(Helix_context c);

/* =========================================================================
 * Symbols
 * ========================================================================= */

HELIX_API Helix_symbol Helix_mk_int_symbol(Helix_context c, int i);
HELIX_API Helix_symbol Helix_mk_string_symbol(Helix_context c, Helix_string s);
HELIX_API Helix_symbol_kind Helix_get_symbol_kind(Helix_context c, Helix_symbol s);
HELIX_API int Helix_get_symbol_int(Helix_context c, Helix_symbol s);
HELIX_API Helix_string Helix_get_symbol_string(Helix_context c, Helix_symbol s);

/* =========================================================================
 * Parameters
 * ========================================================================= */

HELIX_API Helix_params Helix_mk_params(Helix_context c);
HELIX_API void Helix_params_inc_ref(Helix_context c, Helix_params p);
HELIX_API void Helix_params_dec_ref(Helix_context c, Helix_params p);
HELIX_API void Helix_params_set_bool(Helix_context c, Helix_params p, Helix_symbol k, bool v);
HELIX_API void Helix_params_set_uint(Helix_context c, Helix_params p, Helix_symbol k, unsigned v);
HELIX_API void Helix_params_set_double(Helix_context c, Helix_params p, Helix_symbol k, double v);
HELIX_API void Helix_params_set_symbol(Helix_context c, Helix_params p, Helix_symbol k, Helix_symbol v);
HELIX_API void Helix_params_set_string(Helix_context c, Helix_params p, Helix_symbol k, Helix_string v);
HELIX_API Helix_string Helix_params_to_string(Helix_context c, Helix_params p);

/* =========================================================================
 * Sorts & Algebraic Datatypes
 * ========================================================================= */

HELIX_API Helix_sort Helix_mk_uninterpreted_sort(Helix_context c, Helix_symbol s);
HELIX_API Helix_sort Helix_mk_bool_sort(Helix_context c);
HELIX_API Helix_sort Helix_mk_int_sort(Helix_context c);
HELIX_API Helix_sort Helix_mk_real_sort(Helix_context c);
HELIX_API Helix_sort Helix_mk_bv_sort(Helix_context c, unsigned sz);
HELIX_API Helix_sort Helix_mk_array_sort(Helix_context c, Helix_sort domain, Helix_sort range);
HELIX_API Helix_sort Helix_mk_sort_var(Helix_context c, Helix_symbol name, unsigned pos);

HELIX_API Helix_sort Helix_mk_tuple_sort(Helix_context c,
                                         Helix_symbol mk_tuple_name,
                                         unsigned num_fields,
                                         Helix_symbol const field_names[],
                                         Helix_sort const field_sorts[],
                                         Helix_func_decl* mk_tuple_decl,
                                         Helix_func_decl proj_decls[]);

HELIX_API Helix_sort Helix_mk_enumeration_sort(Helix_context c,
                                               Helix_symbol name,
                                               unsigned n,
                                               Helix_symbol const enum_names[],
                                               Helix_func_decl enum_consts[],
                                               Helix_func_decl enum_testers[]);

HELIX_API Helix_constructor Helix_mk_constructor(Helix_context c,
                                                 Helix_symbol name,
                                                 Helix_symbol recognizer,
                                                 unsigned num_fields,
                                                 Helix_symbol const field_names[],
                                                 Helix_sort const sorts[],
                                                 unsigned const sort_refs[]);
HELIX_API void Helix_del_constructor(Helix_context c, Helix_constructor constr);
HELIX_API Helix_sort Helix_mk_datatype(Helix_context c,
                                       Helix_symbol name,
                                       unsigned num_constructors,
                                       Helix_constructor constructors[]);
HELIX_API Helix_constructor_list Helix_mk_constructor_list(Helix_context c,
                                                           unsigned num_constructors,
                                                           Helix_constructor const constructors[]);
HELIX_API void Helix_del_constructor_list(Helix_context c, Helix_constructor_list clist);
HELIX_API void Helix_mk_datatypes(Helix_context c,
                                  unsigned num_sorts,
                                  Helix_symbol const sort_names[],
                                  Helix_sort sorts[],
                                  Helix_constructor_list constructor_lists[]);
HELIX_API void Helix_query_constructor(Helix_context c,
                                       Helix_constructor constr,
                                       unsigned num_fields,
                                       Helix_func_decl* constructor,
                                       Helix_func_decl* tester,
                                       Helix_func_decl accessors[]);
HELIX_API unsigned Helix_get_datatype_sort_num_constructors(Helix_context c, Helix_sort t);
HELIX_API Helix_func_decl Helix_get_datatype_sort_constructor(Helix_context c, Helix_sort t, unsigned idx);
HELIX_API Helix_func_decl Helix_get_datatype_sort_recognizer(Helix_context c, Helix_sort t, unsigned idx);
HELIX_API Helix_func_decl Helix_get_datatype_sort_constructor_accessor(Helix_context c, Helix_sort t,
                                                                       unsigned idx_c, unsigned idx_a);

HELIX_API unsigned Helix_get_sort_id(Helix_context c, Helix_sort s);
HELIX_API Helix_sort_kind Helix_get_sort_kind(Helix_context c, Helix_sort t);
HELIX_API Helix_symbol Helix_get_sort_name(Helix_context c, Helix_sort d);
HELIX_API unsigned Helix_get_bv_sort_size(Helix_context c, Helix_sort t);
HELIX_API Helix_sort Helix_get_array_sort_domain(Helix_context c, Helix_sort t);
HELIX_API Helix_sort Helix_get_array_sort_range(Helix_context c, Helix_sort t);
HELIX_API bool Helix_is_eq_sort(Helix_context c, Helix_sort s1, Helix_sort s2);
HELIX_API Helix_string Helix_sort_to_string(Helix_context c, Helix_sort s);
HELIX_API Helix_ast Helix_sort_to_ast(Helix_context c, Helix_sort s);
HELIX_API Helix_sort Helix_to_sort(Helix_context c, Helix_ast a);

/* =========================================================================
 * Constants, Declarations & Applications
 * ========================================================================= */

HELIX_API Helix_func_decl Helix_mk_func_decl(Helix_context c, Helix_symbol s,
                                             unsigned domain_size,
                                             Helix_sort const domain[],
                                             Helix_sort range);
HELIX_API Helix_ast Helix_mk_app(Helix_context c, Helix_func_decl d,
                                 unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_const(Helix_context c, Helix_symbol s, Helix_sort ty);
HELIX_API Helix_func_decl Helix_mk_fresh_func_decl(Helix_context c, Helix_string prefix,
                                                   unsigned domain_size,
                                                   Helix_sort const domain[],
                                                   Helix_sort range);
HELIX_API Helix_ast Helix_mk_fresh_const(Helix_context c, Helix_string prefix, Helix_sort ty);

HELIX_API Helix_symbol Helix_get_decl_name(Helix_context c, Helix_func_decl d);
HELIX_API Helix_decl_kind Helix_get_decl_kind(Helix_context c, Helix_func_decl d);
HELIX_API unsigned Helix_get_arity(Helix_context c, Helix_func_decl d);
HELIX_API unsigned Helix_get_decl_num_parameters(Helix_context c, Helix_func_decl d);
HELIX_API Helix_parameter_kind Helix_get_decl_parameter_kind(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API int Helix_get_decl_int_parameter(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API Helix_symbol Helix_get_decl_symbol_parameter(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API Helix_sort Helix_get_domain(Helix_context c, Helix_func_decl d, unsigned i);
HELIX_API Helix_sort Helix_get_range(Helix_context c, Helix_func_decl d);
HELIX_API bool Helix_is_eq_func_decl(Helix_context c, Helix_func_decl f1, Helix_func_decl f2);
HELIX_API Helix_string Helix_func_decl_to_string(Helix_context c, Helix_func_decl d);
HELIX_API Helix_ast Helix_func_decl_to_ast(Helix_context c, Helix_func_decl d);
HELIX_API Helix_func_decl Helix_to_func_decl(Helix_context c, Helix_ast a);

/* =========================================================================
 * Propositional Logic & Equality
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_true(Helix_context c);
HELIX_API Helix_ast Helix_mk_false(Helix_context c);
HELIX_API Helix_ast Helix_mk_eq(Helix_context c, Helix_ast l, Helix_ast r);
HELIX_API Helix_ast Helix_mk_distinct(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_not(Helix_context c, Helix_ast a);
HELIX_API Helix_ast Helix_mk_ite(Helix_context c, Helix_ast t1, Helix_ast t2, Helix_ast t3);
HELIX_API Helix_ast Helix_mk_iff(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_implies(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_xor(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_and(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_or(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_atmost(Helix_context c, unsigned num_args, Helix_ast const args[], unsigned k);
HELIX_API Helix_ast Helix_mk_atleast(Helix_context c, unsigned num_args, Helix_ast const args[], unsigned k);
HELIX_API Helix_ast Helix_mk_pble(Helix_context c, unsigned num_args, Helix_ast const args[], int const coeffs[], int k);
HELIX_API Helix_ast Helix_mk_pbge(Helix_context c, unsigned num_args, Helix_ast const args[], int const coeffs[], int k);
HELIX_API Helix_ast Helix_mk_pbeq(Helix_context c, unsigned num_args, Helix_ast const args[], int const coeffs[], int k);

/* =========================================================================
 * Arithmetic
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_add(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_mul(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_sub(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_unary_minus(Helix_context c, Helix_ast arg);
HELIX_API Helix_ast Helix_mk_div(Helix_context c, Helix_ast arg1, Helix_ast arg2);
HELIX_API Helix_ast Helix_mk_mod(Helix_context c, Helix_ast arg1, Helix_ast arg2);
HELIX_API Helix_ast Helix_mk_rem(Helix_context c, Helix_ast arg1, Helix_ast arg2);
HELIX_API Helix_ast Helix_mk_abs(Helix_context c, Helix_ast arg);
HELIX_API Helix_ast Helix_mk_divisible(Helix_context c, Helix_ast arg, unsigned k);
HELIX_API Helix_ast Helix_mk_lt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_le(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_gt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_ge(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_int2real(Helix_context c, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_real2int(Helix_context c, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_is_int(Helix_context c, Helix_ast t1);

/* =========================================================================
 * Bit-Vectors
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_bvnot(Helix_context c, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_bvand(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvor(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvxor(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvnand(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvnor(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvxnor(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvneg(Helix_context c, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_bvadd(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsub(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvmul(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvudiv(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsdiv(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvurem(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsrem(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsmod(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvult(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvslt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvule(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsle(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvuge(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsge(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvugt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsgt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_concat(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_extract(Helix_context c, unsigned high, unsigned low, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_sign_ext(Helix_context c, unsigned i, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_zero_ext(Helix_context c, unsigned i, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_repeat(Helix_context c, unsigned i, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_bvshl(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvlshr(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvashr(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_rotate_left(Helix_context c, unsigned i, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_rotate_right(Helix_context c, unsigned i, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_bvcomp(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bv2int(Helix_context c, Helix_ast t1, bool is_signed);
HELIX_API Helix_ast Helix_mk_int2bv(Helix_context c, unsigned n, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_bvnego(Helix_context c, Helix_ast t1);
HELIX_API Helix_ast Helix_mk_bvuaddo(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsaddo(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvusubo(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvssubo(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvumulo(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsmulo(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_bvsdivo(Helix_context c, Helix_ast t1, Helix_ast t2);

/* =========================================================================
 * Floating-Point Arithmetic (IEEE-754 / SMT-LIB 2.6)
 * ========================================================================= */

HELIX_API Helix_sort Helix_mk_fpa_rounding_mode_sort(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort(Helix_context c, unsigned ebits, unsigned sbits);
HELIX_API Helix_sort Helix_mk_fpa_sort_half(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_16(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_single(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_32(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_double(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_64(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_quadruple(Helix_context c);
HELIX_API Helix_sort Helix_mk_fpa_sort_128(Helix_context c);
HELIX_API unsigned Helix_fpa_get_ebits(Helix_context c, Helix_sort s);
HELIX_API unsigned Helix_fpa_get_sbits(Helix_context c, Helix_sort s);

HELIX_API Helix_ast Helix_mk_fpa_round_nearest_ties_to_even(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_rne(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_round_nearest_ties_to_away(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_rna(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_round_toward_positive(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_rtp(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_round_toward_negative(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_rtn(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_round_toward_zero(Helix_context c);
HELIX_API Helix_ast Helix_mk_fpa_rtz(Helix_context c);

HELIX_API Helix_ast Helix_mk_fpa_nan(Helix_context c, Helix_sort s);
HELIX_API Helix_ast Helix_mk_fpa_inf(Helix_context c, Helix_sort s, bool negative);
HELIX_API Helix_ast Helix_mk_fpa_zero(Helix_context c, Helix_sort s, bool negative);
HELIX_API Helix_ast Helix_mk_fpa_fp(Helix_context c, Helix_ast sgn, Helix_ast exp, Helix_ast sig);
HELIX_API Helix_ast Helix_mk_fpa_numeral_float(Helix_context c, float v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_fpa_numeral_double(Helix_context c, double v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_fpa_numeral_int(Helix_context c, int v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_fpa_numeral_int_uint(Helix_context c, bool sgn, int exp, unsigned sig, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_fpa_numeral_int64_uint64(Helix_context c, bool sgn, int64_t exp, uint64_t sig, Helix_sort ty);

HELIX_API Helix_ast Helix_mk_fpa_abs(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_neg(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_add(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_sub(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_mul(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_div(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_fma(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2, Helix_ast t3);
HELIX_API Helix_ast Helix_mk_fpa_sqrt(Helix_context c, Helix_ast rm, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_rem(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_round_to_integral(Helix_context c, Helix_ast rm, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_min(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_max(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_leq(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_lt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_geq(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_gt(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_eq(Helix_context c, Helix_ast t1, Helix_ast t2);
HELIX_API Helix_ast Helix_mk_fpa_is_normal(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_is_subnormal(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_is_zero(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_is_infinite(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_is_nan(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_is_negative(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_fpa_is_positive(Helix_context c, Helix_ast t);

HELIX_API Helix_ast Helix_mk_fpa_to_fp_bv(Helix_context c, Helix_ast bv, Helix_sort s);
HELIX_API Helix_ast Helix_mk_fpa_to_fp_float(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s);
HELIX_API Helix_ast Helix_mk_fpa_to_fp_real(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s);
HELIX_API Helix_ast Helix_mk_fpa_to_fp_signed(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s);
HELIX_API Helix_ast Helix_mk_fpa_to_fp_unsigned(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s);
HELIX_API Helix_ast Helix_mk_fpa_to_ubv(Helix_context c, Helix_ast rm, Helix_ast t, unsigned sz);
HELIX_API Helix_ast Helix_mk_fpa_to_sbv(Helix_context c, Helix_ast rm, Helix_ast t, unsigned sz);
HELIX_API Helix_ast Helix_mk_fpa_to_real(Helix_context c, Helix_ast t);

HELIX_API bool Helix_fpa_is_numeral_nan(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_is_numeral_inf(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_is_numeral_zero(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_is_numeral_normal(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_is_numeral_subnormal(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_is_numeral_positive(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_is_numeral_negative(Helix_context c, Helix_ast t);
HELIX_API bool Helix_fpa_get_numeral_sign(Helix_context c, Helix_ast t, int* sgn);
HELIX_API Helix_ast Helix_fpa_get_numeral_sign_bv(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_fpa_get_numeral_significand_bv(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_fpa_get_numeral_exponent_bv(Helix_context c, Helix_ast t, bool biased);
HELIX_API Helix_string Helix_fpa_get_numeral_significand_string(Helix_context c, Helix_ast t);
HELIX_API Helix_string Helix_fpa_get_numeral_exponent_string(Helix_context c, Helix_ast t, bool biased);
HELIX_API bool Helix_fpa_get_numeral_exponent_int64(Helix_context c, Helix_ast t, int64_t* n, bool biased);
HELIX_API bool Helix_fpa_get_numeral_significand_uint64(Helix_context c, Helix_ast t, uint64_t* n);
HELIX_API Helix_ast Helix_fpa_get_numeral_ieee_bv(Helix_context c, Helix_ast t);

/* =========================================================================
 * Finite Fields (SMT-LIB FiniteField theory)
 * ========================================================================= */

HELIX_API Helix_sort Helix_mk_finite_field_sort(Helix_context c, Helix_string size);
HELIX_API Helix_string Helix_get_finite_field_sort_size(Helix_context c, Helix_sort t);

HELIX_API Helix_ast Helix_mk_ff_numeral(Helix_context c, Helix_string val, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_ff_neg(Helix_context c, Helix_ast t);
HELIX_API Helix_ast Helix_mk_ff_add(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_ff_sub(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_ff_mul(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_ff_bitsum(Helix_context c, unsigned num_args, Helix_ast const args[]);

/* =========================================================================
 * Arrays
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_select(Helix_context c, Helix_ast a, Helix_ast i);
HELIX_API Helix_ast Helix_mk_store(Helix_context c, Helix_ast a, Helix_ast i, Helix_ast v);
HELIX_API Helix_ast Helix_mk_const_array(Helix_context c, Helix_sort domain, Helix_ast v);
HELIX_API Helix_ast Helix_mk_array_ext(Helix_context c, Helix_ast t1, Helix_ast t2);

/* =========================================================================
 * Numerals & Value Inspection
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_numeral(Helix_context c, Helix_string numeral, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_real(Helix_context c, int num, int den);
HELIX_API Helix_ast Helix_mk_int(Helix_context c, int v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_unsigned_int(Helix_context c, unsigned v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_int64(Helix_context c, int64_t v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_unsigned_int64(Helix_context c, uint64_t v, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_bv_numeral(Helix_context c, unsigned sz, bool const* bits);

HELIX_API Helix_string Helix_get_numeral_string(Helix_context c, Helix_ast a);
HELIX_API Helix_string Helix_get_numeral_decimal_string(Helix_context c, Helix_ast a,
                                                      unsigned precision);
HELIX_API Helix_string Helix_get_numeral_binary_string(Helix_context c, Helix_ast a);
HELIX_API double Helix_get_numeral_double(Helix_context c, Helix_ast a);
HELIX_API bool Helix_get_numeral_int(Helix_context c, Helix_ast a, int* i);
HELIX_API bool Helix_get_numeral_uint(Helix_context c, Helix_ast a, unsigned* u);
HELIX_API bool Helix_get_numeral_int64(Helix_context c, Helix_ast a, int64_t* i);
HELIX_API bool Helix_get_numeral_uint64(Helix_context c, Helix_ast a, uint64_t* u);
HELIX_API Helix_ast Helix_get_numerator(Helix_context c, Helix_ast a);
HELIX_API Helix_ast Helix_get_denominator(Helix_context c, Helix_ast a);
HELIX_API Helix_lbool Helix_get_bool_value(Helix_context c, Helix_ast a);
HELIX_API bool Helix_is_numeral_ast(Helix_context c, Helix_ast a);
HELIX_API bool Helix_is_app(Helix_context c, Helix_ast a);
HELIX_API bool Helix_is_eq_ast(Helix_context c, Helix_ast t1, Helix_ast t2);

/* =========================================================================
 * Quantifiers, Patterns & Bound Variables
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_bound(Helix_context c, unsigned index, Helix_sort ty);
HELIX_API Helix_pattern Helix_mk_pattern(Helix_context c, unsigned num_patterns,
                                         Helix_ast const terms[]);
HELIX_API Helix_ast Helix_mk_forall(Helix_context c, unsigned weight,
                                    unsigned num_patterns, Helix_pattern const patterns[],
                                    unsigned num_decls, Helix_sort const sorts[],
                                    Helix_symbol const decl_names[], Helix_ast body);
HELIX_API Helix_ast Helix_mk_exists(Helix_context c, unsigned weight,
                                    unsigned num_patterns, Helix_pattern const patterns[],
                                    unsigned num_decls, Helix_sort const sorts[],
                                    Helix_symbol const decl_names[], Helix_ast body);
HELIX_API Helix_ast Helix_mk_forall_const(Helix_context c, unsigned weight,
                                          unsigned num_bound, Helix_app const bound[],
                                          unsigned num_patterns, Helix_pattern const patterns[],
                                          Helix_ast body);
HELIX_API Helix_ast Helix_mk_exists_const(Helix_context c, unsigned weight,
                                          unsigned num_bound, Helix_app const bound[],
                                          unsigned num_patterns, Helix_pattern const patterns[],
                                          Helix_ast body);
HELIX_API Helix_ast Helix_pattern_to_ast(Helix_context c, Helix_pattern p);

/* =========================================================================
 * AST Inspection, Simplification, Substitution & Printing
 * ========================================================================= */

HELIX_API Helix_ast_kind Helix_get_ast_kind(Helix_context c, Helix_ast a);
HELIX_API unsigned Helix_get_ast_id(Helix_context c, Helix_ast a);
HELIX_API unsigned Helix_get_ast_hash(Helix_context c, Helix_ast a);
HELIX_API Helix_sort Helix_get_sort(Helix_context c, Helix_ast a);
HELIX_API bool Helix_is_well_sorted(Helix_context c, Helix_ast t);
HELIX_API Helix_app Helix_to_app(Helix_context c, Helix_ast a);
HELIX_API Helix_ast Helix_app_to_ast(Helix_context c, Helix_app a);
HELIX_API Helix_func_decl Helix_get_app_decl(Helix_context c, Helix_app a);
HELIX_API unsigned Helix_get_app_num_args(Helix_context c, Helix_app a);
HELIX_API Helix_ast Helix_get_app_arg(Helix_context c, Helix_app a, unsigned i);

HELIX_API bool Helix_is_quantifier_forall(Helix_context c, Helix_ast a);
HELIX_API bool Helix_is_quantifier_exists(Helix_context c, Helix_ast a);
HELIX_API bool Helix_is_lambda(Helix_context c, Helix_ast a);
HELIX_API unsigned Helix_get_quantifier_num_bound(Helix_context c, Helix_ast a);
HELIX_API Helix_symbol Helix_get_quantifier_bound_name(Helix_context c, Helix_ast a, unsigned i);
HELIX_API Helix_sort Helix_get_quantifier_bound_sort(Helix_context c, Helix_ast a, unsigned i);
HELIX_API Helix_ast Helix_get_quantifier_body(Helix_context c, Helix_ast a);
HELIX_API unsigned Helix_get_quantifier_num_patterns(Helix_context c, Helix_ast a);
HELIX_API Helix_pattern Helix_get_quantifier_pattern_ast(Helix_context c, Helix_ast a, unsigned i);
HELIX_API unsigned Helix_get_index_value(Helix_context c, Helix_ast a);

HELIX_API Helix_ast Helix_update_term(Helix_context c, Helix_ast a,
                                      unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_datatype_update_field(Helix_context c,
                                                Helix_func_decl field_access,
                                                Helix_ast t,
                                                Helix_ast value);

HELIX_API Helix_ast Helix_substitute(Helix_context c, Helix_ast a,
                                     unsigned num_exprs,
                                     Helix_ast const from[],
                                     Helix_ast const to[]);
HELIX_API Helix_ast Helix_substitute_vars(Helix_context c, Helix_ast a,
                                          unsigned num_exprs,
                                          Helix_ast const to[]);
HELIX_API Helix_ast Helix_substitute_funs(Helix_context c, Helix_ast a,
                                          unsigned num_funs,
                                          Helix_func_decl const from[],
                                          Helix_ast const to[]);
HELIX_API Helix_ast Helix_simplify(Helix_context c, Helix_ast a);
HELIX_API Helix_ast Helix_simplify_ex(Helix_context c, Helix_ast a, Helix_params p);
HELIX_API Helix_ast Helix_translate(Helix_context source, Helix_ast a, Helix_context target);
HELIX_API Helix_ast_vector Helix_ast_vector_translate(Helix_context source,
                                                      Helix_ast_vector v,
                                                      Helix_context target);
HELIX_API Helix_string Helix_ast_to_string(Helix_context c, Helix_ast a);

/* =========================================================================
 * Parsing
 * ========================================================================= */

HELIX_API Helix_ast_vector Helix_parse_smtlib2_string(Helix_context c, Helix_string str);
HELIX_API Helix_ast_vector Helix_parse_smtlib2_file(Helix_context c, Helix_string file_name);
HELIX_API Helix_ast_vector Helix_parse_smtlib2_string_with_decls(
    Helix_context c, Helix_string str,
    unsigned num_sorts, Helix_symbol const sort_names[], Helix_sort const sorts[],
    unsigned num_decls, Helix_symbol const decl_names[], Helix_func_decl const decls[]);
HELIX_API Helix_ast_vector Helix_parse_smtlib2_file_with_decls(
    Helix_context c, Helix_string file_name,
    unsigned num_sorts, Helix_symbol const sort_names[], Helix_sort const sorts[],
    unsigned num_decls, Helix_symbol const decl_names[], Helix_func_decl const decls[]);

HELIX_API Helix_parser_context Helix_mk_parser_context(Helix_context c);
HELIX_API void Helix_parser_context_inc_ref(Helix_context c, Helix_parser_context pc);
HELIX_API void Helix_parser_context_dec_ref(Helix_context c, Helix_parser_context pc);
HELIX_API void Helix_parser_context_add_sort(Helix_context c, Helix_parser_context pc, Helix_sort s);
HELIX_API void Helix_parser_context_add_decl(Helix_context c, Helix_parser_context pc, Helix_func_decl f);
HELIX_API Helix_ast_vector Helix_parser_context_from_string(Helix_context c, Helix_parser_context pc,
                                                            Helix_string s);

/* =========================================================================
 * Solver
 * ========================================================================= */

HELIX_API Helix_solver Helix_mk_solver(Helix_context c);
HELIX_API Helix_solver Helix_mk_solver_for_logic(Helix_context c, Helix_symbol logic);
HELIX_API Helix_solver Helix_solver_translate(Helix_context source, Helix_solver s, Helix_context target);
HELIX_API void Helix_solver_inc_ref(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_dec_ref(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_set_params(Helix_context c, Helix_solver s, Helix_params p);
HELIX_API void Helix_solver_push(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_pop(Helix_context c, Helix_solver s, unsigned n);
HELIX_API void Helix_solver_reset(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_reset_assertions(Helix_context c, Helix_solver s);
HELIX_API unsigned Helix_solver_get_num_scopes(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_assert(Helix_context c, Helix_solver s, Helix_ast a);
HELIX_API void Helix_solver_assert_and_track(Helix_context c, Helix_solver s,
                                             Helix_ast a, Helix_ast p);
HELIX_API Helix_ast_vector Helix_solver_get_assertions(Helix_context c, Helix_solver s);
HELIX_API Helix_lbool Helix_solver_check(Helix_context c, Helix_solver s);
HELIX_API Helix_lbool Helix_solver_check_assumptions(Helix_context c, Helix_solver s,
                                                     unsigned num_assumptions,
                                                     Helix_ast const assumptions[]);
HELIX_API Helix_model Helix_solver_get_model(Helix_context c, Helix_solver s);
HELIX_API Helix_ast Helix_solver_get_proof(Helix_context c, Helix_solver s);
HELIX_API Helix_string Helix_solver_get_proof_string(Helix_context c, Helix_solver s);
HELIX_API Helix_ast_vector Helix_solver_get_unsat_core(Helix_context c, Helix_solver s);
HELIX_API Helix_ast_vector Helix_solver_get_unsat_assumptions(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_block_model(Helix_context c, Helix_solver s,
                                        Helix_block_models_mode mode);
HELIX_API void Helix_solver_block_model_values(Helix_context c, Helix_solver s,
                                               unsigned num_terms,
                                               Helix_ast const terms[]);
HELIX_API Helix_string Helix_solver_get_model_core_string(Helix_context c, Helix_solver s,
                                                          Helix_model_cores_mode mode);
HELIX_API Helix_lbool Helix_solver_get_timeout_core(Helix_context c, Helix_solver s,
                                                    unsigned num_assumptions,
                                                    Helix_ast const assumptions[],
                                                    Helix_ast_vector* out_core);
HELIX_API Helix_ast_vector Helix_solver_get_interpolants(Helix_context c, Helix_solver s,
                                                         unsigned num_partitions,
                                                         Helix_ast const partitions[],
                                                         int const start_of_subtree[]);
HELIX_API Helix_string Helix_solver_get_reason_unknown(Helix_context c, Helix_solver s);
HELIX_API Helix_ast Helix_solver_congruence_root(Helix_context c, Helix_solver s, Helix_ast a);
HELIX_API Helix_ast Helix_solver_congruence_next(Helix_context c, Helix_solver s, Helix_ast a);
HELIX_API Helix_ast Helix_solver_congruence_explain(Helix_context c, Helix_solver s, Helix_ast a, Helix_ast b);
HELIX_API Helix_ast_vector Helix_solver_get_units(Helix_context c, Helix_solver s);
HELIX_API Helix_ast_vector Helix_solver_get_non_units(Helix_context c, Helix_solver s);
HELIX_API Helix_ast_vector Helix_solver_get_trail(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_get_levels(Helix_context c, Helix_solver s,
                                       Helix_ast_vector literals, unsigned sz, unsigned levels[]);
HELIX_API Helix_stats Helix_solver_get_statistics(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_interrupt(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_from_string(Helix_context c, Helix_solver s, Helix_string str);
HELIX_API void Helix_solver_from_file(Helix_context c, Helix_solver s, Helix_string file_name);
HELIX_API Helix_string Helix_solver_to_string(Helix_context c, Helix_solver s);

/* =========================================================================
 * Model
 * ========================================================================= */

HELIX_API Helix_model Helix_mk_model(Helix_context c);
HELIX_API void Helix_model_inc_ref(Helix_context c, Helix_model m);
HELIX_API void Helix_model_dec_ref(Helix_context c, Helix_model m);
HELIX_API Helix_model Helix_model_translate(Helix_context c, Helix_model m, Helix_context dst);
HELIX_API bool Helix_model_eval(Helix_context c, Helix_model m, Helix_ast t,
                                bool model_completion, Helix_ast* v);
HELIX_API Helix_ast Helix_model_get_const_interp(Helix_context c, Helix_model m,
                                                 Helix_func_decl a);
HELIX_API Helix_func_interp Helix_model_get_func_interp(Helix_context c, Helix_model m,
                                                        Helix_func_decl f);
HELIX_API bool Helix_model_has_interp(Helix_context c, Helix_model m, Helix_func_decl a);
HELIX_API unsigned Helix_model_get_num_consts(Helix_context c, Helix_model m);
HELIX_API Helix_func_decl Helix_model_get_const_decl(Helix_context c, Helix_model m, unsigned i);
HELIX_API unsigned Helix_model_get_num_funcs(Helix_context c, Helix_model m);
HELIX_API Helix_func_decl Helix_model_get_func_decl(Helix_context c, Helix_model m, unsigned i);
HELIX_API void Helix_model_add_const_interp(Helix_context c, Helix_model m,
                                            Helix_func_decl f, Helix_ast a);
HELIX_API Helix_func_interp Helix_model_add_func_interp(Helix_context c, Helix_model m,
                                                        Helix_func_decl f, Helix_ast default_value);
HELIX_API unsigned Helix_model_get_num_sorts(Helix_context c, Helix_model m);
HELIX_API Helix_sort Helix_model_get_sort(Helix_context c, Helix_model m, unsigned i);
HELIX_API Helix_ast_vector Helix_model_get_sort_universe(Helix_context c, Helix_model m, Helix_sort s);
HELIX_API Helix_ast Helix_qe_model_project(Helix_context c, Helix_model m,
                                           unsigned num_bounds, Helix_app const bounds[],
                                           Helix_ast body);
HELIX_API Helix_ast Helix_model_extrapolate(Helix_context c, Helix_model m, Helix_ast fml);
HELIX_API Helix_string Helix_model_to_string(Helix_context c, Helix_model m);

/* =========================================================================
 * Function Interpretations & Entries
 * ========================================================================= */

HELIX_API void Helix_func_interp_inc_ref(Helix_context c, Helix_func_interp f);
HELIX_API void Helix_func_interp_dec_ref(Helix_context c, Helix_func_interp f);
HELIX_API unsigned Helix_func_interp_get_num_entries(Helix_context c, Helix_func_interp f);
HELIX_API Helix_func_entry Helix_func_interp_get_entry(Helix_context c, Helix_func_interp f, unsigned i);
HELIX_API Helix_ast Helix_func_interp_get_else(Helix_context c, Helix_func_interp f);
HELIX_API void Helix_func_interp_add_entry(Helix_context c, Helix_func_interp f,
                                           Helix_ast_vector args, Helix_ast value);
HELIX_API void Helix_func_interp_set_else(Helix_context c, Helix_func_interp f, Helix_ast value);

HELIX_API void Helix_func_entry_inc_ref(Helix_context c, Helix_func_entry e);
HELIX_API void Helix_func_entry_dec_ref(Helix_context c, Helix_func_entry e);
HELIX_API Helix_ast Helix_func_entry_get_value(Helix_context c, Helix_func_entry e);
HELIX_API unsigned Helix_func_entry_get_num_args(Helix_context c, Helix_func_entry e);
HELIX_API Helix_ast Helix_func_entry_get_arg(Helix_context c, Helix_func_entry e, unsigned i);

/* =========================================================================
 * Statistics
 * ========================================================================= */

HELIX_API void Helix_stats_inc_ref(Helix_context c, Helix_stats s);
HELIX_API void Helix_stats_dec_ref(Helix_context c, Helix_stats s);
HELIX_API unsigned Helix_stats_size(Helix_context c, Helix_stats s);
HELIX_API Helix_string Helix_stats_get_key(Helix_context c, Helix_stats s, unsigned idx);
HELIX_API bool Helix_stats_is_uint(Helix_context c, Helix_stats s, unsigned idx);
HELIX_API bool Helix_stats_is_double(Helix_context c, Helix_stats s, unsigned idx);
HELIX_API unsigned Helix_stats_get_uint_value(Helix_context c, Helix_stats s, unsigned idx);
HELIX_API double Helix_stats_get_double_value(Helix_context c, Helix_stats s, unsigned idx);
HELIX_API Helix_string Helix_stats_to_string(Helix_context c, Helix_stats s);

/* =========================================================================
 * Lambdas, as-array, set operations & power
 *
 * Helix arrays are unary: a lambda over n bound variables is curried into
 * nested single-variable lambdas, i.e. its sort is (Array D1 (Array D2 ... R)).
 * Set operations use Z3's (Array T Bool) encoding.
 * ========================================================================= */

HELIX_API Helix_ast Helix_mk_lambda(Helix_context c, unsigned num_decls, Helix_sort const sorts[],
                                    Helix_symbol const decl_names[], Helix_ast body);
HELIX_API Helix_ast Helix_mk_lambda_const(Helix_context c, unsigned num_bound, Helix_app const bound[],
                                          Helix_ast body);
HELIX_API Helix_ast Helix_mk_as_array(Helix_context c, Helix_func_decl f);
HELIX_API Helix_sort Helix_mk_set_sort(Helix_context c, Helix_sort ty);
HELIX_API Helix_ast Helix_mk_empty_set(Helix_context c, Helix_sort domain);
HELIX_API Helix_ast Helix_mk_full_set(Helix_context c, Helix_sort domain);
HELIX_API Helix_ast Helix_mk_set_add(Helix_context c, Helix_ast set, Helix_ast elem);
HELIX_API Helix_ast Helix_mk_set_del(Helix_context c, Helix_ast set, Helix_ast elem);
HELIX_API Helix_ast Helix_mk_set_union(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_set_intersect(Helix_context c, unsigned num_args, Helix_ast const args[]);
HELIX_API Helix_ast Helix_mk_set_difference(Helix_context c, Helix_ast arg1, Helix_ast arg2);
HELIX_API Helix_ast Helix_mk_set_complement(Helix_context c, Helix_ast arg);
HELIX_API Helix_ast Helix_mk_set_member(Helix_context c, Helix_ast elem, Helix_ast set);
HELIX_API Helix_ast Helix_mk_set_subset(Helix_context c, Helix_ast arg1, Helix_ast arg2);
/* Power with an integral numeral exponent (expanded into multiplication). */
HELIX_API Helix_ast Helix_mk_power(Helix_context c, Helix_ast arg1, Helix_ast arg2);

/* =========================================================================
 * Recursive functions
 * ========================================================================= */

HELIX_API Helix_func_decl Helix_mk_rec_func_decl(Helix_context c, Helix_symbol s,
                                                 unsigned domain_size, Helix_sort const domain[],
                                                 Helix_sort range);
HELIX_API void Helix_add_rec_def(Helix_context c, Helix_func_decl f, unsigned n,
                                 Helix_ast args[], Helix_ast body);

/* =========================================================================
 * Declaration parameters (non-integer kinds), tracing
 * ========================================================================= */

HELIX_API double Helix_get_decl_double_parameter(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API Helix_string Helix_get_decl_rational_parameter(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API Helix_sort Helix_get_decl_sort_parameter(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API Helix_ast Helix_get_decl_ast_parameter(Helix_context c, Helix_func_decl d, unsigned idx);
HELIX_API Helix_func_decl Helix_get_decl_func_decl_parameter(Helix_context c, Helix_func_decl d, unsigned idx);

/* Trace tags are accepted for compatibility; Helix has no trace-tag instrumentation
 * (like release builds of Z3), so enabling a tag has no observable effect. */
HELIX_API void Helix_enable_trace(Helix_string tag);
HELIX_API void Helix_disable_trace(Helix_string tag);

/* =========================================================================
 * Quantifier elimination helpers
 * ========================================================================= */

/* Best-effort elimination of `vars` from `body` by solving top-level equalities.
 * The result is equivalent to (exists vars body) modulo the remaining variables;
 * on return `vars` holds the variables that could not be eliminated. */
HELIX_API Helix_ast Helix_qe_lite(Helix_context c, Helix_ast_vector vars, Helix_ast body);
HELIX_API Helix_ast Helix_qe_model_project_skolem(Helix_context c, Helix_model m,
                                                  unsigned num_bounds, Helix_app const bound[],
                                                  Helix_ast body, Helix_ast_map map);
HELIX_API Helix_ast Helix_qe_model_project_with_witness(Helix_context c, Helix_model m,
                                                        unsigned num_bounds, Helix_app const bound[],
                                                        Helix_ast body, Helix_ast_map map);

/* =========================================================================
 * Parameter descriptors
 * ========================================================================= */

HELIX_API void Helix_param_descrs_inc_ref(Helix_context c, Helix_param_descrs p);
HELIX_API void Helix_param_descrs_dec_ref(Helix_context c, Helix_param_descrs p);
HELIX_API Helix_param_kind Helix_param_descrs_get_kind(Helix_context c, Helix_param_descrs p, Helix_symbol n);
HELIX_API unsigned Helix_param_descrs_size(Helix_context c, Helix_param_descrs p);
HELIX_API Helix_symbol Helix_param_descrs_get_name(Helix_context c, Helix_param_descrs p, unsigned i);
HELIX_API Helix_string Helix_param_descrs_get_documentation(Helix_context c, Helix_param_descrs p, Helix_symbol s);
HELIX_API Helix_string Helix_param_descrs_to_string(Helix_context c, Helix_param_descrs p);
HELIX_API void Helix_params_validate(Helix_context c, Helix_params p, Helix_param_descrs d);
HELIX_API Helix_param_descrs Helix_solver_get_param_descrs(Helix_context c, Helix_solver s);
HELIX_API Helix_param_descrs Helix_simplify_get_param_descrs(Helix_context c);
HELIX_API Helix_param_descrs Helix_get_global_param_descrs(Helix_context c);

/* =========================================================================
 * Solver extensions
 * ========================================================================= */

HELIX_API Helix_solver Helix_mk_simple_solver(Helix_context c);
HELIX_API Helix_lbool Helix_solver_get_consequences(Helix_context c, Helix_solver s,
                                                    Helix_ast_vector assumptions,
                                                    Helix_ast_vector variables,
                                                    Helix_ast_vector consequences);
HELIX_API Helix_ast_vector Helix_solver_cube(Helix_context c, Helix_solver s, Helix_ast_vector vars,
                                             unsigned backtrack_level);
HELIX_API Helix_string Helix_solver_to_dimacs_string(Helix_context c, Helix_solver s, bool include_names);
HELIX_API void Helix_solver_set_initial_value(Helix_context c, Helix_solver s, Helix_ast v, Helix_ast val);
HELIX_API void Helix_solver_prefer(Helix_context c, Helix_solver s, Helix_ast formula);
HELIX_API void Helix_solver_reset_preferences(Helix_context c, Helix_solver s);
HELIX_API void Helix_solver_solve_for(Helix_context c, Helix_solver s, Helix_ast_vector variables,
                                      Helix_ast_vector terms, Helix_ast_vector guards);
HELIX_API void Helix_solver_import_model_converter(Helix_context c, Helix_solver src, Helix_solver dst);
typedef void (*Helix_on_clause_eh)(void* ctx, Helix_ast proof_hint,
                                   unsigned n, unsigned const* deps,
                                   Helix_ast_vector literals);
HELIX_API void Helix_solver_register_on_clause(Helix_context c, Helix_solver s,
                                               void* user_ctx,
                                               Helix_on_clause_eh on_clause_eh);

/* =========================================================================
 * User Propagator API
 * ========================================================================= */

typedef void* Helix_solver_callback;
typedef void (*Helix_push_eh)(void* user_ctx, Helix_solver_callback cb);
typedef void (*Helix_pop_eh)(void* user_ctx, Helix_solver_callback cb, unsigned num_scopes);
typedef void* (*Helix_fresh_eh)(void* user_ctx, Helix_context new_context);
typedef void (*Helix_fixed_eh)(void* user_ctx, Helix_solver_callback cb, Helix_ast t, Helix_ast value);
typedef void (*Helix_final_eh)(void* user_ctx, Helix_solver_callback cb);
typedef void (*Helix_eq_eh)(void* user_ctx, Helix_solver_callback cb, Helix_ast lx, Helix_ast ly);
typedef void (*Helix_created_eh)(void* user_ctx, Helix_solver_callback cb, Helix_ast t);
typedef void (*Helix_decide_eh)(void* user_ctx, Helix_solver_callback cb, Helix_ast t, unsigned idx, bool phase);
typedef bool (*Helix_on_binding_eh)(void* user_ctx, Helix_solver_callback cb, Helix_ast q, Helix_ast inst);

HELIX_API void Helix_solver_propagate_init(Helix_context c, Helix_solver s,
                                           void* user_ctx,
                                           Helix_push_eh push_eh,
                                           Helix_pop_eh pop_eh,
                                           Helix_fresh_eh fresh_eh);
HELIX_API void Helix_solver_propagate_fixed(Helix_context c, Helix_solver s, Helix_fixed_eh fixed_eh);
HELIX_API void Helix_solver_propagate_final(Helix_context c, Helix_solver s, Helix_final_eh final_eh);
HELIX_API void Helix_solver_propagate_eq(Helix_context c, Helix_solver s, Helix_eq_eh eq_eh);
HELIX_API void Helix_solver_propagate_diseq(Helix_context c, Helix_solver s, Helix_eq_eh diseq_eh);
HELIX_API void Helix_solver_propagate_created(Helix_context c, Helix_solver s, Helix_created_eh created_eh);
HELIX_API void Helix_solver_propagate_decide(Helix_context c, Helix_solver s, Helix_decide_eh decide_eh);
HELIX_API void Helix_solver_propagate_on_binding(Helix_context c, Helix_solver s, Helix_on_binding_eh on_binding_eh);
HELIX_API void Helix_solver_propagate_register(Helix_context c, Helix_solver s, Helix_ast e);
HELIX_API void Helix_solver_propagate_register_cb(Helix_context c, Helix_solver_callback cb, Helix_ast e);
HELIX_API bool Helix_solver_propagate_consequence(Helix_context c, Helix_solver_callback cb,
                                                  unsigned num_fixed, Helix_ast const* fixed,
                                                  unsigned num_eqs, Helix_ast const* eq_lhs,
                                                  Helix_ast const* eq_rhs, Helix_ast conseq);
HELIX_API bool Helix_solver_next_split(Helix_context c, Helix_solver_callback cb,
                                       Helix_ast t, unsigned idx, Helix_lbool phase);
HELIX_API Helix_func_decl Helix_solver_propagate_declare(Helix_context c, Helix_symbol name,
                                                         unsigned n, Helix_sort const* domain,
                                                         Helix_sort range);

/* =========================================================================
 * Goals, tactics & probes
 * ========================================================================= */

HELIX_API Helix_goal Helix_mk_goal(Helix_context c, bool models, bool unsat_cores, bool proofs);
HELIX_API void Helix_goal_inc_ref(Helix_context c, Helix_goal g);
HELIX_API void Helix_goal_dec_ref(Helix_context c, Helix_goal g);
HELIX_API Helix_goal_prec Helix_goal_precision(Helix_context c, Helix_goal g);
HELIX_API void Helix_goal_assert(Helix_context c, Helix_goal g, Helix_ast a);
HELIX_API bool Helix_goal_inconsistent(Helix_context c, Helix_goal g);
HELIX_API unsigned Helix_goal_depth(Helix_context c, Helix_goal g);
HELIX_API void Helix_goal_reset(Helix_context c, Helix_goal g);
HELIX_API unsigned Helix_goal_size(Helix_context c, Helix_goal g);
HELIX_API Helix_ast Helix_goal_formula(Helix_context c, Helix_goal g, unsigned idx);
HELIX_API unsigned Helix_goal_num_exprs(Helix_context c, Helix_goal g);
HELIX_API bool Helix_goal_is_decided_sat(Helix_context c, Helix_goal g);
HELIX_API bool Helix_goal_is_decided_unsat(Helix_context c, Helix_goal g);
HELIX_API Helix_goal Helix_goal_translate(Helix_context source, Helix_goal g, Helix_context target);
HELIX_API Helix_model Helix_goal_convert_model(Helix_context c, Helix_goal g, Helix_model m);
HELIX_API Helix_string Helix_goal_to_string(Helix_context c, Helix_goal g);
HELIX_API Helix_string Helix_goal_to_dimacs_string(Helix_context c, Helix_goal g, bool include_names);

HELIX_API Helix_tactic Helix_mk_tactic(Helix_context c, Helix_string name);
HELIX_API void Helix_tactic_inc_ref(Helix_context c, Helix_tactic t);
HELIX_API void Helix_tactic_dec_ref(Helix_context c, Helix_tactic t);
HELIX_API Helix_tactic Helix_tactic_or_else(Helix_context c, Helix_tactic t1, Helix_tactic t2);
HELIX_API Helix_tactic Helix_tactic_par_or(Helix_context c, unsigned num, Helix_tactic const ts[]);
HELIX_API Helix_tactic Helix_tactic_try_for(Helix_context c, Helix_tactic t, unsigned ms);
HELIX_API Helix_tactic Helix_tactic_when(Helix_context c, Helix_probe p, Helix_tactic t);
HELIX_API Helix_tactic Helix_tactic_cond(Helix_context c, Helix_probe p, Helix_tactic t1, Helix_tactic t2);
HELIX_API Helix_tactic Helix_tactic_skip(Helix_context c);
HELIX_API Helix_tactic Helix_tactic_fail(Helix_context c);
HELIX_API Helix_tactic Helix_tactic_fail_if(Helix_context c, Helix_probe p);
HELIX_API Helix_tactic Helix_tactic_fail_if_not_decided(Helix_context c);
HELIX_API Helix_tactic Helix_tactic_using_params(Helix_context c, Helix_tactic t, Helix_params p);
HELIX_API Helix_string Helix_tactic_get_help(Helix_context c, Helix_tactic t);
HELIX_API Helix_param_descrs Helix_tactic_get_param_descrs(Helix_context c, Helix_tactic t);
HELIX_API Helix_string Helix_tactic_get_descr(Helix_context c, Helix_string name);
HELIX_API unsigned Helix_get_num_tactics(Helix_context c);
HELIX_API Helix_string Helix_get_tactic_name(Helix_context c, unsigned i);
HELIX_API Helix_apply_result Helix_tactic_apply(Helix_context c, Helix_tactic t, Helix_goal g);
HELIX_API Helix_apply_result Helix_tactic_apply_ex(Helix_context c, Helix_tactic t, Helix_goal g, Helix_params p);
HELIX_API Helix_solver Helix_mk_solver_from_tactic(Helix_context c, Helix_tactic t);

HELIX_API void Helix_apply_result_inc_ref(Helix_context c, Helix_apply_result r);
HELIX_API void Helix_apply_result_dec_ref(Helix_context c, Helix_apply_result r);
HELIX_API Helix_string Helix_apply_result_to_string(Helix_context c, Helix_apply_result r);
HELIX_API unsigned Helix_apply_result_get_num_subgoals(Helix_context c, Helix_apply_result r);
HELIX_API Helix_goal Helix_apply_result_get_subgoal(Helix_context c, Helix_apply_result r, unsigned i);

HELIX_API Helix_probe Helix_mk_probe(Helix_context c, Helix_string name);
HELIX_API void Helix_probe_inc_ref(Helix_context c, Helix_probe p);
HELIX_API void Helix_probe_dec_ref(Helix_context c, Helix_probe p);
HELIX_API Helix_probe Helix_probe_const(Helix_context c, double val);
HELIX_API Helix_probe Helix_probe_lt(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_gt(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_le(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_ge(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_eq(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_and(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_or(Helix_context c, Helix_probe p1, Helix_probe p2);
HELIX_API Helix_probe Helix_probe_not(Helix_context c, Helix_probe p);
HELIX_API double Helix_probe_apply(Helix_context c, Helix_probe p, Helix_goal g);
HELIX_API unsigned Helix_get_num_probes(Helix_context c);
HELIX_API Helix_string Helix_get_probe_name(Helix_context c, unsigned i);
HELIX_API Helix_string Helix_probe_get_descr(Helix_context c, Helix_string name);

/* =========================================================================
 * Optimization Modulo Theories (OMT / MaxSMT)
 * ========================================================================= */

HELIX_API Helix_optimize Helix_mk_optimize(Helix_context c);
HELIX_API void Helix_optimize_inc_ref(Helix_context c, Helix_optimize o);
HELIX_API void Helix_optimize_dec_ref(Helix_context c, Helix_optimize o);
HELIX_API void Helix_optimize_assert(Helix_context c, Helix_optimize o, Helix_ast a);
HELIX_API void Helix_optimize_assert_and_track(Helix_context c, Helix_optimize o, Helix_ast a, Helix_ast t);
HELIX_API unsigned Helix_optimize_assert_soft(Helix_context c, Helix_optimize o, Helix_ast a,
                                              Helix_string weight, Helix_symbol id);
HELIX_API unsigned Helix_optimize_maximize(Helix_context c, Helix_optimize o, Helix_ast t);
HELIX_API unsigned Helix_optimize_minimize(Helix_context c, Helix_optimize o, Helix_ast t);
HELIX_API void Helix_optimize_push(Helix_context c, Helix_optimize o);
HELIX_API void Helix_optimize_pop(Helix_context c, Helix_optimize o);
HELIX_API Helix_lbool Helix_optimize_check(Helix_context c, Helix_optimize o,
                                           unsigned num_assumptions, Helix_ast const assumptions[]);
HELIX_API Helix_ast_vector Helix_optimize_get_unsat_core(Helix_context c, Helix_optimize o);
HELIX_API Helix_string Helix_optimize_get_reason_unknown(Helix_context c, Helix_optimize o);
HELIX_API Helix_model Helix_optimize_get_model(Helix_context c, Helix_optimize o);
HELIX_API void Helix_optimize_set_params(Helix_context c, Helix_optimize o, Helix_params p);
HELIX_API Helix_param_descrs Helix_optimize_get_param_descrs(Helix_context c, Helix_optimize o);
HELIX_API Helix_ast Helix_optimize_get_lower(Helix_context c, Helix_optimize o, unsigned idx);
HELIX_API Helix_ast Helix_optimize_get_upper(Helix_context c, Helix_optimize o, unsigned idx);
HELIX_API Helix_ast_vector Helix_optimize_get_lower_as_vector(Helix_context c, Helix_optimize o, unsigned idx);
HELIX_API Helix_ast_vector Helix_optimize_get_upper_as_vector(Helix_context c, Helix_optimize o, unsigned idx);
HELIX_API Helix_string Helix_optimize_to_string(Helix_context c, Helix_optimize o);
HELIX_API Helix_string Helix_optimize_get_help(Helix_context c, Helix_optimize o);
HELIX_API Helix_stats Helix_optimize_get_statistics(Helix_context c, Helix_optimize o);
HELIX_API void Helix_optimize_from_string(Helix_context c, Helix_optimize o, Helix_string s);
HELIX_API void Helix_optimize_from_file(Helix_context c, Helix_optimize o, Helix_string file_name);
HELIX_API Helix_ast_vector Helix_optimize_get_assertions(Helix_context c, Helix_optimize o);
HELIX_API Helix_ast_vector Helix_optimize_get_objectives(Helix_context c, Helix_optimize o);
HELIX_API void Helix_optimize_set_initial_value(Helix_context c, Helix_optimize o, Helix_ast v, Helix_ast val);
HELIX_API Helix_optimize Helix_optimize_translate(Helix_context c, Helix_optimize o, Helix_context target);
typedef void (*Helix_model_eh)(void* ctx);
HELIX_API void Helix_optimize_register_model_eh(Helix_context c, Helix_optimize o,
                                                Helix_model m, void* ctx,
                                                Helix_model_eh model_eh);
HELIX_API Helix_model Helix_optimize_get_box_model(Helix_context c, Helix_optimize o, unsigned idx);

/* =========================================================================
 * Fixedpoint / Constrained Horn Clause (CHC) API
 * ========================================================================= */

HELIX_API Helix_fixedpoint Helix_mk_fixedpoint(Helix_context c);
HELIX_API void Helix_fixedpoint_inc_ref(Helix_context c, Helix_fixedpoint d);
HELIX_API void Helix_fixedpoint_dec_ref(Helix_context c, Helix_fixedpoint d);
HELIX_API void Helix_fixedpoint_add_rule(Helix_context c, Helix_fixedpoint d,
                                         Helix_ast rule, Helix_symbol name);
HELIX_API void Helix_fixedpoint_add_fact(Helix_context c, Helix_fixedpoint d,
                                         Helix_func_decl r,
                                         unsigned num_args, unsigned args[]);
HELIX_API void Helix_fixedpoint_add_fact_ast(Helix_context c, Helix_fixedpoint d,
                                             Helix_func_decl r,
                                             unsigned num_args, Helix_ast const args[]);
HELIX_API void Helix_fixedpoint_assert(Helix_context c, Helix_fixedpoint d, Helix_ast axiom);
HELIX_API void Helix_fixedpoint_register_relation(Helix_context c, Helix_fixedpoint d,
                                                  Helix_func_decl f);
HELIX_API Helix_lbool Helix_fixedpoint_query(Helix_context c, Helix_fixedpoint d,
                                             Helix_ast query);
HELIX_API Helix_lbool Helix_fixedpoint_query_relations(Helix_context c, Helix_fixedpoint d,
                                                       unsigned num_relations,
                                                       Helix_func_decl const relations[]);
HELIX_API Helix_ast Helix_fixedpoint_get_answer(Helix_context c, Helix_fixedpoint d);
HELIX_API Helix_string Helix_fixedpoint_get_reason_unknown(Helix_context c, Helix_fixedpoint d);
HELIX_API void Helix_fixedpoint_update_rule(Helix_context c, Helix_fixedpoint d,
                                            Helix_ast a, Helix_symbol name);
HELIX_API unsigned Helix_fixedpoint_get_num_levels(Helix_context c, Helix_fixedpoint d,
                                                   Helix_func_decl pred);
HELIX_API Helix_ast Helix_fixedpoint_get_cover_delta(Helix_context c, Helix_fixedpoint d,
                                                     int level, Helix_func_decl pred);
HELIX_API void Helix_fixedpoint_add_cover(Helix_context c, Helix_fixedpoint d,
                                          int level, Helix_func_decl pred, Helix_ast property);
HELIX_API Helix_ast_vector Helix_fixedpoint_get_rules(Helix_context c, Helix_fixedpoint d);
HELIX_API Helix_ast_vector Helix_fixedpoint_get_assertions(Helix_context c, Helix_fixedpoint d);
HELIX_API void Helix_fixedpoint_set_params(Helix_context c, Helix_fixedpoint d, Helix_params p);
HELIX_API Helix_param_descrs Helix_fixedpoint_get_param_descrs(Helix_context c, Helix_fixedpoint d);
HELIX_API Helix_string Helix_fixedpoint_get_help(Helix_context c, Helix_fixedpoint d);
HELIX_API Helix_stats Helix_fixedpoint_get_statistics(Helix_context c, Helix_fixedpoint d);
HELIX_API Helix_string Helix_fixedpoint_to_string(Helix_context c, Helix_fixedpoint d,
                                                  unsigned num_queries, Helix_ast queries[]);
HELIX_API Helix_ast_vector Helix_fixedpoint_from_string(Helix_context c, Helix_fixedpoint d,
                                                        Helix_string s);
HELIX_API Helix_ast_vector Helix_fixedpoint_from_file(Helix_context c, Helix_fixedpoint d,
                                                      Helix_string s);
HELIX_API void Helix_fixedpoint_push(Helix_context c, Helix_fixedpoint d);
HELIX_API void Helix_fixedpoint_pop(Helix_context c, Helix_fixedpoint d);

/* =========================================================================
 * Syntax-Guided Synthesis (SyGuS) & Abduction API
 * ========================================================================= */

HELIX_API Helix_sygus_grammar Helix_mk_sygus_grammar(Helix_context c,
                                                     unsigned num_bound_vars,
                                                     Helix_ast const bound_vars[]);
HELIX_API void Helix_sygus_grammar_inc_ref(Helix_context c, Helix_sygus_grammar g);
HELIX_API void Helix_sygus_grammar_dec_ref(Helix_context c, Helix_sygus_grammar g);
HELIX_API unsigned Helix_sygus_grammar_add_nt(Helix_context c, Helix_sygus_grammar g,
                                              Helix_ast nt);
HELIX_API void Helix_sygus_grammar_add_rule(Helix_context c, Helix_sygus_grammar g,
                                            Helix_ast nt, Helix_ast rule);
HELIX_API void Helix_sygus_grammar_add_op_rule(Helix_context c, Helix_sygus_grammar g,
                                               Helix_ast nt, Helix_string op_name,
                                               unsigned num_args, Helix_ast const arg_nts[]);
HELIX_API void Helix_sygus_grammar_add_any_constant(Helix_context c, Helix_sygus_grammar g,
                                                    Helix_ast nt);
HELIX_API void Helix_sygus_grammar_add_any_variable(Helix_context c, Helix_sygus_grammar g,
                                                    Helix_ast nt);
HELIX_API Helix_string Helix_sygus_grammar_to_string(Helix_context c, Helix_sygus_grammar g);

HELIX_API Helix_sygus Helix_mk_sygus(Helix_context c);
HELIX_API Helix_sygus Helix_mk_sygus_for_logic(Helix_context c, Helix_string logic);
HELIX_API void Helix_sygus_inc_ref(Helix_context c, Helix_sygus sy);
HELIX_API void Helix_sygus_dec_ref(Helix_context c, Helix_sygus sy);
HELIX_API void Helix_sygus_set_params(Helix_context c, Helix_sygus sy, Helix_params p);
HELIX_API Helix_ast Helix_sygus_declare_var(Helix_context c, Helix_sygus sy,
                                            Helix_string name, Helix_sort sort);
HELIX_API void Helix_sygus_declare_var_ast(Helix_context c, Helix_sygus sy, Helix_ast var);
HELIX_API Helix_func_decl Helix_sygus_synth_fun(Helix_context c, Helix_sygus sy,
                                                Helix_string name,
                                                unsigned num_params,
                                                Helix_sort const param_sorts[],
                                                Helix_sort ret_sort,
                                                Helix_sygus_grammar opt_grammar);
HELIX_API Helix_func_decl Helix_sygus_synth_inv(Helix_context c, Helix_sygus sy,
                                                Helix_string name,
                                                unsigned num_params,
                                                Helix_sort const param_sorts[],
                                                Helix_sygus_grammar opt_grammar);
HELIX_API Helix_func_decl Helix_sygus_define_fun(Helix_context c, Helix_sygus sy,
                                                 Helix_string name,
                                                 unsigned num_params,
                                                 Helix_ast const params[],
                                                 Helix_sort ret_sort,
                                                 Helix_ast body);
HELIX_API void Helix_sygus_add_constraint(Helix_context c, Helix_sygus sy, Helix_ast fml);
HELIX_API void Helix_sygus_add_assume(Helix_context c, Helix_sygus sy, Helix_ast fml);
HELIX_API void Helix_sygus_add_inv_constraint(Helix_context c, Helix_sygus sy,
                                              Helix_func_decl inv,
                                              Helix_func_decl pre,
                                              Helix_func_decl trans,
                                              Helix_func_decl post);
HELIX_API void Helix_sygus_push(Helix_context c, Helix_sygus sy);
HELIX_API void Helix_sygus_pop(Helix_context c, Helix_sygus sy, unsigned n);
HELIX_API void Helix_sygus_reset(Helix_context c, Helix_sygus sy);
HELIX_API Helix_synth_status Helix_sygus_check_synth(Helix_context c, Helix_sygus sy);
HELIX_API Helix_synth_status Helix_sygus_check_synth_next(Helix_context c, Helix_sygus sy);
HELIX_API unsigned Helix_sygus_get_num_solutions(Helix_context c, Helix_sygus sy);
HELIX_API Helix_ast Helix_sygus_get_solution(Helix_context c, Helix_sygus sy, unsigned idx);
HELIX_API Helix_string Helix_sygus_get_solution_string(Helix_context c, Helix_sygus sy);

HELIX_API Helix_lbool Helix_solver_get_abduct(Helix_context c, Helix_solver s,
                                              Helix_string name, Helix_ast goal,
                                              Helix_sygus_grammar opt_grammar,
                                              Helix_ast* out_abduct);
HELIX_API Helix_lbool Helix_solver_get_abduct_next(Helix_context c, Helix_solver s,
                                                   Helix_ast* out_abduct);

/* =========================================================================
 * Special Relations (Z3-compatible order & transitive-closure relations)
 * ========================================================================= */

HELIX_API Helix_func_decl Helix_mk_linear_order(Helix_context c, Helix_sort a, unsigned id);
HELIX_API Helix_func_decl Helix_mk_partial_order(Helix_context c, Helix_sort a, unsigned id);
HELIX_API Helix_func_decl Helix_mk_piecewise_linear_order(Helix_context c, Helix_sort a, unsigned id);
HELIX_API Helix_func_decl Helix_mk_tree_order(Helix_context c, Helix_sort a, unsigned id);
HELIX_API Helix_func_decl Helix_mk_transitive_closure(Helix_context c, Helix_func_decl f);

#ifdef __cplusplus
}
#endif
