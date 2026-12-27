#include <helix/helix.h>

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_err_count = 0;
static Helix_error_code g_last_err = HELIX_OK;

static void test_err_handler(Helix_context c, Helix_error_code e) {
    (void)c;
    ++g_err_count;
    g_last_err = e;
}

static void check(bool cond, const char* msg) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", msg);
        exit(1);
    }
}

static void test_version_and_errors(void) {
    unsigned maj = 99, min = 99, bld = 99, rev = 99;
    Helix_get_version(&maj, &min, &bld, &rev);
    check(maj == 0 && min == 1 && bld == 0 && rev == 0, "version tuple");
    check(strcmp(Helix_get_full_version(), helix_version_string()) == 0, "full version matches");

    Helix_config cfg = Helix_mk_config();
    Helix_set_param_value(cfg, "model", "true");
    Helix_context ctx = Helix_mk_context(cfg);
    Helix_del_config(cfg);

    check(Helix_get_error_code(ctx) == HELIX_OK, "initial error code OK");
    g_err_count = 0;
    g_last_err = HELIX_OK;
    Helix_set_error_handler(ctx, test_err_handler);

    Helix_set_error(ctx, HELIX_INVALID_ARG);
    check(g_err_count == 1 && g_last_err == HELIX_INVALID_ARG, "error handler invoked");
    check(Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "get_error_code matches");
    check(strlen(Helix_get_error_msg(ctx, HELIX_INVALID_ARG)) > 0, "error msg non-empty");
    Helix_context_reset_error_code(ctx);
    check(Helix_get_error_code(ctx) == HELIX_OK, "reset error code");

    Helix_set_ast_print_mode(ctx, HELIX_PRINT_SMTLIB2_CSE);
    check(Helix_get_ast_print_mode(ctx) == HELIX_PRINT_SMTLIB2_CSE, "print mode CSE");
    Helix_set_ast_print_mode(ctx, HELIX_PRINT_SMTLIB2_COMPLIANT);
    check(Helix_get_ast_print_mode(ctx) == HELIX_PRINT_SMTLIB2_COMPLIANT, "print mode compliant");

    Helix_del_context(ctx);
}

static void test_symbols_params_containers(void) {
    Helix_context ctx = Helix_mk_context_rc(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_symbol s_int = Helix_mk_int_symbol(ctx, 42);
    Helix_symbol s_str = Helix_mk_string_symbol(ctx, "hello");
    check(Helix_get_symbol_kind(ctx, s_int) == HELIX_INT_SYMBOL, "int symbol kind");
    check(Helix_get_symbol_int(ctx, s_int) == 42, "int symbol value");
    check(Helix_get_symbol_kind(ctx, s_str) == HELIX_STRING_SYMBOL, "string symbol kind");
    check(strcmp(Helix_get_symbol_string(ctx, s_str), "hello") == 0, "string symbol value");

    Helix_params p = Helix_mk_params(ctx);
    Helix_params_inc_ref(ctx, p);
    Helix_params_set_bool(ctx, p, Helix_mk_string_symbol(ctx, "model"), true);
    Helix_params_set_uint(ctx, p, Helix_mk_string_symbol(ctx, "rlimit"), 50000);
    Helix_params_set_double(ctx, p, Helix_mk_string_symbol(ctx, "timeout"), 10.0);
    Helix_params_set_symbol(ctx, p, Helix_mk_string_symbol(ctx, "sat-solver"),
                            Helix_mk_string_symbol(ctx, "cadical"));
    Helix_params_set_string(ctx, p, Helix_mk_string_symbol(ctx, "note"), "abc");
    check(strlen(Helix_params_to_string(ctx, p)) > 0, "params_to_string non-empty");
    Helix_params_dec_ref(ctx, p);

    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "x"), int_s);
    Helix_inc_ref(ctx, x);
    Helix_ast y = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "y"), int_s);
    Helix_inc_ref(ctx, y);

    Helix_ast_vector v = Helix_mk_ast_vector(ctx);
    Helix_ast_vector_inc_ref(ctx, v);
    Helix_ast_vector_push(ctx, v, x);
    Helix_ast_vector_push(ctx, v, y);
    check(Helix_ast_vector_size(ctx, v) == 2, "vec size 2");
    check(Helix_is_eq_ast(ctx, Helix_ast_vector_get(ctx, v, 0), x), "vec get 0");
    Helix_ast_vector_set(ctx, v, 1, x);
    check(Helix_is_eq_ast(ctx, Helix_ast_vector_get(ctx, v, 1), x), "vec set 1");
    check(strlen(Helix_ast_vector_to_string(ctx, v)) > 0, "vec to_string");
    Helix_ast_vector_resize(ctx, v, 1);
    check(Helix_ast_vector_size(ctx, v) == 1, "vec resize 1");
    Helix_ast_vector_dec_ref(ctx, v);

    Helix_ast_map mp = Helix_mk_ast_map(ctx);
    Helix_ast_map_inc_ref(ctx, mp);
    Helix_ast_map_insert(ctx, mp, x, y);
    check(Helix_ast_map_size(ctx, mp) == 1, "map size 1");
    check(Helix_ast_map_contains(ctx, mp, x), "map contains x");
    check(Helix_is_eq_ast(ctx, Helix_ast_map_find(ctx, mp, x), y), "map find x");
    Helix_ast_vector ks = Helix_ast_map_keys(ctx, mp);
    Helix_ast_vector_inc_ref(ctx, ks);
    check(Helix_ast_vector_size(ctx, ks) == 1, "map keys size 1");
    Helix_ast_vector_dec_ref(ctx, ks);
    check(strlen(Helix_ast_map_to_string(ctx, mp)) > 0, "map to_string");
    Helix_ast_map_erase(ctx, mp, x);
    check(Helix_ast_map_size(ctx, mp) == 0, "map erase");
    Helix_ast_map_insert(ctx, mp, y, x);
    Helix_ast_map_reset(ctx, mp);
    check(Helix_ast_map_size(ctx, mp) == 0, "map reset");
    Helix_ast_map_dec_ref(ctx, mp);

    Helix_dec_ref(ctx, y);
    Helix_dec_ref(ctx, x);
    Helix_del_context(ctx);
}

static void test_arith_real_and_model_snapshot(void) {
    Helix_context ctx = Helix_mk_context(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_sort real_s = Helix_mk_real_sort(ctx);
    check(Helix_get_sort_kind(ctx, int_s) == HELIX_INT_SORT, "int sort kind");
    check(Helix_get_sort_kind(ctx, real_s) == HELIX_REAL_SORT, "real sort kind");
    check(!Helix_is_eq_sort(ctx, int_s, real_s), "int != real");

    Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "x"), int_s);
    Helix_ast y = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "y"), int_s);
    Helix_ast r = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "r"), real_s);
    Helix_ast sum_args[2] = {x, y};
    Helix_ast diff_args[2] = {x, y};
    Helix_ast mul_args[2] = {x, Helix_mk_int(ctx, 2, int_s)};
    Helix_ast half = Helix_mk_real(ctx, 1, 2);
    check(Helix_is_numeral_ast(ctx, half), "half is numeral");
    int num = 0, den = 0;
    check(Helix_get_numeral_int(ctx, Helix_get_numerator(ctx, half), &num) && num == 1, "half numerator");
    check(Helix_get_numeral_int(ctx, Helix_get_denominator(ctx, half), &den) && den == 2, "half denominator");
    check(!Helix_get_numeral_int(ctx, half, &num), "non-integral real 1/2 must not extract as int");
    check(!Helix_get_numeral_uint(ctx, half, (unsigned*)&num), "non-integral real 1/2 must not extract as uint");
    check(Helix_mk_numeral(ctx, "inf", real_s) == NULL && Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "reject inf real");
    check(Helix_mk_numeral(ctx, "", int_s) == NULL && Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "reject empty numeral");
    Helix_context_reset_error_code(ctx);
    // Unary add/mul/sub and distinct(0/1) match Z3 semantics
    check(Helix_is_eq_ast(ctx, Helix_mk_add(ctx, 1, &x), x), "add(1, x) == x");
    check(Helix_is_eq_ast(ctx, Helix_mk_mul(ctx, 1, &x), x), "mul(1, x) == x");
    check(Helix_is_eq_ast(ctx, Helix_mk_sub(ctx, 1, &x), x), "sub(1, x) == x");
    check(Helix_mk_sub(ctx, 0, NULL) == NULL && Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "sub(0) invalid");
    Helix_context_reset_error_code(ctx);
    check(Helix_get_bool_value(ctx, Helix_mk_distinct(ctx, 0, NULL)) == HELIX_L_TRUE, "distinct(0) true");
    check(Helix_get_bool_value(ctx, Helix_mk_distinct(ctx, 1, &x)) == HELIX_L_TRUE, "distinct(1, x) true");

    Helix_ast ten = Helix_mk_int(ctx, 10, int_s);
    Helix_ast three = Helix_mk_unsigned_int(ctx, 3, int_s);
    Helix_ast neg2 = Helix_mk_int64(ctx, -2, int_s);
    Helix_ast big = Helix_mk_unsigned_int64(ctx, 100ULL, int_s);
    (void)big;

    Helix_solver s = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "ALL"));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_add(ctx, 2, sum_args), ten));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_sub(ctx, 2, diff_args), Helix_mk_int(ctx, 4, int_s)));
    Helix_solver_assert(ctx, s, Helix_mk_gt(ctx, Helix_mk_mul(ctx, 2, mul_args), Helix_mk_unary_minus(ctx, three)));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_div(ctx, x, three), Helix_mk_int(ctx, 2, int_s)));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_mod(ctx, x, three), Helix_mk_int(ctx, 1, int_s)));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_abs(ctx, neg2), Helix_mk_int(ctx, 2, int_s)));
    Helix_solver_assert(ctx, s, Helix_mk_divisible(ctx, y, 3));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, r, Helix_mk_add(ctx, 2, (Helix_ast[2]){Helix_mk_int2real(ctx, y), half})));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_real2int(ctx, r), three));
    Helix_solver_assert(ctx, s, Helix_mk_not(ctx, Helix_mk_is_int(ctx, r)));
    Helix_solver_assert(ctx, s, Helix_mk_le(ctx, Helix_mk_int(ctx, 0, int_s), x));
    Helix_solver_assert(ctx, s, Helix_mk_lt(ctx, y, ten));
    Helix_solver_assert(ctx, s, Helix_mk_ge(ctx, x, y));

    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "arith formula SAT");
    Helix_model m = Helix_solver_get_model(ctx, s);
    check(m != NULL, "model non-null");
    check(Helix_model_get_num_consts(ctx, m) >= 3, "model has >= 3 consts");

    Helix_ast xv = NULL, yv = NULL, sumv = NULL;
    check(Helix_model_eval(ctx, m, x, true, &xv) && xv != NULL, "eval x");
    check(Helix_model_eval(ctx, m, y, true, &yv) && yv != NULL, "eval y");
    check(Helix_model_eval(ctx, m, Helix_mk_add(ctx, 2, sum_args), true, &sumv) && sumv != NULL, "eval x+y");
    int64_t xi = 0, yi = 0, si = 0;
    check(Helix_get_numeral_int64(ctx, xv, &xi) && xi == 7, "x == 7");
    check(Helix_get_numeral_int64(ctx, yv, &yi) && yi == 3, "y == 3");
    check(Helix_get_numeral_int64(ctx, sumv, &si) && si == 10, "x+y == 10");

    Helix_func_decl xd = Helix_get_app_decl(ctx, Helix_to_app(ctx, x));
    check(Helix_model_has_interp(ctx, m, xd), "model has interp x");
    Helix_ast xci = Helix_model_get_const_interp(ctx, m, xd);
    int xci_val = 0;
    check(Helix_get_numeral_int(ctx, xci, &xci_val) && xci_val == 7, "const interp x == 7");
    check(strlen(Helix_model_to_string(ctx, m)) > 0, "model_to_string");

    // Verify snapshot fallback after solver state modification (push invalidates epoch)
    Helix_solver_push(ctx, s);
    Helix_ast xv_snap = NULL;
    check(Helix_model_eval(ctx, m, x, true, &xv_snap), "snapshot eval x after push");
    int64_t xi_snap = 0;
    check(Helix_get_numeral_int64(ctx, xv_snap, &xi_snap) && xi_snap == 7, "snapshot x == 7");
    // Complex eval after push evaluates cleanly from snapshot (matching Z3 model semantics)
    Helix_ast c_snap = NULL;
    check(Helix_model_eval(ctx, m, Helix_mk_add(ctx, 2, sum_args), true, &c_snap),
          "complex eval succeeds on stale model snapshot");
    int64_t ci_snap = 0;
    check(Helix_get_numeral_int64(ctx, c_snap, &ci_snap) && ci_snap == 10, "snapshot x+y == 10");
    check(Helix_get_error_code(ctx) == HELIX_OK, "stale model snapshot no error");
    Helix_solver_pop(ctx, s, 1);

    // Reset solver while holding context ASTs and reuse them!
    Helix_solver_reset(ctx, s);
    check(Helix_solver_get_num_scopes(ctx, s) == 0, "scopes 0 after reset");
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, x, Helix_mk_int(ctx, 99, int_s)));
    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "re-solve after reset SAT");
    Helix_model m2 = Helix_solver_get_model(ctx, s);
    Helix_ast xv2 = NULL;
    check(Helix_model_eval(ctx, m2, x, true, &xv2), "eval x after reset");
    int xv2_i = 0;
    check(Helix_get_numeral_int(ctx, xv2, &xv2_i) && xv2_i == 99, "x == 99 after reset");

    // Statistics
    Helix_stats st = Helix_solver_get_statistics(ctx, s);
    check(st != NULL && strlen(Helix_stats_to_string(ctx, st)) > 0, "stats non-empty");
    (void)Helix_stats_size(ctx, st);

    Helix_del_context(ctx);
}

static void test_bv_and_arrays(void) {
    Helix_context ctx = Helix_mk_context(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_sort bv8 = Helix_mk_bv_sort(ctx, 8);
    check(Helix_get_sort_kind(ctx, bv8) == HELIX_BV_SORT, "bv sort kind");
    check(Helix_get_bv_sort_size(ctx, bv8) == 8, "bv width 8");

    bool bits[8] = {true, false, true, false, false, false, false, false}; /* 0b00000101 = 5 */
    Helix_ast c5 = Helix_mk_bv_numeral(ctx, 8, bits);
    uint64_t u5 = 0;
    check(Helix_get_numeral_uint64(ctx, c5, &u5) && u5 == 5, "bv numeral bits == 5");

    Helix_ast a = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "a"), bv8);
    Helix_ast b = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "b"), bv8);
    Helix_ast c250 = Helix_mk_numeral(ctx, "250", bv8);
    Helix_ast cneg5 = Helix_mk_numeral(ctx, "-5", bv8);
    uint64_t u251 = 0;
    check(Helix_get_numeral_uint64(ctx, cneg5, &u251) && u251 == 251, "bv8(-5) wraps to 251");
    Helix_ast c10 = Helix_mk_unsigned_int(ctx, 10, bv8);
    Helix_ast c1 = Helix_mk_unsigned_int(ctx, 1, bv8);

    // Exercise all BV ops in well-sorted expressions
    Helix_ast e_ops = Helix_mk_and(ctx, 10, (Helix_ast[10]){
        Helix_mk_eq(ctx, Helix_mk_bvadd(ctx, a, b), Helix_mk_unsigned_int(ctx, 4, bv8)),
        Helix_mk_eq(ctx, a, c250),
        Helix_mk_bvuaddo(ctx, a, c10),
        Helix_mk_not(ctx, Helix_mk_bvsaddo(ctx, c5, c10)),
        Helix_mk_not(ctx, Helix_mk_bvusubo(ctx, c10, c5)),
        Helix_mk_not(ctx, Helix_mk_bvssubo(ctx, c10, c5)),
        Helix_mk_not(ctx, Helix_mk_bvumulo(ctx, c5, c10)),
        Helix_mk_not(ctx, Helix_mk_bvsmulo(ctx, c5, c10)),
        Helix_mk_not(ctx, Helix_mk_bvnego(ctx, c5)),
        Helix_mk_not(ctx, Helix_mk_bvsdivo(ctx, c10, c5))
    });
    check(Helix_is_well_sorted(ctx, e_ops), "bv overflow ops well-sorted");

    Helix_ast e_ext = Helix_mk_and(ctx, 12, (Helix_ast[12]){
        Helix_mk_eq(ctx, Helix_mk_extract(ctx, 3, 0, c5), Helix_mk_extract(ctx, 3, 0, Helix_mk_bvand(ctx, c5, Helix_mk_bvnot(ctx, Helix_mk_unsigned_int(ctx, 0, bv8))))),
        Helix_mk_eq(ctx, Helix_mk_concat(ctx, Helix_mk_extract(ctx, 3, 0, c5), Helix_mk_extract(ctx, 7, 4, c5)),
                    Helix_mk_rotate_right(ctx, 4, c5)),
        Helix_mk_eq(ctx, Helix_mk_rotate_left(ctx, 8, c5), c5),
        Helix_mk_eq(ctx, Helix_mk_zero_ext(ctx, 8, c5), Helix_mk_repeat(ctx, 2, c5)),
        Helix_mk_bvsle(ctx, Helix_mk_sign_ext(ctx, 8, c5), Helix_mk_unsigned_int(ctx, 200, Helix_mk_bv_sort(ctx, 16))),
        Helix_mk_eq(ctx, Helix_mk_bvcomp(ctx, c5, c5), Helix_mk_unsigned_int(ctx, 1, Helix_mk_bv_sort(ctx, 1))),
        Helix_mk_eq(ctx, Helix_mk_bvor(ctx, c5, c1), c5),
        Helix_mk_eq(ctx, Helix_mk_bvxor(ctx, c5, c5), Helix_mk_unsigned_int(ctx, 0, bv8)),
        Helix_mk_eq(ctx, Helix_mk_bvnand(ctx, c5, c5), Helix_mk_bvnot(ctx, c5)),
        Helix_mk_eq(ctx, Helix_mk_bvnor(ctx, c5, c5), Helix_mk_bvnot(ctx, c5)),
        Helix_mk_eq(ctx, Helix_mk_bvxnor(ctx, c5, c5), Helix_mk_bvnot(ctx, Helix_mk_unsigned_int(ctx, 0, bv8))),
        Helix_mk_eq(ctx, Helix_mk_bvshl(ctx, c5, c1), c10)
    });
    check(Helix_is_well_sorted(ctx, e_ext), "bv bitwise/ext ops well-sorted");
    (void)Helix_mk_bvlshr(ctx, c10, c1);
    (void)Helix_mk_bvashr(ctx, c10, c1);
    (void)Helix_mk_bvudiv(ctx, c10, c5);
    (void)Helix_mk_bvsdiv(ctx, c10, c5);
    (void)Helix_mk_bvurem(ctx, c10, c5);
    (void)Helix_mk_bvsrem(ctx, c10, c5);
    (void)Helix_mk_bvsmod(ctx, c10, c5);
    (void)Helix_mk_bvneg(ctx, c5);
    (void)Helix_mk_bvsub(ctx, c10, c5);
    (void)Helix_mk_bvmul(ctx, c5, c1);
    (void)Helix_mk_bvult(ctx, c5, c10);
    (void)Helix_mk_bvslt(ctx, c5, c10);
    (void)Helix_mk_bvule(ctx, c5, c10);
    (void)Helix_mk_bvuge(ctx, c10, c5);
    (void)Helix_mk_bvsge(ctx, c10, c5);
    (void)Helix_mk_bvugt(ctx, c10, c5);
    (void)Helix_mk_bvsgt(ctx, c10, c5);
    (void)Helix_mk_bv2int(ctx, c5, false);
    (void)Helix_mk_int2bv(ctx, 8, Helix_mk_int(ctx, 5, Helix_mk_int_sort(ctx)));

    // Arrays (QF_ABV)
    Helix_sort arr_s = Helix_mk_array_sort(ctx, bv8, bv8);
    check(Helix_get_sort_kind(ctx, arr_s) == HELIX_ARRAY_SORT, "array sort kind");
    check(Helix_is_eq_sort(ctx, Helix_get_array_sort_domain(ctx, arr_s), bv8), "array dom");
    check(Helix_is_eq_sort(ctx, Helix_get_array_sort_range(ctx, arr_s), bv8), "array rng");
    Helix_ast base = Helix_mk_const_array(ctx, bv8, Helix_mk_unsigned_int(ctx, 0, bv8));
    Helix_ast arr1 = Helix_mk_store(ctx, base, a, b);
    Helix_ast arr2 = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "arr2"), arr_s);
    (void)Helix_mk_array_ext(ctx, arr1, arr2);

    Helix_solver s = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_ABV"));
    Helix_solver_assert(ctx, s, e_ops);
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_select(ctx, arr1, a), Helix_mk_unsigned_int(ctx, 10, bv8)));
    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "QF_ABV SAT");
    Helix_model m = Helix_solver_get_model(ctx, s);
    Helix_ast bv_val = NULL;
    check(Helix_model_eval(ctx, m, b, true, &bv_val), "eval bv b");
    uint64_t bi = 0;
    check(Helix_get_numeral_uint64(ctx, bv_val, &bi) && bi == 10, "b == 10");

    // Cross-solver isolation: create a QF_LIA solver on the SAME context!
    Helix_solver s_lia = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_LIA"));
    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_ast k = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "k"), int_s);
    Helix_solver_assert(ctx, s_lia, Helix_mk_eq(ctx, k, Helix_mk_int(ctx, 123, int_s)));
    check(Helix_solver_check(ctx, s_lia) == HELIX_L_TRUE, "secondary QF_LIA solver SAT");
    Helix_model m_lia = Helix_solver_get_model(ctx, s_lia);
    Helix_ast kv = NULL;
    check(Helix_model_eval(ctx, m_lia, k, true, &kv), "eval k in secondary solver");
    int ki = 0;
    check(Helix_get_numeral_int(ctx, kv, &ki) && ki == 123, "k == 123");

    Helix_del_context(ctx);
}

static void test_datatypes_quantifiers_and_subst(void) {
    Helix_context ctx = Helix_mk_context(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_sort int_s = Helix_mk_int_sort(ctx);

    // Tuple sort
    Helix_symbol fnames[2] = {Helix_mk_string_symbol(ctx, "fst"), Helix_mk_string_symbol(ctx, "snd")};
    Helix_sort fsorts[2] = {int_s, int_s};
    Helix_func_decl mk_pair = NULL;
    Helix_func_decl projs[2] = {NULL, NULL};
    Helix_sort pair_s = Helix_mk_tuple_sort(ctx, Helix_mk_string_symbol(ctx, "Pair"), 2, fnames, fsorts, &mk_pair, projs);
    check(Helix_get_sort_kind(ctx, pair_s) == HELIX_DATATYPE_SORT, "tuple is datatype");
    Helix_ast pargs[2] = {Helix_mk_int(ctx, 7, int_s), Helix_mk_int(ctx, 9, int_s)};
    Helix_ast pair_v = Helix_mk_app(ctx, mk_pair, 2, pargs);
    Helix_ast fst_arg[1] = {pair_v};
    Helix_ast fst_v = Helix_mk_app(ctx, projs[0], 1, fst_arg);

    // Enumeration sort
    Helix_symbol colors[3] = {
        Helix_mk_string_symbol(ctx, "Red"),
        Helix_mk_string_symbol(ctx, "Green"),
        Helix_mk_string_symbol(ctx, "Blue")
    };
    Helix_func_decl cdecls[3] = {NULL, NULL, NULL};
    Helix_func_decl tdecls[3] = {NULL, NULL, NULL};
    Helix_sort color_s = Helix_mk_enumeration_sort(ctx, Helix_mk_string_symbol(ctx, "Color"), 3, colors, cdecls, tdecls);
    check(Helix_get_sort_kind(ctx, color_s) == HELIX_DATATYPE_SORT, "enum is datatype");

    // Recursive datatype: IntList = nil | cons(head: Int, tail: IntList)
    Helix_constructor c_nil = Helix_mk_constructor(ctx, Helix_mk_string_symbol(ctx, "nil"),
                                                   Helix_mk_string_symbol(ctx, "is-nil"),
                                                   0, NULL, NULL, NULL);
    Helix_symbol cons_fields[2] = {Helix_mk_string_symbol(ctx, "head"), Helix_mk_string_symbol(ctx, "tail")};
    Helix_sort cons_sorts[2] = {int_s, NULL};
    unsigned cons_refs[2] = {0, 0};
    Helix_constructor c_cons = Helix_mk_constructor(ctx, Helix_mk_string_symbol(ctx, "cons"),
                                                    Helix_mk_string_symbol(ctx, "is-cons"),
                                                    2, cons_fields, cons_sorts, cons_refs);
    Helix_constructor ctors[2] = {c_nil, c_cons};
    Helix_sort list_s = Helix_mk_datatype(ctx, Helix_mk_string_symbol(ctx, "IntList"), 2, ctors);
    check(Helix_get_sort_kind(ctx, list_s) == HELIX_DATATYPE_SORT, "list is datatype");
    Helix_func_decl f_cons = NULL, t_cons = NULL, cons_accs[2] = {NULL, NULL};
    Helix_query_constructor(ctx, c_cons, 2, &f_cons, &t_cons, cons_accs);
    check(f_cons != NULL && t_cons != NULL && cons_accs[0] != NULL && cons_accs[1] != NULL, "query_constructor");
    Helix_del_constructor(ctx, c_nil);
    Helix_del_constructor(ctx, c_cons);

    // Invalid sort_ref in mk_datatypes must fail cleanly without leaving a zombie sort
    Helix_symbol bad_field = Helix_mk_string_symbol(ctx, "bf");
    Helix_sort bad_fsort = NULL;
    unsigned bad_ref = 99;
    Helix_constructor bad_ctor = Helix_mk_constructor(ctx, Helix_mk_string_symbol(ctx, "badc"),
                                                      Helix_mk_string_symbol(ctx, "is-badc"),
                                                      1, &bad_field, &bad_fsort, &bad_ref);
    check(Helix_mk_datatype(ctx, Helix_mk_string_symbol(ctx, "ZombieDT"), 1, &bad_ctor) == NULL,
          "invalid sort_ref rejected");
    check(Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "invalid sort_ref error code");
    Helix_context_reset_error_code(ctx);
    Helix_del_constructor(ctx, bad_ctor);

    // Mutually recursive datatypes: Tree / Forest
    Helix_symbol tree_fields[2] = {Helix_mk_string_symbol(ctx, "val"), Helix_mk_string_symbol(ctx, "kids")};
    Helix_sort tree_sorts[2] = {int_s, NULL};
    unsigned tree_refs[2] = {0, 1};
    Helix_constructor c_node = Helix_mk_constructor(ctx, Helix_mk_string_symbol(ctx, "node"),
                                                    Helix_mk_string_symbol(ctx, "is-node"),
                                                    2, tree_fields, tree_sorts, tree_refs);
    Helix_constructor c_fnil = Helix_mk_constructor(ctx, Helix_mk_string_symbol(ctx, "fnil"),
                                                    Helix_mk_string_symbol(ctx, "is-fnil"),
                                                    0, NULL, NULL, NULL);
    Helix_symbol for_fields[2] = {Helix_mk_string_symbol(ctx, "hd"), Helix_mk_string_symbol(ctx, "tl")};
    Helix_sort for_sorts[2] = {NULL, NULL};
    unsigned for_refs[2] = {0, 1};
    Helix_constructor c_fcons = Helix_mk_constructor(ctx, Helix_mk_string_symbol(ctx, "fcons"),
                                                     Helix_mk_string_symbol(ctx, "is-fcons"),
                                                     2, for_fields, for_sorts, for_refs);
    Helix_constructor_list clists[2] = {
        Helix_mk_constructor_list(ctx, 1, &c_node),
        Helix_mk_constructor_list(ctx, 2, (Helix_constructor[2]){c_fnil, c_fcons})
    };
    Helix_symbol mr_names[2] = {Helix_mk_string_symbol(ctx, "Tree"), Helix_mk_string_symbol(ctx, "Forest")};
    Helix_sort mr_sorts[2] = {NULL, NULL};
    Helix_mk_datatypes(ctx, 2, mr_names, mr_sorts, clists);
    check(Helix_get_error_code(ctx) == HELIX_OK && mr_sorts[0] != NULL && mr_sorts[1] != NULL,
          "mutually recursive datatypes ok");
    Helix_del_constructor_list(ctx, clists[0]);
    Helix_del_constructor_list(ctx, clists[1]);
    Helix_del_constructor(ctx, c_node);
    Helix_del_constructor(ctx, c_fnil);
    Helix_del_constructor(ctx, c_fcons);

    // is_quantifier_forall on a sort must return false with HELIX_OK
    check(!Helix_is_quantifier_forall(ctx, Helix_sort_to_ast(ctx, int_s)), "sort is not forall");
    check(Helix_get_error_code(ctx) == HELIX_OK, "is_quantifier_forall on sort leaves HELIX_OK");

    // Solve with tuple + enum
    Helix_solver s_dt = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "ALL"));
    Helix_ast col = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "col"), color_s);
    Helix_solver_assert(ctx, s_dt, Helix_mk_eq(ctx, fst_v, Helix_mk_int(ctx, 7, int_s)));
    check(Helix_get_error_code(ctx) == HELIX_OK, "DT assert 1 OK");
    Helix_solver_assert(ctx, s_dt, Helix_mk_eq(ctx, col, Helix_mk_app(ctx, cdecls[1], 0, NULL)));
    check(Helix_get_error_code(ctx) == HELIX_OK, "DT assert 2 OK");
    Helix_solver_assert(ctx, s_dt, Helix_mk_app(ctx, tdecls[1], 1, &col));
    check(Helix_get_error_code(ctx) == HELIX_OK, "DT assert 3 OK");
    check(Helix_solver_check(ctx, s_dt) == HELIX_L_TRUE, "DT tuple+enum SAT");

    // Quantifiers: de Bruijn and *_const + patterns
    Helix_sort u = Helix_mk_uninterpreted_sort(ctx, Helix_mk_string_symbol(ctx, "U"));
    Helix_func_decl f = Helix_mk_func_decl(ctx, Helix_mk_string_symbol(ctx, "f"), 1, &u, u);
    Helix_ast b0 = Helix_mk_bound(ctx, 0, u);
    Helix_ast fb0 = Helix_mk_app(ctx, f, 1, &b0);
    Helix_pattern pat = Helix_mk_pattern(ctx, 1, &fb0);
    Helix_symbol xsym = Helix_mk_string_symbol(ctx, "x");
    Helix_ast q_db = Helix_mk_forall(ctx, 0, 1, &pat, 1, &u, &xsym, Helix_mk_eq(ctx, fb0, b0));
    check(Helix_is_quantifier_forall(ctx, q_db), "de Bruijn forall");
    check(Helix_get_quantifier_num_bound(ctx, q_db) == 1, "quant num bound 1");
    check(Helix_is_eq_sort(ctx, Helix_get_quantifier_bound_sort(ctx, q_db, 0), u), "quant bound sort U");
    check(strcmp(Helix_get_symbol_string(ctx, Helix_get_quantifier_bound_name(ctx, q_db, 0)), "x") == 0, "quant bound name");
    check(Helix_get_quantifier_body(ctx, q_db) != NULL, "quant body non-null");
    check(Helix_pattern_to_ast(ctx, pat) != NULL, "pattern_to_ast");

    Helix_ast xc = Helix_mk_const(ctx, xsym, u);
    Helix_app bound[1] = {Helix_to_app(ctx, xc)};
    Helix_ast q_const = Helix_mk_exists_const(ctx, 0, 1, bound, 0, NULL,
                                              Helix_mk_not(ctx, Helix_mk_eq(ctx, Helix_mk_app(ctx, f, 1, &xc), xc)));
    check(Helix_is_quantifier_exists(ctx, q_const), "exists_const");

    Helix_solver s_q = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "UF"));
    Helix_solver_assert(ctx, s_q, q_db);
    check(Helix_get_error_code(ctx) == HELIX_OK, "quant assert 1 OK");
    Helix_solver_assert(ctx, s_q, q_const);
    check(Helix_get_error_code(ctx) == HELIX_OK, "quant assert 2 OK");
    check(Helix_solver_check(ctx, s_q) == HELIX_L_FALSE, "forall f(x)=x & exists f(x)!=x UNSAT");

    // 2-variable de Bruijn order check: decl_names=[a, b] => bound(0) is b, bound(1) is a
    Helix_sort real_s = Helix_mk_real_sort(ctx);
    Helix_sort db2_sorts[2] = {int_s, real_s};
    Helix_symbol db2_names[2] = {Helix_mk_string_symbol(ctx, "qa"), Helix_mk_string_symbol(ctx, "qb")};
    Helix_ast db2_body = Helix_mk_eq(ctx, Helix_mk_int2real(ctx, Helix_mk_bound(ctx, 1, int_s)),
                                     Helix_mk_bound(ctx, 0, real_s));
    Helix_ast q_db2 = Helix_mk_forall(ctx, 0, 0, NULL, 2, db2_sorts, db2_names, db2_body);
    check(q_db2 != NULL && Helix_get_error_code(ctx) == HELIX_OK, "2-var de Bruijn forall ok");
    check(Helix_is_eq_sort(ctx, Helix_get_quantifier_bound_sort(ctx, q_db2, 0), int_s), "db2 var 0 is Int");
    check(Helix_is_eq_sort(ctx, Helix_get_quantifier_bound_sort(ctx, q_db2, 1), real_s), "db2 var 1 is Real");
    // Non-Bool quantifier body rejected with HELIX_SORT_ERROR
    check(Helix_mk_forall(ctx, 0, 0, NULL, 1, &int_s, &xsym, Helix_mk_int(ctx, 1, int_s)) == NULL,
          "non-Bool quantifier body rejected");
    check(Helix_get_error_code(ctx) == HELIX_SORT_ERROR, "non-Bool quantifier body error code");
    Helix_context_reset_error_code(ctx);
    // Duplicate bound var rejected in *_const
    Helix_app dup_bound[2] = {Helix_to_app(ctx, xc), Helix_to_app(ctx, xc)};
    check(Helix_mk_forall_const(ctx, 0, 2, dup_bound, 0, NULL, Helix_mk_true(ctx)) == NULL,
          "duplicate bound var rejected");
    check(Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "duplicate bound var error code");
    Helix_context_reset_error_code(ctx);

    // Substitution & simplification
    Helix_ast c1 = Helix_mk_int(ctx, 1, int_s);
    Helix_ast c2 = Helix_mk_int(ctx, 2, int_s);
    Helix_ast x_i = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "xi"), int_s);
    Helix_ast add_x1 = Helix_mk_add(ctx, 2, (Helix_ast[2]){x_i, c1});
    Helix_ast subst_res = Helix_substitute(ctx, add_x1, 1, &x_i, &c2);
    Helix_ast simp_res = Helix_simplify(ctx, subst_res);
    int simp_i = 0;
    check(Helix_get_numeral_int(ctx, simp_res, &simp_i) && simp_i == 3, "simplify(2+1)==3");

    Helix_ast bv_var = Helix_mk_bound(ctx, 0, int_s);
    Helix_ast sv_res = Helix_substitute_vars(ctx, bv_var, 1, &c2);
    check(Helix_is_eq_ast(ctx, sv_res, c2), "substitute_vars");

    // Cross-context translate
    Helix_context ctx2 = Helix_mk_context(NULL);
    Helix_ast trans = Helix_translate(ctx, add_x1, ctx2);
    check(trans != NULL && Helix_is_well_sorted(ctx2, trans), "translate AST across contexts");
    check(strlen(Helix_ast_to_string(ctx2, trans)) > 0, "translated AST printable");
    Helix_del_context(ctx2);

    Helix_del_context(ctx);
}

static void test_cores_assumptions_proof_interp_parse(void) {
    Helix_config cfg = Helix_mk_config();
    Helix_set_param_value(cfg, "unsat_core", "true");
    Helix_set_param_value(cfg, "proof", "true");
    Helix_set_param_value(cfg, "interpolants", "true");
    Helix_context ctx = Helix_mk_context(cfg);
    Helix_del_config(cfg);
    Helix_set_error_handler(ctx, NULL);

    Helix_sort bool_s = Helix_mk_bool_sort(ctx);
    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_ast p = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "p"), bool_s);
    Helix_ast q = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "q"), bool_s);
    Helix_ast t1 = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "t1"), bool_s);
    Helix_ast t2 = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "t2"), bool_s);
    Helix_ast t3 = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "t3"), bool_s);

    Helix_solver s = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_LIA"));
    Helix_solver_assert_and_track(ctx, s, p, t1);
    Helix_solver_assert_and_track(ctx, s, Helix_mk_not(ctx, p), t2);
    Helix_solver_assert_and_track(ctx, s, q, t3);
    check(Helix_solver_check(ctx, s) == HELIX_L_FALSE, "tracked formula UNSAT");

    // Calling get_model on UNSAT must return NULL without leaking memory
    Helix_model bad_m = Helix_solver_get_model(ctx, s);
    check(bad_m == NULL && Helix_get_error_code(ctx) == HELIX_EXCEPTION, "get_model on UNSAT fails cleanly");
    Helix_context_reset_error_code(ctx);

    Helix_ast_vector core = Helix_solver_get_unsat_core(ctx, s);
    check(core != NULL && Helix_ast_vector_size(ctx, core) == 2, "unsat core size == 2");
    bool saw_t1 = false, saw_t2 = false;
    for (unsigned i = 0; i < Helix_ast_vector_size(ctx, core); ++i) {
        Helix_ast ce = Helix_ast_vector_get(ctx, core, i);
        if (Helix_is_eq_ast(ctx, ce, t1)) saw_t1 = true;
        if (Helix_is_eq_ast(ctx, ce, t2)) saw_t2 = true;
    }
    check(saw_t1 && saw_t2, "unsat core contains exact tracked literals t1 and t2");
    Helix_ast proof_ast = Helix_solver_get_proof(ctx, s);
    check(proof_ast != NULL, "proof AST non-null");
    check(strlen(Helix_solver_get_proof_string(ctx, s)) > 0, "proof string non-empty");

    // Unsat assumptions
    Helix_solver s2 = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_UF"));
    Helix_ast a = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "a"), bool_s);
    Helix_ast b = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "b"), bool_s);
    Helix_ast assumps[2] = {a, b};
    Helix_solver_assert(ctx, s2, Helix_mk_not(ctx, Helix_mk_and(ctx, 2, assumps)));
    check(Helix_solver_check_assumptions(ctx, s2, 2, assumps) == HELIX_L_FALSE, "assumptions UNSAT");
    Helix_ast_vector ua = Helix_solver_get_unsat_assumptions(ctx, s2);
    check(ua != NULL && Helix_ast_vector_size(ctx, ua) >= 1, "unsat assumptions non-empty");

    // Interpolants
    Helix_solver s3 = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_LIA"));
    Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "x"), int_s);
    Helix_ast y = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "y"), int_s);
    Helix_ast pa = Helix_mk_and(ctx, 2, (Helix_ast[2]){Helix_mk_ge(ctx, x, y), Helix_mk_ge(ctx, y, Helix_mk_int(ctx, 5, int_s))});
    Helix_ast pb = Helix_mk_le(ctx, x, Helix_mk_int(ctx, 3, int_s));
    Helix_ast parts[2] = {pa, pb};
    int starts[2] = {0, 1};
    Helix_solver_assert(ctx, s3, pa);
    Helix_solver_assert(ctx, s3, pb);
    check(Helix_solver_check(ctx, s3) == HELIX_L_FALSE, "interp formula UNSAT");
    Helix_ast_vector itps = Helix_solver_get_interpolants(ctx, s3, 2, parts, starts);
    check(itps != NULL && Helix_ast_vector_size(ctx, itps) == 1, "one interpolant returned");

    // Parse standalone + from_string + to_string
    Helix_ast_vector parsed = Helix_parse_smtlib2_string(ctx,
        "(declare-const z Int) (assert (> z 0)) (assert (< z 10))");
    check(parsed != NULL && Helix_ast_vector_size(ctx, parsed) == 2, "parsed 2 assertions");

    Helix_solver s4 = Helix_mk_solver(ctx);
    Helix_solver_from_string(ctx, s4, "(set-logic QF_UF) (declare-sort SU 0) (declare-const wu SU) (assert (= wu wu))");
    check(Helix_solver_check(ctx, s4) == HELIX_L_TRUE, "from_string SAT");
    const char* s4_str = Helix_solver_to_string(ctx, s4);
    check(strstr(s4_str, "set-logic QF_UF") != NULL, "to_string contains set-logic QF_UF");
    check(strstr(s4_str, "declare-sort SU 0") != NULL, "to_string contains declare-sort SU 0");
    check(strstr(s4_str, "declare-fun wu") != NULL, "to_string contains wu");
    check(Helix_ast_vector_size(ctx, Helix_solver_get_assertions(ctx, s4)) == 1, "1 assertion");
    Helix_solver s5 = Helix_mk_solver(ctx);
    Helix_solver_from_string(ctx, s5, s4_str);
    check(Helix_get_error_code(ctx) == HELIX_OK && Helix_solver_check(ctx, s5) == HELIX_L_TRUE,
          "to_string round-trips through from_string");

    Helix_del_context(ctx);
}

typedef struct {
    Helix_context ctx;
    Helix_optimize opt;
    Helix_model model;
    Helix_ast var;
    Helix_ast cap;
    int calls;
} CModelCbState;

static void c_opt_model_eh(void* p) {
    CModelCbState* st = (CModelCbState*)p;
    st->calls++;
    Helix_ast ev = NULL;
    int64_t val = 0;
    if (Helix_model_eval(st->ctx, st->model, st->var, true, &ev) &&
        Helix_get_numeral_int64(st->ctx, ev, &val) && val > 5) {
        Helix_optimize_assert(st->ctx, st->opt, Helix_mk_le(st->ctx, st->var, st->cap));
    }
}

static void test_optimize_c_api(void) {
    Helix_context ctx = Helix_mk_context_rc(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_sort bool_s = Helix_mk_bool_sort(ctx);
    Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "x"), int_s);
    Helix_inc_ref(ctx, x);
    Helix_ast p = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "p"), bool_s);
    Helix_inc_ref(ctx, p);
    Helix_ast q = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "q"), bool_s);
    Helix_inc_ref(ctx, q);

    Helix_optimize opt = Helix_mk_optimize(ctx);
    Helix_optimize_inc_ref(ctx, opt);
    check(Helix_optimize_get_param_descrs(ctx, opt) != NULL, "opt param_descrs");
    check(strlen(Helix_optimize_get_help(ctx, opt)) > 0, "opt help");

    Helix_ast c10 = Helix_mk_int(ctx, 10, int_s);
    Helix_inc_ref(ctx, c10);
    Helix_optimize_assert(ctx, opt, Helix_mk_le(ctx, x, c10));
    unsigned hx = Helix_optimize_maximize(ctx, opt, x);
    check(Helix_optimize_check(ctx, opt, 0, NULL) == HELIX_L_TRUE, "opt check SAT");
    Helix_ast up = Helix_optimize_get_upper(ctx, opt, hx);
    Helix_ast lo = Helix_optimize_get_lower(ctx, opt, hx);
    int64_t upv = 0, lov = 0;
    check(Helix_get_numeral_int64(ctx, up, &upv) && upv == 10, "opt upper == 10");
    check(Helix_get_numeral_int64(ctx, lo, &lov) && lov == 10, "opt lower == 10");
    Helix_ast_vector lvec = Helix_optimize_get_lower_as_vector(ctx, opt, hx);
    Helix_ast_vector uvec = Helix_optimize_get_upper_as_vector(ctx, opt, hx);
    Helix_ast_vector_inc_ref(ctx, lvec);
    Helix_ast_vector_inc_ref(ctx, uvec);
    check(Helix_ast_vector_size(ctx, lvec) == 3 && Helix_ast_vector_size(ctx, uvec) == 3, "opt vector len 3");
    Helix_ast_vector_dec_ref(ctx, lvec);
    Helix_ast_vector_dec_ref(ctx, uvec);
    Helix_model m = Helix_optimize_get_model(ctx, opt);
    Helix_model_inc_ref(ctx, m);
    Helix_ast xv = NULL;
    check(Helix_model_eval(ctx, m, x, true, &xv), "opt model eval x");
    int64_t xmi = 0;
    check(Helix_get_numeral_int64(ctx, xv, &xmi) && xmi == 10, "opt model x == 10");
    Helix_model_dec_ref(ctx, m);

    Helix_optimize_push(ctx, opt);
    Helix_ast t1 = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "t1"), bool_s);
    Helix_inc_ref(ctx, t1);
    Helix_ast c20 = Helix_mk_int(ctx, 20, int_s);
    Helix_inc_ref(ctx, c20);
    Helix_optimize_assert_and_track(ctx, opt, Helix_mk_ge(ctx, x, c20), t1);
    check(Helix_optimize_check(ctx, opt, 0, NULL) == HELIX_L_FALSE, "opt tracked UNSAT");
    Helix_ast_vector core = Helix_optimize_get_unsat_core(ctx, opt);
    Helix_ast_vector_inc_ref(ctx, core);
    check(Helix_ast_vector_size(ctx, core) == 1, "opt core size 1");
    Helix_ast_vector_dec_ref(ctx, core);
    Helix_optimize_pop(ctx, opt);
    Helix_dec_ref(ctx, t1);
    Helix_dec_ref(ctx, c20);

    // Soft constraint + translate across contexts.
    unsigned hs = Helix_optimize_assert_soft(ctx, opt, p, "3", Helix_mk_string_symbol(ctx, "g"));
    (void)Helix_optimize_assert_soft(ctx, opt, q, "5", Helix_mk_string_symbol(ctx, "g"));
    Helix_ast pq[2] = {p, q};
    Helix_optimize_assert(ctx, opt, Helix_mk_not(ctx, Helix_mk_and(ctx, 2, pq)));
    check(Helix_optimize_check(ctx, opt, 0, NULL) == HELIX_L_TRUE, "opt soft SAT");
    int64_t cost = 0;
    check(Helix_get_numeral_int64(ctx, Helix_optimize_get_upper(ctx, opt, hs), &cost) && cost == 3, "opt soft cost 3");

    Helix_stats st = Helix_optimize_get_statistics(ctx, opt);
    Helix_stats_inc_ref(ctx, st);
    check(Helix_stats_size(ctx, st) >= 2, "opt stats size");
    Helix_stats_dec_ref(ctx, st);
    check(strlen(Helix_optimize_to_string(ctx, opt)) > 0, "opt to_string");
    Helix_ast_vector asserts_v = Helix_optimize_get_assertions(ctx, opt);
    Helix_ast_vector objs_v = Helix_optimize_get_objectives(ctx, opt);
    Helix_ast_vector_inc_ref(ctx, asserts_v);
    Helix_ast_vector_inc_ref(ctx, objs_v);
    check(Helix_ast_vector_size(ctx, asserts_v) == 2 && Helix_ast_vector_size(ctx, objs_v) == 2, "opt asserts/objs size");
    Helix_ast_vector_dec_ref(ctx, asserts_v);
    Helix_ast_vector_dec_ref(ctx, objs_v);

    Helix_context dst = Helix_mk_context_rc(NULL);
    Helix_set_error_handler(dst, NULL);
    Helix_optimize opt2 = Helix_optimize_translate(ctx, opt, dst);
    Helix_optimize_inc_ref(dst, opt2);
    check(Helix_optimize_check(dst, opt2, 0, NULL) == HELIX_L_TRUE, "translated opt SAT");
    int64_t cost2 = 0;
    check(Helix_get_numeral_int64(dst, Helix_optimize_get_upper(dst, opt2, hs), &cost2) && cost2 == 3,
          "translated opt soft cost 3");
    Helix_optimize_dec_ref(dst, opt2);

    Helix_optimize opt_str = Helix_mk_optimize(dst);
    Helix_optimize_inc_ref(dst, opt_str);
    Helix_optimize_from_string(dst, opt_str,
        "(set-logic QF_LIA) (declare-const k Int) (assert (<= k 7)) (maximize k) (check-sat) (get-objectives)");
    check(Helix_get_error_code(dst) == HELIX_OK, "opt from_string OK");
    check(Helix_optimize_check(dst, opt_str, 0, NULL) == HELIX_L_TRUE, "opt from_string SAT");
    int64_t kv = 0;
    check(Helix_get_numeral_int64(dst, Helix_optimize_get_upper(dst, opt_str, 0), &kv) && kv == 7, "opt from_string max 7");
    Helix_optimize_dec_ref(dst, opt_str);

    // Box per-objective model + from_string (set-option :opt.priority box)
    Helix_optimize opt_box = Helix_mk_optimize(dst);
    Helix_optimize_inc_ref(dst, opt_box);
    Helix_optimize_from_string(dst, opt_box,
        "(set-option :opt.priority box)\n"
        "(declare-const bx Int) (declare-const by Int)\n"
        "(assert (>= bx 0)) (assert (>= by 0)) (assert (<= (+ bx by) 8))\n"
        "(maximize bx) (maximize by)\n");
    check(Helix_get_error_code(dst) == HELIX_OK, "opt box from_string OK");
    check(Helix_optimize_check(dst, opt_box, 0, NULL) == HELIX_L_TRUE, "opt box SAT");
    Helix_model bm0 = Helix_optimize_get_box_model(dst, opt_box, 0);
    Helix_model bm1 = Helix_optimize_get_box_model(dst, opt_box, 1);
    Helix_model_inc_ref(dst, bm0);
    Helix_model_inc_ref(dst, bm1);
    Helix_ast bx = Helix_mk_const(dst, Helix_mk_string_symbol(dst, "bx"), Helix_mk_int_sort(dst));
    Helix_ast by = Helix_mk_const(dst, Helix_mk_string_symbol(dst, "by"), Helix_mk_int_sort(dst));
    Helix_inc_ref(dst, bx);
    Helix_inc_ref(dst, by);
    Helix_ast ev0 = NULL, ev1 = NULL;
    int64_t bvx = 0, bvy = 0;
    check(Helix_model_eval(dst, bm0, bx, true, &ev0) && Helix_get_numeral_int64(dst, ev0, &bvx) && bvx == 8,
          "opt box_model(0) bx == 8");
    check(Helix_model_eval(dst, bm1, by, true, &ev1) && Helix_get_numeral_int64(dst, ev1, &bvy) && bvy == 8,
          "opt box_model(1) by == 8");
    Helix_dec_ref(dst, by);
    Helix_dec_ref(dst, bx);
    Helix_model_dec_ref(dst, bm1);
    Helix_model_dec_ref(dst, bm0);
    Helix_optimize_dec_ref(dst, opt_box);

    // from_string auto-detecting WCNF, OPB, and LP
    Helix_optimize opt_lp = Helix_mk_optimize(dst);
    Helix_optimize_inc_ref(dst, opt_lp);
    Helix_optimize_from_string(dst, opt_lp,
        "Maximize\n 2 lx + ly\nSubject To\n lx + ly <= 5\nBounds\n lx <= 3\nGenerals\n lx\nEnd\n");
    check(Helix_get_error_code(dst) == HELIX_OK, "opt LP from_string OK");
    check(Helix_optimize_check(dst, opt_lp, 0, NULL) == HELIX_L_TRUE, "opt LP SAT");
    int64_t lpv = 0;
    check(Helix_get_numeral_int64(dst, Helix_optimize_get_upper(dst, opt_lp, 0), &lpv) && lpv == 8,
          "opt LP max == 8");
    Helix_optimize_dec_ref(dst, opt_lp);

    Helix_optimize opt_opb = Helix_mk_optimize(dst);
    Helix_optimize_inc_ref(dst, opt_opb);
    Helix_optimize_from_string(dst, opt_opb,
        "min: 3 ox1 +5 ox2 ;\n1 ox1 +1 ox2 >= 1 ;\n");
    check(Helix_get_error_code(dst) == HELIX_OK, "opt OPB from_string OK");
    check(Helix_optimize_check(dst, opt_opb, 0, NULL) == HELIX_L_TRUE, "opt OPB SAT");
    int64_t opbv = 0;
    check(Helix_get_numeral_int64(dst, Helix_optimize_get_lower(dst, opt_opb, 0), &opbv) && opbv == 3,
          "opt OPB min == 3");
    Helix_optimize_dec_ref(dst, opt_opb);

    // Helix_optimize_register_model_eh with dynamic constraint injection
    Helix_optimize opt_cb = Helix_mk_optimize(dst);
    Helix_optimize_inc_ref(dst, opt_cb);
    Helix_sort di = Helix_mk_int_sort(dst);
    Helix_ast cbv = Helix_mk_const(dst, Helix_mk_string_symbol(dst, "c_cbv"), di);
    Helix_ast c0 = Helix_mk_int(dst, 0, di);
    Helix_ast c5 = Helix_mk_int(dst, 5, di);
    Helix_ast c9 = Helix_mk_int(dst, 9, di);
    Helix_inc_ref(dst, cbv);
    Helix_inc_ref(dst, c0);
    Helix_inc_ref(dst, c5);
    Helix_inc_ref(dst, c9);
    Helix_optimize_assert(dst, opt_cb, Helix_mk_ge(dst, cbv, c0));
    Helix_optimize_assert(dst, opt_cb, Helix_mk_le(dst, cbv, c9));
    unsigned hcb = Helix_optimize_maximize(dst, opt_cb, cbv);
    Helix_model cb_mdl = Helix_mk_model(dst);
    Helix_model_inc_ref(dst, cb_mdl);
    CModelCbState cbst = {dst, opt_cb, cb_mdl, cbv, c5, 0};
    Helix_optimize_register_model_eh(dst, opt_cb, cb_mdl, &cbst, c_opt_model_eh);
    check(Helix_optimize_check(dst, opt_cb, 0, NULL) == HELIX_L_TRUE, "opt C model_eh SAT");
    int64_t cb_opt = 0;
    check(cbst.calls >= 1 &&
          Helix_get_numeral_int64(dst, Helix_optimize_get_upper(dst, opt_cb, hcb), &cb_opt) &&
          cb_opt == 5, "opt C model_eh dynamic cut == 5");
    Helix_optimize_register_model_eh(dst, opt_cb, NULL, NULL, NULL);
    Helix_model_dec_ref(dst, cb_mdl);
    Helix_dec_ref(dst, c9);
    Helix_dec_ref(dst, c5);
    Helix_dec_ref(dst, c0);
    Helix_dec_ref(dst, cbv);
    Helix_optimize_dec_ref(dst, opt_cb);

    Helix_del_context(dst);

    Helix_optimize_dec_ref(ctx, opt);
    Helix_dec_ref(ctx, c10);
    Helix_dec_ref(ctx, q);
    Helix_dec_ref(ctx, p);
    Helix_dec_ref(ctx, x);
    Helix_del_context(ctx);
}

static void test_fp_c_api(void) {
    Helix_context ctx = Helix_mk_context(NULL);
    Helix_set_error_handler(ctx, NULL);

    // Sorts & width inspection
    Helix_sort rm_s = Helix_mk_fpa_rounding_mode_sort(ctx);
    Helix_sort fp16 = Helix_mk_fpa_sort_16(ctx);
    Helix_sort fp32 = Helix_mk_fpa_sort_32(ctx);
    Helix_sort fp64 = Helix_mk_fpa_sort_64(ctx);
    Helix_sort fp128 = Helix_mk_fpa_sort_128(ctx);
    Helix_sort fp_custom = Helix_mk_fpa_sort(ctx, 3, 5);
    check(Helix_get_sort_kind(ctx, rm_s) == HELIX_ROUNDING_MODE_SORT, "rm sort kind");
    check(Helix_get_sort_kind(ctx, fp16) == HELIX_FLOATING_POINT_SORT, "fp16 sort kind");
    check(Helix_fpa_get_ebits(ctx, fp16) == 5 && Helix_fpa_get_sbits(ctx, fp16) == 11, "fp16 dims");
    check(Helix_fpa_get_ebits(ctx, fp32) == 8 && Helix_fpa_get_sbits(ctx, fp32) == 24, "fp32 dims");
    check(Helix_fpa_get_ebits(ctx, fp64) == 11 && Helix_fpa_get_sbits(ctx, fp64) == 53, "fp64 dims");
    check(Helix_fpa_get_ebits(ctx, fp128) == 15 && Helix_fpa_get_sbits(ctx, fp128) == 113, "fp128 dims");
    check(Helix_fpa_get_ebits(ctx, fp_custom) == 3 && Helix_fpa_get_sbits(ctx, fp_custom) == 5, "fp35 dims");

    // Invalid sort rejected cleanly
    check(Helix_mk_fpa_sort(ctx, 1, 5) == NULL && Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "invalid eb=1 rejected");
    Helix_context_reset_error_code(ctx);

    // Rounding modes & special numerals
    Helix_ast rne = Helix_mk_fpa_rne(ctx);
    Helix_ast rtz = Helix_mk_fpa_rtz(ctx);
    Helix_ast nan32 = Helix_mk_fpa_nan(ctx, fp32);
    Helix_ast pinf32 = Helix_mk_fpa_inf(ctx, fp32, false);
    Helix_ast ninf32 = Helix_mk_fpa_inf(ctx, fp32, true);
    Helix_ast pz32 = Helix_mk_fpa_zero(ctx, fp32, false);
    Helix_ast nz32 = Helix_mk_fpa_zero(ctx, fp32, true);
    check(Helix_fpa_is_numeral_nan(ctx, nan32), "is_numeral_nan");
    check(Helix_fpa_is_numeral_inf(ctx, pinf32) && Helix_fpa_is_numeral_positive(ctx, pinf32), "+oo");
    check(Helix_fpa_is_numeral_inf(ctx, ninf32) && Helix_fpa_is_numeral_negative(ctx, ninf32), "-oo");
    check(Helix_fpa_is_numeral_zero(ctx, pz32) && Helix_fpa_is_numeral_positive(ctx, pz32), "+zero");
    check(Helix_fpa_is_numeral_zero(ctx, nz32) && Helix_fpa_is_numeral_negative(ctx, nz32), "-zero");

    // Numeral creation & inspection
    Helix_ast f_2_5 = Helix_mk_fpa_numeral_float(ctx, 2.5f, fp32);
    check(Helix_fpa_is_numeral_normal(ctx, f_2_5) && Helix_fpa_is_numeral_positive(ctx, f_2_5), "2.5 normal+");
    int sgn = -1;
    int64_t uexp = 0, bexp = 0;
    uint64_t sig_u = 0;
    check(Helix_fpa_get_numeral_sign(ctx, f_2_5, &sgn) && sgn == 0, "2.5 sign == 0");
    check(Helix_fpa_get_numeral_exponent_int64(ctx, f_2_5, &uexp, false) && uexp == 1, "2.5 unbiased exp == 1");
    check(Helix_fpa_get_numeral_exponent_int64(ctx, f_2_5, &bexp, true) && bexp == 128, "2.5 biased exp == 128");
    check(Helix_fpa_get_numeral_significand_uint64(ctx, f_2_5, &sig_u) && sig_u == (1ULL << 21), "2.5 sig == 2^21");
    check(Helix_get_numeral_double(ctx, f_2_5) == 2.5, "get_numeral_double(2.5f) == 2.5");

    Helix_ast ieee_bv = Helix_fpa_get_numeral_ieee_bv(ctx, f_2_5);
    uint64_t bv_u64 = 0;
    check(Helix_get_numeral_uint64(ctx, ieee_bv, &bv_u64) && bv_u64 == 0x40200000ULL, "2.5f IEEE bits == 0x40200000");

    // Solve arithmetic, conversions, and evaluate model
    Helix_solver s = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_BVFP"));
    Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "x"), fp16);
    Helix_ast y = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "y"), fp16);
    Helix_ast v1_5 = Helix_mk_fpa_numeral_double(ctx, 1.5, fp16);
    Helix_ast v4_0 = Helix_mk_fpa_numeral_int(ctx, 4, fp16);
    Helix_solver_assert(ctx, s, Helix_mk_fpa_eq(ctx, Helix_mk_fpa_add(ctx, rne, x, v1_5), v4_0));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, y, Helix_mk_fpa_neg(ctx, x)));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_fpa_to_sbv(ctx, rtz, x, 8), Helix_mk_int(ctx, 2, Helix_mk_bv_sort(ctx, 8))));
    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "C API QF_BVFP SAT");

    Helix_model m = Helix_solver_get_model(ctx, s);
    check(m != NULL, "C API FP model non-null");
    Helix_ast xv = NULL, yv = NULL;
    check(Helix_model_eval(ctx, m, x, true, &xv) && xv != NULL, "eval x");
    check(Helix_model_eval(ctx, m, y, true, &yv) && yv != NULL, "eval y");
    check(Helix_get_numeral_double(ctx, xv) == 2.5, "model x == 2.5");
    check(Helix_get_numeral_double(ctx, yv) == -2.5, "model y == -2.5");

    // Cross-context translate of FP expression and numeral
    Helix_context ctx2 = Helix_mk_context(NULL);
    Helix_ast x_tr = Helix_translate(ctx, Helix_mk_fpa_add(ctx, rne, x, v1_5), ctx2);
    check(x_tr != NULL && Helix_is_well_sorted(ctx2, x_tr), "translate FP expr across contexts");
    Helix_ast xv_tr = Helix_translate(ctx, xv, ctx2);
    check(xv_tr != NULL && Helix_get_numeral_double(ctx2, xv_tr) == 2.5, "translate FP numeral across contexts");
    Helix_del_context(ctx2);

    // Edge cases: subnormal/zero/NaN/Inf unbiased exponents, strict to_fp sort checks, extreme numerals
    Helix_ast sub32 = Helix_mk_numeral(ctx, "1p-149", fp32);
    check(sub32 != NULL && Helix_fpa_is_numeral_subnormal(ctx, sub32), "1p-149 is Float32 subnormal");
    int64_t sub_uexp = 0, z_uexp = 99, nan_uexp = 99;
    check(Helix_fpa_get_numeral_exponent_int64(ctx, sub32, &sub_uexp, false) && sub_uexp == -126,
          "Float32 subnormal unbiased exp == -126");
    check(Helix_fpa_get_numeral_exponent_int64(ctx, pz32, &z_uexp, false) && z_uexp == 0,
          "Float32 zero unbiased exp == 0");
    check(!Helix_fpa_get_numeral_exponent_int64(ctx, nan32, &nan_uexp, false),
          "Float32 NaN unbiased exp returns false");
    check(!Helix_fpa_get_numeral_exponent_int64(ctx, pinf32, &nan_uexp, false),
          "Float32 +oo unbiased exp returns false");

    // Wide-exponent format numeral & INT64_MIN exponent safety
    Helix_sort fp58 = Helix_mk_fpa_sort(ctx, 58, 24);
    Helix_ast big58 = Helix_mk_numeral(ctx, "1p2000000", fp58);
    check(big58 != NULL && Helix_fpa_is_numeral_normal(ctx, big58), "1p2000000 is normal in FPSort(58,24)");
    Helix_ast tiny32 = Helix_mk_numeral(ctx, "1p-9223372036854775808", fp32);
    check(tiny32 != NULL && Helix_fpa_is_numeral_zero(ctx, tiny32), "INT64_MIN p-exp underflows safely");

    // Strict sort checks on Helix_mk_fpa_to_fp_* & out-of-range Helix_mk_fpa_numeral_int64_uint64
    Helix_ast bv32 = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "bv32"), Helix_mk_bv_sort(ctx, 32));
    Helix_ast rvar = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "rvar"), Helix_mk_real_sort(ctx));
    check(Helix_mk_fpa_to_fp_real(ctx, rne, bv32, fp32) == NULL && Helix_get_error_code(ctx) == HELIX_SORT_ERROR,
          "to_fp_real rejects BitVec");
    Helix_context_reset_error_code(ctx);
    check(Helix_mk_fpa_to_fp_signed(ctx, rne, rvar, fp32) == NULL && Helix_get_error_code(ctx) == HELIX_SORT_ERROR,
          "to_fp_signed rejects Real");
    Helix_context_reset_error_code(ctx);
    check(Helix_mk_fpa_to_fp_float(ctx, rne, rvar, fp32) == NULL && Helix_get_error_code(ctx) == HELIX_SORT_ERROR,
          "to_fp_float rejects Real");
    Helix_context_reset_error_code(ctx);
    check(Helix_mk_fpa_numeral_int64_uint64(ctx, false, 9999, 0, fp32) == NULL &&
          Helix_get_error_code(ctx) == HELIX_INVALID_ARG,
          "out-of-range exp rejected in mk_fpa_numeral_int64_uint64");
    Helix_context_reset_error_code(ctx);

    Helix_del_context(ctx);
}

static void test_fixedpoint_c_api(void) {
    Helix_context ctx = Helix_mk_context_rc(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_fixedpoint fp = Helix_mk_fixedpoint(ctx);
    Helix_fixedpoint_inc_ref(ctx, fp);
    check(Helix_get_error_code(ctx) == HELIX_OK && fp != NULL, "mk_fixedpoint OK");

    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_sort bool_s = Helix_mk_bool_sort(ctx);
    Helix_sort dom[1] = {int_s};
    Helix_func_decl P = Helix_mk_func_decl(ctx, Helix_mk_string_symbol(ctx, "P"), 1, dom, bool_s);
    Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, P));
    Helix_fixedpoint_register_relation(ctx, fp, P);

    // Add fact P(0) using unsigned args
    unsigned f0[1] = {0};
    Helix_fixedpoint_add_fact(ctx, fp, P, 1, f0);
    check(Helix_get_error_code(ctx) == HELIX_OK, "fp add_fact OK");

    // Add inductive rule: forall x. P(x) => P(x + 1)
    Helix_ast x = Helix_mk_bound(ctx, 0, int_s);
    Helix_inc_ref(ctx, x);
    Helix_ast one = Helix_mk_int(ctx, 1, int_s);
    Helix_ast zero = Helix_mk_int(ctx, 0, int_s);
    Helix_inc_ref(ctx, one);
    Helix_inc_ref(ctx, zero);
    Helix_ast add_args[2] = {x, one};
    Helix_ast xp1 = Helix_mk_add(ctx, 2, add_args);
    Helix_ast px = Helix_mk_app(ctx, P, 1, &x);
    Helix_ast pxp1 = Helix_mk_app(ctx, P, 1, &xp1);
    Helix_ast body = Helix_mk_implies(ctx, px, pxp1);
    Helix_symbol xsym = Helix_mk_string_symbol(ctx, "x");
    Helix_ast rule = Helix_mk_forall(ctx, 0, 0, NULL, 1, &int_s, &xsym, body);
    Helix_inc_ref(ctx, rule);
    Helix_fixedpoint_add_rule(ctx, fp, rule, Helix_mk_string_symbol(ctx, "step"));
    check(Helix_get_error_code(ctx) == HELIX_OK, "fp add_rule OK");

    // Query: exists x. P(x) /\ x < 0 -> UNSAT (safe!)
    Helix_ast qconj_a[2] = {px, Helix_mk_lt(ctx, x, zero)};
    Helix_ast qneg = Helix_mk_exists(ctx, 0, 0, NULL, 1, &int_s, &xsym, Helix_mk_and(ctx, 2, qconj_a));
    Helix_inc_ref(ctx, qneg);
    check(Helix_fixedpoint_query(ctx, fp, qneg) == HELIX_L_FALSE, "fp safe query UNSAT");

    // Inspect invariant via get_cover_delta(-1, P) & get_answer
    Helix_ast inv = Helix_fixedpoint_get_cover_delta(ctx, fp, -1, P);
    Helix_ast ans = Helix_fixedpoint_get_answer(ctx, fp);
    check(inv != NULL && ans != NULL, "fp cover_delta and answer non-null");
    Helix_inc_ref(ctx, inv);
    Helix_inc_ref(ctx, ans);

    // Substitute Var(0) -> -3 in inv: must evaluate UNSAT when asserted (i.e. inv(-3) is false!)
    Helix_ast m3 = Helix_mk_int(ctx, -3, int_s);
    Helix_inc_ref(ctx, m3);
    Helix_ast inv_m3 = Helix_substitute_vars(ctx, inv, 1, &m3);
    Helix_inc_ref(ctx, inv_m3);
    Helix_solver chk = Helix_mk_solver(ctx);
    Helix_solver_inc_ref(ctx, chk);
    Helix_solver_assert(ctx, chk, inv_m3);
    check(Helix_solver_check(ctx, chk) == HELIX_L_FALSE, "fp cover_delta excludes x=-3");
    Helix_solver_dec_ref(ctx, chk);
    Helix_dec_ref(ctx, inv_m3);
    Helix_dec_ref(ctx, m3);

    // Push bad fact P(-5) using add_fact_ast -> query becomes SAT (derivable!)
    Helix_fixedpoint_push(ctx, fp);
    Helix_ast m5 = Helix_mk_int(ctx, -5, int_s);
    Helix_inc_ref(ctx, m5);
    Helix_fixedpoint_add_fact_ast(ctx, fp, P, 1, &m5);
    check(Helix_fixedpoint_query(ctx, fp, qneg) == HELIX_L_TRUE, "fp pushed bad fact query SAT");
    Helix_dec_ref(ctx, m5);
    Helix_fixedpoint_pop(ctx, fp);

    // Popped back to safe!
    check(Helix_fixedpoint_query(ctx, fp, qneg) == HELIX_L_FALSE, "fp popped back to UNSAT");

    // Inspect rules, stats, params, help, to_string
    Helix_ast_vector rvec = Helix_fixedpoint_get_rules(ctx, fp);
    Helix_ast_vector_inc_ref(ctx, rvec);
    check(Helix_ast_vector_size(ctx, rvec) == 2, "fp rules size == 2");
    Helix_ast_vector_dec_ref(ctx, rvec);

    Helix_params prm = Helix_mk_params(ctx);
    Helix_params_inc_ref(ctx, prm);
    Helix_params_set_symbol(ctx, prm, Helix_mk_string_symbol(ctx, "engine"), Helix_mk_string_symbol(ctx, "spacer"));
    Helix_fixedpoint_set_params(ctx, fp, prm);
    check(Helix_fixedpoint_query(ctx, fp, qneg) == HELIX_L_FALSE, "fp spacer engine query UNSAT");
    Helix_params_dec_ref(ctx, prm);

    Helix_param_descrs pd = Helix_fixedpoint_get_param_descrs(ctx, fp);
    Helix_param_descrs_inc_ref(ctx, pd);
    check(Helix_param_descrs_size(ctx, pd) >= 6, "fp param_descrs non-empty");
    Helix_param_descrs_dec_ref(ctx, pd);

    Helix_stats st = Helix_fixedpoint_get_statistics(ctx, fp);
    Helix_stats_inc_ref(ctx, st);
    check(Helix_stats_size(ctx, st) >= 4, "fp stats non-empty");
    Helix_stats_dec_ref(ctx, st);

    check(Helix_fixedpoint_get_help(ctx, fp)[0] != '\0', "fp help non-empty");
    check(Helix_fixedpoint_to_string(ctx, fp, 0, NULL)[0] != '\0', "fp to_string non-empty");

    // Parse Fixedpoint script with declare-rel / declare-var / rule / query
    Helix_fixedpoint fp2 = Helix_mk_fixedpoint(ctx);
    Helix_fixedpoint_inc_ref(ctx, fp2);
    Helix_ast_vector qs = Helix_fixedpoint_from_string(ctx, fp2,
        "(declare-rel R (Int))\n"
        "(declare-var n Int)\n"
        "(rule (R 0))\n"
        "(rule (=> (and (R n) (< n 5)) (R (+ n 1))))\n"
        "(query (and (R n) (= n 3)))\n");
    Helix_ast_vector_inc_ref(ctx, qs);
    check(Helix_get_error_code(ctx) == HELIX_OK && Helix_ast_vector_size(ctx, qs) == 1,
          "fp from_string parsed 1 query");
    check(Helix_fixedpoint_query(ctx, fp2, Helix_ast_vector_get(ctx, qs, 0)) == HELIX_L_TRUE,
          "fp from_string query reachable SAT");
    Helix_ast_vector_dec_ref(ctx, qs);
    Helix_fixedpoint_dec_ref(ctx, fp2);

    // Arity mismatch error check
    unsigned bad_args[2] = {0, 1};
    Helix_fixedpoint_add_fact(ctx, fp, P, 2, bad_args);
    check(Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "fp add_fact arity mismatch error");
    Helix_context_reset_error_code(ctx);

    // Test update_rule, query_relations (>1 rel), add_cover, get_num_levels, get_cover_delta(1, ...)
    {
        Helix_fixedpoint fp3 = Helix_mk_fixedpoint(ctx);
        Helix_fixedpoint_inc_ref(ctx, fp3);
        Helix_func_decl A = Helix_mk_func_decl(ctx, Helix_mk_string_symbol(ctx, "RelA"), 1, dom, bool_s);
        Helix_func_decl B = Helix_mk_func_decl(ctx, Helix_mk_string_symbol(ctx, "RelB"), 1, dom, bool_s);
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, A));
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, B));
        Helix_fixedpoint_register_relation(ctx, fp3, A);
        Helix_fixedpoint_register_relation(ctx, fp3, B);

        Helix_ast a0 = Helix_mk_app(ctx, A, 1, &zero);
        Helix_ast b1 = Helix_mk_app(ctx, B, 1, &one);
        Helix_inc_ref(ctx, a0);
        Helix_inc_ref(ctx, b1);

        Helix_fixedpoint_add_rule(ctx, fp3, a0, Helix_mk_string_symbol(ctx, "r_init"));
        Helix_func_decl qrels[2] = {A, B};
        check(Helix_fixedpoint_query_relations(ctx, fp3, 2, qrels) == HELIX_L_TRUE,
              "fp query_relations (2 rels) SAT via RelA");

        // update_rule replaces r_init with B(1) instead of A(0)
        Helix_fixedpoint_update_rule(ctx, fp3, b1, Helix_mk_string_symbol(ctx, "r_init"));
        Helix_func_decl onlyA[1] = {A};
        check(Helix_fixedpoint_query_relations(ctx, fp3, 1, onlyA) == HELIX_L_FALSE,
              "fp update_rule made RelA unreachable");
        check(Helix_fixedpoint_query_relations(ctx, fp3, 2, qrels) == HELIX_L_TRUE,
              "fp update_rule made RelB reachable");

        // add_cover with Var(0) + invalid cover soundness check + push/pop scoping
        Helix_fixedpoint_push(ctx, fp3);
        Helix_ast v0 = Helix_mk_bound(ctx, 0, int_s);
        Helix_ast c10 = Helix_mk_int(ctx, 10, int_s);
        Helix_ast bad_cov = Helix_mk_ge(ctx, v0, c10);
        Helix_inc_ref(ctx, v0);
        Helix_inc_ref(ctx, c10);
        Helix_inc_ref(ctx, bad_cov);
        Helix_params sp_prm = Helix_mk_params(ctx);
        Helix_params_inc_ref(ctx, sp_prm);
        Helix_params_set_symbol(ctx, sp_prm, Helix_mk_string_symbol(ctx, "engine"), Helix_mk_string_symbol(ctx, "spacer"));
        Helix_fixedpoint_set_params(ctx, fp3, sp_prm);
        Helix_fixedpoint_add_cover(ctx, fp3, 1, B, bad_cov);
        check(Helix_fixedpoint_query(ctx, fp3, b1) == HELIX_L_TRUE,
              "fp invalid add_cover never breaks soundness");
        (void)Helix_fixedpoint_get_num_levels(ctx, fp3, A);
        check(Helix_get_error_code(ctx) == HELIX_OK, "fp get_num_levels works");
        Helix_params_dec_ref(ctx, sp_prm);
        Helix_dec_ref(ctx, bad_cov);
        Helix_dec_ref(ctx, c10);
        Helix_dec_ref(ctx, v0);
        Helix_fixedpoint_pop(ctx, fp3);

        Helix_dec_ref(ctx, b1);
        Helix_dec_ref(ctx, a0);
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, B));
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, A));
        Helix_fixedpoint_dec_ref(ctx, fp3);
    }

    // Malformed from_string rejected + missing from_file rejected + shared-context sig collision safe!
    {
        Helix_fixedpoint fp4 = Helix_mk_fixedpoint(ctx);
        Helix_fixedpoint_inc_ref(ctx, fp4);
        Helix_ast_vector bad_qs = Helix_fixedpoint_from_string(ctx, fp4, "(declare-rel Q (Int)) (rule (Q 0)");
        check(bad_qs == NULL && Helix_get_error_code(ctx) == HELIX_PARSER_ERROR,
              "fp malformed from_string returns NULL + HELIX_PARSER_ERROR");
        Helix_context_reset_error_code(ctx);

        Helix_ast_vector miss_qs = Helix_fixedpoint_from_file(ctx, fp4, "/nonexistent/helix_fp_missing.smt2");
        check(miss_qs == NULL && Helix_get_error_code(ctx) == HELIX_FILE_ACCESS_ERROR,
              "fp missing from_file returns NULL + HELIX_FILE_ACCESS_ERROR");
        Helix_context_reset_error_code(ctx);

        // P already exists in ctx with arity 1; declare P with arity 2 via from_string -> overload, no crash!
        Helix_ast_vector col_qs = Helix_fixedpoint_from_string(ctx, fp4,
            "(declare-rel P (Int Int))\n"
            "(declare-var a Int)\n"
            "(declare-var b Int)\n"
            "(rule (P 0 1))\n"
            "(query P)\n");
        check(col_qs != NULL && Helix_get_error_code(ctx) == HELIX_OK,
              "fp shared-ctx signature collision parsed cleanly");
        Helix_ast_vector_inc_ref(ctx, col_qs);
        check(Helix_fixedpoint_query(ctx, fp4, Helix_ast_vector_get(ctx, col_qs, 0)) == HELIX_L_TRUE,
              "fp shared-ctx signature collision query SAT");
        Helix_ast_vector_dec_ref(ctx, col_qs);
        Helix_fixedpoint_dec_ref(ctx, fp4);
    }

    Helix_dec_ref(ctx, ans);
    Helix_dec_ref(ctx, inv);
    Helix_dec_ref(ctx, qneg);
    Helix_dec_ref(ctx, rule);
    Helix_dec_ref(ctx, zero);
    Helix_dec_ref(ctx, one);
    Helix_dec_ref(ctx, x);
    Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, P));
    Helix_fixedpoint_dec_ref(ctx, fp);
    Helix_del_context(ctx);
}

typedef struct {
    Helix_context ctx;
    Helix_ast p;
    Helix_ast q;
    Helix_ast r;
    int pushes;
    int pops;
    int fixed_calls;
    int final_calls;
    int decide_calls;
    int created_calls;
} CUPropState;

static void c_uprop_push(void* u, Helix_solver_callback cb) {
    (void)cb;
    ((CUPropState*)u)->pushes++;
}
static void c_uprop_pop(void* u, Helix_solver_callback cb, unsigned n) {
    (void)cb;
    ((CUPropState*)u)->pops += (int)n;
}
static void c_uprop_fixed(void* u, Helix_solver_callback cb, Helix_ast t, Helix_ast v) {
    CUPropState* st = (CUPropState*)u;
    st->fixed_calls++;
    if (Helix_is_eq_ast(st->ctx, t, st->p) && Helix_get_bool_value(st->ctx, v) == HELIX_L_TRUE) {
        Helix_ast deps[1] = {t};
        Helix_solver_propagate_consequence(st->ctx, cb, 1, deps, 0, NULL, NULL, st->r);
    }
}
static void c_uprop_final(void* u, Helix_solver_callback cb) {
    (void)cb;
    ((CUPropState*)u)->final_calls++;
}
static void c_uprop_created(void* u, Helix_solver_callback cb, Helix_ast t) {
    CUPropState* st = (CUPropState*)u;
    st->created_calls++;
    Helix_solver_propagate_register_cb(st->ctx, cb, t);
}
static void c_uprop_decide(void* u, Helix_solver_callback cb, Helix_ast t, unsigned idx, bool phase) {
    (void)t; (void)idx; (void)phase;
    CUPropState* st = (CUPropState*)u;
    st->decide_calls++;
    Helix_solver_next_split(st->ctx, cb, st->p, 0, HELIX_L_TRUE);
}

static void test_user_propagator_c_api(void) {
    Helix_context ctx = Helix_mk_context(NULL);
    Helix_solver s = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_UFLIA"));
    Helix_solver_inc_ref(ctx, s);

    Helix_sort bs = Helix_mk_bool_sort(ctx);
    Helix_sort is = Helix_mk_int_sort(ctx);
    Helix_ast p = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "cup_p"), bs);
    Helix_ast q = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "cup_q"), bs);
    Helix_ast r = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "cup_r"), bs);
    Helix_ast a = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "cup_a"), is);

    CUPropState st = {ctx, p, q, r, 0, 0, 0, 0, 0, 0};
    Helix_solver_propagate_init(ctx, s, &st, c_uprop_push, c_uprop_pop, NULL);
    Helix_solver_propagate_fixed(ctx, s, c_uprop_fixed);
    Helix_solver_propagate_final(ctx, s, c_uprop_final);
    Helix_solver_propagate_created(ctx, s, c_uprop_created);
    Helix_solver_propagate_decide(ctx, s, c_uprop_decide);
    Helix_solver_propagate_register(ctx, s, p);

    Helix_func_decl tag = Helix_solver_propagate_declare(
        ctx, Helix_mk_string_symbol(ctx, "cup_tag"), 1, &is, is);
    Helix_ast tag_a = Helix_mk_app(ctx, tag, 1, &a);
    Helix_ast disj[2] = {p, q};
    Helix_solver_assert(ctx, s, Helix_mk_or(ctx, 2, disj));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, tag_a, Helix_mk_int(ctx, 7, is)));

    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "C API uprop SAT");
    check(st.fixed_calls >= 1 && st.final_calls >= 1 && st.created_calls >= 1,
          "C API uprop callbacks fired");
    Helix_model m = Helix_solver_get_model(ctx, s);
    Helix_model_inc_ref(ctx, m);
    Helix_ast pv = NULL, rv = NULL;
    check(Helix_model_eval(ctx, m, p, true, &pv) && Helix_get_bool_value(ctx, pv) == HELIX_L_TRUE,
          "C API uprop decide forced p=true");
    check(Helix_model_eval(ctx, m, r, true, &rv) && Helix_get_bool_value(ctx, rv) == HELIX_L_TRUE,
          "C API uprop propagate forced r=true");
    Helix_model_dec_ref(ctx, m);

    Helix_solver_dec_ref(ctx, s);
    Helix_del_context(ctx);
}

static void test_ff_c_api(void) {
    Helix_context ctx = Helix_mk_context(NULL);
    Helix_set_error_handler(ctx, NULL);

    /* Sort creation & validation */
    Helix_sort f7 = Helix_mk_finite_field_sort(ctx, "7");
    check(f7 != NULL, "C API mk_finite_field_sort(7)");
    check(Helix_get_sort_kind(ctx, f7) == HELIX_FINITE_FIELD_SORT, "C API FF sort kind");
    check(strcmp(Helix_get_finite_field_sort_size(ctx, f7), "7") == 0, "C API FF sort size 7");

    const char* bn254 = "21888242871839275222246405745257275088548364400416034343698204186575808495617";
    Helix_sort fbig = Helix_mk_finite_field_sort(ctx, bn254);
    check(fbig != NULL, "C API mk_finite_field_sort(bn254)");
    check(strcmp(Helix_get_finite_field_sort_size(ctx, fbig), bn254) == 0, "C API FF sort size bn254");

    /* Non-prime and malformed sizes must fail */
    check(Helix_mk_finite_field_sort(ctx, "9") == NULL &&
          Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "C API FF composite rejected");
    Helix_context_reset_error_code(ctx);
    check(Helix_mk_finite_field_sort(ctx, "abc") == NULL &&
          Helix_get_error_code(ctx) == HELIX_INVALID_ARG, "C API FF non-numeric rejected");
    Helix_context_reset_error_code(ctx);

    /* Numerals & inspection */
    Helix_ast n_neg1 = Helix_mk_ff_numeral(ctx, "-1", f7);
    check(n_neg1 != NULL && Helix_is_numeral_ast(ctx, n_neg1), "C API FF numeral -1");
    check(strcmp(Helix_get_numeral_string(ctx, n_neg1), "6") == 0, "C API -1 mod 7 == 6");
    int64_t i64v = 0;
    uint64_t u64v = 0;
    check(Helix_get_numeral_int64(ctx, n_neg1, &i64v) && i64v == 6, "C API FF numeral int64");
    check(Helix_get_numeral_uint64(ctx, n_neg1, &u64v) && u64v == 6, "C API FF numeral uint64");
    check(strcmp(Helix_get_numeral_binary_string(ctx, n_neg1), "110") == 0, "C API FF binary string");

    Helix_ast n3 = Helix_mk_int(ctx, 3, f7);
    Helix_ast n2 = Helix_mk_unsigned_int64(ctx, 2, f7);
    check(strcmp(Helix_get_numeral_string(ctx, n3), "3") == 0, "C API mk_int FF");
    check(strcmp(Helix_get_numeral_string(ctx, n2), "2") == 0, "C API mk_uint64 FF");

    /* Operations & decl_kind classification */
    Helix_ast x = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "ff_x"), f7);
    Helix_ast y = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "ff_y"), f7);
    Helix_ast mul_args[2] = {x, x};
    Helix_ast x2 = Helix_mk_ff_mul(ctx, 2, mul_args);
    Helix_ast add_args[2] = {x, y};
    Helix_ast xpy = Helix_mk_ff_add(ctx, 2, add_args);
    Helix_ast sub_args[2] = {x, y};
    Helix_ast xmy = Helix_mk_ff_sub(ctx, 2, sub_args);
    Helix_ast negx = Helix_mk_ff_neg(ctx, x);
    Helix_ast bsum_args[2] = {x, y};
    Helix_ast bsum = Helix_mk_ff_bitsum(ctx, 2, bsum_args);

    check(Helix_get_decl_kind(ctx, Helix_get_app_decl(ctx, Helix_to_app(ctx, x2))) == HELIX_OP_FF_MUL, "C API OP_FF_MUL");
    check(Helix_get_decl_kind(ctx, Helix_get_app_decl(ctx, Helix_to_app(ctx, xpy))) == HELIX_OP_FF_ADD, "C API OP_FF_ADD");
    check(Helix_get_decl_kind(ctx, Helix_get_app_decl(ctx, Helix_to_app(ctx, xmy))) == HELIX_OP_FF_SUB, "C API OP_FF_SUB");
    check(Helix_get_decl_kind(ctx, Helix_get_app_decl(ctx, Helix_to_app(ctx, negx))) == HELIX_OP_FF_NEG, "C API OP_FF_NEG");
    check(Helix_get_decl_kind(ctx, Helix_get_app_decl(ctx, Helix_to_app(ctx, bsum))) == HELIX_OP_FF_BITSUM, "C API OP_FF_BITSUM");

    /* Cross-field sort mismatch must error */
    Helix_ast bx = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "ff_bx"), fbig);
    Helix_ast bad_args[2] = {x, bx};
    check(Helix_mk_ff_add(ctx, 2, bad_args) == NULL &&
          Helix_get_error_code(ctx) == HELIX_SORT_ERROR, "C API cross-field ff.add rejected");
    Helix_context_reset_error_code(ctx);

    /* Solve x^2 == 2 (mod 7) /\ x + y == 0 (mod 7) -> x in {3, 4}, y == -x */
    Helix_solver s = Helix_mk_solver(ctx);
    Helix_solver_inc_ref(ctx, s);
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, x2, n2));
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, xpy, Helix_mk_int(ctx, 0, f7)));
    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "C API FF SAT");

    Helix_model m = Helix_solver_get_model(ctx, s);
    Helix_model_inc_ref(ctx, m);
    Helix_ast xv = NULL, yv = NULL;
    check(Helix_model_eval(ctx, m, x, true, &xv) && Helix_model_eval(ctx, m, y, true, &yv),
          "C API FF model eval");
    int64_t xi = -1, yi = -1;
    check(Helix_get_numeral_int64(ctx, xv, &xi) && Helix_get_numeral_int64(ctx, yv, &yi),
          "C API FF model values int64");
    check((xi * xi) % 7 == 2 && (xi + yi) % 7 == 0, "C API FF model satisfies equations");
    Helix_model_dec_ref(ctx, m);

    /* x^2 == 3 (mod 7) is UNSAT (3 is quadratic non-residue mod 7) */
    Helix_solver_push(ctx, s);
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, x2, n3));
    check(Helix_solver_check(ctx, s) == HELIX_L_FALSE, "C API FF UNSAT");
    Helix_solver_pop(ctx, s, 1);

    /* 254-bit BN254 prime: bx + 1 == 0 => bx == p - 1 */
    Helix_ast big_add[2] = {bx, Helix_mk_ff_numeral(ctx, "1", fbig)};
    Helix_solver_assert(ctx, s, Helix_mk_eq(ctx, Helix_mk_ff_add(ctx, 2, big_add),
                                            Helix_mk_ff_numeral(ctx, "0", fbig)));
    check(Helix_solver_check(ctx, s) == HELIX_L_TRUE, "C API BN254 FF SAT");
    Helix_model mb = Helix_solver_get_model(ctx, s);
    Helix_model_inc_ref(ctx, mb);
    Helix_ast bxv = NULL;
    check(Helix_model_eval(ctx, mb, bx, true, &bxv), "C API BN254 eval");
    check(strcmp(Helix_get_numeral_string(ctx, bxv),
                 "21888242871839275222246405745257275088548364400416034343698204186575808495616") == 0,
          "C API BN254 bx == p - 1");
    Helix_model_dec_ref(ctx, mb);

    Helix_solver_dec_ref(ctx, s);
    Helix_del_context(ctx);
}

static void test_sygus_and_abduct_c_api(void) {
    Helix_context ctx = Helix_mk_context_rc(NULL);
    Helix_set_error_handler(ctx, NULL);

    Helix_sort int_s = Helix_mk_int_sort(ctx);
    Helix_sort bool_s = Helix_mk_bool_sort(ctx);

    /* 1. Default-grammar LIA max2 with :check-synth-sol true */
    {
        Helix_sygus sy = Helix_mk_sygus_for_logic(ctx, "LIA");
        Helix_sygus_inc_ref(ctx, sy);
        check(Helix_get_error_code(ctx) == HELIX_OK && sy != NULL, "mk_sygus_for_logic OK");

        Helix_params p = Helix_mk_params(ctx);
        Helix_params_inc_ref(ctx, p);
        Helix_params_set_bool(ctx, p, Helix_mk_string_symbol(ctx, "check_synth_sol"), true);
        Helix_sygus_set_params(ctx, sy, p);
        Helix_params_dec_ref(ctx, p);
        check(Helix_get_error_code(ctx) == HELIX_OK, "sygus set_params OK");

        Helix_ast x = Helix_sygus_declare_var(ctx, sy, "x", int_s);
        Helix_ast y = Helix_sygus_declare_var(ctx, sy, "y", int_s);
        Helix_inc_ref(ctx, x);
        Helix_inc_ref(ctx, y);

        Helix_sort psorts[2] = {int_s, int_s};
        Helix_func_decl f = Helix_sygus_synth_fun(ctx, sy, "max2", 2, psorts, int_s, NULL);
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, f));
        check(Helix_get_error_code(ctx) == HELIX_OK && f != NULL, "sygus synth_fun OK");

        Helix_ast fargs[2] = {x, y};
        Helix_ast fxy = Helix_mk_app(ctx, f, 2, fargs);
        Helix_inc_ref(ctx, fxy);
        Helix_sygus_add_constraint(ctx, sy, Helix_mk_ge(ctx, fxy, x));
        Helix_sygus_add_constraint(ctx, sy, Helix_mk_ge(ctx, fxy, y));
        Helix_ast disj[2] = {Helix_mk_eq(ctx, fxy, x), Helix_mk_eq(ctx, fxy, y)};
        Helix_sygus_add_constraint(ctx, sy, Helix_mk_or(ctx, 2, disj));

        check(Helix_sygus_check_synth(ctx, sy) == HELIX_SYNTH_SOLUTION, "C API max2 SOLUTION");
        check(Helix_sygus_get_num_solutions(ctx, sy) == 1, "C API max2 1 solution");
        Helix_ast sol = Helix_sygus_get_solution(ctx, sy, 0);
        Helix_inc_ref(ctx, sol);
        check(sol != NULL && Helix_get_error_code(ctx) == HELIX_OK, "C API get_solution OK");
        const char* sol_str = Helix_sygus_get_solution_string(ctx, sy);
        check(sol_str != NULL && strstr(sol_str, "(define-fun max2") != NULL,
              "C API get_solution_string contains define-fun max2");

        Helix_dec_ref(ctx, sol);
        Helix_dec_ref(ctx, fxy);
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, f));
        Helix_dec_ref(ctx, x);
        Helix_dec_ref(ctx, y);
        Helix_sygus_dec_ref(ctx, sy);
    }

    /* 2. Restricted SyGuS grammar + check_synth_next + finite-grammar NO_SOLUTION */
    {
        Helix_ast px = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "g_x"), int_s);
        Helix_ast nt_s = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "Start"), int_s);
        Helix_inc_ref(ctx, px);
        Helix_inc_ref(ctx, nt_s);

        Helix_sygus_grammar g = Helix_mk_sygus_grammar(ctx, 1, &px);
        Helix_sygus_grammar_inc_ref(ctx, g);
        check(Helix_sygus_grammar_add_nt(ctx, g, nt_s) == 0, "grammar add_nt returns 0");
        Helix_sygus_grammar_add_any_variable(ctx, g, nt_s);
        Helix_sygus_grammar_add_rule(ctx, g, nt_s, Helix_mk_int(ctx, 0, int_s));
        Helix_sygus_grammar_add_rule(ctx, g, nt_s, Helix_mk_int(ctx, 1, int_s));
        Helix_ast add_args[2] = {nt_s, nt_s};
        Helix_sygus_grammar_add_rule(ctx, g, nt_s, Helix_mk_add(ctx, 2, add_args));
        const char* gstr = Helix_sygus_grammar_to_string(ctx, g);
        check(gstr != NULL && strstr(gstr, "Start") != NULL, "grammar to_string contains Start");

        Helix_sygus sy = Helix_mk_sygus_for_logic(ctx, "LIA");
        Helix_sygus_inc_ref(ctx, sy);
        Helix_ast vx = Helix_sygus_declare_var(ctx, sy, "vx", int_s);
        Helix_inc_ref(ctx, vx);
        Helix_func_decl f = Helix_sygus_synth_fun(ctx, sy, "gt_x", 1, &int_s, int_s, g);
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, f));
        Helix_ast fx = Helix_mk_app(ctx, f, 1, &vx);
        Helix_inc_ref(ctx, fx);
        Helix_sygus_add_constraint(ctx, sy, Helix_mk_gt(ctx, fx, vx));

        check(Helix_sygus_check_synth(ctx, sy) == HELIX_SYNTH_SOLUTION, "C API gt_x sol 1");
        char s1[256];
        snprintf(s1, sizeof(s1), "%s", Helix_sygus_get_solution_string(ctx, sy));
        check(Helix_sygus_check_synth_next(ctx, sy) == HELIX_SYNTH_SOLUTION, "C API gt_x sol 2");
        const char* s2 = Helix_sygus_get_solution_string(ctx, sy);
        check(strcmp(s1, s2) != 0, "C API check_synth_next produces distinct solution");

        Helix_dec_ref(ctx, fx);
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, f));
        Helix_dec_ref(ctx, vx);
        Helix_sygus_dec_ref(ctx, sy);
        Helix_sygus_grammar_dec_ref(ctx, g);

        /* Finite grammar infeasible: only {0, 1}, require f(x) > 5 -> NO_SOLUTION */
        Helix_sygus_grammar gf = Helix_mk_sygus_grammar(ctx, 1, &px);
        Helix_sygus_grammar_inc_ref(ctx, gf);
        Helix_sygus_grammar_add_nt(ctx, gf, nt_s);
        Helix_sygus_grammar_add_rule(ctx, gf, nt_s, Helix_mk_int(ctx, 0, int_s));
        Helix_sygus_grammar_add_rule(ctx, gf, nt_s, Helix_mk_int(ctx, 1, int_s));

        Helix_sygus sy2 = Helix_mk_sygus_for_logic(ctx, "LIA");
        Helix_sygus_inc_ref(ctx, sy2);
        Helix_ast vx2 = Helix_sygus_declare_var(ctx, sy2, "vx2", int_s);
        Helix_inc_ref(ctx, vx2);
        Helix_func_decl f2 = Helix_sygus_synth_fun(ctx, sy2, "imp", 1, &int_s, int_s, gf);
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, f2));
        Helix_ast f2x = Helix_mk_app(ctx, f2, 1, &vx2);
        Helix_inc_ref(ctx, f2x);
        Helix_sygus_add_constraint(ctx, sy2, Helix_mk_gt(ctx, f2x, Helix_mk_int(ctx, 5, int_s)));
        check(Helix_sygus_check_synth(ctx, sy2) == HELIX_SYNTH_NO_SOLUTION,
              "C API finite grammar NO_SOLUTION");

        Helix_dec_ref(ctx, f2x);
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, f2));
        Helix_dec_ref(ctx, vx2);
        Helix_sygus_dec_ref(ctx, sy2);
        Helix_sygus_grammar_dec_ref(ctx, gf);
        Helix_dec_ref(ctx, nt_s);
        Helix_dec_ref(ctx, px);
    }

    /* 3. synth_inv + inv_constraint (CHC invariant synthesis) */
    {
        Helix_sygus sy = Helix_mk_sygus_for_logic(ctx, "LIA");
        Helix_sygus_inc_ref(ctx, sy);
        Helix_params p = Helix_mk_params(ctx);
        Helix_params_inc_ref(ctx, p);
        Helix_params_set_bool(ctx, p, Helix_mk_string_symbol(ctx, "check_synth_sol"), true);
        Helix_sygus_set_params(ctx, sy, p);
        Helix_params_dec_ref(ctx, p);

        Helix_ast i = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "inv_i"), int_s);
        Helix_ast ip = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "inv_ip"), int_s);
        Helix_inc_ref(ctx, i);
        Helix_inc_ref(ctx, ip);

        Helix_func_decl inv = Helix_sygus_synth_inv(ctx, sy, "inv", 1, &int_s, NULL);
        Helix_func_decl pre = Helix_sygus_define_fun(
            ctx, sy, "pre", 1, &i, bool_s, Helix_mk_eq(ctx, i, Helix_mk_int(ctx, 0, int_s)));
        Helix_ast ip_args[2] = {i, Helix_mk_int(ctx, 1, int_s)};
        Helix_ast tr_params[2] = {i, ip};
        Helix_func_decl trans = Helix_sygus_define_fun(
            ctx, sy, "trans", 2, tr_params, bool_s,
            Helix_mk_eq(ctx, ip, Helix_mk_add(ctx, 2, ip_args)));
        Helix_func_decl post = Helix_sygus_define_fun(
            ctx, sy, "post", 1, &i, bool_s, Helix_mk_ge(ctx, i, Helix_mk_int(ctx, 0, int_s)));
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, inv));
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, pre));
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, trans));
        Helix_inc_ref(ctx, Helix_func_decl_to_ast(ctx, post));

        Helix_sygus_add_inv_constraint(ctx, sy, inv, pre, trans, post);
        check(Helix_sygus_check_synth(ctx, sy) == HELIX_SYNTH_SOLUTION, "C API synth_inv SOLUTION");
        check(strstr(Helix_sygus_get_solution_string(ctx, sy), "(define-fun inv") != NULL,
              "C API synth_inv solution string");

        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, post));
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, trans));
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, pre));
        Helix_dec_ref(ctx, Helix_func_decl_to_ast(ctx, inv));
        Helix_dec_ref(ctx, ip);
        Helix_dec_ref(ctx, i);
        Helix_sygus_dec_ref(ctx, sy);
    }

    /* 4. Solver Abduction (get_abduct + get_abduct_next) & sygus_inst=only on quantified NIA */
    {
        Helix_solver s = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "QF_LIA"));
        Helix_solver_inc_ref(ctx, s);
        Helix_params p = Helix_mk_params(ctx);
        Helix_params_inc_ref(ctx, p);
        Helix_params_set_bool(ctx, p, Helix_mk_string_symbol(ctx, "check_abducts"), true);
        Helix_solver_set_params(ctx, s, p);
        Helix_params_dec_ref(ctx, p);

        Helix_ast ax = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "abd_x"), int_s);
        Helix_ast ay = Helix_mk_const(ctx, Helix_mk_string_symbol(ctx, "abd_y"), int_s);
        Helix_inc_ref(ctx, ax);
        Helix_inc_ref(ctx, ay);

        Helix_solver_assert(ctx, s, Helix_mk_ge(ctx, ax, Helix_mk_int(ctx, 0, int_s)));
        Helix_ast sum_args[2] = {ax, ay};
        Helix_ast goal = Helix_mk_ge(ctx, Helix_mk_add(ctx, 2, sum_args), Helix_mk_int(ctx, 1, int_s));
        Helix_inc_ref(ctx, goal);

        Helix_ast abd1 = NULL;
        check(Helix_solver_get_abduct(ctx, s, "A", goal, NULL, &abd1) == HELIX_L_TRUE && abd1 != NULL,
              "C API get_abduct SAT");
        Helix_inc_ref(ctx, abd1);

        Helix_ast abd2 = NULL;
        check(Helix_solver_get_abduct_next(ctx, s, &abd2) == HELIX_L_TRUE && abd2 != NULL,
              "C API get_abduct_next SAT");
        Helix_inc_ref(ctx, abd2);
        check(!Helix_is_eq_ast(ctx, abd1, abd2), "C API get_abduct_next distinct");

        Helix_dec_ref(ctx, abd2);
        Helix_dec_ref(ctx, abd1);
        Helix_dec_ref(ctx, goal);
        Helix_dec_ref(ctx, ay);
        Helix_dec_ref(ctx, ax);
        Helix_solver_dec_ref(ctx, s);

        /* Quantified NIA refuted via sygus_inst=only */
        Helix_solver sq = Helix_mk_solver_for_logic(ctx, Helix_mk_string_symbol(ctx, "NIA"));
        Helix_solver_inc_ref(ctx, sq);
        Helix_params pq = Helix_mk_params(ctx);
        Helix_params_inc_ref(ctx, pq);
        Helix_params_set_symbol(ctx, pq, Helix_mk_string_symbol(ctx, "sygus_inst"),
                                Helix_mk_string_symbol(ctx, "only"));
        Helix_solver_set_params(ctx, sq, pq);
        Helix_params_dec_ref(ctx, pq);

        Helix_ast qx = Helix_mk_bound(ctx, 0, int_s);
        Helix_inc_ref(ctx, qx);
        Helix_ast margs[2] = {qx, qx};
        Helix_ast body = Helix_mk_gt(ctx, Helix_mk_mul(ctx, 2, margs), Helix_mk_int(ctx, 0, int_s));
        Helix_symbol qsym = Helix_mk_string_symbol(ctx, "qx");
        Helix_ast fa = Helix_mk_forall(ctx, 0, 0, NULL, 1, &int_s, &qsym, body);
        Helix_inc_ref(ctx, fa);
        Helix_solver_assert(ctx, sq, fa);
        check(Helix_solver_check(ctx, sq) == HELIX_L_FALSE, "C API sygus_inst=only NIA UNSAT");

        Helix_dec_ref(ctx, fa);
        Helix_dec_ref(ctx, qx);
        Helix_solver_dec_ref(ctx, sq);
    }

    Helix_del_context(ctx);
}

int main(void) {
    test_version_and_errors();
    test_symbols_params_containers();
    test_arith_real_and_model_snapshot();
    test_bv_and_arrays();
    test_datatypes_quantifiers_and_subst();
    test_cores_assumptions_proof_interp_parse();
    test_optimize_c_api();
    test_fp_c_api();
    test_fixedpoint_c_api();
    test_user_propagator_c_api();
    test_ff_c_api();
    test_sygus_and_abduct_c_api();
    printf("All C11 API tests passed!\n");
    return 0;
}
