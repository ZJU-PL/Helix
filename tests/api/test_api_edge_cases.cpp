#include <helix/helix++.h>

#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

void check(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::exit(1);
    }
}

thread_local int g_err_cb_count = 0;
thread_local Helix_error_code g_err_cb_last = HELIX_OK;

void test_err_handler(Helix_context, Helix_error_code e) {
    ++g_err_cb_count;
    g_err_cb_last = e;
}

void test_non_rc_context_full_surface() {
    Helix_config cfg = Helix_mk_config();
    Helix_set_param_value(cfg, "proof", "true");
    Helix_set_param_value(cfg, "interpolants", "true");
    Helix_context c = Helix_mk_context(cfg);
    Helix_del_config(cfg);
    check(c != nullptr, "mk_context non-RC");

    g_err_cb_count = 0;
    g_err_cb_last = HELIX_OK;
    Helix_set_error_handler(c, test_err_handler);

    Helix_sort I = Helix_mk_int_sort(c);
    Helix_sort B = Helix_mk_bool_sort(c);
    Helix_symbol xs = Helix_mk_string_symbol(c, "x");
    Helix_symbol ys = Helix_mk_string_symbol(c, "y");
    Helix_ast x = Helix_mk_const(c, xs, I);
    Helix_ast y = Helix_mk_const(c, ys, I);
    Helix_ast zero = Helix_mk_int(c, 0, I);
    Helix_ast five = Helix_mk_int(c, 5, I);
    Helix_ast f_c = Helix_mk_fresh_const(c, "fc", I);
    Helix_ast f_c2 = Helix_mk_fresh_const(c, "fc", I);
    check(!Helix_is_eq_ast(c, f_c, f_c2), "fresh_const produces distinct names");

    // ast_vector with null slots from resize
    Helix_ast_vector v = Helix_mk_ast_vector(c);
    Helix_ast_vector_push(c, v, x);
    Helix_ast_vector_resize(c, v, 4);
    check(Helix_ast_vector_size(c, v) == 4, "non-RC vector resize grow");
    check(Helix_ast_vector_get(c, v, 2) == nullptr, "non-RC vector null slot");
    std::string vs = Helix_ast_vector_to_string(c, v);
    check(vs.find("null") != std::string::npos, "vector to_string renders null slot");
    Helix_ast_vector_set(c, v, 1, y);
    Helix_ast_vector_resize(c, v, 2);
    check(Helix_ast_vector_size(c, v) == 2, "non-RC vector resize shrink");

    // ast_map with null value + missing find error callback
    Helix_ast_map mp = Helix_mk_ast_map(c);
    Helix_ast_map_insert(c, mp, x, nullptr);
    check(Helix_ast_map_contains(c, mp, x), "map contains key with null value");
    check(Helix_ast_map_find(c, mp, x) == nullptr && Helix_get_error_code(c) == HELIX_OK,
          "map find null value returns HELIX_OK");
    check(std::string(Helix_ast_map_to_string(c, mp)).find("null") != std::string::npos,
          "map to_string renders null value");
    (void)Helix_ast_map_find(c, mp, y);
    check(g_err_cb_count == 1 && g_err_cb_last == HELIX_INVALID_ARG, "error handler fired on missing map key");
    Helix_context_reset_error_code(c);
    Helix_ast_map_insert(c, mp, x, five);
    check(Helix_is_eq_ast(c, Helix_ast_map_find(c, mp, x), five), "map overwrite null -> five");
    Helix_ast_map_erase(c, mp, y); // erase missing key is a safe no-op
    Helix_ast_map_erase(c, mp, x);
    check(Helix_ast_map_size(c, mp) == 0, "map empty after erase");
    Helix_ast_map_reset(c, mp);

    // Solver + interpolants + proof + statistics + units/trail + CC + MBP on non-RC context
    Helix_solver s = Helix_mk_solver_for_logic(c, Helix_mk_string_symbol(c, "QF_LIA"));
    Helix_ast a_part = Helix_mk_le(c, x, zero);
    Helix_ast b_part = Helix_mk_ge(c, x, five);
    Helix_ast parts[2] = {a_part, b_part};
    int starts[2] = {0, 0};
    Helix_solver_assert(c, s, a_part);
    Helix_solver_assert(c, s, b_part);
    check(Helix_solver_check(c, s) == HELIX_L_FALSE, "non-RC LIA unsat");
    Helix_ast pf = Helix_solver_get_proof(c, s);
    check(pf != nullptr && std::string(Helix_solver_get_proof_string(c, s)).size() > 0, "non-RC proof produced");
    Helix_ast_vector itps = Helix_solver_get_interpolants(c, s, 2, parts, starts);
    check(Helix_ast_vector_size(c, itps) == 1, "non-RC 1 interpolant produced");
    Helix_ast itp = Helix_ast_vector_get(c, itps, 0);
    // Independently check Craig interpolant validity: A => I and I && B => false
    Helix_solver chk1 = Helix_mk_solver_for_logic(c, Helix_mk_string_symbol(c, "QF_LIA"));
    Helix_solver_assert(c, chk1, a_part);
    Helix_solver_assert(c, chk1, Helix_mk_not(c, itp));
    check(Helix_solver_check(c, chk1) == HELIX_L_FALSE, "interpolant satisfies A => I");
    Helix_solver chk2 = Helix_mk_solver_for_logic(c, Helix_mk_string_symbol(c, "QF_LIA"));
    Helix_solver_assert(c, chk2, itp);
    Helix_solver_assert(c, chk2, b_part);
    check(Helix_solver_check(c, chk2) == HELIX_L_FALSE, "interpolant satisfies I && B => false");

    Helix_stats st = Helix_solver_get_statistics(c, s);
    check(Helix_stats_size(c, st) > 0 && std::string(Helix_stats_to_string(c, st)).size() > 0, "stats non-empty");
    (void)Helix_stats_get_key(c, st, 99999);
    check(g_err_cb_last == HELIX_IOB, "error handler fired on stats OOB");
    Helix_context_reset_error_code(c);

    // Clear error handler & verify no more callbacks
    Helix_set_error_handler(c, nullptr);
    int prev = g_err_cb_count;
    (void)Helix_ast_map_find(c, mp, y);
    check(g_err_cb_count == prev, "cleared error handler no longer fires");

    // Non-RC model + MBP + solver translate
    Helix_model mm = Helix_mk_model(c);
    Helix_model_add_const_interp(c, mm, Helix_get_app_decl(c, Helix_to_app(c, x)), five);
    Helix_app bounds[1] = {Helix_to_app(c, x)};
    Helix_ast proj = Helix_qe_model_project(c, mm, 1, bounds, Helix_mk_ge(c, x, zero));
    check(Helix_get_bool_value(c, proj) == HELIX_L_TRUE, "non-RC MBP evaluates to true");

    // Regression: LIA MBP equality elimination must not double-scale `rest` (2y + 3z == 2, elim y)
    {
        helix::context mc;
        helix::expr mx = mc.int_const("x");
        helix::expr my = mc.int_const("y");
        helix::expr mz = mc.int_const("z");
        helix::expr body = (-3 * my - mz >= -10) && (-2 * mx - 2 * my + 2 * mz >= -1) && (2 * my + 3 * mz == 2);
        helix::model m(mc);
        m.add_const_interp(mx.decl(), mc.int_val(-9));
        m.add_const_interp(my.decl(), mc.int_val(4));
        m.add_const_interp(mz.decl(), mc.int_val(-2));
        check(m.eval(body).is_true(), "MBP eq regression model satisfies body");
        helix::expr_vector elim(mc);
        elim.push_back(my);
        helix::expr g = helix::qe_model_project(m, elim, body);
        check(m.eval(g).is_true(), "MBP eq regression model satisfies projection: " + g.to_string());
        // Verify exact QF_LIA equivalence to the Cooper-eliminated formula!
        helix::expr exact = helix::divisible(-3 * mz + 2, 2) && (7 * mz + 14 >= 0) && (-4 * mx + 10 * mz - 2 >= 0);
        helix::solver vchk(mc, "QF_LIA");
        vchk.add(g != exact);
        check(vchk.check() == helix::unsat, "MBP eq regression matches exact formula");
        // Spot-check divisibility and boundary rejections
        helix::solver odd_chk(mc, "QF_LIA");
        odd_chk.add(g && (mz == -1));
        check(odd_chk.check() == helix::unsat, "MBP eq regression rejects odd z = -1");
        helix::solver low_chk(mc, "QF_LIA");
        low_chk.add(g && (mz == -4));
        check(low_chk.check() == helix::unsat, "MBP eq regression rejects z = -4 < -2");
    }

    // Regression: wrong-constructor DT selector model evaluation must recover CC/LinAr value
    {
        helix::context dc;
        helix::sort DI = dc.int_sort();
        helix::constructors dcs(dc);
        dcs.add(dc.str_symbol("Empty"), dc.str_symbol("is-Empty"), 0, nullptr, nullptr, nullptr);
        helix::symbol fn[2] = {dc.str_symbol("f1"), dc.str_symbol("f2")};
        helix::sort fs[2] = {DI, DI};
        dcs.add(dc.str_symbol("Pair"), dc.str_symbol("is-Pair"), 2, fn, fs, nullptr);
        helix::sort D = dc.datatype("DtSelReg", dcs);
        helix::func_decl ec(dc), et(dc), pc(dc), pt(dc);
        helix::func_decl_vector ea(dc), pa(dc);
        dcs.query(0, ec, et, ea);
        dcs.query(1, pc, pt, pa);
        helix::expr dx = dc.constant("dx", D);
        helix::expr dy = dc.constant("dy", D);
        helix::expr upd = dx.update_field(pa[0], dc.int_val(-9)).update_field(pa[1], dc.int_val(9));
        helix::solver ds(dc, "ALL");
        ds.add(dx == ec() && dy == upd && pa[0](dy) == -9 && pa[1](dy) == 9);
        check(ds.check() == helix::sat, "wrong-ctor DT selector formula sat");
        helix::model dm = ds.get_model();
        check(dm.eval(pa[0](dy)).get_numeral_int() == -9, "wrong-ctor selector f1(Empty) == -9");
        check(dm.eval(pa[1](dy)).get_numeral_int() == 9, "wrong-ctor selector f2(Empty) == 9");
        check(dm.eval(pa[0](ec())).get_numeral_int() == -9, "wrong-ctor selector f1(Empty) direct == -9");
        check(dm.eval(pa[1](ec())).get_numeral_int() == 9, "wrong-ctor selector f2(Empty) direct == 9");
    }

    Helix_context c2 = Helix_mk_context(nullptr);
    Helix_ast_vector v2 = Helix_ast_vector_translate(c, v, c2);
    check(Helix_ast_vector_size(c2, v2) == 2, "non-RC vector translate");
    Helix_solver s2 = Helix_solver_translate(c, s, c2);
    check(Helix_solver_check(c2, s2) == HELIX_L_FALSE, "non-RC solver translate");

    (void)B;
    Helix_del_context(c2);
    Helix_del_context(c);
    std::cout << "[PASS] test_non_rc_context_full_surface\n";
}

void test_ast_containers_raii_and_self_assign() {
    helix::context c;
    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");
    helix::expr z = c.int_const("z");

    // ast_vector_tpl null slots + translate + iterator + self-assign
    helix::expr_vector v(c);
    v.push_back(x);
    v.resize(4);
    check(v.size() == 4 && !static_cast<bool>(v[2]), "expr_vector resize grow fills null");
    v.set(2, y);
    check(helix::eq(v[2], y), "expr_vector set overwrites null slot");
    check(v.contains(y) && !v.contains(z), "expr_vector contains");
    std::ostringstream vos;
    vos << v;
    check(vos.str().find("null") != std::string::npos, "expr_vector operator<< with null");

    helix::context c2;
    helix::expr_vector v2(c2, v);
    check(v2.size() == 4 && !static_cast<bool>(v2[1]) && static_cast<bool>(v2[2]),
          "expr_vector translate preserves null slots");
    helix::array<Helix_ast> raw_arr(v2);
    check(raw_arr.size() == 4 && raw_arr[1] == nullptr && raw_arr[2] != nullptr,
          "array<Helix_ast>(expr_vector) converting ctor");

    auto it = v.begin();
    check(helix::eq(*it, x), "iterator deref");
    auto it_old = it++;
    check(helix::eq(*it_old, x) && !static_cast<bool>(*it), "iterator post-increment");
    it.set(z);
    check(helix::eq(v[1], z), "iterator set");
    v.pop_back();
    check(v.size() == 3 && helix::eq(v.front(), x) && helix::eq(v.back(), y), "front/back/pop_back");
    v = *&v;
    check(v.size() == 3, "vector self-assign safe");
    v.clear();
    check(v.empty(), "vector clear");

    // ast_map torture + self-assign
    helix::ast_map mp(c);
    for (int i = 0; i < 60; ++i) {
        mp.insert(c.int_const("k" + std::to_string(i)), c.int_val(i));
    }
    check(mp.size() == 60, "ast_map 60 inserts");
    for (int i = 0; i < 30; ++i) {
        mp.insert(c.int_const("k" + std::to_string(i)), c.int_val(i * 10));
    }
    check(mp.size() == 60 && mp.find(c.int_const("k5")).to_string() == "50", "ast_map overwrite");
    for (int i = 0; i < 20; ++i) {
        mp.erase(c.int_const("k" + std::to_string(i)));
    }
    check(mp.size() == 40 && mp.keys().size() == 40, "ast_map erase & keys");
    mp = *&mp;
    check(mp.size() == 40, "ast_map self-assign safe");
    std::ostringstream mos;
    mos << mp;
    check(mos.str().find("ast-map") != std::string::npos, "ast_map operator<<");
    mp.reset();
    check(mp.empty(), "ast_map reset");

    // Self-assignment on remaining wrapper types
    helix::params p(c); p.set("bv_rewriting", true); p = *&p;
    helix::solver s(c, "QF_LIA"); s.add(x == 1); s = *&s;
    check(s.check() == helix::sat, "solver self-assign safe");
    helix::model m = s.get_model(); m = *&m;
    check(m.eval(x).get_numeral_int() == 1, "model self-assign safe");
    helix::stats st = s.statistics(); st = *&st;
    helix::sort I = c.int_sort(); I = *&I;
    helix::func_decl xd = x.decl(); xd = *&xd;
    std::cout << "[PASS] test_ast_containers_raii_and_self_assign\n";
}

void test_numerals_print_modes_and_debruijn() {
    helix::context c;

    // 1. Numerals: huge >64-bit, decimal prec, binary, unsimplified unary minus, string literal
    helix::expr big = c.int_val("1234567890123456789012345678901234567890");
    check(big.is_numeral() && big.get_numeral_string() == "1234567890123456789012345678901234567890",
          "huge bigint numeral string");
    int64_t tmp64 = 0;
    check(!big.is_numeral_i64(tmp64), "huge bigint does not fit i64");
    helix::expr seventh = c.real_val(1, 7);
    check(seventh.get_decimal_string(6) == "0.142857?", "1/7 prec 6");
    check(seventh.get_decimal_string(0) == "0?", "1/7 prec 0");
    std::string bs;
    check(c.bv_val(0xffu, 8).as_binary(bs) && bs == "11111111", "bv 0xff binary");
    check(c.bv_val(0u, 8).as_binary(bs) && bs == "0", "bv 0 binary");
    // Unsimplified (- 5) is an app, not a numeral constant; simplified IS a numeral!
    helix::expr neg_app = -c.int_val(5);
    check(!neg_app.is_numeral() && neg_app.is_app(), "unsimplified -5 is app");
    check(neg_app.simplify().is_numeral() && neg_app.simplify().get_numeral_int() == -5, "simplified -5 is numeral");

    // String constants & annotated numerals: AST kind, is_numeral_ast, is_app, to_app must stay consistent!
    {
        Helix_ast_vector sv = Helix_parse_smtlib2_string(
            c, "(declare-const s String)(assert (= s \"hello\"))");
        check(sv != nullptr && Helix_ast_vector_size(c, sv) == 1, "parse string eq");
        Helix_ast eq = Helix_ast_vector_get(c, sv, 0);
        check(Helix_is_app(c, eq) && Helix_get_app_num_args(c, Helix_to_app(c, eq)) == 2, "eq is binary app");
        Helix_ast lit = Helix_get_app_arg(c, Helix_to_app(c, eq), 1);
        check(!Helix_is_numeral_ast(c, lit), "string literal is not a numeral");
        check(!Helix_is_app(c, lit), "string literal is not an app");
        check(Helix_get_ast_kind(c, lit) == HELIX_UNKNOWN_AST, "string literal ast kind != NUMERAL/APP");
        check(std::string(Helix_ast_to_string(c, lit)) == "\"hello\"", "string literal sexpr");
        Helix_ast_vector_dec_ref(c, sv);

        Helix_ast_vector av = Helix_parse_smtlib2_string(
            c, "(declare-const k Int)(assert (= k (! 5 :named five)))");
        check(av != nullptr && Helix_ast_vector_size(c, av) == 1, "parse annotated numeral eq");
        Helix_ast aeq = Helix_ast_vector_get(c, av, 0);
        Helix_ast anum = Helix_get_app_arg(c, Helix_to_app(c, aeq), 1);
        check(Helix_get_ast_kind(c, anum) == HELIX_ANNOTATED_AST, "annotated numeral kind is ANNOTATED");
        check(!Helix_is_app(c, anum), "annotated numeral is not an app");
        check(Helix_is_numeral_ast(c, anum), "annotated numeral is_numeral_ast unwraps annotation");
        Helix_ast_vector_dec_ref(c, av);
    }

    // 2. AST print modes: COMPLIANT vs CSE
    helix::expr x = c.int_const("x");
    helix::expr shared = (x + 1) * (x + 1);
    helix::expr big_e = (shared + shared) > 0;
    c.set_print_mode(HELIX_PRINT_SMTLIB2_COMPLIANT);
    std::string p_comp = big_e.to_string();
    c.set_print_mode(HELIX_PRINT_SMTLIB2_CSE);
    std::string p_cse = big_e.to_string();
    check(!p_comp.empty() && !p_cse.empty(), "both print modes non-empty");
    check(Helix_get_ast_print_mode(c) == HELIX_PRINT_SMTLIB2_CSE, "get_ast_print_mode matches");
    c.set_print_mode(HELIX_PRINT_SMTLIB2_COMPLIANT);

    // 3. De Bruijn Helix_mk_forall / Helix_mk_exists + patterns equality
    helix::sort I = c.int_sort();
    helix::expr v0 = c.variable(0, I); // binds to innermost y
    helix::expr v1 = c.variable(1, I); // binds to outer x
    check(v0.index() == 0 && v1.index() == 1, "de Bruijn bound indices");
    Helix_sort sorts[2] = {I, I};
    Helix_symbol names[2] = {c.str_symbol("x"), c.str_symbol("y")};
    helix::func_decl f = helix::function("f", I, I);
    helix::expr pat_t = f(v0);
    Helix_ast pterms[1] = {pat_t};
    Helix_pattern pat1 = Helix_mk_pattern(c, 1, pterms);
    Helix_pattern pat2 = Helix_mk_pattern(c, 1, pterms);
    check(Helix_is_eq_ast(c, Helix_pattern_to_ast(c, pat1), Helix_pattern_to_ast(c, pat2)),
          "identical pattern ASTs compare equal");
    Helix_pattern pats[1] = {pat1};
    helix::expr q(c, Helix_mk_forall(c, 7, 1, pats, 2, sorts, names, v1 >= v0));
    check(q.is_forall() && q.num_bound() == 2 && q.num_patterns() == 1, "de Bruijn forall shape");
    check(q.bound_name(0).str() == "x" && q.bound_name(1).str() == "y", "de Bruijn var names");
    check(q.bound_sort(0) == I && q.bound_sort(1) == I, "de Bruijn var sorts");

    // 4. check_assumptions + model reflects assumptions + unsat_assumptions subset
    {
        helix::solver s(c, "QF_LIA");
        helix::expr a1 = c.bool_const("a1");
        helix::expr a2 = c.bool_const("a2");
        helix::expr a3 = c.bool_const("a3");
        s.add(helix::implies(a1, x == 10));
        s.add(helix::implies(a2, x >= 20));
        s.add(helix::implies(a3, x >= 0));
        check(s.check({a1, a3}) == helix::sat, "check_assumptions sat");
        helix::model m = s.get_model();
        check(m.eval(a1).is_true() && m.eval(a3).is_true() && m.eval(x).get_numeral_int() == 10,
              "model satisfies assumptions");
        check(s.check({a1, a2, a3}) == helix::unsat, "check_assumptions unsat");
        helix::expr_vector ua = s.unsat_assumptions();
        check(!ua.empty(), "unsat_assumptions non-empty");
        helix::solver uchk(c, "QF_LIA");
        for (const auto& as : s.assertions()) uchk.add(as);
        for (unsigned i = 0; i < ua.size(); ++i) uchk.add(ua[i]);
        check(uchk.check() == helix::unsat, "unsat_assumptions subset is genuinely unsat");
    }

    // 5. Helix_get_decl_kind spot check across theories
    helix::expr bv = c.bv_const("bv", 8);
    check(x.decl().decl_kind() == HELIX_OP_UNINTERPRETED, "decl_kind uninterpreted");
    check((x + 1).decl().decl_kind() == HELIX_OP_ADD, "decl_kind add");
    check((-x).decl().decl_kind() == HELIX_OP_UMINUS, "decl_kind uminus");
    check((x - 1).decl().decl_kind() == HELIX_OP_SUB, "decl_kind sub");
    check((x * 2).decl().decl_kind() == HELIX_OP_MUL, "decl_kind mul");
    check((bv + 1u).decl().decl_kind() == HELIX_OP_BADD, "decl_kind bvadd");
    check(helix::bvsaddo(bv, bv).decl().decl_kind() == HELIX_OP_BSADDO, "decl_kind bvsaddo");
    check(helix::divisible(x, 3).decl().decl_kind() == HELIX_OP_DIVISIBLE, "decl_kind divisible");
    check(helix::select(c.constant("arr", c.array_sort(I, I)), x).decl().decl_kind() == HELIX_OP_SELECT,
          "decl_kind select");

    std::cout << "[PASS] test_numerals_print_modes_and_debruijn\n";
}

void test_12_thread_api_edge_torture() {
    std::atomic<int> failures{0};
    std::vector<std::thread> threads;
    for (int tid = 0; tid < 12; ++tid) {
        threads.emplace_back([tid, &failures]() {
            try {
                for (int iter = 0; iter < 30; ++iter) {
                    if (iter % 2 == 0) {
                        // Non-RC C API context churn with interpolants + error handler
                        Helix_config cfg = Helix_mk_config();
                        Helix_set_param_value(cfg, "interpolants", "true");
                        Helix_context c = Helix_mk_context(cfg);
                        Helix_del_config(cfg);
                        g_err_cb_count = 0;
                        Helix_set_error_handler(c, test_err_handler);
                        Helix_sort I = Helix_mk_int_sort(c);
                        Helix_ast x = Helix_mk_const(c, Helix_mk_string_symbol(c, "x"), I);
                        Helix_ast a = Helix_mk_le(c, x, Helix_mk_int(c, iter, I));
                        Helix_ast b = Helix_mk_ge(c, x, Helix_mk_int(c, iter + 10, I));
                        Helix_solver s = Helix_mk_solver_for_logic(c, Helix_mk_string_symbol(c, "QF_LIA"));
                        Helix_solver_assert(c, s, a);
                        Helix_solver_assert(c, s, b);
                        if (Helix_solver_check(c, s) != HELIX_L_FALSE) ++failures;
                        Helix_ast parts[2] = {a, b};
                        int starts[2] = {0, 0};
                        Helix_ast_vector itps = Helix_solver_get_interpolants(c, s, 2, parts, starts);
                        if (Helix_ast_vector_size(c, itps) != 1) ++failures;
                        Helix_ast_map mp = Helix_mk_ast_map(c);
                        Helix_ast_map_insert(c, mp, x, nullptr);
                        (void)Helix_ast_map_find(c, mp, a);
                        if (g_err_cb_count != 1) ++failures;
                        Helix_del_context(c);
                    } else {
                        // RC C++ API churn: null-slot vectors, assumptions, translate
                        helix::context c;
                        helix::expr x = c.int_const("x");
                        helix::expr a1 = c.bool_const("a1");
                        helix::expr_vector v(c);
                        v.push_back(x);
                        v.resize(3);
                        helix::context c2;
                        helix::expr_vector v2(c2, v);
                        if (v2.size() != 3 || static_cast<bool>(v2[1])) ++failures;
                        helix::solver s(c, "QF_LIA");
                        s.add(helix::implies(a1, x == tid * 100 + iter));
                        if (s.check({a1}) != helix::sat ||
                            s.get_model().eval(x).get_numeral_int() != tid * 100 + iter) ++failures;
                    }
                }
            } catch (const std::exception& e) {
                std::cerr << "Thread " << tid << " err: " << e.what() << "\n";
                ++failures;
            }
        });
    }
    for (auto& t : threads) t.join();
    check(failures.load() == 0, "12-thread API edge torture failed");
    std::cout << "[PASS] test_12_thread_api_edge_torture (12 threads x 30 iters)\n";
}

} // namespace

int run_api_edge_cases_tests() {
    test_non_rc_context_full_surface();
    test_ast_containers_raii_and_self_assign();
    test_numerals_print_modes_and_debruijn();
    test_12_thread_api_edge_torture();
    std::cout << "All API edge-case & non-RC tests passed!\n";
    return 0;
}
