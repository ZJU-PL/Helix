#include <helix/helix++.h>

#include <cassert>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

static void check(bool cond, const char* msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::abort();
    }
}

static void test_qf_lia_lra_and_reset() {
    helix::context c;
    unsigned maj = 0, min = 0, bld = 0, rev = 0;
    helix::get_version(maj, min, bld, rev);
    check(maj == 0 && min == 1 && !helix::get_full_version().empty(), "version");

    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");
    helix::expr r = c.real_const("r");
    helix::solver s(c, "ALL");
    s.add(x + y == 10);
    s.add(x - y == 4);
    s.add(r == helix::to_real(y) + c.real_val(1, 2));
    s.add(x >= 0 && y < 10u);
    s.add(helix::iff(x == 7, y == 3));
    check(s.check() == helix::sat, "LIA+LRA sat");

    helix::model m = s.get_model();
    check(m.eval(x).get_numeral_int() == 7, "x == 7");
    check(m.eval(y).get_numeral_int64() == 3, "y == 3");
    check(m.eval(x + y).get_numeral_uint() == 10u, "x+y == 10");
    check(m.size() >= 3, "model size >= 3");
    check(m.has_interp(x.decl()), "has_interp x");
    check(m.get_const_interp(x.decl()).get_numeral_int() == 7, "const interp x");

    // Reset solver while keeping context exprs alive
    s.push();
    check(s.num_scopes() == 1, "num_scopes == 1");
    s.add(x == 999);
    check(s.check() == helix::unsat, "unsat under push");
    s.pop();
    check(s.check() == helix::sat, "sat after pop");

    s.reset();
    s.add(x == 55);
    check(s.check() == helix::sat, "sat after reset");
    check(s.get_model().eval(x).get_numeral_int() == 55, "x == 55 after reset");
}

static void test_bv_abv_uf_and_multi_solver() {
    helix::context c;
    helix::expr a = c.bv_const("a", 8);
    helix::expr b = c.bv_const("b", 8);
    helix::expr k = c.bv_const("k", 1);
    helix::sort bv8 = c.bv_sort(8);
    helix::expr arr = helix::const_array(bv8, c.bv_val(0u, 8));
    arr = helix::store(arr, a, b);

    helix::solver s_bv(c, "QF_ABV");
    s_bv.add(a == 250u);
    s_bv.add(a + b == 4u);
    s_bv.add(helix::bvuaddo(a, b));
    s_bv.add(helix::rotate_left(a, 8) == a);
    s_bv.add(helix::select(arr, a) == 10u);
    s_bv.add(k == helix::bvcomp(a, a));
    check(s_bv.check() == helix::sat, "QF_ABV sat");
    helix::model mbv = s_bv.get_model();
    check(mbv.eval(b).get_numeral_uint64() == 10ULL, "b == 10");

    // Second solver with different logic on the SAME context
    helix::solver s_uf(c, "QF_UF");
    helix::sort U = c.uninterpreted_sort("U");
    helix::func_decl f = c.function("f", U, U);
    helix::expr u1 = c.constant("u1", U);
    helix::expr u2 = c.constant("u2", U);
    s_uf.add(u1 == u2);
    s_uf.add(f(u1) != f(u2));
    check(s_uf.check() == helix::unsat, "congruence unsat");

    // Verify operators with bool & integer templates have no ambiguity
    helix::expr p = c.bool_const("p");
    check(static_cast<bool>(p == true), "p == true");
    check(static_cast<bool>(false != p), "false != p");
    check(static_cast<bool>(a != 0u), "a != 0u");
    check(static_cast<bool>(1ULL == a), "1ULL == a");
    check(static_cast<bool>((a + 1u) < 10ULL), "unsigned/uint64 arith+cmp templates");
    check(static_cast<bool>((a & 0xffu) == a), "unsigned bitwise template");

    // Symmetric left-side bitwise/mod/ite/array/bv/Z3-alias idioms
    helix::expr sym_bv = ((0xffu & a) | (1u | a)) ^ (0x0f ^ a);
    check(sym_bv.is_bv(), "left-side bitwise ops");
    check(helix::ult(a, 255u).is_bool() && helix::uge(255u, a).is_bool(), "symmetric BV cmp");
    check(helix::shl(1, b).is_bv() && helix::lshr(a, 2).is_bv(), "symmetric BV shifts");
    check(helix::nand(a, b).is_bv() && helix::nor(a, b).is_bv() && helix::xnor(a, b).is_bv(), "nand/nor/xnor");
    check(helix::bvadd_no_overflow(a, b, false).is_bool(), "bvadd_no_overflow");
    check(helix::implies(true, p).is_bool() && helix::iff(p, false).is_bool(), "implies/iff with bool");
    check(helix::ite(p, a, 0).is_bv() && helix::ite(p, 1, a).is_bv() && helix::ite(p, true, p).is_bool(), "ite literals");
    check(a.rotate_left(2).zext(8).sext(8).repeat(1).is_bv(), "expr BV fluent methods");
    check((arr[a] == 10u).is_eq() && (helix::store(arr, 1, 42)[1] == 42).is_eq(), "array indexing + store literals");

    // concat/sum/mk_xor on expr_vector
    helix::expr_vector bvs(c);
    bvs.push_back(a);
    bvs.push_back(b);
    check(helix::concat(bvs).get_sort().bv_size() == 16, "concat(expr_vector)");
    check(helix::sum(bvs).is_bv(), "sum(expr_vector) bv");
    helix::expr_vector bs(c);
    bs.push_back(p);
    bs.push_back(!p);
    check(helix::mk_xor(bs).is_bool(), "mk_xor(expr_vector)");

    // Mixed func_decl operator() and multi-arity functions
    helix::sort I = c.int_sort();
    helix::func_decl g = c.function("g", I, I, I);
    helix::expr xi = c.int_const("gx");
    helix::expr yi = c.int_const("gy");
    check(g(xi, 1).is_app() && g(2, yi).is_app() && g(3, 4).is_app(), "mixed func_decl()");
    check(helix::mod(10, xi).is_int() && (10 % xi).is_int(), "symmetric mod/%");
    helix::func_decl h4 = c.function("h4", I, I, I, I, I);
    check(h4(xi, yi, xi, yi).num_args() == 4, "4-arg func_decl()");

    // Z3-style AST predicates, cast_ast, to_expr/to_sort/to_func_decl, single substitute
    check(helix::to_sort(c, static_cast<Helix_ast>(I)).is_int(), "to_sort");
    check(helix::to_func_decl(c, static_cast<Helix_ast>(g)).arity() == 2, "to_func_decl");
    check(helix::to_expr(c, static_cast<Helix_ast>(xi)).is_int(), "to_expr");
    check(static_cast<helix::ast&>(I).is_sort() && static_cast<helix::ast&>(g).is_func_decl() &&
          static_cast<helix::ast&>(xi).is_expr(), "ast::is_*");
    int iv = 0;
    std::string ns;
    check(c.int_val(7).is_numeral_i(iv) && iv == 7, "is_numeral_i");
    check(c.int_val(7).is_numeral(ns) && ns == "7", "is_numeral(string)");
    check((xi + 1).substitute(xi, c.int_val(9)).simplify().get_numeral_int() == 10, "single substitute");
    check(helix::forall({xi, yi}, xi + yi == yi + xi).is_forall(), "forall initializer_list");
    check(helix::exists(xi, yi, c.int_const("gz"), xi == yi).is_exists(), "exists 3-arg");
    check((!p).is_not() && (p && !p).is_bool() && (p || true).is_bool() && helix::ite(p, xi, yi).is_ite(), "expr predicates");
    check(mbv.num_consts() == mbv.size() && mbv[0].is_const(), "model num_consts/operator[]");

    // Cross-context expr_vector translation, front/back/pop_back, set_enable_exceptions
    helix::expr_vector ev(c);
    ev.push_back(xi);
    ev.push_back(yi);
    check(ev.front().to_string() == "gx" && ev.back().to_string() == "gy", "front/back");
    ev.pop_back();
    check(ev.size() == 1, "pop_back");
    helix::context c_other;
    helix::expr_vector ev2(c_other, ev);
    check(ev2.size() == 1 && ev2[0].is_int(), "cross-context expr_vector");
    check(c.enable_exceptions(), "enable_exceptions default true");
    c.set_enable_exceptions(false);
    check(!c.enable_exceptions(), "set_enable_exceptions(false)");
    c.set_enable_exceptions(true);

    // solver::check(initializer_list) and solver::add(expr_vector)
    helix::solver si_l(c, "QF_UF");
    si_l.add(!(p && c.bool_const("q_init")));
    check(si_l.check({p, c.bool_const("q_init")}) == helix::unsat, "check(initializer_list)");
    helix::expr_vector assert_vec(c);
    assert_vec.push_back(p);
    si_l.add(assert_vec);
    check(si_l.assertions().size() == 2, "add(expr_vector)");
}

static void test_dt_quant_and_containers() {
    helix::context c;
    const char* fnames[2] = {"fst", "snd"};
    helix::sort fsorts[2] = {c.int_sort(), c.int_sort()};
    helix::func_decl mk_pair;
    helix::func_decl_vector projs(c);
    helix::sort pair_s = c.tuple_sort("Pair", 2, fnames, fsorts, mk_pair, projs);
    check(pair_s.is_datatype(), "pair is datatype");

    const char* enames[2] = {"A", "B"};
    helix::func_decl_vector econsts(c), etesters(c);
    helix::sort enum_s = c.enumeration_sort("E", 2, enames, econsts, etesters);
    check(enum_s.is_datatype(), "enum is datatype");

    helix::solver s(c, "ALL");
    helix::expr pv = mk_pair(c.int_val(3), c.int_val(4));
    helix::expr ev = c.constant("ev", enum_s);
    s.add(projs[0](pv) == 3);
    s.add(ev == econsts[0]());
    s.add(etesters[0](ev));
    check(s.check() == helix::sat, "DT sat");

    // Quantifiers
    helix::sort U = c.uninterpreted_sort("UQ");
    helix::func_decl f = c.function("fq", U, U);
    helix::expr qx = c.constant("qx", U);
    helix::solver sq(c, "UF");
    sq.add(helix::forall(qx, f(qx) == qx));
    sq.add(helix::exists(qx, f(qx) != qx));
    check(sq.check() == helix::unsat, "quant unsat");

    // ast_map, expr_vector, substitute, simplify, translate
    helix::expr_vector from(c), to(c);
    helix::expr xi = c.int_const("xi");
    from.push_back(xi);
    to.push_back(c.int_val(40));
    helix::expr res = (xi + 2).substitute(from, to).simplify();
    check(res.get_numeral_int() == 42, "substitute+simplify == 42");

    helix::ast_map am(c);
    am.insert(xi, res);
    check(am.size() == 1 && am.contains(xi), "ast_map insert/contains");
    helix::ast_map am2 = std::move(am);
    check(am2.size() == 1, "ast_map move assign");

    helix::context c2;
    helix::expr tr = (xi + 2).translate(c2);
    check(tr.is_int() && !tr.to_string().empty(), "cross-context translate");
}

static void test_exceptions_cores_proof_interp_parse() {
    helix::config cfg;
    cfg.set("unsat_core", true);
    cfg.set("proof", true);
    cfg.set("interpolants", true);
    helix::context c(cfg);

    helix::expr p = c.bool_const("p");
    helix::expr q = c.bool_const("q");
    helix::solver s(c, "QF_LIA");
    s.add(p, "t1");
    s.add(!p, "t2");
    s.add(q, "t3");
    check(s.check() == helix::unsat, "tracked unsat");
    check(s.unsat_core().size() == 2, "core size 2");
    check(static_cast<bool>(s.proof()), "proof exists");
    check(!s.proof_string().empty(), "proof_string non-empty");

    bool caught = false;
    try {
        (void)s.get_model();
    } catch (const helix::exception&) {
        caught = true;
    }
    check(caught, "exception thrown on get_model for UNSAT");

    // Disable exceptions
    c.enable_exceptions(false);
    helix::model m_empty = s.get_model();
    check(!m_empty, "null model when exceptions disabled");
    check(c.real_val(1, 2).get_numeral_int() == 0, "get_numeral_int non-throwing when exceptions disabled");
    c.enable_exceptions(true);

    // Assumptions
    helix::solver sa(c, "QF_UF");
    helix::expr a = c.bool_const("a");
    helix::expr b = c.bool_const("b");
    sa.add(!(a && b));
    helix::expr_vector as(c);
    as.push_back(a);
    as.push_back(b);
    check(sa.check(as) == helix::unsat, "assumptions unsat");
    check(sa.unsat_assumptions().size() >= 1, "unsat_assumptions non-empty");

    // Interpolants
    helix::solver si(c, "QF_LIA");
    helix::expr ix = c.int_const("ix");
    helix::expr iy = c.int_const("iy");
    helix::expr_vector parts(c);
    parts.push_back(ix >= iy && iy >= 5);
    parts.push_back(ix <= 3);
    si.add(parts[0]);
    si.add(parts[1]);
    check(si.check() == helix::unsat, "interp unsat");
    helix::expr_vector itps = si.interpolants(parts, {0, 1});
    check(itps.size() == 1, "one interpolant");

    // Statistics & SMT-LIB2 parsing
    helix::stats st = si.statistics();
    check(!st.to_string().empty(), "stats to_string");
    helix::stats st2 = std::move(st);
    check(!st2.to_string().empty(), "stats move assign");

    helix::expr_vector parsed = c.parse_string("(declare-const z Int) (assert (= z 7))");
    check(parsed.size() == 1, "parse_string 1 assertion");
    helix::solver sf(c);
    sf.from_string("(set-logic QF_LIA) (declare-const w Int) (assert (= w 9))");
    check(sf.check() == helix::sat, "from_string sat");
    check(sf.to_smt2().find("declare-fun w") != std::string::npos, "to_smt2");
}

static void test_multithreaded_contexts() {
    std::vector<std::thread> threads;
    std::vector<int> ok(4, 0);
    for (int t = 0; t < 4; ++t) {
        threads.emplace_back([t, &ok]() {
            helix::context c;
            helix::solver s(c, "QF_BV");
            helix::expr x = c.bv_const("x", 16);
            helix::expr y = c.bv_const("y", 16);
            s.add(x + y == static_cast<unsigned>(100 + t));
            s.add(x == static_cast<unsigned>(40 + t));
            if (s.check() == helix::sat && s.get_model().eval(y).get_numeral_uint() == 60u) {
                ok[t] = 1;
            }
        });
    }
    for (auto& th : threads) th.join();
    for (int v : ok) check(v == 1, "threaded context solved accurately");
}

static void test_fp_cpp_api() {
    helix::context c;
    helix::sort s16 = c.fpa_sort<16>();
    helix::sort s32 = c.fpa_sort<32>();
    helix::sort s64 = c.fpa_sort<64>();
    helix::sort rm_s = c.fpa_rounding_mode();
    check(s16.is_fpa() && s16.fpa_ebits() == 5 && s16.fpa_sbits() == 11, "cpp fp16 sort");
    check(s32.is_fpa() && s32.fpa_ebits() == 8 && s32.fpa_sbits() == 24, "cpp fp32 sort");
    check(s64.is_fpa() && s64.fpa_ebits() == 11 && s64.fpa_sbits() == 53, "cpp fp64 sort");
    check(rm_s.is_fpa_rm(), "cpp rm sort");

    helix::expr x = c.fpa_const("x", 5, 11);
    helix::expr y = c.fpa_const("y", 5, 11);
    helix::expr rm = c.fpa_rm_const("rm");
    check(x.is_fpa() && rm.is_fpa_rm(), "cpp fp/rm expr predicates");

    helix::expr rne = helix::fpa_rne(c);
    helix::expr rtz = helix::fpa_rtz(c);
    helix::expr f1 = c.fpa_val(3.5f);
    helix::expr f2 = c.fpa_val(-1.25);
    check(f1.is_fpa() && f1.get_sort().fpa_ebits() == 8, "cpp fpa_val(float)");
    check(f2.is_fpa() && f2.get_sort().fpa_ebits() == 11, "cpp fpa_val(double)");

    helix::solver s(c, "QF_BVFP");
    helix::expr c2 = helix::fpa_to_fp(rne, c.real_val(2, 1), s16);
    helix::expr c6 = helix::fpa_to_fp(rne, c.real_val(6, 1), s16);
    s.add(helix::fpa_eq(helix::fpa_fma(rne, x, c2, y), c6));
    s.add(helix::fpa_eq(y, c2));
    s.add(helix::fpa_is_normal(x));
    check(s.check() == helix::sat, "cpp fp fma SAT");
    helix::model m = s.get_model();
    helix::expr xv = m.eval(x, true);
    check(xv.get_numeral_double() == 2.0, "cpp fp model x == 2.0");

    // Partial op + conversion round-trip
    helix::expr sbv = helix::fpa_to_sbv(rtz, x, 8);
    s.push();
    s.add(sbv == c.bv_val(2, 8));
    check(s.check() == helix::sat, "cpp fp to_sbv SAT");
    s.pop();

    // Thread-safety across concurrent FP contexts (MPFR thread-local exponent range + SymFPU)
    std::vector<std::thread> threads;
    std::vector<int> ok(4, 0);
    for (int t = 0; t < 4; ++t) {
        threads.emplace_back([t, &ok]() {
            helix::context tc;
            helix::sort tfp = tc.fpa_sort(5, 11);
            helix::solver ts(tc, "QF_FP");
            helix::expr a = tc.fpa_const("a", 5, 11);
            // Keep sum in [2.25, 3.0] so ULP(sum) == ULP(2.0) == 2^-9 and a == 2.0 is unique.
            helix::expr b = helix::fpa_to_fp(helix::fpa_rne(tc), tc.real_val(t + 1, 4), tfp);
            helix::expr sum = helix::fpa_to_fp(helix::fpa_rne(tc), tc.real_val(t + 9, 4), tfp);
            helix::expr eq = helix::fpa_eq(helix::fpa_add(helix::fpa_rne(tc), a, b), sum);
            ts.add(eq);
            if (ts.check() == helix::sat) {
                helix::model tm = ts.get_model();
                if (tm.eval(a, true).get_numeral_double() == 2.0 && tm.eval(eq, true).is_true()) {
                    ok[t] = 1;
                }
            }
        });
    }
    for (auto& th : threads) th.join();
    for (int v : ok) check(v == 1, "threaded FP context solved accurately");

    // ModelBuilder::evaluate() on FP operators under ALL logic (bv_model_active_ == false)
    // plus snapshot model evaluation after translation.
    {
        helix::solver s_all(c);
        s_all.add(c.bool_val(true));
        check(s_all.check() == helix::sat, "cpp ALL BoolVal(true) SAT");
        helix::model m_all = s_all.get_model();
        helix::expr v15 = c.fpa_val(1.5f);
        helix::expr v25 = c.fpa_val(2.5f);
        helix::expr sum_e = helix::fpa_add(rne, v15, v25);
        helix::expr lt_e = helix::fpa_lt(v15, v25);
        check(m_all.eval(sum_e, true).get_numeral_double() == 4.0, "cpp ALL ModelBuilder fpAdd == 4.0");
        check(m_all.eval(lt_e, true).is_true(), "cpp ALL ModelBuilder fpLT == true");

        // Translate model to fresh context to force eval_snapshot() path
        helix::context c2;
        helix::model m_snap(m_all, c2, helix::model::translate{});
        helix::expr s_sum = helix::fpa_add(helix::fpa_rne(c2), c2.fpa_val(1.5f), c2.fpa_val(2.5f));
        helix::expr s_lt = helix::fpa_lt(c2.fpa_val(1.5f), c2.fpa_val(2.5f));
        check(m_snap.eval(s_sum, true).get_numeral_double() == 4.0, "cpp snapshot eval fpAdd == 4.0");
        check(m_snap.eval(s_lt, true).is_true(), "cpp snapshot eval fpLT == true");
    }

    // Optimize with FP+BV and MaxSMT with FP soft constraints
    {
        helix::optimize opt(c);
        helix::expr b = c.bv_const("opt_b", 8);
        helix::expr ten = helix::fpa_to_fp(rne, c.real_val(10, 1), s16);
        helix::expr cond = helix::fpa_lt(helix::fpa_to_fp_unsigned(rne, b, s16), ten);
        opt.add(cond);
        auto h = opt.maximize(b);
        check(opt.check() == helix::sat, "cpp Optimize FP+BV SAT");
        check(opt.upper(h).get_numeral_int64() == 9, "cpp Optimize FP+BV max b == 9");
        check(opt.get_model().eval(cond, true).is_true(), "cpp Optimize FP+BV model eval true");
    }
    for (const char* eng : {"maxres", "rc2", "linear"}) {
        helix::context oc;
        helix::optimize opt(oc);
        helix::params p(oc);
        p.set("maxsat_engine", eng);
        opt.set(p);
        helix::expr fx = oc.fpa_const("fx", 5, 11);
        helix::expr fy = oc.fpa_const("fy", 5, 11);
        opt.add(helix::fpa_is_normal(fx));
        opt.add(helix::fpa_is_normal(fy));
        auto h = opt.add_soft(helix::fpa_lt(fx, fy), "3", "c");
        opt.add_soft(helix::fpa_gt(fx, fy), "5", "c");
        check(opt.check() == helix::sat, "cpp Optimize FP MaxSMT SAT");
        check(opt.upper(h).get_numeral_int64() == 3, "cpp Optimize FP MaxSMT cost == 3");
    }

    // GoalMetrics probes and tactics on pure FP goals (including const Real in to_fp)
    {
        helix::goal g(c);
        g.add(helix::fpa_lt(x, y));
        check(helix::probe(c, "is-qfuf")(g) == 0.0, "cpp probe is-qfuf == 0 on FP goal");
        check(helix::probe(c, "is-qfbv")(g) == 0.0, "cpp probe is-qfbv == 0 on FP goal");
        check(helix::probe(c, "is-qfaufbv")(g) == 0.0, "cpp probe is-qfaufbv == 0 on FP goal");
        check(helix::probe(c, "is-qfauflia")(g) == 0.0, "cpp probe is-qfauflia == 0 on FP goal");
        check(helix::probe(c, "is-qffp")(g) == 1.0, "cpp probe is-qffp == 1 on FP goal");
        check(helix::probe(c, "is-qfbvfp")(g) == 1.0, "cpp probe is-qfbvfp == 1 on FP goal");
        check(helix::probe(c, "has-fp")(g) == 1.0, "cpp probe has-fp == 1 on FP goal");

        helix::goal g_tofp(c);
        g_tofp.add(x == helix::fpa_to_fp(rne, c.real_val(3, 2), s16));
        check(helix::probe(c, "is-qffp")(g_tofp) == 1.0, "cpp probe is-qffp == 1 on to_fp(const Real)");
        check(helix::probe(c, "is-qfbvfp")(g_tofp) == 1.0, "cpp probe is-qfbvfp == 1 on to_fp(const Real)");
        check(helix::probe(c, "is-qflra")(g_tofp) == 0.0, "cpp probe is-qflra == 0 on to_fp(const Real)");

        helix::goal g_symr(c);
        g_symr.add(x == helix::fpa_to_fp(rne, c.real_const("sym_r"), s16));
        check(helix::probe(c, "is-qffp")(g_symr) == 0.0, "cpp probe is-qffp == 0 on to_fp(symbolic Real)");
        check(helix::probe(c, "is-qfbvfp")(g_symr) == 0.0, "cpp probe is-qfbvfp == 0 on to_fp(symbolic Real)");

        helix::tactic t_qffp(c, "qffp");
        helix::apply_result ar = t_qffp(g);
        check(ar.size() == 1 && !ar[0].inconsistent() && ar[0].size() == 0, "cpp tactic qffp decides SAT");
    }

    // Partial FP ops preserved across Optimize model & cross-context model translation
    {
        helix::optimize opt(c);
        helix::expr bv = c.bv_const("p_bv", 8);
        helix::expr pz = helix::fpa_pos_zero(s16);
        helix::expr nz = helix::fpa_neg_zero(s16);
        helix::expr nan16 = helix::fpa_nan(s16);
        opt.add(helix::fpa_min(pz, nz) == pz);
        opt.add(helix::fpa_to_ubv(rne, nan16, 8) == c.bv_val(5, 8));
        opt.add(helix::ult(bv, c.bv_val(5, 8)));
        auto h = opt.maximize(bv);
        check(opt.check() == helix::sat, "cpp Optimize partial FP ops SAT");
        check(opt.upper(h).get_numeral_int64() == 4, "cpp Optimize partial FP ops max bv == 4");
        helix::model om = opt.get_model();
        check(om.eval(helix::fpa_min(pz, nz) == pz, false).is_true(),
              "cpp Optimize model preserves fp.min(+0,-0) == +0");
        check(om.eval(helix::fpa_to_ubv(rne, nan16, 8), false).get_numeral_int64() == 5,
              "cpp Optimize model preserves fp.to_ubv(RNE, NaN) == 5");

        helix::context c2;
        helix::model om2(om, c2, helix::model::translate{});
        helix::sort s16_2 = c2.fpa_sort<16>();
        check(om2.eval(helix::fpa_min(helix::fpa_pos_zero(s16_2), helix::fpa_neg_zero(s16_2)) ==
                       helix::fpa_pos_zero(s16_2), false).is_true(),
              "cpp translated model preserves fp.min(+0,-0) == +0");
        check(om2.eval(helix::fpa_to_ubv(helix::fpa_rne(c2), helix::fpa_nan(s16_2), 8), false).get_numeral_int64() == 5,
              "cpp translated model preserves fp.to_ubv(RNE, NaN) == 5");
    }

    // Optimize C++ wrapper: get_help / help, get_box_model, register_on_model + dynamic add()
    {
        helix::context oc;
        helix::optimize opt(oc);
        std::string h1 = opt.get_help();
        std::string h2 = opt.help();
        check(!h1.empty() && h1 == h2 && h1.find("maxsat_engine") != std::string::npos,
              "cpp optimize get_help/help");

        // Box model per objective
        helix::params bp(oc);
        bp.set("priority", "box");
        opt.set(bp);
        helix::expr x = oc.int_const("bx");
        helix::expr y = oc.int_const("by");
        opt.add(x >= 0);
        opt.add(y >= 0);
        opt.add(x + y <= 7);
        auto hx = opt.maximize(x);
        auto hy = opt.maximize(y);
        check(opt.check() == helix::sat, "cpp optimize box SAT");
        check(opt.get_box_model(hx).eval(x, true).get_numeral_int64() == 7, "cpp get_box_model(hx) == 7");
        check(opt.get_box_model(hy).eval(y, true).get_numeral_int64() == 7, "cpp get_box_model(hy) == 7");

        // register_on_model + dynamic constraint addition inside callback
        helix::optimize opt_cb(oc);
        helix::expr z = oc.int_const("cbz");
        opt_cb.add(z >= 0);
        opt_cb.add(z <= 10);
        auto hz = opt_cb.maximize(z);
        helix::model cb_m(oc);
        struct CbState {
            helix::optimize* opt;
            helix::model* m;
            helix::expr z;
            int calls = 0;
        } st{&opt_cb, &cb_m, z, 0};
        auto eh = [](void* p) {
            auto* s = static_cast<CbState*>(p);
            ++s->calls;
            int64_t v = s->m->eval(s->z, true).get_numeral_int64();
            if (v >= 5) {
                s->opt->add(s->z <= 4);
            }
        };
        opt_cb.register_on_model(cb_m, &st, eh);
        check(opt_cb.check() == helix::sat, "cpp register_on_model SAT");
        check(st.calls >= 1 && opt_cb.upper(hz).get_numeral_int64() == 4,
              "cpp register_on_model dynamic cut == 4");
        opt_cb.clear_on_model();
    }
}

static void test_mcsat_cpp_api() {
#ifdef HELIX_HAS_LIBPOLY
    helix::context c;

    // 1. QF_NRA irrational algebraic root: x^2 == 2 /\ x > 0
    {
        helix::expr x = c.real_const("x");
        helix::expr y = c.real_const("y");
        helix::solver s(c, "QF_NRA");
        s.add(x * x == c.real_val(2));
        s.add(x > c.real_val(0));
        check(s.check() == helix::sat, "cpp QF_NRA sqrt(2) SAT");

        helix::model m = s.get_model();
        check(m.has_interp(x.decl()), "cpp QF_NRA has_interp(x)");
        helix::expr ci = m.get_const_interp(x.decl());
        check(ci.to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA const_interp is root-obj");
        helix::expr ev_x = m.eval(x);
        check(ev_x.to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA model.eval(x) is root-obj");
        check(m.eval(ev_x).to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA live model.eval(root-obj) preserves root-obj");
        check(m.eval(x == ev_x).is_true(), "cpp QF_NRA live model.eval(x == root-obj)");
        check(m.eval(ev_x * ev_x == c.real_val(2)).is_true(),
              "cpp QF_NRA live model.eval(root-obj^2 == 2)");
        check(m.eval(x * x == c.real_val(2)).is_true(), "cpp QF_NRA model.eval(x*x == 2)");
        check(m.eval(x > c.real_val(0)).is_true(), "cpp QF_NRA model.eval(x > 0)");
        check(m.eval(x * x).to_string() == "2.0", "cpp QF_NRA model.eval(x*x) == 2.0");
        check(m.to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA model.to_string() has root-obj");

        // Cross-context model translation with root-obj & compound algebraic evaluation
        helix::context c2;
        helix::model m2(m, c2, helix::model::translate{});
        helix::expr x2 = c2.real_const("x");
        check(m2.to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA translated model has root-obj");
        check(m2.eval(x2 * x2 == c2.real_val(2)).is_true(),
              "cpp QF_NRA translated model.eval(x2*x2 == 2)");
        check(m2.eval(x2 * x2).to_string() == "2.0",
              "cpp QF_NRA translated model.eval(x2*x2) == 2.0");
        check(m2.eval(x2 > c2.real_val(1) && x2 < c2.real_val(2)).is_true(),
              "cpp QF_NRA translated model.eval(1 < x2 < 2)");
        check(m2.eval(x2 == m2.eval(x2)).is_true(),
              "cpp QF_NRA translated model.eval(x2 == root-obj)");

        // push/pop on QF_NRA (also checks stale snapshot m.eval on compound root-obj terms)
        s.push();
        check(m.eval(x).to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA stale model.eval(x) is root-obj");
        check(m.eval(ev_x).to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA stale model.eval(root-obj) is root-obj");
        check(m.eval(x == ev_x).is_true(), "cpp QF_NRA stale model.eval(x == root-obj)");
        check(m.eval(x * x == c.real_val(2)).is_true(),
              "cpp QF_NRA stale model.eval(x*x == 2)");
        check(m.eval(x * x).to_string() == "2.0",
              "cpp QF_NRA stale model.eval(x*x) == 2.0");
        check(m.eval(x > c.real_val(1) && x < c.real_val(2)).is_true(),
              "cpp QF_NRA stale model.eval(1 < x < 2)");
        check(m.eval(x + c.real_val(1)).to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA stale model.eval(x + 1) is root-obj");
        check(m.eval((x + c.real_val(1)) * (x - c.real_val(1)) == c.real_val(1)).is_true(),
              "cpp QF_NRA stale model.eval((x+1)*(x-1) == 1)");
        check(m.eval(helix::to_int(x)).get_numeral_int64() == 1,
              "cpp QF_NRA stale model.eval(to_int(x)) == 1");
        check(m.eval(helix::is_int(x)).is_false(),
              "cpp QF_NRA stale model.eval(is_int(x)) == false");
        s.add(x < c.real_val(1));
        check(s.check() == helix::unsat, "cpp QF_NRA push x < 1 UNSAT");
        s.pop();
        check(s.check() == helix::sat, "cpp QF_NRA pop SAT");

        // CAD conflict + assumptions + unsat_assumptions
        helix::expr a = c.bool_const("a");
        helix::expr b = c.bool_const("b");
        helix::expr d = c.bool_const("d");
        s.push();
        s.add(x * x + y * y < c.real_val(1));
        s.add(helix::implies(a, x + y > c.real_val(2)));
        s.add(helix::implies(b, y > c.real_val(0)));
        s.add(helix::implies(d, x < c.real_val(5)));
        // Under x^2 == 2 (from base), x^2 + y^2 < 1 is already UNSAT; test in clean solver too.
        check(s.check() == helix::unsat, "cpp QF_NRA circle conflict UNSAT");
        s.pop();

        // Assumptions on circle x^2 + y^2 == 1 in fresh QF_NRA solver
        helix::solver sa(c, "QF_NRA");
        sa.add(x * x + y * y == c.real_val(1));
        sa.add(helix::implies(a, x > c.real_val(2)));
        sa.add(helix::implies(b, y >= c.real_val(0)));
        sa.add(helix::implies(d, x < c.real_val(5)));
        helix::expr_vector assumps(c);
        assumps.push_back(a);
        assumps.push_back(b);
        assumps.push_back(d);
        check(sa.check(assumps) == helix::unsat, "cpp QF_NRA assumptions UNSAT");
        helix::expr_vector core = sa.unsat_assumptions();
        check(core.size() >= 1, "cpp QF_NRA unsat_assumptions non-empty");
        bool found_a = false;
        for (unsigned i = 0; i < core.size(); ++i) {
            if (core[i].to_string() == "a") found_a = true;
        }
        check(found_a, "cpp QF_NRA unsat_assumptions contains a");

        helix::expr_vector sat_assumps(c);
        sat_assumps.push_back(b);
        sat_assumps.push_back(d);
        check(sa.check(sat_assumps) == helix::sat, "cpp QF_NRA sat assumptions SAT");

        // reset()
        sa.reset();
        sa.add(x * x == c.real_val(9));
        sa.add(x > c.real_val(0));
        check(sa.check() == helix::sat, "cpp QF_NRA reset SAT");
        check(sa.get_model().eval(x == c.real_val(3)).is_true(), "cpp QF_NRA reset x == 3");
    }

    // 2. QF_NIA SAT, UNSAT, push/pop, assumptions, model.eval
    {
        helix::expr xi = c.int_const("xi");
        helix::expr yi = c.int_const("yi");
        helix::expr zi = c.int_const("zi");
        helix::solver s(c, "QF_NIA");
        s.add(xi > 0);
        s.add(yi > 0);
        s.add(zi > 0);
        s.add(xi * xi + yi * yi == zi * zi);
        check(s.check() == helix::sat, "cpp QF_NIA Pythagorean SAT");

        helix::model m = s.get_model();
        int64_t xv = m.eval(xi).get_numeral_int64();
        int64_t yv = m.eval(yi).get_numeral_int64();
        int64_t zv = m.eval(zi).get_numeral_int64();
        check(xv > 0 && yv > 0 && zv > 0 && xv * xv + yv * yv == zv * zv,
              "cpp QF_NIA Pythagorean model verified");
        check(m.eval(xi * xi + yi * yi == zi * zi).is_true(),
              "cpp QF_NIA model.eval formula true");

        // Push prime-factoring UNSAT constraint, then pop
        s.push();
        s.add(xi * yi == 7);
        s.add(xi > 1 && xi < 7);
        s.add(yi > 1 && yi < 7);
        check(s.check() == helix::unsat, "cpp QF_NIA prime factoring UNSAT");
        s.pop();
        check(s.check() == helix::sat, "cpp QF_NIA pop back to SAT");

        // Assumptions on QF_NIA
        helix::expr p = c.bool_const("nia_p");
        helix::expr q = c.bool_const("nia_q");
        s.add(helix::implies(p, xi * xi == 2));
        s.add(helix::implies(q, zi >= 5));
        check(s.check({p, q}) == helix::unsat, "cpp QF_NIA assumptions UNSAT");
        helix::expr_vector ucore = s.unsat_assumptions();
        check(ucore.size() >= 1, "cpp QF_NIA unsat_assumptions non-empty");
        bool has_p = false;
        for (unsigned i = 0; i < ucore.size(); ++i) {
            if (ucore[i].to_string() == "nia_p") has_p = true;
        }
        check(has_p, "cpp QF_NIA unsat_assumptions contains nia_p");
        check(s.check({q}) == helix::sat, "cpp QF_NIA sat assumption SAT");
    }

    // 3. QF_NIRA mixed Int/Real + solver::from_string with QF_NRA irrational root
    {
        helix::expr k = c.int_const("nira_k");
        helix::expr r = c.real_const("nira_r");
        helix::solver s(c, "QF_NIRA");
        s.add(r * r == c.real_val(2));
        s.add(r > c.real_val(0));
        s.add(helix::to_real(k) < r);
        s.add(r < helix::to_real(k + 1));
        check(s.check() == helix::sat, "cpp QF_NIRA mixed Int/Real SAT");
        helix::model m = s.get_model();
        check(m.eval(k).get_numeral_int64() == 1, "cpp QF_NIRA k == 1");
        check(m.eval(r * r == c.real_val(2)).is_true(), "cpp QF_NIRA r^2 == 2");

        helix::solver sf(c, "QF_NRA");
        sf.from_string("(declare-const u Real)(assert (= (* u u) 3.0))(assert (> u 0.0))");
        check(sf.check() == helix::sat, "cpp QF_NRA from_string SAT");
        helix::model mf = sf.get_model();
        helix::expr u = c.real_const("u");
        check(mf.eval(u).to_string().find("root-obj") != std::string::npos,
              "cpp QF_NRA from_string root-obj");
        check(mf.eval(u * u == c.real_val(3)).is_true(), "cpp QF_NRA from_string u^2 == 3");
    }
#endif
}

static void test_fixedpoint_cpp_api() {
    helix::context c;

    // 1. Safe counting loop + cover_delta verification + incremental push/pop
    {
        helix::fixedpoint fp(c);
        helix::sort is = c.int_sort();
        helix::func_decl Inv = c.function("Inv", is, c.bool_sort());
        fp.register_relation(Inv);

        helix::expr x = c.int_const("x");
        fp.add_rule(Inv(c.int_val(0)), "init");
        fp.add_rule(helix::forall(x, helix::implies(Inv(x) && x < 10000, Inv(x + 1))), "step");

        helix::expr bad = helix::exists(x, Inv(x) && (x < 0 || x > 10000));
        check(fp.query(bad) == helix::unsat, "cpp fp counting loop safe (unsat)");
        helix::expr inv = fp.get_cover_delta(-1, Inv);
        check(!inv.to_string().empty(), "cpp fp cover_delta non-empty");

        // Verify cover_delta excludes -1 and includes 0
        helix::expr_vector v0(c); v0.push_back(c.int_val(0));
        helix::expr_vector vm1(c); vm1.push_back(c.int_val(-1));
        helix::solver s(c);
        s.add(inv.substitute(v0));
        check(s.check() == helix::sat, "cpp fp cover_delta holds at 0");
        helix::solver s2(c);
        s2.add(inv.substitute(vm1));
        check(s2.check() == helix::unsat, "cpp fp cover_delta rejects -1");

        // Push bad fact -> SAT, pop -> UNSAT
        fp.push();
        helix::expr_vector bad_f(c); bad_f.push_back(c.int_val(-7));
        fp.add_fact(Inv, bad_f);
        check(fp.query(bad) == helix::sat, "cpp fp pushed bad fact SAT");
        fp.pop();
        check(fp.query(bad) == helix::unsat, "cpp fp popped back to UNSAT");
    }

    // 2. 32-bit BitVec CHC via C++ fixedpoint API
    {
        helix::fixedpoint fp(c);
        helix::sort bv32 = c.bv_sort(32);
        helix::func_decl Loop = c.function("Loop", bv32, c.bool_sort());
        fp.register_relation(Loop);

        helix::expr v = c.bv_const("v", 32);
        fp.add_rule(Loop(c.bv_val(0, 32)));
        fp.add_rule(helix::forall(v, helix::implies(Loop(v) && helix::ult(v, c.bv_val(50000, 32)),
                                                    Loop(v + c.bv_val(1, 32)))));
        helix::expr q_bad = helix::exists(v, Loop(v) && helix::ugt(v, c.bv_val(50000, 32)));
        check(fp.query(q_bad) == helix::unsat, "cpp fp 32-bit BV counting loop safe");
    }

    // 3. from_string with both `(declare-rel)/(rule)/(query)` and Spacer engine params
    {
        helix::fixedpoint fp(c);
        helix::params p(c);
        p.set("engine", "spacer");
        fp.set(p);
        helix::expr_vector qs = fp.from_string(
            "(declare-rel S (Int))\n"
            "(declare-var k Int)\n"
            "(rule (S 0))\n"
            "(rule (=> (S k) (S (+ k 2))))\n"
            "(query (and (S k) (< k 0)))\n");
        check(qs.size() == 1, "cpp fp from_string 1 query");
        check(fp.query(qs[0]) == helix::unsat, "cpp fp spacer safe query unsat");
        check(fp.statistics().size() >= 4, "cpp fp statistics non-empty");
        check(!fp.to_string().empty(), "cpp fp to_string non-empty");
    }

    // 4. Regression tests: from_file error, malformed from_string, update_rule, multi-rel query,
    //    well-typed get_answer after Slicer, and spacer get_num_levels/get_cover_delta(1, ...)
    {
        helix::fixedpoint fp(c);
        bool caught_bad = false;
        try { (void)fp.from_string("(declare-rel Z (Int)) (rule (Z 0)"); }
        catch (const helix::exception&) { caught_bad = true; }
        check(caught_bad, "cpp fp malformed from_string throws helix::exception");

        bool caught_file = false;
        try { (void)fp.from_file("/nonexistent/helix_cpp_fp_missing.smt2"); }
        catch (const helix::exception&) { caught_file = true; }
        check(caught_file, "cpp fp missing from_file throws helix::exception");

        helix::func_decl R1 = c.function("CppR1", c.int_sort(), c.bool_sort());
        helix::func_decl R2 = c.function("CppR2", c.int_sort(), c.bool_sort());
        fp.register_relation(R1);
        fp.register_relation(R2);
        fp.add_rule(R1(c.int_val(0)), "init_r");
        helix::func_decl_vector rvec(c);
        rvec.push_back(R1);
        rvec.push_back(R2);
        check(fp.query(rvec) == helix::sat, "cpp fp query(2 rels) SAT");
        fp.update_rule(R2(c.int_val(7)), "init_r");
        helix::func_decl_vector only_r1(c);
        only_r1.push_back(R1);
        check(fp.query(only_r1) == helix::unsat, "cpp fp update_rule changed R1 to unsat");
        check(fp.query(rvec) == helix::sat, "cpp fp update_rule kept (R1|R2) sat");

        // Spacer get_num_levels + get_cover_delta(1, ...) + well-typed get_answer after Slicer
        helix::fixedpoint fp_sl(c);
        helix::params p_ceg(c);
        p_ceg.set("engine", "cegar");
        fp_sl.set(p_ceg);
        helix::sort is = c.int_sort();
        helix::func_decl P2 = c.function("CppP2", is, is, c.bool_sort());
        fp_sl.register_relation(P2);
        helix::expr x = c.int_const("sx"), y = c.int_const("sy");
        fp_sl.add_rule(P2(c.int_val(0), c.int_val(99)));
        fp_sl.add_rule(helix::forall(x, y, helix::implies(P2(x, y) && x < 3, P2(x + 1, y))));
        check(fp_sl.query(helix::exists(x, y, P2(x, y) && x == 2)) == helix::sat,
              "cpp fp sliced P2 reachable SAT");
        helix::expr ans = fp_sl.get_answer();
        check(ans.num_args() >= 1, "cpp fp get_answer non-empty");
        for (unsigned i = 0; i < ans.num_args(); ++i) {
            check(ans.arg(i).num_args() == 2, "cpp fp get_answer preserves original arity 2");
        }
    }
}

static void test_ff_cpp_api() {
    helix::context c;

    // 1. Sorts, size inspection, invalid prime exception
    helix::sort f7 = c.ff_sort(7);
    helix::sort f13 = c.ff_sort("13");
    const std::string bn254 = "21888242871839275222246405745257275088548364400416034343698204186575808495617";
    helix::sort fbig = c.ff_sort(bn254);

    check(f7.is_finite_field() && f7.ff_size() == "7", "cpp ff_sort(7)");
    check(f13.is_finite_field() && f13.ff_size() == "13", "cpp ff_sort(13)");
    check(fbig.is_finite_field() && fbig.ff_size() == bn254, "cpp ff_sort(bn254)");
    check(f7 != f13, "cpp distinct FF sorts");

    bool caught_composite = false;
    try { (void)c.ff_sort(15); } catch (const helix::exception&) { caught_composite = true; }
    check(caught_composite, "cpp ff_sort(15) throws");

    // 2. Overloaded operators +, -, unary -, *, ==, !=, sum(), ff_bitsum
    helix::expr x = c.ff_const("x", f7);
    helix::expr y = c.ff_const("y", f7);
    helix::expr b0 = c.ff_const("b0", f7);
    helix::expr b1 = c.ff_const("b1", f7);
    helix::expr b2 = c.ff_const("b2", f7);

    helix::solver s(c);
    s.add(x * x == 2);
    s.add(x + y == 0);
    s.add(-x == y);
    s.add(b0 * (b0 - 1) == 0);
    s.add(b1 * (b1 - 1) == 0);
    s.add(b2 * (b2 - 1) == 0);
    helix::expr_vector bits(c);
    bits.push_back(b0);
    bits.push_back(b1);
    bits.push_back(b2);
    s.add(helix::ff_bitsum(bits) == 5); // 5 = 1 + 0*2 + 1*4 => b0=1, b1=0, b2=1

    check(s.check() == helix::sat, "cpp FF system SAT");
    helix::model m = s.get_model();
    int64_t xv = m.eval(x, true).as_int64();
    int64_t yv = m.eval(y, true).as_int64();
    check((xv * xv) % 7 == 2 && (xv + yv) % 7 == 0, "cpp FF model x,y exact");
    check(m.eval(b0, true).as_int64() == 1 &&
          m.eval(b1, true).as_int64() == 0 &&
          m.eval(b2, true).as_int64() == 1, "cpp FF bitsum model exact");

    // 3. Simultaneous multi-field + UF + Arrays + push/pop
    helix::expr u = c.ff_const("u", f13);
    helix::func_decl h = c.function("h", f7, f13);
    helix::expr arr = c.constant("arr", c.array_sort(f7, f13));
    s.push();
    s.add(u * u == 3); // 4^2 = 16 = 3 mod 13, 9^2 = 81 = 3 mod 13
    s.add(h(x) == u);
    s.add(helix::select(helix::store(arr, x, u), x) == h(x));
    check(s.check() == helix::sat, "cpp multi-field UF+Array SAT");
    helix::model m2 = s.get_model();
    int64_t uv = m2.eval(u, true).as_int64();
    check((uv * uv) % 13 == 3, "cpp multi-field u^2 == 3 mod 13");

    s.push();
    s.add(x == y); // x == -x with x != 0 is UNSAT in F_7
    check(s.check() == helix::unsat, "cpp multi-field pushed UNSAT");
    s.pop();
    check(s.check() == helix::sat, "cpp multi-field popped back to SAT");
    s.pop();

    // 4. 254-bit BN254 prime field equation: 2*k == 1 => k == (p+1)/2
    helix::solver sbig(c);
    helix::expr k = c.ff_const("k", fbig);
    sbig.add(2 * k == 1);
    check(sbig.check() == helix::sat, "cpp BN254 2*k==1 SAT");
    std::string kv = sbig.get_model().eval(k, true).get_numeral_string();
    check(kv == "10944121435919637611123202872628637544274182200208017171849102093287904247809",
          "cpp BN254 exact 254-bit inverse of 2");
}

int run_cpp_api_tests() {
    test_qf_lia_lra_and_reset();
    test_bv_abv_uf_and_multi_solver();
    test_dt_quant_and_containers();
    test_exceptions_cores_proof_interp_parse();
    test_multithreaded_contexts();
    test_fp_cpp_api();
    test_mcsat_cpp_api();
    test_fixedpoint_cpp_api();
    test_ff_cpp_api();
    std::cout << "All C++20 API tests passed!\n";
    return 0;
}
