#include <helix/helix++.h>

#include <cstdlib>
#include <iostream>
#include <memory>
#include <string>

namespace {

void check(bool cond, const char* msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::exit(1);
    }
}

void test_parser_context_and_to_apps() {
    helix::context c;
    helix::sort U = c.uninterpreted_sort("Tag");
    helix::sort I = c.int_sort();
    helix::func_decl f = c.function("ext_fn", U, I);
    helix::func_decl g = c.function("ext_g", I, I);

    helix::parser_context pc(c);
    check(static_cast<bool>(pc), "parser_context bool");
    pc.add_sort(U);
    pc.add_decl(f);
    pc.add_sort(g); // z3++.h-compatible add_sort(func_decl) overload

    helix::parser_context pc2 = pc;
    pc = std::move(pc2);
    check(static_cast<bool>(pc), "parser_context copy/move");

    auto v1 = pc.parse_string(
        "(define-sort MyI () Int)"
        "(declare-datatype Pair ((mkP (p1 MyI) (p2 MyI))))"
        "(declare-const t1 Tag) (declare-const pp Pair)"
        "(assert (= (ext_fn t1) (p1 pp)))");
    check(v1.size() == 1, "parser_context step 1 count");

    // Syntax error recovery
    c.set_enable_exceptions(false);
    auto verr = pc.parse_string("(assert (= 1 ))");
    (void)verr;
    check(Helix_get_error_code(c) != HELIX_OK, "parser_context syntax error sets code");
    Helix_context_reset_error_code(c);
    c.set_enable_exceptions(true);

    // Follow-up parse retains declarations, define-sort, datatypes, and supports quoted symbols
    auto v2 = pc.parse_string(
        "(define-fun sumP ((q Pair)) Int (+ (p1 q) (p2 q)))"
        "(declare-const |a b| Int)"
        "(assert (= (p1 pp) 3)) (assert (= (p2 pp) 4))"
        "(assert (= (sumP pp) 7)) (assert (= |a b| (ext_g (ext_fn t1))))");
    check(v2.size() == 4, "parser_context step 2 count");

    helix::solver s(c, "ALL");
    s.add(v1);
    s.add(v2);
    check(s.check() == helix::sat, "parser_context formulas sat");
    helix::model m = s.get_model();
    for (unsigned i = 0; i < v1.size(); ++i) check(m.eval(v1[i], true).is_true(), "pc model v1");
    for (unsigned i = 0; i < v2.size(); ++i) check(m.eval(v2[i], true).is_true(), "pc model v2");

    // Non-RC C API parser_context lifecycle
    Helix_context nc = Helix_mk_context(nullptr);
    Helix_parser_context npc = Helix_mk_parser_context(nc);
    Helix_parser_context_add_sort(nc, npc, Helix_mk_int_sort(nc));
    Helix_ast_vector nv = Helix_parser_context_from_string(nc, npc, "(declare-const z Int) (assert (= z 5))");
    check(Helix_ast_vector_size(nc, nv) == 1, "non-RC parser_context parse");
    Helix_del_context(nc);

    // to_apps helper (matches Z3: numerals are 0-arg apps; bound vars are not apps)
    helix::expr_vector ev(c);
    ev.push_back(c.int_const("ta"));
    ev.push_back(c.int_val(5));
    auto apps = helix::to_apps(ev);
    check(apps.size() == 2, "to_apps valid including numeral");
    check(c.int_val(5).is_app() && c.int_val(5).is_const() && c.int_val(5).num_args() == 0 &&
              c.int_val(5).decl().decl_kind() == HELIX_OP_ANUM,
          "int numeral is 0-arg ANUM app");
    check(c.real_val(1, 2).is_app() && c.real_val(1, 2).is_const() && c.real_val(1, 2).num_args() == 0 &&
              c.real_val(1, 2).decl().decl_kind() == HELIX_OP_ANUM,
          "real numeral is 0-arg ANUM app");
    check(c.bv_val(5u, 8).is_app() && c.bv_val(5u, 8).decl().decl_kind() == HELIX_OP_BNUM &&
              c.bv_val(5u, 8).decl().num_parameters() == 1 &&
              c.bv_val(5u, 8).decl()[0].get_int() == 8,
          "bv numeral is 0-arg BNUM app");
    c.set_enable_exceptions(false);
    check(Helix_get_app_arg(c, Helix_to_app(c, c.int_val(5)), 0) == nullptr &&
              Helix_get_error_code(c) == HELIX_IOB,
          "numeral app arg(0) sets HELIX_IOB");
    Helix_context_reset_error_code(c);
    c.set_enable_exceptions(true);
    helix::expr_vector bad(c);
    bad.push_back(c.variable(0, I));
    bool threw = false;
    try {
        (void)helix::to_apps(bad);
    } catch (const helix::exception&) {
        threw = true;
    }
    check(threw, "to_apps throws on bound variable");
    std::cout << "[PASS] test_parser_context_and_to_apps\n";
}

void test_numerals_and_tracking_semantics() {
    helix::context c;
    c.set_enable_exceptions(false);

    const char* bad_ints[] = {"", "-", "--1", "1 2", "- 5", " 5", "5 ", "+5", "1.0", "1/2", "12abc"};
    for (const char* s : bad_ints) {
        check(Helix_mk_numeral(c, s, c.int_sort()) == nullptr && Helix_get_error_code(c) != HELIX_OK,
              "reject bad int numeral");
        Helix_context_reset_error_code(c);
        check(Helix_mk_numeral(c, s, c.bv_sort(8)) == nullptr && Helix_get_error_code(c) != HELIX_OK,
              "reject bad bv numeral");
        Helix_context_reset_error_code(c);
    }
    const char* bad_reals[] = {"", "-", "--1", "1 2", "- 5", " 5", "5 ", "+5", "1/", "/2",
                               "1/2/3", "1.2.3", "1/0", "-1/0", "0/0", "inf", "-inf", "nan", "1.", ".5"};
    for (const char* s : bad_reals) {
        check(Helix_mk_numeral(c, s, c.real_sort()) == nullptr && Helix_get_error_code(c) != HELIX_OK,
              "reject bad real numeral");
        Helix_context_reset_error_code(c);
    }
    check(Helix_mk_numeral(c, "1/-2", c.real_sort()) != nullptr, "accept 1/-2");
    check(Helix_mk_numeral(c, "-1/-2", c.real_sort()) != nullptr, "accept -1/-2");
    check(Helix_mk_numeral(c, "0", c.int_sort()) != nullptr, "accept 0");
    check(Helix_mk_numeral(c, "-0", c.int_sort()) != nullptr, "accept -0");
    c.set_enable_exceptions(true);

    // unsat_core() returns empty vector when :produce-unsat-cores is not enabled (matches Z3)
    {
        helix::solver s(c, "QF_UF");
        helix::sort U = c.uninterpreted_sort("U");
        helix::expr a = c.constant("a", U);
        s.add(a != a);
        check(s.check() == helix::unsat, "unsat without core option");
        check(s.unsat_core().empty(), "unsat_core empty when option disabled");
    }

    // assert_and_track rejects builtin true/false
    {
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("x");
        c.set_enable_exceptions(false);
        s.add(x > 0, c.bool_val(true));
        check(Helix_get_error_code(c) != HELIX_OK, "assert_and_track rejects true");
        Helix_context_reset_error_code(c);
        s.add(x > 0, c.bool_val(false));
        check(Helix_get_error_code(c) != HELIX_OK, "assert_and_track rejects false");
        Helix_context_reset_error_code(c);
        c.set_enable_exceptions(true);
    }

    // to_smt2() :named collision and duplicate-label handling
    {
        helix::solver s(c, "QF_UF");
        helix::sort U = c.uninterpreted_sort("U2");
        helix::expr a = c.constant("a2", U), b = c.constant("b2", U);
        helix::expr tk = c.bool_const("tk_0");
        s.add(a != a, tk);
        std::string smt = s.to_smt2();
        check(smt.find("(declare-fun tk_0 () Bool)") == std::string::npos,
              "to_smt2 omits declare-fun for pure :named tracking lit");
        check(smt.find(":named tk_0") != std::string::npos, "to_smt2 keeps :named tk_0");
        helix::solver s_rt(c, "QF_UF");
        s_rt.from_string(smt.c_str());
        check(s_rt.check() == helix::unsat, "to_smt2 :named roundtrip unsat");

        // Collision: tk_0 used both as formula variable and as tracking label
        s.add(tk);
        s.add(b == b, tk);
        std::string smt_col = s.to_smt2();
        check(smt_col.find("(declare-fun tk_0 () Bool)") != std::string::npos,
              "to_smt2 declares tk_0 when also used as term");
        check(smt_col.find(":named tk_0") == std::string::npos,
              "to_smt2 strips conflicting :named tk_0");
        helix::solver s_rt2(c, "QF_UF");
        s_rt2.from_string(smt_col.c_str());
        check(s_rt2.check() == helix::unsat, "to_smt2 collision roundtrip unsat");
    }

    std::cout << "[PASS] test_numerals_and_tracking_semantics\n";
}

void test_const_array_chain_and_diophantine_regressions() {
    // Regression 1: const_array base propagation across store chains (QF_ALIA & QF_ABV)
    {
        helix::context c;
        helix::sort I = c.int_sort();
        helix::sort A = c.array_sort(I, I);
        helix::expr a1 = c.constant("a1", A);
        helix::expr a2 = c.constant("a2", A);
        helix::expr k1 = c.int_const("k1"), k2 = c.int_const("k2"), v1 = c.int_const("v1");
        helix::expr f = (a1 == helix::store(helix::store(helix::const_array(I, c.int_val(3)), k1, v1), k2, 7)) &&
                        (a1[k2] == 7) && (k1 != k2) && (v1 == 9) &&
                        (helix::store(a2, k1, 8) == helix::const_array(I, c.int_val(8))) &&
                        (a2[k1] == 29);
        helix::solver s(c, "QF_ALIA");
        s.add(f);
        check(s.check() == helix::sat, "const_array store chain sat");
        helix::model m = s.get_model();
        check(m.eval(f, true).is_true(), "const_array store chain model satisfies f");
        helix::expr far = c.int_val(999999);
        if (m.eval(k1 != far && k2 != far, true).is_true()) {
            check(m.eval(a1[far] == 3, true).is_true(), "a1[far] inherits const_array base 3");
            check(m.eval(a2[far] == 8, true).is_true(), "a2[far] inherits backward const_array base 8");
        }
    }
    {
        helix::context c;
        helix::sort B8 = c.bv_sort(8);
        helix::sort A = c.array_sort(B8, B8);
        helix::expr a1 = c.constant("a1", A);
        helix::expr k1 = c.bv_const("k1", 8), k2 = c.bv_const("k2", 8), v1 = c.bv_const("v1", 8);
        helix::expr f = (a1 == helix::store(helix::store(helix::const_array(B8, c.bv_val(3u, 8)), k1, v1), k2, c.bv_val(7u, 8))) &&
                        (a1[k2] == c.bv_val(7u, 8));
        helix::solver s(c, "QF_ABV");
        s.add(f);
        check(s.check() == helix::sat, "QF_ABV const_array chain sat");
        check(s.get_model().eval(f, true).is_true(), "QF_ABV const_array chain model satisfies f");
    }

    // Regression 2: pivot-invariant QF_LIA Diophantine system (previously hung >180s)
    {
        helix::context c;
        helix::expr x = c.int_const("x"), y = c.int_const("y"), z = c.int_const("z");
        helix::solver s(c, "QF_LIA");
        s.add((-x - 3 * z) == 3);
        s.add((4 * x - z) < 5);
        s.add(helix::divisible(-4 * x - 2 * y - z, 5));
        s.add((x + 4 * y - z) >= 5);
        s.add(helix::divisible(x + 4 * y + 3 * z, 4));
        check(s.check() == helix::unsat, "QF_LIA F256 Diophantine unsat");

        helix::solver s2(c, "QF_LIA");
        s2.add((-x - 3 * z) == 3);
        s2.add((4 * x - z) < 5);
        s2.add((x + 4 * y - z) >= 5);
        s2.add(helix::divisible(x + 4 * y + 3 * z, 4));
        check(s2.check() == helix::unsat, "QF_LIA no_div5 Diophantine unsat");
    }

    std::cout << "[PASS] test_const_array_chain_and_diophantine_regressions\n";
}

void test_wave3_regressions() {
    // 1. Translator match/lambda variable shadowing & parametric DT sort-var shadowing
    {
        auto tb = std::make_unique<helix::context>();
        std::unique_ptr<helix::expr_vector> pb;
        std::unique_ptr<helix::expr_vector> cb;
        std::unique_ptr<helix::expr_vector> lb;
        std::unique_ptr<helix::expr_vector> db;
        {
            helix::context ta;
            auto ps = ta.parse_string(
                "(declare-datatypes ((Opt 0)) (((None) (Some (val Int)))))"
                "(declare-const o Opt)"
                "(assert (= o (Some 5)))"
                "(assert (= (let ((x 10)) (+ (match o ((None x) ((Some x) x))) x)) 15))");
            pb = std::make_unique<helix::expr_vector>(*tb, ps);

            // Capture-avoidance check: negation of valid forall must be unsat
            auto cs = ta.parse_string(
                "(declare-datatypes ((Opt2 0)) (((None2) (Some2 (val2 Int)))))"
                "(declare-const o2 Opt2)"
                "(assert (= o2 (Some2 5)))"
                "(assert (not (forall ((x Int)) (= (let ((y (+ x 1))) (match o2 ((None2 0) ((Some2 x) (+ x y))))) (+ x 6)))))");
            cb = std::make_unique<helix::expr_vector>(*tb, cs);

            auto ls = ta.parse_string(
                "(declare-const arr_l (Array Int Int))"
                "(assert (let ((x 10)) (and (= arr_l (lambda ((x Int)) (+ x 1))) (= x 10))))");
            lb = std::make_unique<helix::expr_vector>(*tb, ls);

            auto ds = ta.parse_string(
                "(declare-datatype Wrap (par (T) ((mkW (unw T)))))"
                "(declare-datatype Pair (par (T) ((mkP (fst (Wrap T)) (snd T)))))"
                "(declare-const p (Pair Int))"
                "(assert (= p (mkP (mkW 3) 4)))"
                "(assert (= (unw (fst p)) 3))");
            db = std::make_unique<helix::expr_vector>(*tb, ds);
        } // ta destroyed before tb solves!

        helix::solver sb(*tb, "ALL");
        sb.add(*pb);
        check(sb.check() == helix::sat, "translator match shadowing sat");
        helix::model mb = sb.get_model();
        for (unsigned i = 0; i < pb->size(); ++i) {
            check(mb.eval((*pb)[i], true).is_true(), "translator match shadowing model");
        }

        helix::solver sc(*tb, "ALL");
        sc.add(*cb);
        check(sc.check() == helix::unsat, "translator match capture avoidance unsat");

        // Verify lambda body retained shadowed var x (not outer let x=10) via serialized SMT-LIB
        check(lb->size() == 1, "translator lambda vector size");
        std::string lsmt = (*lb)[0].to_string();
        check(lsmt.find("(lambda ((x Int)) (+ x 1))") != std::string::npos,
              "translator lambda preserved inner bound x");
        check(lsmt.find("(= x 10)") != std::string::npos,
              "translator lambda restored outer let x");

        helix::solver sd(*tb, "ALL");
        sd.add(*db);
        check(sd.check() == helix::sat, "translator parametric DT sort-var shadowing sat");
        helix::model md = sd.get_model();
        for (unsigned i = 0; i < db->size(); ++i) {
            check(md.eval((*db)[i], true).is_true(), "translator parametric DT model");
        }
    }

    // 2. func_interp::add_entry Real literal normalization & deduplication
    {
        helix::context c;
        helix::sort R = c.real_sort();
        helix::func_decl rf = c.function("rf_w3", R, R);
        helix::model m(c);
        helix::func_interp fi = m.add_func_interp(rf, c.real_val(0));
        helix::expr_vector a1(c);
        a1.push_back(c.real_val("1.0"));
        fi.add_entry(a1, c.real_val("6/2"));
        check(m.eval(rf(c.real_val(1)), true).get_numeral_int() == 3, "func_interp 1.0 matches 1");
        check(m.eval(rf(c.real_val("2/2")), true).get_numeral_int() == 3, "func_interp 2/2 matches 1.0");
        check(m.eval(rf(c.real_val("3/3")), true).get_numeral_int() == 3, "func_interp 3/3 matches 1.0");
        check(m.eval(rf(c.real_val(2)), true).get_numeral_int() == 0, "func_interp else unchanged");

        helix::expr_vector a2(c);
        a2.push_back(c.real_val("4/4"));
        fi.add_entry(a2, c.real_val(7));
        check(fi.num_entries() == 1, "func_interp 4/4 deduplicates with 1.0");
        check(m.eval(rf(c.real_val(1)), true).get_numeral_int() == 7, "func_interp overwrite visible");
    }

    // 3. Nested :pattern annotation counting & retrieval
    {
        helix::context c;
        auto pv = c.parse_string(
            "(declare-fun pf (Int) Int)"
            "(declare-fun pg (Int) Int)"
            "(assert (forall ((x Int)) (! (! (= (pf x) (pg x)) :pattern ((pf x))) :pattern ((pg x)))))");
        check(pv.size() == 1 && pv[0].is_quantifier(), "nested pattern quantifier parsed");
        helix::expr q = pv[0];
        check(Helix_get_quantifier_num_patterns(c, q) == 2, "nested pattern count == 2");
        Helix_pattern p0 = Helix_get_quantifier_pattern_ast(c, q, 0);
        Helix_pattern p1 = Helix_get_quantifier_pattern_ast(c, q, 1);
        check(p0 != nullptr && p1 != nullptr, "nested patterns retrieved");
        std::string s0 = Helix_ast_to_string(c, Helix_pattern_to_ast(c, p0));
        std::string s1 = Helix_ast_to_string(c, Helix_pattern_to_ast(c, p1));
        check((s0.find("pg") != std::string::npos && s1.find("pf") != std::string::npos) ||
                  (s0.find("pf") != std::string::npos && s1.find("pg") != std::string::npos),
              "nested pattern terms distinct");
        c.set_enable_exceptions(false);
        check(Helix_get_quantifier_pattern_ast(c, q, 2) == nullptr &&
                  Helix_get_error_code(c) == HELIX_IOB,
              "nested pattern OOB sets HELIX_IOB");
        Helix_context_reset_error_code(c);
        c.set_enable_exceptions(true);
    }

    // 4. Polymorphic update(), sort-mismatch rejection, and numeral update()
    {
        helix::context c;
        helix::sort I = c.int_sort();
        helix::sort B8 = c.bv_sort(8);
        helix::expr p = c.bool_const("up"), q = c.bool_const("uq");
        helix::expr x = c.int_const("ux"), y = c.int_const("uy");
        helix::expr_vector xy(c); xy.push_back(x); xy.push_back(y);
        helix::expr eq_i = (p == q).update(xy);
        check(eq_i.is_eq() && eq_i.arg(0).is_int() && eq_i.arg(1).is_int(), "update poly =");

        helix::expr_vector ite_a(c); ite_a.push_back(p); ite_a.push_back(x); ite_a.push_back(y);
        helix::expr ite_i = helix::ite(p, q, p).update(ite_a);
        check(ite_i.is_ite() && ite_i.is_int(), "update poly ite");

        helix::expr ai = c.constant("uai", c.array_sort(I, I));
        helix::expr ab = c.constant("uab", c.array_sort(B8, B8));
        helix::expr k8 = c.bv_const("uk8", 8), v8 = c.bv_const("uv8", 8);
        helix::expr_vector sel_a(c); sel_a.push_back(ab); sel_a.push_back(k8);
        helix::expr sel_b = helix::select(ai, x).update(sel_a);
        check(sel_b.is_bv() && sel_b.get_sort().bv_size() == 8, "update poly select");

        helix::expr_vector st_a(c); st_a.push_back(ab); st_a.push_back(k8); st_a.push_back(v8);
        helix::expr st_b = helix::store(ai, x, y).update(st_a);
        check(st_b.is_array() && st_b.get_sort().array_domain().bv_size() == 8 &&
                  st_b.get_sort().array_range().bv_size() == 8,
              "update poly store");

        helix::expr n5 = c.int_val(5);
        helix::expr_vector empty(c);
        check(helix::eq(n5.update(empty), n5), "update numeral 0-arg");

        c.set_enable_exceptions(false);
        helix::expr_vector pq(c); pq.push_back(p); pq.push_back(q);
        check(!static_cast<bool>((x + y).update(pq)) && Helix_get_error_code(c) == HELIX_SORT_ERROR,
              "update non-poly sort mismatch");
        Helix_context_reset_error_code(c);
        helix::expr_vector xp(c); xp.push_back(x); xp.push_back(p);
        check(!static_cast<bool>((x == y).update(xp)) && Helix_get_error_code(c) != HELIX_OK,
              "update poly = sort mismatch");
        Helix_context_reset_error_code(c);
        helix::expr_vector one(c); one.push_back(x);
        check(!static_cast<bool>(n5.update(one)) && Helix_get_error_code(c) == HELIX_INVALID_ARG,
              "update numeral 1-arg rejected");
        Helix_context_reset_error_code(c);
        c.set_enable_exceptions(true);
    }

    // 5. NUMERALDECL never emits spurious declare-fun in solver::to_smt2()
    {
        helix::context c;
        helix::expr x = c.int_const("sx"), b = c.bv_const("sb", 8);
        helix::expr n = c.int_val(42), bn = c.bv_val(7u, 8);
        (void)n.decl();
        (void)bn.decl();
        helix::solver s(c, "QF_UFLIA");
        s.add(x == n);
        std::string smt = s.to_smt2();
        check(smt.find("declare-fun Int") == std::string::npos, "to_smt2 no Int NUMERALDECL");
        helix::solver sb(c, "QF_BV");
        sb.add(b == bn);
        std::string smtb = sb.to_smt2();
        check(smtb.find("declare-fun bv") == std::string::npos, "to_smt2 no bv NUMERALDECL");
    }

    std::cout << "[PASS] test_wave3_regressions\n";
}

} // namespace

int run_api_parity_r6_tests() {
    test_parser_context_and_to_apps();
    test_numerals_and_tracking_semantics();
    test_const_array_chain_and_diophantine_regressions();
    test_wave3_regressions();
    std::cout << "All API parity round 6 tests passed!\n";
    return 0;
}
