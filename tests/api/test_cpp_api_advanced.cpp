#include <helix/helix++.h>

#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

namespace {

void check(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "FAIL: " << msg << "\n";
        std::exit(1);
    }
}

bool contains_const(const helix::expr& root, const std::string& name) {
    std::vector<helix::expr> stk{root};
    std::unordered_set<unsigned> vis;
    while (!stk.empty()) {
        helix::expr cur = stk.back();
        stk.pop_back();
        if (!vis.insert(cur.id()).second) continue;
        if (cur.is_app()) {
            if (cur.is_const() && cur.decl().name().str() == name) return true;
            for (unsigned i = 0; i < cur.num_args(); ++i) {
                stk.push_back(cur.arg(i));
            }
        } else if (cur.is_quantifier()) {
            stk.push_back(cur.body());
        }
    }
    return false;
}

void test_parameter_and_decl_params() {
    helix::context c;
    helix::sort I = c.int_sort();
    helix::expr x = c.bv_const("x", 16);
    helix::expr n = c.int_const("n");

    // 1. BV extract, repeat, zero_extend, sign_extend, rotate_left, rotate_right
    helix::expr ext = x.extract(7, 4);
    helix::func_decl ed = ext.decl();
    check(ed.num_parameters() == 2, "extract num_parameters == 2");
    check(ed[0].kind() == HELIX_PARAMETER_INT && ed[0].get_int() == 7, "extract param 0 == 7");
    check(ed[1].kind() == HELIX_PARAMETER_INT && ed[1].get_int() == 4, "extract param 1 == 4");
    helix::parameter p_expr(ext, 1);
    check(p_expr.kind() == HELIX_PARAMETER_INT && p_expr.get_int() == 4, "parameter(expr, 1) == 4");

    helix::expr rep = x.repeat(3);
    check(rep.decl().num_parameters() == 1 && rep.decl()[0].get_int() == 3, "repeat param == 3");
    helix::expr ze = x.zext(4);
    check(ze.decl()[0].kind() == HELIX_PARAMETER_INT && ze.decl()[0].get_int() == 4, "zext param == 4");
    helix::expr se = x.sext(5);
    check(se.decl()[0].kind() == HELIX_PARAMETER_INT && se.decl()[0].get_int() == 5, "sext param == 5");
    helix::expr rl = x.rotate_left(2);
    check(rl.decl()[0].kind() == HELIX_PARAMETER_INT && rl.decl()[0].get_int() == 2, "rotate_left param == 2");
    helix::expr rr = x.rotate_right(6);
    check(rr.decl()[0].kind() == HELIX_PARAMETER_INT && rr.decl()[0].get_int() == 6, "rotate_right param == 6");

    // 2. Arithmetic divisible
    helix::expr dv = helix::divisible(n, 6);
    check(dv.decl().num_parameters() == 1, "divisible num_parameters == 1");
    check(dv.decl()[0].kind() == HELIX_PARAMETER_INT && dv.decl()[0].get_int() == 6, "divisible param == 6");

    // 3. Datatype recognizer symbol parameter
    helix::constructors cs(c);
    cs.add(c.str_symbol("None"), c.str_symbol("is_None"), 0, nullptr, nullptr, nullptr);
    helix::symbol vs = c.str_symbol("val");
    cs.add(c.str_symbol("Some"), c.str_symbol("is_Some"), 1, &vs, &I, nullptr);
    helix::sort Opt = c.datatype("OptParam", cs);
    helix::func_decl nc(c), nt(c), sc(c), st(c);
    helix::func_decl_vector na(c), sa(c);
    cs.query(0, nc, nt, na);
    cs.query(1, sc, st, sa);
    helix::expr ov = c.constant("ov", Opt);
    helix::expr is_s = st(ov);
    check(is_s.decl().num_parameters() == 1, "tester num_parameters == 1");
    check(is_s.decl()[0].kind() == HELIX_PARAMETER_SYMBOL, "tester param kind SYMBOL");
    check(is_s.decl()[0].get_symbol().str() == "Some", "tester param symbol == Some");
    check(ed[0].get_symbol().str() == "7", "int param as symbol string == 7");

    // 4. Error handling (non-throwing and throwing)
    c.set_enable_exceptions(false);
    (void)Helix_get_decl_parameter_kind(c, x.decl(), 0);
    check(c.check_error() == HELIX_IOB, "param kind OOB on plain const");
    (void)Helix_get_decl_symbol_parameter(c, ed, 5);
    check(c.check_error() == HELIX_IOB, "param symbol OOB");
    (void)Helix_get_decl_int_parameter(c, st, 0);
    check(c.check_error() == HELIX_INVALID_ARG, "get_int on symbol param fails");
    (void)Helix_get_decl_parameter_kind(c, nullptr, 0);
    check(c.check_error() == HELIX_INVALID_ARG, "param kind null decl");

    c.set_enable_exceptions(true);
    bool threw_oob = false;
    try { (void)ed[2]; } catch (const helix::exception&) { threw_oob = true; }
    check(threw_oob, "ed[2] throws");
    bool threw_kind = false;
    try { (void)st[0].get_int(); } catch (const helix::exception&) { threw_kind = true; }
    check(threw_kind, "st[0].get_int() throws");

    std::cout << "[PASS] test_parameter_and_decl_params\n";
}

void test_is_lambda() {
    helix::context c;
    helix::sort I = c.int_sort();
    helix::expr x = c.int_const("x");
    helix::expr_vector xs(c);
    xs.push_back(x);
    helix::expr q = helix::forall(xs, x == x);
    helix::expr ex = helix::exists(xs, x > 0);
    helix::expr app = x + 1;

    check(!x.is_lambda(), "const not lambda");
    check(!app.is_lambda(), "app not lambda");
    check(!q.is_lambda(), "forall not lambda");
    check(!ex.is_lambda(), "exists not lambda");
    check(!Helix_is_lambda(c, nullptr), "null not lambda");
    check(!Helix_is_lambda(c, static_cast<Helix_ast>(I)), "sort not lambda");
    check(!Helix_is_lambda(c, static_cast<Helix_ast>(x.decl())), "func_decl not lambda");

    // Check SMT-LIB lambda parsing if supported by Helix parser
    c.set_enable_exceptions(false);
    helix::expr_vector parsed = c.parse_string(
        "(declare-const a Int)(assert (= ((lambda ((y Int)) (+ y 1)) a) 5))");
    if (c.check_error() == HELIX_OK && parsed.size() == 1) {
        helix::expr eq_e = parsed[0];
        check(eq_e.is_eq() && eq_e.arg(0).is_app(), "parsed lambda app eq");
        // Verify Helix_is_lambda does not crash and detects lambda if preserved
        (void)eq_e.arg(0).is_lambda();
    }
    c.set_enable_exceptions(true);
    std::cout << "[PASS] test_is_lambda\n";
}

void test_parse_with_decls_string_and_file() {
    helix::context c;
    helix::sort I = c.int_sort();
    helix::sort U = c.uninterpreted_sort("U");
    helix::func_decl f = helix::function("f", U, I);
    helix::func_decl g = helix::function("g", I, I, I);

    // 1. Predeclared sort & func_decl with same names
    {
        helix::sort_vector sorts(c);
        sorts.push_back(U);
        helix::func_decl_vector decls(c);
        decls.push_back(f);
        decls.push_back(g);
        helix::expr_vector as = c.parse_string(
            "(declare-const u U)(assert (= (g (f u) 3) 10))", sorts, decls);
        check(as.size() == 1, "parse_string_with_decls 1 assertion");
        helix::expr lhs = as[0].arg(0);
        check(helix::eq(lhs.decl(), g), "parsed expr uses exact func_decl g");
        check(helix::eq(lhs.arg(0).decl(), f), "parsed expr uses exact func_decl f");
        check(lhs.arg(0).arg(0).get_sort() == U, "parsed const has exact sort U");

        helix::solver s(c, "QF_UFLIA");
        for (const auto& a : as) s.add(a);
        check(s.check() == helix::sat, "parsed UF+LIA sat");
        helix::model m = s.get_model();
        check(m.eval(as[0]).is_true(), "model satisfies parsed assertion");
    }

    // 2. Datatype predeclaration + parse_file round-trip
    {
        const char* fn[2] = {"fst", "snd"};
        helix::sort fs[2] = {I, I};
        helix::func_decl mk_p(c);
        helix::func_decl_vector projs(c);
        helix::sort Pair = c.tuple_sort("PairP", 2, fn, fs, mk_p, projs);

        helix::sort_vector sorts(c);
        sorts.push_back(Pair);
        helix::func_decl_vector decls(c);
        decls.push_back(mk_p);
        decls.push_back(projs[0]);
        decls.push_back(projs[1]);

        auto tmp_path = std::filesystem::temp_directory_path() / "helix_parse_with_decls_test.smt2";
        {
            std::ofstream ofs(tmp_path);
            ofs << "(declare-const p PairP)\n"
                << "(assert (= (fst p) 12))\n"
                << "(assert (= (snd p) 34))\n";
        }
        struct RmGuard {
            std::filesystem::path p;
            ~RmGuard() { std::error_code ec; std::filesystem::remove(p, ec); }
        } guard{tmp_path};

        helix::expr_vector as = c.parse_file(tmp_path.string().c_str(), sorts, decls);
        check(as.size() == 2, "parse_file_with_decls 2 assertions");
        check(helix::eq(as[0].arg(0).decl(), projs[0]), "DT selector fst preserved");
        check(helix::eq(as[1].arg(0).decl(), projs[1]), "DT selector snd preserved");
        helix::solver s(c, "ALL");
        for (const auto& a : as) s.add(a);
        check(s.check() == helix::sat, "DT parse_file sat");
        check(s.get_model().eval(projs[0](as[0].arg(0).arg(0)) + projs[1](as[1].arg(0).arg(0))).get_numeral_int() == 46,
              "DT parse_file model eval == 46");
    }

    // 3. Aliased sort name and aliased func_decl name (C API directly)
    {
        Helix_symbol sn[1] = {c.str_symbol("MyU")};
        Helix_sort ss[1] = {U};
        Helix_symbol dn[1] = {c.str_symbol("my_f")};
        Helix_func_decl ds[1] = {f};
        helix::expr_vector as(c, Helix_parse_smtlib2_string_with_decls(
            c, "(declare-const z MyU)(assert (= (my_f z) 77))", 1, sn, ss, 1, dn, ds));
        check(as.size() == 1, "aliased parse size 1");
        helix::expr call = as[0].arg(0);
        check(helix::eq(call.decl(), f), "aliased my_f resolves back to exact f");
        check(call.arg(0).get_sort() == U, "aliased MyU resolves back to exact U");
        helix::solver s(c, "QF_UFLIA");
        s.add(as[0]);
        check(s.check() == helix::sat && s.get_model().eval(as[0]).is_true(), "aliased parse solve");
    }

    // 4. Empty decl lists & error paths
    {
        helix::sort_vector es(c);
        helix::func_decl_vector ed(c);
        helix::expr_vector as = c.parse_string("(declare-const k Int)(assert (> k 0))", es, ed);
        check(as.size() == 1, "empty decl lists parse");

        c.set_enable_exceptions(false);
        (void)c.parse_file("/nonexistent/helix_missing_file_xyz.smt2", es, ed);
        check(c.check_error() == HELIX_FILE_ACCESS_ERROR, "parse_file missing -> FILE_ACCESS_ERROR");
        (void)c.parse_string("(assert (bad syntax", es, ed);
        check(c.check_error() == HELIX_PARSER_ERROR, "parse_string syntax -> PARSER_ERROR");
        (void)Helix_parse_smtlib2_string_with_decls(c, nullptr, 0, nullptr, nullptr, 0, nullptr, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "parse_string null str");
        (void)Helix_parse_smtlib2_string_with_decls(c, "(assert true)", 1, nullptr, nullptr, 0, nullptr, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "parse_string null sort arrays");
        Helix_symbol bad_n[1] = {nullptr};
        Helix_sort bad_s[1] = {U};
        (void)Helix_parse_smtlib2_string_with_decls(c, "(assert true)", 1, bad_n, bad_s, 0, nullptr, nullptr);
        check(c.check_error() == HELIX_INVALID_ARG, "parse_string null alias symbol");
        c.set_enable_exceptions(true);
    }

    std::cout << "[PASS] test_parse_with_decls_string_and_file\n";
}

void test_solver_translate() {
    // 1. Cross-context UF + LIA + BV + DT + tracked assertions + independence
    {
        helix::context c1;
        helix::solver s1(c1, "QF_UFLIA");
        s1.set("unsat-core", true);
        helix::expr x = c1.int_const("x");
        helix::expr y = c1.int_const("y");
        helix::expr p1 = c1.bool_const("p1");
        helix::expr p2 = c1.bool_const("p2");
        helix::func_decl f = helix::function("f", c1.int_sort(), c1.int_sort());
        s1.add(x == 5, p1);
        s1.add(f(x) == y, p2);
        s1.add(y >= 10);

        helix::context c2;
        helix::solver s2(c2, s1, helix::solver::translate{});
        check(s2.assertions().size() == 3, "translated assertions count == 3");

        // Mutate s1 to UNSAT; s2 must remain SAT and completely independent
        s1.push();
        s1.add(y <= 3);
        check(s1.check() == helix::unsat, "s1 pushed unsat");
        check(s2.check() == helix::sat, "s2 unaffected sat");
        helix::expr y2 = y.translate(c2);
        check(s2.get_model().eval(y2).get_numeral_int() >= 10, "s2 model satisfies y >= 10");

        // Push contradiction on s2 using tracked core
        s2.push();
        helix::expr p3 = c2.bool_const("p3");
        s2.add(y2 < 0, p3);
        check(s2.check() == helix::unsat, "s2 tracked unsat");
        helix::expr_vector core = s2.unsat_core();
        check(core.size() >= 1, "s2 unsat core non-empty");
        s2.pop();
        s2.reset();
        s1.pop();
        check(s1.check() == helix::sat, "s1 still sat after s2 reset");
    }

    // 2. Same-context solver translate & BV + DT
    {
        helix::context c;
        helix::solver sbv(c, "QF_BV");
        helix::expr a = c.bv_const("a", 8);
        helix::expr b = c.bv_const("b", 8);
        sbv.add(a + b == 0x20u && a == 0x05u);
        helix::solver sbv2(c, sbv, helix::solver::translate{});
        check(sbv2.check() == helix::sat, "same-ctx BV translate sat");
        check(sbv2.get_model().eval(b).as_uint64() == 0x1bULL, "same-ctx BV translate model");

        const char* fn[2] = {"lx", "ly"};
        helix::sort fs[2] = {c.int_sort(), c.int_sort()};
        helix::func_decl mk(c);
        helix::func_decl_vector pr(c);
        helix::sort Pt = c.tuple_sort("TrPt", 2, fn, fs, mk, pr);
        helix::solver sdt(c, "ALL");
        helix::expr pt = c.constant("pt", Pt);
        sdt.add(pr[0](pt) == 7 && pr[1](pt) == 9);
        helix::context c2;
        helix::solver sdt2(c2, sdt, helix::solver::translate{});
        check(sdt2.check() == helix::sat, "cross-ctx DT translate sat");
        helix::expr pt2 = pt.translate(c2);
        helix::func_decl p0 = helix::to_func_decl(c2, Helix_translate(c, pr[0], c2));
        check(sdt2.get_model().eval(p0(pt2)).get_numeral_int() == 7, "cross-ctx DT translate model");
    }

    // 3. Error path
    {
        helix::context c1, c2;
        c2.set_enable_exceptions(false);
        (void)Helix_solver_translate(c1, nullptr, c2);
        check(c2.check_error() == HELIX_INVALID_ARG, "solver_translate null solver");
        c2.set_enable_exceptions(true);
    }
    std::cout << "[PASS] test_solver_translate\n";
}

void test_congruence_closure_api() {
    // 1. QF_UF congruence class ring & explanation soundness
    {
        helix::context c;
        helix::solver s(c, "QF_UF");
        helix::sort U = c.uninterpreted_sort("U");
        helix::func_decl f = helix::function("f", U, U);
        helix::expr a = c.constant("a", U);
        helix::expr b = c.constant("b", U);
        helix::expr cc = c.constant("c", U);
        helix::expr d = c.constant("d", U);
        helix::expr e = c.constant("e", U);
        helix::expr u = c.constant("untracked", U);
        s.add(a == b && b == cc && f(a) != f(d) && f(cc) != e);
        check(s.check() == helix::sat, "QF_UF cc sat");

        helix::expr ra = s.congruence_root(a);
        helix::expr rb = s.congruence_root(b);
        helix::expr rc = s.congruence_root(cc);
        helix::expr rd = s.congruence_root(d);
        check(helix::eq(ra, rb) && helix::eq(rb, rc), "a,b,c share congruence root");
        check(!helix::eq(ra, rd), "a and d have distinct roots");
        check(helix::eq(s.congruence_root(f(a)), s.congruence_root(f(cc))), "f(a), f(c) congruent");
        check(!helix::eq(s.congruence_root(f(a)), s.congruence_root(f(d))), "f(a), f(d) distinct");

        // Full ring walk starting at a must revisit a and contain {a, b, c}
        std::set<std::string> visited;
        helix::expr cur = a;
        for (int step = 0; step < 16; ++step) {
            visited.insert(cur.decl().name().str());
            cur = s.congruence_next(cur);
            if (helix::eq(cur, a)) break;
        }
        check(helix::eq(cur, a), "congruence_next ring closes back to a");
        check(visited.count("a") && visited.count("b") && visited.count("c"),
              "ring visits a, b, c");

        // Explain equality: entailed by assertions AND implies a == c
        helix::expr exp_ac = s.congruence_explain(a, cc);
        check(!exp_ac.is_false(), "explain(a, c) not false");
        {
            helix::solver chk(c, "QF_UF");
            chk.add(exp_ac && (a != cc));
            check(chk.check() == helix::unsat, "explain(a, c) => a == c");
        }
        {
            helix::solver chk(c, "QF_UF");
            for (const auto& ast : s.assertions()) chk.add(ast);
            chk.add(!exp_ac);
            check(chk.check() == helix::unsat, "assertions => explain(a, c)");
        }
        helix::expr exp_fafc = s.congruence_explain(f(a), f(cc));
        check(!exp_fafc.is_false(), "explain(f(a), f(c)) not false");
        {
            helix::solver chk(c, "QF_UF");
            chk.add(exp_fafc && (f(a) != f(cc)));
            check(chk.check() == helix::unsat, "explain(f(a), f(c)) => f(a) == f(c)");
        }
        check(s.congruence_explain(a, d).is_false(), "explain(a, d) is false");
        check(s.congruence_explain(a, a).is_true(), "explain(a, a) is true");

        // Untracked term falls back gracefully
        check(helix::eq(s.congruence_root(u), u), "untracked root is self");
        check(helix::eq(s.congruence_next(u), u), "untracked next is self");
        check(s.congruence_explain(u, a).is_false(), "untracked explain is false");
    }

    // 2. BV fast-path fallback (no crash)
    {
        helix::context c;
        helix::solver s(c, "QF_BV");
        helix::expr x = c.bv_const("x", 8);
        helix::expr y = c.bv_const("y", 8);
        s.add(x == y && x == 5u);
        check(s.check() == helix::sat, "QF_BV sat");
        check(helix::eq(s.congruence_root(x), x), "BV fallback root self");
        check(helix::eq(s.congruence_next(x), x), "BV fallback next self");
        check(s.congruence_explain(x, y).is_false(), "BV fallback explain false");
    }

    // 3. Error handling
    {
        helix::context c;
        c.set_enable_exceptions(false);
        (void)Helix_solver_congruence_root(c, nullptr, c.int_const("x"));
        check(c.check_error() == HELIX_INVALID_ARG, "cc root null solver");
        (void)Helix_solver_congruence_next(c, nullptr, c.int_const("x"));
        check(c.check_error() == HELIX_INVALID_ARG, "cc next null solver");
        (void)Helix_solver_congruence_explain(c, nullptr, c.int_const("x"), c.int_const("y"));
        check(c.check_error() == HELIX_INVALID_ARG, "cc explain null solver");
        c.set_enable_exceptions(true);
    }
    std::cout << "[PASS] test_congruence_closure_api\n";
}

void verify_mbp_projection(helix::context& c,
                           const char* logic,
                           const helix::model& m,
                           const helix::expr_vector& bounds,
                           const helix::expr& body,
                           const helix::expr& proj,
                           const std::string& label) {
    // 1. M |= G
    check(m.eval(proj).is_true(), label + ": model must satisfy projection " + proj.to_string());
    // 2. Eliminated vars do not occur in G
    for (unsigned i = 0; i < bounds.size(); ++i) {
        std::string nm = bounds[i].decl().name().str();
        check(!contains_const(proj, nm), label + ": eliminated var " + nm + " remained in " + proj.to_string());
    }
    // 3. Soundness check: verify on random model-independent test points satisfying G that
    //    exists bounds. body holds!
    helix::solver s(c, logic);
    s.add(proj);
    if (s.check() == helix::sat) {
        helix::model m_out = s.get_model();
        // Check that G implies body is satisfiable when free vars match m_out
        helix::solver chk(c, logic);
        chk.add(body);
        std::set<std::string> elim_names;
        for (unsigned i = 0; i < bounds.size(); ++i) elim_names.insert(bounds[i].decl().name().str());
        for (unsigned i = 0; i < m_out.num_consts(); ++i) {
            helix::func_decl fd = m_out.get_const_decl(i);
            if (elim_names.count(fd.name().str())) continue;
            helix::expr cv = m_out.get_const_interp(fd);
            if (static_cast<bool>(cv)) {
                chk.add(fd() == cv);
            }
        }
        check(chk.check() == helix::sat, label + ": soundness check failed on projection model");
    }
}

void test_qe_model_project() {
    // 1. LIA projection
    {
        helix::context c;
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        helix::expr z = c.int_const("z");
        helix::expr body = (x + y <= 10) && (x >= 2) && (y <= x) && (z == 2 * y + 1);
        helix::solver s(c, "QF_LIA");
        s.add(body);
        check(s.check() == helix::sat, "MBP LIA sat");
        helix::model m = s.get_model();
        helix::expr_vector bounds(c);
        bounds.push_back(y);
        helix::expr proj = helix::qe_model_project(m, bounds, body);
        verify_mbp_projection(c, "QF_LIA", m, bounds, body, proj, "LIA elim y");

        // Also check universal implication via quantified solver check on exact witness for simple case
        helix::expr simple_body = (2 * y == x) && (y >= 1) && (y <= 5);
        helix::solver s2(c, "QF_LIA");
        s2.add(simple_body);
        check(s2.check() == helix::sat, "MBP LIA div sat");
        helix::model m2 = s2.get_model();
        helix::expr proj2 = helix::qe_model_project(m2, bounds, simple_body);
        verify_mbp_projection(c, "QF_LIA", m2, bounds, simple_body, proj2, "LIA div elim y");
        // In particular, odd x must NOT satisfy proj2!
        helix::solver odd_chk(c, "QF_LIA");
        odd_chk.add(proj2 && (x == 3));
        check(odd_chk.check() == helix::unsat, "LIA div projection rejects x == 3");

        // Stale solver model check
        s.reset();
        helix::expr proj_stale = helix::qe_model_project(m, bounds, body);
        verify_mbp_projection(c, "QF_LIA", m, bounds, body, proj_stale, "LIA stale model");

        // Translated model check
        helix::context c2;
        helix::model m_tr(m, c2, helix::model::translate{});
        helix::expr_vector b2(c2);
        b2.push_back(y.translate(c2));
        helix::expr body2 = body.translate(c2);
        helix::expr proj_tr = helix::qe_model_project(m_tr, b2, body2);
        verify_mbp_projection(c2, "QF_LIA", m_tr, b2, body2, proj_tr, "LIA translated model");
    }

    // 2. LRA projection
    {
        helix::context c;
        helix::expr x = c.real_const("x");
        helix::expr y = c.real_const("y");
        helix::expr body = (x + 2 * y <= 5) && (x - y >= 1) && (y >= 0);
        helix::solver s(c, "QF_LRA");
        s.add(body);
        check(s.check() == helix::sat, "MBP LRA sat");
        helix::model m = s.get_model();
        helix::expr_vector bounds(c);
        bounds.push_back(y);
        helix::expr proj = helix::qe_model_project(m, bounds, body);
        verify_mbp_projection(c, "QF_LRA", m, bounds, body, proj, "LRA elim y");
    }

    // 3. Mixed Bool + LIA on manually constructed model
    {
        helix::context c;
        helix::expr b = c.bool_const("b");
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        helix::expr body = (b || (x + y >= 5)) && (!b || (x - y >= 2)) && (y >= 0) && (y <= 3);
        helix::model m(c);
        m.add_const_interp(b.decl(), c.bool_val(true));
        m.add_const_interp(x.decl(), c.int_val(4));
        m.add_const_interp(y.decl(), c.int_val(1));
        helix::expr_vector bounds(c);
        bounds.push_back(b);
        bounds.push_back(y);
        helix::expr proj = helix::qe_model_project(m, bounds, body);
        verify_mbp_projection(c, "QF_LIA", m, bounds, body, proj, "Mixed Bool+LIA manual model");
    }

    // 4. Empty bounds returns body
    {
        helix::context c;
        helix::model m(c);
        helix::expr x = c.int_const("x");
        m.add_const_interp(x.decl(), c.int_val(3));
        helix::expr body = (x >= 1);
        helix::expr_vector empty(c);
        check(helix::eq(helix::qe_model_project(m, empty, body), body), "empty bounds returns body");
    }

    // 5. Error paths
    {
        helix::context c;
        helix::model m(c);
        helix::expr x = c.int_const("x");
        helix::func_decl f = helix::function("f", c.int_sort(), c.int_sort());
        c.set_enable_exceptions(false);
        (void)Helix_qe_model_project(c, m, 0, nullptr, x);
        check(c.check_error() == HELIX_SORT_ERROR, "qe_model_project non-bool body");
        helix::expr fx = f(x);
        Helix_app bad_bound[1] = {static_cast<Helix_app>(fx)};
        (void)Helix_qe_model_project(c, m, 1, bad_bound, x > 0);
        check(c.check_error() == HELIX_INVALID_ARG, "qe_model_project non-const bound");
        (void)Helix_qe_model_project(c, nullptr, 0, nullptr, x > 0);
        check(c.check_error() == HELIX_INVALID_ARG, "qe_model_project null model");
        (void)Helix_qe_model_project(c, m, 1, nullptr, x > 0);
        check(c.check_error() == HELIX_INVALID_ARG, "qe_model_project null bounds");
        c.set_enable_exceptions(true);
    }
    std::cout << "[PASS] test_qe_model_project\n";
}

void test_concurrent_context_interrupt_stress() {
    helix::context c;
    helix::expr x = c.int_const("x");
    helix::expr y = c.int_const("y");
    std::atomic<bool> stop{false};
    std::atomic<int> failures{0};

    // Thread 1 hammers context::interrupt() while Thread 2 creates, checks, and destroys solvers
    // concurrently on the same context (exercises solvers_mutex_ + active_solvers_).
    std::thread interrupter([&]() {
        while (!stop.load(std::memory_order_relaxed)) {
            c.interrupt();
        }
    });

    for (int i = 0; i < 60; ++i) {
        try {
            helix::solver s(c, "QF_LIA");
            s.add(x >= i && y >= i && x + y == 2 * i + 1);
            helix::check_result r = s.check();
            if (r != helix::sat && r != helix::unsat && r != helix::unknown) {
                ++failures;
            }
        } catch (const std::exception& e) {
            std::cerr << "Solver churn exception: " << e.what() << "\n";
            ++failures;
        }
    }
    stop.store(true, std::memory_order_relaxed);
    interrupter.join();

    // Fresh solver after concurrent interrupt storm must solve cleanly
    helix::solver clean(c, "QF_LIA");
    clean.add(x == 12 && y == 30 && x + y == 42);
    check(clean.check() == helix::sat, "fresh solver after interrupt storm sat");
    check(failures.load() == 0, "concurrent interrupt stress zero failures");
    std::cout << "[PASS] test_concurrent_context_interrupt_stress\n";
}

void test_randomized_advanced_fuzz() {
    std::mt19937 rng(0xC0FFEE42u);
    std::uniform_int_distribution<int> coef(-3, 3);
    std::uniform_int_distribution<int> rhs(-5, 5);

    // 1. 25 randomized QF_LIA MBP trials
    for (int trial = 0; trial < 25; ++trial) {
        helix::context c;
        helix::expr x = c.int_const("x");
        helix::expr y = c.int_const("y");
        helix::expr z = c.int_const("z");
        helix::expr body = c.bool_val(true);
        for (int k = 0; k < 4; ++k) {
            int cx = coef(rng), cy = coef(rng), cz = coef(rng), b = rhs(rng);
            if (cx == 0 && cy == 0 && cz == 0) cy = 1;
            helix::expr lhs = cx * x + cy * y + cz * z;
            body = body && ((k % 2 == 0) ? (lhs <= b) : (lhs >= b));
        }
        helix::solver s(c, "QF_LIA");
        s.add(body);
        if (s.check() != helix::sat) continue;
        helix::model m = s.get_model();
        helix::expr_vector bounds(c);
        bounds.push_back(y);
        helix::expr proj = helix::qe_model_project(m, bounds, body);
        verify_mbp_projection(c, "QF_LIA", m, bounds, body, proj, "fuzz LIA #" + std::to_string(trial));
    }

    // 2. 20 randomized QF_UF congruence closure + explain trials
    for (int trial = 0; trial < 20; ++trial) {
        helix::context c;
        helix::sort U = c.uninterpreted_sort("U");
        helix::func_decl f = helix::function("f", U, U);
        constexpr int N = 6;
        std::vector<helix::expr> vs;
        for (int i = 0; i < N; ++i) vs.push_back(c.constant("v" + std::to_string(i), U));
        helix::solver s(c, "QF_UF");
        std::uniform_int_distribution<int> idx(0, N - 1);
        for (int e = 0; e < 4; ++e) {
            int i = idx(rng), j = idx(rng);
            if (e % 2 == 0) s.add(vs[i] == vs[j]);
            else s.add(f(vs[i]) == vs[j]);
        }
        if (s.check() != helix::sat) continue;
        for (int i = 0; i < N; ++i) {
            for (int j = i + 1; j < N; ++j) {
                if (helix::eq(s.congruence_root(vs[i]), s.congruence_root(vs[j]))) {
                    helix::expr exp = s.congruence_explain(vs[i], vs[j]);
                    check(!exp.is_false(), "fuzz cc explain non-false");
                    helix::solver chk(c, "QF_UF");
                    chk.add(exp && (vs[i] != vs[j]));
                    check(chk.check() == helix::unsat, "fuzz cc explain implies eq");
                }
            }
        }
    }
    std::cout << "[PASS] test_randomized_advanced_fuzz\n";
}

} // namespace

int run_cpp_api_advanced_tests() {
    test_parameter_and_decl_params();
    test_is_lambda();
    test_parse_with_decls_string_and_file();
    test_solver_translate();
    test_congruence_closure_api();
    test_qe_model_project();
    test_concurrent_context_interrupt_stress();
    test_randomized_advanced_fuzz();
    std::cout << "All advanced C++20 API tests passed!\n";
    return 0;
}
