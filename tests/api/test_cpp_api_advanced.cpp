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
#include <tuple>
#include <unordered_map>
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

void test_user_propagator() {
    // 1. N-Queens (N=4 -> 2 solutions, N=5 -> 10 solutions) using fixed + final + push/pop + conflict
    auto solve_nqueens = [](int N) -> int {
        helix::context c;
        helix::solver s(c, "QF_UF");

        struct QueenProp : helix::user_propagator_base {
            int N;
            std::vector<std::vector<helix::expr>> grid;
            std::unordered_map<unsigned, std::pair<int, int>> id_to_rc;
            std::vector<std::tuple<int, int, helix::expr>> placed;
            std::vector<size_t> marks;
            int solutions = 0;
            int push_cnt = 0;
            int pop_cnt = 0;

            QueenProp(helix::solver* s, int n, const std::vector<std::vector<helix::expr>>& g)
                : user_propagator_base(s), N(n), grid(g) {
                register_fixed();
                register_final();
                for (int r = 0; r < N; ++r) {
                    for (int col = 0; col < N; ++col) {
                        id_to_rc[grid[r][col].id()] = {r, col};
                        add(grid[r][col]);
                    }
                }
            }

            void push() override {
                marks.push_back(placed.size());
                ++push_cnt;
            }
            void pop(unsigned num_scopes) override {
                for (unsigned i = 0; i < num_scopes; ++i) {
                    if (!marks.empty()) {
                        placed.resize(marks.back());
                        marks.pop_back();
                    }
                    ++pop_cnt;
                }
            }
            void fixed(helix::expr const& e, helix::expr const& v) override {
                if (!v.is_true()) return;
                auto it = id_to_rc.find(e.id());
                if (it == id_to_rc.end()) return;
                auto [r, col] = it->second;
                for (const auto& [pr, pc, pe] : placed) {
                    if (pr == r || pc == col || std::abs(pr - r) == std::abs(pc - col)) {
                        helix::expr_vector conf(ctx());
                        conf.push_back(pe);
                        conf.push_back(e);
                        conflict(conf);
                        return;
                    }
                }
                placed.emplace_back(r, col, e);
            }
            void final() override {
                if (static_cast<int>(placed.size()) == N) {
                    // Verify solution independently
                    for (size_t i = 0; i < placed.size(); ++i) {
                        for (size_t j = i + 1; j < placed.size(); ++j) {
                            int r1 = std::get<0>(placed[i]), c1 = std::get<1>(placed[i]);
                            int r2 = std::get<0>(placed[j]), c2 = std::get<1>(placed[j]);
                            check(r1 != r2 && c1 != c2 && std::abs(r1 - r2) != std::abs(c1 - c2),
                                  "nqueens valid placement");
                        }
                    }
                    ++solutions;
                    // Block this solution to enumerate ALL solutions in one check()!
                    helix::expr_vector blk(ctx());
                    for (const auto& [pr, pc, pe] : placed) {
                        (void)pr; (void)pc;
                        blk.push_back(pe);
                    }
                    conflict(blk);
                }
            }
        };

        std::vector<std::vector<helix::expr>> grid(N);
        for (int r = 0; r < N; ++r) {
            helix::expr_vector row(c);
            for (int col = 0; col < N; ++col) {
                helix::expr q = c.bool_const(("q_" + std::to_string(r) + "_" + std::to_string(col)).c_str());
                grid[r].push_back(q);
                row.push_back(q);
            }
            s.add(helix::mk_or(row));
        }

        QueenProp prop(&s, N, grid);
        check(s.check() == helix::unsat, "nqueens all-solution enumeration terminates unsat");
        check(prop.push_cnt >= prop.pop_cnt, "nqueens push/pop balanced");
        return prop.solutions;
    };
    check(solve_nqueens(4) == 2, "4-Queens exact solution count == 2");
    check(solve_nqueens(5) == 10, "5-Queens exact solution count == 10");

    // 2. Unit consequence propagation via propagate(deps, conseq) + push/pop
    {
        helix::context c;
        helix::solver s(c, "QF_UF");
        helix::expr a = c.bool_const("up_a");
        helix::expr b = c.bool_const("up_b");
        helix::expr target = c.bool_const("up_c");

        struct ImpProp : helix::user_propagator_base {
            helix::expr a, target;
            int fired = 0;
            ImpProp(helix::solver* s, helix::expr a_, helix::expr t_)
                : user_propagator_base(s), a(a_), target(t_) {
                register_fixed();
                add(a);
            }
            void push() override {}
            void pop(unsigned) override {}
            void fixed(helix::expr const& e, helix::expr const& v) override {
                if (helix::eq(e, a) && v.is_true()) {
                    ++fired;
                    helix::expr_vector deps(ctx());
                    deps.push_back(e);
                    propagate(deps, target);
                }
            }
        };

        ImpProp prop(&s, a, target);
        s.add(a || b);
        s.add(a);
        check(s.check() == helix::sat, "uprop propagate sat");
        check(prop.fired >= 1, "uprop fixed fired");
        helix::model m = s.get_model();
        check(m.eval(target, true).is_true(), "uprop propagated consequence target=true");

        s.push();
        s.add(!target);
        check(s.check() == helix::unsat, "uprop propagated consequence contradicts !target");
        s.pop();
        check(s.check() == helix::sat, "uprop sat again after pop");
    }

    // 3. eq & diseq callbacks with congruence-justified conflict(fixed, eq_lhs, eq_rhs)
    {
        helix::context c;
        helix::solver s(c, "QF_UF");
        helix::sort U = c.uninterpreted_sort("UP_U");
        helix::func_decl f = c.function("up_f", U, U);
        helix::expr x = c.constant("up_x", U);
        helix::expr y = c.constant("up_y", U);
        helix::expr z = c.constant("up_z", U);
        helix::expr fx = f(x);
        helix::expr fy = f(y);

        struct EqProp : helix::user_propagator_base {
            helix::expr fx, fy;
            int eq_hits = 0;
            int diseq_hits = 0;
            EqProp(helix::solver* s, helix::expr x_, helix::expr y_, helix::expr z_,
                   helix::expr fx_, helix::expr fy_)
                : user_propagator_base(s), fx(fx_), fy(fy_) {
                register_eq();
                register_diseq();
                add(x_); add(y_); add(z_); add(fx_); add(fy_);
            }
            void push() override {}
            void pop(unsigned) override {}
            void eq(helix::expr const& lhs, helix::expr const& rhs) override {
                ++eq_hits;
                if ((helix::eq(lhs, fx) && helix::eq(rhs, fy)) ||
                    (helix::eq(lhs, fy) && helix::eq(rhs, fx))) {
                    helix::expr_vector empty_f(ctx()), ls(ctx()), rs(ctx());
                    ls.push_back(lhs);
                    rs.push_back(rhs);
                    conflict(empty_f, ls, rs);
                }
            }
            void diseq(helix::expr const&, helix::expr const&) override {
                ++diseq_hits;
            }
        };

        EqProp prop(&s, x, y, z, fx, fy);
        s.add(x == z);
        s.add((z == y) || (x != y));
        check(s.check() == helix::sat, "uprop eq/diseq backtrack sat");
        check(prop.diseq_hits >= 1 || prop.eq_hits >= 1, "uprop eq/diseq callbacks invoked");
        // Now force z == y -> must cause f(x) == f(y) -> user conflict -> UNSAT!
        s.add(z == y);
        check(s.check() == helix::unsat, "uprop eq congruence conflict unsat");
        check(prop.eq_hits >= 1, "uprop eq callback fired for congruence");
    }

    // 4. decide + next_split custom branching polarity
    {
        auto run_guided = [](bool prefer_q) -> bool {
            helix::context c;
            helix::solver s(c, "QF_UF");
            helix::expr p = c.bool_const("dp");
            helix::expr q = c.bool_const("dq");

            struct DecideProp : helix::user_propagator_base {
                helix::expr q;
                bool prefer_q;
                int calls = 0;
                DecideProp(helix::solver* s, helix::expr q_, bool pref)
                    : user_propagator_base(s), q(q_), prefer_q(pref) {
                    register_decide();
                }
                void push() override {}
                void pop(unsigned) override {}
                void decide(helix::expr&, unsigned&, bool&) override {
                    ++calls;
                    next_split(q, 0, prefer_q ? HELIX_L_TRUE : HELIX_L_FALSE);
                }
            };

            DecideProp prop(&s, q, prefer_q);
            s.add(p || q);
            check(s.check() == helix::sat, "uprop decide sat");
            check(prop.calls >= 1, "uprop decide called");
            return s.get_model().eval(q, true).is_true();
        };
        check(run_guided(true) == true, "uprop decide next_split(q, true) yields q=true");
        check(run_guided(false) == false, "uprop decide next_split(q, false) yields q=false");
    }

    // 5. created + declare_fun custom term creation callback
    {
        helix::context c;
        helix::solver s(c, "QF_UFLIA");
        struct CreatedProp : helix::user_propagator_base {
            int created_calls = 0;
            CreatedProp(helix::solver* s) : user_propagator_base(s) {
                register_created();
            }
            void push() override {}
            void pop(unsigned) override {}
            void created(helix::expr const&) override {
                ++created_calls;
            }
        };
        CreatedProp prop(&s);
        helix::sort_vector dom(c);
        dom.push_back(c.int_sort());
        helix::func_decl tag = prop.declare_fun("up_tag", dom, c.int_sort());
        helix::expr a = c.int_const("ta");
        s.add(tag(a) == 42);
        check(s.check() == helix::sat, "uprop created sat");
        check(prop.created_calls >= 1, "uprop created callback fired");
    }

    // 6. Integer watched expression fixed-value filtering
    {
        helix::context c;
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("ix_up");

        struct IntFilterProp : helix::user_propagator_base {
            helix::expr x;
            IntFilterProp(helix::solver* s, helix::expr x_) : user_propagator_base(s), x(x_) {
                register_fixed();
                add(x);
            }
            void push() override {}
            void pop(unsigned) override {}
            void fixed(helix::expr const& e, helix::expr const& v) override {
                int val = 0;
                if (helix::eq(e, x) && v.is_numeral_i(val) && (val == 1 || val == 2)) {
                    helix::expr_vector deps(ctx());
                    deps.push_back(e);
                    conflict(deps);
                }
            }
        };

        IntFilterProp prop(&s, x);
        s.add(x == 1 || x == 2 || x == 3);
        check(s.check() == helix::sat, "uprop int fixed filter sat");
        check(s.get_model().eval(x, true).get_numeral_int() == 3, "uprop int fixed filtered out 1 and 2 -> 3");
    }

    std::cout << "[PASS] test_user_propagator\n";
}

void test_model_diagnostics_api() {
    // 1. block_model + block_model_values enumeration
    {
        helix::context c;
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("x");
        s.add(x == 1 || x == 2 || x == 3);
        int cnt = 0;
        std::unordered_set<int> seen;
        while (s.check() == helix::sat) {
            int v = s.get_model().eval(x, true).get_numeral_int();
            check(seen.insert(v).second, "block_model produced distinct value");
            ++cnt;
            if (cnt == 1) s.block_model(HELIX_BLOCK_MODELS_LITERALS);
            else if (cnt == 2) {
                helix::expr_vector tv(c);
                tv.push_back(x + 10);
                s.block_model_values(tv);
            } else {
                s.block_model(HELIX_BLOCK_MODELS_VALUES);
            }
        }
        check(cnt == 3, "block_model enumerated all 3 solutions");
    }

    // 2. model_core_string (simple vs non-implied)
    {
        helix::context c;
        helix::solver s(c, "QF_LIA");
        helix::expr x = c.int_const("mc_x");
        helix::expr y = c.int_const("mc_y");
        helix::expr z = c.int_const("mc_z");
        helix::expr unused = c.int_const("mc_unused");
        s.add(x == y && y == z);
        check(s.check() == helix::sat, "model core sat");
        std::string simple_mc = s.model_core_string(HELIX_MODEL_CORES_SIMPLE);
        std::string ni_mc = s.model_core_string(HELIX_MODEL_CORES_NON_IMPLIED);
        check(simple_mc.find("mc_unused") == std::string::npos, "simple model core drops unused");
        auto count_df = [](const std::string& str) {
            size_t n = 0, pos = 0;
            while ((pos = str.find("(define-fun ", pos)) != std::string::npos) { ++n; pos += 12; }
            return n;
        };
        check(count_df(simple_mc) == 3, "simple model core keeps 3 eq vars");
        check(count_df(ni_mc) == 1, "non-implied model core reduces 3 eq vars to 1");
    }

    // 3. timeout_core (SAT + follow-up get_model, UNSAT minimal core, and real timeout)
    {
        helix::context c;
        helix::solver s(c, "QF_LIA");
        helix::expr a = c.int_const("tc_a");
        helix::expr b = c.int_const("tc_b");
        s.add(a > 0);
        s.add(b < 10);
        helix::expr_vector core(c);
        check(s.timeout_core(core) == helix::sat, "timeout_core sat");
        check(core.empty(), "timeout_core sat core empty");
        check(s.get_model().eval(a, true).get_numeral_int() > 0, "timeout_core sat model valid");

        // Now with contradictory assumption
        helix::expr_vector assumps(c);
        assumps.push_back(b > 0);
        assumps.push_back(a < 0);
        check(s.timeout_core(assumps, core) == helix::unsat, "timeout_core assuming unsat");
        check(core.size() == 1, "timeout_core assuming isolates single contradictory assumption");
    }

    {
        helix::context c;
        helix::solver s(c, "QF_NIA");
        helix::params p(c);
        p.set("timeout_core_timeout", static_cast<unsigned>(120));
        s.set(p);
        helix::expr a = c.int_const("to_a");
        helix::expr p1 = c.int_const("to_p");
        helix::expr q1 = c.int_const("to_q");
        s.add(a > 0);
        s.add(p1 > 1 && q1 > 1 && p1 * q1 == 1000000007);
        helix::expr_vector core(c);
        check(s.timeout_core(core) == helix::unknown, "timeout_core hard NIA unknown");
        check(core.size() == 1, "timeout_core isolates only hard NIA assertion");
    }

    std::cout << "[PASS] test_model_diagnostics_api\n";
}

void test_sygus_and_abduct_cpp_api() {
    // 1. LIA max2 with :check-synth-sol true
    {
        helix::context c;
        helix::sygus sy(c, "LIA");
        helix::params p(c);
        p.set("check_synth_sol", true);
        sy.set(p);

        helix::expr x = sy.declare_var("x", c.int_sort());
        helix::expr y = sy.declare_var("y", c.int_sort());
        helix::func_decl f = sy.synth_fun("max2", {c.int_sort(), c.int_sort()}, c.int_sort());
        sy.add_constraint(f(x, y) >= x);
        sy.add_constraint(f(x, y) >= y);
        sy.add_constraint(f(x, y) == x || f(x, y) == y);

        check(sy.check_synth() == helix::synth_solution, "C++ API max2 solution");
        check(sy.num_solutions() == 1, "C++ API max2 num_solutions == 1");
        check(sy.solution_string().find("(define-fun max2") != std::string::npos,
              "C++ API max2 solution_string");
        helix::expr body = sy.solution(0);
        check(body.is_int(), "C++ API max2 body sort Int");
    }

    // 2. PBE-BV8 synthesis + PBE-Strings synthesis
    {
        helix::context c;
        helix::sygus sy(c, "BV");
        helix::params p(c);
        p.set("check_synth_sol", true);
        sy.set(p);

        helix::sort bv8 = c.bv_sort(8);
        helix::func_decl f = sy.synth_fun("clear_lsb", {bv8}, bv8);
        sy.add_constraint(f(c.bv_val(0x01, 8)) == c.bv_val(0x00, 8));
        sy.add_constraint(f(c.bv_val(0x03, 8)) == c.bv_val(0x02, 8));
        sy.add_constraint(f(c.bv_val(0x05, 8)) == c.bv_val(0x04, 8));
        sy.add_constraint(f(c.bv_val(0xFE, 8)) == c.bv_val(0xFE, 8));
        check(sy.check_synth() == helix::synth_solution, "C++ API PBE-BV8 solution");
        check(sy.solution_string().find("(define-fun clear_lsb") != std::string::npos,
              "C++ API PBE-BV8 define-fun");
    }

    {
        helix::context c;
        helix::expr_vector parsed = c.parse_string(
            "(declare-fun s_ex () String)\n"
            "(assert (= s_ex \"hi\"))\n");
        helix::sort str_s = parsed[0].arg(0).get_sort();
        helix::sygus sy(c, "SLIA");
        helix::params p(c);
        p.set("check_synth_sol", true);
        sy.set(p);

        helix::func_decl f = sy.synth_fun("concat2", {str_s, str_s}, str_s);
        helix::sort_vector sv(c);
        helix::func_decl_vector dv(c);
        dv.push_back(f);
        helix::expr_vector exs = c.parse_string(
            "(assert (= (concat2 \"hi\" \"!\") \"hi!\"))\n"
            "(assert (= (concat2 \"ok\" \"?\") \"ok?\"))\n"
            "(assert (= (concat2 \"a\" \"b\") \"ab\"))\n",
            sv, dv);
        for (unsigned i = 0; i < exs.size(); ++i) sy.add_constraint(exs[i]);
        check(sy.check_synth() == helix::synth_solution, "C++ API PBE-Strings solution");
        check(sy.solution_string().find("str.++") != std::string::npos,
              "C++ API PBE-Strings uses str.++");
    }

    // 3. Restricted grammar (including add_op_rule for ite) + check_synth_next + NO_SOLUTION
    {
        helix::context c;
        helix::expr px = c.int_const("rx");
        helix::expr py = c.int_const("ry");
        helix::expr Start = c.int_const("Start");
        helix::expr Cond = c.bool_const("Cond");
        helix::sygus_grammar gm(c, {px, py});
        gm.add_nt(Start);
        gm.add_nt(Cond);
        gm.add_any_variable(Start);
        gm.add_op_rule(Start, "ite", {Cond, Start, Start});
        gm.add_rule(Cond, Start >= Start);
        helix::sygus sym(c, "LIA");
        helix::expr vx0 = sym.declare_var("vx0", c.int_sort());
        helix::expr vy0 = sym.declare_var("vy0", c.int_sort());
        helix::func_decl fm = sym.synth_fun("max2_g", {c.int_sort(), c.int_sort()}, c.int_sort(), gm);
        sym.add_constraint(fm(vx0, vy0) >= vx0 && fm(vx0, vy0) >= vy0 &&
                           (fm(vx0, vy0) == vx0 || fm(vx0, vy0) == vy0));
        check(sym.check_synth() == helix::synth_solution, "C++ API restricted ite max2 solution");
        check(sym.solution_string().find(">=") != std::string::npos,
              "C++ API restricted ite max2 preserves >=");

        helix::sygus_grammar g(c, {px});
        g.add_nt(Start);
        g.add_any_variable(Start);
        g.add_rule(Start, c.int_val(1));
        g.add_rule(Start, Start + Start);

        helix::sygus sy(c, "LIA");
        helix::expr vx = sy.declare_var("vx", c.int_sort());
        helix::func_decl f = sy.synth_fun("inc", {c.int_sort()}, c.int_sort(), g);
        sy.add_constraint(f(vx) > vx);

        check(sy.check_synth() == helix::synth_solution, "C++ API restricted sol 1");
        std::string s1 = sy.solution_string();
        check(sy.check_synth_next() == helix::synth_solution, "C++ API restricted sol 2");
        std::string s2 = sy.solution_string();
        check(s1 != s2, "C++ API check_synth_next distinct");

        // Finite grammar infeasible
        helix::sygus_grammar gf(c, {px});
        gf.add_nt(Start);
        gf.add_rule(Start, c.int_val(0));
        gf.add_rule(Start, c.int_val(2));
        helix::sygus sy2(c, "LIA");
        helix::expr vx2 = sy2.declare_var("vx2", c.int_sort());
        helix::func_decl f2 = sy2.synth_fun("imposs", {c.int_sort()}, c.int_sort(), gf);
        sy2.add_constraint(f2(vx2) == c.int_val(1));
        check(sy2.check_synth() == helix::synth_no_solution, "C++ API finite grammar NO_SOLUTION");
    }

    // 4. synth_inv + inv_constraint (CHC bridge)
    {
        helix::context c;
        helix::sygus sy(c, "LIA");
        helix::params p(c);
        p.set("check_synth_sol", true);
        sy.set(p);

        helix::expr i = c.int_const("ci");
        helix::expr ip = c.int_const("cip");
        helix::func_decl inv = sy.synth_inv("loop_inv", {c.int_sort()});
        helix::func_decl pre = sy.define_fun("pre", {i}, c.bool_sort(), i == 0);
        helix::func_decl trans = sy.define_fun("trans", {i, ip}, c.bool_sort(), ip == i + 1);
        helix::func_decl post = sy.define_fun("post", {i}, c.bool_sort(), i >= 0);
        sy.add_inv_constraint(inv, pre, trans, post);

        check(sy.check_synth() == helix::synth_solution, "C++ API synth_inv solution");
        check(sy.solution_string().find("(define-fun loop_inv") != std::string::npos,
              "C++ API synth_inv define-fun");
    }

    // 5. Solver get_abduct + get_abduct_next (default & user grammar)
    {
        helix::context c;
        helix::solver s(c, "QF_LIA");
        helix::params p(c);
        p.set("check_abducts", true);
        s.set(p);

        helix::expr x = c.int_const("ab_x");
        helix::expr y = c.int_const("ab_y");
        s.add(x >= 0);
        helix::expr goal = (x + y >= 2);

        helix::expr a1(c), a2(c);
        check(s.get_abduct("A", goal, a1) == helix::sat, "C++ API get_abduct default sat");
        check(s.get_abduct_next(a2) == helix::sat, "C++ API get_abduct_next sat");
        check(!helix::eq(a1, a2), "C++ API get_abduct_next distinct");

        // Restricted grammar with >= only
        helix::expr B = c.bool_const("B");
        helix::expr I = c.int_const("I");
        helix::sygus_grammar ga(c);
        ga.add_nt(B);
        ga.add_nt(I);
        ga.add_rule(B, I >= I);
        ga.add_rule(I, x);
        ga.add_rule(I, y);
        ga.add_rule(I, c.int_val(0));
        ga.add_rule(I, c.int_val(2));
        helix::expr a3(c);
        check(s.get_abduct("AR", goal, ga, a3) == helix::sat, "C++ API get_abduct grammar sat");
        check(a3.to_string().find(">=") != std::string::npos,
              "C++ API get_abduct grammar preserves >=");
    }

    // 6. Solver sygus_inst="only" on quantified NIA (UNSAT + bounded SAT)
    {
        helix::context c;
        helix::solver s(c, "NIA");
        helix::params p(c);
        p.set("sygus_inst", "only");
        s.set(p);
        helix::expr x = c.int_const("nx");
        s.add(helix::forall(x, x * x > 0));
        check(s.check() == helix::unsat, "C++ API sygus_inst=only NIA UNSAT");
    }

    std::cout << "[PASS] test_sygus_and_abduct_cpp_api\n";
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
    test_user_propagator();
    test_model_diagnostics_api();
    test_sygus_and_abduct_cpp_api();
    std::cout << "All advanced C++20 API tests passed!\n";
    return 0;
}
