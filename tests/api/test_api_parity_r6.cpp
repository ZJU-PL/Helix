#include <helix/helix++.h>

#include <cstdlib>
#include <iostream>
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

    // to_apps helper
    helix::expr_vector ev(c);
    ev.push_back(c.int_const("ta"));
    ev.push_back(c.int_const("tb"));
    auto apps = helix::to_apps(ev);
    check(apps.size() == 2, "to_apps valid");
    helix::expr_vector bad(c);
    bad.push_back(c.int_val(5));
    bool threw = false;
    try {
        (void)helix::to_apps(bad);
    } catch (const helix::exception&) {
        threw = true;
    }
    check(threw, "to_apps throws on non-app numeral");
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

} // namespace

int main() {
    test_parser_context_and_to_apps();
    test_numerals_and_tracking_semantics();
    test_const_array_chain_and_diophantine_regressions();
    std::cout << "All API parity round 6 tests passed!\n";
    return 0;
}
