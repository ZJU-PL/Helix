#include "test_helpers.hpp"

#include "exists_forall/ef_solver.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "model/mbp/mbp.hpp"

#include <array>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_lra_mbp() {
    Theory th;
    th.set_logic(Logics::value_of("LRA"));
    Term* x = th.term(th.declare_fun("x", {}, th.real_sort()));
    Term* y = th.term(th.declare_fun("y", {}, th.real_sort()));
    Sort* r2[2] = {th.real_sort(), th.real_sort()};
    auto* lt_f = th.get_function(smtlib::LT, r2);
    auto* gt_f = th.get_function(smtlib::GT, r2);
    auto* plus_f = th.get_function(smtlib::PLUS, r2);
    auto* mul_f = th.get_function(smtlib::MUL, r2);
    std::vector<Term*> lits = {
        th.term(lt_f, x, y),
        th.term(lt_f, y, th.term(plus_f, x, th.constant(Rational::value_of(2, 1), th.real_sort()))),
        th.term(gt_f, y, th.constant(Rational::zero(), th.real_sort())),
        th.term(lt_f, y, th.constant(Rational::value_of(5, 1), th.real_sort())),
        th.term(gt_f, th.term(mul_f, th.constant(Rational::value_of(2, 1), th.real_sort()), y), x),
    };
    auto eval = [&](Term* t) -> Term* {
        if (t == x) return th.constant(Rational::value_of(1, 1), th.real_sort());
        if (t == y) return th.constant(Rational::value_of(2, 1), th.real_sort());
        if (t->is_constant()) return t;
        return th.constant(Rational::zero(), t->sort());
    };
    std::vector<Term*> out_lits;
    CHECK(mbp::project_lra_cube(th, eval, lits, {y}, out_lits));
    CHECK(!out_lits.empty());

    std::ostringstream chk;
    chk << "(set-logic LRA)\n(declare-const x Real)\n(assert (and";
    for (Term* l : out_lits) chk << " " << print_term::format_term(l, false);
    chk << "))\n";
    chk << "(assert (not (exists ((y Real)) (and (< x y) (< y (+ x 2.0)) (> y 0.0) (< y 5.0) (> (* 2.0 y) x)))))\n";
    chk << "(check-sat)\n";
    CHECK(trim(run_smt2(chk.str(), {{":ef-solver", "off"}})) == "unsat");

    std::cout << "[PASS] test_lra_mbp\n";
    ++g_passed;
}

static void test_lia_mbp() {
    Theory th;
    th.set_logic(Logics::value_of("LIA"));
    Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
    Term* y = th.term(th.declare_fun("y", {}, th.int_sort()));
    Sort* i2[2] = {th.int_sort(), th.int_sort()};
    Sort* i1[1] = {th.int_sort()};
    std::string_view d2[1] = {"2"};
    auto* div2_f = th.get_function_with_result(smtlib::DIVISIBLE, d2, th.bool_sort(), i1);
    std::vector<Term*> lits = {
        th.term(th.get_function(smtlib::LEQ, i2), x, y),
        th.term(th.get_function(smtlib::LEQ, i2), y, th.term(th.get_function(smtlib::PLUS, i2), x, th.numeral(3, th.int_sort()))),
        th.term(div2_f, y),
    };
    auto eval = [&](Term* t) -> Term* {
        if (t == x) return th.numeral(1, th.int_sort());
        if (t == y) return th.numeral(2, th.int_sort());
        if (t->is_constant()) return t;
        return th.numeral(0, th.int_sort());
    };
    std::vector<Term*> out_lits;
    CHECK(mbp::project_lia_cube(th, eval, lits, {y}, out_lits));
    std::ostringstream chk_sat;
    chk_sat << "(set-logic LIA)\n(declare-const x Int)\n(assert (= x 1))\n";
    for (Term* l : out_lits) chk_sat << "(assert " << print_term::format_term(l, false) << ")\n";
    chk_sat << "(check-sat)\n";
    CHECK(trim(run_smt2(chk_sat.str())) == "sat");

    std::cout << "[PASS] test_lia_mbp\n";
    ++g_passed;
}

static void test_ef_solver() {
    const std::string ef_lra_sat = R"(
        (set-logic LRA)
        (set-option :produce-models true)
        (declare-const x Real)
        (assert (<= 0.0 x)) (assert (<= x 10.0))
        (assert (forall ((y Real)) (=> (and (<= 0.0 y) (<= y 5.0)) (>= x y))))
        (check-sat)
        (get-value (x))
    )";
    std::string r_def = run_smt2(ef_lra_sat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj"}, {":model-check-mode", "true"}});
    CHECK(r_def.find("sat") != std::string::npos && r_def.find("unsat") == std::string::npos);
    CHECK(r_def.find("ERROR") == std::string::npos && r_def.find("(error") == std::string::npos);
    std::string r_wide = run_smt2(ef_lra_sat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj-wide"}, {":model-check-mode", "true"}});
    CHECK(r_wide.find("sat") != std::string::npos && r_wide.find("unsat") == std::string::npos);
    CHECK(r_wide.find("ERROR") == std::string::npos && r_wide.find("(error") == std::string::npos);

    const std::string ef_lra_unsat = R"(
        (set-logic LRA)
        (declare-const x Real)
        (assert (<= 0.0 x)) (assert (<= x 4.0))
        (assert (forall ((y Real)) (=> (and (<= 0.0 y) (<= y 5.0)) (>= x y))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ef_lra_unsat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj"}})) == "unsat");
    CHECK(trim(run_smt2(ef_lra_unsat, {{":ef-solver", "on"}, {":ef-gen-mode", "subst"}})) == "unsat");

    const std::string ef_lia_sat = R"(
        (set-logic LIA)
        (set-option :produce-models true)
        (declare-const x Int)
        (assert (<= x 6))
        (assert (forall ((y Int)) (=> (and (<= 0 y) (<= y 3)) (>= (+ x y) 5))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ef_lia_sat, {{":ef-solver", "on"}, {":ef-gen-mode", "proj"}, {":model-check-mode", "true"}})) == "sat");

    // Direct check_assertions verification on EfSolver (valid SAT passes, missing snapshot fails).
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        Theory th;
        th.set_logic(Logics::value_of("LIA"));
        Term* x = th.term(th.declare_fun("x", {}, th.int_sort()));
        TermVariable* y = th.create_term_variable("y", th.int_sort());
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        Term* c_hi = th.term(th.get_function(smtlib::LEQ, i2), x, th.numeral(6));
        Term* y_lo = th.term(th.get_function(smtlib::LEQ, i2), th.numeral(0), y);
        Term* y_hi = th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(3));
        Term* xy = th.term(th.get_function(smtlib::PLUS, i2), x, y);
        Term* body = th.mk_implies(th.mk_and(y_lo, y_hi), th.term(th.get_function(smtlib::GEQ, i2), xy, th.numeral(5)));
        std::array<TermVariable*, 1> yvars{y};
        Term* fa = th.forall(yvars, body);
        std::vector<Term*> as{c_hi, fa};
        ef::EfSolver ef(th, log);
        std::string err;
        CHECK(!ef.check_assertions(as, err));
        CHECK(ef.solve(as, "proj") == ef::EfResult::SAT);
        CHECK(ef.check_assertions(as, err));
    }

    std::cout << "[PASS] test_ef_solver\n";
    ++g_passed;
}

int run_mbp_ef_tests() {
    test_lra_mbp();
    test_lia_mbp();
    test_ef_solver();
    std::cout << "All " << g_passed << " mbp/ef tests passed!\n";
    return 0;
}
