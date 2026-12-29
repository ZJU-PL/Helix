#include "test_helpers.hpp"

#ifdef HELIX_HAS_LIBPOLY
#include "mcsat/ff_poly.hpp"
#include "mcsat/l2o.hpp"
#include "mcsat/mcsat_solver.hpp"
#endif

#include <algorithm>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

#ifdef HELIX_HAS_LIBPOLY
using namespace helix::mcsat;

static int g_passed = 0;

static void test_mcsat_standalone_nra() {
    // 1. Irrational algebraic root: x^2 = 2 /\ x > 0 -> SAT with x^2 == 2, x > 0
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly x2 = RationalPoly::mul(xp, xp);
        TermId eq = t.mk_rpoly_eq(x2, RationalPoly::from_bigint(BigInt(2)));
        TermId gt = t.mk_rpoly_gt(xp, RationalPoly::zero());
        solver.assert_formulas({eq, gt});
        CHECK(solver.solve() == McsatStatus::SAT);

        McsatValue xv;
        CHECK(solver.get_value(x, xv));
        CHECK(xv.is_lp());
        CHECK(!xv.is_rational());
        CHECK(lp_value_sgn(&xv.lp_value()) > 0);

        lp_value_t sq, two;
        lp_value_construct_none(&sq);
        lp_value_construct_none(&two);
        lp_value_mul(&sq, &xv.lp_value(), &xv.lp_value());
        lp_integer_t z2;
        lp_integer_construct_from_int(lp_Z, &z2, 2);
        lp_value_assign_raw(&two, LP_VALUE_INTEGER, &z2);
        CHECK(lp_value_cmp(&sq, &two) == 0);
        lp_integer_destruct(&z2);
        lp_value_destruct(&two);
        lp_value_destruct(&sq);
    }

    // 2. CAD conflict: x^2 + y^2 < 1 /\ x + y > 2 -> UNSAT
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly sum_sq = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
        TermId c1 = t.mk_rpoly_lt(sum_sq, RationalPoly::from_bigint(BigInt(1)));
        TermId c2 = t.mk_rpoly_gt(RationalPoly::add(xp, yp), RationalPoly::from_bigint(BigInt(2)));
        solver.assert_formulas({c1, c2});
        CHECK(solver.solve() == McsatStatus::UNSAT);
    }

    // 3. Vanishing leading coefficient: x * y = 1 /\ y = 0 -> UNSAT
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        TermId c1 = t.mk_rpoly_eq(RationalPoly::mul(xp, yp), RationalPoly::from_bigint(BigInt(1)));
        TermId c2 = t.mk_rpoly_eq(yp, RationalPoly::zero());
        solver.assert_formulas({c1, c2});
        CHECK(solver.solve() == McsatStatus::UNSAT);
    }

    std::cout << "[PASS] test_mcsat_standalone_nra\n";
    ++g_passed;
}

static void test_mcsat_standalone_nia() {
    // 1. Prime factoring: x * y = 7 /\ 1 < x < 7 /\ 1 < y < 7 -> UNSAT
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", true);
        TermId y = t.mk_arith_var("y", true);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly one = RationalPoly::from_bigint(BigInt(1));
        RationalPoly seven = RationalPoly::from_bigint(BigInt(7));
        solver.assert_formulas({
            t.mk_rpoly_eq(RationalPoly::mul(xp, yp), seven),
            t.mk_rpoly_gt(xp, one), t.mk_rpoly_lt(xp, seven),
            t.mk_rpoly_gt(yp, one), t.mk_rpoly_lt(yp, seven),
        });
        CHECK(solver.solve() == McsatStatus::UNSAT);
    }

    // 2. Sum of two squares: x^2 + y^2 = 3 -> UNSAT over Int
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", true);
        TermId y = t.mk_arith_var("y", true);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly s = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
        solver.assert_formulas({t.mk_rpoly_eq(s, RationalPoly::from_bigint(BigInt(3)))});
        CHECK(solver.solve() == McsatStatus::UNSAT);
    }

    // 3. Modular UNSAT: x^2 + y^2 = 4*z + 3 -> UNSAT over Int
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", true);
        TermId y = t.mk_arith_var("y", true);
        TermId z = t.mk_arith_var("z", true);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly zp = RationalPoly::from_var(z);
        RationalPoly lhs = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
        RationalPoly rhs = RationalPoly::add(
            RationalPoly::mul(RationalPoly::from_bigint(BigInt(4)), zp),
            RationalPoly::from_bigint(BigInt(3)));
        solver.assert_formulas({t.mk_rpoly_eq(lhs, rhs)});
        CHECK(solver.solve() == McsatStatus::UNSAT);
    }

    // 4. Pythagorean triple: x > 0 /\ y > 0 /\ z > 0 /\ x^2 + y^2 = z^2 -> SAT
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", true);
        TermId y = t.mk_arith_var("y", true);
        TermId z = t.mk_arith_var("z", true);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly zp = RationalPoly::from_var(z);
        RationalPoly lhs = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
        RationalPoly rhs = RationalPoly::mul(zp, zp);
        solver.assert_formulas({
            t.mk_rpoly_gt(xp, RationalPoly::zero()),
            t.mk_rpoly_gt(yp, RationalPoly::zero()),
            t.mk_rpoly_gt(zp, RationalPoly::zero()),
            t.mk_rpoly_eq(lhs, rhs),
        });
        CHECK(solver.solve() == McsatStatus::SAT);
        McsatValue xv, yv, zv;
        CHECK(solver.get_value(x, xv) && xv.is_integer());
        CHECK(solver.get_value(y, yv) && yv.is_integer());
        CHECK(solver.get_value(z, zv) && zv.is_integer());
        BigInt xi = xv.to_bigint(), yi = yv.to_bigint(), zi = zv.to_bigint();
        CHECK(xi > BigInt(0) && yi > BigInt(0) && zi > BigInt(0));
        CHECK(xi * xi + yi * yi == zi * zi);
    }

    std::cout << "[PASS] test_mcsat_standalone_nia\n";
    ++g_passed;
}

static void test_mcsat_standalone_incremental_and_assumptions() {
    McsatSolver solver;
    auto& t = solver.terms();
    TermId x = t.mk_arith_var("x", false);
    TermId y = t.mk_arith_var("y", false);
    RationalPoly xp = RationalPoly::from_var(x);
    RationalPoly yp = RationalPoly::from_var(y);
    RationalPoly circle = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));

    // Base: x^2 + y^2 = 1
    solver.assert_formulas({t.mk_rpoly_eq(circle, RationalPoly::from_bigint(BigInt(1)))});
    CHECK(solver.solve() == McsatStatus::SAT);

    // Push: x > 2 -> UNSAT
    solver.push();
    solver.assert_formulas({t.mk_rpoly_gt(xp, RationalPoly::from_bigint(BigInt(2)))});
    CHECK(solver.solve() == McsatStatus::UNSAT);
    solver.pop(1);

    // Back at base: SAT again
    CHECK(solver.solve() == McsatStatus::SAT);

    // Assumptions: [y >= 0, x > 2, x < 3] -> UNSAT with core subset containing (x > 2)
    TermId a0 = t.mk_rpoly_ge(yp, RationalPoly::zero());
    TermId a1 = t.mk_rpoly_gt(xp, RationalPoly::from_bigint(BigInt(2)));
    TermId a2 = t.mk_rpoly_lt(xp, RationalPoly::from_bigint(BigInt(3)));
    CHECK(solver.solve_with_assumptions({a0, a1, a2}) == McsatStatus::UNSAT);
    const auto& core = solver.unsat_assumption_indices();
    CHECK(!core.empty());
    bool has_a1 = false;
    for (size_t idx : core) {
        CHECK(idx < 3);
        if (idx == 1) has_a1 = true;
    }
    CHECK(has_a1);

    // Subsequent assumption check with satisfiable assumption -> SAT
    TermId a_sat = t.mk_rpoly_ge(xp, RationalPoly::zero());
    CHECK(solver.solve_with_assumptions({a_sat}) == McsatStatus::SAT);

    std::cout << "[PASS] test_mcsat_standalone_incremental_and_assumptions\n";
    ++g_passed;
}

static void test_mcsat_standalone_modes() {
    auto solve_with_opts = [](bool mgcd, bool nlsat, bool partial) {
        McsatSolver solver;
        solver.options().na_mgcd = mgcd;
        solver.options().na_nlsat = nlsat;
        solver.options().partial_restart = partial;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly sum_sq = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
        solver.assert_formulas({
            t.mk_rpoly_lt(sum_sq, RationalPoly::from_bigint(BigInt(1))),
            t.mk_rpoly_gt(RationalPoly::add(xp, yp), RationalPoly::from_bigint(BigInt(2))),
        });
        return solver.solve();
    };

    CHECK(solve_with_opts(true, false, true) == McsatStatus::UNSAT);
    CHECK(solve_with_opts(false, true, true) == McsatStatus::UNSAT);
    CHECK(solve_with_opts(false, false, false) == McsatStatus::UNSAT);
    CHECK(solve_with_opts(true, true, false) == McsatStatus::UNSAT);

    std::cout << "[PASS] test_mcsat_standalone_modes\n";
    ++g_passed;
}

static void test_smt2_qf_nra_algebraic() {
    const std::string smt = R"(
        (set-logic QF_NRA)
        (set-option :produce-models true)
        (declare-const x Real)
        (declare-const y Real)
        (assert (= (* x x) 2.0))
        (assert (> x 0.0))
        (assert (= (* y y y) 2.0))
        (check-sat)
        (get-value (x y))
    )";
    std::string out = run_smt2(smt, {{":model-check-mode", "true"}});
    CHECK(out.find("sat\n") == 0);
    CHECK(out.find("(root-obj (+ (* x x) (- 2.0)) 2)") != std::string::npos);
    CHECK(out.find("(root-obj (+ (* (* x x) x) (- 2.0)) 1)") != std::string::npos);

    // Degree-4 algebraic root: x^4 - 2*x^2 = 1 /\ x > 0
    const std::string deg4 = R"(
        (set-logic QF_NRA)
        (set-option :produce-models true)
        (declare-const x Real)
        (assert (= (- (* x x x x) (* 2.0 x x)) 1.0))
        (assert (> x 0.0))
        (check-sat)
        (get-model)
    )";
    std::string out4 = run_smt2(deg4, {{":model-check-mode", "true"}});
    CHECK(out4.find("sat\n") == 0);
    CHECK(out4.find("(root-obj (+ (+ (* (* (* x x) x) x) (* (- 2.0) (* x x))) (- 1.0)) 2)") != std::string::npos);

    std::cout << "[PASS] test_smt2_qf_nra_algebraic\n";
    ++g_passed;
}

static void test_smt2_qf_nra_cad_conflicts() {
    // Disjoint circle and line
    // Moved to tests/regress/mcsat/smt2_qf_nra_cad_conflicts_01.smt2

    // Hyperbola xy = 1 with x = 0 (vanishing leading coefficient)
    // Moved to tests/regress/mcsat/smt2_qf_nra_cad_conflicts_02.smt2

    // Real division by zero congruence
    // Moved to tests/regress/mcsat/smt2_qf_nra_cad_conflicts_03.smt2

    // Non-zero real division SAT with model check
    // Moved to tests/regress/mcsat/smt2_qf_nra_cad_conflicts_04.smt2

    std::cout << "[PASS] test_smt2_qf_nra_cad_conflicts\n";
    ++g_passed;
}

static void test_smt2_qf_nia_diophantine() {
    // Pythagorean triple SAT with model check
    // Moved to tests/regress/mcsat/smt2_qf_nia_diophantine_01.smt2

    // Sum of 3 squares: x^2 + y^2 + z^2 = 194 -> SAT
    // Moved to tests/regress/mcsat/smt2_qf_nia_diophantine_02.smt2

    // Prime 7 factoring UNSAT
    // Moved to tests/regress/mcsat/smt2_qf_nia_diophantine_03.smt2

    // Linear Diophantine GCD UNSAT
    // Moved to tests/regress/mcsat/smt2_qf_nia_diophantine_04.smt2

    // Quadratic modular UNSAT: x^2 + y^2 = 4z + 3
    // Moved to tests/regress/mcsat/smt2_qf_nia_diophantine_05.smt2

    std::cout << "[PASS] test_smt2_qf_nia_diophantine\n";
    ++g_passed;
}

static void test_smt2_qf_nia_div_mod_abs() {
    // Euclidean div/mod with positive & negative divisors
    // Moved to tests/regress/mcsat/smt2_qf_nia_div_mod_abs_01.smt2

    // Symbolic divisor & divisible: |a| = 15, -10 < b < 0, (mod a b) = 2 is UNSAT (no divisor of 13 or 17 in [1,9])
    // Moved to tests/regress/mcsat/smt2_qf_nia_div_mod_abs_02.smt2

    // Symbolic divisor & divisible SAT: a = 15, b = -7 => 15 = (-7)*(-2) + 1
    // Moved to tests/regress/mcsat/smt2_qf_nia_div_mod_abs_03.smt2

    // Division-by-zero congruence on div & mod
    // Moved to tests/regress/mcsat/smt2_qf_nia_div_mod_abs_04.smt2

    // Large constant-modulus congruence (linear_sea.ch pattern)
    // Moved to tests/regress/mcsat/smt2_qf_nia_div_mod_abs_05.smt2

    std::cout << "[PASS] test_smt2_qf_nia_div_mod_abs\n";
    ++g_passed;
}

static void test_smt2_qf_nira_mixed() {
    // to_int floor semantics on negative non-integer
    // Moved to tests/regress/mcsat/smt2_qf_nira_mixed_01.smt2

    // is_int with irrational square root -> UNSAT
    // Moved to tests/regress/mcsat/smt2_qf_nira_mixed_02.smt2

    // Mixed to_real & is_int SAT with model verification
    // Moved to tests/regress/mcsat/smt2_qf_nira_mixed_03.smt2

    std::cout << "[PASS] test_smt2_qf_nira_mixed\n";
    ++g_passed;
}

static void test_smt2_ite_and_deep_let() {
    // Nested arith ITE inside nonlinear polynomial + preprocessor interaction
    // Moved to tests/regress/mcsat/smt2_ite_and_deep_let_01.smt2

    // Moved to tests/regress/mcsat/smt2_ite_and_deep_let_02.smt2

    // define-fun + distinct + chainable inequalities + xor + =>
    // Moved to tests/regress/mcsat/smt2_ite_and_deep_let_03.smt2

    // Deeply nested let chain (3000 levels) - regression test against stack overflow
    {
        std::ostringstream ss;
        ss << "(set-logic QF_NRA)\n(declare-const x Real)\n(assert ";
        ss << "(let ((e0 (* x x)))\n";
        for (int i = 1; i <= 3000; ++i) {
            ss << "(let ((e" << i << " (or (= e0 2.0) (> x 0.0))))\n";
        }
        ss << "e3000";
        for (int i = 0; i <= 3000; ++i) ss << ")";
        ss << ")\n(check-sat)\n";
        CHECK(trim(run_smt2(ss.str(), {{":model-check-mode", "true"}})) == "sat");
    }

    std::cout << "[PASS] test_smt2_ite_and_deep_let\n";
    ++g_passed;
}

static void test_smt2_incremental_and_assumptions() {
    // Moved to tests/regress/mcsat/smt2_incremental_and_assumptions_01.smt2

    // check-sat-assuming + get-unsat-assumptions
    const std::string assumps = R"(
        (set-logic QF_NRA)
        (set-option :produce-unsat-assumptions true)
        (declare-const x Real) (declare-const y Real)
        (declare-const a Bool) (declare-const b Bool) (declare-const c Bool)
        (assert (= (+ (* x x) (* y y)) 1.0))
        (assert (=> a (> x 2.0)))
        (assert (=> b (> y 0.0)))
        (assert (=> c (< x 5.0)))
        (check-sat-assuming (a b c))
        (get-unsat-assumptions)
        (check-sat-assuming (b c))
    )";
    std::string out = run_smt2(assumps, {{":model-check-mode", "true"}});
    CHECK(out.find("unsat\n") == 0);
    CHECK(out.find("(a)") != std::string::npos);
    CHECK(out.rfind("sat") != std::string::npos);

    // reset-assertions
    // Moved to tests/regress/mcsat/smt2_incremental_and_assumptions_02.smt2

    std::cout << "[PASS] test_smt2_incremental_and_assumptions\n";
    ++g_passed;
}

static void test_smt2_options_and_edge_cases() {
    // :mcsat=on forces MCSAT on QF_LRA / QF_LIA
    // Moved to tests/regress/mcsat/smt2_options_and_edge_cases_01.smt2

    // Moved to tests/regress/mcsat/smt2_options_and_edge_cases_02.smt2

    // :mcsat=off falls back to CDCL(T) nonlinear solver
    // Moved to tests/regress/mcsat/smt2_options_and_edge_cases_03.smt2

    // :mcsat-na-mgcd and :mcsat-na-nlsat options
    // Moved to tests/regress/mcsat/smt2_options_and_edge_cases_04.smt2

    // Edge cases: empty assertions, true, false, unconstrained variables in get-model, ALL logic
    CHECK(trim(run_smt2("(set-logic QF_NRA)(check-sat)")) == "sat");
    CHECK(trim(run_smt2("(set-logic QF_NRA)(assert true)(check-sat)")) == "sat");
    CHECK(trim(run_smt2("(set-logic QF_NRA)(assert false)(check-sat)")) == "unsat");

    std::string unconst = run_smt2(R"(
        (set-logic QF_NRA)
        (set-option :produce-models true)
        (declare-const x Real)
        (declare-const b Bool)
        (check-sat)
        (get-model)
    )", {{":model-check-mode", "true"}});
    CHECK(unconst.find("sat\n") == 0);
    CHECK(unconst.find("define-fun x") != std::string::npos);
    CHECK(unconst.find("define-fun b") != std::string::npos);

    // ALL logic with nonlinear arithmetic routes to MCSAT in auto mode
    // Moved to tests/regress/mcsat/smt2_options_and_edge_cases_05.smt2

    std::cout << "[PASS] test_smt2_options_and_edge_cases\n";
    ++g_passed;
}

static void test_mcsat_review_regressions() {
    // 1. Preprocessor cyclic BOOL_EQ referencing ARITH_ITE (must be UNSAT, no stack overflow)
    // Moved to tests/regress/mcsat/mcsat_review_regressions_01.smt2

    // Moved to tests/regress/mcsat/mcsat_review_regressions_02.smt2

    // Two-step mutual cycle through nested ARITH_ITE
    // Moved to tests/regress/mcsat/mcsat_review_regressions_03.smt2

    // 2. Preprocessor model reconstruction for eliminated BOOL_VAR referencing ARITH_ITE
    {
        std::string out = run_smt2(R"(
            (set-logic QF_NIA)
            (set-option :produce-models true)
            (declare-const b Bool)
            (declare-const c Bool)
            (assert (= b (= 0 (ite c 1 2))))
            (check-sat)
            (get-value (b))
        )", {{":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("(b false)") != std::string::npos);
    }

    // 3. ALL logic get-model with unused non-arith/bool declared constants
    {
        std::string out = run_smt2(R"(
            (set-logic ALL)
            (set-option :produce-models true)
            (declare-const x Real)
            (declare-const bv (_ BitVec 4))
            (declare-sort U 0)
            (declare-const u U)
            (assert (= (* x x) 2.0))
            (assert (> x 0.0))
            (check-sat)
            (get-model)
        )", {{":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("(root-obj (+ (* x x) (- 2.0)) 2)") != std::string::npos);
        CHECK(out.find("define-fun bv") != std::string::npos);
        CHECK(out.find("define-fun u") != std::string::npos);
    }

    // 4. Unsynced push followed by pop preserves synced lower scopes
    // Moved to tests/regress/mcsat/mcsat_review_regressions_04.smt2

    // 5. check_all_sat on QF_NRA with irrational roots
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_ERROR);
        OptionMap opts(log, false);
        opts.set(":produce-models", true);
        HelixSolver solver(opts);
        solver.set_logic("QF_NRA");
        auto* x = solver.theory().term(solver.theory().declare_fun("x", {}, solver.theory().real_sort()));
        auto* y = solver.theory().term(solver.theory().declare_fun("y", {}, solver.theory().real_sort()));
        Sort* r2[2] = {solver.theory().real_sort(), solver.theory().real_sort()};
        auto* mul = solver.theory().get_function("*", r2);
        auto* gt = solver.theory().get_function(">", r2);
        auto* zero = solver.theory().constant(Rational::zero(), solver.theory().real_sort());
        auto* two = solver.theory().constant(Rational::value_of(2), solver.theory().real_sort());
        solver.assert_term(solver.theory().mk_eq(solver.theory().term(mul, x, x), two));
        solver.assert_term(solver.theory().mk_eq(solver.theory().term(mul, y, y), two));
        std::vector<Term*> preds = {
            solver.theory().term(gt, x, zero),
            solver.theory().term(gt, y, zero),
        };
        auto models = solver.check_all_sat(preds);
        CHECK(models.size() == 4);
    }

    // 6. Iterative McsatTermTable::substitute on deep Boolean chain (no stack overflow)
    {
        McsatTermTable tt;
        TermId v0 = tt.mk_bool_var("v0");
        TermId cur = v0;
        for (int i = 1; i <= 3000; ++i) {
            TermId vi = tt.mk_bool_var("v" + std::to_string(i));
            cur = tt.mk_bool_eq(cur, vi);
        }
        TermId sub = tt.substitute(cur, v0, kTrueTerm);
        CHECK(sub != kNullTerm);
    }

    std::cout << "[PASS] test_mcsat_review_regressions\n";
    ++g_passed;
}

static void test_bool_explain_evaluation_and_conflict() {
    struct LocalPluginContext final : public PluginContext {
        McsatTermTable& terms_ref;
        VariableDB& var_db_ref;
        const Trail& trail_ref;
        McsatOptions opts;
        const Evaluator* eval_ptr = nullptr;

        LocalPluginContext(McsatTermTable& t, VariableDB& vdb, const Trail& tr,
                           const Evaluator* ev = nullptr)
            : terms_ref(t), var_db_ref(vdb), trail_ref(tr), eval_ptr(ev) {}

        uint32_t plugin_id() const noexcept override { return 0; }
        McsatTermTable& terms() noexcept override { return terms_ref; }
        const McsatTermTable& terms() const noexcept override { return terms_ref; }
        VariableDB& var_db() noexcept override { return var_db_ref; }
        const VariableDB& var_db() const noexcept override { return var_db_ref; }
        const Trail& trail() const noexcept override { return trail_ref; }
        const McsatOptions& options() const noexcept override { return opts; }
        const Evaluator* evaluator() const noexcept override { return eval_ptr; }

        void bump_variable(VariableId, uint32_t) override {}
        void request_top_decision(VariableId) override {}
        void hint_next_decision(VariableId) override {}
        void hint_value(VariableId, const McsatValue&) override {}
        void request_restart() override {}
        void request_gc() override {}
    };

    struct LocalEvaluator final : public Evaluator {
        const BoolPlugin& bp;
        const NaPlugin* np = nullptr;
        const McsatTermTable& tt;

        LocalEvaluator(const BoolPlugin& b, const McsatTermTable& t, const NaPlugin* n = nullptr)
            : bp(b), np(n), tt(t) {}

        bool evaluates(TermId t, const McsatValue& expected,
                       std::vector<VariableId>& out_vars) const override {
            const mcsat::TermKind k = tt.kind(unsigned_term(t));
            if ((k == mcsat::TermKind::POLY_EQ0 || k == mcsat::TermKind::POLY_GE0 ||
                 k == mcsat::TermKind::ROOT_ATOM) && np) {
                return np->explain_evaluation(t, expected, out_vars);
            }
            return bp.explain_evaluation(t, expected, out_vars);
        }
    };

    auto sorted_vars = [](std::vector<VariableId> vs) {
        std::sort(vs.begin(), vs.end());
        return vs;
    };

    // 1. Direct BoolPlugin::explain_evaluation across all Boolean TermKinds, polarities & nesting.
    {
        McsatTermTable tt;
        VariableDB vdb(tt);
        Trail trail(vdb);
        vdb.set_new_var_listener([&](VariableId v) { trail.on_new_variable(v); });

        BoolPlugin bp;
        LocalPluginContext ctx(tt, vdb, trail);
        bp.construct(&ctx);

        TermId a = tt.mk_bool_var("a");
        TermId b = tt.mk_bool_var("b");
        TermId c = tt.mk_bool_var("c");
        TermId d = tt.mk_bool_var("d");
        TermId u = tt.mk_bool_var("u"); // intentionally unassigned

        VariableId va = vdb.get_or_create_var(a);
        VariableId vb = vdb.get_or_create_var(b);
        VariableId vc = vdb.get_or_create_var(c);
        VariableId vd = vdb.get_or_create_var(d);
        (void)vdb.get_or_create_var(u);

        // Level 1: a = false (decision), b = true (prop)
        trail.add_decision(va, McsatValue::from_bool(false), 0);
        trail.add_propagation(vb, McsatValue::from_bool(true), 0, 1);
        // Level 2: c = true (decision), d = false (prop)
        trail.add_decision(vc, McsatValue::from_bool(true), 0);
        trail.add_propagation(vd, McsatValue::from_bool(false), 0, 2);

        std::vector<VariableId> out;

        // BOOL_CONST: true / false (0 frontier variables)
        CHECK(bp.explain_evaluation(kTrueTerm, McsatValue::from_bool(true), out) && out.empty());
        CHECK(!bp.explain_evaluation(kTrueTerm, McsatValue::from_bool(false), out) && out.empty());
        CHECK(bp.explain_evaluation(kFalseTerm, McsatValue::from_bool(false), out) && out.empty());
        CHECK(!bp.explain_evaluation(kFalseTerm, McsatValue::from_bool(true), out) && out.empty());

        // Direct trail variables (positive, negated, unassigned, no pollution on failure)
        out = {99};
        CHECK(!bp.explain_evaluation(kNullTerm, McsatValue::from_bool(true), out) && out.size() == 1 && out[0] == 99);
        CHECK(!bp.explain_evaluation(a, McsatValue::none(), out) && out.size() == 1 && out[0] == 99);
        CHECK(!bp.explain_evaluation(a, McsatValue::from_int(0), out) && out.size() == 1 && out[0] == 99);
        TermId arith_x = tt.mk_arith_var("ax", false);
        CHECK(!bp.explain_evaluation(arith_x, McsatValue::from_bool(true), out) && out.size() == 1 && out[0] == 99);
        CHECK(!bp.explain_evaluation(u, McsatValue::from_bool(true), out) && out.size() == 1 && out[0] == 99);
        CHECK(!bp.explain_evaluation(u, McsatValue::from_bool(false), out) && out.size() == 1 && out[0] == 99);
        out.clear();
        CHECK(bp.explain_evaluation(a, McsatValue::from_bool(false), out) && out == std::vector<VariableId>{va});
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(a), McsatValue::from_bool(true), out) &&
              out == std::vector<VariableId>{va});
        out.clear();
        CHECK(!bp.explain_evaluation(a, McsatValue::from_bool(true), out) && out.empty());

        // Assigned intermediate compound subterm stops frontier expansion at its trail variable.
        TermId u2 = tt.mk_bool_var("u2");
        TermId assigned_sub = tt.mk_or(u, u2);
        VariableId vsub = vdb.get_or_create_var(assigned_sub);
        trail.add_propagation(vsub, McsatValue::from_bool(true), 0, 1);
        TermId parent_eq = tt.mk_bool_eq(assigned_sub, b); // T == T via {vsub, vb} even though u, u2 unassigned
        out.clear();
        CHECK(bp.explain_evaluation(parent_eq, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({vsub, vb}));

        // Root evaluation conflict: root assigned TRUE on trail while children evaluate to FALSE.
        TermId conflict_or = tt.mk_or(a, d); // a=F, d=F -> evaluates to F
        VariableId vcor = vdb.get_or_create_var(conflict_or);
        trail.add_propagation(vcor, McsatValue::from_bool(true), 0, 2);
        out.clear();
        CHECK(bp.explain_evaluation(conflict_or, McsatValue::from_bool(true), out));
        CHECK(out == std::vector<VariableId>{vcor});
        out.clear();
        CHECK(bp.explain_evaluation(conflict_or, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vd}));

        // Unregistered OR: picks lowest-level true child (vb @ L1 over vc @ L2)
        TermId or_true = tt.mk_or({a, c, b, u});
        CHECK(vdb.find_var(unsigned_term(or_true)) == kNullVar);
        out.clear();
        CHECK(bp.explain_evaluation(or_true, McsatValue::from_bool(true), out));
        CHECK(out == std::vector<VariableId>{vb});
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(or_true), McsatValue::from_bool(false), out));
        CHECK(out == std::vector<VariableId>{vb});
        out.clear();
        CHECK(!bp.explain_evaluation(or_true, McsatValue::from_bool(false), out) && out.empty());

        // Unregistered OR evaluating to false (all children false, including negated child ~c)
        TermId or_false = tt.mk_or({a, negate_term(c), d});
        out.clear();
        CHECK(bp.explain_evaluation(or_false, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vc, vd}));
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(or_false), McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vc, vd}));

        // Unregistered OR with unassigned child and no true child -> false (undetermined)
        TermId or_und = tt.mk_or({a, u});
        out.clear();
        CHECK(!bp.explain_evaluation(or_und, McsatValue::from_bool(true), out) && out.empty());
        CHECK(!bp.explain_evaluation(or_und, McsatValue::from_bool(false), out) && out.empty());

        // Unregistered OR true via negated child ~d despite unassigned sibling
        TermId or_neg_true = tt.mk_or({u, negate_term(d)});
        out.clear();
        CHECK(bp.explain_evaluation(or_neg_true, McsatValue::from_bool(true), out));
        CHECK(out == std::vector<VariableId>{vd});

        // Unregistered BOOL_EQ (positive, negated, signed children, undetermined)
        TermId eq_tt = tt.mk_bool_eq(a, d); // F == F -> T
        out.clear();
        CHECK(bp.explain_evaluation(eq_tt, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vd}));
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(eq_tt), McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vd}));
        TermId eq_tf = tt.mk_bool_eq(a, negate_term(d)); // F == T -> F
        out.clear();
        CHECK(bp.explain_evaluation(eq_tf, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vd}));
        TermId eq_und = tt.mk_bool_eq(a, u);
        out.clear();
        CHECK(!bp.explain_evaluation(eq_und, McsatValue::from_bool(true), out) && out.empty());
        CHECK(!bp.explain_evaluation(eq_und, McsatValue::from_bool(false), out) && out.empty());

        // Unregistered BOOL_ITE: then-branch, else-branch, consensus with unassigned cond,
        // consensus beating higher-level cond, negated ITE, undetermined
        TermId ite_then = tt.mk_bool_ite(b, a, u); // b=T -> a=F
        out.clear();
        CHECK(bp.explain_evaluation(ite_then, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({vb, va}));
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(ite_then), McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({vb, va}));

        TermId ite_else = tt.mk_bool_ite(a, u, negate_term(d)); // a=F -> ~d=T
        out.clear();
        CHECK(bp.explain_evaluation(ite_else, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vd}));

        TermId ite_cons_u = tt.mk_bool_ite(u, a, d); // u=?, a=F, d=F -> consensus F
        out.clear();
        CHECK(bp.explain_evaluation(ite_cons_u, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vd}));
        out.clear();
        CHECK(!bp.explain_evaluation(ite_cons_u, McsatValue::from_bool(true), out) && out.empty());

        TermId ite_cons_cheap = tt.mk_bool_ite(c, negate_term(a), b); // c=T@L2, ~a=T@L1, b=T@L1 -> consensus L1
        out.clear();
        CHECK(bp.explain_evaluation(ite_cons_cheap, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vb}));

        TermId ite_und = tt.mk_bool_ite(u, a, b); // u=?, a=F, b=T -> undetermined
        out.clear();
        CHECK(!bp.explain_evaluation(ite_und, McsatValue::from_bool(true), out) && out.empty());
        CHECK(!bp.explain_evaluation(ite_und, McsatValue::from_bool(false), out) && out.empty());

        // XOR chains (3-ary & 4-ary with negated children)
        TermId xor3 = tt.mk_xor({b, negate_term(a), c}); // T ^ T ^ T = T
        out.clear();
        CHECK(bp.explain_evaluation(xor3, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vb, vc}));
        out.clear();
        CHECK(!bp.explain_evaluation(xor3, McsatValue::from_bool(false), out) && out.empty());

        TermId xor4 = tt.mk_xor({b, a, c, d}); // T ^ F ^ T ^ F = F
        out.clear();
        CHECK(bp.explain_evaluation(xor4, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vb, vc, vd}));
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(xor4), McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vb, vc, vd}));

        // Nested multi-level compound DAG with shared subterms & negated children
        TermId shared = tt.mk_or({a, negate_term(d)}); // F \/ T = T via ~d
        TermId cond = tt.mk_bool_eq(shared, b);        // T == T -> T via {vd, vb}
        TermId nested = tt.mk_bool_ite(cond, tt.mk_and({b, negate_term(a)}), or_und); // T -> (T /\ T) = T
        out.clear();
        CHECK(bp.explain_evaluation(nested, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vb, vd}));
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(nested), McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({va, vb, vd}));

        // Deep unregistered Boolean chain (3000 levels): iterative evaluation, no stack overflow
        TermId deep = a;
        for (int i = 0; i < 3000; ++i) {
            TermId vi = tt.mk_bool_var("deep_" + std::to_string(i));
            VariableId vvi = vdb.get_or_create_var(vi);
            trail.add_propagation(vvi, McsatValue::from_bool(false), 0, 2);
            deep = (i % 3 == 0) ? tt.mk_or(deep, vi)
                 : (i % 3 == 1) ? tt.mk_bool_eq(deep, negate_term(vi))
                                : tt.mk_bool_ite(negate_term(vi), deep, b);
        }
        // Check that deep evaluates deterministically to either true or false without crashing.
        out.clear();
        bool ev_t = bp.explain_evaluation(deep, McsatValue::from_bool(true), out);
        std::vector<VariableId> out_f;
        bool ev_f = bp.explain_evaluation(deep, McsatValue::from_bool(false), out_f);
        CHECK(ev_t != ev_f);
        CHECK(ev_t ? !out.empty() : !out_f.empty());
    }

    // 2. End-to-end Conflict::resolve_propagation & Conflict::remove_decision_var producing
    //    unregistered compound OR / BOOL_ITE / nested BOOL_EQ via McsatTermTable::substitute
    //    with check_false = true (must not hit assert(!check_false_ || ok)).
    {
        McsatTermTable tt;
        VariableDB vdb(tt);
        Trail trail(vdb);
        vdb.set_new_var_listener([&](VariableId v) { trail.on_new_variable(v); });

        BoolPlugin bp;
        LocalPluginContext ctx(tt, vdb, trail);
        bp.construct(&ctx);
        LocalEvaluator eval(bp, tt);

        TermId a = tt.mk_bool_var("a");
        TermId b = tt.mk_bool_var("b");
        TermId c = tt.mk_bool_var("c");
        TermId p = tt.mk_bool_var("p");
        TermId q = tt.mk_bool_var("q");

        VariableId va = vdb.get_or_create_var(a);
        VariableId vb = vdb.get_or_create_var(b);
        VariableId vc = vdb.get_or_create_var(c);
        VariableId vp = vdb.get_or_create_var(p);
        VariableId vq = vdb.get_or_create_var(q);

        // Level 1: a = false, b = false, c = true
        trail.add_decision(va, McsatValue::from_bool(false), 0);
        trail.add_propagation(vb, McsatValue::from_bool(false), 0, 1);
        trail.add_propagation(vc, McsatValue::from_bool(true), 0, 1);
        // Level 2: q = true (decision), p = false (propagation)
        trail.add_decision(vq, McsatValue::from_bool(true), 0);
        trail.add_propagation(vp, McsatValue::from_bool(false), 0, 2);

        // Disjunct 1: d_or = (p \/ a \/ b) -- evaluates to FALSE via p=F, a=F, b=F
        // Disjunct 2: d_ite = ite(q, p \/ a, c) -- evaluates to FALSE via q=T, p=F, a=F
        // Notice neither d_or nor d_ite is registered in var_db!
        TermId d_or = tt.mk_or({p, a, b});
        TermId d_ite = tt.mk_bool_ite(q, tt.mk_or(p, a), c);

        // Conflict takes TRUE literals whose negation are the FALSE disjuncts.
        Conflict conflict({negate_term(d_or), negate_term(d_ite)}, true, eval, vdb, trail, tt);
        CHECK(conflict.level() == 2);
        CHECK(conflict.contains_top_var(vp));

        // Resolve propagation vp -> substitution kFalseTerm with reason {q}.
        // Substituting p := false yields unregistered compound disjuncts:
        //   d_or[p := false] = (a \/ b) (FALSE at L1)
        //   d_ite[p := false] = ite(q, a, c) (FALSE at L2 via q=T, a=F)
        conflict.resolve_propagation(vp, kFalseTerm, {q});
        CHECK(conflict.level() == 2);
        CHECK(conflict.top_level_vars_count() == 1);
        CHECK(conflict.get_single_top_level_var() == vq);

        // Remove decision var vq (substitutes q := true into ite(q, a, c) -> a, FALSE at L1).
        conflict.remove_decision_var(vq);
        trail.pop_decision();
        conflict.recompute_level_info();
        CHECK(conflict.level() == 1);
        CHECK(!conflict.disjuncts().empty());
    }

    // 2b. Frontier-aware substitution in Conflict::resolve_propagation & remove_decision_var:
    //     `sub = (a == b)` is assigned FALSE at L1 while `b` is unassigned; `a` is TRUE at L2.
    //     Unregistered disjunct `ite(a, sub, c)` must NOT substitute `a` inside assigned frontier `sub`.
    {
        McsatTermTable tt;
        VariableDB vdb(tt);
        Trail trail(vdb);
        vdb.set_new_var_listener([&](VariableId v) { trail.on_new_variable(v); });

        BoolPlugin bp;
        LocalPluginContext ctx(tt, vdb, trail);
        bp.construct(&ctx);
        LocalEvaluator eval(bp, tt);

        TermId a = tt.mk_bool_var("a");
        TermId b = tt.mk_bool_var("b"); // intentionally unassigned (e.g. already popped)
        TermId c = tt.mk_bool_var("c");
        TermId q = tt.mk_bool_var("q");
        TermId sub = tt.mk_bool_eq(a, b);
        TermId d = tt.mk_bool_ite(a, sub, c); // unregistered

        VariableId va = vdb.get_or_create_var(a);
        (void)vdb.get_or_create_var(b);
        VariableId vc = vdb.get_or_create_var(c);
        VariableId vq = vdb.get_or_create_var(q);
        VariableId vsub = vdb.get_or_create_var(sub);

        // Level 1: sub = false, c = true
        trail.add_decision(vsub, McsatValue::from_bool(false), 0);
        trail.add_propagation(vc, McsatValue::from_bool(true), 0, 1);
        // Level 2: q = true (decision), a = true (propagation)
        trail.add_decision(vq, McsatValue::from_bool(true), 0);
        trail.add_propagation(va, McsatValue::from_bool(true), 0, 2);

        Conflict conflict({negate_term(d)}, true, eval, vdb, trail, tt);
        CHECK(conflict.level() == 2);
        CHECK(conflict.contains_top_var(va));

        conflict.resolve_propagation(va, kTrueTerm, {q});
        CHECK(conflict.level() == 2);
        CHECK(conflict.top_level_vars_count() == 1);
        CHECK(conflict.get_single_top_level_var() == vq);
        const auto& ds = conflict.disjuncts();
        CHECK(std::find(ds.begin(), ds.end(), sub) != ds.end());
        CHECK(std::find(ds.begin(), ds.end(), negate_term(q)) != ds.end());

        // Same pattern under remove_decision_var (decision var `a` at L2).
        trail.pop_decision();
        trail.add_decision(va, McsatValue::from_bool(true), 0);
        Conflict c_dec({negate_term(d)}, true, eval, vdb, trail, tt);
        c_dec.remove_decision_var(va);
        trail.pop_decision();
        c_dec.recompute_level_info();
        CHECK(c_dec.level() == 1);
        CHECK(std::find(c_dec.disjuncts().begin(), c_dec.disjuncts().end(), sub) !=
              c_dec.disjuncts().end());
    }

    // 2c. McsatTermTable::substitute with ARITH_CONST inside nested Boolean DAGs.
    {
        McsatTermTable tt;
        TermId x = tt.mk_arith_var("x", false);
        TermId a = tt.mk_bool_var("a");
        TermId b = tt.mk_bool_var("b");
        TermId ge2 = tt.mk_rpoly_ge(RationalPoly::from_var(x), RationalPoly::from_bigint(BigInt(2)));
        TermId eq3 = tt.mk_rpoly_eq(RationalPoly::from_var(x), RationalPoly::from_bigint(BigInt(3)));
        TermId d_or = tt.mk_or(a, ge2);
        TermId d_ite = tt.mk_bool_ite(eq3, a, b);
        CHECK(tt.substitute(d_or, x, tt.mk_arith_const(Rational::value_of(1))) == a);
        CHECK(tt.substitute(d_or, x, tt.mk_arith_const(Rational::value_of(5))) == kTrueTerm);
        CHECK(tt.substitute(d_ite, x, tt.mk_arith_const(Rational::value_of(3))) == a);
        CHECK(tt.substitute(d_ite, x, tt.mk_arith_const(Rational::value_of(1))) == b);
    }

    // 3. Compound Boolean term containing unregistered arithmetic atoms & ROOT_ATOMs via NaPlugin.
    {
        struct NoopToken final : public TrailToken {
            bool used_flag = false;
            bool add(VariableId, const McsatValue&) override { used_flag = true; return true; }
            bool add_at_level(VariableId, const McsatValue&, uint32_t) override { used_flag = true; return true; }
            void conflict() override { used_flag = true; }
            void lemma(TermId) override {}
            void definition_lemma(TermId, TermId) override {}
            bool used() const noexcept override { return used_flag; }
        };

        McsatTermTable tt;
        VariableDB vdb(tt);
        Trail trail(vdb);
        vdb.set_new_var_listener([&](VariableId v) { trail.on_new_variable(v); });

        BoolPlugin bp;
        NaPlugin np;
        LocalEvaluator eval(bp, tt, &np);
        LocalPluginContext bctx(tt, vdb, trail, &eval);
        LocalPluginContext nctx(tt, vdb, trail, &eval);
        bp.construct(&bctx);
        np.construct(&nctx);

        TermId x = tt.mk_arith_var("x", false);
        TermId y = tt.mk_arith_var("y", false);
        TermId z = tt.mk_arith_var("z", false);
        TermId b = tt.mk_bool_var("b");
        TermId f = tt.mk_bool_var("f");
        TermId ge = tt.mk_rpoly_ge(RationalPoly::from_var(x), RationalPoly::from_bigint(BigInt(2))); // x >= 2
        TermId eq = tt.mk_rpoly_eq(RationalPoly::from_var(x), RationalPoly::from_bigint(BigInt(3))); // x == 3
        // Unregistered compound Bool term mixing Bool var and arithmetic atoms:
        TermId comp = tt.mk_bool_ite(ge, b, eq);

        VariableId vx = vdb.get_or_create_var(x);
        VariableId vy = vdb.get_or_create_var(y);
        VariableId vz = vdb.get_or_create_var(z);
        VariableId vb = vdb.get_or_create_var(b);
        VariableId vf = vdb.get_or_create_var(f);
        trail.add_decision(vx, McsatValue::from_int(3), 0); // x = 3 -> ge = T, eq = T
        trail.add_decision(vy, McsatValue::from_int(1), 0); // y = 1
        trail.add_decision(vz, McsatValue::from_int(0), 0); // z = 0
        trail.add_decision(vb, McsatValue::from_bool(false), 0); // b = F -> ite(T, F, T) = F
        trail.add_decision(vf, McsatValue::from_bool(false), 0);

        std::vector<VariableId> out;
        CHECK(!np.explain_evaluation(kNullTerm, McsatValue::from_bool(true), out) && out.empty());
        CHECK(bp.explain_evaluation(comp, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({vx, vb}));
        out.clear();
        CHECK(!bp.explain_evaluation(comp, McsatValue::from_bool(true), out) && out.empty());
        // Direct NaPlugin::explain_evaluation checks expected value accurately.
        CHECK(np.explain_evaluation(ge, McsatValue::from_bool(true), out) && out == std::vector<VariableId>{vx});
        out.clear();
        CHECK(!np.explain_evaluation(ge, McsatValue::from_bool(false), out) && out.empty());

        // Root arithmetic atom in evaluation conflict (assigned FALSE on trail while x=3 makes ge TRUE).
        VariableId vge = vdb.get_or_create_var(ge);
        trail.add_propagation(vge, McsatValue::from_bool(false), 0, trail.decision_level());
        out.clear();
        CHECK(bp.explain_evaluation(ge, McsatValue::from_bool(false), out) &&
              out == std::vector<VariableId>{vge});
        out.clear();
        CHECK(bp.explain_evaluation(ge, McsatValue::from_bool(true), out) &&
              out == std::vector<VariableId>{vx});

        // Unmapped ROOT_ATOM: y < root(1, y^2 - x) at x = 3, y = 1 => 1 < sqrt(3) => TRUE.
        CanonicalPoly y2_minus_x = CanonicalPoly::sub(
            CanonicalPoly::mul(CanonicalPoly::from_var(y), CanonicalPoly::from_var(y)),
            CanonicalPoly::from_var(x));
        TermId ra = tt.mk_root_atom(y, 1, y2_minus_x, SignCond::LT);
        out.clear();
        CHECK(np.explain_evaluation(ra, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({vx, vy}));
        out.clear();
        CHECK(!np.explain_evaluation(ra, McsatValue::from_bool(false), out) && out.empty());

        // Unregistered compound Boolean disjunct containing ROOT_ATOM.
        TermId or_ra = tt.mk_or(f, ra); // false \/ true = true via ra
        out.clear();
        CHECK(bp.explain_evaluation(or_ra, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({vx, vy}));
        out.clear();
        CHECK(bp.explain_evaluation(negate_term(or_ra), McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({vx, vy}));

        // No-real-root ROOT_ATOM: y < root(0, y^2 + x) at x = 3, y = 1 => 0 real roots => FALSE.
        CanonicalPoly y2_plus_x = CanonicalPoly::add(
            CanonicalPoly::mul(CanonicalPoly::from_var(y), CanonicalPoly::from_var(y)),
            CanonicalPoly::from_var(x));
        TermId ra_none = tt.mk_root_atom(y, 0, y2_plus_x, SignCond::LT);
        out.clear();
        CHECK(np.explain_evaluation(ra_none, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({vx, vy}));
        out.clear();
        CHECK(!np.explain_evaluation(ra_none, McsatValue::from_bool(true), out) && out.empty());

        // Non-zero constant reductum: z*y + x at z = 0, x = 3 => 3 (no real roots => FALSE).
        CanonicalPoly zy_plus_x = CanonicalPoly::add(
            CanonicalPoly::mul(CanonicalPoly::from_var(z), CanonicalPoly::from_var(y)),
            CanonicalPoly::from_var(x));
        TermId ra_const = tt.mk_root_atom(y, 0, zy_plus_x, SignCond::LT);
        out.clear();
        CHECK(np.explain_evaluation(ra_const, McsatValue::from_bool(false), out));
        CHECK(sorted_vars(out) == sorted_vars({vx, vy, vz}));

        // Identically vanished reductum: z*y at z = 0 => 0 identically => undetermined (no crash).
        CanonicalPoly zy = CanonicalPoly::mul(CanonicalPoly::from_var(z), CanonicalPoly::from_var(y));
        TermId ra_vanish = tt.mk_root_atom(y, 0, zy, SignCond::LT);
        out.clear();
        CHECK(!np.explain_evaluation(ra_vanish, McsatValue::from_bool(true), out) && out.empty());
        CHECK(!np.explain_evaluation(ra_vanish, McsatValue::from_bool(false), out) && out.empty());

        // Reversed lp_var_order_: y assigned & processed BEFORE x (so lp top var is x != y).
        McsatTermTable tt2;
        VariableDB vdb2(tt2);
        Trail trail2(vdb2);
        vdb2.set_new_var_listener([&](VariableId v) { trail2.on_new_variable(v); });
        NaPlugin np2;
        LocalPluginContext nctx2(tt2, vdb2, trail2);
        np2.construct(&nctx2);
        NoopToken tok;

        TermId rx = tt2.mk_arith_var("rx", false);
        TermId ry = tt2.mk_arith_var("ry", false);
        CanonicalPoly ry2_minus_rx = CanonicalPoly::sub(
            CanonicalPoly::mul(CanonicalPoly::from_var(ry), CanonicalPoly::from_var(ry)),
            CanonicalPoly::from_var(rx));
        TermId rra = tt2.mk_root_atom(ry, 1, ry2_minus_rx, SignCond::LT);
        VariableId vry = vdb2.get_or_create_var(ry);
        VariableId vrx = vdb2.get_or_create_var(rx);
        np2.new_term_notify(ry, tok);
        np2.new_term_notify(rx, tok);
        np2.new_term_notify(rra, tok);
        // Push ry FIRST, then rx SECOND so lp_var_order_ has ry < rx (top var of rra is rx != ry!).
        trail2.add_decision(vry, McsatValue::from_int(1), 0);
        np2.propagate(tok);
        trail2.add_decision(vrx, McsatValue::from_int(2), 0);
        np2.propagate(tok);
        out.clear();
        CHECK(np2.explain_evaluation(rra, McsatValue::from_bool(true), out));
        CHECK(sorted_vars(out) == sorted_vars({vrx, vry}));
        out.clear();
        CHECK(!np2.explain_evaluation(rra, McsatValue::from_bool(false), out) && out.empty());
    }

    // 4. Multiple independent McsatSolver instances (reset + concurrent threads, no shared recache state).
    {
        McsatSolver s1;
        auto run_circle = [](McsatSolver& s) {
            auto& t = s.terms();
            TermId x = t.mk_arith_var("x", false);
            TermId y = t.mk_arith_var("y", false);
            RationalPoly xp = RationalPoly::from_var(x);
            RationalPoly yp = RationalPoly::from_var(y);
            RationalPoly sum_sq = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
            s.assert_formulas({
                t.mk_rpoly_lt(sum_sq, RationalPoly::from_bigint(BigInt(1))),
                t.mk_rpoly_gt(RationalPoly::add(xp, yp), RationalPoly::from_bigint(BigInt(2))),
            });
            return s.solve();
        };
        CHECK(run_circle(s1) == McsatStatus::UNSAT);
        s1.reset();
        CHECK(run_circle(s1) == McsatStatus::UNSAT);

        std::vector<std::thread> threads;
        std::vector<int> ok(4, 0);
        for (int tid = 0; tid < 4; ++tid) {
            threads.emplace_back([tid, &ok]() {
                McsatSolver s;
                auto& t = s.terms();
                TermId x = t.mk_arith_var("x", true);
                TermId y = t.mk_arith_var("y", true);
                RationalPoly xp = RationalPoly::from_var(x);
                RationalPoly yp = RationalPoly::from_var(y);
                int target = 10 + tid;
                s.assert_formulas({
                    t.mk_rpoly_eq(RationalPoly::mul(xp, yp), RationalPoly::from_bigint(BigInt(target))),
                    t.mk_rpoly_gt(xp, RationalPoly::from_bigint(BigInt(1))),
                    t.mk_rpoly_gt(yp, RationalPoly::from_bigint(BigInt(1))),
                });
                McsatStatus st = s.solve();
                // 10=2*5 (SAT), 11 prime (UNSAT), 12=3*4 (SAT), 13 prime (UNSAT)
                bool expect_sat = (target == 10 || target == 12);
                if (expect_sat) {
                    McsatValue xv, yv;
                    if (st == McsatStatus::SAT && s.get_value(x, xv) && s.get_value(y, yv) &&
                        xv.is_integer() && yv.is_integer() &&
                        xv.to_bigint() * yv.to_bigint() == BigInt(target)) {
                        ok[static_cast<size_t>(tid)] = 1;
                    }
                } else {
                    if (st == McsatStatus::UNSAT) ok[static_cast<size_t>(tid)] = 1;
                }
            });
        }
        for (auto& th : threads) th.join();
        for (int v : ok) CHECK(v == 1);
    }

    // Regression: NaPlugin::learn() Pass 0 must not invoke LibPoly's
    // lp_polynomial_constraint_get_feasible_set on an already-assigned univariate
    // variable (LibPoly clears lp_assignment_[top] when isolating >= 2 roots).
    {
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_01.smt2

        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_02.smt2
    }

    // Improvements regression tests:
    // 1. Algebraic model-check polynomial evaluation (must not blow up in lp_value_add)
    {
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_03.smt2
    }

    // 2. Direct constant-divisor div elimination (including negative dividend & negative divisor)
    {
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_04.smt2

        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_05.smt2
    }

    // 3. Symbolic variable-divisor mod reduction (sound for both b != 0 and b == 0)
    {
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_06.smt2

        // When x2 = 0, (mod (+ (* x2 x1) 1) x2) = (mod 1 0), which is uninterpreted and CAN != 1!
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_07.smt2
    }

    // 4. Nested constant-modulus congruence collapse & small-modulus constant-residue detection
    {
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_08.smt2

        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_09.smt2
    }

    // 5. Nonzero factor cancellation + sparse linear-in-v nonlinear-RHS elimination
    {
        // Moved to tests/regress/mcsat/bool_explain_evaluation_and_conflict_10.smt2
    }

    std::cout << "[PASS] test_bool_explain_evaluation_and_conflict\n";
    ++g_passed;
}

static void test_mcsat_eq_uf_basic() {
    // 1. Pure QF_UF (:mcsat=on): congruence chain, diamond, multi-arg, predicates, negated Bool args
    // Moved to tests/regress/mcsat/mcsat_eq_uf_basic_01.smt2

    // Moved to tests/regress/mcsat/mcsat_eq_uf_basic_02.smt2

    // Moved to tests/regress/mcsat/mcsat_eq_uf_basic_03.smt2

    // Negated Bool argument inside UF
    // Moved to tests/regress/mcsat/mcsat_eq_uf_basic_04.smt2

    // SAT QF_UF with get-model, get-value, TERM_ITE, distinct, and --check-models
    {
        std::string out = run_smt2(R"(
            (set-logic QF_UF)
            (set-option :produce-models true)
            (declare-sort U 0)
            (declare-fun f (U) U)
            (declare-fun P (U) Bool)
            (declare-const a U) (declare-const b U) (declare-const c U)
            (declare-const flag Bool)
            (assert (distinct a b c))
            (assert (= (f a) b))
            (assert (= (f b) c))
            (assert (= (ite flag a b) (f a)))
            (assert (P (f a)))
            (assert (not (P a)))
            (check-sat)
            (get-model)
        )", {{":mcsat", "on"}, {":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("define-fun f") != std::string::npos);
        CHECK(out.find("define-fun P") != std::string::npos);
    }

    std::cout << "[PASS] test_mcsat_eq_uf_basic\n";
    ++g_passed;
}

static void test_mcsat_uf_nl_arith() {
    // 1. QF_UFNRA: algebraic root equality forces UF congruence!
    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_01.smt2

    // 2. QF_UFNRA SAT with algebraic real args and algebraic real UF return + --check-models
    {
        std::string out = run_smt2(R"(
            (set-logic QF_UFNRA)
            (set-option :produce-models true)
            (declare-fun f (Real) Real)
            (declare-const x Real)
            (assert (= (* x x) 2.0)) (assert (> x 0.0))
            (assert (= (* (f x) (f x)) 3.0)) (assert (> (f x) 0.0))
            (check-sat)
            (get-model)
        )", {{":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("define-fun f") != std::string::npos);
    }

    // 3. Compound polynomial argument purification in UF
    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_02.smt2

    // 4. QF_UFNIA UNSAT & SAT with nonlinear arithmetic + UF
    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_03.smt2

    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_04.smt2

    // 5. QF_UFNIRA mixed Int/Real: non-integer Real equated to Int must be UNSAT!
    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_05.smt2

    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_06.smt2

    // 6. ROOT_ATOM + UF arithmetic propagation interaction
    // Moved to tests/regress/mcsat/mcsat_uf_nl_arith_07.smt2

    std::cout << "[PASS] test_mcsat_uf_nl_arith\n";
    ++g_passed;
}

static void test_mcsat_weq_arrays() {
    // 1. ROW1 & ROW2 & multi-step weak-eq chain (QF_AX, :mcsat=on)
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_01.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_02.smt2

    // 2. Extensionality (EXT): store-select identity, commuting stores, double-write
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_03.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_04.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_05.smt2

    // 3. Extensionality SAT: distinguishable arrays with --check-models & get-model
    {
        std::string out = run_smt2(R"(
            (set-logic QF_ALIA)
            (set-option :produce-models true)
            (declare-const a (Array Int Int))
            (declare-const b (Array Int Int))
            (declare-const i Int) (declare-const v Int)
            (assert (not (= a (store a i v))))
            (assert (not (= a b)))
            (assert (= (select (store a i v) i) 42))
            (check-sat)
            (get-model)
        )", {{":mcsat", "on"}, {":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("define-fun a") != std::string::npos);
        CHECK(out.find("define-fun b") != std::string::npos);
    }

    // 4. CONST_ARRAY: ROW_CONST, EXT_CONST, infinite index impossibility
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_06.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_07.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_08.smt2

    // 5. Finite Bool-indexed arrays (EXT_BOOL): 5 distinct (Array Bool Bool) is UNSAT, 4 is SAT!
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_09.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_10.smt2

    // 6. Bool-codomain pigeonhole: 3 distinct arrays differing at a single index over Bool -> UNSAT!
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_11.smt2

    // 7. Nested arrays (Array Int (Array Int Int))
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_12.smt2

    // Moved to tests/regress/mcsat/mcsat_weq_arrays_13.smt2

    // 8. Combined QF_AUFNRA & QF_AUFNIA (NL arith + UF + Arrays)
    // Moved to tests/regress/mcsat/mcsat_weq_arrays_14.smt2

    {
        std::string out = run_smt2(R"(
            (set-logic QF_AUFNIA)
            (set-option :produce-models true)
            (declare-fun f (Int) Int)
            (declare-const a (Array Int Int))
            (declare-const x Int) (declare-const y Int)
            (assert (= (* x y) 12))
            (assert (> x 1)) (assert (> y 1))
            (assert (= (select (store a x (f y)) x) 99))
            (assert (= (f x) (+ x y)))
            (assert (not (= (select a x) 99)))
            (check-sat)
            (get-model)
        )", {{":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("define-fun f") != std::string::npos);
        CHECK(out.find("define-fun a") != std::string::npos);
    }

    std::cout << "[PASS] test_mcsat_weq_arrays\n";
    ++g_passed;
}

static void test_mcsat_uf_weq_incremental() {
    // 1. Push/pop with UF, Arrays, and ROW1 inside popped scope
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_01.smt2

    // 2. Incremental variable elimination in batch 1, then UF references that variable in batch 2!
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_02.smt2

    // 3. check-sat-assuming + get-unsat-assumptions on QF_UFNRA
    {
        std::string out = run_smt2(R"(
            (set-logic QF_UFNRA)
            (set-option :produce-unsat-assumptions true)
            (declare-fun f (Real) Real)
            (declare-const x Real) (declare-const y Real)
            (declare-const p1 Bool) (declare-const p2 Bool) (declare-const p3 Bool)
            (assert (=> p1 (and (= (* x x) 2.0) (> x 0.0))))
            (assert (=> p2 (and (= (* y y) 2.0) (> y 0.0))))
            (assert (=> p3 (not (= (f x) (f y)))))
            (check-sat-assuming (p1 p2 p3))
            (get-unsat-assumptions)
            (check-sat-assuming (p1 p2))
        )", {{":model-check-mode", "true"}});
        CHECK(out.find("unsat\n") == 0);
        CHECK(out.find("p1") != std::string::npos);
        CHECK(out.find("p2") != std::string::npos);
        CHECK(out.find("p3") != std::string::npos);
        CHECK(out.find("\nsat") != std::string::npos);
    }

    // 4. Regression: [backjump-learn] must resolve theory propagation in NaPlugin eval conflicts
    //    (must not stop on tautology P \/ ~P and falsely declare UNSAT).
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_03.smt2

    // 5. Regression: Preprocessor must not eliminate v = (select (select a i) j) and drop the select
    //    from McsatSolver (would break model construction / --check-models).
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_04.smt2

    // 6. Regression (yinyang opfuzz Y4b): Preprocessor must not eliminate Bool vars
    //    defined in terms of SELECT/UF terms (ModelEvaluator would default them to false).
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_05.smt2

    // 7. Regression (yinyang opfuzz Y4a): Bool-indexed array extensionality separation
    //    in HelixMcsatBridge::ensure_uf_array_model.
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_06.smt2

    // 8. Regression (yinyang C2 - ufnra_00 stack overflow): Preprocessor must not create
    //    indirect substitution cycles (x -> y, y -> x) across incremental UF re-materialization.
    // Moved to tests/regress/mcsat/mcsat_uf_weq_incremental_07.smt2

    std::cout << "[PASS] test_mcsat_uf_weq_incremental\n";
    ++g_passed;
}

static void test_mcsat_na_bound() {
    // 1. Standalone QF_NRA with na_bound=true: small solution, larger solution (B grows), UNSAT.
    {
        McsatSolver solver;
        solver.options().na_bound = true;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        // x^2 + y^2 = 25 /\ x > 3 /\ y > 0  -> requires B >= 4 (x=4, y=3 or similar)
        RationalPoly sum2 = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::mul(yp, yp));
        solver.assert_formulas({
            t.mk_rpoly_eq(sum2, RationalPoly::from_bigint(BigInt(25))),
            t.mk_rpoly_gt(xp, RationalPoly::from_bigint(BigInt(3))),
            t.mk_rpoly_gt(yp, RationalPoly::zero()),
        });
        CHECK(solver.solve() == McsatStatus::SAT);
        McsatValue vx, vy;
        CHECK(solver.get_value(x, vx) && solver.get_value(y, vy));
        CHECK(vx.is_lp() && vy.is_lp());
    }

    // 2. SMT-LIB QF_NIA with :mcsat-na-bound true (needs B growth to B >= 5), plus model check
    //    and verifying internal __mcsat_B does NOT leak into get-model output.
    {
        std::string out = run_smt2(R"(
            (set-logic QF_NIA)
            (set-option :produce-models true)
            (declare-const x Int) (declare-const y Int) (declare-const z Int)
            (assert (> x 0)) (assert (> y 0)) (assert (> z 0))
            (assert (= (+ (* x x) (* y y)) (* z z)))
            (check-sat)
            (get-model)
        )", {{":mcsat", "on"}, {":mcsat-na-bound", "true"}, {":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("__mcsat_B") == std::string::npos);
    }

    // 3. :mcsat-na-bound-min and :mcsat-na-bound-max semantics.
    //    x >= 10 /\ x^2 = 100 -> SAT with max=10, UNSAT with max=9.
    // Moved to tests/regress/mcsat/mcsat_na_bound_01.smt2

    // Moved to tests/regress/mcsat/mcsat_na_bound_02.smt2

    // Direct definitional equality (= x 5) must also respect :mcsat-na-bound-max 3 when :mcsat=on.
    // Moved to tests/regress/mcsat/mcsat_na_bound_03.smt2

    // min > max is immediately UNSAT.
    // Moved to tests/regress/mcsat/mcsat_na_bound_04.smt2

    // min <= max with feasible solution in range.
    // Moved to tests/regress/mcsat/mcsat_na_bound_05.smt2

    // 4. UNSAT QF_NRA with unbounded na_bound (soundness/completeness check).
    // Moved to tests/regress/mcsat/mcsat_na_bound_06.smt2

    // 5. Incremental push/pop with :mcsat-na-bound true.
    // Moved to tests/regress/mcsat/mcsat_na_bound_07.smt2

    std::cout << "[PASS] test_mcsat_na_bound\n";
    ++g_passed;
}

static void test_mcsat_l2o() {
    // 1. Direct unit test of L2O hill-climbing on nonlinear real & integer systems.
    {
        McsatTermTable tt;
        VariableDB vdb(tt);
        Trail trail(vdb);
        vdb.set_new_var_listener([&](VariableId v) { trail.on_new_variable(v); });

        struct MiniCtx final : public PluginContext {
            McsatTermTable& t;
            VariableDB& db;
            Trail& tr;
            McsatOptions opts;
            MiniCtx(McsatTermTable& tt_, VariableDB& db_, Trail& tr_) : t(tt_), db(db_), tr(tr_) {}
            uint32_t plugin_id() const noexcept override { return 0; }
            McsatTermTable& terms() noexcept override { return t; }
            const McsatTermTable& terms() const noexcept override { return t; }
            VariableDB& var_db() noexcept override { return db; }
            const VariableDB& var_db() const noexcept override { return db; }
            const Trail& trail() const noexcept override { return tr; }
            const McsatOptions& options() const noexcept override { return opts; }
            void bump_variable(VariableId, uint32_t) override {}
            void request_top_decision(VariableId) override {}
            void hint_next_decision(VariableId) override {}
            void hint_value(VariableId, const McsatValue&) override {}
            void request_restart() override {}
            void request_gc() override {}
        } ctx(tt, vdb, trail);

        NaPlugin na;
        na.construct(&ctx);

        TermId x = tt.mk_arith_var("x", true);
        TermId y = tt.mk_arith_var("y", true);
        TermId b = tt.mk_bool_var("b");
        VariableId vx = vdb.get_or_create_var(x);
        VariableId vy = vdb.get_or_create_var(y);
        VariableId vb = vdb.get_or_create_var(b);

        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        // x >= 2, y >= 2, x*y = 12, b <=> (x + y = 7)
        TermId c1 = tt.mk_rpoly_ge(xp, RationalPoly::from_bigint(BigInt(2)));
        TermId c2 = tt.mk_rpoly_ge(yp, RationalPoly::from_bigint(BigInt(2)));
        TermId c3 = tt.mk_rpoly_eq(RationalPoly::mul(xp, yp), RationalPoly::from_bigint(BigInt(12)));
        TermId c4 = tt.mk_bool_eq(b, tt.mk_rpoly_eq(RationalPoly::add(xp, yp),
                                                    RationalPoly::from_bigint(BigInt(7))));

        L2O l2o(tt, vdb);
        l2o.add_assertion(c1);
        l2o.add_assertion(c2);
        l2o.add_assertion(c3);
        l2o.add_assertion(c4);

        CHECK(l2o.run(trail, na, false) != L2OResult::SKIPPED);
        CHECK(l2o.num_runs() == 1);
        CHECK(trail.has_cached_value(vx));
        CHECK(trail.has_cached_value(vy));
        CHECK(trail.has_cached_value(vb));
        CHECK(trail.get_cached_value(vx).is_integer());
        CHECK(trail.get_cached_value(vy).is_integer());

        // Scoped push/pop and unsupported UF term skip.
        l2o.push();
        McsatSortId us = tt.mk_uninterp_sort("U");
        FuncSymId f = tt.mk_func_symbol("f", {us}, kIntSort);
        TermId u = tt.mk_uninterp_var("u", us);
        TermId fu = tt.mk_uf_app(f, {u});
        l2o.add_assertion(tt.mk_rpoly_eq(RationalPoly::from_var(fu), RationalPoly::zero()));
        CHECK(l2o.run(trail, na, false) == L2OResult::SKIPPED);
        l2o.pop();
        CHECK(l2o.run(trail, na, true) == L2OResult::SOLUTION_FOUND);
    }

    // 2. End-to-end SMT-LIB QF_NRA SAT & UNSAT with :mcsat-l2o true.
    // Moved to tests/regress/mcsat/mcsat_l2o_01.smt2

    // Moved to tests/regress/mcsat/mcsat_l2o_02.smt2

    // 3. End-to-end SMT-LIB QF_NIA with :mcsat-l2o true, ARITH_ITE, XOR, and incremental push/pop.
    // Moved to tests/regress/mcsat/mcsat_l2o_03.smt2

    // 4. Graceful skip on QF_UFNRA when :mcsat-l2o true is set globally.
    // Moved to tests/regress/mcsat/mcsat_l2o_04.smt2

    // 5. Combined :mcsat-l2o true + :mcsat-na-bound true on QF_NRA and QF_NIA.
    // Moved to tests/regress/mcsat/mcsat_l2o_05.smt2

    // 6. check-sat-assuming with :mcsat-l2o true.
    // Moved to tests/regress/mcsat/mcsat_l2o_06.smt2

    std::cout << "[PASS] test_mcsat_l2o\n";
    ++g_passed;
}

static void test_mcsat_fm_resolution_fast_path() {
    // 1. 2-constraint linear/nonlinear real conflict that triggers LibPoly FM fast path.
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly x2 = RationalPoly::mul(xp, xp);
        // (y > x^2 + 1) /\ (y < x^2) -> linear in y, nonlinear in x: UNSAT via FM!
        TermId c1 = t.mk_rpoly_gt(yp, RationalPoly::add(x2, RationalPoly::from_bigint(BigInt(1))));
        TermId c2 = t.mk_rpoly_lt(yp, x2);
        solver.assert_formulas({c1, c2});
        CHECK(solver.solve() == McsatStatus::UNSAT);
        CHECK(solver.num_fm_resolutions() >= 1);
    }

    // 2. Linear-in-top-variable nonlinear coefficient: (x^2 + 1)*y >= 2*x /\ (x^2 + 1)*y <= 2*x - 1 -> UNSAT via FM.
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly coeff = RationalPoly::add(RationalPoly::mul(xp, xp), RationalPoly::from_bigint(BigInt(1)));
        RationalPoly lhs = RationalPoly::mul(coeff, yp);
        RationalPoly two_x = RationalPoly::mul(RationalPoly::from_bigint(BigInt(2)), xp);
        solver.assert_formulas({
            t.mk_rpoly_ge(lhs, two_x),
            t.mk_rpoly_le(lhs, RationalPoly::sub(two_x, RationalPoly::from_bigint(BigInt(1)))),
        });
        CHECK(solver.solve() == McsatStatus::UNSAT);
        CHECK(solver.num_fm_resolutions() >= 1);
    }

    // 3. SAT system with FM conflicts during search (verify soundness & exact model!).
    // Moved to tests/regress/mcsat/mcsat_fm_resolution_fast_path_01.smt2

    std::cout << "[PASS] test_mcsat_fm_resolution_fast_path\n";
    ++g_passed;
}

static void test_mcsat_gc_mark_sweep() {
    // 1. Create scoped nonlinear conflicts generating internal ROOT_ATOM / polynomial vars,
    //    pop scope so those clauses become dead, run GC, verify reclamation and subsequent soundness!
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly x2 = RationalPoly::mul(xp, xp);
        RationalPoly y2 = RationalPoly::mul(yp, yp);

        // Outer scope: x^2 + y^2 <= 4
        solver.assert_formula(t.mk_rpoly_le(RationalPoly::add(x2, y2), RationalPoly::from_bigint(BigInt(4))));
        CHECK(solver.solve() == McsatStatus::SAT);

        // Push inner scope with CAD-heavy nonlinear conflict to allocate internal ROOT_ATOM / PSC vars.
        solver.push();
        solver.assert_formulas({
            t.mk_rpoly_gt(RationalPoly::add(x2, y2), RationalPoly::from_bigint(BigInt(1))),
            t.mk_rpoly_ge(RationalPoly::add(xp, yp), RationalPoly::from_bigint(BigInt(3))),
        });
        CHECK(solver.solve() == McsatStatus::UNSAT);
        solver.pop(1);

        const uint32_t before_gc = solver.live_var_count();
        const uint32_t reclaimed = solver.force_gc_for_testing();
        CHECK(solver.num_gc_runs() >= 1);
        CHECK(reclaimed > 0);
        CHECK(solver.num_gc_vars_reclaimed() >= reclaimed);
        CHECK(solver.live_var_count() == before_gc - reclaimed);

        // Reuse recycled VariableId slots cleanly in a second push/solve/pop cycle!
        solver.push();
        solver.assert_formulas({
            t.mk_rpoly_eq(x2, RationalPoly::from_bigint(BigInt(2))),
            t.mk_rpoly_gt(xp, RationalPoly::zero()),
            t.mk_rpoly_eq(y2, RationalPoly::from_bigint(BigInt(2))),
            t.mk_rpoly_lt(yp, RationalPoly::zero()),
        });
        CHECK(solver.solve() == McsatStatus::SAT);
        McsatValue vx, vy;
        CHECK(solver.get_value(x, vx) && solver.get_value(y, vy));
        CHECK(vx.is_lp() && vy.is_lp());
        solver.pop(1);

        // Another GC pass after second pop.
        CHECK(solver.force_gc_for_testing() > 0);
        CHECK(solver.solve() == McsatStatus::SAT);
    }

    std::cout << "[PASS] test_mcsat_gc_mark_sweep\n";
    ++g_passed;
}

static void test_mcsat_equality_sensitivity() {
    // 1. Pure select/store chain WITHOUT any array equality -> SAT and EXT is skipped!
    {
        McsatSolver solver;
        auto& t = solver.terms();
        McsatSortId arr_sort = t.mk_array_sort(kIntSort, kIntSort);
        TermId a = t.mk_uninterp_var("a", arr_sort);
        TermId i = t.mk_arith_var("i", true);
        TermId j = t.mk_arith_var("j", true);
        TermId s1 = t.mk_store(a, i, t.mk_arith_const(Rational::value_of(10), true));
        TermId s2 = t.mk_store(s1, j, t.mk_arith_const(Rational::value_of(20), true));
        TermId rd = t.mk_select(s2, i);

        // i != j /\ select(store(store(a, i, 10), j, 20), i) == 10
        solver.assert_formulas({
            negate_term(t.mk_any_eq(i, j)),
            t.mk_any_eq(rd, t.mk_arith_const(Rational::value_of(10), true)),
        });
        CHECK(solver.solve() == McsatStatus::SAT);
        CHECK(solver.num_ext_skipped() >= 1);

        // 2. Now pass an ASSUMPTION asserting array disequality `a != store(a, i, select(a, i))`!
        //    EqualitySensitivity must activate for the assumption and WeakEqGraph must catch EXT -> UNSAT!
        TermId sel_ai = t.mk_select(a, i);
        TermId noop_store = t.mk_store(a, i, sel_ai);
        TermId ext_assump = negate_term(t.mk_term_eq(a, noop_store));
        CHECK(solver.solve_with_assumptions({ext_assump}) == McsatStatus::UNSAT);
        CHECK(solver.unsat_assumption_indices().size() == 1);

        // After assumption scope ends, solver is SAT again!
        CHECK(solver.solve() == McsatStatus::SAT);
    }

    // 3. Array passed as UF argument -> array sort IS equality-sensitive via congruence -> UNSAT!
    // Moved to tests/regress/mcsat/mcsat_equality_sensitivity_01.smt2

    // 4. TERM_ITE over array sort marks array sort equality-sensitive -> sound UNSAT on const-array contradiction!
    // Moved to tests/regress/mcsat/mcsat_equality_sensitivity_02.smt2

    std::cout << "[PASS] test_mcsat_equality_sensitivity\n";
    ++g_passed;
}

static void test_mcsat_finite_fields() {
    // 1. Direct FfUPoly::find_roots tests (small prime + 254-bit BN254 prime).
    {
        uint64_t rng = 42;
        std::vector<BigInt> roots;

        // x^2 + 1 = 0 in F_5 has roots {2, 3}; in F_7 has NO roots!
        FfUPoly p1;
        p1.coeffs = {BigInt(1), BigInt(0), BigInt(1)};
        FfUPoly::find_roots(p1, BigInt(5), roots, rng);
        CHECK(roots.size() == 2 && roots[0] == BigInt(2) && roots[1] == BigInt(3));
        FfUPoly::find_roots(p1, BigInt(7), roots, rng);
        CHECK(roots.empty());

        // 254-bit BN254 scalar field prime: (x - r1)(x - r2)(x - r3) = 0
        const BigInt bn254("21888242871839275222246405745257275088548364400416034343698204186575808495617");
        const BigInt r1("123456789012345678901234567890");
        const BigInt r2("987654321098765432109876543210");
        const BigInt r3 = bn254 - BigInt(7);
        FfUPoly f1 = FfUPoly::linear(BigInt(1), ff_neg(r1, bn254), bn254);
        FfUPoly f2 = FfUPoly::linear(BigInt(1), ff_neg(r2, bn254), bn254);
        FfUPoly f3 = FfUPoly::linear(BigInt(1), ff_neg(r3, bn254), bn254);
        FfUPoly prod = FfUPoly::mul(FfUPoly::mul(f1, f2, bn254), f3, bn254);
        FfUPoly::find_roots(prod, bn254, roots, rng);
        CHECK(roots.size() == 3);
        CHECK(roots[0] == r1 && roots[1] == r2 && roots[2] == r3);
    }

    // 2. SMT-LIB QF_FF: all 3 literal syntaxes (#fKmP, (_ ffK p), (as ffK (_ FiniteField p))),
    //    all operators (ff.add, ff.sub, ff.neg, ff.mul, ff.bitsum, ite, distinct), quadratic residue/non-residue.
    // Moved to tests/regress/mcsat/mcsat_finite_fields_01.smt2

    // Moved to tests/regress/mcsat/mcsat_finite_fields_02.smt2

    // 3. Algebraic multivariate conflicts:
    //    (a) a*x = 1 /\ a = 0 -> UNSAT (zero leading coefficient reduction)
    // Moved to tests/regress/mcsat/mcsat_finite_fields_03.smt2

    //    (b) Multiplicity-2 root with disequality: (x - y)^2 = 0 /\ x != y -> UNSAT!
    // Moved to tests/regress/mcsat/mcsat_finite_fields_04.smt2

    //    (c) Coupled nonlinear system over F_17: x + y = 5, x*y = 6 -> SAT ({2, 3}),
    //        and x + y = 1, x*y = 1 in F_5 -> x^2 - x + 1 = 0 has discriminant -3 = 2 (non-residue mod 5) -> UNSAT!
    // Moved to tests/regress/mcsat/mcsat_finite_fields_05.smt2

    // Moved to tests/regress/mcsat/mcsat_finite_fields_06.smt2

    // 4. Small-field pigeonhole in F_2 and F_3.
    // Moved to tests/regress/mcsat/mcsat_finite_fields_07.smt2

    // Moved to tests/regress/mcsat/mcsat_finite_fields_08.smt2

    // 5. 254-bit BN254 R1CS bit-decomposition circuit with ff.bitsum + model check!
    {
        std::string out = run_smt2(R"(
            (set-logic QF_FF)
            (set-option :produce-models true)
            (define-sort F () (_ FiniteField 21888242871839275222246405745257275088548364400416034343698204186575808495617))
            (declare-const b0 F) (declare-const b1 F) (declare-const b2 F) (declare-const b3 F)
            (declare-const x F)
            (assert (= (ff.mul b0 (ff.sub b0 (as ff1 F))) (as ff0 F)))
            (assert (= (ff.mul b1 (ff.sub b1 (as ff1 F))) (as ff0 F)))
            (assert (= (ff.mul b2 (ff.sub b2 (as ff1 F))) (as ff0 F)))
            (assert (= (ff.mul b3 (ff.sub b3 (as ff1 F))) (as ff0 F)))
            (assert (= x (ff.bitsum b0 b1 b2 b3)))
            (assert (= x (as ff13 F)))
            (check-sat)
            (get-model)
        )", {{":model-check-mode", "true"}});
        CHECK(out.find("sat\n") == 0);
        CHECK(out.find("define-fun b0") != std::string::npos);
        CHECK(out.find("define-fun x") != std::string::npos);
    }

    // 6. Multiple distinct prime fields (F_5 and F_7) + ITE + incremental push/pop + assumptions!
    // Moved to tests/regress/mcsat/mcsat_finite_fields_09.smt2

    // 7. Combined ALL: UF + Arrays over Finite Fields!
    // Moved to tests/regress/mcsat/mcsat_finite_fields_10.smt2

    // Moved to tests/regress/mcsat/mcsat_finite_fields_11.smt2

    std::cout << "[PASS] test_mcsat_finite_fields\n";
    ++g_passed;
}

static void test_mcsat_brown_ordering_and_icp() {
    // 1. Static Brown/triangular ordering: cubic variable vs frequent linear variables.
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        TermId z = t.mk_arith_var("z", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly zp = RationalPoly::from_var(z);
        RationalPoly x3 = RationalPoly::mul(RationalPoly::mul(xp, xp), xp);
        RationalPoly two_x = RationalPoly::mul(RationalPoly::from_bigint(BigInt(2)), xp);
        // x^3 - 2*x + y = 0, y + z >= 1, y - z <= 5, 2*y + z >= 0, z <= 4
        solver.assert_formulas({
            t.mk_rpoly_eq(RationalPoly::add(RationalPoly::sub(x3, two_x), yp), RationalPoly::zero()),
            t.mk_rpoly_ge(RationalPoly::add(yp, zp), RationalPoly::from_bigint(BigInt(1))),
            t.mk_rpoly_le(RationalPoly::sub(yp, zp), RationalPoly::from_bigint(BigInt(5))),
            t.mk_rpoly_ge(RationalPoly::add(RationalPoly::mul(RationalPoly::from_bigint(BigInt(2)), yp), zp),
                          RationalPoly::zero()),
            t.mk_rpoly_le(zp, RationalPoly::from_bigint(BigInt(4))),
        });
        CHECK(solver.solve() == McsatStatus::SAT);
        McsatValue vx, vy, vz;
        CHECK(solver.get_value(x, vx) && solver.get_value(y, vy) && solver.get_value(z, vz));
        CHECK(vx.is_lp() && vy.is_lp() && vz.is_lp());
    }

    // SMT-LIB cubic + linear chain SAT/UNSAT with model verification.
    // Moved to tests/regress/mcsat/mcsat_brown_ordering_and_icp_01.smt2

    // 2. Base-level Candidate ICP in NaPlugin::learn():
    //    (a) Multi-round chained inequality contraction (beyond single-constraint infer_bounds & Pass 1):
    //        1 <= x <= 2 /\ y >= 2*x + 1 /\ z >= y^2 + 1 /\ z <= 20 -> SAT with y >= 3, z >= 10!
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        TermId z = t.mk_arith_var("z", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly zp = RationalPoly::from_var(z);
        RationalPoly two_x_p1 = RationalPoly::add(
            RationalPoly::mul(RationalPoly::from_bigint(BigInt(2)), xp),
            RationalPoly::from_bigint(BigInt(1)));
        RationalPoly y2_p1 = RationalPoly::add(
            RationalPoly::mul(yp, yp), RationalPoly::from_bigint(BigInt(1)));
        solver.assert_formulas({
            t.mk_rpoly_ge(xp, RationalPoly::from_bigint(BigInt(1))),
            t.mk_rpoly_le(xp, RationalPoly::from_bigint(BigInt(2))),
            t.mk_rpoly_ge(yp, two_x_p1),
            t.mk_rpoly_ge(zp, y2_p1),
            t.mk_rpoly_le(zp, RationalPoly::from_bigint(BigInt(20))),
        });
        CHECK(solver.solve() == McsatStatus::SAT);
        CHECK(solver.num_icp_contractions() >= 1);
    }

    //    (b) Multi-round chained polynomial UNSAT (beyond preprocessor & Pass 1):
    //        1 <= x <= 2 /\ y >= 2*x + 1 /\ z >= y^2 + 1 /\ z <= 9 -> y >= 3 -> z >= 10 vs z <= 9!
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", false);
        TermId y = t.mk_arith_var("y", false);
        TermId z = t.mk_arith_var("z", false);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly zp = RationalPoly::from_var(z);
        RationalPoly two_x_p1 = RationalPoly::add(
            RationalPoly::mul(RationalPoly::from_bigint(BigInt(2)), xp),
            RationalPoly::from_bigint(BigInt(1)));
        RationalPoly y2_p1 = RationalPoly::add(
            RationalPoly::mul(yp, yp), RationalPoly::from_bigint(BigInt(1)));
        solver.assert_formulas({
            t.mk_rpoly_ge(xp, RationalPoly::from_bigint(BigInt(1))),
            t.mk_rpoly_le(xp, RationalPoly::from_bigint(BigInt(2))),
            t.mk_rpoly_ge(yp, two_x_p1),
            t.mk_rpoly_ge(zp, y2_p1),
            t.mk_rpoly_le(zp, RationalPoly::from_bigint(BigInt(9))),
        });
        CHECK(solver.solve() == McsatStatus::UNSAT);
        CHECK(solver.num_icp_contractions() >= 1);
    }

    //    (c) Integer chained quadratic contradiction: x >= 1 /\ y >= x + 1 /\ y^2 + z^2 <= 3 -> UNSAT via ICP!
    {
        McsatSolver solver;
        auto& t = solver.terms();
        TermId x = t.mk_arith_var("x", true);
        TermId y = t.mk_arith_var("y", true);
        TermId z = t.mk_arith_var("z", true);
        RationalPoly xp = RationalPoly::from_var(x);
        RationalPoly yp = RationalPoly::from_var(y);
        RationalPoly zp = RationalPoly::from_var(z);
        RationalPoly y2_z2 = RationalPoly::add(RationalPoly::mul(yp, yp), RationalPoly::mul(zp, zp));
        solver.assert_formulas({
            t.mk_rpoly_ge(xp, RationalPoly::from_bigint(BigInt(1))),
            t.mk_rpoly_ge(yp, RationalPoly::add(xp, RationalPoly::from_bigint(BigInt(1)))),
            t.mk_rpoly_le(y2_z2, RationalPoly::from_bigint(BigInt(3))),
        });
        CHECK(solver.solve() == McsatStatus::UNSAT);
        CHECK(solver.num_icp_contractions() >= 1);
    }

    //    (d) Incremental push/pop + assumptions soundness with Candidate ICP.
    // Moved to tests/regress/mcsat/mcsat_brown_ordering_and_icp_02.smt2

    std::cout << "[PASS] test_mcsat_brown_ordering_and_icp\n";
    ++g_passed;
}
#endif // HELIX_HAS_LIBPOLY

int run_mcsat_tests() {
#ifdef HELIX_HAS_LIBPOLY
    test_mcsat_standalone_nra();
    test_mcsat_standalone_nia();
    test_mcsat_standalone_incremental_and_assumptions();
    test_mcsat_standalone_modes();
    test_smt2_qf_nra_algebraic();
    test_smt2_qf_nra_cad_conflicts();
    test_smt2_qf_nia_diophantine();
    test_smt2_qf_nia_div_mod_abs();
    test_smt2_qf_nira_mixed();
    test_smt2_ite_and_deep_let();
    test_smt2_incremental_and_assumptions();
    test_smt2_options_and_edge_cases();
    test_mcsat_review_regressions();
    test_bool_explain_evaluation_and_conflict();
    test_mcsat_eq_uf_basic();
    test_mcsat_uf_nl_arith();
    test_mcsat_weq_arrays();
    test_mcsat_uf_weq_incremental();
    test_mcsat_na_bound();
    test_mcsat_l2o();
    test_mcsat_fm_resolution_fast_path();
    test_mcsat_gc_mark_sweep();
    test_mcsat_equality_sensitivity();
    test_mcsat_finite_fields();
    test_mcsat_brown_ordering_and_icp();
    std::cout << "\nAll " << g_passed << " MCSAT unit tests passed!\n";
#else
    std::cout << "[SKIP] MCSAT tests skipped (HELIX_HAS_LIBPOLY not defined)\n";
#endif
    return 0;
}
