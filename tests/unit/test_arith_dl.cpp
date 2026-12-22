#include "test_helpers.hpp"

#include "theory/difflogic/diff_logic_theory.hpp"
#include "theory/linar/diophantine_systems.hpp"
#include "theory/linar/integrality_constraints.hpp"
#include "theory/linar/offset_equalities.hpp"

#include <iostream>
#include <string>
#include <vector>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_integrality_constraints() {
    IntegralityConstraint ic;
    ic.add_nonfixed(1, Rational::value_of(1, 2));
    ic.add_nonfixed(2, Rational::value_of(1, 3));
    ic.add_fixed(3, Rational::value_of(1, 6), Rational::value_of(1, 1), true);
    std::vector<uint32_t> expl;
    CHECK(ic.is_feasible(expl));
    Rational P, Q;
    CHECK(ic.period_and_phase(0, P, Q, expl));
    CHECK(P == Rational::value_of(2, 1) && Q == Rational::value_of(1, 1));
    CHECK(ic.period_and_phase(1, P, Q, expl));
    CHECK(P == Rational::value_of(3, 1) && Q == Rational::value_of(1, 1));

    IntegralityConstraint ic_bad;
    ic_bad.add_nonfixed(1, Rational::value_of(1, 2));
    ic_bad.add_fixed(2, Rational::value_of(1, 3), Rational::value_of(1, 2), false);
    CHECK(!ic_bad.is_feasible(expl));
    CHECK(expl.size() == 1 && expl[0] == 2);

    IntegralityConstraint ic3;
    ic3.add_nonfixed(1, Rational::value_of(1, 6));
    ic3.add_nonfixed(2, Rational::value_of(1, 4));
    CHECK(ic3.is_feasible(expl));
    CHECK(ic3.period_and_phase(0, P, Q, expl));
    CHECK(P == Rational::value_of(3, 1) && Q == Rational::value_of(0, 1));

    std::cout << "[PASS] test_integrality_constraints\n";
    ++g_passed;
}

static void test_offset_equalities() {
    OffsetEqualityTable tbl;
    tbl.register_poly(10, {{1, Rational::one()}, {2, Rational::value_of(2, 1)}}, Rational::value_of(1, 1));
    tbl.register_poly(20, {{3, Rational::one()}, {2, Rational::value_of(2, 1)}}, Rational::value_of(2, 1));
    size_t m0 = tbl.mark();
    std::vector<OffsetEqualityTable::ImpliedEq> eqs;
    CHECK(tbl.assert_offset_eq(1, 3, Rational::value_of(1, 1), 77, eqs));
    CHECK(eqs.size() == 1);
    CHECK((eqs[0].term1_tag == 10 && eqs[0].term2_tag == 20) ||
          (eqs[0].term1_tag == 20 && eqs[0].term2_tag == 10));
    CHECK(!eqs[0].edge_indices.empty());
    CHECK(tbl.edge(eqs[0].edge_indices[0]).reason_tag == 77);
    tbl.backtrack_to(m0);
    std::vector<uint32_t> path;
    CHECK(!tbl.explain_same_class(1, 3, path));
    eqs.clear();
    CHECK(tbl.assert_offset_eq(1, 3, Rational::value_of(1, 1), 88, eqs));
    CHECK(eqs.size() == 1);

    std::cout << "[PASS] test_offset_equalities\n";
    ++g_passed;
}

static void test_diophantine_solver() {
    DiophantineSolver ds;
    ds.add_equation(0, {{1, BigInt(2)}, {2, BigInt(3)}}, BigInt(-1));
    ds.add_equation(1, {{1, BigInt(4)}, {2, BigInt(6)}}, BigInt(-3));
    CHECK(ds.solve() == DiophantineSolver::Status::UNSAT);
    CHECK(!ds.unsat_rows().empty());

    ds.clear();
    ds.add_equation(0, {{1, BigInt(2)}, {2, BigInt(3)}}, BigInt(-5));
    ds.add_equation(1, {{1, BigInt(1)}, {2, BigInt(-1)}}, BigInt(0));
    CHECK(ds.solve() == DiophantineSolver::Status::SAT);

    ds.clear();
    ds.add_equation(5, {{1, BigInt(2)}, {2, BigInt(4)}, {3, BigInt(6)}}, BigInt(-1));
    CHECK(ds.solve() == DiophantineSolver::Status::UNSAT);
    CHECK(ds.unsat_rows().size() == 1 && ds.unsat_rows()[0] == 5);

    const std::string dio_unsat = R"(
        (set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (= (+ (* 2 x) (* 4 y)) 1))
        (assert (= (+ x y z) 10))
        (check-sat)
    )";
    CHECK(trim(run_smt2(dio_unsat, {{":la-diophantine", "true"}})) == "unsat");
    CHECK(trim(run_smt2(dio_unsat, {{":la-diophantine", "false"}})) == "unsat");

    std::cout << "[PASS] test_diophantine_solver\n";
    ++g_passed;
}

static void test_diff_logic_and_transitive_prop() {
    const std::string idl_sat = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const a Int) (declare-const b Int) (declare-const c Int)
        (assert (<= (- a b) 3))
        (assert (<= (- b c) 2))
        (assert (< (- c a) 0))
        (assert (distinct a b c))
        (check-sat)
        (get-value (a b c))
    )";
    std::string r_fw = run_smt2(idl_sat, {{":diff-logic-fast", "true"}});
    std::string r_la = run_smt2(idl_sat, {{":diff-logic-fast", "false"}});
    CHECK(r_fw.find("sat") != std::string::npos && r_fw.find("error") == std::string::npos);
    CHECK(r_la.find("sat") != std::string::npos && r_la.find("error") == std::string::npos);

    const std::string idl_unsat = R"(
        (set-logic QF_IDL)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (< x y)) (assert (< y z)) (assert (<= z x))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_unsat, {{":diff-logic-fast", "true"}})) == "unsat");
    CHECK(trim(run_smt2(idl_unsat, {{":diff-logic-fast", "false"}})) == "unsat");

    const std::string rdl_sat = R"(
        (set-logic QF_RDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (assert (< (- x y) 1.0))
        (assert (< (- y z) 0.5))
        (assert (> (- x z) 1.25))
        (check-sat)
        (get-value (x y z))
    )";
    std::string rr_fw = run_smt2(rdl_sat, {{":diff-logic-fast", "true"}});
    CHECK(rr_fw.find("sat") != std::string::npos && rr_fw.find("error") == std::string::npos);

    const std::string rdl_unsat = R"(
        (set-logic QF_RDL)
        (declare-const x Real) (declare-const y Real)
        (assert (<= (- x y) 1.0))
        (assert (< (- y x) (- 1.0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rdl_unsat, {{":diff-logic-fast", "true"}})) == "unsat");

    const std::string tp_smt = R"(
        (set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (<= 0 x)) (assert (<= x 5))
        (assert (= y (+ x 1))) (assert (= z (+ y 2)))
        (assert (or (> z 8) (< z 3)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(tp_smt, {{":la-transitive-prop", "true"}})) == "unsat");
    CHECK(trim(run_smt2(tp_smt, {{":la-transitive-prop", "false"}})) == "unsat");

    const std::string big_idl = R"(
        (set-logic QF_IDL)
        (declare-const x Int) (declare-const y Int)
        (assert (<= (- x y) 9223372036854775807))
        (assert (<= (- y x) 9223372036854775807))
        (assert (< x y))
        (check-sat)
    )";
    CHECK(trim(run_smt2(big_idl, {{":diff-logic-fast", "true"}})) == "sat");

    std::cout << "[PASS] test_diff_logic_and_transitive_prop\n";
    ++g_passed;
}

static void test_nl_shared_terms_in_nelson_oppen() {
    // Regression (Iter 6 CHK_QF_AUFNIA): nonlinear terms only equated via CClosure/Arrays
    // (e.g. inside store(A, K, (* x x))) had no LA bounds/rows yet, so check_nelson_oppen()
    // skipped them and returned sat on unsat formulas like (select (store A K (* x x)) K) = 2.
    const std::string store_mul_unsat = R"(
        (set-logic QF_AUFNIA)
        (declare-fun A () (Array Int Int))
        (declare-fun K () Int)
        (declare-fun x () Int)
        (assert (= (store A K (* x x)) A))
        (assert (= (select A K) 2))
        (check-sat)
    )";
    CHECK(trim(run_smt2(store_mul_unsat)) == "unsat");

    const std::string select_store_mul_unsat = R"(
        (set-logic QF_AUFNIA)
        (declare-fun A () (Array Int Int))
        (declare-fun K () Int)
        (declare-fun x () Int)
        (assert (= (select (store A K (* x x)) K) 2))
        (check-sat)
    )";
    CHECK(trim(run_smt2(select_store_mul_unsat)) == "unsat");

    const std::string store_mul_abs_sat = R"(
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (set-logic QF_AUFNIA)
        (declare-fun A () (Array (Array Bool Bool) Int))
        (declare-fun K () (Array Bool Bool))
        (declare-fun i2 () Int)
        (declare-fun i3 () Int)
        (assert (= (store A K (* i3 i3)) A (store A K (abs i2)) A))
        (check-sat)
    )";
    std::string r3 = trim(run_smt2(store_mul_abs_sat));
    CHECK(r3 == "sat" || r3 == "unknown");

    // Regression (Iter 33 CHK_QF_AUFLRA): multiple CC terms aliasing the same unconstrained
    // LinVar (e.g. r1 and (- (- r1)) or (+ r1 0.0)) must still be merged by check_nelson_oppen().
    const std::string alias_neg_neg_unsat = R"(
        (set-logic QF_AUFLRA)
        (declare-fun A () (Array Real Bool))
        (declare-fun r1 () Real)
        (assert (select A r1))
        (assert (not (select A (- (- r1)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(alias_neg_neg_unsat)) == "unsat");

    const std::string alias_neg_neg_sat = R"(
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (set-logic QF_AUFLRA)
        (declare-fun A () (Array Real Bool))
        (declare-fun r1 () Real)
        (assert (select A (- (- r1))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(alias_neg_neg_sat)) == "sat");

    const std::string alias_plus_zero_sat = R"(
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (set-logic QF_AUFLRA)
        (declare-fun A () (Array Real Bool))
        (declare-fun r1 () Real)
        (assert (select A (+ r1 0.0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(alias_plus_zero_sat)) == "sat");

    // Regression (Iter 54 CHK_QF_ANRA): div-by-zero model lookup must apply core_preproc
    // elim_defs_ (e.g. r4 -> r1 or r1 -> 0.0) before querying clausifier_.find_arith_aux().
    const std::string div0_elim_chain = R"(
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (set-logic QF_NRA)
        (declare-fun r1 () Real)
        (declare-fun r2 () Real)
        (declare-fun r4 () Real)
        (declare-fun r8 () Real)
        (assert (= r1 r4))
        (assert (< (- r2) (* 78839182.0 r4)))
        (assert (> r2 r1 r8 (- r2) (/ r1 (* 78839182.0 r4))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(div0_elim_chain)) == "sat");

    const std::string div0_elim_const = R"(
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (set-logic QF_NRA)
        (declare-fun r1 () Real)
        (declare-fun r4 () Real)
        (assert (= r1 0.0))
        (assert (= r4 0.0))
        (assert (= (/ r1 r4) (- 2.0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(div0_elim_const)) == "sat");

    std::cout << "[PASS] test_nl_shared_terms_in_nelson_oppen\n";
    ++g_passed;
}

static void test_let_const_logic_validation_and_deep_define_fun() {
    // Regression (SMT-LIB QF_LRA LassoRanker): validate_term_for_logic must propagate
    // let-bound numeric constants (including simultaneous/chained bindings) so linear
    // products like (* x c) are accepted in QF_LRA/QF_LIA/QF_IDL.
    const std::string lra_let_const = R"(
        (set-logic QF_LRA)
        (declare-fun x () Real)
        (declare-fun y () Real)
        (assert (let ((z 0.0) (o 1.0))
            (let ((s (+ z (* x o))))
                (and (= (* s z) 0.0) (= s 3.5) (= y (* x (+ o o))) (> y 6.0)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lra_let_const)) == "sat");

    const std::string lra_let_const_unsat = R"(
        (set-logic QF_LRA)
        (declare-fun x () Real)
        (assert (let ((o 1.0)) (and (= (* x o) 2.0) (< x 1.0))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lra_let_const_unsat)) == "unsat");

    const std::string lia_let_mod = R"(
        (set-logic QF_LIA)
        (declare-fun x () Int)
        (assert (let ((k 5)) (= (mod x k) 3)))
        (assert (= x 8))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lia_let_mod)) == "sat");

    const std::string idl_let_zero = R"(
        (set-logic QF_IDL)
        (declare-fun x () Int)
        (declare-fun y () Int)
        (assert (let ((z 0)) (<= (- x y) z)))
        (assert (< y x))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_let_zero)) == "unsat");

    // Rejected assertion must prevent check-sat from unsoundly reporting sat.
    const std::string rejected_assert_no_sat = R"(
        (set-logic QF_LRA)
        (declare-fun x () Real)
        (declare-fun y () Real)
        (assert (= (* x y) 1.0))
        (check-sat)
    )";
    std::string r_rej = trim(run_smt2(rejected_assert_no_sat));
    CHECK(r_rej.find("(error") != std::string::npos);
    CHECK(r_rej.find("unknown") != std::string::npos);
    CHECK(r_rej.find("\nsat") == std::string::npos && r_rej != "sat");

    // Regression (SMT-LIB QF_UFLRA cpachecker-induction-svcomp14):
    // Deep define-fun chains must expand iteratively without stack overflow.
    std::string deep = "(set-logic QF_UFLRA)\n(declare-fun x () Real)\n";
    deep += "(define-fun d0 () Real x)\n";
    for (int i = 1; i <= 1500; ++i) {
        deep += "(define-fun d" + std::to_string(i) + " () Real (+ d" + std::to_string(i - 1) + " 0.0))\n";
    }
    deep += "(assert (= d1500 2.0))\n(assert (< x 1.0))\n(check-sat)\n";
    CHECK(trim(run_smt2(deep)) == "unsat");

    std::cout << "[PASS] test_let_const_logic_validation_and_deep_define_fun\n";
    ++g_passed;
}

int run_arith_dl_tests() {
    test_integrality_constraints();
    test_offset_equalities();
    test_diophantine_solver();
    test_diff_logic_and_transitive_prop();
    test_nl_shared_terms_in_nelson_oppen();
    test_let_const_logic_validation_and_deep_define_fun();
    std::cout << "All " << g_passed << " arith/difflogic tests passed!\n";
    return 0;
}
