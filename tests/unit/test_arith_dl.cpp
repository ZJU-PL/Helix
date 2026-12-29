#include "test_helpers.hpp"

#include "logic/formula_features.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/difflogic/diff_logic_theory.hpp"
#include "theory/linar/diophantine_systems.hpp"
#include "theory/linar/integrality_constraints.hpp"
#include "theory/nl/nl_icp.hpp"
#include "theory/linar/offset_equalities.hpp"

#include <algorithm>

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

static void test_diff_logic_yices_parity() {
    // 1. Incremental push/pop with axiom edges, unsat_before_search_, negated comparison
    //    fast paths, multi-level scopes, and vertex ID reuse with different variables.
    const std::string idl_inc = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const a Int) (declare-const b Int) (declare-const c Int)
        (assert (<= (- a b) 2))
        (assert (not (> (- b c) 3)))
        (check-sat)
        (push 1)
        (declare-const d Int)
        (assert (< (- c d) (- 5)))
        (assert (<= (- d a) 0))
        (check-sat)
        (push 1)
        (declare-const e Int)
        (assert (= e a))
        (check-sat)
        (pop 1)
        (pop 1)
        (check-sat)
        (push 1)
        (declare-const f Int)
        (declare-const g Int)
        (assert (not (<= f g)))
        (assert (<= (- f g) 0))
        (check-sat)
        (pop 1)
        (push 1)
        (declare-const h Int)
        (assert (= (- h c) 1))
        (assert (<= (- h a) 10))
        (check-sat)
        (pop 1)
    )";
    std::string r_inc_fw = trim(run_smt2(idl_inc, {{":diff-logic-fast", "true"}}));
    std::string r_inc_la = trim(run_smt2(idl_inc, {{":diff-logic-fast", "false"}}));
    CHECK(r_inc_fw == "sat\nunsat\nunsat\nsat\nunsat\nsat");
    CHECK(r_inc_la == r_inc_fw);

    // 2. RDL incremental push/pop with tight strict bounds & disconnected components.
    const std::string rdl_inc = R"(
        (set-logic QF_RDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x Real) (declare-const y Real)
        (declare-const u Real) (declare-const v Real)
        (assert (< (- x y) (/ 1.0 1000.0)))
        (assert (<= (- y x) (- (/ 1.0 1001.0))))
        (assert (< (- u v) (- (/ 3.0 7.0))))
        (assert (> (- u v) (- (/ 1.0 2.0))))
        (check-sat)
        (push 1)
        (assert (<= (- y x) (- (/ 1.0 1000.0))))
        (check-sat)
        (pop 1)
        (push 1)
        (declare-const w Real)
        (assert (not (< x w)))
        (assert (not (>= x w)))
        (check-sat)
        (pop 1)
        (check-sat)
    )";
    std::string r_rdl_inc_fw = trim(run_smt2(rdl_inc, {{":diff-logic-fast", "true"}}));
    std::string r_rdl_inc_la = trim(run_smt2(rdl_inc, {{":diff-logic-fast", "false"}}));
    CHECK(r_rdl_inc_fw == "sat\nunsat\nunsat\nsat");
    CHECK(r_rdl_inc_la == r_rdl_inc_fw);

    // 3. check-sat-assuming + unsat assumptions + :core.minimize in QF_IDL & QF_RDL,
    //    including unsat_before_search_, duplicate assumptions, equality assumptions,
    //    new variable in assumption, and alternating UNSAT/SAT/pop.
    const std::string idl_assump = R"(
        (set-logic QF_IDL)
        (set-option :produce-unsat-assumptions true)
        (set-option :core.minimize true)
        (set-option :model-check-mode true)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (declare-const w Int)
        (declare-const p Bool)
        (assert (<= (- x y) 1))
        (assert (<= (- y z) 1))
        (check-sat-assuming ((> (- x z) 2) (> (- x z) 2) p))
        (get-unsat-assumptions)
        (check-sat-assuming ((= x z) (= z (+ x 5))))
        (get-unsat-assumptions)
        (check-sat-assuming ((<= (- w x) 3) (<= (- x z) 2)))
        (push 1)
        (assert (< (- z x) (- 2)))
        (check-sat-assuming ((= x y)))
        (get-unsat-assumptions)
        (pop 1)
        (check-sat-assuming ((<= (- z x) 0)))
    )";
    std::string r_assump = trim(run_smt2(idl_assump, {{":diff-logic-fast", "true"}}));
    CHECK(r_assump.find("error") == std::string::npos);
    CHECK(r_assump.find("unsat\n((> (- x z) 2))\nunsat\n") != std::string::npos);
    CHECK(r_assump.find("sat\nunsat\n()\nsat") != std::string::npos);

    const std::string idl_const_unsat_assump = R"(
        (set-logic QF_IDL)
        (set-option :produce-unsat-assumptions true)
        (declare-const x Int)
        (assert (< 1 0))
        (check-sat-assuming ((<= x 5)))
        (get-unsat-assumptions)
    )";
    CHECK(trim(run_smt2(idl_const_unsat_assump, {{":diff-logic-fast", "true"}})) == "unsat\n()");

    const std::string rdl_assump = R"(
        (set-logic QF_RDL)
        (set-option :produce-unsat-assumptions true)
        (set-option :core.minimize true)
        (set-option :model-check-mode true)
        (declare-const a Real) (declare-const b Real) (declare-const c Real)
        (assert (< (- a b) 0.5))
        (assert (<= (- b c) 0.5))
        (check-sat-assuming ((>= (- a c) 1.0) (> c 0.0)))
        (get-unsat-assumptions)
        (check-sat-assuming ((> (- a c) 0.75) (< (- a c) 0.9)))
    )";
    std::string r_rdl_assump = trim(run_smt2(rdl_assump, {{":diff-logic-fast", "true"}}));
    CHECK(r_rdl_assump.find("error") == std::string::npos);
    CHECK(r_rdl_assump.find("unsat\n((>= (- a c) 1.0))\nsat") != std::string::npos);

    // 4. Theory propagation & undo-suppression stress: job-shop disjunctions, chained
    //    comparisons, xor, ite, distinct, and PB/cardinality ops in QF_IDL and QF_RDL.
    const std::string idl_sched_pb = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const t0 Int) (declare-const t1 Int) (declare-const t2 Int)
        (declare-const t3 Int) (declare-const t4 Int) (declare-const t5 Int)
        (declare-const b0 Bool) (declare-const b1 Bool) (declare-const b2 Bool)
        (assert (<= 0 t0 t1 t2))
        (assert (<= 0 t3 t4 t5))
        (assert (<= (- t5 t0) 8))
        (assert (or (<= (- t0 t3) (- 2)) (<= (- t3 t0) (- 2))))
        (assert (or (<= (- t1 t4) (- 2)) (<= (- t4 t1) (- 2))))
        (assert (or (<= (- t2 t5) (- 2)) (<= (- t5 t2) (- 2))))
        (assert (= b0 (< t0 t3)))
        (assert (= b1 (< t1 t4)))
        (assert (= b2 (< t2 t5)))
        (assert ((_ at-most 2) b0 b1 b2))
        (assert ((_ at-least 1) b0 b1 b2))
        (assert ((_ pble 4 2 3 -1) b0 b1 b2))
        (assert ((_ pbge 1 1 2 -1) b0 b1 b2))
        (assert (ite (xor b0 b1) (distinct t0 t1 t2) (distinct t3 t4 t5)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_sched_pb, {{":diff-logic-fast", "true"}})) == "sat");
    CHECK(trim(run_smt2(idl_sched_pb, {{":diff-logic-fast", "false"}})) == "sat");

    const std::string rdl_pb_unsat = R"(
        (set-logic QF_RDL)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (declare-const p Bool) (declare-const q Bool) (declare-const r Bool)
        (assert (= p (< x y)))
        (assert (= q (< y z)))
        (assert (= r (< z x)))
        (assert ((_ pbeq 3 1 1 1) p q r))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rdl_pb_unsat, {{":diff-logic-fast", "true"}})) == "unsat");
    CHECK(trim(run_smt2(rdl_pb_unsat, {{":diff-logic-fast", "false"}})) == "unsat");

    // 5. > 2048 vertices in QF_IDL (exercises dynamic resizing up to kMaxIdlDim = 4096).
    {
        std::string big_chain = "(set-logic QF_IDL)\n(set-option :model-check-mode true)\n";
        const int n = 2500;
        for (int i = 0; i < n; ++i) {
            big_chain += "(declare-const v" + std::to_string(i) + " Int)\n";
        }
        for (int i = 0; i + 1 < n; ++i) {
            big_chain += "(assert (<= (- v" + std::to_string(i) + " v" + std::to_string(i + 1) + ") 1))\n";
        }
        big_chain += "(assert (<= (- v2499 v0) (- 2500)))\n(check-sat)\n";
        CHECK(trim(run_smt2(big_chain, {{":diff-logic-fast", "true"}})) == "unsat");
    }

    // 6. Clean fallback on INT64 overflow, > 4096 vars, non-DL terms, cores, and proofs.
    const std::string idl_overflow = R"(
        (set-logic QF_IDL)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (<= (- x y) 9223372036854775807))
        (assert (<= (- y z) 9223372036854775807))
        (assert (< (- z x) (- 18446744073709551614)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_overflow, {{":diff-logic-fast", "true"}})) == "unsat");

    const std::string idl_int64_min_neg = R"(
        (set-logic QF_IDL)
        (set-option :model-check-mode true)
        (declare-const x Int) (declare-const y Int)
        (assert (or (not (<= (- x y) (- 9223372036854775808))) false))
        (assert (= (- x y) (- 9223372036854775807)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_int64_min_neg, {{":diff-logic-fast", "true"}})) == "sat");

    const std::string idl_core_fallback = R"(
        (set-logic QF_IDL)
        (set-option :produce-unsat-cores true)
        (declare-const x Int) (declare-const y Int)
        (assert (! (< x y) :named a1))
        (assert (! (< y x) :named a2))
        (assert (! (> x 0) :named a3))
        (check-sat)
        (get-unsat-core)
    )";
    std::string r_core = trim(run_smt2(idl_core_fallback, {{":diff-logic-fast", "true"}}));
    CHECK(r_core.find("unsat\n") == 0 && r_core.find("a1") != std::string::npos &&
          r_core.find("a2") != std::string::npos);

    const std::string idl_fallback_inc = R"(
        (set-logic QF_IDL)
        (set-option :model-check-mode true)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (<= (- x y) 3))
        (check-sat)
        (push 1)
        (assert (= (- y z) 9223372036854775807))
        (assert (= (- x z) 9223372036854775808))
        (assert (< (- x y) 1))
        (check-sat)
        (pop 1)
        (assert (<= (- y x) (- 4)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_fallback_inc, {{":diff-logic-fast", "true"}})) == "sat\nunsat\nunsat");

    // Regression (fuzz_dl seed=42180, 42192): non-small axiom costs (e.g. INT64_MIN, -2^64)
    // must set overflow_ and fall back cleanly to LinArSolve instead of being dropped.
    const std::string idl_axiom_non_small = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x0 Int) (declare-const x3 Int) (declare-const x8 Int)
        (assert (= (- x0 x8) 4611686018427387904))
        (assert (not (>= (- x3 x8) (- 9223372036854775807))))
        (assert (< (- x3 x8) (- 18446744073709551616)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_axiom_non_small, {{":diff-logic-fast", "true"}})) == "sat");

    // Regression (fuzz_dl seed=45562 & 42928): tautology assumption or redundant singleton
    // assumption when base assertions are already unsat must return () under :core.minimize.
    const std::string idl_base_unsat_taut_assump = R"(
        (set-logic QF_IDL)
        (set-option :produce-unsat-assumptions true)
        (set-option :core.minimize true)
        (declare-const x0 Int) (declare-const e0 Int)
        (assert (not (= x0 x0)))
        (check-sat-assuming ((< (- x0 x0) (- 2)) (= e0 e0 e0)))
        (get-unsat-assumptions)
    )";
    CHECK(trim(run_smt2(idl_base_unsat_taut_assump, {{":diff-logic-fast", "true"}})) == "unsat\n()");

    const std::string idl_base_unsat_singleton_min = R"(
        (set-logic QF_IDL)
        (set-option :produce-unsat-assumptions true)
        (set-option :core.minimize true)
        (declare-const x0 Int) (declare-const x1 Int)
        (assert (> x0 (- 1)))
        (assert (xor (not (= x0 x0)) (< x1 x1)))
        (assert (not (< x1 x1)))
        (check-sat-assuming ((< x0 (- 5))))
        (get-unsat-assumptions)
    )";
    CHECK(trim(run_smt2(idl_base_unsat_singleton_min, {{":diff-logic-fast", "true"}})) == "unsat\n()");

    // > kMaxIdlDim (4096) vertices falls back cleanly to LinArSolve.
    {
        std::string over_cap = "(set-logic QF_IDL)\n";
        const int n = 4105;
        for (int i = 0; i < n; ++i) {
            over_cap += "(declare-const u" + std::to_string(i) + " Int)\n";
        }
        over_cap += "(assert (< u0 u1))\n(assert (< u1 u0))\n(assert (= u4104 0))\n(check-sat)\n";
        CHECK(trim(run_smt2(over_cap, {{":diff-logic-fast", "true"}})) == "unsat");
    }

    // Notice: verify that QF_IDL rejects non-unit coefficients cleanly during parsing.
    const std::string idl_reject_non_dl = R"(
        (set-logic QF_IDL)
        (declare-const x Int) (declare-const y Int)
        (assert (<= (+ (* 2 x) y) 10))
        (check-sat)
    )";
    std::string r_rej_dl = trim(run_smt2(idl_reject_non_dl, {{":diff-logic-fast", "true"}}));
    CHECK(r_rej_dl.find("(error") != std::string::npos && r_rej_dl.find("unknown") != std::string::npos);

    // Regression: numeric ITE inside comparisons must fall back cleanly to LinArSolve
    // instead of treating (ite b x y) as an unconstrained opaque DL vertex.
    const std::string idl_num_ite_unsat = R"(
        (set-logic QF_IDL)
        (declare-const b Bool) (declare-const x Int) (declare-const y Int)
        (assert (= x 0)) (assert (= y 0))
        (assert (= (ite b x y) 5))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_num_ite_unsat, {{":diff-logic-fast", "true"}})) == "unsat");

    const std::string rdl_num_ite_unsat = R"(
        (set-logic QF_RDL)
        (declare-const b Bool) (declare-const x Real) (declare-const y Real)
        (assert (= x 1.0)) (assert (= y 2.0))
        (assert (< (ite b x y) 0.5))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rdl_num_ite_unsat, {{":diff-logic-fast", "true"}})) == "unsat");

    // Regression: DiffLogicSolver::evaluate must handle numeric ITE in get-value.
    const std::string rdl_get_value_ite = R"(
        (set-logic QF_RDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x Real) (declare-const y Real)
        (assert (= x 3.0)) (assert (= y 7.0))
        (check-sat)
        (get-value ((ite true x y) (ite false x y)))
    )";
    std::string r_gv_ite = trim(run_smt2(rdl_get_value_ite, {{":diff-logic-fast", "true"}}));
    CHECK(r_gv_ite.find("3.0") != std::string::npos && r_gv_ite.find("7.0") != std::string::npos);

    // Regression: rebuild_scopes + repeated push/pop must not leak popped vertex IDs
    // (tested by pushing before first check-sat, then popping & reusing across scopes).
    {
        std::string rebuild_leak = "(set-logic QF_IDL)\n(set-option :model-check-mode true)\n";
        rebuild_leak += "(declare-const base Int)\n(assert (= base 0))\n";
        rebuild_leak += "(push 1)\n(declare-const first_sc Int)\n(assert (= first_sc 1))\n(check-sat)\n(pop 1)\n";
        for (int i = 0; i < 60; ++i) {
            rebuild_leak += "(push 1)\n(declare-const tmp" + std::to_string(i) + " Int)\n";
            rebuild_leak += "(assert (= (- tmp" + std::to_string(i) + " base) " + std::to_string(i) + "))\n";
            rebuild_leak += "(check-sat)\n(pop 1)\n";
        }
        std::string out = trim(run_smt2(rebuild_leak, {{":diff-logic-fast", "true"}}));
        CHECK(out.find("error") == std::string::npos && out.find("unsat") == std::string::npos);
    }

    // Regression: axiom-driven level-0 propagation via start_check() + :unsat-assumptions-check-mode.
    const std::string idl_axiom_prop_check = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (set-option :produce-unsat-assumptions true)
        (set-option :unsat-assumptions-check-mode true)
        (set-option :core.minimize true)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (<= (- x y) 1))
        (assert (<= (- y z) 1))
        (assert (or (> (- x z) 2) (= z 7)))
        (check-sat)
        (check-sat-assuming ((> (- x z) 2) (< z 10)))
        (get-unsat-assumptions)
    )";
    std::string r_ap = trim(run_smt2(idl_axiom_prop_check, {{":diff-logic-fast", "true"}}));
    CHECK(r_ap == "sat\nunsat\n((> (- x z) 2))");

    // Regression: define-fun whose body contains a let + get-assignment + get-model in QF_IDL.
    const std::string idl_def_let = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :produce-assignments true)
        (set-option :model-check-mode true)
        (declare-const x Int) (declare-const y Int)
        (define-fun diff_le ((a Int) (b Int) (k Int)) Bool (let ((d (- a b))) (<= d k)))
        (assert (! (diff_le x y 3) :named c1))
        (assert (! (diff_le y x (- 2)) :named c2))
        (check-sat)
        (get-assignment)
    )";
    std::string r_dl = trim(run_smt2(idl_def_let, {{":diff-logic-fast", "true"}}));
    CHECK(r_dl.find("sat\n") == 0 && r_dl.find("(c1 true)") != std::string::npos &&
          r_dl.find("(c2 true)") != std::string::npos);

    // Regression: get-model with quoted identifiers & 200-bit GMP BigRat in QF_RDL.
    const std::string idl_quoted_model = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (declare-const |a b| Int)
        (assert (= |a b| (- 5)))
        (check-sat)
        (get-model)
    )";
    std::string r_qm = trim(run_smt2(idl_quoted_model, {{":diff-logic-fast", "true"}}));
    CHECK(r_qm.find("(define-fun |a b| () Int (- 5))") != std::string::npos);

    const std::string rdl_bigrat = R"(
        (set-logic QF_RDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x0 Real) (declare-const x1 Real)
        (assert (< (- x0 x1) (/ 1.0 1000000000000000000000000000000000000000000000000000000000007.0)))
        (assert (<= (- x1 x0) (- (/ 1.0 1000000000000000000000000000000000000000000000000000000000009.0))))
        (check-sat)
        (push 1)
        (assert (<= (- x1 x0) (- (/ 1.0 1000000000000000000000000000000000000000000000000000000000007.0))))
        (check-sat)
        (pop 1)
        (check-sat)
    )";
    CHECK(trim(run_smt2(rdl_bigrat, {{":diff-logic-fast", "true"}})) == "sat\nunsat\nsat");

    // Regression: completeness_ must reset across calls so recovery after rlimit/timeout returns sat.
    const std::string idl_rlimit_recover = R"(
        (set-logic QF_IDL)
        (declare-const a Int) (declare-const b Int) (declare-const c Int) (declare-const d Int)
        (assert (or (< a b) (< b c)))
        (assert (or (< c d) (< d a)))
        (set-option :reproducible-resource-limit 1)
        (check-sat)
        (set-option :reproducible-resource-limit 0)
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_rlimit_recover, {{":diff-logic-fast", "true"}})) == "unknown\nsat");

    // Adaptive routing policy checks (Yices2-style RDL density/size dispatch + IDL full cap).
    CHECK(dl::DiffLogicSolver::should_use_fw(false, 150, 200, 50));      // small RDL -> FW
    CHECK(dl::DiffLogicSolver::should_use_fw(false, 500, 600, 0));       // no-eq RDL -> FW
    CHECK(dl::DiffLogicSolver::should_use_fw(false, 500, 4000, 10));     // dense RDL (8.0 >= 7.0) -> FW
    CHECK(!dl::DiffLogicSolver::should_use_fw(false, 500, 1000, 10));    // sparse RDL with eq -> LinAr
    CHECK(!dl::DiffLogicSolver::should_use_fw(false, 1000, 12000, 5));   // >= 1000 vars RDL with eq -> LinAr
    CHECK(dl::DiffLogicSolver::should_use_fw(true, 2500, 3000, 500));    // IDL <= kMaxIdlDim -> FW
    CHECK(!dl::DiffLogicSolver::should_use_fw(true, 4096, 5000, 0));     // > kMaxIdlDim - 1 -> LinAr

    // End-to-end incremental QF_RDL crossing sparse fallback threshold on push() and returning on pop().
    {
        std::string rdl_adapt = "(set-logic QF_RDL)\n(set-option :model-check-mode true)\n";
        rdl_adapt += "(declare-const a Real)\n(declare-const b Real)\n";
        rdl_adapt += "(assert (< (- a b) 1.0))\n(check-sat)\n(push 1)\n";
        for (int i = 0; i < 260; ++i) {
            rdl_adapt += "(declare-const r" + std::to_string(i) + " Real)\n";
        }
        for (int i = 0; i < 259; ++i) {
            rdl_adapt += "(assert (= (- r" + std::to_string(i) + " r" + std::to_string(i + 1) + ") 1.0))\n";
        }
        rdl_adapt += "(check-sat)\n(pop 1)\n(assert (<= (- b a) (- 1.0)))\n(check-sat)\n";
        CHECK(trim(run_smt2(rdl_adapt, {{":diff-logic-fast", "true"}})) == "sat\nsat\nunsat");
    }

    std::cout << "[PASS] test_diff_logic_yices_parity\n";
    ++g_passed;
}

static void test_theory_aware_branching_option() {
    // 0. :theory-aware-branching defaults to false and can be queried / toggled.
    const std::string opt_default = R"(
        (set-logic QF_LIA)
        (get-option :theory-aware-branching)
        (set-option :theory-aware-branching true)
        (get-option :theory-aware-branching)
        (set-option :theory-aware-branching false)
        (get-option :theory-aware-branching)
    )";
    CHECK(trim(run_smt2(opt_default)) == "false\ntrue\nfalse");

    // 1. LIA fractional relaxation patchable without B&B (2x + y = 5, 3y + 2z = 11, 0 <= x,y,z <= 5),
    //    plus active disequality hit-avoidance / re-check.
    //    Integer solutions: (1, 3, 1) and (2, 1, 4); excluding x = 2 leaves (1, 3, 1).
    const std::string lia_patch_sat = R"(
        (set-logic QF_LIA)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (= (+ (* 2 x) y) 5))
        (assert (= (+ (* 3 y) (* 2 z)) 11))
        (assert (<= 0 x)) (assert (<= x 5))
        (assert (<= 0 y)) (assert (<= y 5))
        (assert (<= 0 z)) (assert (<= z 5))
        (assert (distinct x 2))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lia_patch_sat, {{":theory-aware-branching", "false"}})) == "sat");
    CHECK(trim(run_smt2(lia_patch_sat, {{":theory-aware-branching", "true"}})) == "sat");

    // Unique integer solution (2, 1, 2) excluded by (distinct x 2) -> unsat.
    const std::string lia_patch_unsat = R"(
        (set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (= (+ (* 2 x) y) 5))
        (assert (= (+ (* 3 y) (* 2 z)) 7))
        (assert (<= 0 x)) (assert (<= x 5))
        (assert (<= 0 y)) (assert (<= y 5))
        (assert (<= 0 z)) (assert (<= z 5))
        (assert (distinct x 2))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lia_patch_unsat, {{":theory-aware-branching", "false"}})) == "unsat");
    CHECK(trim(run_smt2(lia_patch_unsat, {{":theory-aware-branching", "true"}})) == "unsat");

    // 2. Mixed QF_LIRA patching (Int variable coupled to Real variable with strict bound).
    const std::string lira_patch = R"(
        (set-logic QF_LIRA)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const n Int) (declare-const m Int)
        (declare-const r Real)
        (assert (< 0.25 r)) (assert (< r 3.75))
        (assert (= (+ (* 2.0 (to_real n)) r) 5.5))
        (assert (<= 0 n)) (assert (<= n 5))
        (assert (<= m (+ n 1))) (assert (>= m (- n 1)))
        (assert (distinct n 1))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lira_patch, {{":theory-aware-branching", "false"}})) == "sat");
    CHECK(trim(run_smt2(lira_patch, {{":theory-aware-branching", "true"}})) == "sat");

    // 3. Eager static binary lemmas across push/pop and under proof mode.
    const std::string lra_bin_inc = R"(
        (set-logic QF_LRA)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const x Real)
        (assert (or (<= x 1.0) (<= x 5.0)))
        (assert (or (not (<= x 5.0)) (<= x 3.0)))
        (check-sat)
        (push 1)
        (assert (> x 3.0))
        (assert (<= x 2.0))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (> x 3.0))
        (check-sat)
        (pop 1)
        (assert (>= x 2.0))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lra_bin_inc, {{":theory-aware-branching", "false"}})) == "sat\nunsat\nunsat\nsat");
    CHECK(trim(run_smt2(lra_bin_inc, {{":theory-aware-branching", "true"}})) == "sat\nunsat\nunsat\nsat");

    // 4. DiffLogicSolver (QF_IDL & QF_RDL) with :theory-aware-branching true/false.
    const std::string idl_tab = R"(
        (set-logic QF_IDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const a Int) (declare-const b Int) (declare-const c Int) (declare-const d Int)
        (assert (or (<= (- a b) 2) (<= (- b c) 3)))
        (assert (or (<= (- c d) 1) (<= (- d a) (- 2))))
        (assert (or (<= (- b d) 0) (<= (- d b) (- 1))))
        (assert (<= (- a c) 5))
        (check-sat)
    )";
    CHECK(trim(run_smt2(idl_tab, {{":diff-logic-fast", "true"}, {":theory-aware-branching", "false"}})) == "sat");
    CHECK(trim(run_smt2(idl_tab, {{":diff-logic-fast", "true"}, {":theory-aware-branching", "true"}})) == "sat");

    const std::string rdl_tab = R"(
        (set-logic QF_RDL)
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-const a Real) (declare-const b Real) (declare-const c Real)
        (assert (or (< (- a b) 1.5) (<= (- b c) 2.5)))
        (assert (or (< (- c a) (- 1.0)) (<= (- a c) 0.5)))
        (assert (<= (- b a) 3.0))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rdl_tab, {{":diff-logic-fast", "true"}, {":theory-aware-branching", "false"}})) == "sat");
    CHECK(trim(run_smt2(rdl_tab, {{":diff-logic-fast", "true"}, {":theory-aware-branching", "true"}})) == "sat");

    const std::string lia_proof_mode = R"(
        (set-logic QF_LIA)
        (set-option :produce-proofs true)
        (set-option :proof-check-mode true)
        (declare-const x Int) (declare-const y Int)
        (assert (<= x 1))
        (assert (>= x 3))
        (assert (or (<= y 0) (<= y 5)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(lia_proof_mode, {{":theory-aware-branching", "false"}})) == "unsat");
    CHECK(trim(run_smt2(lia_proof_mode, {{":theory-aware-branching", "true"}})) == "unsat");

    std::cout << "[PASS] test_theory_aware_branching_option\n";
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

    // Regression (smtfuzz UFLIA/LIA): ground constant (abs ...), (div ...), (mod ...), (to_int ...)
    // inside `*` must be recognized as linear constants in linear logics.
    const std::string linear_const_abs_mul = R"(
        (set-logic UFLIA)
        (declare-fun x () Int)
        (assert (= (* 2 (abs (- 3)) (div 10 3) (mod 11 4) x) 54))
        (assert (= x 1))
        (check-sat)
    )";
    CHECK(trim(run_smt2(linear_const_abs_mul,
                        {{":produce-models", "true"}, {":model-check-mode", "true"}})) == "sat");

    const std::string linear_const_abs_mul_unsat = R"(
        (set-logic LIA)
        (declare-fun x () Int)
        (assert (= (* 54 (abs 54) (abs (- 1)) x) 5832))
        (assert (not (= x 2)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(linear_const_abs_mul_unsat,
                        {{":produce-proofs", "true"}, {":proof-check-mode", "true"}})) == "unsat");

    const std::string linear_const_to_int_mul = R"(
        (set-logic AUFLIRA)
        (declare-fun x () Int)
        (assert (= (* (to_int 2.9) (abs (+ 1 2)) x) 12))
        (assert (not (= x 2)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(linear_const_to_int_mul)) == "unsat");

    // Regression (SMT-LIB QF_UFLRA cpachecker-induction-svcomp14):
    // Deep define-fun chains must expand iteratively without stack overflow.
    std::string deep = "(set-logic QF_UFLRA)\n(declare-fun x () Real)\n";
    deep += "(define-fun d0 () Real x)\n";
    for (int i = 1; i <= 1500; ++i) {
        deep += "(define-fun d" + std::to_string(i) + " () Real (+ d" + std::to_string(i - 1) + " 0.0))\n";
    }
    deep += "(assert (= d1500 2.0))\n(assert (< x 1.0))\n(check-sat)\n";
    CHECK(trim(run_smt2(deep)) == "unsat");

    // Regression (yinyang opfuzz Y3): bare (assert ...) without (set-logic ...)
    // must auto-set logic ALL instead of throwing "(error \"No numeric sort declared\")".
    CHECK(trim(run_smt2("(assert (> (div 0 0) 0)) (check-sat)")) == "sat");
    CHECK(trim(run_smt2("(assert (= (mod 75 0) 683)) (check-sat)")) == "sat");
    CHECK(trim(run_smt2("(assert (= 0 (+ 0 0 0 0))) (check-sat)")) == "sat");

    std::cout << "[PASS] test_let_const_logic_validation_and_deep_define_fun\n";
    ++g_passed;
}

static void test_formula_features_inference() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    Sort* bs = th.bool_sort();
    Sort* bv8 = th.get_bitvec_sort(8);
    Sort* arr_ii = th.get_array_sort(is, is);
    Sort* i2[2] = {is, is};
    Sort* r2[2] = {rs, rs};

    Term* x = th.term(th.declare_fun("x", {}, is));
    Term* y = th.term(th.declare_fun("y", {}, is));
    Term* rx = th.term(th.declare_fun("rx", {}, rs));
    Term* a = th.term(th.declare_fun("a", {}, arr_ii));
    Term* bv = th.term(th.declare_fun("bv", {}, bv8));
    Sort* i1[1] = {is};
    FunctionSymbol* uf = th.declare_fun("f", i1, is);

    // 1. Pure QF_LIA
    {
        Term* t = th.term(th.get_function(smtlib::LT, i2),
                          th.term(th.get_function(smtlib::PLUS, i2), x, y),
                          th.numeral(5, is));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_int && !ff.has_real && !ff.has_nonlinear_arith() && !ff.has_uf && !ff.has_quant);
        CHECK(ff.infer_logic().name() == "QF_LIA");
    }

    // 2. Nonlinear Int (`*` with 2 non-const args) -> QF_NIA
    {
        Term* t = th.mk_eq(th.term(th.get_function(smtlib::MUL, i2), x, y), th.numeral(12, is));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_nonlinear_int && ff.has_nonlinear_arith());
        CHECK(ff.infer_logic().name() == "QF_NIA");
    }

    // 3. Linear Int with constant multiplier stays QF_LIA
    {
        Term* t = th.mk_eq(th.term(th.get_function(smtlib::MUL, i2), th.numeral(-3, is), x), y);
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_int && !ff.has_nonlinear_int);
        CHECK(ff.infer_logic().name() == "QF_LIA");
    }

    // 4. Array + UF + Int -> QF_AUFLIA
    {
        Term* t = th.mk_eq(th.term(th.get_select_fun(arr_ii), a, x), th.term(uf, y));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_arrays && ff.has_uf && ff.has_int);
        CHECK(ff.infer_logic().name() == "QF_AUFLIA");
    }

    // 5. Quantified Real with UF -> UFLRA
    {
        TermVariable* qv = th.create_term_variable("q", rs);
        Term* body = th.term(th.get_function(smtlib::GEQ, r2), qv, rx);
        Term* qf = th.forall(std::array<TermVariable*, 1>{qv}, body);
        std::array<Term*, 1> as{qf};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_quant && ff.has_real && !ff.has_int && !ff.has_nonlinear_arith());
        CHECK(ff.infer_logic().name() == "LRA");
    }

    // 6. Pure BitVec -> QF_BV; explicit logic is preserved by resolve_effective_logic
    {
        Term* t = th.mk_eq(bv, th.bitvec_const(BigInt(7), 8));
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.has_bv && !ff.has_non_bv_fp_theory());
        CHECK(ff.infer_logic().name() == "QF_BV");

        Logics all_lg = Logics::all_logic();
        Logics qf_aufbv = Logics::value_of("QF_AUFBV");
        CHECK(ff.resolve_effective_logic(nullptr).name() == "QF_BV");
        CHECK(ff.resolve_effective_logic(&all_lg).name() == "QF_BV");
        CHECK(ff.resolve_effective_logic(&qf_aufbv).name() == "QF_AUFBV");
    }

    // 7. Pure Bool -> QF_SAT
    {
        Term* b = th.term(th.declare_fun("pb", {}, bs));
        std::array<Term*, 1> as{b};
        FormulaFeatures ff = scan_formula_features(as);
        CHECK(ff.infer_logic().name() == "QF_SAT");
    }

    // 8. Truncated walk fails safe to ALL
    {
        Term* t = th.mk_eq(x, y);
        std::array<Term*, 1> as{t};
        FormulaFeatures ff = scan_formula_features(as, {}, 0);
        CHECK(ff.truncated);
        CHECK(ff.infer_logic().name() == "ALL");
    }

    std::cout << "[PASS] test_formula_features_inference\n";
    ++g_passed;
}

static void test_nl_patching_and_candidate_icp() {
#ifdef HELIX_HAS_LIBPOLY
    // 1. Standalone CandidateIcp: linear + quadratic chain contraction + minimal DAG origins.
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(false);
        uint32_t y = icp.add_var(false);
        uint32_t z = icp.add_var(false);
        uint32_t w = icp.add_var(false);

        CHECK(icp.set_initial_lower(x, Rational::value_of(1, 1), false, 10));
        CHECK(icp.set_initial_upper(x, Rational::value_of(2, 1), false, 11));
        CHECK(icp.set_initial_lower(w, Rational::zero(), false, 99)); // unrelated

        // y - 2*x - 1 = 0  (origin 12)
        IcpPoly p_y;
        p_y.terms.push_back({BigInt(1), {{y, 1}}});
        p_y.terms.push_back({BigInt(-2), {{x, 1}}});
        p_y.terms.push_back({BigInt(-1), {}});
        CHECK(icp.add_constraint(p_y, IcpRel::EQ, 12));

        // z - y^2 - 1 = 0  (origin 13)
        IcpPoly p_z;
        p_z.terms.push_back({BigInt(1), {{z, 1}}});
        p_z.terms.push_back({BigInt(-1), {{y, 2}}});
        p_z.terms.push_back({BigInt(-1), {}});
        CHECK(icp.add_constraint(p_z, IcpRel::EQ, 13));

        CHECK(icp.propagate());
        CHECK(!icp.has_conflict());
        CHECK(icp.lo_improved(y) && icp.hi_improved(y));
        CHECK(icp.interval(y).lo == Rational::value_of(3, 1));
        CHECK(icp.interval(y).hi == Rational::value_of(5, 1));
        CHECK(icp.lo_improved(z) && icp.hi_improved(z));
        CHECK(icp.interval(z).lo == Rational::value_of(10, 1));
        CHECK(icp.interval(z).hi == Rational::value_of(26, 1));

        std::vector<int32_t> z_lo_origins;
        CHECK(icp.collect_lo_origins(z, z_lo_origins, 16));
        auto has_origin = [&](int32_t id) {
            return std::find(z_lo_origins.begin(), z_lo_origins.end(), id) != z_lo_origins.end();
        };
        CHECK(has_origin(10) && has_origin(12) && has_origin(13));
        CHECK(!has_origin(99)); // unrelated constraint excluded!
    }

    // 2. Standalone CandidateIcp: unbounded even-power refutation on round 0 with exact origin.
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(false);
        uint32_t y = icp.add_var(false);
        uint32_t z = icp.add_var(false);
        CHECK(icp.set_initial_lower(z, Rational::value_of(5, 1), false, 77));

        IcpPoly p;
        p.terms.push_back({BigInt(1), {{x, 2}}});
        p.terms.push_back({BigInt(1), {{y, 2}}});
        p.terms.push_back({BigInt(1), {}});
        bool ok = icp.add_constraint(p, IcpRel::LE, 42);
        if (ok) icp.propagate();
        CHECK(icp.has_conflict());
        CHECK(icp.conflict_origins().size() == 1 && icp.conflict_origins()[0] == 42);
    }

    // 3. Standalone CandidateIcp: quadratic circle contraction x^2 + y^2 - 4 <= 0 -> x,y in [-2, 2].
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(false);
        uint32_t y = icp.add_var(false);
        IcpPoly p;
        p.terms.push_back({BigInt(1), {{x, 2}}});
        p.terms.push_back({BigInt(1), {{y, 2}}});
        p.terms.push_back({BigInt(-4), {}});
        CHECK(icp.add_constraint(p, IcpRel::LE, 20));
        CHECK(icp.propagate());
        CHECK(!icp.has_conflict());
        CHECK(icp.interval(x).has_lo && icp.interval(x).lo == Rational::value_of(-2, 1));
        CHECK(icp.interval(x).has_hi && icp.interval(x).hi == Rational::value_of(2, 1));
        CHECK(icp.interval(y).has_lo && icp.interval(y).lo == Rational::value_of(-2, 1));
        CHECK(icp.interval(y).has_hi && icp.interval(y).hi == Rational::value_of(2, 1));
    }

    // 4. Standalone CandidateIcp: integer tightening (x > 0, x^2 <= 2 -> x == 1) & strict emptiness.
    {
        using namespace helix::nl_icp;
        CandidateIcp icp;
        uint32_t x = icp.add_var(true);
        CHECK(icp.set_initial_lower(x, Rational::zero(), true, 1));
        IcpPoly p;
        p.terms.push_back({BigInt(1), {{x, 2}}});
        p.terms.push_back({BigInt(-2), {}});
        CHECK(icp.add_constraint(p, IcpRel::LE, 2));
        icp.propagate();
        CHECK(!icp.has_conflict());
        CHECK(icp.interval(x).is_point() && icp.interval(x).lo == Rational::one());

        CandidateIcp icp2;
        uint32_t a = icp2.add_var(false);
        CHECK(icp2.set_initial_lower(a, Rational::value_of(2, 1), false, 5));
        CHECK(!icp2.set_initial_upper(a, Rational::value_of(2, 1), true, 6));
        CHECK(icp2.has_conflict());
        CHECK(icp2.conflict_origins().size() == 2);
    }
#endif // HELIX_HAS_LIBPOLY

    // 5. End-to-end CDCL(T) model patching SAT tests (:mcsat off, :model-check-mode true).
    const std::vector<std::pair<std::string, std::string>> cdclt_opts = {
        {":mcsat", "off"}, {":produce-models", "true"}, {":model-check-mode", "true"}};

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (assert (= (* x y) z))
        (assert (>= x 2.0)) (assert (>= y 3.0)) (assert (>= z 10.0))
        (check-sat)
    )", cdclt_opts)) == "sat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NRA)
        (declare-const x Real)
        (assert (= (* x x) 4.0))
        (assert (< x 0.0))
        (check-sat)
    )", cdclt_opts)) == "sat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NIA)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (= (* x y) z))
        (assert (= (* x x) 9))
        (assert (not (= x 0)))
        (assert (>= y 2))
        (check-sat)
    )", cdclt_opts)) == "sat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_UFNRA)
        (declare-fun f (Real) Real)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (assert (= (* x y) z))
        (assert (= (f x) 1.0))
        (assert (not (= (f y) 1.0)))
        (check-sat)
    )", cdclt_opts)) == "sat");

    // 6. End-to-end CDCL(T) Candidate ICP UNSAT & incremental tests (:mcsat off).
    CHECK(trim(run_smt2(R"(
        (set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real)
        (assert (<= (+ (* x x) (* y y) 1.0) 0.0))
        (check-sat)
    )", cdclt_opts)) == "unsat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (assert (= y (+ (* x x) 1.0)))
        (assert (= z (+ (* y y) 1.0)))
        (assert (<= z 1.0))
        (check-sat)
    )", cdclt_opts)) == "unsat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real)
        (assert (<= (+ (* x x) (* y y)) 4.0))
        (assert (>= x 3.0))
        (check-sat)
    )", cdclt_opts)) == "unsat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NIA)
        (declare-const x Int) (declare-const y Int)
        (assert (<= (+ (* x x) (* y y)) 2))
        (assert (>= x 2))
        (check-sat)
    )", cdclt_opts)) == "unsat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_UFNRA)
        (declare-fun f (Real) Real)
        (declare-const a Real) (declare-const b Real)
        (assert (<= (+ (* (f a) (f a)) (* b b)) 4.0))
        (assert (>= (f a) 3.0))
        (check-sat)
    )", cdclt_opts)) == "unsat");

    CHECK(trim(run_smt2(R"(
        (set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real)
        (assert (<= (+ (* x x) (* y y)) 4.0))
        (push 1)
        (assert (>= x 3.0))
        (check-sat)
        (pop 1)
        (push 1)
        (assert (>= x 1.0))
        (assert (>= y 1.0))
        (check-sat)
        (pop 1)
    )", cdclt_opts)) == "unsat\nsat");

    // 7. Regression (smtfuzz UFNIA s418159): slack variable with >16 nonlinear summands
    //    must never fall through in run_candidate_icp with empty polynomial (0 <= -1).
    {
        auto timed_opts = cdclt_opts;
        timed_opts.emplace_back(":timeout", "800");
        const std::string res = trim(run_smt2(R"(
            (set-logic UFNIA)
            (declare-const i0 Int) (declare-const i4 Int) (declare-const i5 Int)
            (declare-const i6 Int) (declare-const i8 Int) (declare-const i9 Int)
            (declare-const i10 Int)
            (assert (> (* (* 84 (abs i5))
                          (* i10 (+ i8 i0 (* i5 5) (* i5 5) (+ i10 94 i6 5 i9)) i4)
                          i6 (- (+ i10 94 i6 5 i9)) (abs i5)) 40))
            (assert (>= (* i10 (+ i8 i0 (* i5 5) (* i5 5) (+ i10 94 i6 5 i9)) i4) (* i5 5)))
            (check-sat)
        )", timed_opts));
        CHECK(res != "unsat");
    }
    // Same scenario with an explicit pinned witness (must be sat, verified by model check).
    {
        const std::string res = trim(run_smt2(R"(
            (set-logic UFNIA)
            (declare-const i0 Int) (declare-const i4 Int) (declare-const i5 Int)
            (declare-const i6 Int) (declare-const i8 Int) (declare-const i9 Int)
            (declare-const i10 Int)
            (assert (= i0 86)) (assert (= i4 (- 2))) (assert (= i5 1))
            (assert (= i6 1)) (assert (= i8 (- 1))) (assert (= i9 0)) (assert (= i10 (- 110)))
            (assert (> (* (* 84 (abs i5))
                          (* i10 (+ i8 i0 (* i5 5) (* i5 5) (+ i10 94 i6 5 i9)) i4)
                          i6 (- (+ i10 94 i6 5 i9)) (abs i5)) 40))
            (assert (>= (* i10 (+ i8 i0 (* i5 5) (* i5 5) (+ i10 94 i6 5 i9)) i4) (* i5 5)))
            (check-sat)
        )", cdclt_opts));
        CHECK(res == "sat");
    }
    // 8. Standalone CandidateIcp: when conflict origins exceed max_conflict_origins,
    //    conflict_origins() must be cleared rather than truncated to an unsound subset.
    {
        using namespace helix::nl_icp;
        IcpConfig cfg;
        cfg.max_conflict_origins = 1;
        CandidateIcp icp(cfg);
        uint32_t x = icp.add_var(true);
        CHECK(icp.set_initial_lower(x, Rational::value_of(5, 1), false, 10));
        CHECK(!icp.set_initial_upper(x, Rational::value_of(2, 1), false, 20));
        CHECK(icp.has_conflict());
        CHECK(icp.conflict_origins().empty());
    }

    // Regression (yinyang C1 - P0 false-UNSAT shifting2): run_icp() interval multiplication
    // must keep endpoint closed when multiplied by closed zero: (3.0, 3.5) * [0, 0] = [0, 0].
    {
        const std::string shifting2 = R"(
            (set-logic QF_NIRA)
            (declare-fun pi () Real)
            (assert (and (< 3.0 pi) (< pi 3.5)))
            (declare-fun y () Real)
            (assert (and (< (- pi) y) (< y pi)))
            (declare-fun s () Int)
            (declare-fun z () Real)
            (assert (= (/ (to_real s) (* 2.0 pi (to_real s))) (+ y (* 2.0 pi (to_real s)))))
            (assert (and (< (- pi) z) (< z pi)))
            (assert (not (= z y)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(shifting2, {{":mcsat", "off"}, {":produce-proofs", "true"}, {":proof-check-mode", "true"}})) == "sat");
        CHECK(trim(run_smt2(R"(
            (set-logic QF_NIRA)
            (declare-fun pi () Real)
            (assert (and (< 3.0 pi) (< pi 3.5)))
            (declare-fun s () Int)
            (assert (= s 0))
            (assert (= (/ (to_real s) (* 2.0 pi (to_real s))) 0.0))
            (check-sat)
        )", {{":mcsat", "off"}, {":produce-proofs", "true"}})) == "sat");
    }

    // Regression (yinyang C3): QF_ALL proof mode must not falsely reject String theory when no strings exist.
    {
        const std::string qf_all_pf = R"(
            (set-logic QF_ALL)
            (declare-const a (Array Bool Bool))
            (assert (= (store a true false) (store a true false)))
            (assert (select a false))
            (check-sat)
        )";
        std::string r = trim(run_smt2(qf_all_pf, {{":produce-proofs", "true"}, {":proof-check-mode", "true"}}));
        CHECK(r == "sat");
    }

    // Regression (yinyang C7): (declare-sort Real 0) in QF_UF must not shadow built-in Real.
    {
        const std::string shadow_real = R"(
            (set-logic QF_UF)
            (declare-sort Real 0)
            (declare-fun g (Real Real) Real)
            (declare-fun a () Real)
            (declare-fun b () Real)
            (declare-fun c () Real)
            (declare-fun d () Real)
            (declare-fun x () Real)
            (declare-fun y () Real)
            (declare-fun k () Real)
            (assert (= x c)) (assert (= y d)) (assert (= a c)) (assert (= b d))
            (assert (not (= x k))) (assert (= (g a b) k))
            (check-sat)
        )";
        CHECK(trim(run_smt2(shadow_real, {{":model-check-mode", "true"}})) == "sat");
    }

    // Regression (yinyang C5/C6): multi-arg (div 0 0 0) and (mod ... 0) inside store.
    CHECK(trim(run_smt2("(assert (distinct 0 (mod 0 0))) (assert (not (= 0 (div 0 0 0)))) (check-sat)",
                        {{":mcsat", "off"}, {":model-check-mode", "true"}})) == "sat");
    CHECK(trim(run_smt2(R"(
        (set-logic QF_AUFNIA)
        (declare-const a (Array Int Int))
        (declare-const b (Array Int Int))
        (assert (= a ((as const (Array Int Int)) 0)))
        (assert (distinct b ((as const (Array Int Int)) 1)))
        (assert (= (store a 2 3) (store b 2 (mod 3 0))))
        (check-sat)
    )", {{":model-check-mode", "true"}})) == "sat");
    CHECK(trim(run_smt2(R"(
        (set-logic QF_ANIA)
        (declare-fun j () Int)
        (declare-fun v () Int)
        (declare-fun a () (Array Int Int))
        (declare-fun i () Int)
        (assert (and (< j i) (distinct v (select a j)) (= a (store (store a j v) (mod v 0) 0))))
        (check-sat)
    )", {{":model-check-mode", "true"}})) == "sat");

    std::cout << "[PASS] test_nl_patching_and_candidate_icp\n";
    ++g_passed;
}

int run_arith_dl_tests() {
    test_integrality_constraints();
    test_offset_equalities();
    test_diophantine_solver();
    test_diff_logic_and_transitive_prop();
    test_diff_logic_yices_parity();
    test_theory_aware_branching_option();
    test_nl_shared_terms_in_nelson_oppen();
    test_let_const_logic_validation_and_deep_define_fun();
    test_formula_features_inference();
    test_nl_patching_and_candidate_icp();
    std::cout << "All " << g_passed << " arith/difflogic tests passed!\n";
    return 0;
}
