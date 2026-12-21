#include "test_helpers.hpp"

#include "convert/core_preproc.hpp"
#include "convert/ite_flattener.hpp"
#include "dpll/bool_gate.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/theory.hpp"

#include <iostream>
#include <sstream>
#include <string>

using namespace helix;
using helix_test::run_smt2;
using helix_test::SilentLogger;
using helix_test::trim;

static int g_passed = 0;

static void test_truth_table3() {
    auto lit = TruthTable3::encode_lit;
    TruthTable3 axx = TruthTable3::make_and2(lit(2, false), lit(2, false));
    CHECK(axx.is_unary());
    CHECK(axx.to_encoded_lit() == lit(2, false));

    TruthTable3 axnx = TruthTable3::make_and2(lit(3, false), lit(3, true));
    CHECK(axnx.is_const());
    CHECK(!axnx.const_val());

    TruthTable3 oxnx = TruthTable3::make_or2(lit(3, false), lit(3, true));
    CHECK(oxnx.is_const());
    CHECK(oxnx.const_val());

    TruthTable3 ite_same = TruthTable3::make_ite(lit(0, false), lit(5, true), lit(5, true));
    CHECK(ite_same.is_unary());
    CHECK(ite_same.to_encoded_lit() == lit(5, true));

    TruthTable3 g = TruthTable3::make_and2(lit(1, false), lit(2, false));
    TruthTable3 f = TruthTable3::make_xor2(lit(1, false), lit(10, false));
    TruthTable3 out;
    CHECK(f.label[0] == 1 && f.label[1] == 10);
    CHECK(TruthTable3::compose_right(f, g, out));
    for (int x = 0; x <= 1; ++x) {
        for (int y = 0; y <= 1; ++y) {
            bool expected = ((x & y) ^ x) != 0;
            CHECK(out.eval(x != 0, y != 0, false) == expected);
        }
    }

    TruthTable3 gl = TruthTable3::make_and2(lit(0, false), lit(2, false));
    TruthTable3 fl = TruthTable3::make_xor2(lit(0, false), lit(5, false));
    TruthTable3 outl;
    CHECK(fl.label[0] == 0 && fl.label[1] == 5);
    CHECK(TruthTable3::compose_left(fl, gl, outl));
    for (int a = 0; a <= 1; ++a) {
        for (int b = 0; b <= 1; ++b) {
            for (int c = 0; c <= 1; ++c) {
                CHECK(outl.eval(a != 0, b != 0, c != 0) == (((a & b) ^ c) != 0));
            }
        }
    }

    TruthTable3 g1 = TruthTable3::make_and2(lit(1, false), lit(2, false));
    TruthTable3 h1 = TruthTable3::make_and2(lit(2, false), lit(3, false));
    TruthTable3 f1 = TruthTable3::make_or2(lit(10, false), lit(11, false));
    TruthTable3 out2;
    CHECK(TruthTable3::compose_both(f1, g1, h1, out2));
    for (int a = 0; a <= 1; ++a) {
        for (int b = 0; b <= 1; ++b) {
            for (int c = 0; c <= 1; ++c) {
                CHECK(out2.eval(a != 0, b != 0, c != 0) == (((a & b) | (b & c)) != 0));
            }
        }
    }

    TruthTable3 h2 = TruthTable3::make_and2(lit(4, false), lit(3, false));
    CHECK(!TruthTable3::compose_both(f1, g1, h2, out2));

    std::cout << "[PASS] test_truth_table3\n";
    ++g_passed;
}

static void test_dpll_binary_watches_and_pop() {
    SilentLogger log;
    Theory th;
    th.set_logic(Logics::value_of("QF_UF"));
    DPLLEngine eng(th, log);
    auto* a = eng.create_bool_var();
    auto* b = eng.create_bool_var();
    auto* c = eng.create_bool_var();
    auto* d = eng.create_bool_var();

    eng.add_formula_clause({a->get_neg_lit(), b->get_pos_lit()});
    eng.add_formula_clause({b->get_neg_lit(), c->get_pos_lit()});
    eng.add_formula_clause({c->get_neg_lit(), d->get_pos_lit()});

    eng.push();
    eng.add_formula_clause({a->get_pos_lit()});
    eng.add_formula_clause({d->get_neg_lit()});
    CHECK(!eng.solve());
    eng.pop(1);

    eng.push();
    eng.add_formula_clause({a->get_pos_lit()});
    CHECK(eng.solve());
    CHECK(eng.is_true(d->get_pos_lit()));
    eng.pop(1);

    eng.set_partial_restarts(false);
    CHECK(!eng.partial_restarts());
    eng.set_partial_restarts(true);
    CHECK(eng.partial_restarts());
    CHECK(eng.solve());

    std::cout << "[PASS] test_dpll_binary_watches_and_pop\n";
    ++g_passed;
}

static void test_dpll_partial_restart_and_used_times() {
    std::ostringstream smt;
    smt << "(set-logic QF_UF)\n";
    for (int p = 0; p < 5; ++p) {
        for (int h = 0; h < 4; ++h) {
            smt << "(declare-const x_" << p << "_" << h << " Bool)\n";
        }
    }
    for (int p = 0; p < 5; ++p) {
        smt << "(assert (or";
        for (int h = 0; h < 4; ++h) smt << " x_" << p << "_" << h;
        smt << "))\n";
    }
    for (int h = 0; h < 4; ++h) {
        for (int p1 = 0; p1 < 5; ++p1) {
            for (int p2 = p1 + 1; p2 < 5; ++p2) {
                smt << "(assert (or (not x_" << p1 << "_" << h << ") (not x_" << p2 << "_" << h << ")))\n";
            }
        }
    }
    smt << "(check-sat)\n";
    CHECK(trim(run_smt2(smt.str(), {{":partial-restarts", "true"}})) == "unsat");
    CHECK(trim(run_smt2(smt.str(), {{":partial-restarts", "false"}})) == "unsat");
    CHECK(trim(run_smt2("(set-option :produce-proofs true)\n(set-option :proof-check-mode true)\n" + smt.str())) == "unsat");

    std::cout << "[PASS] test_dpll_partial_restart_and_used_times\n";
    ++g_passed;
}

static void test_core_preproc() {
    // EPartition meet/join + factor_common_conjuncts + SharedTermMap
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_UF"));
        th.declare_sort("U", 0);
        Sort* U = th.get_sort("U");
        Term* a = th.term(th.declare_fun("a", {}, U));
        Term* b = th.term(th.declare_fun("b", {}, U));
        Term* c = th.term(th.declare_fun("c", {}, U));
        Term* d = th.term(th.declare_fun("d", {}, U));

        auto p1 = EPartition::meet(EPartition::make_eq(a, b), EPartition::make_eq(b, c));
        auto p2 = EPartition::make_eq(a, c);
        auto j = EPartition::join(p1, p2);
        CHECK(j.classes.size() == 1 && j.classes[0].size() == 2);

        Term* f_or = th.mk_or(
            th.mk_and(th.mk_eq(a, b), th.mk_eq(b, c)),
            th.mk_and(th.mk_eq(a, c), th.mk_eq(c, d)));
        auto eqs = learn_implied_equalities(th, {f_or});
        CHECK(eqs.size() == 1);

        Sort* u1[1] = {U};
        Term* fp_a = th.term(th.declare_fun("P", u1, th.bool_sort()), a);
        Term* fp_b = th.term(th.declare_fun("Q", u1, th.bool_sort()), b);
        Term* shared_and = th.mk_and(fp_a, th.mk_or(fp_a, fp_b));
        SharedTermMap sm;
        sm.add_term(shared_and);
        CHECK(sm.is_shared(fp_a));
        CHECK(!sm.is_shared(fp_b));

        Term* common = th.mk_and(fp_a, fp_b);
        Term* r_or = th.mk_or(common, th.mk_and(fp_a, th.mk_not(fp_b)));
        CHECK(factor_common_conjuncts(th, r_or) != r_or);
    }

    // Conditional linear definitions + model check
    {
        const std::string smt = R"(
            (set-logic QF_LIA)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-const b1 Bool) (declare-const b2 Bool) (declare-const t Int)
            (assert (=> (and b1 b2) (= t 5)))
            (assert (=> (and b1 (not b2)) (= t 3)))
            (assert (=> (and (not b1) b2) (= t 2)))
            (assert (=> (and (not b1) (not b2)) (= t 0)))
            (assert (= t 5))
            (check-sat)
            (get-value (b1 b2 t))
        )";
        std::string out = run_smt2(smt, {{":core-preproc", "true"}});
        CHECK(out.find("sat") != std::string::npos && out.find("error") == std::string::npos);
        CHECK(out.find("true") != std::string::npos);

        const std::string unsat_smt = R"(
            (set-logic QF_LIA)
            (declare-const b1 Bool) (declare-const b2 Bool) (declare-const t Int)
            (assert (=> (and b1 b2) (= t 5)))
            (assert (=> (and b1 (not b2)) (= t 3)))
            (assert (=> (and (not b1) b2) (= t 2)))
            (assert (=> (and (not b1) (not b2)) (= t 0)))
            (assert (= t 4))
            (check-sat)
        )";
        CHECK(trim(run_smt2(unsat_smt, {{":core-preproc", "true"}})) == "unsat");
        CHECK(trim(run_smt2(unsat_smt, {{":core-preproc", "false"}})) == "unsat");
    }

    // Substitution elimination + model recovery
    {
        const std::string smt = R"(
            (set-logic QF_LIA)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-const x Int) (declare-const y Int) (declare-const z Int)
            (assert (= x (+ y 2))) (assert (= y (* 3 z))) (assert (= z 4))
            (check-sat)
            (get-value (x y z))
        )";
        std::string out = run_smt2(smt, {{":core-preproc", "true"}});
        CHECK(out.find("(x 14)") != std::string::npos);
        CHECK(out.find("(y 12)") != std::string::npos);
        CHECK(out.find("(z 4)") != std::string::npos);
    }

    // Symmetry breaking (positive invariant + negative non-invariant)
    {
        const std::string sym_unsat = R"(
            (set-logic QF_UF)
            (declare-sort C 0)
            (declare-const c0 C) (declare-const c1 C) (declare-const c2 C)
            (declare-const t0 C) (declare-const t1 C) (declare-const t2 C) (declare-const t3 C)
            (assert (distinct c0 c1 c2))
            (assert (distinct t0 t1 t2 t3))
            (assert (or (= t0 c0) (= t0 c1) (= t0 c2)))
            (assert (or (= t1 c0) (= t1 c1) (= t1 c2)))
            (assert (or (= t2 c0) (= t2 c1) (= t2 c2)))
            (assert (or (= t3 c0) (= t3 c1) (= t3 c2)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(sym_unsat, {{":symmetry-breaking", "true"}})) == "unsat");

        const std::string non_sym_sat = R"(
            (set-logic QF_UF)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-sort C 0)
            (declare-const c0 C) (declare-const c1 C) (declare-const c2 C)
            (declare-const t0 C) (declare-const t1 C)
            (assert (distinct c0 c1 c2))
            (assert (or (= t0 c0) (= t0 c1) (= t0 c2)))
            (assert (or (= t1 c0) (= t1 c1) (= t1 c2)))
            (assert (= t0 c2)) (assert (= t1 c1))
            (check-sat)
        )";
        CHECK(trim(run_smt2(non_sym_sat, {{":symmetry-breaking", "true"}})) == "sat");
    }

    // Nested ITE flattener + negative-divisor Euclidean div/mod
    {
        const std::string ite_smt = R"(
            (set-logic QF_LIA)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-const a Bool) (declare-const b Bool) (declare-const x Int)
            (assert (= x (ite a (ite b 10 (ite a 20 99)) (ite a 88 30))))
            (assert (= x 20))
            (check-sat)
            (get-value (a b x))
        )";
        std::string out = run_smt2(ite_smt, {{":ite-flattening", "true"}});
        CHECK(out.find("(a true)") != std::string::npos);
        CHECK(out.find("(b false)") != std::string::npos);
        CHECK(out.find("(x 20)") != std::string::npos);

        const std::string div_neg = R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (or (distinct (div x (- 3)) (- (div x 3)))
                        (distinct (mod x (- 3)) (mod x 3))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(div_neg)) == "unsat");
    }

    std::cout << "[PASS] test_core_preproc\n";
    ++g_passed;
}

static void test_clausifier_gate_cache() {
    using namespace helix;
    SilentLogger log;
    Theory th(Logics::value_of("QF_UF"));
    DPLLEngine eng(th, log);
    CClosure cc(eng);
    ArrayTheory arr(cc);
    DataTypeTheory dt(cc);
    LinArSolve linar(eng, &cc);
    Clausifier cl(eng, cc, arr, dt, linar);

    Sort* b = th.bool_sort();
    Term* a = th.term(th.declare_fun("a", {}, b));
    Term* x = th.term(th.declare_fun("x", {}, b));
    Term* c = th.term(th.declare_fun("c", {}, b));

    Literal l_and1 = cl.to_literal(th.mk_and(a, x));
    Literal l_and2 = cl.to_literal(th.mk_and(x, a));
    Literal l_or_dm = cl.to_literal(th.mk_or(th.mk_not(a), th.mk_not(x)));
    Literal l_imp_dm = cl.to_literal(th.mk_implies(a, th.mk_not(x)));
    CHECK(l_and1 == l_and2);
    CHECK(l_and1 == l_or_dm.negate());
    CHECK(l_and1 == l_imp_dm.negate());
    CHECK(cl.gate_cache_hits() >= 3);

    Literal l_xor1 = cl.to_literal(th.mk_xor(a, x));
    Literal l_xor2 = cl.to_literal(th.mk_xor(x, a));
    Literal l_xor3 = cl.to_literal(th.mk_xor(th.mk_not(a), th.mk_not(x)));
    CHECK(l_xor1 == l_xor2);
    CHECK(l_xor1 == l_xor3);

    // Self-branch ITE simplification: (ite c a (not c)) == (or (not c) a)
    Literal l_ite_sc = cl.to_literal(th.mk_ite(c, a, th.mk_not(c)));
    Literal l_or_sc = cl.to_literal(th.mk_or(th.mk_not(c), a));
    CHECK(l_ite_sc == l_or_sc);

    // Push/pop restores gate cache cleanly and stays sound
    cl.push();
    eng.push();
    Literal l_pop_and = cl.to_literal(th.mk_and(a, c));
    CHECK(!l_pop_and.is_null());
    cl.pop();
    eng.pop(1);
    Literal l_after_pop = cl.to_literal(th.mk_and(c, a));
    CHECK(!l_after_pop.is_null());

    // End-to-end SMT-LIB check for ITE self-branch identity: (ite c a (not c)) != (or (not c) a) is UNSAT
    const std::string ite_id = R"(
        (set-logic QF_UF)
        (declare-const c Bool)
        (declare-const a Bool)
        (assert (distinct (ite c a (not c)) (or (not c) a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ite_id)) == "unsat");

    // End-to-end: proof mode disables GateCache cleanly
    {
        DPLLEngine peng(th, log);
        peng.set_produce_proofs(true);
        CClosure pcc(peng);
        ArrayTheory parr(pcc);
        DataTypeTheory pdt(pcc);
        LinArSolve plinar(peng, &pcc);
        Clausifier pcl(peng, pcc, parr, pdt, plinar);
        (void)pcl.to_literal(th.mk_and(a, x));
        (void)pcl.to_literal(th.mk_and(x, a));
        CHECK(pcl.gate_cache_hits() == 0);
    }

    std::cout << "[PASS] test_clausifier_gate_cache\n";
    ++g_passed;
}

static void test_dpll_unsat_core_minimization() {
    // Regression: recursive learnt-clause minimization must merge level-0 core_ids
    // so level-0 unit assertions required by dropped literals stay in the unsat core.
    const std::string smt = R"(
        (set-option :produce-unsat-cores true)
        (set-logic ALL)
        (declare-const b2 Bool)
        (declare-const x1_7 (_ BitVec 1))
        (declare-const x33_6 (_ BitVec 33))
        (assert (! (bvsle (bvxnor x1_7 x1_7) (bvurem (_ bv1 1) (_ bv1 1))) :named c0))
        (assert (! (bvslt (bvsrem (ite b2 x33_6 x33_6) (ite b2 x33_6 x33_6))
                          (bvsub (bvashr x33_6 x33_6) (bvudiv x33_6 x33_6))) :named c2))
        (assert (! (distinct ((_ rotate_left 21) x33_6) x33_6) :named c3))
        (check-sat)
        (get-unsat-core)
    )";
    std::string out = run_smt2(smt);
    CHECK(out.find("unsat") != std::string::npos);
    CHECK(out.find("c2") != std::string::npos);
    CHECK(out.find("c3") != std::string::npos);

    std::cout << "[PASS] test_dpll_unsat_core_minimization\n";
    ++g_passed;
}

static void test_bool_eq_cc_lifted_proof() {
    struct CaptureLogger : public helix::LogProxy {
        std::vector<std::string> errors;
        void log(int level, const std::string& msg) override {
            if (level <= helix::LogProxy::LOGLEVEL_ERROR) errors.push_back(msg);
        }
    };
    auto check_proof_clean = [](const std::string& smt) {
        CaptureLogger log;
        helix::OptionMap options(log, false);
        options.set(":print-success", false);
        options.set(":produce-proofs", true);
        options.set(":proof-check-mode", true);
        helix::HelixSolver solver(options);
        std::ostringstream out;
        helix::SMTLIB2Parser parser(solver, options, out);
        parser.parse_string(smt);
        CHECK(trim(out.str()) == "unsat");
        CHECK(log.errors.empty());
    };

    // Regression (Iter 76 CHK_ABV_noinc_seed300076001558): assert_neg Bool equality
    // with a select-over-store whose index contains a lifted mod/@div aux term.
    check_proof_clean(R"(
        (set-logic ABV)
        (declare-const a (Array (_ BitVec 8) Bool))
        (declare-const x (_ BitVec 8))
        (declare-const b Bool)
        (declare-const c Bool)
        (assert (= b c))
        (assert (not (= (select (store a (bvmul x x) b) (bvmul x x)) c)))
        (check-sat)
    )");

    // Symmetric assert_pos + assert_neg Bool equality with lifted (mod x 5).
    check_proof_clean(R"(
        (set-logic QF_AUFLIA)
        (declare-const a (Array Int Bool))
        (declare-const x Int)
        (declare-const b Bool)
        (declare-const c Bool)
        (assert (= (select (store a (mod x 5) b) (mod x 5)) c))
        (assert (not (= b c)))
        (check-sat)
    )");

    std::cout << "[PASS] test_bool_eq_cc_lifted_proof\n";
    ++g_passed;
}

int main() {
    test_truth_table3();
    test_dpll_binary_watches_and_pop();
    test_dpll_partial_restart_and_used_times();
    test_core_preproc();
    test_clausifier_gate_cache();
    test_dpll_unsat_core_minimization();
    test_bool_eq_cc_lifted_proof();
    std::cout << "All " << g_passed << " dpll/preproc tests passed!\n";
    return 0;
}
