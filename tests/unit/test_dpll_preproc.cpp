#include "test_helpers.hpp"

#include "convert/core_preproc.hpp"
#include "convert/ite_flattener.hpp"
#include "dpll/bool_gate.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/nl/nia_bv_approx.hpp"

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

    // Nullary ADT constructors must never be eliminated as uninterpreted constants
    {
        Theory th;
        th.set_logic(Logics::value_of("QF_UFDT"));
        SortSymbol* enum_sym = th.declare_datatype_symbol("Enum2", 0);
        Sort* enum_s = th.get_sort(enum_sym, {}, {});
        std::vector<DataTypeConstructor> e_ctors(3);
        e_ctors[0].name = "D0";
        e_ctors[1].name = "D1";
        e_ctors[2].name = "D2";
        th.register_datatype_constructors(enum_sym, {}, std::move(e_ctors));
        Term* d0 = th.term(th.instantiate_dt_constructor(enum_sym, 0, {}));
        Term* d1 = th.term(th.instantiate_dt_constructor(enum_sym, 1, {}));
        Term* d2 = th.term(th.instantiate_dt_constructor(enum_sym, 2, {}));
        Term* k = th.term(th.declare_fun("k", {}, enum_s));

        SortSymbol* nat_sym = th.declare_datatype_symbol("Nat", 0);
        Sort* nat_s = th.get_sort(nat_sym, {}, {});
        std::vector<DataTypeConstructor> n_ctors(2);
        n_ctors[0].name = "zero";
        n_ctors[1].name = "succ";
        n_ctors[1].selectors = {"pred"};
        n_ctors[1].selector_sorts = {nat_s};
        th.register_datatype_constructors(nat_sym, {}, std::move(n_ctors));
        Term* zero = th.term(th.instantiate_dt_constructor(nat_sym, 0, {}));
        FunctionSymbol* succ = th.instantiate_dt_constructor(nat_sym, 1, {});
        Term* a = th.term(th.declare_fun("a", {}, nat_s));

        // Direct API check: (= D2 D0) and (= (succ a) zero) must not be eliminated.
        std::vector<Term*> direct_asserts = {
            th.mk_eq(d2, d0),
            th.mk_eq(th.term(succ, a), zero),
        };
        std::vector<std::pair<Term*, Term*>> defs;
        CHECK(!apply_core_subst(th, direct_asserts, defs));
        CHECK(defs.empty());
        CHECK(direct_asserts.size() == 2);

        // Substituting a free constant k := D0 while preserving conflict (= D0 D1).
        std::vector<Term*> conflict_asserts = {th.mk_eq(k, d0), th.mk_eq(k, d1)};
        std::vector<std::pair<Term*, Term*>> k_defs;
        CHECK(apply_core_subst(th, conflict_asserts, k_defs));
        CHECK(k_defs.size() == 1 && k_defs[0].first == k && k_defs[0].second == d0);
        CHECK(conflict_asserts.size() == 1);

        // End-to-end QF_UFDT / UFDT soundness, model check, and unsat-core regressions
        const std::string enum_unsat = R"(
            (set-logic UFDT)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-datatype Enum1 ((E0) (E1) (E2) (E3) (E4)))
            (declare-datatype Enum2 ((D0) (D1) (D2) (D3)))
            (declare-const k_Enum2_1 Enum2)
            (declare-fun f1 (Enum2 Enum2) Enum2)
            (assert (= D2 D0))
            (assert (not (= E3 E2)))
            (assert (not (not (= D0 (f1 k_Enum2_1 D1)))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(enum_unsat, {{":core-preproc", "true"}})) == "unsat");

        const std::string enum_sat_mc = R"(
            (set-logic UFDT)
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (declare-datatype Enum1 ((E0) (E1)))
            (declare-datatype Enum2 ((D0) (D1) (D2)))
            (declare-const k_Enum1_0 Enum1)
            (declare-const k_Enum2_0 Enum2)
            (declare-fun f0 (Enum2 Enum2) Enum2)
            (declare-fun f2 (Enum1 Enum1) Enum1)
            (declare-fun P0 (Enum1 Enum2) Bool)
            (declare-fun P1 (Enum1) Bool)
            (assert (not (P1 E1)))
            (assert (forall ((x0 Enum1)) (or (P1 k_Enum1_0) (not (P0 k_Enum1_0 D2)))))
            (assert (not (= (f2 E1 E0) (f2 E0 E1))))
            (assert (forall ((x0 Enum2)) (= (f0 k_Enum2_0 D0) D1)))
            (check-sat)
        )";
        std::string mc_out = run_smt2(enum_sat_mc, {{":core-preproc", "true"}});
        CHECK(trim(mc_out) == "sat");
        CHECK(mc_out.find("ERROR") == std::string::npos && mc_out.find("(error") == std::string::npos);

        const std::string nat_uc = R"(
            (set-logic UFDT)
            (set-option :produce-unsat-cores true)
            (set-option :unsat-core-check-mode true)
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (declare-const a Nat)
            (assert (! (not (not (= (succ a) zero))) :named ax_6))
            (check-sat)
            (get-unsat-core)
        )";
        std::string uc_out = run_smt2(nat_uc, {{":core-preproc", "true"}});
        CHECK(uc_out.find("unsat") != std::string::npos);
        CHECK(uc_out.find("ax_6") != std::string::npos);
        CHECK(uc_out.find("ERROR") == std::string::npos && uc_out.find("(error") == std::string::npos);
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

static void test_pending_conflict_restart_regression() {
    // Regression (SMT-LIB QF_NIA STC_0816 / STC_0092 / leipzig term-PGdOdF):
    // When analyze_conflict produces a learnt clause whose asserting literal is already
    // false at bt (setting pending_conflict = learnt), triggering a restart on the same
    // conflict backtracked below bt and turned pending_conflict's false literals back to
    // undecided, causing level-0 analyze_conflict to falsely return unsat.
    const std::string stc_0816 = R"(
        (set-logic QF_NIA)
        (declare-fun x3 () Int)
        (declare-fun x2 () Int)
        (declare-fun x1 () Int)
        (assert (= 816 (+ (* x3 x3 x3) (* x2 x2 x2) (* x1 x1 x1))))
        (check-sat)
    )";
    std::string r1 = trim(run_smt2(stc_0816));
    CHECK(r1 != "unsat");
    CHECK(r1.find("(error") == std::string::npos);

    const std::string stc_0092 = R"(
        (set-logic QF_NIA)
        (declare-fun x3 () Int)
        (declare-fun x2 () Int)
        (declare-fun x1 () Int)
        (assert (= 92 (+ (* x3 x3 x3) (* x2 x2 x2) (* x1 x1 x1))))
        (check-sat)
    )";
    std::string r2 = trim(run_smt2(stc_0092));
    CHECK(r2 != "unsat");
    CHECK(r2.find("(error") == std::string::npos);

    const std::string leipzig = R"(
        (set-logic QF_NIA)
        (declare-fun x21 () Int) (assert (>= x21 0))
        (declare-fun x32 () Int) (assert (>= x32 0))
        (declare-fun x2 () Int)  (assert (<= 0 x2))
        (declare-fun x37 () Int) (assert (>= x37 0))
        (declare-fun x22 () Int) (assert (>= x22 0))
        (declare-fun x6 () Int)  (assert (>= x6 0))
        (declare-fun x39 () Int) (assert (<= 0 x39))
        (declare-fun x20 () Int) (assert (<= 0 x20))
        (declare-fun x38 () Int) (assert (>= x38 0))
        (declare-fun x26 () Int) (assert (>= x26 0))
        (declare-fun x4 () Int)  (assert (<= 0 x4))
        (declare-fun x16 () Int) (assert (<= 0 x16))
        (declare-fun x29 () Int) (assert (= (* x39 x16) x29))
        (declare-fun x27 () Int) (assert (= (+ x29 x4) x27))
        (declare-fun x33 () Int) (assert (= (* x20 x16) x33))
        (declare-fun x23 () Int) (assert (= x23 (* x4 x16)))
        (declare-fun x30 () Int) (assert (= (+ x4 x23) x30))
        (declare-fun x9 () Int)  (assert (= x9 (* x16 x16)))
        (declare-fun x12 () Int) (assert (= x12 (* x32 x38)))
        (declare-fun x15 () Int) (assert (= (+ x21 x12) x15))
        (declare-fun x13 () Int) (assert (= (* x32 x26) x13))
        (declare-fun x36 () Int) (assert (= x36 (* x39 x26)))
        (declare-fun x34 () Int) (assert (= x34 (+ x38 x36)))
        (declare-fun x10 () Int) (assert (= (* x26 x20) x10))
        (declare-fun x1 () Int)  (assert (= x1 (* x32 x27)))
        (declare-fun x11 () Int) (assert (= (+ x1 x21) x11))
        (declare-fun x28 () Int)
        (assert (<= x28 x13)) (assert (<= x32 x13))
        (assert (>= x15 x21)) (assert (>= x15 x11))
        (assert (= x28 (* x33 x32)))
        (declare-fun x14 () Int) (assert (= x14 (* x30 x6)))
        (declare-fun x19 () Int) (assert (= (+ x14 x22) x19))
        (declare-fun x8 () Int)
        (assert (<= 1 x20)) (assert (<= x2 x19))
        (assert (= (* x6 x9) x8)) (assert (<= x37 x8))
        (declare-fun x35 () Int) (assert (= x35 (* x20 x38)))
        (declare-fun x3 () Int)  (assert (= (+ x35 x39) x3))
        (declare-fun x5 () Int)  (assert (= x5 (* x20 x26)))
        (declare-fun x18 () Int) (assert (= x18 (* x10 x27)))
        (declare-fun x7 () Int)  (assert (= (+ x34 x18) x7))
        (declare-fun x24 () Int) (assert (= (* x33 x10) x24))
        (assert (>= x3 x7)) (assert (<= 1 x26)) (assert (>= x5 x24))
        (declare-fun x25 () Int) (assert (= x25 (* x9 x4)))
        (declare-fun x17 () Int) (assert (= x17 (+ x25 x30)))
        (declare-fun x31 () Int) (assert (<= x38 x17))
        (assert (or (< x21 x15) (> x15 x11) (> x19 x2)))
        (assert (= (* x9 x16) x31)) (assert (<= x26 x31))
        (check-sat)
    )";
    std::string r3 = trim(run_smt2(leipzig));
    CHECK(r3 != "unsat");
    CHECK(r3.find("(error") == std::string::npos);

    std::cout << "[PASS] test_pending_conflict_restart_regression\n";
    ++g_passed;
}

static void test_nia_bv_under_approx() {
    struct CaptureErrLog : helix::LogProxy {
        std::string errs;
        void log(int level, const std::string& msg) override {
            if (level <= helix::LogProxy::LOGLEVEL_ERROR) errs += msg + "\n";
        }
    };
    auto run_checked = [](const std::string& smt,
                          const std::vector<std::pair<std::string, std::string>>& opts = {}) {
        CaptureErrLog log;
        helix::OptionMap options(log, false);
        options.set(":print-success", false);
        for (const auto& [k, v] : opts) options.set_from_string(k, v);
        helix::HelixSolver solver(options);
        std::ostringstream out;
        helix::SMTLIB2Parser parser(solver, options, out);
        parser.parse_string(smt);
        CHECK(log.errs.empty());
        return trim(out.str());
    };

    // 1. Sum of three cubes with small solution: 92 = 4^3 + 3^3 + 1^3 (found directly via BV!)
    {
        std::string r = run_checked(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_NIA)
            (declare-fun x1 () Int)
            (declare-fun x2 () Int)
            (declare-fun x3 () Int)
            (assert (= 92 (+ (* x1 x1 x1) (* x2 x2 x2) (* x3 x3 x3))))
            (check-sat)
        )");
        CHECK(r == "sat");
    }

    // 2. Signed product, abs, let, ite, distinct, Bool var, get-value & get-model
    {
        std::string r = run_checked(R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_NIA)
            (declare-fun x () Int)
            (declare-fun y () Int)
            (declare-fun b () Bool)
            (assert (< x 0))
            (assert (> y 0))
            (assert (= (* x y) (- 15)))
            (assert (let ((d (abs (- x y)))) (ite b (= d 8) (= d 16))))
            (assert (distinct x y 0))
            (check-sat)
            (get-value ((= (* x y) (- 15)) b))
        )");
        CHECK(r.rfind("sat\n", 0) == 0);
        CHECK(r.find("((= (* x y) (- 15)) true)") != std::string::npos);
    }

    // 3. Unsatisfiable QF_NIA falls back cleanly to main solver and returns unsat
    {
        std::string r = run_checked(R"(
            (set-logic QF_NIA)
            (declare-fun x () Int)
            (assert (= (* x x) (- 1)))
            (check-sat)
        )");
        CHECK(r == "unsat");
    }

    // 4. Direct solver API check on negative/nonneg bounds and unsupported ops (div/mod, QF_LIA)
    {
        Theory th(Logics::value_of("QF_NIA"));
        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        Term* x = th.term(th.declare_fun("x", {}, is));
        Term* y = th.term(th.declare_fun("y", {}, is));
        Term* mul = th.term(th.get_function(smtlib::MUL, i2), x, y);
        Term* eq = th.mk_eq(mul, th.numeral(12, is));
        Term* ge0 = th.term(th.get_function(smtlib::GEQ, i2), x, th.numeral(2, is));
        std::vector<Term*> as{eq, ge0};
        CHECK(nia::NiaBvApproxSolver::can_handle(th, as, {}));
        SilentLogger log;
        nia::NiaBvApproxSolver approx(th, log);
        CHECK(approx.solve(as, "cadical", 200) == nia::NiaBvResult::SAT);
        std::string err;
        CHECK(approx.check_assertions(as, err));

        Term* div_t = th.term(th.get_function(smtlib::DIV, i2), x, y);
        Term* bad = th.mk_eq(div_t, th.numeral(1, is));
        CHECK(!nia::NiaBvApproxSolver::can_handle(th, std::vector<Term*>{eq, bad}, {}));
        Term* lin = th.mk_eq(th.term(th.get_function(smtlib::PLUS, i2), x, y), th.numeral(5, is));
        CHECK(!nia::NiaBvApproxSolver::can_handle(th, std::vector<Term*>{lin}, {}));
    }

    // 5. Proof mode bypasses under-approx cleanly and still proves UNSAT
    {
        std::string r = run_checked(R"(
            (set-option :produce-proofs true)
            (set-option :proof-check-mode true)
            (set-logic QF_NIA)
            (declare-fun x () Int)
            (assert (= (* x x) (- 1)))
            (check-sat)
        )");
        CHECK(r == "unsat");
    }

    std::cout << "[PASS] test_nia_bv_under_approx\n";
    ++g_passed;
}

static void test_deep_implication_clause_minimization() {
    // Regression (SMT-LIB incremental QF_UFLRA cpachecker-bmc.Problem07_30):
    // Recursive Sörensson–Biere minimization in DPLLEngine::analyze_conflict
    // overflowed the stack on deep implication chains (SIGSEGV / ASAN stack-overflow).
    SilentLogger log;
    Theory th;
    th.set_logic(Logics::value_of("QF_UF"));
    DPLLEngine eng(th, log);
    constexpr int CHAIN = 25000;
    auto* p = eng.create_bool_var();
    std::vector<DPLLAtom*> chain;
    chain.reserve(CHAIN);
    for (int i = 0; i < CHAIN; ++i) chain.push_back(eng.create_bool_var());
    auto* q = eng.create_bool_var();
    auto* r = eng.create_bool_var();
    auto* s = eng.create_bool_var();
    // p => c_0 => c_1 => ... => c_{CHAIN-1}
    eng.add_formula_clause({p->get_neg_lit(), chain[0]->get_pos_lit()});
    for (int i = 1; i < CHAIN; ++i) {
        eng.add_formula_clause({chain[i - 1]->get_neg_lit(), chain[i]->get_pos_lit()});
    }
    // q => r, q => s, and (p & c_{CHAIN-1} & r & s) is false -> 1-UIP learnt = {~q, ~c_{CHAIN-1}, ~p}
    eng.add_formula_clause({q->get_neg_lit(), r->get_pos_lit()});
    eng.add_formula_clause({q->get_neg_lit(), s->get_pos_lit()});
    eng.add_formula_clause({p->get_neg_lit(), chain.back()->get_neg_lit(), r->get_neg_lit(), s->get_neg_lit()});
    // Assume p so p and the entire 25,000-node chain sit at level 1 before q is decided at level 2.
    eng.set_assumptions({p->get_pos_lit()});
    CHECK(eng.solve());
    CHECK(eng.is_true(p->get_pos_lit()));
    CHECK(eng.is_true(chain.back()->get_pos_lit()));
    CHECK(eng.is_false(q->get_pos_lit()));
    std::cout << "[PASS] test_deep_implication_clause_minimization\n";
    ++g_passed;
}

static void test_tidy_quantifiers() {
    using namespace helix;
    Theory th(Logics::value_of("UFLIA"));
    Sort* is = th.int_sort();
    Sort* bs = th.bool_sort();
    Sort* i1[1] = {is};
    Sort* i2[2] = {is, is};
    FunctionSymbol* P1 = th.declare_fun("P1", i1, bs);
    FunctionSymbol* P2 = th.declare_fun("P2", i2, bs);
    FunctionSymbol* Q1 = th.declare_fun("Q1", i1, bs);
    TermVariable* x = th.create_term_variable("x", is);
    TermVariable* y = th.create_term_variable("y", is);
    TermVariable* a = th.create_term_variable("a", is);
    TermVariable* b = th.create_term_variable("b", is);
    Term* c0 = th.numeral(0, is);

    auto v1 = [](TermVariable* p) { return std::array<TermVariable*, 1>{p}; };
    auto v2 = [](TermVariable* p, TermVariable* q) { return std::array<TermVariable*, 2>{p, q}; };

    // 1. qnt_rm_unused drops unused bound vars, and removes quantifier entirely when all unused.
    {
        auto xy = v2(x, y);
        auto vx = v1(x);
        std::vector<Term*> as{
            th.forall(xy, th.term(P1, x)),
            th.forall(vx, th.term(Q1, c0)),
        };
        CHECK(tidy_quantifiers(th, as));
        CHECK(as.size() == 2);
        CHECK(as[0]->is_quantified() && as[0]->as_quant()->variables().size() == 1);
        CHECK(as[1] == th.term(Q1, c0));
    }

    // 2. qnt_join merges adjacent same-polarity quantifiers, does NOT merge forall/exists,
    //    and handles shadowed variables cleanly without capture.
    {
        auto vx = v1(x);
        auto vy = v1(y);
        Term* nested_ff = th.forall(vx, th.forall(vy, th.term(P2, x, y)));
        Term* nested_fe = th.forall(vx, th.exists(vy, th.term(P2, x, y)));
        Term* shadowed_ff = th.forall(vx, th.forall(vx, th.term(P1, x)));
        std::vector<Term*> as{nested_ff, nested_fe, shadowed_ff};
        CHECK(tidy_quantifiers(th, as));
        CHECK(as.size() == 3);
        CHECK(as[0]->is_quantified() && as[0]->as_quant()->is_forall() &&
              as[0]->as_quant()->variables().size() == 2);
        CHECK(as[1]->is_quantified() && as[1]->as_quant()->is_forall() &&
              as[1]->as_quant()->variables().size() == 1 &&
              as[1]->as_quant()->subformula()->is_quantified() &&
              as[1]->as_quant()->subformula()->as_quant()->is_exists());
        CHECK(as[2]->is_quantified() && as[2]->as_quant()->is_forall() &&
              as[2]->as_quant()->variables().size() == 1 &&
              !as[2]->as_quant()->subformula()->is_quantified());
    }

    // 3. qnt_canon_rename alpha-canonicalizes in topological order and deduplicates assertions.
    {
        auto xy = v2(x, y);
        auto ab = v2(a, b);
        Term* f1 = th.forall(xy, th.term(P2, y, x));
        Term* f2 = th.forall(ab, th.term(P2, b, a));
        std::vector<Term*> as{f1, f2};
        CHECK(tidy_quantifiers(th, as));
        CHECK(as.size() == 1);
        CHECK(as[0]->is_quantified() && as[0]->as_quant()->variables().size() == 2);
        CHECK(as[0]->as_quant()->variables()[0]->name() == "@q0");
        CHECK(as[0]->as_quant()->variables()[1]->name() == "@q1");
    }

    // 4. :pattern annotations are preserved untouched.
    {
        auto vx = v1(x);
        Term* body = th.term(P1, x);
        Annotation pat{":pattern", std::vector<Term*>{body}};
        std::array<Annotation, 1> pats{pat};
        Term* ann_body = th.annotated_term(pats, body);
        Term* q_pat = th.forall(vx, ann_body);
        std::vector<Term*> as{q_pat};
        CHECK(!tidy_quantifiers(th, as));
        CHECK(as[0] == q_pat);
    }

    // 5. End-to-end SMT-LIB check: nested forall joining (unlocks MBQI) and alpha-dup dedup.
    CHECK(trim(run_smt2(R"(
        (set-logic LIA)
        (assert (forall ((x Int)) (forall ((y Int)) (>= (+ (* x x) (* y y)) 0))))
        (check-sat)
    )")) != "unsat");
    CHECK(trim(run_smt2(R"(
        (set-logic UFLIA)
        (declare-fun P (Int Int) Bool)
        (assert (forall ((x Int) (y Int)) (P y x)))
        (assert (forall ((a Int) (b Int)) (P b a)))
        (assert (not (P 3 7)))
        (check-sat)
    )")) == "unsat");
    CHECK(trim(run_smt2(R"(
        (set-logic UF)
        (declare-sort S 0)
        (declare-fun R (S S) Bool)
        (declare-const c S)
        (assert (forall ((x S)) (exists ((y S)) (R x y))))
        (assert (not (exists ((z S)) (R c z))))
        (check-sat)
    )")) == "unsat");

    std::cout << "[PASS] test_tidy_quantifiers\n";
    ++g_passed;
}

static void test_unconstrained_simp_and_models() {
    auto check_sat_model = [](const std::string& smt) {
        struct CapLogger : public LogProxy {
            std::string errs;
            void log(int lvl, const std::string& msg) override {
                if (lvl <= 1) errs += msg + "\n";
            }
        } cap_log;
        OptionMap opts(cap_log, false);
        opts.set(":print-success", false);
        opts.set(":produce-models", true);
        opts.set(":model-check-mode", true);
        std::ostringstream out;
        HelixSolver solver(opts);
        SMTLIB2Parser parser(solver, opts, out);
        parser.parse_string(smt + "\n(get-model)\n");
        std::string res = trim(out.str());
        auto nl = res.find('\n');
        std::string first = (nl == std::string::npos) ? res : trim(res.substr(0, nl));
        CHECK(first == "sat");
        CHECK(cap_log.errs.empty());
        CHECK(res.find("(error") == std::string::npos);
        // Ensure internal @unc symbols never leak into formatted models.
        CHECK(res.find("@unc") == std::string::npos);
    };

    // 1. 1024-bit bvudiv + single-occurrence UF + core_subst chaining (bvult2 pattern)
    check_sat_model(R"(
        (set-logic QF_AUFBVLIA)
        (declare-fun x0 () (_ BitVec 10)) (declare-fun x1 () (_ BitVec 10))
        (declare-fun v2 () Int) (declare-fun a2 (Int) (_ BitVec 1024))
        (declare-fun v3 () (_ BitVec 1024)) (declare-fun v4 () (_ BitVec 1024)) (declare-fun v5 () (_ BitVec 1024))
        (assert (= x0 (_ bv1022 10)))
        (assert (not (= (a2 (ite (bvult x0 x1) v2 6))
                        (bvudiv (bvudiv v4 v5) (bvudiv (bvudiv v3 v4) (bvudiv v3 v5))))))
        (check-sat)
    )");

    // 2. Non-root @unc for Int/Bool/BV/Array + odd bvmul modular inverse + extract/concat/shifts/divs
    check_sat_model(R"(
        (set-logic QF_AUFBVLIA)
        (declare-fun z () (_ BitVec 8)) (declare-fun x () (_ BitVec 8))
        (declare-fun a () (_ BitVec 4)) (declare-fun b () (_ BitVec 4))
        (declare-fun w () (_ BitVec 16))
        (declare-fun u1 () (_ BitVec 8)) (declare-fun v1 () (_ BitVec 8))
        (declare-fun u2 () (_ BitVec 8)) (declare-fun v2 () (_ BitVec 8))
        (declare-fun u3 () (_ BitVec 8)) (declare-fun v3 () (_ BitVec 8))
        (declare-fun u4 () (_ BitVec 8))
        (assert (= z (_ bv77 8)))
        (assert (= z (bvmul x (_ bv15 8))))
        (assert (= z (concat a b)))
        (assert (= z ((_ extract 11 4) w)))
        (assert (= z (bvudiv u1 v1)))
        (assert (= z (bvurem u2 v2)))
        (assert (= z (bvsmod u3 v3)))
        (assert (= z (bvxnor u4 (_ bv17 8))))
        (check-sat)
    )");

    // 3. Array select/store/distinct + Real mul/div/ite + core_subst referencing unc UF
    check_sat_model(R"(
        (set-logic QF_ALIA)
        (declare-fun A () (Array Int Int)) (declare-fun B () (Array Int Int))
        (declare-fun C () (Array Int Int)) (declare-fun v () Int) (declare-fun k () Int)
        (assert (= k 7))
        (assert (= (select A k) 123))
        (assert (= (store B k v) C))
        (assert (distinct C ((as const (Array Int Int)) 0)))
        (check-sat)
    )");
    check_sat_model(R"(
        (set-logic QF_UFLIA)
        (declare-fun f (Int) Int) (declare-fun x () Int) (declare-fun y () Int)
        (assert (= y (+ (f x) 3)))
        (assert (= y 20))
        (check-sat)
    )");
    check_sat_model(R"(
        (set-logic QF_LRA)
        (declare-fun r () Real) (declare-fun x () Real) (declare-fun y () Real)
        (declare-fun c () Bool) (declare-fun t () Real) (declare-fun w () Real)
        (assert (= r 9.0))
        (assert (= r (* x 3.0)))
        (assert (= r (/ y 2.0)))
        (assert (= r (ite c t 0.0)))
        (assert (< w r))
        (check-sat)
    )");

    // 4. Unsat preservation (must NOT over-simplify boundary BV comparisons or even bvmul)
    CHECK(trim(run_smt2(R"(
        (set-logic QF_AUFBVLIA)
        (declare-fun x0 () (_ BitVec 10)) (declare-fun x1 () (_ BitVec 10))
        (assert (bvugt x0 (_ bv1022 10)))
        (assert (bvult x0 x1))
        (check-sat)
    )")) == "unsat");
    CHECK(trim(run_smt2(R"(
        (set-logic QF_AUFBVLIA)
        (declare-fun x0 () (_ BitVec 10))
        (assert (= (bvmul x0 (_ bv2 10)) (_ bv1 10)))
        (check-sat)
    )")) == "unsat");

    // 5. Real division nonlinear solve (z3test 3127 pattern) and NIRA integer gap (arith4 pattern)
    CHECK(trim(run_smt2(R"(
        (set-logic ALL)
        (assert (not (forall ((a Real) (b Real)) (< b (/ 1.0 a) (/ 1.0 (- 2.0 a))))))
        (check-sat)
    )")) == "sat");
    CHECK(trim(run_smt2(R"(
        (set-logic QF_AUFNIRA)
        (declare-fun v1 () Int) (declare-fun v2 () Int)
        (declare-fun v3 () Int) (declare-fun v4 () Int)
        (declare-fun v5 () Real)
        (assert (= (to_real (* v1 v2)) (+ (to_real (* v3 v4)) v5)))
        (assert (< v5 1.0))
        (assert (> v5 0.0))
        (check-sat)
    )")) == "unsat");

    std::cout << "[PASS] test_unconstrained_simp_and_models\n";
    ++g_passed;
}

int run_dpll_preproc_tests() {
    test_truth_table3();
    test_dpll_binary_watches_and_pop();
    test_dpll_partial_restart_and_used_times();
    test_core_preproc();
    test_clausifier_gate_cache();
    test_dpll_unsat_core_minimization();
    test_bool_eq_cc_lifted_proof();
    test_pending_conflict_restart_regression();
    test_nia_bv_under_approx();
    test_deep_implication_clause_minimization();
    test_tidy_quantifiers();
    test_unconstrained_simp_and_models();
    std::cout << "All " << g_passed << " dpll/preproc tests passed!\n";
    return 0;
}
