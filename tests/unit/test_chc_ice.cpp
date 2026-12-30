#include "test_chc_helpers.hpp"

#include "chc/engines/ice/chc_ice.hpp"
#include "chc/engines/ice/chc_ice_internal.hpp"

namespace helix_chc_test {

void test_ice_data_hornsat_and_eval() {
    using namespace helix::chc::ice_detail;

    // 1. Horn-SAT legality check (`can_force`) and non-linear CEX reconstruction
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 1))
            (assert (P 2))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x) (P y) (= (+ x y) 3)) (P 3))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x) (P y) (= x 1) (= y 3)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        IceData data(static_cast<uint32_t>(prob.rels.size()));
        Sort* is = th.int_sort();
        SampleId s1 = data.intern_sample(0, {th.numeral(1, is)});
        SampleId s2 = data.intern_sample(0, {th.numeral(2, is)});
        SampleId s3 = data.intern_sample(0, {th.numeral(3, is)});
        SampleId s4 = data.intern_sample(0, {th.numeral(4, is)});

        // Add implication (s1 /\ s2 => s3) and goal (s1 /\ s3 => false) before facts
        CHECK(data.add_ground_rule(2, {s1, s2}, s3));
        CHECK(data.add_ground_rule(3, {s1, s3}, INVALID_SAMPLE));
        CHECK(data.propagate());
        CHECK(!data.is_unsat());

        // Forcing {s1, s2} positive triggers s3 positive -> violates (s1 /\ s3 => false) -> ILLEGAL!
        SampleId pair_12[2] = {s1, s2};
        CHECK_MSG(!data.can_force(pair_12, true), "Horn-SAT must reject forcing {s1, s2} positive");
        // Forcing {s1, s2} negative is legal
        CHECK_MSG(data.can_force(pair_12, false), "Horn-SAT must allow forcing {s1, s2} negative");
        // Forcing {s4} positive is legal
        SampleId single_4[1] = {s4};
        CHECK_MSG(data.can_force(single_4, true), "Horn-SAT must allow forcing unrelated s4 positive");

        // Sample degree: s3 appears on RHS of 2-body imp (+1/3) and LHS of 2-body neg (-1/2) => negative
        CHECK(data.sample_degree(s3) < 0.0);

        // Now add both base facts: P(1) and P(2) -> propagation derives contradiction!
        data.add_ground_rule(0, {}, s1);
        data.add_ground_rule(1, {}, s2);
        CHECK(!data.propagate());
        CHECK(data.is_unsat());

        // Reconstruct and verify exact non-linear CEX DAG!
        ChcCounterexample cex;
        CHECK_MSG(data.build_counterexample(prob, cex), "build_counterexample must succeed");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, cex, verr), "ICE CEX must verify: " + verr);
    }

    // 2. Concrete evaluator: Bool, Int (div/mod/neg), Real, ADT (testers, matching/mismatched selectors, short-circuit)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-datatypes ((IntList 0)) (((nil) (cons (hd Int) (tl IntList)))))
            (declare-fun R (Bool Int Real IntList) Bool)
            (assert (R true 0 0.0 nil))
            (assert (forall ((b Bool) (x Int) (r Real) (l IntList)) (=> (and (R b x r l) false) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        const RelSym& rel = prob.rels[0];
        TermVariable* vb = rel.canonical_params[0];
        TermVariable* vx = rel.canonical_params[1];
        TermVariable* vr = rel.canonical_params[2];
        TermVariable* vl = rel.canonical_params[3];

        Sort* is = th.int_sort();
        Sort* rs = th.real_sort();
        Sort* ls = vl->sort()->real_sort();
        SortSymbol* lsym = ls->symbol();
        FunctionSymbol* nil_f = th.instantiate_dt_constructor(lsym, 0, {});
        FunctionSymbol* cons_f = th.instantiate_dt_constructor(lsym, 1, {});
        FunctionSymbol* is_cons = th.instantiate_dt_tester(lsym, "cons", ls);
        FunctionSymbol* hd_f = th.instantiate_dt_selector(lsym, 1, 0, {});

        Term* nil_v = th.term(nil_f);
        Term* cons_5 = th.term(cons_f, th.numeral(5, is), nil_v);

        IceSample s_nil{0, 0, {th.true_term(), mk_numeric_const(th, Rational::value_of(-7), is),
                               mk_numeric_const(th, Rational::value_of(3, 2), rs), nil_v}};
        IceSample s_cons{1, 0, {th.false_term(), th.numeral(6, is),
                                mk_numeric_const(th, Rational::value_of(-1, 2), rs), cons_5}};

        // Bool
        CHECK(eval_qual_on_sample(th, rel, vb, s_nil) == std::optional<bool>(true));
        CHECK(eval_qual_on_sample(th, rel, vb, s_cons) == std::optional<bool>(false));

        // Int Euclidean mod: (-7 mod 2) == 1, (6 mod 2) == 0
        Sort* i2[2] = {is, is};
        Term* mod_eq_1 = th.mk_eq(th.term(th.get_function(smtlib::MOD, i2), vx, th.numeral(2, is)),
                                  th.numeral(1, is));
        CHECK(eval_qual_on_sample(th, rel, mod_eq_1, s_nil) == std::optional<bool>(true));
        CHECK(eval_qual_on_sample(th, rel, mod_eq_1, s_cons) == std::optional<bool>(false));

        // Real comparison: vr >= 1.0
        Sort* r2[2] = {rs, rs};
        Term* r_ge_1 = th.term(th.get_function(smtlib::GEQ, r2), vr, th.constant(Rational::one(), rs));
        CHECK(eval_qual_on_sample(th, rel, r_ge_1, s_nil) == std::optional<bool>(true));
        CHECK(eval_qual_on_sample(th, rel, r_ge_1, s_cons) == std::optional<bool>(false));

        // ADT tester & selector
        Term* tst_cons = th.term(is_cons, vl);
        CHECK(eval_qual_on_sample(th, rel, tst_cons, s_nil) == std::optional<bool>(false));
        CHECK(eval_qual_on_sample(th, rel, tst_cons, s_cons) == std::optional<bool>(true));

        Term* hd_gt_0 = th.term(th.get_function(smtlib::GT, i2), th.term(hd_f, vl), th.numeral(0, is));
        // Wrong-constructor selector on nil -> indeterminate (nullopt)
        CHECK(!eval_qual_on_sample(th, rel, hd_gt_0, s_nil).has_value());
        CHECK(eval_qual_on_sample(th, rel, hd_gt_0, s_cons) == std::optional<bool>(true));

        // Guarded conjunction short-circuits to false on nil!
        Term* guarded = th.mk_and(tst_cons, hd_gt_0);
        CHECK(eval_qual_on_sample(th, rel, guarded, s_nil) == std::optional<bool>(false));
        CHECK(eval_qual_on_sample(th, rel, guarded, s_cons) == std::optional<bool>(true));
    }

    std::cout << "[PASS] test_ice_data_hornsat_and_eval\n";
    ++g_passed;
}

void test_ice_engine_lia_nonlinear_disjunctive_mod_lra_bool_adt() {
    auto solve_ice = [](const std::string& smt2,
                        LBool expected,
                        const std::string& label,
                        bool preprocess = false,
                        int64_t timeout_ms = 5000) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);

        ChcSolver solver(th);
        solver.params().engine = "ice";
        solver.params().preprocess = preprocess;
        solver.params().verify_solution = true;
        solver.params().timeout_ms = timeout_ms;

        ChcSolveResult res = solver.solve_problem(prob);
        CHECK_MSG(res.status == expected,
                  label + ": expected " + std::string(lbool_to_string(expected)) +
                  ", got " + std::string(lbool_to_string(res.status)) +
                  " [" + res.reason_unknown + "]");
        if (expected == LBool::SAT || expected == LBool::UNSAT) {
            CHECK_MSG(res.stats.winning_engine == "ice" ||
                          (preprocess && res.stats.winning_engine == "preprocess"),
                      label + ": unexpected winning_engine=" + res.stats.winning_engine);
        }
        std::string verr;
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, res.solution, verr),
                      label + " verify_solution: " + verr);
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, res.cex, verr),
                      label + " verify_cex: " + verr);
        }
    };

    // 1. Classic McCarthy 91 (non-linear CHC, SAT): requires piecewise/disjunctive invariant!
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun mc91 (Int Int) Bool)
        (assert (forall ((n Int)) (=> (> n 100) (mc91 n (- n 10)))))
        (assert (forall ((n Int) (t Int) (r Int))
            (=> (and (<= n 100) (mc91 (+ n 11) t) (mc91 t r)) (mc91 n r))))
        (assert (forall ((n Int) (r Int))
            (=> (and (<= n 101) (mc91 n r) (distinct r 91)) false)))
    )", LBool::SAT, "ice_mc91_sat");

    // 2. Buggy McCarthy 91 (non-linear CHC, UNSAT, from catalia-main/rsc/unsat/mc_91.smt2)
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun mc91 (Int Int) Bool)
        (assert (forall ((n Int)) (=> (> n 100) (mc91 n (- n 10)))))
        (assert (forall ((n Int) (t Int) (r Int))
            (=> (and (<= n 100) (mc91 (+ n 11) t) (mc91 t r)) (mc91 n t))))
        (assert (forall ((m Int) (r Int))
            (=> (and (<= m 101) (mc91 m r) (> r 100)) false)))
    )", LBool::UNSAT, "ice_mc91_unsat");

    // 3. Disjunctive / two-mode invariant (Bool + Int, SAT): flag => x >= 0, !flag => x <= 0
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun Inv (Bool Int) Bool)
        (assert (Inv true 1))
        (assert (Inv false (- 1)))
        (assert (forall ((f Bool) (x Int))
            (=> (and (Inv f x) f) (Inv true (+ x 2)))))
        (assert (forall ((f Bool) (x Int))
            (=> (and (Inv f x) (not f)) (Inv false (- x 2)))))
        (assert (forall ((f Bool) (x Int))
            (=> (and (Inv f x) f (< x 0)) false)))
        (assert (forall ((f Bool) (x Int))
            (=> (and (Inv f x) (not f) (> x 0)) false)))
    )", LBool::SAT, "ice_disjunctive_bool_int_sat");

    // 4. Parity / mod invariant (SAT): even counter never becomes odd
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun Even (Int) Bool)
        (assert (Even 0))
        (assert (forall ((x Int)) (=> (Even x) (Even (+ x 2)))))
        (assert (forall ((x Int)) (=> (and (Even x) (= (mod x 2) 1)) false)))
    )", LBool::SAT, "ice_parity_mod_sat");

    // 5. Scaled linear relation (y = 2*x) testing IceSynth level-1 scaled synthesis (SAT)
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun Loop (Int Int) Bool)
        (assert (Loop 0 0))
        (assert (forall ((x Int) (y Int))
            (=> (Loop x y) (Loop (+ x 1) (+ y 2)))))
        (assert (forall ((x Int) (y Int))
            (=> (and (Loop x y) (distinct y (* 2 x))) false)))
    )", LBool::SAT, "ice_scaled_2x_sat");

    // 6. Multi-predicate linear chain (SAT and UNSAT)
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun A (Int Int) Bool)
        (declare-fun B (Int Int) Bool)
        (assert (A 0 0))
        (assert (forall ((x Int) (y Int)) (=> (and (A x y) (< x 10)) (A (+ x 1) (+ y 1)))))
        (assert (forall ((x Int) (y Int)) (=> (and (A x y) (>= x 10)) (B x y))))
        (assert (forall ((x Int) (y Int)) (=> (and (B x y) (> y 0)) (B (- x 1) (- y 1)))))
        (assert (forall ((x Int) (y Int)) (=> (and (B x y) (= y 0) (distinct x 0)) false)))
    )", LBool::SAT, "ice_two_phase_sat");

    solve_ice(R"(
        (set-logic HORN)
        (declare-fun A (Int) Bool)
        (declare-fun B (Int) Bool)
        (assert (A 0))
        (assert (forall ((x Int)) (=> (A x) (B (+ x 1)))))
        (assert (forall ((x Int)) (=> (B x) (A (+ x 1)))))
        (assert (forall ((x Int)) (=> (and (B x) (= x 5)) false)))
    )", LBool::UNSAT, "ice_mutual_rec_unsat");

    // 7. Pure Bool CHC (SAT and UNSAT)
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun S (Bool Bool) Bool)
        (assert (S true true))
        (assert (forall ((a Bool) (b Bool)) (=> (S a b) (S (not a) (not b)))))
        (assert (forall ((a Bool) (b Bool)) (=> (and (S a b) (distinct a b)) false)))
    )", LBool::SAT, "ice_pure_bool_sat");

    // 8. Real arithmetic (LRA, SAT and UNSAT)
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun R (Real Real) Bool)
        (assert (R 0.0 0.0))
        (assert (forall ((x Real) (y Real))
            (=> (and (R x y) (<= x 10.0)) (R (+ x 0.5) (+ y 1.0)))))
        (assert (forall ((x Real) (y Real))
            (=> (and (R x y) (> x y)) false)))
    )", LBool::SAT, "ice_lra_sat");

    solve_ice(R"(
        (set-logic HORN)
        (declare-fun R (Real) Bool)
        (assert (R 0.0))
        (assert (forall ((x Real)) (=> (R x) (R (+ x 0.5)))))
        (assert (forall ((x Real)) (=> (and (R x) (= x 1.5)) false)))
    )", LBool::UNSAT, "ice_lra_unsat");

    // 9. Algebraic Datatypes (ADT: Option/List testers & selectors, SAT and UNSAT)
    solve_ice(R"(
        (set-logic HORN)
        (declare-datatypes ((IntList 0)) (((nil) (cons (hd Int) (tl IntList)))))
        (declare-fun PosHead (IntList) Bool)
        (assert (PosHead nil))
        (assert (forall ((x Int) (l IntList))
            (=> (and (PosHead l) (> x 0)) (PosHead (cons x l)))))
        (assert (forall ((l IntList))
            (=> (and (PosHead l) ((_ is cons) l) (<= (hd l) 0)) false)))
    )", LBool::SAT, "ice_adt_list_pos_head_sat");

    solve_ice(R"(
        (set-logic HORN)
        (declare-datatypes ((IntList 0)) (((nil) (cons (hd Int) (tl IntList)))))
        (declare-fun Reach (IntList) Bool)
        (assert (Reach nil))
        (assert (forall ((l IntList)) (=> (Reach l) (Reach (cons 1 l)))))
        (assert (forall ((l IntList))
            (=> (and (Reach l) ((_ is cons) l) ((_ is cons) (tl l)) (= (hd l) 1)) false)))
    )", LBool::UNSAT, "ice_adt_list_unsat");

    // 10. BV CHC via explicit engine="ice" (routes through BV-to-Int cleanly!)
    solve_ice(R"(
        (set-logic HORN)
        (declare-fun B ((_ BitVec 8) (_ BitVec 8)) Bool)
        (assert (B #x00 #x00))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
            (=> (and (B x y) (bvult x #x10)) (B (bvadd x #x01) (bvadd y #x01)))))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
            (=> (and (B x y) (distinct x y)) false)))
    )", LBool::SAT, "ice_bv_via_int_sat", /*preprocess=*/true);

    std::cout << "[PASS] test_ice_engine_lia_nonlinear_disjunctive_mod_lra_bool_adt\n";
    ++g_passed;
}

void test_ice_options_inapplicable_portfolio_and_smtlib() {
    // 1. OptionMap & ChcParams round-trip for :chc.engine ice and :chc.ice
    {
        NullLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.ice"));
        CHECK(opts.chc_ice() == true);

        opts.set_from_string(":chc.engine", "ice");
        CHECK(opts.chc_engine() == "ice");
        opts.set(":chc.ice", false);
        CHECK(opts.chc_ice() == false);

        ChcParams cp = ChcParams::from_option_map(opts);
        CHECK(cp.engine == "ice");
        CHECK(cp.enable_ice == false);
    }

    // 2. Explicit engine="ice" on inapplicable Array CHC (with preprocess=false)
    //    must record "inapplicable" and NEVER silently switch engines!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun A ((Array Int Int) Int) Bool)
            (assert (forall ((a (Array Int Int))) (A a 0)))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (A a i) (< i 5)) (A (store a i 1) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (A a i) (< i 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        std::string reason;
        CHECK(!ChcIce::is_applicable(prob, &reason));
        CHECK(!reason.empty());

        ChcSolver solver(th);
        solver.params().engine = "ice";
        solver.params().preprocess = false;
        ChcSolveResult res = solver.solve_problem(prob);
        CHECK(res.status == LBool::UNKNOWN);
        CHECK(res.stats.winning_engine.empty());
        CHECK(!res.stats.stage_trace.empty());
        for (const auto& st : res.stats.stage_trace) {
            CHECK_MSG(st.engine == "ice" && st.outcome == "inapplicable",
                      "explicit ice on Array CHC must be strictly inapplicable, got " +
                      st.engine + "=" + st.outcome);
        }
    }

    // 3. Portfolio ("auto" and "portfolio") with :chc.ice enabled solves mc91 & parity cleanly
    for (const char* eng : {"auto", "portfolio"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun mc91 (Int Int) Bool)
            (assert (forall ((n Int)) (=> (> n 100) (mc91 n (- n 10)))))
            (assert (forall ((n Int) (t Int) (r Int))
                (=> (and (<= n 100) (mc91 (+ n 11) t) (mc91 t r)) (mc91 n r))))
            (assert (forall ((n Int) (r Int))
                (=> (and (<= n 101) (mc91 n r) (distinct r 91)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = eng;
        solver.params().enable_ice = true;
        solver.params().timeout_ms = 5000;
        ChcSolveResult res = solver.solve_problem(prob);
        CHECK_MSG(res.status == LBool::SAT,
                  std::string("mc91 in ") + eng + " mode failed: " + res.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, res.solution, verr), verr);
    }

    // 4. End-to-end SMT-LIB2 `(set-logic HORN)` + `(set-option :chc.engine ice)` + `(get-model)`
    {
        std::string out = run_smt2(R"(
            (set-option :chc.engine ice)
            (set-option :produce-models true)
            (set-logic HORN)
            (declare-fun Even (Int) Bool)
            (assert (Even 0))
            (assert (forall ((x Int)) (=> (Even x) (Even (+ x 2)))))
            (assert (forall ((x Int)) (=> (and (Even x) (= (mod x 2) 1)) false)))
            (check-sat)
            (get-model)
        )");
        CHECK_MSG(out.find("sat") != std::string::npos, "Expected sat, got: " + out);
        CHECK_MSG(out.find("define-fun Even") != std::string::npos, "Expected model for Even, got: " + out);
    }

    std::cout << "[PASS] test_ice_options_inapplicable_portfolio_and_smtlib\n";
    ++g_passed;
}

} // namespace helix_chc_test
