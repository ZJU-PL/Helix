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
    // End-to-end ICE engine benchmarks live in tests/regress/chc/chc_ice_*.smt2.
    // Retain a focused C++ stats check verifying winning_engine == "ice".
    Theory th;
    th.set_logic(Logics::all_logic());
    bool ok = false;
    std::string err;
    ChcProblem prob = parse_horn_script(th, R"(
        (set-logic HORN)
        (declare-fun Even (Int) Bool)
        (assert (Even 0))
        (assert (forall ((x Int)) (=> (Even x) (Even (+ x 2)))))
        (assert (forall ((x Int)) (=> (and (Even x) (= (mod x 2) 1)) false)))
    )", ok, err);
    CHECK_MSG(ok, err);

    ChcSolver solver(th);
    solver.params().engine = "ice";
    solver.params().preprocess = false;
    solver.params().verify_solution = true;
    solver.params().timeout_ms = 5000;
    ChcSolveResult res = solver.solve_problem(prob);
    CHECK_MSG(res.status == LBool::SAT, "ice parity SAT failed: " + res.reason_unknown);
    CHECK_MSG(res.stats.winning_engine == "ice",
              "unexpected winning_engine=" + res.stats.winning_engine);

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

    std::cout << "[PASS] test_ice_options_inapplicable_portfolio_and_smtlib\n";
    ++g_passed;
}

} // namespace helix_chc_test
