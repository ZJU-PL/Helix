#include "test_chc_helpers.hpp"

#include "proof/proof_engine.hpp"

namespace helix_chc_test {

void test_resumable_engine_sessions() {
    // 1. ChcSpacerSession: pause at low max_level, resume to UNSAT; also timeout cancel + fresh resume to SAT
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem uprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SpacerConfig sc;
        sc.use_karr_invariants = false;
        ChcSpacerSession sess(uprob, sc);

        // Slice 1: stop at max_level = 2 (cannot reach depth 5 yet)
        SpacerResult r1 = sess.run(/*max_level=*/2u, /*max_pobs=*/1000u);
        CHECK_MSG(r1.status == LBool::UNKNOWN, "Spacer slice 1 at level 2 should not reach x=5");
        CHECK(r1.max_level_reached == 2u);
        const uint32_t lemmas_after_r1 = r1.lemmas_learned;

        // Slice 2: resume from level 3 up to level 20 -> reaches x=5 UNSAT with preserved state!
        SpacerResult r2 = sess.run(/*max_level=*/20u, /*max_pobs=*/2000u);
        CHECK_MSG(r2.status == LBool::UNSAT, "Spacer session resume must find depth-5 UNSAT");
        CHECK(r2.max_level_reached >= 5u);
        CHECK(r2.lemmas_learned >= lemmas_after_r1);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, r2.cex, verr),
                  "Spacer resumed CEX must verify: " + verr);
    }

    {
        // Verify SessionTimeoutProxy clears pre-cancelled / expired slice timeout on resume!
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem sprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
            (assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (not (= x y))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SpacerConfig sc;
        sc.use_karr_invariants = false;
        ChcSpacerSession sess(sprob, sc);

        // Slice 1: cancelled timeout immediately pauses the session
        TimeoutHandler cancelled_tmo;
        cancelled_tmo.request_cancel();
        SpacerResult r1 = sess.run(/*max_level=*/16u, /*max_pobs=*/1000u, &cancelled_tmo);
        CHECK(r1.status == LBool::UNKNOWN);

        // Slice 2: fresh generous timeout resumes cleanly without sticky cancellation!
        TimeoutHandler fresh_tmo;
        fresh_tmo.set_timeout_ms(5000);
        SpacerResult r2 = sess.run(/*max_level=*/32u, /*max_pobs=*/4000u, &fresh_tmo);
        CHECK_MSG(r2.status == LBool::SAT, "Spacer session must recover cleanly after cancelled slice");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(sprob, r2.solution, verr),
                  "Spacer resumed SAT must verify: " + verr);
    }

    {
        // Verify ChcSpacerSession::add_hints (inductive_only = true) rejects non-inductive F[1]
        // hints (e.g. `x = 0`) while accepting globally 1-inductive hints (e.g. `x >= 0`).
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 0))
            (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SpacerConfig sc;
        sc.use_karr_invariants = false;
        ChcSpacerSession sess(prob, sc);

        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        TermVariable* p0 = prob.rels[0].canonical_params[0];
        Term* non_ind_eq0 = th.mk_eq(p0, th.numeral(0, is));
        Term* ind_ge0 = th.term(th.get_function(smtlib::GEQ, i2), p0, th.numeral(0, is));

        std::unordered_map<uint32_t, std::vector<Term*>> bad_hint;
        bad_hint[0].push_back(non_ind_eq0);
        sess.add_hints(bad_hint, nullptr, /*inductive_only=*/true);

        // Run level 0 only: non-inductive `x = 0` must NOT have been seeded into F[1]
        SpacerResult r0 = sess.run(/*max_level=*/0u, /*max_pobs=*/100u);
        CHECK(r0.status == LBool::UNKNOWN);
        CHECK_MSG(r0.lemmas_learned == 0u,
                  "inductive_only=true must reject non-inductive fact-only hint x=0");

        // Now inject genuinely 1-inductive `x >= 0`: must be accepted at INF_LEVEL and solve!
        std::unordered_map<uint32_t, std::vector<Term*>> good_hint;
        good_hint[0].push_back(ind_ge0);
        sess.add_hints(good_hint, nullptr, /*inductive_only=*/true);
        SpacerResult r1 = sess.run(/*max_level=*/2u, /*max_pobs=*/100u);
        CHECK_MSG(r1.status == LBool::SAT,
                  "inductive_only=true must accept globally 1-inductive hint x>=0");
        CHECK(r1.lemmas_learned >= 1u);
    }

    {
        // Verify :chc.share-hints option round-trip and isolated portfolio solving (share_hints = false)
        NullLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.share-hints"));
        CHECK(opts.chc_share_hints() == true);
        opts.set(":chc.share-hints", false);
        CHECK(opts.chc_share_hints() == false);
        ChcParams cp = ChcParams::from_option_map(opts);
        CHECK(cp.share_hints == false);

        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
            (assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (not (= x y))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = "portfolio";
        solver.params().share_hints = false;
        ChcSolveResult res = solver.solve_problem(prob);
        CHECK_MSG(res.status == LBool::SAT, "portfolio with :chc.share-hints false must solve SAT");
    }

    {
        // Verify rlimit-first deterministic slicing: without global timeout, slice_ms == 0,
        // resource_used > 0, and repeated portfolio runs produce identical stage traces.
        const std::string smt = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (< x 20)) (Inv (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (>= x 20) (not (= y (* 2 x)))) false)))
        )";
        auto run_once = [&](int64_t timeout_ms) {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, smt, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = "portfolio";
            solver.params().preprocess = false;
            solver.params().timeout_ms = timeout_ms;
            return solver.solve_problem(prob);
        };

        ChcSolveResult r_a = run_once(0);
        ChcSolveResult r_b = run_once(0);
        CHECK(r_a.status == LBool::SAT && r_b.status == LBool::SAT);
        CHECK(r_a.stats.winning_engine == r_b.stats.winning_engine);
        CHECK(r_a.stats.stage_trace.size() == r_b.stats.stage_trace.size());
        bool saw_rlimit_and_used = false;
        for (size_t i = 0; i < r_a.stats.stage_trace.size(); ++i) {
            const auto& ta = r_a.stats.stage_trace[i];
            const auto& tb = r_b.stats.stage_trace[i];
            CHECK_MSG(ta.slice_ms == 0, "unbounded portfolio stage must have slice_ms == 0");
            CHECK(ta.engine == tb.engine);
            CHECK(ta.round == tb.round);
            CHECK(ta.outcome == tb.outcome);
            CHECK(ta.slice_rlimit == tb.slice_rlimit);
            CHECK(ta.resource_used == tb.resource_used);
            if (ta.slice_rlimit > 0 && ta.resource_used > 0) saw_rlimit_and_used = true;
        }
        CHECK_MSG(saw_rlimit_and_used, "portfolio stages must track slice_rlimit and resource_used");

        // With global timeout set, stages receive a positive proportional wall-clock cap too
        ChcSolveResult r_tmo = run_once(5000);
        CHECK(r_tmo.status == LBool::SAT);
        bool saw_wall_cap = false;
        for (const auto& st : r_tmo.stats.stage_trace) {
            if (st.round >= 1u && st.slice_ms > 0) saw_wall_cap = true;
        }
        CHECK_MSG(saw_wall_cap, "globally bounded portfolio must set proportional wall-clock safety cap");
    }

    // 2. ChcKindSession: incremental unrolling across slices (UNSAT depth 5 + SAT k>1)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem uprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        KindConfig kc;
        kc.use_karr_invariants = false;
        kc.use_interval_bounds = false;
        kc.use_cti_strengthening = false;
        ChcKindSession sess(uprob, kc);

        KindResult r1 = sess.run(/*max_k=*/2u);
        CHECK_MSG(r1.status == LBool::UNKNOWN, "Kind slice 1 at k=2 should pause");
        CHECK(r1.k_reached == 2u);

        KindResult r2 = sess.run(/*max_k=*/8u);
        CHECK_MSG(r2.status == LBool::UNSAT, "Kind session resume must find depth-5 UNSAT");
        CHECK(r2.k_reached == 5u);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, r2.cex, verr),
                  "Kind resumed CEX must verify: " + verr);
    }

    {
        // Safe 2-step shift register (needs k=2 when aux invariants & CTI are disabled)
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem sprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (S x y))))
            (assert (forall ((x Int) (y Int)) (=> (S x y) (S y 0))))
            (assert (forall ((x Int) (y Int)) (=> (and (S x y) (not (= x 0))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        KindConfig kc;
        kc.use_karr_invariants = false;
        kc.use_interval_bounds = false;
        kc.use_cti_strengthening = false;
        ChcKindSession sess(sprob, kc);

        KindResult r1 = sess.run(/*max_k=*/1u);
        CHECK_MSG(r1.status == LBool::UNKNOWN, "2-step shift register is not 1-inductive without aux");
        CHECK(r1.k_reached == 1u);

        KindResult r2 = sess.run(/*max_k=*/5u);
        CHECK_MSG(r2.status == LBool::SAT, "Kind session resume must prove 2-step shift register safe");
        CHECK(r2.k_reached >= 2u);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(sprob, r2.solution, verr),
                  "Kind resumed SAT must verify: " + verr);
    }

    // 3. ChcTpaSession: pause at max_level=1 (depth <= 1), resume to max_level=6 -> UNSAT
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem uprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        TpaConfig tc;
        tc.use_karr_invariants = false;
        ChcTpaSession sess(uprob, tc);

        TpaResult r1 = sess.run(/*max_level=*/1u, /*max_refinements=*/128u);
        CHECK_MSG(r1.status == LBool::UNKNOWN, "TPA slice 1 at level 1 cannot reach 5 steps");
        CHECK(r1.max_level_reached == 1u);

        TpaResult r2 = sess.run(/*max_level=*/6u, /*max_refinements=*/512u);
        CHECK_MSG(r2.status == LBool::UNSAT, "TPA session resume must reach depth-5 UNSAT");
        CHECK(r2.max_level_reached >= 3u);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, r2.cex, verr),
                  "TPA resumed CEX must verify: " + verr);
    }

    // 4. ChcIceSession: pause after 1 iteration, add qualifier hints, resume to SAT
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem sprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 10)) (Inv x y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (< x 10)) (Inv (+ x 1) (- y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (not (= (+ x y) 10))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        IceConfig ic;
        ic.use_karr_invariants = false;
        ChcIceSession sess(sprob, ic);

        IceResult r1 = sess.run(/*max_iterations=*/1u, /*max_samples=*/512u);
        CHECK(r1.status == LBool::UNKNOWN || r1.status == LBool::SAT);
        if (r1.status == LBool::UNKNOWN) {
            CHECK(r1.iterations == 1u);
            CHECK(r1.pos_samples + r1.neg_samples > 0u);

            // Inject a helpful qualifier between slices and resume
            Sort* is = th.int_sort();
            Sort* i2[2] = {is, is};
            TermVariable* p0 = sprob.rels[0].canonical_params[0];
            TermVariable* p1 = sprob.rels[0].canonical_params[1];
            Term* sum_eq = th.mk_eq(th.term(th.get_function(smtlib::PLUS, i2), p0, p1),
                                    th.numeral(10, is));
            std::unordered_map<uint32_t, std::vector<Term*>> extra;
            extra[0].push_back(sum_eq);
            sess.add_qualifiers(extra);

            IceResult r2 = sess.run(/*max_iterations=*/80u, /*max_samples=*/2048u);
            CHECK_MSG(r2.status == LBool::SAT, "ICE session resume must converge to SAT");
            CHECK(r2.iterations >= r1.iterations);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(sprob, r2.solution, verr),
                      "ICE resumed SAT must verify: " + verr);
        }
    }

    std::cout << "[PASS] test_resumable_engine_sessions\n";
    ++g_passed;
}

void test_quic3_lightweight_preprocessing() {
    // 1. Safe Array+LIA CHC with dead unreachable predicate, dead unused scalar param,
    //    and constant-propagatable init value, requiring quantified array invariant!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun DeadRel (Int (Array Int Int)) Bool)
            (declare-fun InitWrap ((Array Int Int) Int Int Int) Bool)
            (declare-fun Loop ((Array Int Int) Int Int Int) Bool)
            ; DeadRel is unreachable from any base fact
            (assert (forall ((a (Array Int Int)) (k Int))
                (=> (DeadRel k a) (DeadRel (+ k 1) (store a k 99)))))
            ; InitWrap fixes n=10 and unused dead=42
            (assert (forall ((a (Array Int Int)))
                (InitWrap a 0 10 42)))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int) (dead Int))
                (=> (InitWrap a i n dead) (Loop a i n dead))))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int) (dead Int))
                (=> (and (Loop a i n dead) (< i n))
                    (Loop (store a i 0) (+ i 1) n (+ dead 1)))))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int) (dead Int) (k Int))
                (=> (and (Loop a i n dead) (>= i n) (<= 0 k) (< k n) (not (= (select a k) 0)))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Explicit quic3 with preprocess=true & array_split=true must preserve arrays while pruning DeadRel/InitWrap/dead!
        ChcSolver solver(th);
        solver.params().engine = "quic3";
        solver.params().preprocess = true;
        solver.params().array_split = true;
        solver.params().verify_solution = true;
        solver.params().timeout_ms = 5000;
        ChcSolveResult res = solver.solve_problem(prob);
        CHECK_MSG(res.status == LBool::SAT,
                  "Quic3 with lightweight preprocessing must prove wrapped Array+LIA CHC SAT (reason=" +
                      res.reason_unknown + ")");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, res.solution, verr),
                  "Quic3 back-translated solution must verify on original prob: " + verr);
    }

    // 2. Unsafe Array+LIA CHC with wrapper predicate -> Quic3 with lightweight preprocessing returns verified UNSAT CEX
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem uprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Wrap ((Array Int Int) Int Int) Bool)
            (declare-fun Loop ((Array Int Int) Int Int) Bool)
            (assert (forall ((a (Array Int Int))) (Wrap a 0 7)))
            (assert (forall ((a (Array Int Int)) (i Int) (dead Int))
                (=> (Wrap a i dead) (Loop a i dead))))
            (assert (forall ((a (Array Int Int)) (i Int) (dead Int))
                (=> (and (Loop a i dead) (< i 3))
                    (Loop (store a i (+ i 1)) (+ i 1) (+ dead 1)))))
            (assert (forall ((a (Array Int Int)) (i Int) (dead Int))
                (=> (and (Loop a i dead) (= i 2) (= (select a 1) 2)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = "quic3";
        solver.params().preprocess = true;
        solver.params().array_split = true;
        solver.params().verify_solution = true;
        solver.params().timeout_ms = 5000;
        ChcSolveResult res = solver.solve_problem(uprob);
        CHECK_MSG(res.status == LBool::UNSAT,
                  "Quic3 with lightweight preprocessing must refute unsafe wrapped Array CHC (reason=" +
                      res.reason_unknown + ")");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, res.cex, verr),
                  "Quic3 back-translated CEX must verify on original prob: " + verr);
    }

    std::cout << "[PASS] test_quic3_lightweight_preprocessing\n";
    ++g_passed;
}

void test_chc_refutation_proof_export() {
    // 1. Linear UNSAT CHC with `(set-option :produce-proofs true)` and `(get-proof)`
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        opts.set(":print-success", false);
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_string(R"(
            (set-option :produce-proofs true)
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (=> (= x 0) (P x))))
            (assert (forall ((x Int) (y Int)) (=> (and (P x) (= y (+ x 1))) (P y))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 3)) false)))
            (check-sat)
            (get-proof)
        )");
        CHECK_MSG(rc == 0, "linear HORN get-proof script must parse cleanly");
        std::string txt = out.str();
        CHECK_MSG(txt.find("unsat") != std::string::npos, "expected unsat, got: " + txt);
        CHECK_MSG(txt.find("(let (") != std::string::npos, "expected let-DAG proof, got: " + txt);
        CHECK_MSG(txt.find("hyper-res") != std::string::npos, "expected hyper-res steps, got: " + txt);
        CHECK_MSG(txt.find("asserted") != std::string::npos, "expected asserted leaves, got: " + txt);
        CHECK_MSG(txt.find("(P 0)") != std::string::npos && txt.find("(P 3)") != std::string::npos,
                  "expected ground derived facts (P 0) and (P 3), got: " + txt);
        CHECK_MSG(txt.find("false") != std::string::npos, "expected final false conclusion, got: " + txt);

        Term* pf = solver.get_proof();
        CHECK_MSG(pf != nullptr && pf->is_application() &&
                      pf->as_app()->function()->name() == "hyper-res",
                  "HelixSolver::get_proof() must return a hyper-res Term*");
    }

    // 2. Nonlinear (tree) UNSAT CHC with `:produce-proofs true` and `:chc.verify-solution false`
    //    must STILL populate verified ground instances and produce a multi-premise hyper-res proof!
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        opts.set(":print-success", false);
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_string(R"(
            (set-option :produce-proofs true)
            (set-option :chc.verify-solution false)
            (set-logic HORN)
            (declare-fun A (Int) Bool)
            (declare-fun B (Int) Bool)
            (declare-fun C (Int) Bool)
            (assert (A 2))
            (assert (B 5))
            (assert (forall ((x Int) (y Int)) (=> (and (A x) (B y)) (C (+ x y)))))
            (assert (forall ((z Int)) (=> (and (C z) (= z 7)) false)))
            (check-sat)
            (get-proof)
        )");
        CHECK_MSG(rc == 0, "nonlinear HORN get-proof script must parse cleanly");
        std::string txt = out.str();
        CHECK_MSG(txt.find("unsat") != std::string::npos, "expected unsat, got: " + txt);
        CHECK_MSG(txt.find("(A 2)") != std::string::npos &&
                      txt.find("(B 5)") != std::string::npos &&
                      txt.find("(C 7)") != std::string::npos,
                  "expected ground facts (A 2), (B 5), (C 7), got: " + txt);
        CHECK_MSG(txt.find("@p0") != std::string::npos && txt.find("@p1") != std::string::npos,
                  "expected shared let proof bindings @p0 and @p1, got: " + txt);
    }

    // 3. SAT CHC with `:produce-proofs true` still routes to CHC and produces a valid `(get-model)`
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        opts.set(":print-success", false);
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_string(R"(
            (set-option :produce-proofs true)
            (set-option :produce-models true)
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 0))
            (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (< x 0)) false)))
            (check-sat)
            (get-model)
        )");
        CHECK_MSG(rc == 0, "SAT HORN with produce-proofs must parse cleanly");
        std::string txt = out.str();
        CHECK_MSG(txt.find("sat") != std::string::npos && txt.find("unsat") == std::string::npos,
                  "expected sat, got: " + txt);
        CHECK_MSG(txt.find("define-fun Inv") != std::string::npos,
                  "expected Inv model definition, got: " + txt);
    }

    // 4. Non-relational HORN formula with `:produce-proofs true :proof-level FULL` must still
    //    fall through to Core CDCL(T) and pass zero-oracle Resolute proof verification!
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        opts.set(":print-success", false);
        opts.set(":produce-proofs", true);
        opts.set(":proof-level", std::string("FULL"));
        HelixSolver solver(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_string(R"(
            (set-logic HORN)
            (declare-fun a () Real)
            (assert (= a 0.0))
            (assert (forall ((q3 Real) (q4 Bool)) (distinct (- q3 (+ q3 q3)) (+ q3 q3) q3)))
            (check-sat)
        )");
        CHECK_MSG(rc == 0, "non-relational HORN proof test must parse cleanly");
        Term* pf = solver.get_proof();
        ResoluteStats rs;
        const auto actx = solver.alethe_export_context();
        std::vector<Term*> allowed = actx.assertions;
        allowed.insert(allowed.end(), actx.assumptions.begin(), actx.assumptions.end());
        std::string rerr;
        CHECK_MSG(ProofEngine::check_resolute_proof(
                      solver.theory(), pf, rerr, &rs, false, &actx.aux_defs, &allowed),
                  "non-relational HORN must still produce valid Resolute proof: " + rerr);
        CHECK(rs.oracle_steps == 0);
    }

    std::cout << "[PASS] test_chc_refutation_proof_export\n";
    ++g_passed;
}

void test_single_engine_uncapped_defaults() {
    // 1. Single-engine `symex` with default params (symex_max_depth=0, max_states=0, accel=false)
    //    must exceed the old depth-16 cap; explicit symex_max_depth still bounds it.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 24)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver uncapped(th);
        uncapped.params().engine = "symex";
        uncapped.params().preprocess = false;
        uncapped.params().accel = false;
        ChcSolveResult r_ok = uncapped.solve_problem(prob);
        CHECK_MSG(r_ok.status == LBool::UNSAT,
                  "default single-engine symex must exceed depth 16, got " +
                      std::string(lbool_to_string(r_ok.status)) + " [" + r_ok.reason_unknown + "]");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r_ok.cex, verr), verr);

        ChcSolver bounded(th);
        bounded.params().engine = "symex";
        bounded.params().preprocess = false;
        bounded.params().accel = false;
        bounded.params().symex_max_depth = 5;
        ChcSolveResult r_lim = bounded.solve_problem(prob);
        CHECK_MSG(r_lim.status == LBool::UNKNOWN,
                  "explicit symex_max_depth=5 must still bound symex");
    }

    // 2. Single-engine `kind` with default params (max_iterations=0) must exceed old max_k=64;
    //    explicit max_iterations still bounds it.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun C (Int) Bool)
            (assert (C 0))
            (assert (forall ((x Int)) (=> (C x) (C (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (C x) (= x 70)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcSolver uncapped(th);
        uncapped.params().engine = "kind";
        uncapped.params().preprocess = false;
        ChcSolveResult r_ok = uncapped.solve_problem(prob);
        CHECK_MSG(r_ok.status == LBool::UNSAT,
                  "default single-engine kind must exceed old max_k=64, got " +
                      std::string(lbool_to_string(r_ok.status)) + " [" + r_ok.reason_unknown + "]");
        CHECK_MSG(r_ok.stats.kind_k_reached >= 70u, "kind_k_reached must reach 70");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r_ok.cex, verr), verr);

        ChcSolver bounded(th);
        bounded.params().engine = "kind";
        bounded.params().preprocess = false;
        bounded.params().max_iterations = 5;
        ChcSolveResult r_lim = bounded.solve_problem(prob);
        CHECK_MSG(r_lim.status == LBool::UNKNOWN,
                  "explicit max_iterations=5 must still bound kind");
    }

    // 3. Direct `0 = unlimited` configs across Spacer (no over-allocation in export_frames),
    //    TPA (max_level=60, max_refinements=0), Bit-IC3 (max_pobs=0), and Quic3 (max_pobs=0).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem lia_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 0))
            (assert (forall ((x Int)) (=> (and (Inv x) (< x 100000)) (Inv (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SpacerConfig sc;
        CHECK(sc.max_pobs == 0u && sc.max_level >= 1000000u);
        SpacerResult sr = ChcSpacer::solve(lia_prob, sc);
        CHECK_MSG(sr.status == LBool::SAT, "Spacer with max_pobs=0 must solve cleanly");
        CHECK_MSG(!sr.frames.empty() && sr.frames[0].size() <= 16u,
                  "export_frames must size by actual reached level, not max_level");

        TpaConfig tc;
        CHECK(tc.max_refinements == 0u && tc.max_level == 60u);
        TpaResult tr = ChcTpa::solve(lia_prob, tc);
        CHECK_MSG(tr.status == LBool::SAT, "TPA with max_refinements=0 must solve cleanly");
    }

    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem bv_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B #x00))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (B x) (bvult x #x0a)) (B (bvadd x #x01)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (B x) (bvugt x #x0a)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        BitIc3Config bc;
        CHECK(bc.max_pobs == 0u && bc.max_level >= 1000000u);
        BitIc3Result br = ChcBitIc3::solve(bv_prob, bc);
        CHECK_MSG(br.status == LBool::SAT, "Bit-IC3 with max_pobs=0 must solve cleanly");
    }

    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem arr_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun A ((Array Int Int) Int) Bool)
            (assert (forall ((a (Array Int Int)))
                (=> (= (select a 0) 5) (A a 1))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (A a i) (>= i 1)) (A (store a i 42) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (A a i) (not (= (select a 0) 5))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        QuantArrayConfig qc;
        CHECK(qc.max_pobs == 0u && qc.max_level >= 1000000u);
        QuantArrayResult qr = ChcQuantArray::solve(arr_prob, qc);
        CHECK_MSG(qr.status == LBool::SAT, "Quic3 with max_pobs=0 must solve cleanly");
    }

    std::cout << "[PASS] test_single_engine_uncapped_defaults\n";
    ++g_passed;
}

void test_horn_quantifier_lifting_and_local_qe() {
    std::string verr;

    // 1. Existential quantifier inside transition constraint (`exists k. y = x + 2*k`):
    //    prenex-lifted into clause variables in O(1), solvable by all CHC engines!
    {
        const std::string smt_sat = R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x) (exists ((k Int)) (and (>= k 0) (= y (+ x (* 2 k))))))
                    (P y))))
            (assert (forall ((x Int))
                (=> (and (P x) (< x 0)) false)))
        )";
        for (const char* eng : {"auto", "spacer", "cegar", "kind", "tpa", "ice"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, smt_sat, ok, err);
            CHECK_MSG(ok, std::string("parse exists-in-body [") + eng + "]: " + err);
            CHECK_MSG(!prob.has_quantifiers_in_constraints(),
                      "exists in transition constraint must be prenex-lifted to QF");
            ChcSolver solver(th);
            solver.params().engine = eng;
            solver.params().timeout_ms = 5000;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK_MSG(r.status == LBool::SAT,
                      std::string("exists-in-body SAT [") + eng + "] got " +
                          std::string(lbool_to_string(r.status)) + " [" + r.reason_unknown + "]");
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        }

        // Unsafe variant with exists in body must produce a verified CEX
        Theory th_u;
        th_u.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem uprob = parse_horn_script(th_u, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x) (exists ((k Int)) (and (>= k 1) (= y (+ x (* 2 k))))))
                    (P y))))
            (assert (forall ((x Int))
                (=> (and (P x) (= x 6)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(!uprob.has_quantifiers_in_constraints());
        ChcSolver solver(th_u);
        solver.params().engine = "auto";
        ChcSolveResult ur = solver.solve_problem(uprob);
        CHECK_MSG(ur.status == LBool::UNSAT, "exists-in-body UNSAT expected");
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, ur.cex, verr), verr);
    }

    // 2. Negated `forall` inside query constraint: lifted to positive existential witness
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int))
                (=> (and (P x) (not (forall ((k Int)) (=> (>= k 0) (>= (+ x k) 0)))))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(!prob.has_quantifiers_in_constraints(),
                  "not (forall ...) in query constraint must lift to QF");
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "negated forall query should be SAT");
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. DER (one-point equality) on `forall` + Bool case-split `forall`
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x)
                         (forall ((z Int)) (=> (= z (+ x 1)) (= y z)))
                         (forall ((b Bool)) (=> b (>= y x))))
                    (P y))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(!prob.has_quantifiers_in_constraints(),
                  "DER + Bool forall in transition must eliminate cleanly to QF");
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "DER + Bool forall should be SAT");
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 4. Finite constant-bounded Int `forall` with chained comparison `(<= 0 i 3)` over Arrays
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun A ((Array Int Int) Int) Bool)
            (assert (forall ((a (Array Int Int)))
                (=> (and (forall ((i Int)) (=> (<= 0 i 3) (= (select a i) 0)))
                         (forall ((j Int)) (=> (and (<= 5 j) (<= j 2)) false)))
                    (A a 0))))
            (assert (forall ((a (Array Int Int)) (k Int))
                (=> (and (A a k) (>= k 0))
                    (A (store a (+ k 4) 1) (+ k 1)))))
            (assert (forall ((a (Array Int Int)) (k Int))
                (=> (and (A a k) (distinct (select a 2) 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(!prob.has_quantifiers_in_constraints(),
                  "finite range (<= 0 i 3) and empty range (5 <= j <= 2) must eliminate to QF");
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "finite-range array forall CHC should be SAT");
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 5. Exact LRA `forall` in transition constraint + `B -> A -> B` mixed `ite` pipeline
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R (Real) Bool)
            (assert (R 0.0))
            (assert (forall ((x Real) (y Real) (z Real))
                (=> (and (R x)
                         (ite (forall ((eps Real)) (=> (and (> eps 0.0) (< eps 1.0)) (< x (+ y eps))))
                              (exists ((d Real)) (and (>= d 0.0) (= z (+ y d))))
                              false))
                    (R z))))
            (assert (forall ((x Real)) (=> (and (R x) (< x 0.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(!prob.has_quantifiers_in_constraints(),
                  "LRA forall inside ite condition + exists in branch must eliminate to QF");
        ChcSolver solver(th);
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "LRA forall + ite + exists should be SAT");
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 6. Exact Unit-FM LIA `forall`: both SAT (guarded `x <= y`) and UNSAT (vacuous when `x > y`)!
    {
        // 6a. With `x <= y`: `forall k. (x <= k <= y => k >= 0)` /\ `x <= y` <=> `0 <= x <= y` -> SAT!
        Theory th_s;
        th_s.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem sprob = parse_horn_script(th_s, R"(
            (set-logic HORN)
            (declare-fun L (Int) Bool)
            (assert (L 0))
            (assert (forall ((x Int) (y Int))
                (=> (and (L x) (<= x y)
                         (forall ((k Int)) (=> (and (<= x k) (<= k y)) (>= k 0))))
                    (L y))))
            (assert (forall ((x Int)) (=> (and (L x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(!sprob.has_quantifiers_in_constraints(), "unit-FM LIA forall must eliminate to QF");
        ChcSolver solver_s(th_s);
        ChcSolveResult sr = solver_s.solve_problem(sprob);
        CHECK_MSG(sr.status == LBool::SAT, "unit-FM guarded LIA forall should be SAT");
        CHECK_MSG(ChcVerifier::verify_solution(sprob, sr.solution, verr), verr);

        // 6b. Without `x <= y`: when x=1, y=-1 the forall is vacuously true, so L(-1) is reachable -> UNSAT!
        Theory th_u;
        th_u.set_logic(Logics::all_logic());
        ChcProblem uprob = parse_horn_script(th_u, R"(
            (set-logic HORN)
            (declare-fun L (Int) Bool)
            (assert (L 1))
            (assert (forall ((x Int) (y Int))
                (=> (and (L x)
                         (forall ((k Int)) (=> (and (<= x k) (<= k y)) (>= k 0))))
                    (L y))))
            (assert (forall ((x Int)) (=> (and (L x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(!uprob.has_quantifiers_in_constraints());
        ChcSolver solver_u(th_u);
        ChcSolveResult ur = solver_u.solve_problem(uprob);
        CHECK_MSG(ur.status == LBool::UNSAT, "unit-FM unguarded vacuous LIA forall must be UNSAT");
        CHECK_MSG(ChcVerifier::verify_counterexample(uprob, ur.cex, verr), verr);
    }

    // 7. Soundness guards: non-eliminable quantifiers & quantified background axioms MUST stay intact!
    {
        // 7a. Symbolic-bound Array `forall` stays quantified
        Theory th1;
        th1.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem p1 = parse_horn_script(th1, R"(
            (set-logic HORN)
            (declare-fun P ((Array Int Int) Int) Bool)
            (assert (forall ((a (Array Int Int)) (n Int))
                (=> (forall ((i Int)) (=> (and (<= 0 i) (< i n)) (= (select a i) 0)))
                    (P a n))))
            (assert (forall ((a (Array Int Int)) (n Int))
                (=> (and (P a n) (> n 0) (distinct (select a 0) 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(p1.has_quantifiers_in_constraints(),
                  "unbounded symbolic array forall must NOT be dropped");

        // 7b. Non-unit LIA `forall` (coeff 2) stays quantified (never unsoundly apply real FM!)
        Theory th2;
        th2.set_logic(Logics::all_logic());
        ChcProblem p2 = parse_horn_script(th2, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 1))
            (assert (forall ((x Int))
                (=> (and (P x) (forall ((k Int)) (distinct (* 2 k) x)))
                    (P (+ x 2)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(p2.has_quantifiers_in_constraints(),
                  "non-unit LIA forall must NOT be unsoundly eliminated");

        // 7c. Quantified background axiom on uninterpreted function `f` stays quantified
        //     (never wrongly converted into an UNSAT 0-body query!)
        Theory th3;
        th3.set_logic(Logics::all_logic());
        ChcProblem p3 = parse_horn_script(th3, R"(
            (set-logic HORN)
            (declare-fun f (Int) Int)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (>= (f x) 0)))
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x (f x))))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK_MSG(p3.has_quantifiers_in_constraints(),
                  "quantified background axiom on uninterpreted f must stay intact");
        ChcSolver solver3(th3);
        ChcSolveResult r3 = solver3.solve_problem(p3);
        CHECK_MSG(r3.status == LBool::UNKNOWN && r3.reason_unknown == "quantified-constraint",
                  "ChcSolver must safely report quantified-constraint on quantified bg axiom");
    }

    std::cout << "[PASS] test_horn_quantifier_lifting_and_local_qe\n";
    ++g_passed;
}

void test_engine_contract_and_quantified_constraints() {
    std::string verr;

    // 1. Static capability contract table & feature applicability invariants
    {
        CHECK(all_engine_contracts().size() == static_cast<size_t>(ChcEngineId::Count));
        CHECK(parse_engine_id("spacer") == ChcEngineId::Spacer);
        CHECK(parse_engine_id("bit-ic3") == ChcEngineId::BitIc3);
        CHECK(parse_engine_id("bit_ic3") == ChcEngineId::BitIc3);
        CHECK(parse_engine_id("quic3") == ChcEngineId::Quic3);
        CHECK(!parse_engine_id("auto").has_value());
        CHECK(engine_contract(ChcEngineId::Quic3).preproc_mode == ChcPreprocMode::ArrayPreserving);
        CHECK(engine_contract(ChcEngineId::Quic3).outputs_quantified_invariants);
        CHECK(engine_contract(ChcEngineId::Quic3).supports_quantified_constraints);
        CHECK(engine_contract(ChcEngineId::Symex).supports_quantified_constraints);
        CHECK(!engine_contract(ChcEngineId::Spacer).supports_quantified_constraints);
        CHECK(!engine_contract(ChcEngineId::Kind).supports_quantified_constraints);
        CHECK(!engine_contract(ChcEngineId::Tpa).supports_quantified_constraints);
        CHECK(!engine_contract(ChcEngineId::Ice).supports_quantified_constraints);
        CHECK(!engine_contract(ChcEngineId::BitIc3).supports_quantified_constraints);

        // Pure LIA linear features
        ChcProblemFeatures lia_pf;
        lia_pf.has_ints = true;
        lia_pf.is_linear = true;
        CHECK(check_engine_contract(ChcEngineId::Spacer, lia_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Kind, lia_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Tpa, lia_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Ice, lia_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::BitIc3, lia_pf).applicable);
        CHECK(can_share_hints(ChcEngineId::Cegar, ChcEngineId::Spacer, lia_pf));
        CHECK(can_share_hints(ChcEngineId::Spacer, ChcEngineId::Cegar, lia_pf));
        CHECK(can_share_hints(ChcEngineId::Cegar, ChcEngineId::Ice, lia_pf));
        CHECK(!can_share_hints(ChcEngineId::Kind, ChcEngineId::Spacer, lia_pf));
        CHECK(can_run_preprocessor(lia_pf));

        // Pure BV features
        ChcProblemFeatures bv_pf;
        bv_pf.has_bv = true;
        bv_pf.is_linear = true;
        CHECK(check_engine_contract(ChcEngineId::BitIc3, bv_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Kind, bv_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Tpa, bv_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Ice, bv_pf, /*bv_native=*/false).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Ice, bv_pf, /*bv_native=*/true).applicable);
        CHECK(!can_share_hints(ChcEngineId::Cegar, ChcEngineId::Spacer, bv_pf));

        // Array features
        ChcProblemFeatures arr_pf;
        arr_pf.has_ints = true;
        arr_pf.has_arrays = true;
        arr_pf.is_linear = true;
        CHECK(check_engine_contract(ChcEngineId::Quic3, arr_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Spacer, arr_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Kind, arr_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Tpa, arr_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Ice, arr_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::BitIc3, arr_pf).applicable);
        CHECK(!can_share_hints(ChcEngineId::Cegar, ChcEngineId::Spacer, arr_pf));

        // Relational-clause quantifier features
        ChcProblemFeatures qrel_pf = arr_pf;
        qrel_pf.has_rel_clause_quantifiers = true;
        CHECK(check_engine_contract(ChcEngineId::Quic3, qrel_pf).applicable);
        CHECK(check_engine_contract(ChcEngineId::Symex, qrel_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Spacer, qrel_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Cegar, qrel_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Kind, qrel_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Tpa, qrel_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::Ice, qrel_pf).applicable);
        CHECK(!check_engine_contract(ChcEngineId::BitIc3, qrel_pf).applicable);
        CHECK(!can_run_preprocessor(qrel_pf));
        CHECK(!can_share_hints(ChcEngineId::Spacer, ChcEngineId::Cegar, qrel_pf));

        // Quantified background axiom: ALL engines inapplicable
        ChcProblemFeatures qbg_pf = lia_pf;
        qbg_pf.has_quantified_bg_axioms = true;
        for (const ChcEngineContract& c : all_engine_contracts()) {
            CHECK(!check_engine_contract(c.id, qbg_pf).applicable);
        }
    }

    // 2. SAT: Array CHC with symbolic-bound `forall` initialization precondition
    //    solved by both explicit `quic3` and contract-routed `auto` (with ChcVerifier check!).
    const std::string quant_sat_smt = R"(
        (set-logic HORN)
        (declare-fun P ((Array Int Int) Int Int) Bool)
        (assert (forall ((a (Array Int Int)) (n Int))
            (=> (and (>= n 0)
                     (forall ((i Int)) (=> (and (<= 0 i) (< i n)) (= (select a i) 0))))
                (P a 0 n))))
        (assert (forall ((a (Array Int Int)) (k Int) (n Int))
            (=> (and (P a k n) (< k n))
                (P (store a k 0) (+ k 1) n))))
        (assert (forall ((a (Array Int Int)) (k Int) (n Int) (j Int))
            (=> (and (P a k n) (<= 0 j) (< j n) (distinct (select a j) 0)) false)))
    )";
    for (const char* eng : {"quic3", "auto"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, quant_sat_smt, ok, err);
        CHECK_MSG(ok, err);
        ChcProblemFeatures pf = analyze_problem_features(prob);
        CHECK(pf.has_rel_clause_quantifiers && !pf.has_quantified_bg_axioms &&
              pf.rel_quantifiers_top_forall_only);

        ChcSolver solver(th);
        solver.params().engine = eng;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT,
                  std::string("quantified forall precondition SAT [") + eng + "] got " +
                      std::string(lbool_to_string(r.status)) + " [" + r.reason_unknown + "]");
        CHECK_MSG(r.stats.winning_engine == "quic3",
                  "expected quic3 winner, got " + r.stats.winning_engine);
        for (const auto& st : r.stats.stage_trace) {
            CHECK_MSG(st.engine == "quic3" || st.engine == "symex",
                      "quantified portfolio must only run contract-compatible engines, ran " + st.engine);
        }
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Explicit inapplicable guard for QF-only engines on quantified clause constraints
    for (const char* eng : {"spacer", "cegar", "kind", "tpa", "ice", "bit-ic3"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, quant_sat_smt, ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = eng;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::UNKNOWN, std::string("QF engine ") + eng + " must be UNKNOWN");
        CHECK_MSG(r.reason_unknown.find("quantified-constraint") != std::string::npos,
                  std::string("QF engine ") + eng + " reason=" + r.reason_unknown);
        CHECK(!r.stats.stage_trace.empty() && r.stats.stage_trace[0].outcome == "inapplicable");
    }

    // 4. UNSAT: Array CHC with symbolic-bound `forall` precondition + buggy store
    //    refuted cleanly by `symex`, `quic3`, and `auto` (with verified CEX!).
    const std::string quant_unsat_smt = R"(
        (set-logic HORN)
        (declare-fun P ((Array Int Int) Int Int) Bool)
        (assert (forall ((a (Array Int Int)) (n Int))
            (=> (and (>= n 2)
                     (forall ((i Int)) (=> (and (<= 0 i) (< i n)) (= (select a i) 0))))
                (P a 0 n))))
        (assert (forall ((a (Array Int Int)) (k Int) (n Int))
            (=> (and (P a k n) (< k n))
                (P (store a k 1) (+ k 1) n))))
        (assert (forall ((a (Array Int Int)) (k Int) (n Int))
            (=> (and (P a k n) (> k 0) (= (select a 0) 1)) false)))
    )";
    for (const char* eng : {"symex", "quic3", "auto"}) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, quant_unsat_smt, ok, err);
        CHECK_MSG(ok, err);

        ChcSolver solver(th);
        solver.params().engine = eng;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::UNSAT,
                  std::string("quantified forall UNSAT [") + eng + "] got " +
                      std::string(lbool_to_string(r.status)) + " [" + r.reason_unknown + "]");
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
    }

    // 5. Quantified background axiom remains strictly rejected even for `quic3` and `symex`
    {
        const std::string bg_ax_smt = R"(
            (set-logic HORN)
            (declare-fun f (Int) Int)
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (>= (f x) 0)))
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x (f x))))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )";
        for (const char* eng : {"auto", "quic3", "symex"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, bg_ax_smt, ok, err);
            CHECK_MSG(ok, err);
            ChcProblemFeatures pf = analyze_problem_features(prob);
            CHECK(pf.has_quantified_bg_axioms);

            ChcSolver solver(th);
            solver.params().engine = eng;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK_MSG(r.status == LBool::UNKNOWN && r.reason_unknown == "quantified-constraint",
                      std::string("bg axiom must be rejected for ") + eng);
        }
    }

    std::cout << "[PASS] test_engine_contract_and_quantified_constraints\n";
    ++g_passed;
}

} // namespace helix_chc_test
