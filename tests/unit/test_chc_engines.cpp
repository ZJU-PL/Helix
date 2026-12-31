#include "test_chc_helpers.hpp"

namespace helix_chc_test {

void test_s2_adaptive_portfolio_and_cross_module_synergies() {
    // 1. :chc.accel option round-trip in OptionMap & ChcParams
    {
        NullLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.accel"));
        CHECK(opts.chc_accel() == true);
        ChcParams p1 = ChcParams::from_option_map(opts);
        CHECK(p1.accel == true);

        opts.set(":chc.accel", false);
        CHECK(opts.chc_accel() == false);
        CHECK(std::get<bool>(opts.get(":chc.accel")) == false);
        ChcParams p2 = ChcParams::from_option_map(opts);
        CHECK(p2.accel == false);

        opts.set_from_string(":chc.accel", "true");
        CHECK(opts.chc_accel() == true);

        opts.set(":reproducible-resource-limit", static_cast<int64_t>(250));
        ChcParams p3 = ChcParams::from_option_map(opts);
        CHECK(p3.resource_limit == 250);
    }

    // 2. Karr -> ChcSpacer automatic initial lemma seeding (converges at N <= 2!) +
    //    unsound caller lemma rejection on base facts.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L1a (Int Int) Bool)
            (declare-fun L1b (Int Int) Bool)
            (declare-fun L2a (Int Int) Bool)
            (declare-fun L2b (Int Int) Bool)
            (declare-fun Dead (Int) Bool)
            (assert (L1a 0 0))
            (assert (forall ((x Int) (y Int)) (=> (L1a x y) (L1b (+ x 1) y))))
            (assert (forall ((x Int) (y Int)) (=> (L1b x y) (L1a x (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (L1a x y) (L2a x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (L2a x y) (> y 0)) (L2b (- x 1) y))))
            (assert (forall ((x Int) (y Int)) (=> (L2b x y) (L2a x (- y 1)))))
            (assert (forall ((x Int)) (=> (Dead x) (Dead (+ x 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (L2a x y) (<= y 0) (distinct x 0)) false)))
            (assert (forall ((x Int)) (=> (and (Dead x) (= x 42)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SpacerConfig sc;
        sc.use_karr_invariants = true;
        // Inject an intentionally UNSOUND caller lemma on L1a (`x = 999`) to ensure Spacer rejects it!
        auto l1a_id = prob.find_rel(prob.rels[0].fn);
        CHECK(l1a_id.has_value());
        uint32_t l1a = 0;
        for (const RelSym& r : prob.rels) {
            if (r.name == "L1a") { l1a = r.id; break; }
        }
        sc.initial_lemmas[l1a].push_back(
            th.mk_eq(prob.rels[l1a].canonical_params[0], th.numeral(999, th.int_sort())));

        SpacerResult sr = ChcSpacer::solve(prob, sc);
        CHECK(sr.status == LBool::SAT);
        CHECK(sr.max_level_reached <= 12);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);

        // Also check direct Karr-closed query converges at N <= 2
        ChcProblem prob_karr = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (declare-fun Dead (Int) Bool)
            (assert (Inv 0 0 5))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (Inv x y z) (Inv (+ x 1) (+ y 2) z))))
            (assert (forall ((x Int)) (=> (Dead x) (Dead (+ x 1)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (Inv x y z) (distinct (+ (* 2 x) z) (+ y 5))) false)))
            (assert (forall ((x Int)) (=> (and (Dead x) (= x 42)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        SpacerConfig sc2;
        sc2.use_karr_invariants = true;
        SpacerResult sr2 = ChcSpacer::solve(prob_karr, sc2);
        CHECK(sr2.status == LBool::SAT);
        CHECK(sr2.max_level_reached <= 2);
        CHECK_MSG(ChcVerifier::verify_solution(prob_karr, sr2.solution, verr), verr);
    }

    // 3. ChcAccelerator wired into ChcSymex + CEX back-expansion verified against original clauses
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L (Int) Bool)
            (assert (L 0))
            (assert (forall ((x Int)) (=> (and (L x) (< x 400)) (L (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (L x) (= x 400)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Without acceleration, depth=8 cannot reach x=400
        SymexConfig no_acc;
        no_acc.max_depth = 8;
        no_acc.use_loop_acceleration = false;
        SymexResult sr_no = ChcSymex::solve(prob, no_acc);
        CHECK(sr_no.status == LBool::UNKNOWN);

        // With acceleration, depth=8 reaches x=400 and expands CEX back to 400 original steps!
        SymexConfig with_acc;
        with_acc.max_depth = 8;
        with_acc.use_loop_acceleration = true;
        SymexResult sr_yes = ChcSymex::solve(prob, with_acc);
        CHECK(sr_yes.status == LBool::UNSAT);
        CHECK(sr_yes.accel_clauses_added == 1);
        for (const CexNode& n : sr_yes.cex.nodes) {
            CHECK(n.clause_id < prob.clauses.size());
        }
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, sr_yes.cex, verr), verr);

        // Also via ChcSolver with engine="symex" and :chc.accel true
        ChcSolver solver(th);
        solver.params().engine = "symex";
        solver.params().accel = true;
        solver.params().symex_max_depth = 8;
        ChcSolveResult cr = solver.solve_problem(prob);
        CHECK(cr.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, cr.cex, verr), verr);
    }

    // 4. Strict timeout, cancellation, and reproducible resource limit enforcement
    //    (Adaptive portfolio end-to-end benchmarks live in tests/regress/chc/chc_portfolio_*.smt2.)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        // Nonlinear arithmetic loop requiring non-trivial invariants
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int Int Int) Bool)
            (assert (P 0 1 1))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (< x 100000)) (P (+ x 1) (+ y (* 2 x) 1) (+ z y)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (= x 100000) (< z 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // 4a. Pre-cancelled TimeoutHandler returns immediately with "cancelled"
        {
            TimeoutHandler cancelled_tmo;
            cancelled_tmo.request_cancel();
            ChcSolver solver(th);
            solver.params().engine = "auto";
            ChcSolveResult r = solver.solve_problem(prob, &cancelled_tmo);
            CHECK(r.status == LBool::UNKNOWN);
            CHECK(r.reason_unknown == "cancelled");
        }

        // 4b. Tiny resource_limit returns cleanly with "resource-out"
        {
            ChcSolver solver(th);
            solver.params().engine = "portfolio";
            solver.params().preprocess = false;
            solver.params().resource_limit = 5;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::UNKNOWN);
            CHECK(r.reason_unknown == "resource-out");
        }

        // 4c. Tight wall-clock timeout returns promptly (never hangs)
        {
            ChcSolver solver(th);
            solver.params().engine = "auto";
            solver.params().preprocess = false;
            solver.params().timeout_ms = 25;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::UNKNOWN || r.status == LBool::SAT);
            CHECK(r.stats.last_time_sec < 2.0);
        }
    }

    // 5. Direct ChcSolution::format_model rewrites explicit `(_ divisible 2)` -> `(= (mod A 2) 0)`
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem p2 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Q (Int) Bool)
            (assert (Q 0))
            (assert (forall ((x Int)) (=> (and (Q x) (= x 1)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolution sol2;
        std::string_view idx2[1] = {"2"};
        Term* qa[1] = {p2.rels[0].canonical_params[0]};
        Term* div2 = th.term("divisible", idx2, nullptr, qa);
        sol2.set(0, p2.rels[0].fn, p2.rels[0].canonical_params, div2);
        std::string fm = sol2.format_model(th, p2);
        CHECK_MSG(fm.find("divisible") == std::string::npos, fm);
        CHECK_MSG(fm.find("mod") != std::string::npos, fm);
    }

    std::cout << "[PASS] test_s2_adaptive_portfolio_and_cross_module_synergies\n";
    ++g_passed;
}

// =========================================================================
// Quic3-Style Quantified Array Invariant Engine & Quantified Verifier Tests
// =========================================================================

void test_quant_array_verifier_and_quic3_engine() {
    // 1. ChcVerifier::verify_solution on VALID and INVALID quantified array invariants
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
            (assert (inv ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 11) 0))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
                (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (i Int))
                (=> (inv f g x) (> (select g i) 0))))
        )", ok, err);
        CHECK_MSG(ok, err);

        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        const auto& cp = prob.rels[0].canonical_params;
        TermVariable* g_p = cp[1];
        TermVariable* x_p = cp[2];
        TermVariable* q = th.create_term_variable("q", is);
        std::array<TermVariable*, 1> qv{q};
        Term* sel_gq = th.term(th.get_select_fun(g_p->sort()), g_p, q);

        // 1a. Valid quantified invariant: (forall ((q Int)) (> (select g q) 0))
        {
            ChcSolution sol;
            Term* inv_body = th.forall(qv, th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(0, is)));
            sol.set(0, prob.rels[0].fn, cp, inv_body);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr),
                      "Valid quantified array invariant must pass ChcVerifier: " + verr);
        }

        // 1b. Invalid quantified invariant (fails transition store g x 2): (> (select g q) 5)
        {
            ChcSolution sol;
            Term* bad_trans = th.forall(qv, th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(5, is)));
            sol.set(0, prob.rels[0].fn, cp, bad_trans);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }

        // 1c. Invalid quantified invariant (fails base const 11): (> (select g q) 15)
        {
            ChcSolution sol;
            Term* bad_base = th.forall(qv, th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(15, is)));
            sol.set(0, prob.rels[0].fn, cp, bad_base);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }

        // 1d. Invalid quantified invariant (fails query for arbitrary i): (forall q. q < x => g[q] > 0)
        {
            ChcSolution sol;
            Term* bad_query = th.forall(
                qv, th.mk_implies(th.term(th.get_function(smtlib::LT, i2), q, x_p),
                                  th.term(th.get_function(smtlib::GT, i2), sel_gq, th.numeral(0, is))));
            sol.set(0, prob.rels[0].fn, cp, bad_query);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }
    }

    // 2. Bounded range quantified invariant verifier check (valid vs off-by-one invalid)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Loop (Int Int (Array Int Int) Int Int) Bool)
            (assert (forall ((L Int) (A (Array Int Int)) (c Int) (n Int))
                (=> (and (> L 0) (> n 0)) (Loop L 0 A c n))))
            (assert (forall ((L Int) (i Int) (A (Array Int Int)) (c Int) (n Int))
                (=> (and (Loop L i A c n) (< i n))
                    (Loop L (+ i 1) (store A (+ L i) c) c n))))
            (assert (forall ((L Int) (i Int) (A (Array Int Int)) (c Int) (n Int) (k Int))
                (=> (and (Loop L i A c n) (<= 0 k) (< k i) (< (select A (+ L k)) c)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        Sort* is = th.int_sort();
        Sort* i2[2] = {is, is};
        const auto& cp = prob.rels[0].canonical_params; // L, i, A, c, n
        TermVariable* q = th.create_term_variable("q", is);
        std::array<TermVariable*, 1> qv{q};
        Term* leq_f_t = th.term(th.get_function(smtlib::LEQ, i2), cp[0], q);
        Term* plus_li = th.term(th.get_function(smtlib::PLUS, i2), cp[0], cp[1]);
        Term* lt_f_t = th.term(th.get_function(smtlib::LT, i2), q, plus_li);
        Term* sel_aq = th.term(th.get_select_fun(cp[2]->sort()), cp[2], q);
        Term* ge_c = th.term(th.get_function(smtlib::GEQ, i2), sel_aq, cp[3]);
        Term* ge_i0 = th.term(th.get_function(smtlib::GEQ, i2), cp[1], th.numeral(0, is));

        // 2a. Valid bounded quantified invariant
        {
            ChcSolution sol;
            Term* valid_inv = th.mk_and(ge_i0, th.forall(qv, th.mk_implies(th.mk_and(leq_f_t, lt_f_t), ge_c)));
            sol.set(0, prob.rels[0].fn, cp, valid_inv);
            std::string verr;
            CHECK_MSG(ChcVerifier::verify_solution(prob, sol, verr),
                      "Valid bounded quantified invariant must verify: " + verr);
        }

        // 2b. Off-by-one invalid bounded quantified invariant: q <= L + i fails base i = 0!
        {
            ChcSolution sol;
            Term* bad_hi = th.term(th.get_function(smtlib::LEQ, i2), q, plus_li);
            Term* bad_inv = th.mk_and(ge_i0, th.forall(qv, th.mk_implies(th.mk_and(leq_f_t, bad_hi), ge_c)));
            sol.set(0, prob.rels[0].fn, cp, bad_inv);
            std::string verr;
            CHECK(!ChcVerifier::verify_solution(prob, sol, verr));
        }
    }

    // End-to-end Quic3 array benchmarks live in tests/regress/chc/chc_quic3_*.smt2.
    // 3. Cancellation safety on ChcQuantArray
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P ((Array Int Int) Int) Bool)
            (assert (P ((as const (Array Int Int)) 0) 0))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (P a i) (P (store a i 1) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (and (P a i) (< (select a 0) 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        QuantArrayResult r = ChcQuantArray::solve(prob, {}, &cancelled);
        CHECK(r.status == LBool::UNKNOWN);
    }

    std::cout << "[PASS] test_quant_array_verifier_and_quic3_engine\n";
    ++g_passed;
}

// =========================================================================
// Native Bit-Level IC3/PDR Engine (`ChcBitIc3`) Unit Tests
// =========================================================================

void test_bit_ic3_native_engine() {
    // End-to-end Bit-IC3 benchmarks live in tests/regress/chc/chc_bit_ic3_*.smt2.
    // Retain internal Bit-IC3 unit checks: Houdini-disabled IC3 core, exact CEX AST
    // decoding, programmatic 0-relation HornClause, eligibility guards, COI pruning, cancel.
    std::string verr;

    // 1. Pure IC3 core with Houdini disabled (linear & nonlinear BV CHC)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Loop ((_ BitVec 16)) Bool)
            (assert (forall ((x (_ BitVec 16))) (Loop (bvand x #xfffe))))
            (assert (forall ((x (_ BitVec 16)) (m (_ BitVec 16)))
                (=> (Loop x) (Loop (bvxor x (bvshl m #x0001))))))
            (assert (forall ((x (_ BitVec 16)))
                (=> (and (Loop x) (= (bvand x #x0001) #x0001)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(ChcBitIc3::is_applicable(prob));

        BitIc3Config no_h;
        no_h.use_unit_houdini = false;
        BitIc3Result r = ChcBitIc3::solve(prob, no_h);
        CHECK_MSG(r.status == LBool::SAT, "linear (no houdini) expected sat, got " + r.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);

        Theory th_nl;
        th_nl.set_logic(Logics::all_logic());
        ChcProblem prob_nl = parse_horn_script(th_nl, R"(
            (set-logic HORN)
            (declare-fun N ((_ BitVec 8)) Bool)
            (assert (N #x00))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (N x) (N y)) (N (bvadd x y)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (N x) (= x #x01)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        no_h.use_word_houdini = false;
        BitIc3Result r_nl = ChcBitIc3::solve(prob_nl, no_h);
        CHECK_MSG(r_nl.status == LBool::SAT, "nonlinear (no houdini) expected sat, got " + r_nl.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(prob_nl, r_nl.solution, verr), verr);
    }

    // 2. Exact ground CEX AST node decoding & programmatic 0-relation HornClause
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S ((_ BitVec 8)) Bool)
            (assert (S #x01))
            (assert (forall ((x (_ BitVec 8)))
                (=> (S x) (S (bvshl x #x01)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (S x) (= x #x00)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Result r = ChcBitIc3::solve(prob);
        CHECK_MSG(r.status == LBool::UNSAT, "2a expected unsat, got " + r.reason_unknown);
        CHECK(r.cex.valid);
        CHECK(r.cex.nodes.size() == 10); // fact + 8 shifts + query
        CHECK(r.cex.nodes[0].head_instance.has_value());
        CHECK(r.cex.nodes[0].head_instance->args.size() == 1);
        CHECK(r.cex.nodes[0].head_instance->args[0]->is_constant());
        CHECK(r.cex.nodes[0].head_instance->args[0]->as_const()->as_bigint() == BigInt(1));
        CHECK(r.cex.nodes[8].head_instance.has_value());
        CHECK(r.cex.nodes[8].head_instance->args[0]->as_const()->as_bigint() == BigInt(0));
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);

        // Programmatic direct query counterexample (no relations, quantifier-free HornClause)
        ChcProblem prob_dir(th);
        {
            Term* mask = th.bitvec_const(BigInt(0x0f), 8);
            TermVariable* xv = th.create_term_variable("x", mask->sort());
            Term* xor_args[2] = {xv, mask};
            Term* xored = th.term("bvxor", xor_args);
            HornClause dc;
            dc.constraint = th.mk_eq(xored, th.bitvec_const(BigInt(0xa5), 8));
            dc.vars = {xv};
            prob_dir.add_clause(std::move(dc));
        }
        BitIc3Result rdir = ChcBitIc3::solve(prob_dir);
        CHECK_MSG(rdir.status == LBool::UNSAT, "direct query expected unsat, got " + rdir.reason_unknown);
        CHECK(rdir.cex.valid && rdir.cex.nodes.size() == 1);
        CHECK_MSG(ChcVerifier::verify_counterexample(prob_dir, rdir.cex, verr), verr);
    }

    // 3. Eligibility guards (max_state_bits, non-BV, COI dead-bit pruning, bg const, cancel)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;

        ChcProblem prob32 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Wide ((_ BitVec 32)) Bool)
            (assert (Wide #x00000000))
            (assert (forall ((x (_ BitVec 32))) (=> (and (Wide x) (= x #x00000001)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BitIc3Config small_cfg;
        small_cfg.max_state_bits = 16;
        std::string why;
        CHECK(!ChcBitIc3::is_applicable(prob32, small_cfg, &why));
        CHECK(why == "max-state-bits-exceeded");
        BitIc3Result r_lim = ChcBitIc3::solve(prob32, small_cfg);
        CHECK(r_lim.status == LBool::UNKNOWN);
        CHECK(r_lim.reason_unknown.find("max-state-bits-exceeded") != std::string::npos);

        ChcProblem prob_int = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (= x 1)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        CHECK(!ChcBitIc3::is_applicable(prob_int));

        // COI dead state-bit pruning drops unused 32-bit param so small max_state_bits passes
        {
            Theory th_coi;
            th_coi.set_logic(Logics::all_logic());
            ChcProblem prob_coi = parse_horn_script(th_coi, R"(
                (set-logic HORN)
                (declare-fun S ((_ BitVec 8) (_ BitVec 32)) Bool)
                (assert (forall ((d (_ BitVec 32))) (S #x00 d)))
                (assert (forall ((x (_ BitVec 8)) (d (_ BitVec 32)) (d1 (_ BitVec 32)))
                    (=> (and (S x d) (= d1 d)) (S (bvadd x #x02) d1))))
                (assert (forall ((x (_ BitVec 8)) (d (_ BitVec 32)))
                    (=> (and (S x d) (= (bvand x #x01) #x01)) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            BitIc3Config coi_cfg;
            coi_cfg.max_state_bits = 16;
            CHECK(ChcBitIc3::is_applicable(prob_coi, coi_cfg));
            BitIc3Result r_coi = ChcBitIc3::solve(prob_coi, coi_cfg);
            CHECK_MSG(r_coi.status == LBool::SAT, "coi expected sat, got " + r_coi.reason_unknown);
            CHECK(r_coi.pruned_state_bits >= 32);
            CHECK_MSG(ChcVerifier::verify_solution(prob_coi, r_coi.solution, verr), verr);
        }

        {
            Theory th_bg;
            th_bg.set_logic(Logics::all_logic());
            ChcProblem prob_bg = parse_horn_script(th_bg, R"(
                (set-logic HORN)
                (declare-const k (_ BitVec 8))
                (declare-fun G ((_ BitVec 8)) Bool)
                (assert (G k))
                (assert (forall ((x (_ BitVec 8))) (=> (and (G x) (not (= x k))) false)))
            )", ok, err);
            CHECK_MSG(ok, err);
            CHECK(!ChcBitIc3::is_applicable(prob_bg));
        }

        TimeoutHandler cancelled;
        cancelled.request_cancel();
        BitIc3Result r_can = ChcBitIc3::solve(prob32, {}, &cancelled);
        CHECK(r_can.status == LBool::UNKNOWN);
        CHECK(r_can.reason_unknown == "cancelled");
    }

    std::cout << "[PASS] test_bit_ic3_native_engine\n";
    ++g_passed;
}

// =========================================================================
// GSpacer Global Guidance Tests (Anti-Unification, ConvexClosure, Subsume, Conjecture)
// =========================================================================

void test_gspacer_anti_unification_and_clustering() {
    Theory th;
    th.set_logic(Logics::all_logic());

    TermVariable* x = th.create_term_variable("x", th.int_sort());
    TermVariable* y = th.create_term_variable("y", th.int_sort());
    TermVariable* g = th.create_term_variable("g", th.bool_sort());
    TermVariable* rx = th.create_term_variable("rx", th.real_sort());
    TermVariable* ry = th.create_term_variable("ry", th.real_sort());

    Sort* i2[2] = {th.int_sort(), th.int_sort()};
    Sort* r2[2] = {th.real_sort(), th.real_sort()};
    FunctionSymbol* leq_i = th.get_function("<=", i2);
    FunctionSymbol* lt_i = th.get_function("<", i2);
    FunctionSymbol* lt_r = th.get_function("<", r2);
    FunctionSymbol* leq_r = th.get_function("<=", r2);
    FunctionSymbol* add_i = th.get_function("+", i2);
    FunctionSymbol* mul_i = th.get_function("*", i2);

    // 1. Structural anti-unification of guarded linear Int clauses:
    //    (or g (<= (+ x (* 2 y)) 10)) vs (or g (<= (+ x (* 2 y)) 20))
    {
        Term* lhs = th.term(add_i, x, th.term(mul_i, th.numeral(2, th.int_sort()), y));
        Term* c1 = th.mk_or(g, th.term(leq_i, lhs, th.numeral(10, th.int_sort())));
        Term* c2 = th.mk_or(g, th.term(leq_i, lhs, th.numeral(20, th.int_sort())));
        AntiUnifyResult au = anti_unify_terms(th, c1, c2);
        CHECK(au.ok);
        CHECK(au.placeholders.size() == 1);
        CHECK(au.subst_a.size() == 1 && au.subst_a[0] == Rational::value_of(10));
        CHECK(au.subst_b.size() == 1 && au.subst_b[0] == Rational::value_of(20));

        // Shared differing constant pair reuses the same placeholder variable
        Term* d1 = th.mk_and(th.term(leq_i, x, th.numeral(5, th.int_sort())),
                             th.term(leq_i, y, th.numeral(5, th.int_sort())));
        Term* d2 = th.mk_and(th.term(leq_i, x, th.numeral(7, th.int_sort())),
                             th.term(leq_i, y, th.numeral(7, th.int_sort())));
        AntiUnifyResult au_shared = anti_unify_terms(th, d1, d2);
        CHECK(au_shared.ok);
        CHECK(au_shared.placeholders.size() == 1);

        // Structurally incompatible clauses must fail anti-unification
        Term* bad = th.mk_and(g, th.term(leq_i, lhs, th.numeral(20, th.int_sort())));
        AntiUnifyResult au_bad = anti_unify_terms(th, c1, bad);
        CHECK(!au_bad.ok);
    }

    // 2. Structural anti-unification over Real rational constants (1/2 vs 1/4)
    {
        Term* r1 = th.mk_or(g, th.term(leq_r, rx, th.constant(Rational::value_of(1, 2), th.real_sort())));
        Term* r2t = th.mk_or(g, th.term(leq_r, rx, th.constant(Rational::value_of(1, 4), th.real_sort())));
        AntiUnifyResult au = anti_unify_terms(th, r1, r2t);
        CHECK(au.ok);
        CHECK(au.placeholders.size() == 1);
        CHECK(au.subst_a[0] == Rational::value_of(1, 2));
        CHECK(au.subst_b[0] == Rational::value_of(1, 4));
    }

    // 3. Canonical decomposition: Int strict tightening, Real strict `<`, duplicate-LHS tightening,
    //    and static contradiction detection
    {
        // `2*x < 4` over Int => `x <= 1`; duplicate `x <= 5` is subsumed by `x <= 1`
        Term* two_x = th.term(mul_i, th.numeral(2, th.int_sort()), x);
        std::vector<Term*> lits{
            th.term(lt_i, two_x, th.numeral(4, th.int_sort())),
            th.term(leq_i, x, th.numeral(5, th.int_sort())),
        };
        std::vector<NormAtom> atoms;
        CHECK(decompose_cube_atoms(lits, atoms));
        CHECK(atoms.size() == 1);
        CHECK(atoms[0].kind == GuideAtomKind::LinLeq);
        CHECK(atoms[0].is_int);
        CHECK(atoms[0].rhs == Rational::one());

        // Real strict inequality `<` preserved as LinLt with exact rational RHS
        std::vector<Term*> rlits{
            th.term(lt_r, rx, th.constant(Rational::value_of(3, 4), th.real_sort())),
            th.term(lt_r, ry, th.constant(Rational::value_of(1, 2), th.real_sort())),
        };
        std::vector<NormAtom> ratoms;
        CHECK(decompose_cube_atoms(rlits, ratoms));
        CHECK(ratoms.size() == 2);
        CHECK(ratoms[0].kind == GuideAtomKind::LinLt && !ratoms[0].is_int);
        CHECK(ratoms[1].kind == GuideAtomKind::LinLt && !ratoms[1].is_int);

        // Static contradiction: `2*x = 1` over Int
        std::vector<Term*> bad_eq{th.mk_eq(two_x, th.numeral(1, th.int_sort()))};
        std::vector<NormAtom> bad_atoms;
        CHECK(!decompose_cube_atoms(bad_eq, bad_atoms));

        // Static contradiction: `x = 1 /\ x = 2`
        std::vector<Term*> bad_eq2{
            th.mk_eq(x, th.numeral(1, th.int_sort())),
            th.mk_eq(x, th.numeral(2, th.int_sort())),
        };
        CHECK(!decompose_cube_atoms(bad_eq2, bad_atoms));

        // Regression: 0-arity uninterpreted background constants, ground UFs, and
        // ground-false / ground-true mod/div literals must be handled soundly!
        FunctionSymbol* bg_flag_fn = th.declare_fun("bg_flag", {}, th.bool_sort());
        FunctionSymbol* bg_k_fn = th.declare_fun("bg_k", {}, th.int_sort());
        Sort* i1[1] = {th.int_sort()};
        FunctionSymbol* uf_f_fn = th.declare_fun("uf_f", i1, th.int_sort());
        FunctionSymbol* mod_i = th.get_function("mod", i2);
        FunctionSymbol* div_i = th.get_function("div", i2);

        Term* bg_flag = th.term(bg_flag_fn);
        Term* bg_k = th.term(bg_k_fn);
        Term* bg_k_eq_1 = th.mk_eq(bg_k, th.numeral(1, th.int_sort()));
        Term* uf_eq = th.mk_eq(th.term(uf_f_fn, th.numeral(0, th.int_sort())),
                               th.numeral(1, th.int_sort()));
        Term* x_eq_5 = th.mk_eq(x, th.numeral(5, th.int_sort()));

        // 0-arity Bool background constant must NEVER be dropped
        CHECK(!eval_closed_bool(bg_flag).has_value());
        std::vector<NormAtom> bg_atoms;
        std::vector<Term*> lits_bg_bool{bg_flag, x_eq_5};
        CHECK(decompose_cube_atoms(lits_bg_bool, bg_atoms));
        CHECK(bg_atoms.size() == 2);

        // 0-arity Int background constant equality must NEVER be dropped
        CHECK(!eval_closed_bool(bg_k_eq_1).has_value());
        std::vector<Term*> lits_bg_int{bg_k_eq_1, x_eq_5};
        CHECK(decompose_cube_atoms(lits_bg_int, bg_atoms));
        CHECK(bg_atoms.size() == 2);

        // Ground UF equality must NEVER be dropped
        CHECK(!eval_closed_bool(uf_eq).has_value());
        std::vector<Term*> lits_uf{uf_eq, x_eq_5};
        CHECK(decompose_cube_atoms(lits_uf, bg_atoms));
        CHECK(bg_atoms.size() == 2);

        // Ground-false `(= (mod 3 2) 0)` must be detected as a contradiction, never dropped!
        Term* mod_false = th.mk_eq(
            th.term(mod_i, th.numeral(3, th.int_sort()), th.numeral(2, th.int_sort())),
            th.numeral(0, th.int_sort()));
        CHECK(eval_closed_bool(mod_false) == std::optional<bool>(false));
        std::vector<Term*> lits_mod_false{mod_false, x_eq_5};
        CHECK(!decompose_cube_atoms(lits_mod_false, bg_atoms));

        // Explicit `false` literal must also return false
        std::vector<Term*> lits_false{th.false_term(), x_eq_5};
        CHECK(!decompose_cube_atoms(lits_false, bg_atoms));

        // Provably closed tautologies (`(= (mod (- 204) 2) 0)`, `(<= (- 13) (div (- 11) 10))`)
        // with zero uninterpreted symbols ARE safely dropped
        Term* mod_true = th.mk_eq(
            th.term(mod_i, th.constant(Rational::value_of(-204), th.int_sort()),
                    th.numeral(2, th.int_sort())),
            th.numeral(0, th.int_sort()));
        Term* div_true = th.term(
            leq_i, th.constant(Rational::value_of(-13), th.int_sort()),
            th.term(div_i, th.constant(Rational::value_of(-11), th.int_sort()),
                    th.numeral(10, th.int_sort())));
        CHECK(eval_closed_bool(mod_true) == std::optional<bool>(true));
        CHECK(eval_closed_bool(div_true) == std::optional<bool>(true));
        std::vector<Term*> lits_taut{mod_true, div_true, x_eq_5};
        CHECK(decompose_cube_atoms(lits_taut, bg_atoms));
        CHECK(bg_atoms.size() == 1 && bg_atoms[0].kind == GuideAtomKind::LinEq);

        // Unspecified mod-by-zero must remain Opaque (neither dropped nor assumed false)
        Term* mod_zero = th.mk_eq(
            th.term(mod_i, th.numeral(5, th.int_sort()), th.numeral(0, th.int_sort())),
            th.numeral(0, th.int_sort()));
        CHECK(!eval_closed_bool(mod_zero).has_value());
        std::vector<Term*> lits_mod_zero{mod_zero, x_eq_5};
        CHECK(decompose_cube_atoms(lits_mod_zero, bg_atoms));
        CHECK(bg_atoms.size() == 2);
    }

    std::cout << "[PASS] test_gspacer_anti_unification_and_clustering\n";
    ++g_passed;
}

void test_gspacer_convex_closure_and_subsume() {
    // 1. Exact rational RREF affine hull on 1D collinear points in Q^3
    {
        std::vector<std::vector<Rational>> pts = {
            {Rational::value_of(-1001), Rational::value_of(2000), Rational::value_of(5)},
            {Rational::value_of(-1000), Rational::value_of(1998), Rational::value_of(5)},
            {Rational::value_of(-999), Rational::value_of(1996), Rational::value_of(5)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(pts);
        CHECK(cc.valid);
        CHECK(cc.dim == 3);
        CHECK(cc.affine_dim == 1);
        CHECK(cc.affine_eqs.size() == 2);
        CHECK(cc.param_ray_cones.size() == 1);
        // Verify every input point satisfies every discovered affine equality exactly!
        for (const auto& eq : cc.affine_eqs) {
            for (const auto& p : pts) {
                Rational lhs = Rational::zero();
                for (size_t j = 0; j < 3; ++j) lhs = lhs.add(eq.coeffs[j].mul(p[j]));
                CHECK(lhs == eq.rhs);
            }
        }
    }

    // 2. Exact 2D planar affine hull + 2D convex hull + ray-filtered polyhedral cone in Q^3
    {
        // Points on plane v_0 + v_1 - v_2 = -1: (0,0,1), (1,0,2), (1,1,3), (2,1,4), (2,2,5)
        std::vector<std::vector<Rational>> pts = {
            {Rational::value_of(0), Rational::value_of(0), Rational::value_of(1)},
            {Rational::value_of(1), Rational::value_of(0), Rational::value_of(2)},
            {Rational::value_of(1), Rational::value_of(1), Rational::value_of(3)},
            {Rational::value_of(2), Rational::value_of(1), Rational::value_of(4)},
            {Rational::value_of(2), Rational::value_of(2), Rational::value_of(5)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(pts);
        CHECK(cc.valid);
        CHECK(cc.affine_dim == 2);
        CHECK(cc.affine_eqs.size() == 1);
        for (const auto& p : pts) {
            Rational val = cc.affine_eqs[0].coeffs[0].mul(p[0])
                               .add(cc.affine_eqs[0].coeffs[1].mul(p[1]))
                               .add(cc.affine_eqs[0].coeffs[2].mul(p[2]));
            CHECK(val == cc.affine_eqs[0].rhs);
        }
        // 2D hull has bounding facets and ray cone filters out the advancing front walls!
        CHECK(cc.param_hull_ineqs.size() >= 4);
        CHECK(!cc.param_ray_cones.empty());
        CHECK(cc.param_ray_cones[0].size() < cc.param_hull_ineqs.size());
    }

    // 3. Exact non-integer LRA rational affine hull: (1/2, 3/4), (1/4, 7/8), (1/8, 15/16)
    //    Exact affine equality: v_0 + 2*v_1 = 2
    {
        std::vector<std::vector<Rational>> pts = {
            {Rational::value_of(1, 2), Rational::value_of(3, 4)},
            {Rational::value_of(1, 4), Rational::value_of(7, 8)},
            {Rational::value_of(1, 8), Rational::value_of(15, 16)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(pts);
        CHECK(cc.valid);
        CHECK(cc.affine_dim == 1);
        CHECK(cc.affine_eqs.size() == 1);
        CHECK(cc.affine_eqs[0].coeffs[0] == Rational::one());
        CHECK(cc.affine_eqs[0].coeffs[1] == Rational::two());
        CHECK(cc.affine_eqs[0].rhs == Rational::two());
    }

    // 4. End-to-end ChcGlobalGuide cluster -> Subsume (LIA opposite-drift, LRA zero-limit,
    //    and coefficient-varying SupportCluster)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (declare-fun RInv (Real Real) Bool)
            (assert (Inv 0 5000))
            (assert (RInv 0.0 1.0))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        ChcGlobalGuide guide(prob);
        uint32_t inv_id = 0;
        uint32_t rinv_id = 1;
        for (const RelSym& r : prob.rels) {
            if (r.name == "Inv") inv_id = r.id;
            if (r.name == "RInv") rinv_id = r.id;
        }
        TermVariable* x = prob.rels[inv_id].canonical_params[0];
        TermVariable* y = prob.rels[inv_id].canonical_params[1];
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        FunctionSymbol* leq_i = th.get_function("<=", i2);
        FunctionSymbol* geq_i = th.get_function(">=", i2);
        FunctionSymbol* add_i = th.get_function("+", i2);
        FunctionSymbol* mul_i = th.get_function("*", i2);

        // 4a. Opposite-drift cluster: (x <= 5001 /\ y >= 5002), (x <= 5002 /\ y >= 5003), (x <= 5003 /\ y >= 5004)
        std::vector<GuidanceCandidate> cands;
        for (int64_t k = 5001; k <= 5003; ++k) {
            std::vector<Term*> cube{
                th.term(leq_i, x, th.numeral(k, th.int_sort())),
                th.term(geq_i, y, th.numeral(k + 1, th.int_sort())),
            };
            cands.clear();
            guide.observe_lemma(inv_id, static_cast<uint32_t>(k - 5000), cube, cube, {}, cands);
        }
        CHECK(!cands.empty());
        bool found_affine_diff = false;
        for (const auto& c : cands) {
            if (std::string(c.origin_tag) == "subsume-affine") {
                // Must eliminate parameter and produce `x - y <= -1` (single relational lit!)
                CHECK(c.cube_lits.size() == 1);
                found_affine_diff = true;
            }
        }
        CHECK(found_affine_diff);

        // 4b. LRA shrinking-to-zero drift: (rx - ry > 1/2), (rx - ry > 1/4), (rx - ry > 1/8)
        TermVariable* rx = prob.rels[rinv_id].canonical_params[0];
        TermVariable* ry = prob.rels[rinv_id].canonical_params[1];
        Sort* r2[2] = {th.real_sort(), th.real_sort()};
        FunctionSymbol* gt_r = th.get_function(">", r2);
        FunctionSymbol* sub_r = th.get_function("-", r2);
        Term* diff_r = th.term(sub_r, rx, ry);
        std::vector<GuidanceCandidate> rcands;
        for (int64_t den : {2, 4, 8}) {
            std::vector<Term*> rcube{
                th.term(gt_r, diff_r, th.constant(Rational::value_of(1, den), th.real_sort())),
            };
            rcands.clear();
            guide.observe_lemma(rinv_id, 1, rcube, rcube, {}, rcands);
        }
        bool found_zero_limit = false;
        for (const auto& c : rcands) {
            if (std::string(c.origin_tag) == "subsume-zero-limit") found_zero_limit = true;
        }
        CHECK(found_zero_limit);

        // 4c. Coefficient-varying SupportCluster: x + y <= 10, x + 2*y <= 15, x + 3*y <= 20 => y <= 5
        std::vector<GuidanceCandidate> scands;
        for (int64_t k = 1; k <= 3; ++k) {
            Term* lhs = th.term(add_i, x, th.term(mul_i, th.numeral(k, th.int_sort()), y));
            std::vector<Term*> scube{
                th.term(leq_i, lhs, th.numeral(5 + 5 * k, th.int_sort())),
            };
            scands.clear();
            guide.observe_lemma(inv_id, static_cast<uint32_t>(k), scube, scube, {}, scands);
        }
        bool found_support_ray = false;
        for (const auto& c : scands) {
            if (std::string(c.origin_tag) == "support-ray-alone") found_support_ray = true;
        }
        CHECK(found_support_ray);
    }

    std::cout << "[PASS] test_gspacer_convex_closure_and_subsume\n";
    ++g_passed;
}

void test_gspacer_spacer_ablation_lia_lra_and_soundness() {
    // End-to-end GSpacer LIA/LRA/UNSAT/bg-const benchmarks live in
    // tests/regress/chc/chc_spacer_gspacer_*.smt2.
    // Retain the controlled ablation check proving Global Guidance off => UNKNOWN vs on => SAT.
    auto solve_with_cfg = [](const std::string& smt2, bool use_gg, LBool expected, const std::string& label) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);
        SpacerConfig sc;
        sc.use_global_guidance = use_gg;
        sc.max_level = 32;
        sc.max_pobs = 2000;
        TimeoutHandler tmo;
        tmo.set_timeout_ms(3000);
        SpacerResult r = ChcSpacer::solve(prob, sc, &tmo);
        CHECK_MSG(r.status == expected,
                  label + " (gg=" + std::string(use_gg ? "on" : "off") + ") expected " +
                      std::string(lbool_to_string(expected)) + " got " +
                      std::string(lbool_to_string(r.status)) + " [" + r.reason_unknown + "]");
        std::string verr;
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), label + " verify: " + verr);
        }
    };

    const std::string multi_phase_smt = R"(
        (set-logic HORN)
        (declare-fun inv (Int Int) Bool)
        (declare-fun fail () Bool)
        (assert (forall ((a Int) (b Int)) (=> (and (= a 0) (= b 5000)) (inv a b))))
        (assert (forall ((a Int) (b Int) (c Int) (d Int))
            (=> (and (inv a b) (= c (+ a 1)) (= d (ite (>= a 5000) (+ b 1) b))) (inv c d))))
        (assert (forall ((a Int) (b Int))
            (=> (and (inv a b) (= a 10000) (not (= a b))) fail)))
        (assert (=> fail false))
    )";
    solve_with_cfg(multi_phase_smt, /*use_gg=*/false, LBool::UNKNOWN, "gspacer_multi_phase_ablation_off");
    solve_with_cfg(multi_phase_smt, /*use_gg=*/true, LBool::SAT, "gspacer_multi_phase_ablation_on");

    std::cout << "[PASS] test_gspacer_spacer_ablation_lia_lra_and_soundness\n";
    ++g_passed;
}

// =========================================================================
// k-Induction (ChcKind) and Transition Power Abstraction (ChcTpa) Tests
// =========================================================================

} // namespace helix_chc_test
