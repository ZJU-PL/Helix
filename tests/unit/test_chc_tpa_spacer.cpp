#include "test_chc_helpers.hpp"

namespace helix_chc_test {

void test_tpa_and_kind_engines() {
    // 1. ChcKind: LIA 1-inductive safe (without aux invariants) & Karr/interval strengthened safe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 1))
            (assert (forall ((x Int)) (=> (Inv x) (Inv (+ x 2)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (<= x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg;
        cfg.use_karr_invariants = false;
        cfg.use_interval_bounds = false;
        KindResult kr = ChcKind::solve(prob, cfg);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LIA 1-inductive failed: " + kr.reason_unknown);
        CHECK(kr.k_reached == 1);
        CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);
    }

    // 2. ChcKind: LIA strictly k=2 deterministic functional invariant synthesis (Method 1 W_{k-1})
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((s Int) (x Int)) (=> (Inv s x) (Inv 1 s))))
            (assert (forall ((s Int) (x Int)) (=> (and (Inv s x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg;
        cfg.use_karr_invariants = false;
        cfg.use_interval_bounds = false;
        KindResult kr = ChcKind::solve(prob, cfg);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LIA k=2 functional failed: " + kr.reason_unknown);
        CHECK(kr.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);
    }

    // 3. ChcKind: LIA strictly k=2 NON-DETERMINISTIC synthesis (Method 2 sequential Craig interp)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((s Int) (x Int) (sp Int) (xp Int))
                (=> (and (Inv s x) (>= sp 1) (>= xp s)) (Inv sp xp))))
            (assert (forall ((s Int) (x Int)) (=> (and (Inv s x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg;
        cfg.use_karr_invariants = false;
        cfg.use_interval_bounds = false;
        KindResult kr = ChcKind::solve(prob, cfg);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LIA k=2 non-det failed: " + kr.reason_unknown);
        CHECK(kr.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);
    }

    // 4. ChcKind: LRA safe (Karr + k-induction) and LRA unsafe (verified CEX)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem safe_lra = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Real Real) Bool)
            (assert (Inv 0.0 1.0))
            (assert (forall ((x Real) (y Real))
                (=> (Inv x y) (Inv (+ x 0.5) (+ y 0.5)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (Inv x y) (<= y x)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr = ChcKind::solve(safe_lra);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind LRA safe failed: " + kr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(safe_lra, kr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem unsafe_lra = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvU (Real) Bool)
            (assert (InvU 0.0))
            (assert (forall ((x Real)) (=> (InvU x) (InvU (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (InvU x) (>= x 2.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult ur = ChcKind::solve(unsafe_lra);
        CHECK_MSG(ur.status == LBool::UNSAT, "ChcKind LRA unsafe failed: " + ur.reason_unknown);
        CHECK(ur.k_reached == 4);
        CHECK_MSG(ChcVerifier::verify_counterexample(unsafe_lra, ur.cex, verr), verr);
    }

    // 5. ChcKind: BV8 safe (k=1 and strictly k=2 functional W_{k-1}) and BV8 unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bv_k1 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvBv1 ((_ BitVec 8)) Bool)
            (assert (InvBv1 (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8)))
                (=> (InvBv1 x) (InvBv1 (bvand (bvadd x (_ bv2 8)) (_ bv254 8))))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (InvBv1 x) (= (bvand x (_ bv1 8)) (_ bv1 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr1 = ChcKind::solve(bv_k1);
        CHECK_MSG(kr1.status == LBool::SAT, "ChcKind BV8 k=1 failed: " + kr1.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(bv_k1, kr1.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bv_k2 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvBv2 ((_ BitVec 8) (_ BitVec 8)) Bool)
            (assert (InvBv2 (_ bv0 8) (_ bv0 8)))
            (assert (forall ((s (_ BitVec 8)) (x (_ BitVec 8)))
                (=> (InvBv2 s x) (InvBv2 (_ bv1 8) s))))
            (assert (forall ((s (_ BitVec 8)) (x (_ BitVec 8)))
                (=> (and (InvBv2 s x) (= x (_ bv255 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindConfig cfg2;
        cfg2.use_karr_invariants = false;
        cfg2.use_interval_bounds = false;
        KindResult kr2 = ChcKind::solve(bv_k2, cfg2);
        CHECK_MSG(kr2.status == LBool::SAT, "ChcKind BV8 k=2 failed: " + kr2.reason_unknown);
        CHECK(kr2.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_solution(bv_k2, kr2.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bv_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvBvU ((_ BitVec 8)) Bool)
            (assert (InvBvU (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8)))
                (=> (InvBvU x) (InvBvU (bvadd x (_ bv1 8))))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (InvBvU x) (= x (_ bv5 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult bu = ChcKind::solve(bv_unsafe);
        CHECK_MSG(bu.status == LBool::UNSAT, "ChcKind BV8 unsafe failed: " + bu.reason_unknown);
        CHECK(bu.k_reached == 5);
        CHECK_MSG(ChcVerifier::verify_counterexample(bv_unsafe, bu.cex, verr), verr);
    }

    // 6. ChcKind: Pure Bool safe & unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bool_safe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun SB (Bool Bool) Bool)
            (assert (SB true false))
            (assert (forall ((a Bool) (b Bool)) (=> (SB a b) (SB (not a) (not b)))))
            (assert (forall ((a Bool) (b Bool)) (=> (and (SB a b) (= a b)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult bs = ChcKind::solve(bool_safe);
        CHECK_MSG(bs.status == LBool::SAT, "ChcKind Bool safe failed: " + bs.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(bool_safe, bs.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem bool_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun SU (Bool Bool) Bool)
            (assert (SU false false))
            (assert (forall ((a Bool) (b Bool)) (=> (SU a b) (SU true a))))
            (assert (forall ((a Bool) (b Bool)) (=> (and (SU a b) a b) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult bu = ChcKind::solve(bool_unsafe);
        CHECK_MSG(bu.status == LBool::UNSAT, "ChcKind Bool unsafe failed: " + bu.reason_unknown);
        CHECK(bu.k_reached == 2);
        CHECK_MSG(ChcVerifier::verify_counterexample(bool_unsafe, bu.cex, verr), verr);
    }

    // 7. Multi-relation linear chains & cycles + 0-ary `fail` sink in BOTH ChcKind and ChcTpa
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem chain_safe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
            (declare-fun fail () Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (Q (+ x 1)))))
            (assert (forall ((x Int)) (=> (Q x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Q x) (<= x 0)) fail)))
            (assert (=> fail false))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr = ChcKind::solve(chain_safe);
        CHECK_MSG(kr.status == LBool::SAT, "ChcKind multi-rel cycle safe failed: " + kr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(chain_safe, kr.solution, verr), verr);

        TpaResult tr = ChcTpa::solve(chain_safe);
        CHECK_MSG(tr.status == LBool::SAT, "ChcTpa multi-rel cycle safe failed: " + tr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(chain_safe, tr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem chain_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P2 (Int) Bool)
            (declare-fun Q2 (Int) Bool)
            (assert (P2 0))
            (assert (forall ((x Int)) (=> (P2 x) (Q2 (+ x 1)))))
            (assert (forall ((x Int)) (=> (Q2 x) (P2 (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Q2 x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult ku = ChcKind::solve(chain_unsafe);
        CHECK_MSG(ku.status == LBool::UNSAT, "ChcKind multi-rel cycle unsafe failed: " + ku.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(chain_unsafe, ku.cex, verr), verr);

        TpaResult tu = ChcTpa::solve(chain_unsafe);
        CHECK_MSG(tu.status == LBool::UNSAT, "ChcTpa multi-rel cycle unsafe failed: " + tu.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(chain_unsafe, tu.cex, verr), verr);
    }

    // 8. ChcTpa: LIA two-phase safe (with 0-ary `fail` sink), LIA pure power interpolation safe & unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem two_phase = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun inv (Int Int Int) Bool)
            (declare-fun fail () Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (> a 0) (< b 0) (= c 1)) (inv a b c))))
            (assert (forall ((a Int) (b Int) (c Int) (ap Int) (bp Int) (cp Int))
                (=> (and (inv a b c)
                         (= ap (+ a 1))
                         (= bp (+ b 2))
                         (= cp (ite (>= b 0) (* 2 c) c)))
                    (inv ap bp cp))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (inv a b c) (<= c 1) (>= b a)) fail)))
            (assert (=> fail false))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaResult tr = ChcTpa::solve(two_phase);
        CHECK_MSG(tr.status == LBool::SAT, "ChcTpa two-phase safe failed: " + tr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(two_phase, tr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        // Pure TPA transition-power synthesis with Karr disabled (forces power interpolation!)
        ChcProblem lia_pow = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvPow (Int Int) Bool)
            (assert (InvPow 0 0))
            (assert (forall ((x Int) (y Int))
                (=> (InvPow x y) (InvPow (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (InvPow x y) (< y x)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tr2 = ChcTpa::solve(lia_pow, tcfg);
        CHECK_MSG(tr2.status == LBool::SAT, "ChcTpa LIA power safe failed: " + tr2.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(lia_pow, tr2.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        // Multi-step LIA unsafe through TPA levels 0..3 (Karr disabled)
        ChcProblem lia_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvU (Int) Bool)
            (assert (InvU 0))
            (assert (forall ((x Int)) (=> (InvU x) (InvU (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (InvU x) (= x 6)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tu = ChcTpa::solve(lia_unsafe, tcfg);
        CHECK_MSG(tu.status == LBool::UNSAT, "ChcTpa LIA multi-step unsafe failed: " + tu.reason_unknown);
        CHECK(tu.max_level_reached >= 2);
        CHECK_MSG(ChcVerifier::verify_counterexample(lia_unsafe, tu.cex, verr), verr);
    }

    // 9. ChcTpa: LRA safe (with Karr disabled to exercise LRA interpolation) & LRA unsafe
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem lra_safe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvR (Real Real) Bool)
            (assert (InvR 0.0 0.0))
            (assert (forall ((x Real) (y Real))
                (=> (InvR x y) (InvR (+ x 1.5) (+ y 0.5)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (InvR x y) (< x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tr = ChcTpa::solve(lra_safe, tcfg);
        CHECK_MSG(tr.status == LBool::SAT, "ChcTpa LRA safe failed: " + tr.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_solution(lra_safe, tr.solution, verr), verr);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem lra_unsafe = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun InvRU (Real) Bool)
            (assert (InvRU 0.0))
            (assert (forall ((x Real)) (=> (InvRU x) (InvRU (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (InvRU x) (>= x 2.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.use_karr_invariants = false;
        TpaResult tu = ChcTpa::solve(lra_unsafe, tcfg);
        CHECK_MSG(tu.status == LBool::UNSAT, "ChcTpa LRA unsafe failed: " + tu.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(lra_unsafe, tu.cex, verr), verr);
    }

    // 10. Clean rejections & edge cases (nonlinear, BV in TPA, no queries, 0-body query, timeout)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem nonlin = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int) (y Int)) (=> (and (P x) (P y)) (P (+ x y)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr_nl = ChcKind::solve(nonlin);
        CHECK(kr_nl.status == LBool::UNKNOWN);
        CHECK(kr_nl.reason_unknown == "nonlinear-chc");
        TpaResult tr_nl = ChcTpa::solve(nonlin);
        CHECK(tr_nl.status == LBool::UNKNOWN);
        CHECK(tr_nl.reason_unknown == "nonlinear-chc");
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem bv_only = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B (_ bv0 8)))
            (assert (forall ((x (_ BitVec 8))) (=> (and (B x) (= x (_ bv1 8))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaResult tr_bv = ChcTpa::solve(bv_only);
        CHECK(tr_bv.status == LBool::UNKNOWN);
        CHECK(tr_bv.reason_unknown == "bv-not-supported");
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem no_query = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun PNQ (Int) Bool)
            (assert (PNQ 0))
            (assert (forall ((x Int)) (=> (PNQ x) (PNQ (+ x 1)))))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr_nq = ChcKind::solve(no_query);
        CHECK(kr_nq.status == LBool::SAT);
        CHECK_MSG(ChcVerifier::verify_solution(no_query, kr_nq.solution, verr), verr);
        TpaResult tr_nq = ChcTpa::solve(no_query);
        CHECK(tr_nq.status == LBool::SAT);
        CHECK_MSG(ChcVerifier::verify_solution(no_query, tr_nq.solution, verr), verr);

        // Pre-cancelled timeout returns UNKNOWN cleanly
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        KindResult kr_c = ChcKind::solve(no_query, {}, &cancelled);
        CHECK(kr_c.status == LBool::UNKNOWN);
        TpaResult tr_c = ChcTpa::solve(no_query, {}, &cancelled);
        CHECK(tr_c.status == LBool::UNKNOWN);
    }
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem nullary_q = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun PZ (Int) Bool)
            (assert (PZ 0))
            (assert (not (= 42 42)))
        )", ok, err);
        CHECK_MSG(ok, err);
        KindResult kr_z = ChcKind::solve(nullary_q);
        CHECK_MSG(kr_z.status == LBool::UNSAT, "ChcKind nullary query failed: " + kr_z.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(nullary_q, kr_z.cex, verr), verr);
        TpaResult tr_z = ChcTpa::solve(nullary_q);
        CHECK_MSG(tr_z.status == LBool::UNSAT, "ChcTpa nullary query failed: " + tr_z.reason_unknown);
        CHECK_MSG(ChcVerifier::verify_counterexample(nullary_q, tr_z.cex, verr), verr);
    }

    // 11. Regression: canonical_params variable capture in 1-relation clauses (both UNSAT & SAT)
    {
        // 11a. UNSAT: `true => inv(0)`, `inv(0) /\ (p0 = 5) => inv(1)`, `inv(1) => false`
        // where `p0` is literally `prob.rels[0].canonical_params[0]`!
        Theory th;
        th.set_logic(Logics::all_logic());
        ChcProblem prob(th);
        Sort* is = th.int_sort();
        Sort* sorts[1] = {is};
        uint32_t rid = prob.add_fresh_rel("inv", sorts);
        TermVariable* p0 = prob.rels[rid].canonical_params[0];

        HornClause c_fact;
        c_fact.constraint = th.true_term();
        c_fact.head = RelApp{rid, {th.numeral(0, is)}};
        prob.add_clause(std::move(c_fact));

        HornClause c_trans;
        c_trans.body.push_back(RelApp{rid, {th.numeral(0, is)}});
        c_trans.constraint = th.mk_eq(p0, th.numeral(5, is));
        c_trans.head = RelApp{rid, {th.numeral(1, is)}};
        prob.add_clause(std::move(c_trans));

        HornClause c_query;
        c_query.body.push_back(RelApp{rid, {th.numeral(1, is)}});
        c_query.constraint = th.true_term();
        prob.add_clause(std::move(c_query));

        for (bool verify : {false, true}) {
            std::string verr;
            KindConfig kcfg;
            kcfg.verify_solution = verify;
            KindResult kr = ChcKind::solve(prob, kcfg);
            CHECK_MSG(kr.status == LBool::UNSAT,
                      "ChcKind canonical_params capture UNSAT regression failed: " + kr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, kr.cex, verr), verr);

            TpaConfig tcfg;
            tcfg.verify_solution = verify;
            TpaResult tr = ChcTpa::solve(prob, tcfg);
            CHECK_MSG(tr.status == LBool::UNSAT,
                      "ChcTpa canonical_params capture UNSAT regression failed: " + tr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, tr.cex, verr), verr);
        }
    }
    {
        // 11b. SAT: `(p0 = 0) => inv(1)`, `inv(0) => false`
        // where `p0` is `prob.rels[0].canonical_params[0]`!
        Theory th;
        th.set_logic(Logics::all_logic());
        ChcProblem prob(th);
        Sort* is = th.int_sort();
        Sort* sorts[1] = {is};
        uint32_t rid = prob.add_fresh_rel("inv", sorts);
        TermVariable* p0 = prob.rels[rid].canonical_params[0];

        HornClause c_fact;
        c_fact.constraint = th.mk_eq(p0, th.numeral(0, is));
        c_fact.head = RelApp{rid, {th.numeral(1, is)}};
        prob.add_clause(std::move(c_fact));

        HornClause c_query;
        c_query.body.push_back(RelApp{rid, {th.numeral(0, is)}});
        c_query.constraint = th.true_term();
        prob.add_clause(std::move(c_query));

        for (bool verify : {false, true}) {
            std::string verr;
            KindConfig kcfg;
            kcfg.verify_solution = verify;
            KindResult kr = ChcKind::solve(prob, kcfg);
            CHECK_MSG(kr.status == LBool::SAT,
                      "ChcKind canonical_params capture SAT regression failed: " + kr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob, kr.solution, verr), verr);

            TpaConfig tcfg;
            tcfg.verify_solution = verify;
            TpaResult tr = ChcTpa::solve(prob, tcfg);
            CHECK_MSG(tr.status == LBool::SAT,
                      "ChcTpa canonical_params capture SAT regression failed: " + tr.reason_unknown);
            CHECK_MSG(ChcVerifier::verify_solution(prob, tr.solution, verr), verr);
        }
    }

    // 12. Regression: 0-transition ChcTpa must never return unsound SAT when Init /\ Bad is
    //     UNKNOWN (e.g. nonlinear arithmetic) or SAT, even with verify_solution = false
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        // Truly UNSAT (x = 2, y = 3 satisfies x*x*x + y*y*y = 35 and x + y = 5) with 0 transitions
        ChcProblem nia_empty_tr = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P0 (Int Int) Bool)
            (assert (forall ((x Int) (y Int))
                (=> (= (+ (* x (* x x)) (* y (* y y))) 35) (P0 x y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P0 x y) (= (+ x y) 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        TpaConfig tcfg;
        tcfg.verify_solution = false;
        tcfg.use_karr_invariants = false;
        TpaResult tr = ChcTpa::solve(nia_empty_tr, tcfg);
        CHECK_MSG(tr.status != LBool::SAT,
                  "ChcTpa returned unsound SAT on 0-transition UNSAT problem with verify_solution=false");
        if (tr.status == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(nia_empty_tr, tr.cex, verr), verr);
        }
    }
    {
        // Also verify 0-transition SAT & UNSAT linear problems directly with verify_solution=false
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem empty_tr_unsat = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Q0 (Int) Bool)
            (assert (Q0 7))
            (assert (forall ((x Int)) (=> (and (Q0 x) (= x 7)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        TpaConfig tcfg;
        tcfg.verify_solution = false;
        tcfg.use_karr_invariants = false;
        TpaResult tu = ChcTpa::solve(empty_tr_unsat, tcfg);
        CHECK(tu.status == LBool::UNSAT);
        CHECK_MSG(ChcVerifier::verify_counterexample(empty_tr_unsat, tu.cex, verr), verr);
    }

    std::cout << "[PASS] test_tpa_and_kind_engines\n";
    ++g_passed;
}

// =========================================================================
// CHC v3 Integration Tests (All :chc.engine Modes, Multi-Theory Spacer MBP,
//                           and Adaptive Portfolio Routing)
// =========================================================================

void test_v3_integration_engines_and_portfolio() {
    // 1. OptionMap & ChcParams round-trip for all 9 :chc.engine modes and v3 feature flags
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.engine"));
        CHECK(opts.has_option(":chc.global-guidance"));
        CHECK(opts.has_option(":chc.bit-ic3"));
        CHECK(opts.has_option(":chc.quic3"));
        CHECK(opts.has_option(":chc.tpa"));
        CHECK(opts.has_option(":chc.kind"));
        CHECK(opts.has_option(":chc.ice"));

        const char* valid_engines[] = {
            "auto", "portfolio", "cegar", "spacer", "symex", "kind", "tpa", "bit-ic3", "quic3", "ice"
        };
        for (const char* eng : valid_engines) {
            opts.set_from_string(":chc.engine", eng);
            CHECK(opts.chc_engine() == eng);
            ChcParams cp = ChcParams::from_option_map(opts);
            CHECK(cp.engine == eng);
        }
        opts.set_from_string(":chc.engine", "bit_ic3");
        CHECK(opts.chc_engine() == "bit-ic3");

        bool threw = false;
        try {
            opts.set_from_string(":chc.engine", "not-a-real-engine");
        } catch (const std::exception&) {
            threw = true;
        }
        CHECK(threw);

        opts.set(":chc.global-guidance", false);
        opts.set(":chc.bit-ic3", false);
        opts.set(":chc.quic3", false);
        opts.set(":chc.tpa", false);
        opts.set(":chc.kind", false);
        opts.set(":chc.ice", false);
        ChcParams cp = ChcParams::from_option_map(opts);
        CHECK(!cp.use_global_guidance);
        CHECK(!cp.enable_bit_ic3);
        CHECK(!cp.enable_quic3);
        CHECK(!cp.enable_tpa);
        CHECK(!cp.enable_kind);
        CHECK(!cp.enable_ice);
    }

    auto solve_and_verify = [](const std::string& smt2,
                               const std::string& engine,
                               LBool expected,
                               const std::string& label,
                               const std::string& bv_enc = "auto") {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err, verr;
        ChcProblem prob = parse_horn_script(th, smt2, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);
        ChcSolver solver(th);
        solver.params().engine = engine;
        solver.params().bv_encoding = bv_enc;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == expected,
                  label + " [" + engine + "] got " + std::string(lbool_to_string(r.status)) +
                  " (" + r.reason_unknown + ")");
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), label + ": " + verr);
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), label + ": " + verr);
        }
    };

    // 2. Explicit :chc.engine kind (LIA k=2 safe, BV8 safe, LRA unsafe)
    {
        const std::string k2_lia = R"(
            (set-logic HORN)
            (declare-fun P (Int Int) Bool)
            (assert (P 0 0))
            (assert (forall ((x Int) (y Int))
                (=> (P x y) (P (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (P x y) (< x 0)) false)))
        )";
        solve_and_verify(k2_lia, "kind", LBool::SAT, "v3_kind_lia_safe");

        const std::string kind_bv = R"(
            (set-logic HORN)
            (declare-fun B ((_ BitVec 8)) Bool)
            (assert (B #x00))
            (assert (forall ((x (_ BitVec 8)))
                (=> (B x) (B (bvand (bvadd x #x02) #xfe)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (B x) (= (bvand x #x01) #x01)) false)))
        )";
        solve_and_verify(kind_bv, "kind", LBool::SAT, "v3_kind_bv_safe");

        const std::string kind_lra_unsat = R"(
            (set-logic HORN)
            (declare-fun R (Real) Bool)
            (assert (R 0.0))
            (assert (forall ((x Real)) (=> (R x) (R (+ x 0.5)))))
            (assert (forall ((x Real)) (=> (and (R x) (>= x 2.0)) false)))
        )";
        solve_and_verify(kind_lra_unsat, "kind", LBool::UNSAT, "v3_kind_lra_unsat");
    }

    // 3. Explicit :chc.engine tpa (two-phase LIA safe, LRA safe, multi-step LIA unsafe)
    {
        const std::string tpa_lia = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (> a 0) (< b 0) (= c 1)) (Inv a b c))))
            (assert (forall ((a Int) (b Int) (c Int) (ap Int) (bp Int) (cp Int))
                (=> (and (Inv a b c)
                         (= ap (+ a 1))
                         (= bp (+ b 2))
                         (= cp (ite (>= b 0) (* 2 c) c)))
                    (Inv ap bp cp))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Inv a b c) (<= c 1) (>= b a)) false)))
        )";
        solve_and_verify(tpa_lia, "tpa", LBool::SAT, "v3_tpa_lia_two_phase");
        solve_and_verify(tpa_lia, "auto", LBool::SAT, "v3_auto_lia_two_phase");

        const std::string tpa_lia_unsat = R"(
            (set-logic HORN)
            (declare-fun U (Int) Bool)
            (assert (U 0))
            (assert (forall ((x Int)) (=> (U x) (U (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (U x) (= x 12)) false)))
        )";
        solve_and_verify(tpa_lia_unsat, "tpa", LBool::UNSAT, "v3_tpa_lia_unsat");

        const std::string tpa_lra = R"(
            (set-logic HORN)
            (declare-fun S (Real Real) Bool)
            (assert (S 0.0 0.0))
            (assert (forall ((x Real) (y Real))
                (=> (S x y) (S (+ x 1.5) (+ y 0.5)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (S x y) (< x y)) false)))
        )";
        solve_and_verify(tpa_lra, "tpa", LBool::SAT, "v3_tpa_lra_safe");
        solve_and_verify(tpa_lra, "auto", LBool::SAT, "v3_auto_lra_safe");
    }

    // 4. Explicit :chc.engine bit-ic3 AND auto on bitwise BV16 safe loop + unsafe overflow
    {
        const std::string bv_bitwise = R"(
            (set-logic HORN)
            (declare-fun Loop ((_ BitVec 16)) Bool)
            (assert (forall ((x (_ BitVec 16)))
                (=> (= (bvand x #x0003) #x0000) (Loop x))))
            (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (Loop x) (= y (bvxor (bvshl x #x0002) #x0004))) (Loop y))))
            (assert (forall ((x (_ BitVec 16)))
                (=> (and (Loop x) (distinct (bvand x #x0003) #x0000)) false)))
        )";
        solve_and_verify(bv_bitwise, "bit-ic3", LBool::SAT, "v3_bit_ic3_bitwise_safe");
        solve_and_verify(bv_bitwise, "auto", LBool::SAT, "v3_auto_bitwise_safe");

        const std::string bv_unsafe = R"(
            (set-logic HORN)
            (declare-fun Shift ((_ BitVec 8)) Bool)
            (assert (Shift #x01))
            (assert (forall ((x (_ BitVec 8))) (=> (Shift x) (Shift (bvshl x #x01)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (Shift x) (= x #x80)) false)))
        )";
        solve_and_verify(bv_unsafe, "bit-ic3", LBool::UNSAT, "v3_bit_ic3_shift_unsat");
        solve_and_verify(bv_unsafe, "auto", LBool::UNSAT, "v3_auto_shift_unsat");
    }

    // 5. Explicit :chc.engine quic3 AND auto on Eldarica splitting3 (quantified array invariant)
    {
        const std::string splitting3 = R"(
            (set-logic HORN)
            (declare-fun inv ((Array Int Int) (Array Int Int) Int) Bool)
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)))
                (inv ((as const (Array Int Int)) 10)
                     ((as const (Array Int Int)) 11) 0)))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int))
                (=> (inv f g x) (inv (store f x 1) (store g x 2) (+ x 1)))))
            (assert (forall ((f (Array Int Int)) (g (Array Int Int)) (x Int) (i Int))
                (=> (inv f g x) (> (select g i) 0))))
        )";
        solve_and_verify(splitting3, "quic3", LBool::SAT, "v3_quic3_splitting3");
        solve_and_verify(splitting3, "auto", LBool::SAT, "v3_auto_splitting3");
    }

    // 6. Multi-phase LIA (GSpacer Global Guidance via auto + spacer)
    {
        const std::string multi_phase = R"(
            (set-logic HORN)
            (declare-fun inv (Int Int) Bool)
            (assert (inv 0 5000))
            (assert (forall ((x Int) (y Int))
                (=> (and (inv x y) (< x 5000)) (inv (+ x 1) y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (inv x y) (>= x 5000) (< x 10000)) (inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (inv x y) (= x 10000) (distinct y 10000)) false)))
        )";
        solve_and_verify(multi_phase, "spacer", LBool::SAT, "v3_spacer_gspacer_multiphase");
        solve_and_verify(multi_phase, "auto", LBool::SAT, "v3_auto_gspacer_multiphase");
    }

    // 7. Native DT MBP & BV MBP inside ChcSpacer (`project_cube_mbp`)
    {
        const std::string dt_spacer = R"(
            (set-logic HORN)
            (declare-datatypes ((Pair 0)) (((mkpair (fst Int) (snd Int)))))
            (declare-fun Inv (Pair) Bool)
            (assert (Inv (mkpair 0 0)))
            (assert (forall ((p Pair) (n Int))
                (=> (and (Inv p) (= n (+ (fst p) 1)))
                    (Inv (mkpair n (+ (snd p) 1))))))
            (assert (forall ((p Pair))
                (=> (and (Inv p) (distinct (fst p) (snd p))) false)))
        )";
        solve_and_verify(dt_spacer, "spacer", LBool::SAT, "v3_spacer_dt_mbp");
        solve_and_verify(dt_spacer, "auto", LBool::SAT, "v3_auto_dt_mbp");

        const std::string bv_native_spacer = R"(
            (set-logic HORN)
            (declare-fun BvInv ((_ BitVec 8) (_ BitVec 8)) Bool)
            (assert (BvInv #x00 #x00))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (BvInv x y) (BvInv (bvadd x #x01) (bvadd y #x01)))))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (BvInv x y) (distinct x y)) false)))
        )";
        solve_and_verify(bv_native_spacer, "spacer", LBool::SAT, "v3_spacer_bv_mbp", "native");
    }

    // 8. End-to-end SMT-LIB2 `(set-option :chc.engine ...)` routing through HelixSolver
    {
        auto run_smt2_script = [](const std::string& script) -> std::string {
            DefaultLogger logger;
            OptionMap opts(logger, true);
            HelixSolver solver(opts);
            std::ostringstream oss;
            SMTLIB2Parser parser(solver, opts, oss);
            std::istringstream iss(script);
            parser.parse_stream(iss);
            return oss.str();
        };

        std::string o1 = run_smt2_script(R"(
            (set-option :chc.engine quic3)
            (set-logic HORN)
            (declare-fun inv ((Array Int Int) Int) Bool)
            (assert (inv ((as const (Array Int Int)) 5) 0))
            (assert (forall ((a (Array Int Int)) (i Int))
                (=> (inv a i) (inv (store a i 7) (+ i 1)))))
            (assert (forall ((a (Array Int Int)) (i Int) (k Int))
                (=> (and (inv a i) (<= (select a k) 0)) false)))
            (check-sat)
        )");
        CHECK_MSG(o1.find("sat") != std::string::npos && o1.find("unsat") == std::string::npos, o1);

        std::string o2 = run_smt2_script(R"(
            (set-option :chc.engine bit-ic3)
            (set-logic HORN)
            (declare-fun P ((_ BitVec 8)) Bool)
            (assert (P #x00))
            (assert (forall ((x (_ BitVec 8))) (=> (P x) (P (bvadd x #x02)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (P x) (= (bvand x #x01) #x01)) false)))
            (check-sat)
        )");
        CHECK_MSG(o2.find("sat") != std::string::npos && o2.find("unsat") == std::string::npos, o2);
    }

    // 9. Strict cancellation check across all new explicit modes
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
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        for (const char* eng : {"kind", "tpa", "bit-ic3", "quic3", "auto"}) {
            TimeoutHandler cancelled;
            cancelled.request_cancel();
            ChcSolver solver(th);
            solver.params().engine = eng;
            solver.params().preprocess = false;
            ChcSolveResult r = solver.solve_problem(prob, &cancelled);
            CHECK_MSG(r.status == LBool::UNKNOWN, std::string("cancelled ") + eng);
            CHECK_MSG(r.reason_unknown == "cancelled",
                      std::string("cancelled reason ") + eng + ": " + r.reason_unknown);
        }
    }

    std::cout << "[PASS] test_v3_integration_engines_and_portfolio\n";
    ++g_passed;
}

void test_v4_integration_and_portfolio() {
    auto solve_and_verify = [](const std::string& script,
                               const std::string& engine,
                               LBool expected,
                               const std::string& label,
                               int64_t timeout_ms = 5000) {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, script, ok, err);
        CHECK_MSG(ok, label + " parse: " + err);
        ChcSolver solver(th);
        solver.params().engine = engine;
        solver.params().timeout_ms = timeout_ms;
        solver.params().verify_solution = true;
        ChcSolveResult res = solver.solve_problem(prob);
        CHECK_MSG(res.status == expected,
                  label + " (" + engine + ") expected=" + std::to_string(static_cast<int>(expected)) +
                  " got=" + std::to_string(static_cast<int>(res.status)) +
                  " reason=" + res.reason_unknown);
        std::string verr;
        if (expected == LBool::SAT) {
            CHECK_MSG(ChcVerifier::verify_solution(prob, res.solution, verr),
                      label + " verify_solution: " + verr);
        } else if (expected == LBool::UNSAT) {
            CHECK_MSG(ChcVerifier::verify_counterexample(prob, res.cex, verr),
                      label + " verify_cex: " + verr);
        }
    };

    auto run_smt2_script = [](const std::string& script) -> std::string {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        std::istringstream iss(script);
        parser.parse_stream(iss);
        return oss.str();
    };

    // 1. 2-variable sorted array CHC via auto & portfolio (Quic3 v2)
    {
        const std::string sorted_arr = R"(
            (set-logic HORN)
            (declare-fun Inv ((Array Int Int) Int Int) Bool)
            (assert (forall ((a (Array Int Int)) (n Int))
                (=> (and (>= n 0) (= a ((as const (Array Int Int)) 0)))
                    (Inv a 0 n))))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int))
                (=> (and (Inv a i n) (< i n))
                    (Inv (store a i i) (+ i 1) n))))
            (assert (forall ((a (Array Int Int)) (i Int) (n Int) (j Int) (k Int))
                (=> (and (Inv a i n) (>= i n) (<= 0 j) (< j k) (< k n)
                         (> (select a j) (select a k)))
                    false)))
        )";
        solve_and_verify(sorted_arr, "auto", LBool::SAT, "v4_2var_sorted_arr_auto");
        solve_and_verify(sorted_arr, "portfolio", LBool::SAT, "v4_2var_sorted_arr_port");
    }

    // 2. Nonlinear multi-body BV CHC (SAT & UNSAT) via auto & portfolio (ChcBitIc3 v2)
    {
        const std::string nonlin_bv_sat = R"(
            (set-logic HORN)
            (declare-fun Even ((_ BitVec 8)) Bool)
            (assert (Even #x00))
            (assert (Even #x02))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (Even x) (Even y)) (Even (bvadd x y)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (Even x) (= (bvand x #x01) #x01)) false)))
        )";
        solve_and_verify(nonlin_bv_sat, "auto", LBool::SAT, "v4_nonlin_bv_sat_auto");
        solve_and_verify(nonlin_bv_sat, "portfolio", LBool::SAT, "v4_nonlin_bv_sat_port");

        const std::string nonlin_bv_unsat = R"(
            (set-logic HORN)
            (declare-fun Reach ((_ BitVec 8)) Bool)
            (assert (Reach #x01))
            (assert (Reach #x02))
            (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (Reach x) (Reach y)) (Reach (bvadd x y)))))
            (assert (forall ((x (_ BitVec 8)))
                (=> (and (Reach x) (= x #x05)) false)))
        )";
        solve_and_verify(nonlin_bv_unsat, "auto", LBool::UNSAT, "v4_nonlin_bv_unsat_auto");
        solve_and_verify(nonlin_bv_unsat, "portfolio", LBool::UNSAT, "v4_nonlin_bv_unsat_port");
    }

    // 3. Split-TPA / LRA-Lin deep multi-step transition system via tpa & auto
    {
        const std::string lra_tpa = R"(
            (set-logic HORN)
            (declare-fun Inv (Real Real) Bool)
            (assert (Inv 0.0 0.0))
            (assert (forall ((x Real) (y Real))
                (=> (and (Inv x y) (< x 200.0))
                    (Inv (+ x 0.5) (+ y 1.0)))))
            (assert (forall ((x Real) (y Real))
                (=> (and (Inv x y) (>= x 200.0) (< y 400.0))
                    false)))
        )";
        solve_and_verify(lra_tpa, "tpa", LBool::SAT, "v4_lra_lin_tpa");
        solve_and_verify(lra_tpa, "auto", LBool::SAT, "v4_lra_lin_auto");
    }

    // 4. 3D multi-phase GSpacer CHC (ite phase transition) via spacer & portfolio
    {
        const std::string gspacer_3d = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int) Bool)
            (assert (Inv 0 200 400))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (Inv a b c)
                    (Inv (+ a 1)
                         (ite (<= 200 a) b (+ b 1))
                         (ite (<= 200 a) (+ c 2) c)))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Inv a b c) (>= b 400) (not (= c (* 2 a))))
                    false)))
        )";
        solve_and_verify(gspacer_3d, "spacer", LBool::SAT, "v4_gspacer_3d_spacer");
        solve_and_verify(gspacer_3d, "portfolio", LBool::SAT, "v4_gspacer_3d_port");
    }

    // 5. define-fun-rec + native declare-rel/declare-var/rule/query through portfolio
    {
        std::string o_rec = run_smt2_script(R"(
            (set-option :chc.engine portfolio)
            (set-logic HORN)
            (define-fun-rec sum_up ((n Int)) Int
                (ite (<= n 0) 0 (+ n (sum_up (- n 1)))))
            (declare-fun Inv (Int) Bool)
            (assert (forall ((n Int)) (=> (>= n 0) (Inv n))))
            (assert (forall ((n Int)) (=> (and (Inv n) (< (sum_up n) 0)) false)))
            (check-sat)
        )");
        CHECK_MSG(o_rec.find("sat") != std::string::npos && o_rec.find("unsat") == std::string::npos,
                  "v4_define_fun_rec: " + o_rec);

        std::string o_fp = run_smt2_script(R"(
            (set-option :chc.engine portfolio)
            (declare-rel P (Int Int))
            (declare-var x Int)
            (declare-var y Int)
            (rule (P 0 0))
            (rule (=> (P x y) (P (+ x 1) (+ y 1))))
            (query (and (P x y) (distinct x y)))
            (query (and (P x y) (= x 3) (= y 3)))
        )");
        auto p1 = o_fp.find("unsat");
        auto p2 = o_fp.find("sat", p1 == std::string::npos ? 0 : p1 + 5);
        CHECK_MSG(p1 != std::string::npos && p2 != std::string::npos,
                  "v4_native_fp_syntax: " + o_fp);
    }

    // 6. Tight timeout adherence in template interpolation with mod (no box-opt overrun)
    {
        const std::string mod_split = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int Int Int) Bool)
            (assert (Inv 0 0 0 500))
            (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int) (g Int) (h Int))
                (=> (and (Inv c a b d)
                         (= f (+ 1 a))
                         (= g (ite (<= 500 c) (+ (- 1) b) (+ 1 b)))
                         (= h (ite (>= c 500) (+ 1 d) (+ (- 1) d)))
                         (= e (mod (+ 1 c) 1000)))
                    (Inv e f g h))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int))
                (=> (and (Inv a b c d) (not (= c d)) (= b 2250)) false)))
        )";
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, mod_split, ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "cegar";
        solver.params().timeout_ms = 250;
        auto t0 = std::chrono::steady_clock::now();
        ChcSolveResult res = solver.solve_problem(prob);
        auto elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - t0).count();
        CHECK_MSG(res.status != LBool::UNSAT, "mod_split must not report spurious UNSAT");
        CHECK_MSG(elapsed_ms < 1500, "template-interp box timeout overran: " + std::to_string(elapsed_ms) + "ms");
    }

    // 7. Regression guard: internal @diff witness must be detected as a leaked aux symbol
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* arr_s = th.get_array_sort(th.int_sort(), th.int_sort());
        Term* a = th.term(th.declare_fun("a", {}, arr_s));
        Term* b = th.term(th.declare_fun("b", {}, arr_s));
        Sort* ps[2] = {arr_s, arr_s};
        FunctionSymbol* diff_fn = th.get_function(smtlib::DIFF, ps);
        Term* dt = th.term(diff_fn, a, b);
        CHECK_MSG(term_has_leaked_aux_symbol(dt), "@diff must be flagged by term_has_leaked_aux_symbol");
    }

    std::cout << "[PASS] test_v4_integration_and_portfolio\n";
    ++g_passed;
}

void test_v45_portfolio_observability_and_escalation() {
    // 1. Extracted chc_convex_closure.hpp standalone & ray-cone helper check
    {
        std::vector<std::vector<Rational>> tetra = {
            {Rational::value_of(0), Rational::value_of(0), Rational::value_of(0)},
            {Rational::value_of(2), Rational::value_of(0), Rational::value_of(0)},
            {Rational::value_of(0), Rational::value_of(2), Rational::value_of(0)},
            {Rational::value_of(0), Rational::value_of(0), Rational::value_of(2)},
        };
        ConvexClosureResult cc = ConvexClosure::compute(tetra);
        CHECK_MSG(cc.valid && cc.affine_dim == 3 && cc.param_hull_ineqs.size() == 4,
                  "3D simplex ConvexClosure via chc_convex_closure.hpp");
        auto cone = ConvexClosure::filter_ray_cone(
            cc.param_hull_ineqs,
            {Rational::value_of(1), Rational::value_of(1), Rational::value_of(1)});
        CHECK_MSG(cone.size() == 3, "3D simplex ray cone keeps the 3 non-negativity facets");
    }

    // 2. OptionMap & ChcParams round-trip for :chc.portfolio-max-rounds
    {
        DefaultLogger logger;
        OptionMap opts(logger, false);
        CHECK(opts.has_option(":chc.portfolio-max-rounds"));
        CHECK(opts.chc_portfolio_max_rounds() == 6);
        ChcParams def_p = ChcParams::from_option_map(opts);
        CHECK(def_p.portfolio_max_rounds == 6u);
        CHECK(def_p.logger == &logger);

        opts.set_from_string(":chc.portfolio-max-rounds", "0");
        CHECK(opts.chc_portfolio_max_rounds() == 0);
        CHECK(ChcParams::from_option_map(opts).portfolio_max_rounds == 0u);

        opts.set(":chc.portfolio-max-rounds", int64_t{4});
        CHECK(std::get<int64_t>(opts.get(":chc.portfolio-max-rounds")) == 4);
        CHECK(ChcParams::from_option_map(opts).portfolio_max_rounds == 4u);

        bool threw = false;
        try {
            opts.set(":chc.portfolio-max-rounds", int64_t{-1});
        } catch (const std::exception&) {
            threw = true;
        }
        CHECK(threw);
    }

    // 3. Geometric escalation budget helper: deterministic rlimit-first unbounded,
    //    proportional wall-clock bounded, final-round, and overflow safety
    {
        // Unbounded (remaining_ms == -1): zero wall-clock slicing, 3x geometric rlimit
        const uint64_t expected_rlimit[] = {300000ULL, 900000ULL, 2700000ULL, 8100000ULL, 24300000ULL};
        ChcRoundBudget prev;
        for (uint32_t r = 2; r <= 6; ++r) {
            ChcRoundBudget rb = compute_escalation_round_budget(r, 6u, -1, 4u);
            CHECK_MSG(rb.round == r, "round index");
            CHECK_MSG(rb.base_slice_ms == 0 && rb.symex_slice_ms == 0,
                      "unbounded escalation must NOT set wall-clock slices");
            CHECK_MSG(rb.base_slice_rlimit == expected_rlimit[r - 2],
                      "unbounded geo rlimit r=" + std::to_string(r) + " got " +
                          std::to_string(rb.base_slice_rlimit));
            CHECK_MSG(rb.symex_slice_rlimit > 0 && rb.symex_slice_rlimit <= rb.base_slice_rlimit,
                      "symex rlimit bounded by base rlimit");
            if (r > 2) {
                CHECK(rb.base_slice_rlimit > prev.base_slice_rlimit);
                CHECK(rb.spacer_max_pobs > prev.spacer_max_pobs);
                CHECK(rb.spacer_max_level > prev.spacer_max_level);
                CHECK(rb.kind_max_k > prev.kind_max_k);
                CHECK(rb.tpa_max_level > prev.tpa_max_level);
                CHECK(rb.tpa_max_refinements > prev.tpa_max_refinements);
                CHECK(rb.cegar_max_iterations > prev.cegar_max_iterations);
                CHECK(rb.bit_ic3_max_pobs > prev.bit_ic3_max_pobs);
                CHECK(rb.quic3_max_pobs > prev.quic3_max_pobs);
                CHECK(rb.symex_max_depth > prev.symex_max_depth);
                CHECK(rb.symex_max_states > prev.symex_max_states);
            }
            prev = rb;
        }

        // Bounded proportional wall-clock safety cap (2^rounds_left - 1 geometric share)
        ChcRoundBudget b2 = compute_escalation_round_budget(2u, 6u, 31000, 4u);
        ChcRoundBudget b3 = compute_escalation_round_budget(3u, 6u, 31000, 4u);
        ChcRoundBudget b5 = compute_escalation_round_budget(5u, 6u, 31000, 4u);
        CHECK(b2.base_slice_ms > 0 && b2.base_slice_ms < b3.base_slice_ms &&
              b3.base_slice_ms < b5.base_slice_ms);
        CHECK(b2.symex_slice_ms > 0 && b2.symex_slice_ms <= b2.base_slice_ms);
        ChcRoundBudget b_final = compute_escalation_round_budget(6u, 6u, 15000, 1u);
        CHECK(b_final.base_slice_ms == 15000); // final round, last engine gets full remainder
        ChcRoundBudget b_zero = compute_escalation_round_budget(3u, 6u, 0, 2u);
        CHECK(b_zero.base_slice_ms == 0 && b_zero.symex_slice_ms == 0);

        // High round number must never overflow
        ChcRoundBudget b_high = compute_escalation_round_budget(20u, 20u, -1, 2u);
        CHECK(b_high.base_slice_ms == 0);
        CHECK(b_high.base_slice_rlimit == 100000000ULL);
    }

    // 4. winning_engine + stage_trace + strict single-engine modes
    {
        const std::string lia_safe = R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (and (P x) (< x 50)) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
        )";
        for (const char* eng : {"cegar", "spacer", "kind", "tpa"}) {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, lia_safe, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = eng;
            solver.params().preprocess = false;
            solver.params().timeout_ms = 5000;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK_MSG(r.status == LBool::SAT, std::string("single-engine ") + eng);
            CHECK_MSG(r.stats.winning_engine == eng,
                      std::string("winning_engine expected ") + eng + " got " + r.stats.winning_engine);
            CHECK_MSG(solver.last_stats().winning_engine == eng, "last_stats() winning_engine");
            CHECK_MSG(r.stats.stage_trace.size() == 1u &&
                          r.stats.stage_trace[0].engine == eng &&
                          r.stats.stage_trace[0].round == 1u &&
                          r.stats.stage_trace[0].outcome == "sat",
                      std::string("strict single-engine stage_trace for ") + eng);
            CHECK(r.stats.portfolio_stages == 1u && r.stats.portfolio_rounds == 1u);
        }

        // Explicit bit-ic3 on pure LIA must record inapplicable and NEVER switch engines
        {
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, lia_safe, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = "bit-ic3";
            solver.params().preprocess = false;
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::UNKNOWN);
            CHECK(r.stats.winning_engine.empty());
            CHECK(!r.stats.stage_trace.empty());
            for (const auto& st : r.stats.stage_trace) {
                CHECK_MSG(st.engine == "bit-ic3" && st.outcome == "inapplicable",
                          "inapplicable bit-ic3 trace");
            }
        }

        // Explicit cegar on BV must stay strictly single-engine (never silently run symex!)
        {
            const std::string bv_hard = R"(
                (set-logic HORN)
                (declare-fun B ((_ BitVec 8)) Bool)
                (assert (B #x00))
                (assert (forall ((x (_ BitVec 8))) (=> (B x) (B (bvadd x #x01)))))
                (assert (forall ((x (_ BitVec 8))) (=> (and (B x) (= x #x03)) false)))
            )";
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, bv_hard, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            solver.params().engine = "cegar";
            solver.params().preprocess = false;
            solver.params().max_iterations = 1; // Force cegar to stop early without solving
            ChcSolveResult r = solver.solve_problem(prob);
            for (const auto& st : r.stats.stage_trace) {
                CHECK_MSG(st.engine != "symex" && st.engine != "bit-ic3" && st.engine != "kind",
                          "explicit cegar on BV must never switch to " + st.engine);
            }
        }

        // Trivial preprocess SAT sets winning_engine = "preprocess"
        {
            const std::string trivial_sat = R"(
                (set-logic HORN)
                (declare-fun P (Int) Bool)
                (assert (P 0))
            )";
            Theory th;
            th.set_logic(Logics::all_logic());
            bool ok = false;
            std::string err;
            ChcProblem prob = parse_horn_script(th, trivial_sat, ok, err);
            CHECK_MSG(ok, err);
            ChcSolver solver(th);
            ChcSolveResult r = solver.solve_problem(prob);
            CHECK(r.status == LBool::SAT);
            CHECK_MSG(r.stats.winning_engine == "preprocess", "trivial winning_engine");
            CHECK(!r.stats.stage_trace.empty() && r.stats.stage_trace[0].engine == "preprocess");
        }
    }

    // 5. Portfolio observability, verbose LogProxy output, and :chc.portfolio-max-rounds = 0
    {
        struct CaptureLogger final : public LogProxy {
            std::vector<std::string> lines;
            CaptureLogger() { level_ = LOGLEVEL_DEBUG; }
            void log(int /*lvl*/, const std::string& msg) override { lines.push_back(msg); }
        };
        const std::string lia_port = R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (< x 100)) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (distinct x y)) false)))
        )";
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, lia_port, ok, err);
        CHECK_MSG(ok, err);

        CaptureLogger cap;
        ChcSolver solver(th);
        solver.params().engine = "portfolio";
        solver.params().portfolio_max_rounds = 0; // Single round only
        solver.params().logger = &cap;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        CHECK_MSG(!r.stats.winning_engine.empty(), "portfolio winning_engine populated");
        CHECK_MSG(!r.stats.stage_trace.empty(), "portfolio stage_trace populated");
        for (const auto& st : r.stats.stage_trace) {
            CHECK_MSG(st.round <= 1u, "portfolio_max_rounds=0 must stay in round <= 1");
        }
        bool logged_trace = false;
        for (const auto& line : cap.lines) {
            if (line.find("winning_engine=" + r.stats.winning_engine) != std::string::npos &&
                line.find("trace=[") != std::string::npos) {
                logged_trace = true;
                break;
            }
        }
        CHECK_MSG(logged_trace, "verbose logger must emit winning_engine and stage trace");
    }

    // 6. portfolio_max_rounds = 0 vs >= 2 on a hard unsolved problem with tight timeout
    {
        const std::string hard_div = R"(
            (set-logic HORN)
            (declare-fun P (Int Int Int) Bool)
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (= x 1) (= y 1) (= z 0)) (P x y z))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (P x y z) (P (+ (* x 3) y) (+ x (* y 2)) (+ z 1)))))
            (assert (forall ((x Int) (y Int) (z Int))
                (=> (and (P x y z) (< (+ (* x x) (* y y)) (- 1))) false)))
        )";
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, hard_div, ok, err);
        CHECK_MSG(ok, err);

        ChcSolver s_single(th);
        s_single.params().engine = "auto";
        s_single.params().portfolio_max_rounds = 0;
        s_single.params().timeout_ms = 1200;
        ChcSolveResult r0 = s_single.solve_problem(prob);
        for (const auto& st : r0.stats.stage_trace) {
            CHECK_MSG(st.round <= 1u, "max_rounds=0 must never enter round >= 2");
        }

        ChcSolver s_esc(th);
        s_esc.params().engine = "auto";
        s_esc.params().portfolio_max_rounds = 3;
        s_esc.params().timeout_ms = 1500;
        ChcSolveResult r3 = s_esc.solve_problem(prob);
        CHECK_MSG(!r3.stats.stage_trace.empty(), "escalated trace non-empty");
        if (r3.status == LBool::UNKNOWN) {
            CHECK(r3.stats.winning_engine.empty());
        } else {
            CHECK(!r3.stats.winning_engine.empty());
        }
    }

    std::cout << "[PASS] test_v45_portfolio_observability_and_escalation\n";
    ++g_passed;
}

void test_bv_signed_and_horn_mode() {
    // 1. SMTLIB2Parser -horn mode: empty script and header-only `(set-logic HORN)` implicitly return `sat`
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        parser.set_horn_mode(true);
        CHECK(parser.parse_string("", "<empty>") == 0);
        CHECK_MSG(oss.str() == "sat\n", "Expected implicit sat on empty -horn script, got: " + oss.str());
    }
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        parser.set_horn_mode(true);
        CHECK(parser.parse_string("(set-logic HORN)\n", "<header-only>") == 0);
        CHECK_MSG(oss.str() == "sat\n", "Expected implicit sat on header-only -horn script, got: " + oss.str());
    }
    // Standard SMT2 mode (horn_mode=false) stays silent when no check-sat is present
    {
        DefaultLogger logger;
        OptionMap opts(logger, true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        CHECK(parser.parse_string("(set-logic HORN)\n", "<smt2-silent>") == 0);
        CHECK_MSG(oss.str().empty(), "Standard SMT2 must stay silent without check-sat, got: " + oss.str());
    }

    // 2. Signed word-level BV-to-LIA fast path: 32-bit signed relational invariant (bvsle + bvadd + const bvmul)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv ((_ BitVec 32) (_ BitVec 32)) Bool)
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (bvsle #x00000000 x) (bvsle x #x00000064) (= y (bvadd x #x00000002)))
                    (Inv x y))))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (Inv x y) (bvsle x #x00000064))
                    (Inv (bvadd x #x00000001) (bvadd y #x00000001)))))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (=> (and (Inv x y) (bvsle (bvadd y (bvmul #xffffffff x)) #x00000001))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BvSignedProfile spf = ChcBvSigned::analyze_profile(prob);
        CHECK(spf.signed_dominant);
        CHECK(spf.no_overflow_eligible);

        ChcSolver solver(th);
        solver.params().engine = "auto";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
        std::string mdl = solver.format_last_model();
        CHECK_MSG(mdl.find("ubv_to_int") == std::string::npos, mdl);
    }

    // 3. Signed wrap-around soundness: 8-bit signed overflow makes x reach negative (-128)!
    //    NoOverflow would think x >= 120 is inductive (SAT), so mandatory BV verification MUST reject
    //    NoOverflow and ExactModulo MUST soundly return UNSAT with a valid exact-BV counterexample!
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun P ((_ BitVec 8)) Bool)
            (assert (P #x7e))
            (assert (forall ((x (_ BitVec 8))) (=> (P x) (P (bvadd x #x01)))))
            (assert (forall ((x (_ BitVec 8))) (=> (and (P x) (bvslt x #x00)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::UNSAT, "Wrap-around overflow must be UNSAT, never unsound SAT!");
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
    }

    // 4. Phase 2 extended ops in signed domain: sign_extend, zero_extend, extract, bvult, bvashr, bvnot
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S ((_ BitVec 16) (_ BitVec 16)) Bool)
            (assert (forall ((a (_ BitVec 8)))
                (=> (bvsle #x00 a)
                    (S ((_ sign_extend 8) a) ((_ zero_extend 8) a)))))
            (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (S x y) (bvult x #x0010))
                    (S (bvashr x #x0001) (bvashr y #x0001)))))
            (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (=> (and (S x y) (not (= ((_ extract 7 0) x) ((_ extract 7 0) y))))
                    false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        BvSignedProfile spf = ChcBvSigned::analyze_profile(prob);
        CHECK(spf.signed_dominant);
        CHECK(!spf.no_overflow_eligible);

        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK(r.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    std::cout << "[PASS] test_bv_signed_and_horn_mode\n";
    ++g_passed;
}

void test_spacer_farkas_iuc_persistent_pob_and_ctp() {
    // 1. Direct unit check: equality splitting, re-merging, problem constant extraction,
    //    and Farkas linear combination + inductive bound weakening (`generalize_farkas_and_weaken`).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (<= x y) (>= x 8512)) (Inv x y))))
            (assert (forall ((x Int) (y Int)) (=> (Inv x y) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Problem constant extraction picks up 8512 and 1 cleanly
        std::vector<BigInt> pconsts = collect_problem_int_constants(prob);
        CHECK(std::binary_search(pconsts.begin(), pconsts.end(), BigInt(8512)));
        CHECK(std::binary_search(pconsts.begin(), pconsts.end(), BigInt(1)));

        // Equality splitting -> half-spaces -> re-merge roundtrip
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Term* eq_x = th.mk_eq(x, th.numeral(10, th.int_sort()));
        std::vector<Term*> split = split_arith_equalities_for_mic(th, {eq_x});
        CHECK_MSG(split.size() == 2, "expected equality to split into 2 half-spaces");
        remerge_arith_equalities_after_mic(th, split);
        CHECK_MSG(split.size() == 1, "expected opposite half-spaces to re-merge into 1 equality");

        // Farkas combination: point bounds `x >= 5 /\ y <= 4` blocked at body_lvl=1 (checking both
        // fact and transition clauses with self-inductiveness) collapse into `y - x <= -1` at INF_LEVEL!
        ChcPropSolver prop(prob);
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        Term* lit_x = th.term(th.get_function(smtlib::GEQ, i2), x, th.numeral(5, th.int_sort()));
        Term* lit_y = th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(4, th.int_sort()));
        FarkasIucOutcome iuc = generalize_farkas_and_weaken(
            th, prop, prob, 0, 1, {lit_x, lit_y}, 2, nullptr, &pconsts, /*enable_farkas=*/true);
        CHECK_MSG(iuc.improved && iuc.farkas_hits >= 1u && iuc.lits.size() == 1u,
                  "expected Farkas combination to compress 2 point bounds into 1 difference literal");
        CHECK_MSG(iuc.block_level == ChcPropSolver::INF_LEVEL,
                  "expected combined difference literal `y - x <= -1` to be self-inductive at INF_LEVEL");
    }

    // 2. Nonlinear 2-body difference-invariant CHC solved by Spacer (Farkas + Persistent POB)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Step (Int Int Int) Bool)
            (declare-fun Comb (Int Int Int) Bool)
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (<= a b) (<= b c)) (Step a b c))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int))
                (=> (and (Step a b c) (<= c d)) (Step a b d))))
            (assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int))
                (=> (and (Step a b c) (Step c d e)) (Comb a b e))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Comb a b c) (> a c)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "nonlinear diff CHC expected SAT: " + r.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 3. Multi-location CFG (5 locations + state-machine thresholds) exercising recursive CTP & persistent POB
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L0 (Int Int) Bool)
            (declare-fun L1 (Int Int) Bool)
            (declare-fun L2 (Int Int) Bool)
            (declare-fun L3 (Int Int) Bool)
            (declare-fun L4 (Int Int) Bool)
            (assert (L0 8512 0))
            (assert (forall ((s Int) (k Int)) (=> (and (L0 s k) (<= s 8512)) (L1 8560 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L1 s k) (<= s 8560)) (L2 8576 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L2 s k) (<= s 8576)) (L3 8641 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L3 s k) (<= s 8641)) (L4 8656 (+ k 1)))))
            (assert (forall ((s Int) (k Int)) (=> (and (L4 s k) (< k 10)) (L0 8512 k))))
            (assert (forall ((s Int) (k Int)) (=> (and (L4 s k) (< s 8656)) false)))
            (assert (forall ((s Int) (k Int)) (=> (and (L3 s k) (< k 3)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().preprocess = false;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::SAT, "5-loc CFG SAT failed: " + r.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r.solution, verr), verr);
    }

    // 4. Multi-location UNSAT soundness check under persistent POB + multi-step CTP
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S0 (Int Int) Bool)
            (declare-fun S1 (Int Int) Bool)
            (declare-fun S2 (Int Int) Bool)
            (declare-fun S3 (Int Int) Bool)
            (assert (S0 0 0))
            (assert (forall ((x Int) (y Int)) (=> (S0 x y) (S1 (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (S1 x y) (S2 (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (S2 x y) (S3 (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (S3 x y) (S0 x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (S3 x y) (= x 6) (= y 12)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().preprocess = false;
        solver.params().timeout_ms = 5000;
        ChcSolveResult r = solver.solve_problem(prob);
        CHECK_MSG(r.status == LBool::UNSAT, "4-loc CFG UNSAT failed: " + r.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(prob, r.cex, verr), verr);
    }

    // 5. Zero-overhead native Simplex Farkas extraction (`extract_farkas=true`) & CEGAR diamond backward-subsumption soundness
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (forall ((x Int) (y Int)) (=> (and (<= x y) (<= x 8640)) (Inv x y))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 8640)) (Inv (+ x 1) (+ y 1)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcPropSolver prop(prob);
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        Term* lx = th.term(th.get_function(smtlib::GEQ, i2), x, th.numeral(10, th.int_sort()));
        Term* ly = th.term(th.get_function(smtlib::LEQ, i2), y, th.numeral(9, th.int_sort()));
        std::array<Term*, 2> cl{lx, ly};
        PropCheckResult pr = prop.check_rel_transition(0, 0, cl, false, /*extract_farkas=*/true);
        CHECK_MSG(pr.status == LBool::UNSAT, "expected UNSAT on base clause");
        CHECK_MSG(!pr.farkas_lits.empty(), "expected zero-overhead Simplex Farkas extraction to return exact half-spaces");

        // Diamond CFG verifying CEGAR backward subsumption never drops sibling incoming edges
        ChcProblem dprob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun S0 (Int) Bool)
            (declare-fun S1 (Int) Bool)
            (declare-fun S2 (Int) Bool)
            (declare-fun S3 (Int) Bool)
            (assert (S0 0))
            (assert (forall ((x Int)) (=> (and (S0 x) (< x 5)) (S0 (+ x 1)))))
            (assert (forall ((x Int)) (=> (S0 x) (S1 x))))
            (assert (forall ((x Int)) (=> (and (S0 x) (>= x 2)) (S2 x))))
            (assert (forall ((x Int)) (=> (S1 x) (S3 x))))
            (assert (forall ((x Int)) (=> (S2 x) (S3 x))))
            (assert (forall ((x Int)) (=> (and (S3 x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver csolver(th);
        csolver.params().engine = "cegar";
        csolver.params().template_interp = false;
        csolver.params().timeout_ms = 5000;
        ChcSolveResult cr = csolver.solve_problem(dprob);
        CHECK_MSG(cr.status == LBool::SAT, "CEGAR diamond CFG expected SAT: " + cr.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(dprob, cr.solution, verr), verr);
    }

    // 6. Sound DAG-memoized nonlinear counterexample verification (fib(16): >10000 tree nodes, <40 DAG nodes)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem fib_prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Fib (Int Int) Bool)
            (assert (Fib 0 0))
            (assert (Fib 1 1))
            (assert (forall ((n Int) (r1 Int) (r2 Int))
                (=> (and (>= n 2) (Fib (- n 1) r1) (Fib (- n 2) r2))
                    (Fib n (+ r1 r2)))))
            (assert (forall ((r Int)) (=> (and (Fib 16 r) (= r 987)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcSolver solver(th);
        solver.params().engine = "spacer";
        solver.params().preprocess = false;
        solver.params().timeout_ms = 5000;
        ChcSolveResult fr = solver.solve_problem(fib_prob);
        CHECK_MSG(fr.status == LBool::UNSAT, "Fib(16) expected UNSAT: " + fr.reason_unknown);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(fib_prob, fr.cex, verr, nullptr, "auto", &fr.cex), verr);
        CHECK_MSG(fr.cex.nodes.size() <= 64u, "Expected compact DAG counterexample for Fib(16)");
    }

    std::cout << "[PASS] test_spacer_farkas_iuc_persistent_pob_and_ctp\n";
    ++g_passed;
}

void test_spacer_expand_bnd_concretize_and_mbi() {
    // 1. Multi-theory Model-Based Interpolation (MBI): LIA (forward & reverse CNF), Array+LIA, and DT+LIA
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* i_s = th.int_sort();
        Sort* i2[2] = {i_s, i_s};
        TermVariable* x = th.create_term_variable("x", i_s);
        TermVariable* y = th.create_term_variable("y", i_s);
        TermVariable* a_loc = th.create_term_variable("a_loc", i_s);
        TermVariable* b_loc = th.create_term_variable("b_loc", i_s);

        // A: a_loc >= 0 /\ x = a_loc + 5 /\ y = a_loc + 2  (implies x - y = 3 /\ x >= 5)
        // B: b_loc >= 0 /\ x + b_loc <= 4                  (implies x <= 4)
        std::array<Term*, 3> fa_arr3{
            th.term(th.get_function(smtlib::GEQ, i2), a_loc, th.numeral(0, i_s)),
            th.mk_eq(x, th.term(th.get_function(smtlib::PLUS, i2), a_loc, th.numeral(5, i_s))),
            th.mk_eq(y, th.term(th.get_function(smtlib::PLUS, i2), a_loc, th.numeral(2, i_s))),
        };
        Term* fa = th.mk_and(fa_arr3);
        Term* fb = th.mk_and(
            th.term(th.get_function(smtlib::GEQ, i2), b_loc, th.numeral(0, i_s)),
            th.term(th.get_function(smtlib::LEQ, i2),
                    th.term(th.get_function(smtlib::PLUS, i2), x, b_loc),
                    th.numeral(4, i_s)));
        std::vector<TermVariable*> shared{x, y};
        mbp::MbiConfig cfg;
        cfg.verify_interpolant = true;
        mbp::MbiResult mr = mbp::compute_mbi_interpolant(th, fa, fb, shared, {}, cfg);
        CHECK_MSG(mr.status == mbp::MbiStatus::INTERPOLATED && mr.interpolant != nullptr,
                  "MBI LIA forward interpolation failed");

        cfg.reverse_polarity = true;
        mbp::MbiResult mr_rev = mbp::compute_mbi_interpolant(th, fa, fb, shared, {}, cfg);
        CHECK_MSG(mr_rev.status == mbp::MbiStatus::INTERPOLATED && mr_rev.interpolant != nullptr,
                  "MBI LIA reverse CNF interpolation failed");

        // Array + LIA MBI: A: a_arr = store(a0, 0, 7) /\ v = select(a_arr, 0), B: v < 5
        Sort* arr_s = th.get_array_sort(i_s, i_s);
        TermVariable* a0 = th.create_term_variable("a0", arr_s);
        TermVariable* a1 = th.create_term_variable("a1", arr_s);
        TermVariable* v = th.create_term_variable("v", i_s);
        Sort* st_ps[3] = {arr_s, i_s, i_s};
        Sort* sel_ps[2] = {arr_s, i_s};
        Term* fa_arr = th.mk_and(
            th.mk_eq(a1, th.term(th.get_function(smtlib::STORE, st_ps), a0, th.numeral(0, i_s), th.numeral(7, i_s))),
            th.mk_eq(v, th.term(th.get_function(smtlib::SELECT, sel_ps), a1, th.numeral(0, i_s))));
        Term* fb_arr = th.term(th.get_function(smtlib::LT, i2), v, th.numeral(5, i_s));
        std::vector<TermVariable*> sh_arr{v};
        cfg.reverse_polarity = false;
        mbp::MbiResult mr_arr = mbp::compute_mbi_interpolant(th, fa_arr, fb_arr, sh_arr, {}, cfg);
        CHECK_MSG(mr_arr.status == mbp::MbiStatus::INTERPOLATED && mr_arr.interpolant != nullptr,
                  "MBI Array+LIA interpolation failed");

        // Datatype + LIA MBI: A: lst = Cons(hd_loc, Nil) /\ hd_loc >= 10, B: is-Nil(lst) \/ head(lst) < 5
        SortSymbol* dt_sym = th.declare_datatype_symbol("MbiList", 0);
        Sort* dt_s = th.get_sort("MbiList", {}, {});
        DataTypeConstructor d_nil;
        d_nil.name = th.intern_string("MbiNil");
        DataTypeConstructor d_cons;
        d_cons.name = th.intern_string("MbiCons");
        d_cons.selectors = {th.intern_string("mbi_hd"), th.intern_string("mbi_tl")};
        d_cons.selector_sorts = {i_s, dt_s};
        th.register_datatype_constructors(dt_sym, {}, {d_nil, d_cons});

        TermVariable* lst = th.create_term_variable("lst", dt_s);
        TermVariable* hd_loc = th.create_term_variable("hd_loc", i_s);
        FunctionSymbol* f_nil = th.get_function_with_result("MbiNil", {}, dt_s, {});
        Sort* cons_ps[2] = {i_s, dt_s};
        FunctionSymbol* f_cons = th.get_function_with_result("MbiCons", {}, dt_s, cons_ps);
        Sort* dt1[1] = {dt_s};
        FunctionSymbol* f_hd = th.get_function_with_result("mbi_hd", {}, i_s, dt1);
        std::string_view idx_nil[1] = {"MbiNil"};
        FunctionSymbol* f_is_nil = th.get_function_with_result(smtlib::IS, idx_nil, th.bool_sort(), dt1);

        Term* fa_dt = th.mk_and(
            th.mk_eq(lst, th.term(f_cons, hd_loc, th.term(f_nil))),
            th.term(th.get_function(smtlib::GEQ, i2), hd_loc, th.numeral(10, i_s)));
        Term* fb_dt = th.mk_or(
            th.term(f_is_nil, lst),
            th.term(th.get_function(smtlib::LT, i2), th.term(f_hd, lst), th.numeral(5, i_s)));
        std::vector<TermVariable*> sh_dt{lst};
        mbp::MbiResult mr_dt = mbp::compute_mbi_interpolant(th, fa_dt, fb_dt, sh_dt, {}, cfg);
        CHECK_MSG(mr_dt.status == mbp::MbiStatus::INTERPOLATED && mr_dt.interpolant != nullptr,
                  "MBI Datatype+LIA interpolation failed");
    }

    // 2. Spacer `expand_bnd` generalizer over Real & Int inequalities with UNSAT-core shrinking
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun R (Real Real) Bool)
            (assert (forall ((x Real) (y Real)) (=> (and (>= x 0.0) (>= y 0.0) (<= (- x y) 0.0)) (R x y))))
            (assert (forall ((x Real) (y Real)) (=> (and (R x y) (<= y 100.0)) (R (+ x 0.5) (+ y 1.0)))))
            (assert (forall ((x Real) (y Real)) (=> (and (R x y) (> (- x y) 10.0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcPropSolver prop(prob);
        auto rconsts = collect_problem_rational_constants(prob, 64u);
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Sort* r_s = th.real_sort();
        Sort* r2[2] = {r_s, r_s};
        // Blocked cube at base: (x - y >= 10.0) /\ (y >= 5.0) -> expand_bnd should weaken (x - y >= 10.0) -> (x - y >= 0.5) or (> 0) / shrink!
        Term* l1 = th.term(th.get_function(smtlib::GEQ, r2),
                           th.term(th.get_function(smtlib::MINUS, r2), x, y),
                           th.constant(Rational::value_of(10, 1), r_s));
        Term* l2 = th.term(th.get_function(smtlib::GEQ, r2), y, th.constant(Rational::value_of(5, 1), r_s));
        std::vector<Term*> cube{l1, l2};
        FarkasIucOutcome out = generalize_farkas_and_weaken(
            th, prop, prob, 0, 0, cube, 1, nullptr, nullptr, /*enable_farkas=*/false,
            &rconsts, /*enable_expand_bnd=*/true);
        CHECK_MSG(out.improved && out.weaken_hits > 0 && !out.lits.empty(),
                  "Expected Real expand_bnd to weaken/shrink cube over problem rational constants");
    }

    // 3. GSpacer `Concretize`: exact sound splitting of multi-variable linear inequality at model values
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (< x 50)) (Inv (+ x 1) (+ y 2)))))
            (assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> x y)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);
        ChcGlobalGuide guide(prob);
        TermVariable* x = prob.rels[0].canonical_params[0];
        TermVariable* y = prob.rels[0].canonical_params[1];
        Sort* i_s = th.int_sort();
        Sort* i2[2] = {i_s, i_s};
        // Inequality `x + y <= 10`, split_var = {x}, model = (x=3, y=6) -> expects `x <= 3` and `y <= 6`!
        Term* ineq = th.term(th.get_function(smtlib::LEQ, i2),
                             th.term(th.get_function(smtlib::PLUS, i2), x, y),
                             th.numeral(10, i_s));
        std::vector<Term*> cube{ineq};
        std::vector<TermVariable*> svars{x};
        std::vector<Term*> mvals{th.numeral(3, i_s), th.numeral(6, i_s)};
        std::vector<Term*> conc;
        bool did_split = guide.concretize_pob_cube(0, cube, svars, mvals, conc);
        CHECK_MSG(did_split && conc.size() == 2u, "Expected concretize_pob_cube to split x + y <= 10 into 2 bounds");

        // Verify soundness via SMT: (/\ conc) => (x + y <= 10)
        ChcWorkerSolver w(th, WorkerMode::Standard);
        for (Term* c : conc) w.assert_formula(c);
        w.assert_formula(th.mk_not(ineq));
        CHECK_MSG(w.check_sat() == LBool::UNSAT, "Concretized cube must strictly imply original inequality");
    }

    std::cout << "[PASS] test_spacer_expand_bnd_concretize_and_mbi\n";
    ++g_passed;
}

} // namespace helix_chc_test
