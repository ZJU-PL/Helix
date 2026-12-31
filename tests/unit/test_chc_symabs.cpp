#include "test_chc_helpers.hpp"

#include "chc/engines/symabs/chc_symabs.hpp"
#include "chc/engines/symabs/chc_symabs_domain.hpp"
#include "chc/engines/symabs/chc_symabs_lbe.hpp"
#include "chc/engines/symabs/chc_symabs_wto.hpp"

namespace helix_chc_test {

void test_symabs_wto_packing_thresholds() {
    // 1. Bourdoncle WTO on nested loop + mutually recursive SCC + nonlinear hypergraph
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        // L0 (fact) -> L1 -> L2 -> L1 (inner loop) and L2 -> L0 (outer loop), plus L2 -> Exit
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun L0 (Int) Bool)
            (declare-fun L1 (Int) Bool)
            (declare-fun L2 (Int) Bool)
            (declare-fun Exit (Int) Bool)
            (assert (L0 0))
            (assert (forall ((x Int)) (=> (and (L0 x) (< x 50)) (L1 x))))
            (assert (forall ((x Int)) (=> (L1 x) (L2 (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (L2 x) (< x 10)) (L1 x))))
            (assert (forall ((x Int)) (=> (and (L2 x) (>= x 10)) (L0 x))))
            (assert (forall ((x Int)) (=> (and (L0 x) (>= x 50)) (Exit x))))
            (assert (forall ((x Int)) (=> (and (Exit x) (> x 100)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsWto wto = SymAbsWto::build(prob);
        CHECK(wto.fact_clauses.size() == 1);
        CHECK(wto.query_clauses.size() == 1);
        // L0 is the outer component head, L1 is the nested inner component head, Exit is a non-component vertex!
        CHECK(wto.is_wto_head[0]);
        CHECK(wto.is_wto_head[1]);
        CHECK(!wto.is_wto_head[2]);
        CHECK(!wto.is_wto_head[3]);
        CHECK(wto.elements.size() == 2);
        CHECK(wto.elements[0].is_component && wto.elements[0].head == 0);
        CHECK(!wto.elements[1].is_component && wto.elements[1].head == 3);
        CHECK(wto.elements[0].body.size() == 1);
        CHECK(wto.elements[0].body[0].is_component && wto.elements[0].body[0].head == 1);

        // Threshold mining must capture query guard constant 100 and loop guard 50!
        SymAbsThresholds ths = SymAbsThresholds::mine(prob);
        auto has_val = [](const std::vector<Rational>& v, int64_t x) {
            return std::binary_search(v.begin(), v.end(), Rational::value_of(x));
        };
        CHECK(has_val(ths.unary[3][0], 100));
        CHECK(has_val(ths.unary[0][0], 50));
    }

    // 2. Variable packing splits 20-variable predicate into clusters <= max_oct_cluster (8)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        std::ostringstream smt;
        smt << "(set-logic HORN)\n(declare-fun Big (";
        for (int i = 0; i < 20; ++i) smt << "Int ";
        smt << ") Bool)\n(assert (Big";
        for (int i = 0; i < 20; ++i) smt << " 0";
        smt << "))\n(assert (forall (";
        for (int i = 0; i < 20; ++i) smt << "(x" << i << " Int) ";
        smt << ") (=> (and (Big";
        for (int i = 0; i < 20; ++i) smt << " x" << i;
        smt << ") (< x0 x1) (> (+ (* 2 x2) x3) 10)) false)))\n";

        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, smt.str(), ok, err);
        CHECK_MSG(ok, err);

        SymAbsPacking pack = SymAbsPacking::build(prob, /*max_oct_cluster=*/8, /*max_extra_templates=*/8);
        CHECK(pack.rels.size() == 1);
        CHECK(pack.rels[0].num_params.size() == 20);
        size_t total_packed = 0;
        for (const auto& cl : pack.rels[0].clusters) {
            CHECK(cl.size() >= 1 && cl.size() <= 8);
            total_packed += cl.size();
        }
        CHECK(total_packed == 20);
        // Query guard `2*x2 + x3 > 10` is non-octagonal -> mined into extra_templates!
        CHECK(!pack.rels[0].extra_templates.empty());
    }

    std::cout << "[PASS] test_symabs_wto_packing_thresholds\n";
    ++g_passed;
}

void test_symabs_domains_dbm_closure_and_widening() {
    Theory th;
    th.set_logic(Logics::all_logic());
    Sort* is = th.int_sort();
    Sort* rs = th.real_sort();
    Sort* bs = th.bool_sort();

    // 1. Int Octagon strong + tight closure & odd-parity infeasibility detection
    {
        ChcProblem prob(th);
        uint32_t rid = prob.add_fresh_rel("OctRel", std::array<Sort*, 2>{is, is});
        RelVarPacking pk;
        pk.num_params = {0, 1};
        pk.clusters = {{0, 1}};
        RelDomainLayout lay = RelDomainLayout::build(prob.rels[rid], pk, SymAbsDomainKind::Octagon, 3);

        // Template layout for 2-var Octagon:
        //   0: +x0, 1: -x0, 2: +x1, 3: -x1, 4: x0 - x1, 5: x1 - x0, 6: x0 + x1, 7: -x0 - x1
        CHECK(lay.templates.size() == 8);

        // Odd-parity Int contradiction: x0 + x1 <= 1, -x0 - x1 <= -1, x0 - x1 <= 0, x1 - x0 <= 0
        // => 2*x0 <= 1 and -2*x0 <= -1 (satisfiable in Real at x0 = 1/2, UNSAT in Int!)
        NumericState st = NumericState::top(lay);
        st.set_template_bound(lay, 4, opt::OptValue::zero());                                 // x0 - x1 <= 0
        st.set_template_bound(lay, 5, opt::OptValue::zero());                                 // x1 - x0 <= 0
        st.set_template_bound(lay, 6, opt::OptValue::from_rational(Rational::one()));         // x0 + x1 <= 1
        st.set_template_bound(lay, 7, opt::OptValue::from_rational(Rational::mone()));        // -x0 - x1 <= -1
        CHECK(!st.close(lay));
        CHECK(st.is_bottom());

        // Transitive tightening: x0 <= 5, x1 - x0 <= 3 => x1 <= 8
        NumericState st2 = NumericState::top(lay);
        st2.set_template_bound(lay, 0, opt::OptValue::from_rational(Rational::value_of(5)));  // x0 <= 5
        st2.set_template_bound(lay, 5, opt::OptValue::from_rational(Rational::value_of(3)));  // x1 - x0 <= 3
        CHECK(st2.close(lay));
        CHECK(st2.get_template_bound(lay, 2) == opt::OptValue::from_rational(Rational::value_of(8)));
    }

    // 2. Real Zone strict `<` bounds via OptValue(-eps) + transitive strict propagation
    {
        ChcProblem prob(th);
        uint32_t rid = prob.add_fresh_rel("RealZone", std::array<Sort*, 2>{rs, rs});
        RelVarPacking pk;
        pk.num_params = {0, 1};
        pk.clusters = {{0, 1}};
        RelDomainLayout lay = RelDomainLayout::build(prob.rels[rid], pk, SymAbsDomainKind::Zone, 3);
        // Templates: 0: +x0, 1: -x0, 2: +x1, 3: -x1, 4: x0 - x1, 5: x1 - x0
        CHECK(lay.templates.size() == 6);

        NumericState st = NumericState::top(lay);
        st.set_template_bound(lay, 0, opt::OptValue::from_rational(Rational::value_of(3, 2), -1)); // x0 < 3/2
        st.set_template_bound(lay, 5, opt::OptValue::from_rational(Rational::value_of(1, 2), 0));  // x1 - x0 <= 1/2
        CHECK(st.close(lay));
        // Implies x1 < 2!
        CHECK(st.get_template_bound(lay, 2) == opt::OptValue::from_rational(Rational::value_of(2), -1));
    }

    // 3. Mine (2006) widening termination discipline (no post-widening closure oscillation)
    {
        ChcProblem prob(th);
        uint32_t rid = prob.add_fresh_rel("WidenRel", std::array<Sort*, 2>{is, is});
        RelVarPacking pk;
        pk.num_params = {0, 1};
        pk.clusters = {{0, 1}};
        RelDomainLayout lay = RelDomainLayout::build(prob.rels[rid], pk, SymAbsDomainKind::Octagon, 3);

        SymAbsThresholds ths;
        ths.unary.resize(1);
        ths.unary[0].resize(2);
        ths.unary[0][0] = {Rational::zero(), Rational::value_of(10), Rational::value_of(100)};
        ths.unary[0][1] = {Rational::zero(), Rational::value_of(10), Rational::value_of(100)};
        ths.relational.resize(1);
        ths.relational[0] = {Rational::zero(), Rational::value_of(5)};
        ths.global = {Rational::zero()};

        NumericState cur = NumericState::top(lay);
        cur.set_template_bound(lay, 0, opt::OptValue::zero()); // x0 <= 0
        cur.set_template_bound(lay, 1, opt::OptValue::zero()); // -x0 <= 0
        cur.set_template_bound(lay, 2, opt::OptValue::zero()); // x1 <= 0
        cur.set_template_bound(lay, 3, opt::OptValue::zero()); // -x1 <= 0
        CHECK(cur.close(lay));

        // Repeatedly widen against growing closed states pushing past thresholds (5, 10, 100 -> +oo):
        // must stabilize in finite steps without post-widening closure oscillation!
        uint32_t steps = 0;
        const int64_t probes[] = {1, 6, 11, 101, 200};
        for (; steps < 5; ++steps) {
            NumericState cand = NumericState::top(lay);
            int64_t v = probes[steps];
            cand.set_template_bound(lay, 0, opt::OptValue::from_rational(Rational::value_of(v)));
            cand.set_template_bound(lay, 1, opt::OptValue::zero());
            cand.set_template_bound(lay, 2, opt::OptValue::from_rational(Rational::value_of(v)));
            cand.set_template_bound(lay, 3, opt::OptValue::zero());
            cand.set_template_bound(lay, 4, opt::OptValue::zero());
            cand.set_template_bound(lay, 5, opt::OptValue::zero());
            CHECK(cand.close(lay));
            if (cand.is_leq(cur)) break;
            cur = NumericState::widen(lay, cur, cand, &ths, /*use_thresholds=*/true);
            if (steps == 0) {
                CHECK(cur.get_template_bound(lay, 0) == opt::OptValue::from_rational(Rational::value_of(5)));
            } else if (steps == 1) {
                CHECK(cur.get_template_bound(lay, 0) == opt::OptValue::from_rational(Rational::value_of(10)));
            } else if (steps == 2) {
                CHECK(cur.get_template_bound(lay, 0) == opt::OptValue::from_rational(Rational::value_of(100)));
            }
        }
        CHECK(steps == 4);
        CHECK(cur.get_template_bound(lay, 0).is_pos_inf());
        // Relational invariant x0 - x1 <= 0 and x1 - x0 <= 0 MUST survive widening!
        CHECK(cur.get_template_bound(lay, 4) == opt::OptValue::zero());
        CHECK(cur.get_template_bound(lay, 5) == opt::OptValue::zero());
    }

    // 4. Small-Bool control-state partitioning
    {
        ChcProblem prob(th);
        uint32_t rid = prob.add_fresh_rel("BoolPart", std::array<Sort*, 2>{bs, is});
        RelVarPacking pk;
        pk.bool_params = {0};
        pk.num_params = {1};
        pk.clusters = {{1}};
        RelDomainLayout lay = RelDomainLayout::build(prob.rels[rid], pk, SymAbsDomainKind::Interval, 3);
        CHECK(lay.use_bool_partition);

        PartitionedRelState ps = PartitionedRelState::bottom(lay);
        CHECK(ps.is_bottom());

        NumericState s_false = NumericState::top(lay);
        s_false.set_template_bound(lay, 0, opt::OptValue::from_rational(Rational::value_of(5)));
        s_false.set_template_bound(lay, 1, opt::OptValue::zero());
        ps.partitions()[0] = s_false;

        NumericState s_true = NumericState::top(lay);
        s_true.set_template_bound(lay, 0, opt::OptValue::from_rational(Rational::value_of(10)));
        s_true.set_template_bound(lay, 1, opt::OptValue::from_rational(Rational::value_of(-5)));
        ps.partitions()[1] = s_true;

        CHECK(!ps.is_bottom());
        CHECK(!ps.is_top(lay));
        Term* conc = ps.concretize(th, prob.rels[rid], lay);
        CHECK(conc && conc != th.true_term() && conc != th.false_term());
    }

    std::cout << "[PASS] test_symabs_domains_dbm_closure_and_widening\n";
    ++g_passed;
}

void test_symabs_lbe_and_back_translation() {
    Theory th;
    th.set_logic(Logics::all_logic());
    bool ok = false;
    std::string err;
    // Loop L0 -> L1 -> L2 -> L0 where L1 & L2 are non-cutpoint intermediate blocks:
    // L0(x, y): initially (0, 0); L1 computes t = x + 1; L2 sets y' = y + (t - x) = y + 1, x' = t.
    // After LBE, L0 -> L0 directly sees x' = x + 1, y' = y + 1!
    ChcProblem prob = parse_horn_script(th, R"(
        (set-logic HORN)
        (declare-fun L0 (Int Int) Bool)
        (declare-fun L1 (Int Int Int) Bool)
        (declare-fun L2 (Int Int Int) Bool)
        (assert (L0 0 0))
        (assert (forall ((x Int) (y Int)) (=> (and (L0 x y) (< x 50)) (L1 x y (+ x 1)))))
        (assert (forall ((x Int) (y Int) (t Int)) (=> (L1 x y t) (L2 t (+ y (- t x)) t))))
        (assert (forall ((x Int) (y Int) (t Int)) (=> (L2 x y t) (L0 x y))))
        (assert (forall ((x Int) (y Int)) (=> (and (L0 x y) (or (< x 0) (not (= x y)))) false)))
    )", ok, err);
    CHECK_MSG(ok, err);

    SymAbsLbeResult lbe = ChcSymAbsLbe::run(prob);
    CHECK(lbe.modified);
    CHECK(lbe.eliminated_rels.count(1) == 1);
    CHECK(lbe.eliminated_rels.count(2) == 1);
    CHECK(lbe.eliminated_rels.count(0) == 0);

    // Solve with ChcSymAbs directly (Zone domain) and verify solution back-translates cleanly!
    SymAbsConfig cfg;
    cfg.domain = SymAbsDomainKind::Zone;
    cfg.enable_lbe = true;
    cfg.verify_solution = true;
    SymAbsResult sr = ChcSymAbs::solve(prob, cfg);
    CHECK(sr.status == LBool::SAT);
    std::string verr;
    CHECK_MSG(ChcVerifier::verify_solution(prob, sr.solution, verr), verr);

    std::cout << "[PASS] test_symabs_lbe_and_back_translation\n";
    ++g_passed;
}

void test_symabs_contract_options_sessions_and_soundness() {
    // 1. Engine contract & OptionMap roundtrip (chc.symabs MUST default to false!)
    {
        CHECK(parse_engine_id("symabs") == ChcEngineId::SymAbs);
        CHECK(engine_id_name(ChcEngineId::SymAbs) == "symabs");
        const ChcEngineContract& sc = engine_contract(ChcEngineId::SymAbs);
        CHECK(sc.supports_lia && sc.supports_lra && sc.supports_bv_via_int);
        CHECK(!sc.supports_bv_native && !sc.supports_quantified_constraints);
        CHECK(sc.supports_nonlinear_clauses && sc.supports_resumable_session);
        CHECK(has_hint_cap(sc.produces_hints, ChcHintCaps::VerifiedInductive));
        CHECK(has_hint_cap(sc.produces_hints, ChcHintCaps::QfPreds));

        ChcProblemFeatures lia_pf;
        lia_pf.has_ints = true;
        CHECK(can_share_hints(ChcEngineId::SymAbs, ChcEngineId::Spacer, lia_pf));
        CHECK(can_share_hints(ChcEngineId::SymAbs, ChcEngineId::Cegar, lia_pf));
        CHECK(can_share_hints(ChcEngineId::SymAbs, ChcEngineId::Ice, lia_pf));

        NullLogger nl;
        OptionMap opts(nl, false);
        CHECK(opts.chc_symabs() == false); // User decision: portfolio default OFF
        CHECK(opts.chc_symabs_domain() == "auto");
        CHECK(opts.chc_symabs_lbe() == true);
        CHECK(opts.chc_symabs_widening_delay() == 2);
        CHECK(opts.chc_symabs_narrowing_iters() == 4);
        CHECK(opts.chc_symabs_max_oct_cluster() == 8);
        CHECK(opts.chc_symabs_partition_bits() == 3);

        opts.set_from_string(":chc.engine", "symabs");
        opts.set_from_string(":chc.symabs", "true");
        opts.set_from_string(":chc.symabs-domain", "octagon");
        opts.set_from_string(":chc.symabs-lbe", "false");
        opts.set_from_string(":chc.symabs-widening-delay", "3");
        opts.set_from_string(":chc.symabs-narrowing-iters", "1");
        opts.set_from_string(":chc.symabs-max-oct-cluster", "6");
        opts.set_from_string(":chc.symabs-partition-bits", "2");

        ChcParams p = ChcParams::from_option_map(opts);
        CHECK(p.engine == "symabs");
        CHECK(p.enable_symabs == true);
        CHECK(p.symabs_domain == "octagon");
        CHECK(p.symabs_lbe == false);
        CHECK(p.symabs_widening_delay == 3);
        CHECK(p.symabs_narrowing_iters == 1);
        CHECK(p.symabs_max_oct_cluster == 6);
        CHECK(p.symabs_partition_bits == 2);

        // Invalid domain rejected
        bool threw = false;
        try { opts.set_from_string(":chc.symabs-domain", "bogus"); }
        catch (const SMTLIBException&) { threw = true; }
        CHECK(threw);
    }

    // 2. Resumable ChcSymAbsSession + domain escalation + VerifiedInductive hint export into Spacer
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        // x + y == 100, x >= 0, y >= 0; Interval proves x >= 0, y >= 0 (insufficient for x + y <= 100),
        // then escalating Interval -> Zone -> Octagon proves SAT!
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 100))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (< x 100)) (Inv (+ x 1) (- y 1)))))
            (assert (forall ((x Int) (y Int))
                (=> (and (Inv x y) (not (= (+ x y) 100))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsConfig sc;
        sc.domain = SymAbsDomainKind::Auto;
        ChcSymAbsSession sess(prob, sc);
        CHECK(sess.current_domain() == SymAbsDomainKind::Interval);

        // Interval converges to a verified inductive invariant (x >= 0, x <= 100, y >= 0, y <= 100)
        // which does NOT prove x + y == 100 yet, so it returns UNKNOWN with non-empty VerifiedInductive hints!
        SymAbsResult r1 = sess.run(0);
        CHECK(r1.status == LBool::UNKNOWN);
        CHECK(!r1.inductive_invariants.empty());

        // Feed those exported VerifiedInductive hints directly into ChcSpacerSession!
        SpacerConfig spc;
        spc.initial_lemmas = r1.inductive_invariants;
        ChcSpacerSession sp_sess(prob, spc);
        SpacerResult spr = sp_sess.run(32, 1000);
        CHECK(spr.status == LBool::SAT);

        // Now escalate SymAbsSession: Interval -> Zone -> Octagon -> proves SAT standalone!
        CHECK(sess.escalate_domain());
        CHECK(sess.current_domain() == SymAbsDomainKind::Zone);
        SymAbsResult r2 = sess.run(0);
        CHECK(r2.status == LBool::UNKNOWN);

        CHECK(sess.escalate_domain());
        CHECK(sess.current_domain() == SymAbsDomainKind::Octagon);
        SymAbsResult r3 = sess.run(0);
        CHECK(r3.status == LBool::SAT);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_solution(prob, r3.solution, verr), verr);
    }

    // 3. Cancellation / timeout soundness: pre-cancelled handler must return UNKNOWN with empty hints
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 0))
            (assert (forall ((x Int)) (=> (and (Inv x) (< x 10)) (Inv (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (> x 10)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        TimeoutHandler cancelled;
        cancelled.request_cancel();
        SymAbsResult r = ChcSymAbs::solve(prob, {}, &cancelled);
        CHECK(r.status == LBool::UNKNOWN);
        CHECK(r.inductive_invariants.empty());
    }

    // 4. Upgraded widening: BOTTOM preserves delay, per-partition Bool counters,
    //    step-aligned & pairwise thresholds, and Halbwachs-Henry guided restart.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        Sort* is = th.int_sort();
        Sort* bs = th.bool_sort();
        ChcProblem prob(th);
        uint32_t rid = prob.add_fresh_rel("PartW", std::array<Sort*, 2>{bs, is});
        RelVarPacking pk;
        pk.bool_params = {0};
        pk.num_params = {1};
        pk.clusters = {{1}};
        RelDomainLayout lay = RelDomainLayout::build(prob.rels[rid], pk, SymAbsDomainKind::Interval, 3);

        uint32_t single_cnt = 0;
        std::map<uint8_t, uint32_t> part_cnts;
        PartitionedRelState cur = PartitionedRelState::bottom(lay);

        auto mk_part = [&](uint8_t mask, int64_t lo, int64_t hi) {
            PartitionedRelState p = PartitionedRelState::bottom(lay);
            NumericState ns = NumericState::top(lay);
            ns.set_template_bound(lay, 0, opt::OptValue::from_rational(Rational::value_of(hi)));
            ns.set_template_bound(lay, 1, opt::OptValue::from_rational(Rational::value_of(-lo)));
            p.partitions()[mask] = std::move(ns);
            return p;
        };

        // Transition from BOTTOM to mask 0 must NOT consume widening_delay!
        cur = PartitionedRelState::widen_with_counters(
            lay, cur, mk_part(0, 0, 0), nullptr, /*delay=*/2, 4, single_cnt, part_cnts);
        CHECK(part_cnts[0] == 0u);
        // Advance mask 0 past widening_delay (2 join steps + 1 widen -> +oo)
        for (int k = 1; k <= 3; ++k) {
            cur = PartitionedRelState::widen_with_counters(
                lay, cur, mk_part(0, 0, k), nullptr, 2, 0, single_cnt, part_cnts);
        }
        CHECK(part_cnts[0] == 3u);
        CHECK(cur.partitions().at(0).get_template_bound(lay, 0).is_pos_inf());

        // Now mask 1 arrives for the first time: MUST get its own fresh delay budget (0 -> 1 -> 2, NOT +oo)!
        cur = PartitionedRelState::widen_with_counters(
            lay, cur, mk_part(1, 10, 10), nullptr, 2, 0, single_cnt, part_cnts);
        CHECK(part_cnts[1] == 0u);
        cur = PartitionedRelState::widen_with_counters(
            lay, cur, mk_part(1, 10, 11), nullptr, 2, 0, single_cnt, part_cnts);
        CHECK(part_cnts[1] == 1u);
        CHECK(cur.partitions().at(1).get_template_bound(lay, 0) ==
              opt::OptValue::from_rational(Rational::value_of(11)));
    }

    // 5. Step-aligned thresholds (x <= 9, x' = x + 2 -> mines 11) + pairwise relational thresholds
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun StepLoop (Int Int) Bool)
            (assert (StepLoop 0 100))
            (assert (forall ((x Int) (y Int))
                (=> (and (StepLoop x y) (<= x 9)) (StepLoop (+ x 2) y))))
            (assert (forall ((x Int) (y Int))
                (=> (and (StepLoop x y) (> x 11)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsThresholds ths = SymAbsThresholds::mine(prob);
        auto has_val = [](const std::vector<Rational>& v, int64_t x) {
            return std::binary_search(v.begin(), v.end(), Rational::value_of(x));
        };
        CHECK(has_val(ths.unary[0][0], 11));       // 9 + step(2) = 11
        CHECK(has_val(ths.relational[0], 109));    // pairwise 100 + 9 = 109

        SymAbsConfig cfg;
        cfg.domain = SymAbsDomainKind::Interval;
        cfg.widening_delay = 1;
        SymAbsResult sr = ChcSymAbs::solve(prob, cfg);
        CHECK(sr.status == LBool::SAT);
    }

    // 6. Hypergraph WTO entry-header selection (declaration-order invariant) &
    //    multi-entry SCC stabilization when WTO head starts at BOTTOM.
    {
        // sum_cps-style SCC where side-condition `Call(x)` feeds both the true loop entry
        // `Sum(r, x)` (1-body pure entry) AND internal node `Inner4(r, x)` (2-body clause
        // `Sum /\ Call => Inner4`), with `Inner4` declared FIRST (rel_id = 0).
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inner4 (Int Int) Bool)
            (declare-fun Sum (Int Int) Bool)
            (declare-fun Inner2 (Int Int) Bool)
            (declare-fun Call (Int) Bool)
            (assert (forall ((a Int)) (=> true (Call a))))
            (assert (forall ((a Int) (c Int)) (=> (and (Call a) (> a 0) (= c (- a 1))) (Call c))))
            (assert (forall ((a Int) (c Int)) (=> (and (Call a) (<= a 0) (= c 0)) (Sum c a))))
            (assert (forall ((a Int) (b Int) (d Int))
                (=> (and (Sum a d) (Call b) (> b 0) (= d (- b 1))) (Inner4 a b))))
            (assert (forall ((a Int) (b Int) (c Int))
                (=> (and (Inner4 b a) (= c (+ b a))) (Inner2 c a))))
            (assert (forall ((a Int) (b Int))
                (=> (and (Inner2 a b) (Call b) (> b 0)) (Sum a b))))
            (assert (forall ((a Int) (b Int)) (=> (and (Sum b a) (< b a)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsWto wto = SymAbsWto::build(prob);
        // `Sum` (rel_id = 1), NOT `Inner4` (rel_id = 0), must be selected as the SCC's WTO head!
        CHECK(wto.is_wto_head[1]);
        CHECK(!wto.is_wto_head[0]);

        // Must solve SAT with both LBE enabled and disabled.
        for (bool use_lbe : {true, false}) {
            SymAbsConfig cfg;
            cfg.domain = SymAbsDomainKind::Zone;
            cfg.enable_lbe = use_lbe;
            SymAbsResult sr = ChcSymAbs::solve(prob, cfg);
            CHECK(sr.status == LBool::SAT);
        }
    }

    // 7. Genuine multi-entry SCC where the chosen WTO head starts at BOTTOM (only its
    //    body node receives an entry edge from an earlier predicate, and head has a fact
    //    edge ONLY indirectly through the body).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem prob = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Seed (Int) Bool)
            (declare-fun HeadA (Int) Bool)
            (declare-fun BodyB (Int) Bool)
            (assert (Seed 0))
            (assert (forall ((x Int)) (=> (and (Seed x) (< x 0)) (HeadA x))))
            (assert (forall ((x Int)) (=> (and (Seed x) (= x 0)) (BodyB x))))
            (assert (forall ((x Int)) (=> (and (HeadA x) (< x 10)) (BodyB (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (BodyB x) (< x 10)) (HeadA (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (HeadA x) (< x 0)) false)))
            (assert (forall ((x Int)) (=> (and (BodyB x) (< x 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Here both HeadA and BodyB have pure entry edges from Seed, so HeadA (smaller id)
        // is WTO head, yet `Seed(0) /\ x < 0` is UNSAT so states[HeadA] starts at BOTTOM while
        // BodyB becomes reachable from Seed(0)! Fixpoint must visit BodyB and prove SAT.
        SymAbsConfig cfg;
        cfg.domain = SymAbsDomainKind::Interval;
        cfg.enable_lbe = false;
        SymAbsResult sr = ChcSymAbs::solve(prob, cfg);
        CHECK(sr.status == LBool::SAT);
    }

    // 8. Demand-driven guard partitioning:
    //    (a) Phase-separating branch guard (McCarthy 91: n <= 100 vs n > 100)
    //    (b) Query-precondition guards on preserved input params (gib: c=1, b=0 => res >= 0)
    //    (c) Two-phase linear loop (s_split pattern: i < 5000 vs i >= 5000)
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem mc91 = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun M (Int Int) Bool)
            (assert (forall ((n Int) (r Int)) (=> (and (> n 100) (= r (- n 10))) (M r n))))
            (assert (forall ((n Int) (r1 Int) (r0 Int))
                (=> (and (<= n 100) (M r1 (+ n 11)) (M r0 r1)) (M r0 n))))
            (assert (forall ((n Int) (r Int)) (=> (and (M r n) (<= n 101) (not (= r 91))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        // Unpartitioned Zone cannot prove McCarthy 91 (convex hull loses upper bound r <= 91).
        SymAbsConfig cfg_off;
        cfg_off.domain = SymAbsDomainKind::Zone;
        cfg_off.max_partition_bits = 0;
        CHECK(ChcSymAbs::solve(mc91, cfg_off).status == LBool::UNKNOWN);

        // Demand-driven guard partitioning discovers `n <= 100` and proves SAT!
        SymAbsConfig cfg_on;
        cfg_on.domain = SymAbsDomainKind::Zone;
        cfg_on.max_partition_bits = 3;
        SymAbsResult sr = ChcSymAbs::solve(mc91, cfg_on);
        CHECK(sr.status == LBool::SAT);
    }

    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem gib = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun G (Int Int Int Int) Bool)
            (assert (forall ((a Int) (d Int) (c Int) (b Int)) (=> (and (= d 0) (= a b)) (G a d c b))))
            (assert (forall ((a Int) (d Int) (c Int) (b Int)) (=> (and (= d 1) (= a c)) (G a d c b))))
            (assert (forall ((a Int) (d Int) (c Int) (b Int) (g1 Int) (g2 Int))
                (=> (and (not (= d 0)) (not (= d 1))
                         (G g1 (- d 2) c b) (G g2 (- d 1) c b) (= a (+ g1 g2)))
                    (G a d c b))))
            (assert (forall ((r Int) (n Int) (c Int) (b Int))
                (=> (and (G r n c b) (= c 1) (= b 0) (< r 0)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsConfig cfg_off;
        cfg_off.domain = SymAbsDomainKind::Interval;
        cfg_off.max_partition_bits = 0;
        CHECK(ChcSymAbs::solve(gib, cfg_off).status == LBool::UNKNOWN);

        SymAbsConfig cfg_on;
        cfg_on.domain = SymAbsDomainKind::Interval;
        cfg_on.max_partition_bits = 3;
        CHECK(ChcSymAbs::solve(gib, cfg_on).status == LBool::SAT);
    }

    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem ssplit = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int Int) Bool)
            (assert (Inv 0 0))
            (assert (forall ((i Int) (j Int) (j2 Int))
                (=> (and (Inv i j) (< i 10000) (= j2 (ite (< i 5000) (+ j 1) (- j 1))))
                    (Inv (+ i 1) j2))))
            (assert (forall ((i Int) (j Int))
                (=> (and (Inv i j) (= i 10000) (not (= j 0))) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsConfig cfg_off;
        cfg_off.domain = SymAbsDomainKind::Octagon;
        cfg_off.max_partition_bits = 0;
        CHECK(ChcSymAbs::solve(ssplit, cfg_off).status == LBool::UNKNOWN);

        SymAbsConfig cfg_on;
        cfg_on.domain = SymAbsDomainKind::Octagon;
        cfg_on.max_partition_bits = 3;
        CHECK(ChcSymAbs::solve(ssplit, cfg_on).status == LBool::SAT);
    }

    // 9. Bidirectional Pos/Neg concrete witness propagation: verified UNSAT on both
    //    linear and non-linear unsafe CHCs without backtracking/time-slicing.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem lin_unsat = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Inv (Int) Bool)
            (assert (Inv 0))
            (assert (forall ((x Int)) (=> (and (Inv x) (< x 10)) (Inv (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (Inv x) (= x 5)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsConfig cfg;
        cfg.domain = SymAbsDomainKind::Interval;
        SymAbsResult sr = ChcSymAbs::solve(lin_unsat, cfg);
        CHECK(sr.status == LBool::UNSAT);
        CHECK(sr.cex.valid);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(lin_unsat, sr.cex, verr), verr);
    }

    {
        Theory th;
        th.set_logic(Logics::all_logic());
        bool ok = false;
        std::string err;
        ChcProblem nl_unsat = parse_horn_script(th, R"(
            (set-logic HORN)
            (declare-fun Tree (Int) Bool)
            (assert (Tree 0))
            (assert (forall ((x1 Int) (x2 Int))
                (=> (and (Tree x1) (Tree x2)) (Tree (+ x1 x2 1)))))
            (assert (forall ((x Int)) (=> (and (Tree x) (= x 7)) false)))
        )", ok, err);
        CHECK_MSG(ok, err);

        SymAbsConfig cfg;
        cfg.domain = SymAbsDomainKind::Interval;
        SymAbsResult sr = ChcSymAbs::solve(nl_unsat, cfg);
        CHECK(sr.status == LBool::UNSAT);
        CHECK(sr.cex.valid);
        std::string verr;
        CHECK_MSG(ChcVerifier::verify_counterexample(nl_unsat, sr.cex, verr), verr);
    }

    std::cout << "[PASS] test_symabs_contract_options_sessions_and_soundness\n";
    ++g_passed;
}

} // namespace helix_chc_test
