#include "test_helpers.hpp"

#include "logic/theory.hpp"
#include "dpll/dpll_engine.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/cclosure/fun_stratification.hpp"
#include "theory/quant/ematching.hpp"
#include "util/uint_learner.hpp"

#include <iostream>
#include <string>
#include <vector>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_stratified_arrays() {
    Theory th;
    th.set_logic(Logics::value_of("QF_AUFLIA"));
    Sort* b = th.bool_sort();
    Sort* bb = th.get_array_sort(b, b);
    Sort* bbi = th.get_array_sort(bb, th.int_sort());
    SortLevelTable slt;
    CHECK(slt.level(b) == 0);
    CHECK(slt.level(bb) == 1);
    CHECK(slt.level(bbi) == 2);
    CHECK(slt.finite_cardinality(b, 16) == 2);
    CHECK(slt.finite_cardinality(bb, 16) == 4);
    CHECK(slt.finite_cardinality(bbi, 16) == 0);

    // Moved to tests/regress/arrays_quant/stratified_arrays_01.smt2

    // Moved to tests/regress/arrays_quant/stratified_arrays_02.smt2

    // Moved to tests/regress/arrays_quant/stratified_arrays_03.smt2

    std::cout << "[PASS] test_stratified_arrays\n";
    ++g_passed;
}

static void test_quant_rl_learner() {
    UintLearner ul(42u);
    ul.ensure_size(4);
    ul.update_index_reward(2, 500.0);
    ul.update_index_reward(0, 10.0);
    ul.set_epsilon(0);
    std::vector<uint32_t> order{0, 1, 2, 3};
    ul.order_candidates(order);
    CHECK(order[0] == 2);
    CHECK(order.back() == 0);
    ul.decay_epsilon();
    ul.resize(2);
    CHECK(ul.q_value(0) < 100.0);

    const std::string q_smt = R"(
        (set-logic UFLIA)
        (declare-fun P (Int) Bool)
        (declare-fun Q (Int) Bool)
        (assert (forall ((x Int)) (! (=> (P x) (Q x)) :pattern ((P x)))))
        (assert (forall ((x Int)) (! (=> (Q x) (not (P x))) :pattern ((Q x)))))
        (assert (P 7))
        (check-sat)
    )";
    CHECK(trim(run_smt2(q_smt, {{":quant-rl-order", "true"}})) == "unsat");
    CHECK(trim(run_smt2(q_smt, {{":quant-rl-order", "false"}})) == "unsat");

    std::cout << "[PASS] test_quant_rl_learner\n";
    ++g_passed;
}

static void test_ground_term_rl_ordering() {
    // Directly test EMatchingEngine::execute reordering ground terms in FIND/REVERSE by Q-value.
    helix_test::SilentLogger log;
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("U", 0);
    Sort* U = th.get_sort("U");
    Sort* u1[1] = {U};
    FunctionSymbol* f = th.declare_fun("f", u1, U);
    Term* a = th.term(th.declare_fun("a", {}, U));
    Term* b = th.term(th.declare_fun("b", {}, U));
    Term* c = th.term(th.declare_fun("c", {}, U));
    Term* fa = th.term(f, a);
    Term* fb = th.term(f, b);
    Term* fc = th.term(f, c);

    DPLLEngine eng(th, log);
    CClosure cc(eng);
    CCTerm* ca = cc.create_base_term(a);
    CCTerm* cb = cc.create_base_term(b);
    CCTerm* c_c = cc.create_base_term(c);
    CCAppTerm* cfa = cc.create_app_term(fa, f, {ca});
    CCAppTerm* cfb = cc.create_app_term(fb, f, {cb});
    CCAppTerm* cfc = cc.create_app_term(fc, f, {c_c});

    TermVariable* x = th.create_term_variable("x", U);
    Term* pat = th.term(f, x);
    EMatchingProgram prog = EMatchingEngine::compile(cc, {x}, {pat});
    CHECK(prog.valid);

    UintLearner tl(7u);
    tl.set_epsilon(0); // pure exploitation
    tl.update_index_reward(cfc->id(), 500.0);
    tl.update_index_reward(cfb->id(), 200.0);
    tl.update_index_reward(cfa->id(), 10.0);

    std::vector<EMatchResult> res;
    EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, &tl);
    CHECK(res.size() == 3);
    CHECK(res[0].matched_term_ids.size() == 1 && res[0].matched_term_ids[0] == cfc->id());
    CHECK(res[1].matched_term_ids.size() == 1 && res[1].matched_term_ids[0] == cfb->id());
    CHECK(res[2].matched_term_ids.size() == 1 && res[2].matched_term_ids[0] == cfa->id());

    // Flip Q-values and verify order flips immediately.
    tl.update_index_reward(cfa->id(), 2000.0);
    tl.update_index_reward(cfc->id(), 0.0);
    res.clear();
    EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, &tl);
    CHECK(res.size() == 3);
    CHECK(res[0].matched_term_ids[0] == cfa->id());

    // Also test REVERSE ordering when matching f(g(x)) with shared parent classes.
    const std::string q_multi = R"(
        (set-logic UFLIA)
        (declare-fun P (Int) Bool)
        (declare-fun Q (Int) Bool)
        (declare-fun R (Int) Bool)
        (assert (forall ((x Int)) (! (=> (P x) (Q x)) :pattern ((P x)))))
        (assert (forall ((x Int)) (! (=> (Q x) (R x)) :pattern ((Q x)))))
        (assert (P 1)) (assert (P 2)) (assert (P 3)) (assert (P 4))
        (assert (not (R 3)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(q_multi, {{":quant-rl-order", "true"}})) == "unsat");
    CHECK(trim(run_smt2(q_multi, {{":quant-rl-order", "false"}})) == "unsat");

    std::cout << "[PASS] test_ground_term_rl_ordering\n";
    ++g_passed;
}

static void test_ematch_priority_scheduler() {
    using namespace helix;
    helix_test::SilentLogger log;
    Theory th(Logics::value_of("QF_UF"));
    DPLLEngine eng(th, log);
    CClosure cc(eng);

    Sort* u = th.get_sort(th.declare_sort("U", 0)->name());
    Sort* u2[2] = {u, u};
    Sort* u1[1] = {u};
    FunctionSymbol* f = th.declare_fun("f", u2, u);
    FunctionSymbol* g = th.declare_fun("g", u2, u);
    FunctionSymbol* h = th.declare_fun("h", u2, u);
    FunctionSymbol* k = th.declare_fun("k", u1, u);
    Term* a = th.term(th.declare_fun("a", {}, u));
    Term* b = th.term(th.declare_fun("b", {}, u));
    Term* c = th.term(th.declare_fun("c", {}, u));
    Term* d = th.term(th.declare_fun("d", {}, u));

    // Populate CClosure: h(c, a), g(b, c), f(d, b), plus repeated k(b)
    Term* ga = th.term(h, c, a);
    Term* gb = th.term(g, b, c);
    Term* gc = th.term(f, d, b);
    Term* kb = th.term(k, b);
    Term* fkk = th.term(f, kb, kb);
    CCTerm* ca = cc.create_base_term(a);
    CCTerm* cb = cc.create_base_term(b);
    CCTerm* c_c = cc.create_base_term(c);
    CCTerm* cd = cc.create_base_term(d);
    cc.create_app_term(ga, h, {c_c, ca});
    cc.create_app_term(gb, g, {cb, c_c});
    cc.create_app_term(gc, f, {cd, cb});
    CCTerm* ckb = cc.create_app_term(kb, k, {cb});
    cc.create_app_term(fkk, f, {ckb, ckb});

    // Multi-pattern {f(x, y), g(y, z), h(z, a)}:
    // Dynamic 4-bucket scheduler MUST start from ground `a` in h(z, a) -> REVERSE h -> REVERSE g -> REVERSE f,
    // emitting ZERO global FIND instructions!
    TermVariable* vx = th.create_term_variable("x", u);
    TermVariable* vy = th.create_term_variable("y", u);
    TermVariable* vz = th.create_term_variable("z", u);
    Term* pf = th.term(f, vx, vy);
    Term* pg = th.term(g, vy, vz);
    Term* ph = th.term(h, vz, a);

    EMatchingProgram prog = EMatchingEngine::compile(cc, {vx, vy, vz}, {pf, pg, ph});
    CHECK(prog.valid);
    size_t find_cnt = 0;
    size_t rev_cnt = 0;
    for (const auto& ins : prog.code) {
        if (ins.op == EMInstr::Op::FIND) ++find_cnt;
        if (ins.op == EMInstr::Op::REVERSE) ++rev_cnt;
    }
    CHECK(find_cnt == 0);
    CHECK(rev_cnt == 3);

    std::vector<EMatchResult> res;
    EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res);
    CHECK(res.size() == 1);
    CHECK(res[0].subst[vx] == d);
    CHECK(res[0].subst[vy] == b);
    CHECK(res[0].subst[vz] == c);

    // Repeated nested subpattern f(k(y), k(y)) must emit COMPARE and match f(k(b), k(b)).
    Term* pky = th.term(k, vy);
    Term* pfkk = th.term(f, pky, pky);
    EMatchingProgram prog2 = EMatchingEngine::compile(cc, {vy}, {pfkk});
    CHECK(prog2.valid);
    bool has_cmp = false;
    for (const auto& ins : prog2.code) {
        if (ins.op == EMInstr::Op::COMPARE) has_cmp = true;
    }
    CHECK(has_cmp);
    res.clear();
    EMatchingEngine::execute(cc, prog2, nullptr, nullptr, 1, 16, res);
    CHECK(res.size() == 1);
    CHECK(res[0].subst[vy] == b);

    // End-to-end multi-pattern quantified UNSAT with proofs enabled (verifies proof gen stays intact!)
    // Moved to tests/regress/arrays_quant/ematch_priority_scheduler_01.smt2

    std::cout << "[PASS] test_ematch_priority_scheduler\n";
    ++g_passed;
}

static void test_model_array_disambiguation_and_checked_eval() {
    // Regression 1 (Iter 5 CHK_QF_ALIA): distinct array index classes (B0 vs @diff(A0, A1))
    // must not both collapse to (const false) and overwrite select(A0, B0) in A0's model table.
    // Moved to tests/regress/arrays_quant/model_array_disambiguation_and_checked_eval_01.smt2

    // Regression 2 (Iter 5 CHK_ALIA): eval_checked() must propagate verifiable=false through
    // store/select/unhandled applications containing non-Bool quantifiers rather than falling back
    // to evaluate() and substituting false for the quantifier.
    // Moved to tests/regress/arrays_quant/model_array_disambiguation_and_checked_eval_02.smt2

    // Regression 3 (Iter 13 CHK_QF_AUFLIRA): unconstrained (to_real x) in array index must agree
    // with x (both 0-ary constants absent from CClosure and UF apps present in CClosure).
    // Moved to tests/regress/arrays_quant/model_array_disambiguation_and_checked_eval_03.smt2

    // Moved to tests/regress/arrays_quant/model_array_disambiguation_and_checked_eval_04.smt2

    // Regression 4 (Iter 13 ERR_UFLIRA): try_mbqi() default value for Int-sorted UF must be
    // integral even when max_num was bumped by a non-integral Real term.
    const std::string mbqi_mixed_num = R"(
        (set-logic UFLIRA)
        (declare-fun f (Int) Int)
        (assert (is_int 1446.6803))
        (assert (forall ((x Int)) (> (f x) 0)))
        (assert (= (f 1) 2))
        (check-sat)
    )";
    std::string r4 = trim(run_smt2(mbqi_mixed_num));
    CHECK(r4.find("(error") == std::string::npos);

    // Regression 5 (Iter 30 CHK_AUFLIA): array-indexed arrays B and store(B, k, v) in the same
    // store component must have extensionality enforced even without an explicit disequality.
    // Moved to tests/regress/arrays_quant/model_array_disambiguation_and_checked_eval_05.smt2

    // Moved to tests/regress/arrays_quant/model_array_disambiguation_and_checked_eval_06.smt2

    // Regression 6 (Iter 46 ERR_UFNIA): @qwitness_<sort> created for empty uninterpreted sorts
    // must carry UNINTERPRETEDINTERNAL so try_mbqi() collects and substitutes it before calling
    // the sub-solver parser.
    const std::string qwitness_mbqi = R"(
        (set-logic UFNIA)
        (declare-sort S0 0)
        (declare-fun v3 () Bool)
        (declare-fun v5 () Bool)
        (declare-fun i1 () Int)
        (declare-fun i4 () Int)
        (declare-fun i5 () Int)
        (assert v5)
        (assert (not v3))
        (assert (=> (=> v5 (exists ((q20 S0)) (forall ((q21 Int)) (exists ((q22 S0)) (forall ((q23 S0))
            (or (=> (distinct q22 q20 q23 q20) (>= i1 691)) v3 (= i5 i4))))))) (= i5 i4)))
        (check-sat)
    )";
    std::string r6 = trim(run_smt2(qwitness_mbqi));
    CHECK(r6.find("(error") == std::string::npos);

    std::cout << "[PASS] test_model_array_disambiguation_and_checked_eval\n";
    ++g_passed;
}

static void test_weak_eq_reason_hash_regression() {
    // Regression (SMT-LIB QF_AUFLIA swap_t1_pp_nf_ai_00010_002):
    // Backtracking can replace the CC explanation justifying the same store-chain
    // segment (e.g. from {=(x3,x2), =(x30,x29)} to {=(x3,x2)}). hash_weak_segment
    // must include pr.true_reasons so row_seen_ never suppresses the valid lemma.
    // Moved to tests/regress/arrays_quant/weak_eq_reason_hash_regression_01.smt2
    std::cout << "[PASS] test_weak_eq_reason_hash_regression\n";
    ++g_passed;
}

static void test_lia_bound_and_mbqi_regressions() {
    // Regression 1 (SMT-LIB LIA scrambled708 / 50 LIA + 1 AUFLIRA ERR):
    // QuantifierTheory::extract_bound_constraints divided an Int constraint by |coeff| > 1
    // and called rest.to_term(th_, Int) without checking rest.is_integral() / Int summands.
    const std::string non_int_bound = R"(
        (set-logic LIA)
        (declare-fun x2 () Int) (declare-fun x4 () Int)
        (declare-fun x1 () Int) (declare-fun x5 () Int)
        (assert (not (and (<= 5 x1)
                          (exists ((x3 Int)) (and (<= 6 x3) (<= (+ x2 (* x3 2)) (+ 10 x4))))
                          (<= 4 x1)
                          (<= (+ (* x5 2) x2) (+ x4 10)))))
        (assert (and (< x1 x5) (<= 5 x1) (<= (+ x2 (* 2 x5)) (+ 10 x4))))
        (check-sat)
    )";
    std::string r1 = trim(run_smt2(non_int_bound));
    CHECK(r1.find("(error") == std::string::npos);
    CHECK(r1 != "sat");

    // Regression 2 (SMT-LIB LIA scrambled270968 / jain_2):
    // MBQI must not run on a non-integral LinAr model or leave mbqi_verified_ stale across
    // subsequent set_literal / LinAr cut & branch steps.
    const std::string jain2 = R"(
        (set-logic LIA)
        (declare-fun x1 () Int) (declare-fun x6 () Int) (declare-fun x7 () Int)
        (declare-fun x4 () Int) (declare-fun x8 () Int) (declare-fun x2 () Int)
        (assert (and (= x4 (+ x8 (* x7 2))) (= (+ x6 (* x1 2)) x2)))
        (assert (and (exists ((x5 Int)) (= (+ (* 2 x5) 1) x8))
                     (exists ((x3 Int)) (= x6 (+ 1 (* 2 x3))))))
        (assert (not (and (exists ((x3 Int)) (= x2 (+ 1 (* x3 2))))
                          (exists ((x5 Int)) (= x4 (+ 1 (* x5 2)))))))
        (check-sat)
    )";
    std::string r2 = trim(run_smt2(jain2));
    CHECK(r2 != "sat");
    CHECK(r2.find("(error") == std::string::npos);

    // Regression 3 (SMT-LIB LIA scrambled150713 / jain_7):
    const std::string jain7 = R"(
        (set-logic LIA)
        (declare-fun x11 () Int) (declare-fun x7 () Int) (declare-fun x2 () Int)
        (declare-fun x3 () Int) (declare-fun x1 () Int) (declare-fun x5 () Int)
        (declare-fun x10 () Int) (declare-fun x9 () Int) (declare-fun x6 () Int)
        (assert (and (= x7 (+ x6 (* x11 4194304)))
                     (= (+ x5 (* x9 1048576)) x3)
                     (= (+ (* 2097152 x2) x10) x1)))
        (assert (not (and (exists ((x8 Int)) (= (* 1048576 x8) x3))
                          (exists ((x12 Int)) (= (* 4194304 x12) x7))
                          (exists ((x4 Int)) (= x1 (* x4 2097152))))))
        (assert (and (exists ((x12 Int)) (= x6 (* x12 4194304)))
                     (exists ((x8 Int)) (= x5 (* 1048576 x8)))
                     (exists ((x4 Int)) (= (* x4 2097152) x10))))
        (check-sat)
    )";
    std::string r3 = trim(run_smt2(jain7));
    CHECK(r3 != "sat");
    CHECK(r3.find("(error") == std::string::npos);

    std::cout << "[PASS] test_lia_bound_and_mbqi_regressions\n";
    ++g_passed;
}

static void test_verit_trigger_selection() {
    // 1. General trigger g(x) preferred over ground-specific f(x, 0) / f(x, a) (unsat via g(b) -> f(b, 0)).
    // Moved to tests/regress/arrays_quant/verit_trigger_selection_01.smt2

    // 2. Clean non-looping trigger Q(x) avoids looping trigger P(x) in `Q(x) /\ P(x) => P(s(x))`.
    // Moved to tests/regress/arrays_quant/verit_trigger_selection_02.smt2

    // 3. Standalone inductive rule P(x) => P(s(x)) retains forward chaining from P(c).
    // Moved to tests/regress/arrays_quant/verit_trigger_selection_03.smt2

    // 4. Arithmetic inductive rule P(x) => P(x + 1) retains forward chaining from P(0) (not beaten by P(x+1)).
    // Moved to tests/regress/arrays_quant/verit_trigger_selection_04.smt2

    // 5. Multi-pattern fallback covering 2 variables when no single trigger covers both.
    // Moved to tests/regress/arrays_quant/verit_trigger_selection_05.smt2

    // 6. Nested forall joined by tidy_quantifiers + clean trigger yields exact sat/unsat.
    // Moved to tests/regress/arrays_quant/verit_trigger_selection_06.smt2

    std::cout << "[PASS] test_verit_trigger_selection\n";
    ++g_passed;
}

static void test_ematch_upgrade_and_push_pop() {
    // 1. Direct EMatchingEngine pop-safe caching (init_terms resolved live across CClosure::push/pop!)
    //    AND arithmetic-offset trigger matching (`f(x + 1)` vs `f(a)` / `f(5)`, `f(x, x + 1)` via COMPARE_OFFSET).
    {
        helix_test::SilentLogger log;
        Theory th(Logics::value_of("UFLIA"));
        Sort* is = th.int_sort();
        Sort* i1[1] = {is};
        Sort* i2[2] = {is, is};
        FunctionSymbol* f = th.declare_fun("f", i1, is);
        FunctionSymbol* g = th.declare_fun("g", i2, is);
        Term* a = th.term(th.declare_fun("a", {}, is));
        Term* b = th.term(th.declare_fun("b", {}, is));
        Term* c0 = th.numeral(0, is);
        Term* c1 = th.numeral(1, is);
        Term* c5 = th.numeral(5, is);
        Term* c6 = th.numeral(6, is);

        DPLLEngine eng(th, log);
        CClosure cc(eng);
        CCTerm* ca = cc.create_base_term(a);
        CCTerm* c_0 = cc.create_base_term(c0);
        cc.create_app_term(th.term(g, a, c0), g, {ca, c_0});

        TermVariable* vx = th.create_term_variable("x", is);
        // Compile pattern g(x, 0) BEFORE push; ground term `0` is stored as Term* in init_terms.
        EMatchIndex idx;
        idx.sync(cc);
        EMatchingProgram prog = EMatchingEngine::compile(cc, {vx}, {th.term(g, vx, c0)}, &idx);
        CHECK(prog.valid);

        cc.push();
        CCTerm* cb = cc.create_base_term(b);
        cc.create_app_term(th.term(g, b, c0), g, {cb, c_0});
        idx.sync(cc);
        std::vector<EMatchResult> res;
        EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 2);

        // Pop removes `g(b, 0)` and `b` from CClosure; executing the SAME cached program MUST NOT
        // dereference dangling CCTerm* pointers and must yield only {x -> a}!
        cc.pop();
        idx.sync(cc);
        res.clear();
        EMatchingEngine::execute(cc, prog, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 1);
        CHECK(res[0].subst[vx] == a);

        // Arithmetic-offset pattern `f(x + 1)` matching `f(a)` and `f(5)` -> `x := a - 1` and `x := 4`!
        CCTerm* c_5 = cc.create_base_term(c5);
        CCTerm* c_6 = cc.create_base_term(c6);
        cc.create_app_term(th.term(f, a), f, {ca});
        cc.create_app_term(th.term(f, c5), f, {c_5});
        cc.create_app_term(th.term(g, c5, c6), g, {c_5, c_6});
        idx.sync(cc);

        Term* xp1 = th.term("+", std::vector<Term*>{vx, c1});
        EMatchingProgram p_off = EMatchingEngine::compile(cc, {vx}, {th.term(f, xp1)}, &idx);
        CHECK(p_off.valid);
        CHECK(p_off.has_offset_vars);
        res.clear();
        EMatchingEngine::execute(cc, p_off, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 2);
        bool saw_4 = false;
        bool saw_am1 = false;
        Term* four = th.constant(Rational::value_of(4, 1), is);
        for (const auto& er : res) {
            Term* v = er.subst.at(vx);
            if (v == four) saw_4 = true;
            else saw_am1 = true;
        }
        CHECK(saw_4 && saw_am1);

        // Repeated offset pattern `g(x, x + 1)` must emit COMPARE_OFFSET and match ONLY `g(5, 6)`, NOT `g(a, 0)`!
        EMatchingProgram p_cmp_off = EMatchingEngine::compile(cc, {vx}, {th.term(g, vx, xp1)}, &idx);
        CHECK(p_cmp_off.valid);
        bool has_cmp_off = false;
        for (const auto& ins : p_cmp_off.code) {
            if (ins.op == EMInstr::Op::COMPARE_OFFSET) has_cmp_off = true;
        }
        CHECK(has_cmp_off);
        res.clear();
        EMatchingEngine::execute(cc, p_cmp_off, nullptr, nullptr, 1, 16, res, nullptr, {}, &idx);
        CHECK(res.size() == 1);
        CHECK(res[0].subst[vx] == c5);
    }

    // 2. End-to-end incremental push/pop with explicit :pattern triggers (cached programs across pop!)
    {
        const std::string inc_pat = R"(
            (set-logic UFLIA)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
            (assert (forall ((x Int)) (! (=> (P x) (Q x)) :pattern ((P x)))))
            (push 1)
            (assert (P 10))
            (assert (not (Q 10)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (P 20))
            (assert (not (Q 20)))
            (check-sat)
            (pop 1)
            (push 1)
            (assert (P 30))
            (assert (Q 30))
            (check-sat)
            (pop 1)
        )";
        std::string r = trim(run_smt2(inc_pat));
        CHECK(r.find("unsat\nunsat\n") == 0);
    }

    // 3. Multi-step chained :pattern instantiation (>12 rounds: 16-step chain!) + matching-loop guard!
    //    Includes a self-feeding looping quantifier `Loop(x) => Loop(step(x))` alongside a 16-step
    //    `:pattern` chain `P0 -> P1 -> ... -> P16`: loop is throttled per-quantifier while chain proves UNSAT!
    {
        std::ostringstream smt;
        smt << "(set-logic UFLIA)\n"
            << "(declare-fun step (Int) Int)\n"
            << "(declare-fun Loop (Int) Bool)\n"
            << "(assert (forall ((x Int)) (! (=> (Loop x) (Loop (step x))) :pattern ((Loop x)))))\n"
            << "(assert (Loop 0))\n";
        for (int i = 0; i <= 16; ++i) {
            smt << "(declare-fun P" << i << " (Int) Bool)\n";
        }
        for (int i = 0; i < 16; ++i) {
            smt << "(assert (forall ((x Int)) (! (=> (P" << i << " x) (P" << (i + 1)
                << " x)) :pattern ((P" << i << " x)))))\n";
        }
        smt << "(assert (P0 42))\n"
            << "(assert (not (P16 42)))\n"
            << "(check-sat)\n";
        CHECK(trim(run_smt2(smt.str())) == "unsat");
    }

    // 4. End-to-end arithmetic-offset :pattern `f(x + 1)` matching ground `f(a)` with proofs checked!
    {
        // Moved to tests/regress/arrays_quant/ematch_upgrade_and_push_pop_01.smt2
    }

    std::cout << "[PASS] test_ematch_upgrade_and_push_pop\n";
    ++g_passed;
}

static void test_cegqi_unsat_soundness_and_proofs() {
    // 1. LIA symbolic bound projection: `a < b /\ forall x. (a <= x => b <= x)` -> UNSAT with checked proof!
    {
        // Moved to tests/regress/arrays_quant/cegqi_unsat_soundness_and_proofs_01.smt2
    }

    // 2. LIA non-unit coefficient (|c| > 1): `forall x. not (2 * x = 6)` -> UNSAT with checked proof!
    {
        // Moved to tests/regress/arrays_quant/cegqi_unsat_soundness_and_proofs_02.smt2
    }

    // 3. LRA dense midpoint CEGQI: `a < b /\ forall x. (a < x => b < x)` -> UNSAT with checked proof!
    {
        // Moved to tests/regress/arrays_quant/cegqi_unsat_soundness_and_proofs_03.smt2
    }

    // 4. UFLIA bounded interval quantifier with UNSAT core checking!
    {
        const std::string uflia_bnd = R"(
            (set-option :produce-unsat-cores true)
            (set-option :unsat-core-check-mode true)
            (set-logic UFLIA)
            (declare-fun P (Int) Bool)
            (declare-const a Int)
            (declare-const b Int)
            (declare-const c Int)
            (assert (! (<= a c) :named h1))
            (assert (! (<= c b) :named h2))
            (assert (! (not (P c)) :named h3))
            (assert (! (forall ((x Int)) (=> (and (<= a x) (<= x b)) (P x))) :named h4))
            (check-sat)
            (get-unsat-core)
        )";
        std::string r = trim(run_smt2(uflia_bnd));
        CHECK(r.rfind("unsat\n", 0) == 0);
    }

    // 5. UFDTLIA datatype constructor/tester CEGQI with checked proof!
    {
        // Moved to tests/regress/arrays_quant/cegqi_unsat_soundness_and_proofs_04.smt2
    }

    // 6. BV triggerless quantifier CEGQI (`forall x:BV8. x != 0 /\ x != ~0` -> UNSAT).
    {
        // Moved to tests/regress/arrays_quant/cegqi_unsat_soundness_and_proofs_05.smt2
    }

    // 7. SAT soundness preservation: CEGQI must NEVER mark SAT unsoundly and MUST preserve
    //    `--check-models` / `:model-check-mode true` on SAT quantified formulas!
    {
        const std::string sat_lia = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic LIA)
            (declare-const a Int)
            (assert (> a 0))
            (assert (forall ((x Int)) (=> (> x a) (> x 0))))
            (check-sat)
        )";
        std::string r = trim(run_smt2(sat_lia));
        CHECK(r == "sat" || r == "unknown");
        CHECK(r.find("(error") == std::string::npos);

        // Truly UNSAT formula where simple instantiation might fail must NEVER return "sat"!
        const std::string hard_unsat = R"(
            (set-logic LIA)
            (declare-const a Int)
            (declare-const b Int)
            (assert (= b (+ a 10)))
            (assert (forall ((x Int)) (or (< x a) (> x b) (not (= x (+ a 5))))))
            (check-sat)
        )";
        std::string r2 = trim(run_smt2(hard_unsat));
        CHECK(r2 != "sat");
        CHECK(r2 == "unsat");
    }

    std::cout << "[PASS] test_cegqi_unsat_soundness_and_proofs\n";
    ++g_passed;
}

static void test_yinyang_fuzzy_regressions() {
    // Pure SMT-LIB2 regressions extracted to tests/regress/*/fuzz_*.smt2.
    // Keep only checks that accept multiple valid solver outcomes (sat/unknown).

    // D2: Huge BV shift width (20967 bits) in bv_to_int proof mode must not stack-overflow.
    {
        const std::string wide_sh = R"(
            (set-logic QF_BV)
            (declare-fun x () (_ BitVec 20967))
            (declare-fun y () (_ BitVec 20967))
            (declare-fun z () (_ BitVec 20967))
            (assert (= z (bvshl x y)))
            (assert (= z (bvsdiv x (_ bv1 20967))))
            (assert (distinct x y))
            (check-sat)
        )";
        std::string r = trim(run_smt2(wide_sh, {{":produce-proofs", "true"}, {":proof-check-mode", "true"}}));
        CHECK(r == "sat" || r == "unknown");
    }

    // C4-3: Registering a new quantifier must invalidate cached mbqi_verified_.
    {
        const std::string inc_mbqi = R"(
            (set-logic UFNIA)
            (declare-fun P (Int) Bool)
            (declare-fun R (Int) Bool)
            (assert (forall ((x Int)) (=> (R (mod x x)) (not (P x)))))
            (check-sat)
            (assert (R 0))
            (check-sat)
            (assert (forall ((x Int)) (P x)))
            (check-sat)
            (push)
            (check-sat)
        )";
        std::string out = trim(run_smt2(inc_mbqi));
        CHECK(out == "sat\nsat\nunsat\nunsat" || out == "sat\nsat\nunknown\nunsat");
    }

    std::cout << "[PASS] test_yinyang_fuzzy_regressions\n";
    ++g_passed;
}

int run_arrays_quant_tests() {
    test_stratified_arrays();
    test_quant_rl_learner();
    test_ground_term_rl_ordering();
    test_ematch_priority_scheduler();
    test_model_array_disambiguation_and_checked_eval();
    test_weak_eq_reason_hash_regression();
    test_lia_bound_and_mbqi_regressions();
    test_verit_trigger_selection();
    test_ematch_upgrade_and_push_pop();
    test_cegqi_unsat_soundness_and_proofs();
    test_yinyang_fuzzy_regressions();
    std::cout << "All " << g_passed << " arrays/quant tests passed!\n";
    return 0;
}
