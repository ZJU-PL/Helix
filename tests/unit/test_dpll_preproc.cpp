#include "test_helpers.hpp"

#include "convert/core_preproc.hpp"
#include "dpll/bool_gate.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "theory/nl/nia_bv_approx.hpp"

#include <iostream>
#include <sstream>
#include <string>

using namespace helix;
using helix_test::SilentLogger;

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

static void test_nia_bv_under_approx() {
    // Direct solver API check on negative/nonneg bounds and unsupported ops (div/mod, QF_LIA)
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

    std::cout << "[PASS] test_tidy_quantifiers\n";
    ++g_passed;
}

static void test_dpll_timeout_during_final_check() {
    struct TriggerTermReq final : TerminationRequest {
        bool expired = false;
        bool cancelled = false;
        bool is_termination_requested() const override { return expired || cancelled; }
        bool is_cancelled() const noexcept override { return cancelled; }
    };
    struct AbortingFinalTheory final : ITheory {
        TriggerTermReq& req;
        bool set_cancel = false;
        explicit AbortingFinalTheory(TriggerTermReq& r, bool cancel) : req(r), set_cancel(cancel) {}
        Clause* set_literal(Literal) override { return nullptr; }
        void backtrack_literal(Literal) override {}
        Clause* final_check() override {
            if (set_cancel) req.cancelled = true;
            else req.expired = true;
            return nullptr; // Simulates LinArSolve/CClosure aborting early on termination request
        }
    };

    // Timeout during final_check() must never declare COMPLETE (SAT).
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        DefaultLogger logger;
        TriggerTermReq req;
        DPLLEngine eng(th, logger, &req);
        AbortingFinalTheory mock_th(req, /*cancel=*/false);
        eng.add_theory(&mock_th);
        CHECK(eng.solve());
        CHECK(eng.get_completeness() == DPLLEngine::INCOMPLETE_TIMEOUT);
    }

    // Cancellation during final_check() must report INCOMPLETE_CANCELLED.
    {
        Theory th;
        th.set_logic(Logics::all_logic());
        DefaultLogger logger;
        TriggerTermReq req;
        DPLLEngine eng(th, logger, &req);
        AbortingFinalTheory mock_th(req, /*cancel=*/true);
        eng.add_theory(&mock_th);
        CHECK(eng.solve());
        CHECK(eng.get_completeness() == DPLLEngine::INCOMPLETE_CANCELLED);
    }

    std::cout << "[PASS] test_dpll_timeout_during_final_check\n";
    ++g_passed;
}

static void test_get_consequences_whitebox_and_fallback() {
    // 1. White-box Core CDCL(T): Bool, LIA (incl. negative ints & coupled disjunctions),
    //    CC congruence (f u), compound vars (+ x0 x1), compound assumptions (not c),
    //    minimal assumption tracking, and independent soundness verification.
    {
        HelixSolver s;
        s.set_logic("QF_UFLIA");
        Theory& th = s.theory();
        Sort* bs = th.bool_sort();
        Sort* is = th.int_sort();
        auto mk_bool = [&](const char* nm) { return th.term(th.declare_fun(nm, {}, bs)); };
        auto mk_int = [&](const char* nm) { return th.term(th.declare_fun(nm, {}, is)); };
        Sort* i1[1] = {is};
        FunctionSymbol* f = th.declare_fun("f", i1, is);
        Sort* i2[2] = {is, is};
        FunctionSymbol* plus = th.get_function(smtlib::PLUS, i2);
        FunctionSymbol* geq = th.get_function(smtlib::GEQ, i2);
        FunctionSymbol* leq = th.get_function(smtlib::LEQ, i2);

        Term* a1 = mk_bool("a1");
        Term* a2 = mk_bool("a2");
        Term* b1 = mk_bool("b1");
        Term* b2 = mk_bool("b2");
        Term* b3 = mk_bool("b3");
        Term* x = mk_int("x");
        Term* y = mk_int("y");
        Term* z = mk_int("z");
        Term* u = mk_int("u");
        Term* v = mk_int("v");
        Term* w1 = mk_int("w1");
        Term* w2 = mk_int("w2");
        Term* m10 = th.constant(Rational::value_of(-10), is);
        Term* seven = th.numeral(7, is);
        Term* ninety9 = th.numeral(99, is);
        Term* zero = th.numeral(0, is);

        s.assert_term(th.mk_implies(a1, th.mk_and(b1, th.mk_eq(x, m10))));
        s.assert_term(th.mk_implies(b1, th.mk_or(b2, th.mk_eq(y, seven))));
        s.assert_term(th.mk_and(th.term(geq, z, seven), th.term(leq, z, seven))); // level-0 fixed!
        s.assert_term(th.mk_implies(a2, th.mk_eq(u, v)));
        s.assert_term(th.mk_eq(th.term(f, v), ninety9));
        s.assert_term(th.mk_or(th.mk_eq(w1, zero), th.mk_eq(w2, zero))); // coupled unfixed!

        Term* fu = th.term(f, u);
        Term* x_plus_z = th.term(plus, x, z);
        Term* not_b2 = th.mk_not(b2);
        std::vector<Term*> asms = {a1, a2, not_b2};
        std::vector<Term*> vars = {b1, b2, b3, x, y, z, w1, w2, fu, x_plus_z};
        std::vector<Term*> conseq;
        LBool res = s.get_consequences(asms, vars, conseq);
        CHECK(res == LBool::SAT);
        // Fixed: b1, b2 (false), x (-10), y (7), z (7), (f u) (99), (+ x z) (-3) => 7 consequences.
        // Unfixed: b3, w1, w2.
        CHECK(conseq.size() == 7);

        // Independently verify EVERY emitted consequence is entailed by base assertions alone!
        for (Term* c : conseq) {
            s.push(1);
            s.assert_term(th.mk_not(c));
            CHECK(s.check_sat() == LBool::UNSAT);
            s.pop(1);
        }

        // Verify clean scope restoration: solver still accepts assertions contradicting temporary assumptions.
        s.push(1);
        s.assert_term(th.mk_not(a1));
        s.assert_term(th.mk_not(th.mk_eq(x, m10)));
        CHECK(s.check_sat() == LBool::SAT);
        s.pop(1);
    }

    // 2. SMT-LIB2 parser end-to-end: DT recognizer, uninterpreted sort skipping, BV fallback,
    //    Strings (QF_SLIA), UNSAT assumptions, and Quantifier UNKNOWN.
    {
        auto run_script = [](const std::string& input) -> std::string {
            HelixSolver solver;
            std::ostringstream oss;
            SMTLIB2Parser parser(solver, solver.options(), oss);
            parser.parse_string(input);
            return oss.str();
        };

        // DT enum recognizer + uninterpreted sort skipped
        std::string dt_out = run_script(R"(
            (declare-datatype Color ((Red) (Blue)))
            (declare-sort U 0)
            (declare-const u1 U)
            (declare-const u2 U)
            (declare-const a Bool)
            (declare-const col Color)
            (assert (=> a (is-Red col)))
            (assert (= u1 u2))
            (get-consequences (a) (col u1 u2))
        )");
        CHECK(dt_out.find("sat\n") == 0);
        CHECK(dt_out.find("(=> a (= col Red))") != std::string::npos);
        CHECK(dt_out.find("u1") == std::string::npos);
        CHECK(dt_out.find("u2") == std::string::npos);

        // QF_BV chunked black-box fallback
        std::string bv_out = run_script(R"(
            (set-logic QF_BV)
            (declare-const a Bool)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (declare-const z (_ BitVec 8))
            (assert (=> a (= x #x2a)))
            (assert (= (bvadd x y) #x2c))
            (get-consequences (a) (x y z))
        )");
        CHECK(bv_out.find("sat\n") == 0);
        CHECK(bv_out.find("(=> a (= x ") != std::string::npos);
        CHECK(bv_out.find("(=> a (= y ") != std::string::npos);
        CHECK(bv_out.find("(= z ") == std::string::npos);

        // QF_SLIA Strings
        std::string str_out = run_script(R"(
            (set-logic QF_SLIA)
            (declare-const a Bool)
            (declare-const s String)
            (declare-const t String)
            (declare-const w String)
            (assert (=> a (= s "hi")))
            (assert (= t (str.++ s "!")))
            (get-consequences (a) (s t w))
        )");
        CHECK(str_out.find("sat\n") == 0);
        CHECK(str_out.find("(=> a (= s \"hi\"))") != std::string::npos);
        CHECK(str_out.find("(=> a (= t \"hi!\"))") != std::string::npos);
        CHECK(str_out.find("(= w ") == std::string::npos);

        // UNSAT under assumptions
        std::string unsat_out = run_script(R"(
            (declare-const a Bool)
            (declare-const x Int)
            (assert (not a))
            (get-consequences (a) (x))
        )");
        CHECK(unsat_out == "unsat\n()\n");

        // Quantified formula returns unknown (matching Z3)
        std::string q_out = run_script(R"(
            (declare-fun P (Int) Bool)
            (assert (forall ((x Int)) (P x)))
            (declare-const a Bool)
            (get-consequences (a) (a))
        )");
        CHECK(q_out == "unknown\n()\n");

        // Empty-assertions QF_IDL fast SAT path
        std::string empty_idl = run_script(R"(
            (set-logic QF_IDL)
            (declare-const x Int)
            (get-consequences () (x))
        )");
        CHECK(empty_idl == "sat\n()\n");
    }

    // 3. White-box DiffLogic CDCL(T) get-consequences: QF_IDL & QF_RDL
    //    (FW axiom fixed, transitive cycle fixed, O(1) interval pruning, disjunctive fixed/unfixed,
    //     minimal assumption antecedents, compound query/assumption, incremental cleanup).
    {
        auto verify_dl_script = [](const std::string& logic,
                                   const std::string& setup,
                                   const std::vector<std::string>& assump_exprs,
                                   const std::vector<std::string>& var_exprs,
                                   size_t expected_fixed,
                                   const std::string& post_sat_check) {
            HelixSolver solver;
            std::ostringstream oss;
            SMTLIB2Parser parser(solver, solver.options(), oss);
            parser.parse_string("(set-logic " + logic + ")\n" + setup + "\n");

            // Parse assumptions and variables via parser into solver's Theory using a helper command,
            // or run directly through SMT-LIB2 `(get-consequences ...)` and verify entailment!
            std::string cmd = "(get-consequences (";
            for (size_t i = 0; i < assump_exprs.size(); ++i) {
                if (i) cmd += " ";
                cmd += assump_exprs[i];
            }
            cmd += ") (";
            for (size_t i = 0; i < var_exprs.size(); ++i) {
                if (i) cmd += " ";
                cmd += var_exprs[i];
            }
            cmd += "))\n";
            oss.str("");
            oss.clear();
            parser.parse_string(cmd);
            std::string out = oss.str();
            CHECK(out.find("sat\n(") == 0);

            // Re-parse emitted consequence list by asserting `(not c)` for each top-level consequence
            // inside push/pop and verifying UNSAT under the base assertions!
            std::string body = out.substr(5); // after "sat\n("
            while (!body.empty() && (body.back() == '\n' || body.back() == '\r' || body.back() == ' ')) {
                body.pop_back();
            }
            CHECK(!body.empty() && body.back() == ')');
            body.pop_back(); // strip closing ')'

            // Split top-level s-expressions in `body`
            std::vector<std::string> emitted;
            int depth = 0;
            size_t start = std::string::npos;
            for (size_t i = 0; i < body.size(); ++i) {
                char ch = body[i];
                if (ch == '(') {
                    if (depth == 0) start = i;
                    ++depth;
                } else if (ch == ')') {
                    --depth;
                    if (depth == 0 && start != std::string::npos) {
                        emitted.push_back(body.substr(start, i - start + 1));
                        start = std::string::npos;
                    }
                }
            }
            CHECK(emitted.size() == expected_fixed);

            for (const std::string& c : emitted) {
                oss.str("");
                oss.clear();
                parser.parse_string("(push 1) (assert (not " + c + ")) (check-sat) (pop 1)\n");
                CHECK(oss.str() == "unsat\n");
            }

            // Verify post-get-consequences incremental health
            oss.str("");
            oss.clear();
            parser.parse_string("(push 1) " + post_sat_check + " (check-sat) (pop 1)\n");
            CHECK(oss.str() == "sat\n");
        };

        // QF_IDL white-box test:
        // Fixed (9): x=15, y=13, z=10 (axiom cycle), w=-7 (a1), u=11 (a1), d=4 (disjunctive!),
        //            (+ x 2)=17 (compound Int), (= (- x y) 2)=true (compound Bool), m=8 (compound assumption (= k 3)).
        // Unfixed (5): p, e, b (bounded interval [0,10]), free_i, free_b.
        verify_dl_script(
            "QF_IDL",
            R"(
                (declare-const a1 Bool)
                (declare-const a2 Bool)
                (declare-const p Bool)
                (declare-const free_b Bool)
                (declare-const x Int)
                (declare-const y Int)
                (declare-const z Int)
                (declare-const w Int)
                (declare-const u Int)
                (declare-const d Int)
                (declare-const e Int)
                (declare-const b Int)
                (declare-const k Int)
                (declare-const m Int)
                (declare-const free_i Int)
                (assert (<= (- x y) 2))
                (assert (<= (- y z) 3))
                (assert (<= (- z x) (- 5)))
                (assert (= z 10))
                (assert (=> a1 (= w (- 7))))
                (assert (=> a1 (and (<= (- u z) 1) (<= (- z u) (- 1)))))
                (assert (or (and (= d 4) p) (and (= d 4) (not p))))
                (assert (or (= e 1) (= e 2)))
                (assert (and (<= 0 b) (<= b 10)))
                (assert (= (- m k) 5))
            )",
            {"a1", "a2", "(= k 3)"},
            {"x", "y", "z", "w", "u", "d", "e", "b", "m", "p", "free_i", "free_b", "(+ x 2)", "(= (- x y) 2)"},
            9,
            "(assert (not a1)) (assert (not (= w (- 7)))) (assert (= b 5))");

        // QF_RDL white-box test:
        // Fixed (3): r1=3/2 (axiom), r3=5/2 (disjunctive under a1), r4=2 (chain under a1).
        // Unfixed (4): r2 (strict open (0,1)), r5 (disjunctive 1 or 2), p, free_r.
        verify_dl_script(
            "QF_RDL",
            R"(
                (declare-const a1 Bool)
                (declare-const a2 Bool)
                (declare-const p Bool)
                (declare-const r1 Real)
                (declare-const r2 Real)
                (declare-const r3 Real)
                (declare-const r4 Real)
                (declare-const r5 Real)
                (declare-const free_r Real)
                (assert (<= r1 (/ 3 2)))
                (assert (>= r1 (/ 3 2)))
                (assert (< 0.0 r2))
                (assert (< r2 1.0))
                (assert (=> a1 (or (and (= r3 2.5) p) (and (= r3 2.5) (not p)))))
                (assert (=> a1 (and (<= (- r4 r1) 0.5) (<= (- r1 r4) (- 0.5)))))
                (assert (or (= r5 1.0) (= r5 2.0)))
            )",
            {"a1", "a2"},
            {"r1", "r2", "r3", "r4", "r5", "p", "free_r"},
            3,
            "(assert (not a1)) (assert (= r3 9.0)) (assert (= r2 0.25))");
    }

    std::cout << "[PASS] test_get_consequences_whitebox_and_fallback\n";
    ++g_passed;
}

static void test_prefer_and_initial_values() {
    auto run_script = [](const std::string& input) -> std::string {
        HelixSolver solver;
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, solver.options(), oss);
        parser.parse_string(input);
        return oss.str();
    };

    // 1. Ordered (prefer ...) + (reset-preferences) on disjunctive QF_LIA + conflicting first preference
    {
        std::string out = run_script(R"(
            (set-logic QF_LIA)
            (set-option :produce-models true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (or (= x 1) (= x 2) (= x 3)))
            (assert (and (<= 0 y) (<= y 10)))
            (prefer (= x 3))
            (prefer (= y 99))
            (prefer (= y 6))
            (check-sat)
            (get-value (x y))
            (reset-preferences)
            (prefer (= x 2))
            (check-sat)
            (get-value (x))
        )");
        CHECK(out.find("sat\n((x 3)\n (y 6))\nsat\n((x 2))\n") == 0);
    }

    // 2. DiffLogic (QF_IDL / QF_RDL) native (set-initial-value ...) + (prefer ...)
    {
        std::string idl_out = run_script(R"(
            (set-logic QF_IDL)
            (set-option :produce-models true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (and (<= 0 x) (<= x 20)))
            (assert (or (= y 1) (= y 4)))
            (set-initial-value x 17)
            (prefer (= y 4))
            (check-sat)
            (get-value (x y))
        )");
        CHECK(idl_out.find("sat\n((x 17)\n (y 4))\n") == 0);

        std::string rdl_out = run_script(R"(
            (set-logic QF_RDL)
            (set-option :produce-models true)
            (declare-const r Real)
            (assert (and (<= 0.0 r) (<= r 10.0)))
            (set-initial-value r 3.5)
            (check-sat)
            (get-value (r))
        )");
        CHECK(rdl_out.find("sat\n((r (/ 7.0 2.0)))\n") == 0);
    }

    // 3. Preferences must NEVER fool get-consequences into falsely marking unfixed vars as fixed!
    {
        std::string csq_out = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (assert (or (= x 1) (= x 3)))
            (assert (= y 5))
            (prefer (= x 3))
            (get-consequences () (x y))
        )");
        CHECK(csq_out == "sat\n((= y 5))\n");
    }

    // 4. Scoped push/pop of preferences & error when reset-preferences called inside scope
    {
        std::string scope_out = run_script(R"(
            (set-logic QF_LIA)
            (set-option :produce-models true)
            (declare-const x Int)
            (assert (or (= x 1) (= x 2)))
            (push 1)
            (prefer (= x 2))
            (check-sat)
            (get-value (x))
            (reset-preferences)
            (pop 1)
            (prefer (= x 1))
            (check-sat)
            (get-value (x))
        )");
        CHECK(scope_out.find("sat\n((x 2))\n(error \"reset-preferences can only be invoked at base level\")\nsat\n((x 1))\n") == 0);
    }

    std::cout << "[PASS] test_prefer_and_initial_values\n";
    ++g_passed;
}

static void test_whitebox_lookahead_cubes() {
    // 1. Auto-cubing over theory atoms (empty vars!) on QF_LIA + failed-literal pruning
    {
        HelixSolver s;
        s.set_logic("QF_LIA");
        Theory& th = s.theory();
        Sort* bs = th.bool_sort();
        Sort* is = th.int_sort();
        auto mk_bool = [&](const char* nm) { return th.term(th.declare_fun(nm, {}, bs)); };
        auto mk_int = [&](const char* nm) { return th.term(th.declare_fun(nm, {}, is)); };
        Sort* i2[2] = {is, is};
        FunctionSymbol* leq = th.get_function(smtlib::LEQ, i2);
        FunctionSymbol* geq = th.get_function(smtlib::GEQ, i2);

        Term* p = mk_bool("p");
        Term* q = mk_bool("q");
        Term* x = mk_int("x");
        Term* y = mk_int("y");
        Term* zero = th.numeral(0, is);
        Term* ten = th.numeral(10, is);

        Term* x_le_0 = th.term(leq, x, zero);
        Term* x_ge_10 = th.term(geq, x, ten);
        Term* y_le_0 = th.term(leq, y, zero);
        Term* y_ge_10 = th.term(geq, y, ten);

        // `p` is a failed literal: (p => q) /\ (p => ~q) forces ~p!
        s.assert_term(th.mk_implies(p, q));
        s.assert_term(th.mk_implies(p, th.mk_not(q)));
        s.assert_term(th.mk_or(x_le_0, x_ge_10));
        s.assert_term(th.mk_or(y_le_0, y_ge_10));
        s.assert_term(th.mk_not(th.mk_and(x_le_0, y_le_0)));

        std::vector<std::vector<Term*>> cubes;
        std::vector<Term*> split_vars;
        auto res = s.generate_cubes({}, /*cutoff=*/2u, cubes, &split_vars);
        CHECK(res.has_value() && *res);
        CHECK(cubes.size() >= 2 && cubes.size() <= 4);
        CHECK(!split_vars.empty());

        // Verify: (a) F /\ not(\/ cubes) is UNSAT (partition covers ALL models of F),
        //         (b) every cube is SAT with F, and (c) failed literal `p` never appears positively!
        std::vector<Term*> cube_conjs;
        for (const auto& cb : cubes) {
            Term* conj = cb.empty() ? static_cast<Term*>(th.true_term())
                                    : (cb.size() == 1 ? cb[0] : th.mk_and(cb));
            cube_conjs.push_back(conj);
            for (Term* l : cb) {
                CHECK(l != p);
            }
            s.push(1);
            s.assert_term(conj);
            CHECK(s.check_sat() == LBool::SAT);
            s.pop(1);
        }
        Term* disj = (cube_conjs.size() == 1) ? cube_conjs[0] : th.mk_or(cube_conjs);
        s.push(1);
        s.assert_term(th.mk_not(disj));
        CHECK(s.check_sat() == LBool::UNSAT);
        s.pop(1);

        // Verify clean solver restoration after cubing
        CHECK(s.check_sat() == LBool::SAT);
    }

    // 2. UNSAT formula yields false / 0 cubes
    {
        HelixSolver s;
        s.set_logic("QF_LIA");
        Theory& th = s.theory();
        Sort* is = th.int_sort();
        Term* x = th.term(th.declare_fun("ux", {}, is));
        Sort* i2[2] = {is, is};
        FunctionSymbol* lt = th.get_function(smtlib::LT, i2);
        FunctionSymbol* gt = th.get_function(smtlib::GT, i2);
        s.assert_term(th.term(lt, x, th.numeral(0, is)));
        s.assert_term(th.term(gt, x, th.numeral(5, is)));
        std::vector<std::vector<Term*>> cubes;
        auto res = s.generate_cubes({}, 2u, cubes);
        CHECK(res.has_value() && !*res && cubes.empty());
    }

    std::cout << "[PASS] test_whitebox_lookahead_cubes\n";
    ++g_passed;
}

int run_dpll_preproc_tests() {
    test_truth_table3();
    test_dpll_binary_watches_and_pop();
    test_core_preproc();
    test_clausifier_gate_cache();
    test_nia_bv_under_approx();
    test_deep_implication_clause_minimization();
    test_tidy_quantifiers();
    test_dpll_timeout_during_final_check();
    test_get_consequences_whitebox_and_fallback();
    test_prefer_and_initial_values();
    test_whitebox_lookahead_cubes();
    std::cout << "All " << g_passed << " dpll/preproc tests passed!\n";
    return 0;
}
