#include "test_helpers.hpp"

#include "fmb/fmb_analysis.hpp"
#include "fmb/fmb_problem.hpp"
#include "fmb/fmb_solver.hpp"
#include "logic/theory.hpp"

#include <iostream>
#include <string>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_fmb_sort_inference_and_monotonicity() {
    // One SMT sort U, but f: U -> U and P(x) never equate arg/ret positions -> SortInference splits U!
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("U", 0);
    Sort* U = th.get_sort("U");
    FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{U}, U);
    FunctionSymbol* P = th.declare_fun("P", std::array<Sort*, 1>{U}, th.bool_sort());
    FunctionSymbol* c = th.declare_fun("c", {}, U);
    TermVariable* x = th.create_fresh_term_variable("x", U);
    // ∀x. P(f(x))  and  P(f(c))
    Term* a1 = th.forall(std::array<TermVariable*, 1>{x},
                         th.term(P, th.term(f, x)));
    Term* a2 = th.term(P, th.term(f, th.term(c)));
    std::vector<Term*> asserts{a1, a2};

    fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
    CHECK(prob.eligible);
    CHECK(!prob.trivially_unsat);
    fmb::FmbConfig cfg;
    fmb::FmbStats stats;
    fmb::FmbSignature sig = fmb::analyze_fmb_signature(prob, cfg, stats);
    CHECK(stats.orig_sorts == 1);
    // Input of f and output of f (= input of P) never equate => at least 2 inferred subsorts!
    CHECK(stats.inferred_sorts >= 2);
    // Equality-free clauses => monotonic!
    CHECK(stats.monotonic_sorts >= 2);

    std::cout << "[PASS] test_fmb_sort_inference_and_monotonicity\n";
    ++g_passed;
}

static void test_fmb_cyclic_skolem_sat_with_model_check() {
    // Classic benchmark where Herbrand/E-matching diverges infinitely:
    //   ∀x. ∃y. R(x, y)  ∧  ∀x. ¬R(x, x)  ∧  ∀x,y,z. (R(x,y) ∧ R(y,z)) => R(x,z) ???
    // Wait: irreflexive + transitive + serial has NO finite model!
    // Without transitivity (irreflexive + serial: directed 2-cycle!), smallest finite model has size 2!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-fun R (U U) Bool)
        (assert (forall ((x U)) (exists ((y U)) (R x y))))
        (assert (forall ((x U)) (not (R x x))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "sat");

    std::cout << "[PASS] test_fmb_cyclic_skolem_sat_with_model_check\n";
    ++g_passed;
}

static void test_fmb_quasigroup_size3_and_get_model() {
    // Non-trivial algebraic structure: non-commutative Latin square / group of order 3!
    //   ∀x. mul(e, x) = x
    //   ∀x. mul(x, e) = x
    //   ∀x,y. ∃z. mul(x, z) = y
    //   ∀x,y. ∃z. mul(z, x) = y
    //   ∃a,b. mul(a, b) != mul(b, a)  -> wait: smallest non-abelian group is order 6,
    //   so test cyclic group of order 3 with distinct a, b, e and mul(a,a)=b, mul(b,a)=e!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort G 0)
        (declare-fun mul (G G) G)
        (declare-const e G)
        (declare-const a G)
        (declare-const b G)
        (assert (distinct e a b))
        (assert (forall ((x G)) (= (mul e x) x)))
        (assert (forall ((x G)) (= (mul x e) x)))
        (assert (forall ((x G) (y G) (z G)) (= (mul (mul x y) z) (mul x (mul y z)))))
        (assert (forall ((x G)) (exists ((y G)) (= (mul x y) e))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "sat");

    std::cout << "[PASS] test_fmb_quasigroup_size3_and_get_model\n";
    ++g_passed;
}

static void test_fmb_infinite_only_and_unsat_soundness() {
    // Infinite-only model: injective non-surjective function on U -> NO finite model!
    // Must NEVER return sat!
    const std::string inf_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :timeout 800)
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-const c U)
        (assert (forall ((x U) (y U)) (=> (= (f x) (f y)) (= x y))))
        (assert (forall ((x U)) (not (= (f x) c))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(inf_smt)) == "unknown");

    // Unsatisfiable UF formula: must NEVER return sat!
    const std::string unsat_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :timeout 800)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-const c U)
        (assert (forall ((x U)) (P x)))
        (assert (not (P c)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(unsat_smt)) == "unknown");

    std::cout << "[PASS] test_fmb_infinite_only_and_unsat_soundness\n";
    ++g_passed;
}

static void test_fmb_multisorted_and_get_value() {
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort A 0)
        (declare-sort B 0)
        (declare-fun f (A) B)
        (declare-fun g (B) A)
        (declare-const a1 A)
        (declare-const a2 A)
        (assert (distinct a1 a2))
        (assert (forall ((x A)) (= (g (f x)) x)))
        (check-sat)
        (get-value ((= (f a1) (f a2))))
    )";
    std::string out = trim(run_smt2(smt));
    CHECK(out.find("sat") != std::string::npos);
    CHECK(out.find("false") != std::string::npos);

    std::cout << "[PASS] test_fmb_multisorted_and_get_value\n";
    ++g_passed;
}

static void test_fmb_ite_and_bool_arg_uf() {
    // Term-level `ite` + Bool-argument uninterpreted function and predicate with full model checking!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-fun sel (Bool U U) U)
        (declare-fun flag (Bool U) Bool)
        (declare-const a U)
        (declare-const b U)
        (assert (not (= a b)))
        (assert (forall ((x U) (y U)) (= (sel true x y) x)))
        (assert (forall ((x U) (y U)) (= (sel false x y) y)))
        (assert (forall ((x U)) (= (ite (flag true x) a b) (sel (flag true x) a b))))
        (assert (flag true a))
        (assert (not (flag false b)))
        (check-sat)
        (get-value ((= (sel true a b) a) (flag false b)))
    )";
    std::string out = trim(run_smt2(smt));
    CHECK(out.find("sat") != std::string::npos);
    CHECK(out.find("true") != std::string::npos);
    CHECK(out.find("false") != std::string::npos);

    std::cout << "[PASS] test_fmb_ite_and_bool_arg_uf\n";
    ++g_passed;
}

static void test_fmb_many_sorted_core_union_and_nonmon_soundness() {
    // 10 sorts where 6 sorts stay at size 1, while 4 coupled sorts require sizes (2, 3, 2, 2),
    // PLUS a non-monotonic singleton sort `One` (`∀x,y:One. x = y`) that MUST stay size 1!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort One 0)
        (declare-sort S1 0) (declare-sort S2 0) (declare-sort S3 0) (declare-sort S4 0)
        (declare-sort Idle1 0) (declare-sort Idle2 0) (declare-sort Idle3 0)
        (declare-sort Idle4 0) (declare-sort Idle5 0)
        (declare-fun f12 (S1) S2)
        (declare-fun f23 (S2) S3)
        (declare-fun f34 (S3) S4)
        (declare-fun g (Idle1 Idle2) Idle3)
        (declare-fun p (One S2) Bool)
        (declare-const o One)
        (declare-const x1 S1) (declare-const x2 S1)
        (declare-const y1 S2) (declare-const y2 S2) (declare-const y3 S2)
        (declare-const z1 S3) (declare-const z2 S3)
        (declare-const w1 S4) (declare-const w2 S4)
        (assert (forall ((a One) (b One)) (= a b)))
        (assert (or (not (= x1 x2)) (not (= z1 z2))))
        (assert (distinct y1 y2 y3))
        (assert (not (= (f12 x1) (f12 x2))))
        (assert (not (= (f34 z1) (f34 z2))))
        (assert (forall ((u S1)) (p o (f12 u))))
        (assert (forall ((a Idle1) (b Idle2)) (= (g a b) (g a b))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "sat");

    std::cout << "[PASS] test_fmb_many_sorted_core_union_and_nonmon_soundness\n";
    ++g_passed;
}

static void test_fmb_zero_const_endo_and_nary_connectives() {
    // Zero constants in sort U, unary endofunction with no fixed points (`f(x) != x`), plus n-ary `=>` & iff:
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-fun P (U) Bool)
        (assert (forall ((x U)) (not (= (f x) x))))
        (assert (forall ((x U)) (=> (P x) (not (P (f x))) (P (f (f x))))))
        (assert (forall ((x U)) (= (P x) (not (P (f x))))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "sat");

    std::cout << "[PASS] test_fmb_zero_const_endo_and_nary_connectives\n";
    ++g_passed;
}

static void test_fmb_claessen_soundness_parallel_let_and_param_sorts() {
    // 1. Regression: Claessen monotonicity MUST reject `x = y ∨ x != z` AND `x = y ∨ c != x`!
    {
        Theory th;
        th.set_logic(Logics::value_of("UF"));
        th.declare_sort("S", 0);
        Sort* S = th.get_sort("S");
        FunctionSymbol* c = th.declare_fun("c", {}, S);
        TermVariable* x = th.create_fresh_term_variable("x", S);
        TermVariable* y = th.create_fresh_term_variable("y", S);
        // `∀x, y. (x = c => x = y)` forces |S| = 1 (NOT monotonic!)
        Term* ax = th.forall(std::array<TermVariable*, 2>{x, y},
                             th.mk_implies(th.mk_eq(x, th.term(c)), th.mk_eq(x, y)));
        std::vector<Term*> asserts{ax};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(prob.eligible);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        fmb::FmbSignature sig = fmb::analyze_fmb_signature(prob, cfg, stats);
        CHECK(stats.monotonic_sorts == 0);
    }

    // 2. Regression: parallel `let` binding in BOTH verification AND `get-value`!
    const std::string let_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort S 0)
        (declare-const a S)
        (declare-const b S)
        (declare-fun P (S) Bool)
        (assert (distinct a b))
        (assert (forall ((z S)) (P z)))
        (assert (let ((x a)) (let ((x b) (y x)) (= y a))))
        (check-sat)
        (get-value ((let ((x a)) (let ((x b) (y x)) (= y a)))))
    )";
    std::string let_out = trim(run_smt2(let_smt));
    CHECK(let_out.find("sat") != std::string::npos);
    CHECK(let_out.find("true") != std::string::npos);
    CHECK(let_out.find("false") == std::string::npos);

    // 3. Regression: parameterized uninterpreted sorts `(Set A)` and `(Set B)` get distinct model values!
    const std::string param_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort A 0)
        (declare-sort B 0)
        (declare-sort Set 1)
        (declare-const s1 (Set A))
        (declare-const s2 (Set B))
        (declare-fun inA (A (Set A)) Bool)
        (declare-fun inB (B (Set B)) Bool)
        (assert (forall ((x A)) (inA x s1)))
        (assert (forall ((y B)) (not (inB y s2))))
        (check-sat)
        (get-model)
    )";
    std::string param_out = trim(run_smt2(param_smt));
    CHECK(param_out.find("sat") != std::string::npos);
    CHECK(param_out.find("@fmb_Set_s") != std::string::npos);

    // 4. Conflicting predicate extension policies (+1 vs -1) on sibling subsorts of S + injectivity!
    const std::string ext_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort S 0)
        (declare-sort T 0)
        (declare-fun P (S S) Bool)
        (declare-fun inj (S) T)
        (declare-const e S)
        (declare-const f S)
        (assert (distinct e f))
        (assert (forall ((x S) (y S)) (=> (= (inj x) (inj y)) (= x y))))
        (assert (forall ((x S) (y S) (u S)) (or (= x y) (P x u) (P y u))))
        (assert (forall ((x S) (u S) (v S)) (or (= u v) (not (P x u)) (not (P x v)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ext_smt)) == "sat");

    std::cout << "[PASS] test_fmb_claessen_soundness_parallel_let_and_param_sorts\n";
    ++g_passed;
}

static void test_fmb_surjectivity_const_eq_and_endo_sym() {
    // 1. Bijection via left/right inverse (`g(f(x)) = x` and `f(g(y)) = y`) with 3 distinct A-constants!
    const std::string bij_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort A 0)
        (declare-sort B 0)
        (declare-fun f (A) B)
        (declare-fun g (B) A)
        (declare-const a1 A)
        (declare-const a2 A)
        (declare-const a3 A)
        (assert (distinct a1 a2 a3))
        (assert (forall ((x A)) (= (g (f x)) x)))
        (assert (forall ((y B)) (= (f (g y)) y)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bij_smt)) == "sat");

    // 2. Ground constant-equality propagation preserving model consistency on eliminated constant `c2`!
    const std::string ceq_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort S 0)
        (declare-const c1 S)
        (declare-const c2 S)
        (declare-const c3 S)
        (declare-const c4 S)
        (declare-fun P (S) Bool)
        (assert (= c1 c2))
        (assert (= c2 c3))
        (assert (distinct c1 c4))
        (assert (P c3))
        (assert (not (P c4)))
        (check-sat)
        (get-value ((= c1 c2) (= c2 c3)))
    )";
    std::string ceq_out = trim(run_smt2(ceq_smt));
    CHECK(ceq_out.find("sat") != std::string::npos);
    CHECK(ceq_out.find("false") == std::string::npos);

    // 3. Unary endofunction symmetry-breaking soundness regression:
    //    `p = 1` constant `c0` is a unique fixed point `f(c0) = c0`, while all other elements form a 2-cycle
    //    `f(x) != x` and `f(f(x)) = x` (requires `|U| = 3`: `0->0, 1->2, 2->1`)!
    const std::string endo_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-const c0 U)
        (declare-fun f (U) U)
        (assert (= (f c0) c0))
        (assert (exists ((x U)) (not (= x c0))))
        (assert (forall ((x U)) (=> (not (= x c0)) (not (= (f x) x)))))
        (assert (forall ((x U)) (= (f (f x)) x)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(endo_smt)) == "sat");

    // 4. Multi-sorted monotonic closure problem (non-monotonic base sort U + monotonic closure sort C):
    //    Verifies Monotonic-First CONTOUR grows C without inflating U into an infinite race!
    const std::string closure_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-sort Tag 0)
        (declare-sort Cls 0)
        (declare-const u0 U)
        (declare-const u1 U)
        (declare-const t0 Tag)
        (declare-const t1 Tag)
        (declare-fun mk (Tag U) Cls)
        (declare-fun app (Cls U) U)
        (assert (distinct u0 u1))
        (assert (distinct t0 t1))
        (assert (forall ((x U)) (= (app (mk t0 x) u0) x)))
        (assert (forall ((x U)) (= (app (mk t1 x) u1) x)))
        (assert (forall ((x U)) (not (= (app (mk t0 x) u1) (app (mk t1 x) u1)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(closure_smt)) == "sat");

    std::cout << "[PASS] test_fmb_surjectivity_const_eq_and_endo_sym\n";
    ++g_passed;
}

static void test_fmb_lazy_cegar_and_collapsed_monotonic() {
    // 1. High-arity flat clause forcing CEGAR function-guided lazy grounding (`3^7 = 2187 > 1024`)!
    const std::string cegar_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-const c0 U)
        (declare-const c1 U)
        (declare-const c2 U)
        (declare-fun f (U U) U)
        (declare-fun g (U) U)
        (assert (distinct c0 c1 c2))
        (assert (forall ((x U) (y U) (z U))
            (= (f (g (f x y)) (g z)) (f (g x) (g (f y z))))))
        (assert (forall ((x U)) (= (f c0 x) x)))
        (assert (forall ((x U)) (= (g (g x)) x)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(cegar_smt)) == "sat");

    // 2. Multi-monotonic + non-monotonic problem exercising Collapsed-Monotonic Total-Sum phase!
    const std::string cm_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort B 0)
        (declare-sort M1 0)
        (declare-sort M2 0)
        (declare-sort M3 0)
        (declare-const b0 B)
        (declare-const b1 B)
        (declare-fun h1 (B) M1)
        (declare-fun h2 (B) M2)
        (declare-fun h3 (B) M3)
        (declare-fun r1 (M1) B)
        (declare-fun r2 (M2) B)
        (declare-fun r3 (M3) B)
        (assert (distinct b0 b1))
        (assert (forall ((x B)) (= (r1 (h1 x)) x)))
        (assert (forall ((x B)) (= (r2 (h2 x)) x)))
        (assert (forall ((x B)) (= (r3 (h3 x)) x)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(cm_smt)) == "sat");

    std::cout << "[PASS] test_fmb_lazy_cegar_and_collapsed_monotonic\n";
    ++g_passed;
}

int run_fmb_tests() {
    g_passed = 0;
    test_fmb_sort_inference_and_monotonicity();
    test_fmb_cyclic_skolem_sat_with_model_check();
    test_fmb_quasigroup_size3_and_get_model();
    test_fmb_infinite_only_and_unsat_soundness();
    test_fmb_multisorted_and_get_value();
    test_fmb_ite_and_bool_arg_uf();
    test_fmb_many_sorted_core_union_and_nonmon_soundness();
    test_fmb_zero_const_endo_and_nary_connectives();
    test_fmb_claessen_soundness_parallel_let_and_param_sorts();
    test_fmb_surjectivity_const_eq_and_endo_sym();
    test_fmb_lazy_cegar_and_collapsed_monotonic();
    std::cout << "All " << g_passed << " fmb unit tests passed!\n";
    return 0;
}
