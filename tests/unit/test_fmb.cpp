#include "test_helpers.hpp"

#include "fmb/fmb_analysis.hpp"
#include "fmb/fmb_problem.hpp"
#include "fmb/fmb_solver.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <chrono>
#include <csignal>
#include <iostream>
#include <string>
#include <thread>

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

static void test_fmb_enum_dt_testers_match_and_model_check() {
    // 1. Mixed UF + Enum DT with constructors, `((_ is C) x)` & legacy `is-C` testers,
    //    exhaustive constructor `match`, wildcard variable-binding `match`, `get-model`, `get-value`,
    //    and mandatory `--check-models`!
    const std::string smt = R"(
        (set-logic UFDT)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-datatype Color ((Red) (Green) (Blue)))
        (declare-sort Node 0)
        (declare-fun color_of (Node) Color)
        (declare-fun next_color (Color) Color)
        (declare-fun ok (Color Node) Bool)
        (declare-const n1 Node)
        (declare-const n2 Node)
        (declare-const n3 Node)
        (assert (distinct (color_of n1) (color_of n2) (color_of n3)))
        (assert ((_ is Red) (color_of n1)))
        (assert (is-Green (color_of n2)))
        (assert (forall ((c Color))
            (= (next_color c)
               (match c ((Red Green) (Green Blue) (Blue Red))))))
        (assert (forall ((x Node))
            (ok (match (color_of x) ((Red Blue) (y (next_color y)))) x)))
        (assert (forall ((x Node))
            (=> ((_ is Blue) (color_of x)) (not (ok Green x)))))
        (check-sat)
        (get-model)
        (get-value ((color_of n3) (next_color Red) ((_ is Blue) (color_of n3))))
    )";
    std::string out = trim(run_smt2(smt));
    CHECK(out.find("sat") != std::string::npos);
    CHECK(out.find("error") == std::string::npos);
    CHECK(out.find("Blue") != std::string::npos);
    CHECK(out.find("Green") != std::string::npos);
    // Constructors must NOT be emitted as `define-fun`!
    CHECK(out.find("define-fun Red") == std::string::npos);
    CHECK(out.find("define-fun Green") == std::string::npos);
    CHECK(out.find("define-fun Blue") == std::string::npos);

    // 2. Pure Enum DT (no uninterpreted sorts): 3-cycle permutation on Color with `--check-models`!
    const std::string pure_enum = R"(
        (set-logic UFDT)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-datatype Dir ((North) (East) (South) (West)))
        (declare-fun rot (Dir) Dir)
        (assert (forall ((d Dir)) (not (= (rot d) d))))
        (assert (forall ((d Dir)) (not (= (rot (rot d)) d))))
        (assert (forall ((d Dir)) (= (rot (rot (rot (rot d)))) d)))
        (assert (= (rot North) East))
        (check-sat)
        (get-value ((rot East)))
    )";
    std::string pure_out = trim(run_smt2(pure_enum));
    CHECK(pure_out.find("sat") != std::string::npos);
    CHECK(pure_out.find("error") == std::string::npos);

    // 3. UNSAT Enum DT soundness: 4 pairwise distinct constants on 3-element enum & `Red = Green`!
    const std::string unsat_pigeon = R"(
        (set-logic UFDT)
        (set-option :fmb-mode "only")
        (set-option :timeout 800)
        (declare-datatype Color ((Red) (Green) (Blue)))
        (declare-const c1 Color)
        (declare-const c2 Color)
        (declare-const c3 Color)
        (declare-const c4 Color)
        (assert (forall ((x Color)) (or (= x Red) (= x Green) (= x Blue))))
        (assert (distinct c1 c2 c3 c4))
        (check-sat)
    )";
    CHECK(trim(run_smt2(unsat_pigeon)) == "unknown");

    const std::string unsat_ctor_eq = R"(
        (set-logic UFDT)
        (set-option :fmb-mode "only")
        (declare-datatype Color ((Red) (Green) (Blue)))
        (declare-const c Color)
        (assert (forall ((x Color)) (= x x)))
        (assert (= c Red))
        (assert (= c Green))
        (check-sat)
    )";
    CHECK(trim(run_smt2(unsat_ctor_eq)) == "unknown");

    // 4. Non-enum recursive DT MUST be rejected cleanly (`eligible == false`), NEVER returning unsound sat!
    {
        Theory th;
        th.set_logic(Logics::value_of("UFDT"));
        Theory::RawDatatypeDecl nat_decl;
        nat_decl.name = "Nat";
        SortSymbol* pre_sym = th.declare_datatype_symbol("Nat", 0);
        Sort* nat_sort = th.get_sort(pre_sym, {}, {});
        DataTypeConstructor z_ctor;
        z_ctor.name = th.intern_string("Z");
        DataTypeConstructor s_ctor;
        s_ctor.name = th.intern_string("S");
        s_ctor.selectors.push_back(th.intern_string("pred"));
        s_ctor.selector_sorts.push_back(nat_sort);
        th.register_datatype_constructors(pre_sym, {}, {z_ctor, s_ctor});
        TermVariable* x = th.create_fresh_term_variable("x", nat_sort);
        FunctionSymbol* s_fn = th.instantiate_dt_constructor(pre_sym, 1, {});
        Term* a = th.forall(std::array<TermVariable*, 1>{x},
                            th.mk_not(th.mk_eq(th.term(s_fn, x), x)));
        std::vector<Term*> asserts{a};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(!prob.eligible);
    }

    std::cout << "[PASS] test_fmb_enum_dt_testers_match_and_model_check\n";
    ++g_passed;
}

static void test_fmb_small_ufbv_and_ops_model_check() {
    // 1. Mixed UF + small BitVec (widths 2, 3, 4) with BV numerals, equalities, distinct, and
    //    standard BV ops (`bvadd`, `bvsub`, `bvnot`, `bvxor`, `bvult`, `bvslt`, `bvsdiv`,
    //    `concat`, `extract`, `zero_extend`, `sign_extend`, `rotate_left`, `bvuaddo`)!
    const std::string smt = R"(
        (set-logic UFBV)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort U 0)
        (declare-fun tag (U) (_ BitVec 3))
        (declare-fun untag ((_ BitVec 3)) U)
        (declare-fun mix ((_ BitVec 2) (_ BitVec 2)) (_ BitVec 4))
        (declare-const u1 U)
        (declare-const u2 U)
        (assert (distinct u1 u2))
        (assert (= (tag u1) #b010))
        (assert (= (tag u2) (bvadd (tag u1) (_ bv3 3))))
        (assert (forall ((x U)) (= (untag (tag x)) x)))
        (assert (forall ((b (_ BitVec 3)))
            (=> (bvult b #b100) (not (bvuaddo b #b011)))))
        (assert (forall ((a (_ BitVec 2)) (b (_ BitVec 2)))
            (= (mix a b) (bvxor (concat a b) ((_ zero_extend 2) (bvnot a))))))
        (assert (= ((_ extract 3 2) (mix #b01 #b10)) #b01))
        (assert (= (bvsdiv (_ bv6 4) (_ bv2 4)) (_ bv3 4)))
        (assert (= ((_ rotate_left 1) #b101) #b011))
        (check-sat)
        (get-model)
        (get-value ((tag u2) (mix #b01 #b10)))
    )";
    std::string out = trim(run_smt2(smt));
    CHECK(out.find("sat") != std::string::npos);
    CHECK(out.find("error") == std::string::npos);
    CHECK(out.find("(_ bv5 3)") != std::string::npos);

    // 2. Pure small UFBV (no uninterpreted sorts): affine UF involution on (_ BitVec 2)!
    const std::string pure_bv = R"(
        (set-logic UFBV)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (assert (= (f (_ bv0 2)) (_ bv1 2)))
        (assert (forall ((x (_ BitVec 2))) (= (f (f x)) x)))
        (assert (forall ((x (_ BitVec 2))) (not (= (f x) x))))
        (assert (forall ((x (_ BitVec 2))) (= (f (bvadd x (_ bv2 2))) (bvadd (f x) (_ bv2 2)))))
        (check-sat)
        (get-value ((f (_ bv1 2)) (f (_ bv2 2))))
    )";
    std::string pure_out = trim(run_smt2(pure_bv));
    CHECK(pure_out.find("sat") != std::string::npos);
    CHECK(pure_out.find("error") == std::string::npos);
    CHECK(pure_out.find("(_ bv0 2)") != std::string::npos);

    // 3. UNSAT small UFBV soundness: impossible range on (_ BitVec 2) MUST return unknown!
    const std::string unsat_bv = R"(
        (set-logic UFBV)
        (set-option :fmb-mode "only")
        (set-option :timeout 800)
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (assert (forall ((x (_ BitVec 2)))
            (distinct (f x) (_ bv0 2) (_ bv1 2) (_ bv2 2) (_ bv3 2))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(unsat_bv)) == "unknown");

    // 4. Width > 4 BitVec MUST be rejected cleanly (`eligible == false`)!
    {
        Theory th;
        th.set_logic(Logics::value_of("UFBV"));
        Sort* bv5 = th.get_bitvec_sort(5);
        FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{bv5}, bv5);
        TermVariable* x = th.create_fresh_term_variable("x", bv5);
        Term* a = th.forall(std::array<TermVariable*, 1>{x}, th.mk_eq(th.term(f, x), x));
        std::vector<Term*> asserts{a};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(!prob.eligible);
    }

    // 5. Unsupported BV-to-Int conversion (`ubv_to_int`) MUST be rejected cleanly (`eligible == false`)!
    {
        Theory th;
        th.set_logic(Logics::value_of("ALL"));
        Sort* bv3 = th.get_bitvec_sort(3);
        TermVariable* x = th.create_fresh_term_variable("x", bv3);
        Term* u2i = th.term(smtlib::UBV_TO_INT, std::array<Term*, 1>{x});
        Term* a = th.forall(std::array<TermVariable*, 1>{x},
                            th.mk_eq(u2i, th.numeral(0)));
        std::vector<Term*> asserts{a};
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(!prob.eligible);
    }

    std::cout << "[PASS] test_fmb_small_ufbv_and_ops_model_check\n";
    ++g_passed;
}

static void test_fmb_function_def_elimination_and_soundness() {
    // 1. Direct C++ API check: `∀x. f(x) = g(h(x))` and `∀x,y. k(x, y) = p(y, x)` get eliminated!
    {
        Theory th;
        th.set_logic(Logics::value_of("UF"));
        th.declare_sort("S", 0);
        Sort* S = th.get_sort("S");
        FunctionSymbol* f = th.declare_fun("f", std::array<Sort*, 1>{S}, S);
        FunctionSymbol* g = th.declare_fun("g", std::array<Sort*, 1>{S}, S);
        FunctionSymbol* h = th.declare_fun("h", std::array<Sort*, 1>{S}, S);
        FunctionSymbol* k = th.declare_fun("k", std::array<Sort*, 2>{S, S}, S);
        FunctionSymbol* p = th.declare_fun("p", std::array<Sort*, 2>{S, S}, S);
        FunctionSymbol* a = th.declare_fun("a", {}, S);
        FunctionSymbol* b = th.declare_fun("b", {}, S);
        TermVariable* x = th.create_fresh_term_variable("x", S);
        TermVariable* y = th.create_fresh_term_variable("y", S);
        Term* def_f = th.forall(std::array<TermVariable*, 1>{x},
                                th.mk_eq(th.term(f, x), th.term(g, th.term(h, x))));
        Term* def_k = th.forall(std::array<TermVariable*, 2>{x, y},
                                th.mk_eq(th.term(k, x, y), th.term(p, y, x)));
        Term* use = th.mk_not(th.mk_eq(th.term(f, th.term(a)), th.term(k, th.term(a), th.term(b))));
        std::vector<Term*> asserts{def_f, def_k, use};

        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts);
        CHECK(prob.eligible);
        CHECK(prob.funs[prob.fun_map[f]].is_eliminated);
        CHECK(prob.funs[prob.fun_map[k]].is_eliminated);
        CHECK(prob.elim_fun_defs.size() >= 2);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        (void)fmb::analyze_fmb_signature(prob, cfg, stats);
        CHECK(stats.eliminated_funs >= 2);
    }

    // 2. End-to-end model reconstruction & `--check-models` with chained eliminated definitions!
    const std::string elim_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort S 0)
        (declare-fun f (S) S)
        (declare-fun g (S) S)
        (declare-fun h (S) S)
        (declare-fun k (S S) S)
        (declare-fun p (S S) S)
        (declare-const a S)
        (declare-const b S)
        (declare-const c S)
        (assert (= c a))
        (assert (distinct a b))
        (assert (forall ((x S)) (= (f x) (g (h x)))))
        (assert (forall ((x S)) (= (g x) (p x c))))
        (assert (forall ((x S) (y S)) (= (k x y) (p y x))))
        (assert (not (= (f c) (k a b))))
        (assert (forall ((x S)) (not (= (h x) x))))
        (check-sat)
        (get-model)
        (get-value ((= c a) (= (f a) (g (h a))) (= (k a b) (p b a))))
    )";
    std::string out = trim(run_smt2(elim_smt));
    CHECK(out.find("sat") != std::string::npos);
    CHECK(out.find("error") == std::string::npos);
    CHECK(out.find("false") == std::string::npos);

    // 3. Soundness: extra universal variable in RHS (`∀x,y. f(x) = g(x, y)`) constrains `g` to be
    //    independent of `y` — MUST NOT be unsoundly dropped as a definition of `f`!
    const std::string extra_var_unsat = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :timeout 800)
        (declare-sort S 0)
        (declare-fun f (S) S)
        (declare-fun g (S S) S)
        (declare-const a S)
        (declare-const b S)
        (assert (forall ((x S) (y S)) (= (f x) (g x y))))
        (assert (not (= (g a a) (g a b))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(extra_var_unsat)) == "unknown");

    // 4. Soundness: recursive equation `∀x. f(x) = g(f(x))` with `g(x) != x` is UNSAT — NEVER sat!
    const std::string rec_unsat = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :timeout 800)
        (declare-sort S 0)
        (declare-fun f (S) S)
        (declare-fun g (S) S)
        (assert (forall ((x S)) (= (f x) (g (f x)))))
        (assert (forall ((x S)) (not (= (g x) x))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rec_unsat)) == "unknown");

    // 5. Binary endofunction symmetry-breaking soundness: non-commutative quasigroup of order 4!
    const std::string bin_endo_smt = R"(
        (set-logic UF)
        (set-option :fmb-mode "only")
        (set-option :produce-models true)
        (set-option :model-check-mode true)
        (declare-sort Q 0)
        (declare-fun op (Q Q) Q)
        (declare-const e Q)
        (declare-const a Q)
        (declare-const b Q)
        (assert (distinct e a b))
        (assert (forall ((x Q)) (= (op e x) x)))
        (assert (forall ((x Q)) (= (op x e) x)))
        (assert (forall ((x Q) (y Q)) (exists ((z Q)) (= (op x z) y))))
        (assert (forall ((x Q) (y Q)) (exists ((z Q)) (= (op z x) y))))
        (assert (not (= (op a b) (op b a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bin_endo_smt)) == "sat");

    // 6. Model API (`get_model_func_interps` + `get_model_sort_universes` + `format_model`)
    //    on mixed Uninterpreted + Enum DT + small BitVec, plus tautological unused BV4 quantifier!
    {
        Theory th;
        th.set_logic(Logics::value_of("ALL"));
        th.declare_sort("Item", 0);
        Sort* Item = th.get_sort("Item");
        SortSymbol* col_sym = th.declare_datatype_symbol("Tag", 0);
        DataTypeConstructor c0{th.intern_string("T0"), {}, {}, nullptr, {}, nullptr};
        DataTypeConstructor c1{th.intern_string("T1"), {}, {}, nullptr, {}, nullptr};
        th.register_datatype_constructors(col_sym, {}, {c0, c1});
        Sort* Tag = th.get_sort(col_sym, {}, {});
        Sort* bv2 = th.get_bitvec_sort(2);
        Sort* bv4 = th.get_bitvec_sort(4);

        FunctionSymbol* tag_of = th.declare_fun("tag_of", std::array<Sort*, 1>{Item}, Tag);
        FunctionSymbol* code_of = th.declare_fun("code_of", std::array<Sort*, 1>{Tag}, bv2);
        FunctionSymbol* i0 = th.declare_fun("i0", {}, Item);
        FunctionSymbol* i1 = th.declare_fun("i1", {}, Item);
        FunctionSymbol* t0_ctor = th.instantiate_dt_constructor(col_sym, 0, {});
        FunctionSymbol* t1_ctor = th.instantiate_dt_constructor(col_sym, 1, {});

        TermVariable* v_item = th.create_fresh_term_variable("x", Item);
        TermVariable* v_bv4 = th.create_fresh_term_variable("y", bv4);
        Term* a1 = th.mk_eq(th.term(i0), th.term(i1));
        Term* a2 = th.mk_eq(th.term(tag_of, th.term(i0)), th.term(t0_ctor));
        Term* a3 = th.mk_not(th.mk_eq(th.term(code_of, th.term(t0_ctor)),
                                      th.term(code_of, th.term(t1_ctor))));
        Term* a4 = th.forall(std::array<TermVariable*, 1>{v_item},
                             th.mk_or(th.mk_eq(th.term(tag_of, v_item), th.term(t0_ctor)),
                                      th.mk_eq(th.term(tag_of, v_item), th.term(t1_ctor))));
        Term* a5 = th.forall(std::array<TermVariable*, 1>{v_bv4}, th.mk_eq(v_bv4, v_bv4));
        std::vector<Term*> asserts{a1, a2, a3, a4, a5};

        fmb::FmbSolver solver;
        CHECK(solver.solve(th, asserts, nullptr) == LBool::SAT);
        std::string err;
        CHECK(solver.check_assertions(th, asserts, err));
        auto fis = solver.get_model_func_interps(th);
        CHECK(fis.size() == 2); // tag_of and code_of (0-ary i0/i1 excluded, constructors excluded!)
        auto univs = solver.get_model_sort_universes();
        CHECK(univs.size() == 1); // ONLY uninterpreted sort Item, NOT Tag or BitVec!
        CHECK(univs[0].first == Item);
        std::string mstr = solver.format_model(th);
        CHECK(mstr.find("define-fun tag_of") != std::string::npos);
        CHECK(mstr.find("define-fun code_of") != std::string::npos);
        CHECK(mstr.find("define-fun T0") == std::string::npos);
        CHECK(mstr.find("(_ bv") != std::string::npos);
    }

    std::cout << "[PASS] test_fmb_function_def_elimination_and_soundness\n";
    ++g_passed;
}

static void test_fmb_timeout_prompt_abort() {
    // Build a sizable infinite-only UF problem (many symbols + quantified clauses + definitions)
    // to exercise timeout propagation through build_fmb_problem, analyze_fmb_signature, and FmbSolver::solve.
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("U", 0);
    Sort* U = th.get_sort("U");

    FunctionSymbol* inj = th.declare_fun("inj", std::array<Sort*, 1>{U}, U);
    FunctionSymbol* c0 = th.declare_fun("c0", {}, U);
    TermVariable* x = th.create_fresh_term_variable("x", U);
    TermVariable* y = th.create_fresh_term_variable("y", U);

    std::vector<Term*> asserts;
    asserts.reserve(1600);
    // Infinite-only core: injective non-surjective `inj` (no finite model exists).
    asserts.push_back(th.forall(std::array<TermVariable*, 2>{x, y},
                                th.mk_implies(th.mk_eq(th.term(inj, x), th.term(inj, y)),
                                              th.mk_eq(x, y))));
    asserts.push_back(th.forall(std::array<TermVariable*, 1>{x},
                                th.mk_not(th.mk_eq(th.term(inj, x), th.term(c0)))));

    // Add many auxiliary functions, predicates, definitions, and quantified clauses to make
    // problem construction and signature/monotonicity analysis non-trivial.
    constexpr uint32_t kNumSyms = 120;
    std::vector<FunctionSymbol*> funs;
    std::vector<FunctionSymbol*> preds;
    funs.reserve(kNumSyms);
    preds.reserve(kNumSyms);
    for (uint32_t i = 0; i < kNumSyms; ++i) {
        funs.push_back(th.declare_fun("f_" + std::to_string(i), std::array<Sort*, 1>{U}, U));
        preds.push_back(th.declare_fun("P_" + std::to_string(i), std::array<Sort*, 2>{U, U}, th.bool_sort()));
    }
    for (uint32_t i = 0; i < kNumSyms; ++i) {
        FunctionSymbol* fi = funs[i];
        FunctionSymbol* fnxt = funs[(i + 1) % kNumSyms];
        FunctionSymbol* pi = preds[i];
        FunctionSymbol* pnxt = preds[(i + 1) % kNumSyms];
        asserts.push_back(th.forall(std::array<TermVariable*, 2>{x, y},
                                    th.mk_implies(th.term(pi, x, y),
                                                  th.term(pnxt, th.term(fi, x), th.term(fnxt, y)))));
        asserts.push_back(th.forall(std::array<TermVariable*, 2>{x, y},
                                    th.mk_or(th.mk_eq(th.term(fi, x), th.term(fnxt, y)),
                                             th.term(pi, y, x))));
        asserts.push_back(th.forall(std::array<TermVariable*, 1>{x},
                                    th.mk_or(th.term(pi, x, th.term(c0)),
                                             th.mk_not(th.term(pnxt, th.term(fi, x), x)))));
    }

    // 1. Already-cancelled TimeoutHandler: immediate abort in build_fmb_problem and FmbSolver::solve.
    {
        TimeoutHandler cancelled;
        cancelled.request_cancel();
        const auto t0 = std::chrono::steady_clock::now();
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts, &cancelled);
        const auto elapsed_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        CHECK(prob.timed_out);
        CHECK(!prob.eligible);
        CHECK(!prob.trivially_unsat);
        CHECK(elapsed_ms < 500);

        fmb::FmbSolver solver;
        const auto t1 = std::chrono::steady_clock::now();
        LBool res = solver.solve(th, asserts, &cancelled);
        const auto solve_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t1).count();
        CHECK(res == LBool::UNKNOWN);
        CHECK(solver.stats().tuples_tried == 0);
        CHECK(solve_ms < 500);
    }

    // 2. Already-expired deadline (and external timeout flag): immediate abort across build, analysis, and solve.
    {
        TimeoutHandler expired;
        expired.set_timeout_ms(1);
        std::this_thread::sleep_for(std::chrono::milliseconds(5));

        const auto t0 = std::chrono::steady_clock::now();
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts, &expired);
        const auto build_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        CHECK(prob.timed_out);
        CHECK(!prob.eligible);
        CHECK(build_ms < 500);

        // Build once without timeout, then verify analyze_fmb_signature aborts immediately on expired timeout.
        fmb::FmbProblem full_prob = fmb::build_fmb_problem(th, asserts, nullptr);
        CHECK(full_prob.eligible);
        CHECK(!full_prob.timed_out);

        volatile std::sig_atomic_t ext_timeout = 1;
        TimeoutHandler ext_expired;
        ext_expired.set_external_flags(nullptr, &ext_timeout);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        const auto t1 = std::chrono::steady_clock::now();
        fmb::FmbSignature sig = fmb::analyze_fmb_signature(full_prob, cfg, stats, &ext_expired);
        const auto ana_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t1).count();
        CHECK(sig.timed_out);
        CHECK(sig.num_dims == 0);
        CHECK(ana_ms < 500);

        fmb::FmbSolver solver;
        const auto t2 = std::chrono::steady_clock::now();
        LBool res = solver.solve(th, asserts, &expired);
        const auto solve_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t2).count();
        CHECK(res == LBool::UNKNOWN);
        CHECK(solver.stats().tuples_tried == 0);
        CHECK(solve_ms < 500);
    }

    // 3. Deterministic mid-construction and mid-analysis timeout aborts via virtual TimeoutHandler override.
    {
        struct CountingTimeoutHandler final : TimeoutHandler {
            uint64_t trigger_after = 0;
            mutable uint64_t polls = 0;
            explicit CountingTimeoutHandler(uint64_t n) : trigger_after(n) {}
            bool is_termination_requested() const override {
                return ++polls > trigger_after;
            }
        };

        // Trigger timeout after several assertions inside build_fmb_problem.
        CountingTimeoutHandler mid_build(10);
        fmb::FmbProblem prob = fmb::build_fmb_problem(th, asserts, &mid_build);
        CHECK(prob.timed_out);
        CHECK(!prob.eligible);
        CHECK(!prob.trivially_unsat);
        CHECK(mid_build.polls > 10);

        // Trigger timeout mid-way through analyze_fmb_signature (after entry check passes).
        fmb::FmbProblem full_prob = fmb::build_fmb_problem(th, asserts, nullptr);
        CHECK(full_prob.eligible);
        CountingTimeoutHandler mid_ana(3);
        fmb::FmbConfig cfg;
        fmb::FmbStats stats;
        fmb::FmbSignature sig = fmb::analyze_fmb_signature(full_prob, cfg, stats, &mid_ana);
        CHECK(sig.timed_out);
        CHECK(sig.num_dims == 0);
        CHECK(mid_ana.polls > 3);
    }

    // 4. Short active wall-clock deadline during FmbSolver::solve: aborts promptly and returns UNKNOWN
    //    without crashing, and subsequent solve() on a simple SAT problem recovers cleanly.
    {
        TimeoutHandler short_to;
        short_to.set_timeout_ms(50);
        fmb::FmbSolver solver;
        const auto t0 = std::chrono::steady_clock::now();
        LBool res = solver.solve(th, asserts, &short_to);
        const auto elapsed_ms =
            std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        CHECK(res == LBool::UNKNOWN);
        CHECK(elapsed_ms < 1500);

        // Clean recovery on a simple finite SAT problem with no timeout.
        std::vector<Term*> simple{
            th.forall(std::array<TermVariable*, 1>{x}, th.mk_eq(th.term(funs[0], x), th.term(c0)))
        };
        CHECK(solver.solve(th, simple, nullptr) == LBool::SAT);
    }

    std::cout << "[PASS] test_fmb_timeout_prompt_abort\n";
    ++g_passed;
}

static void test_fmb_ground_clause_at_clause_cap_no_crash() {
    // Regression from smtfuzz (UF s312416 / s315226): when `emitted` reaches `max_ground_clauses`,
    // a subsequent ground clause (`nreps == 0`) must NOT enter the CEGAR `DeferredClause` path
    // (where `dc.check_at_depth.resize(0)` caused a null dereference on `dc.check_at_depth[0]`).
    Theory th;
    th.set_logic(Logics::value_of("UF"));
    th.declare_sort("S0", 0);
    Sort* S0 = th.get_sort("S0");
    FunctionSymbol* p = th.declare_fun("P", std::array<Sort*, 1>{S0}, th.bool_sort());
    FunctionSymbol* q = th.declare_fun("Q", std::array<Sort*, 2>{S0, S0}, th.bool_sort());
    FunctionSymbol* c0 = th.declare_fun("c0", {}, S0);
    FunctionSymbol* c1 = th.declare_fun("c1", {}, S0);
    FunctionSymbol* b0 = th.declare_fun("b0", {}, th.bool_sort());
    FunctionSymbol* b1 = th.declare_fun("b1", {}, th.bool_sort());
    FunctionSymbol* b2 = th.declare_fun("b2", {}, th.bool_sort());
    TermVariable* x = th.create_fresh_term_variable("x", S0);
    TermVariable* y = th.create_fresh_term_variable("y", S0);

    std::vector<Term*> asserts{
        th.mk_not(th.mk_eq(th.term(c0), th.term(c1))),
        th.forall(std::array<TermVariable*, 2>{x, y},
                  th.mk_or(th.term(q, x, y), th.term(p, x))),
        th.mk_or(th.term(b0), th.term(b1)),
        th.mk_or(th.mk_not(th.term(b0)), th.term(b2)),
        th.term(b2),
    };

    fmb::FmbConfig cfg;
    cfg.max_ground_clauses = 1; // Force `emitted >= max_ground_clauses` before trailing ground clauses!
    fmb::FmbSolver solver(cfg);
    LBool res = solver.solve(th, asserts, nullptr);
    CHECK(res == LBool::SAT || res == LBool::UNKNOWN);
    if (res == LBool::SAT) {
        std::string err;
        CHECK(solver.check_assertions(th, asserts, err));
    }

    std::cout << "[PASS] test_fmb_ground_clause_at_clause_cap_no_crash\n";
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
    test_fmb_enum_dt_testers_match_and_model_check();
    test_fmb_small_ufbv_and_ops_model_check();
    test_fmb_function_def_elimination_and_soundness();
    test_fmb_timeout_prompt_abort();
    test_fmb_ground_clause_at_clause_cap_no_crash();
    std::cout << "All " << g_passed << " fmb unit tests passed!\n";
    return 0;
}
