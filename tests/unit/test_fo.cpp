#include "test_helpers.hpp"

#include "fo/fo_clausifier.hpp"
#include "fo/fo_solver.hpp"
#include "fo/fo_term.hpp"

#include <iostream>
#include <string>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_fo_kbo_and_unification() {
    fo::FoTermArena arena;
    fo::FoSortId sU = arena.add_sort("U");
    fo::FoSymId c = arena.add_sym("c", {}, sU, false, false, false);
    fo::FoSymId f = arena.add_sym("f", {sU}, sU, false, false, false);
    fo::FoSymId g = arena.add_sym("g", {sU, sU}, sU, false, false, false);
    arena.assign_kbo_precedences();

    fo::FoTermId x = fo::make_var(sU, 0);
    fo::FoTermId y = fo::make_var(sU, 1);
    fo::FoTermId tc = arena.mk_const(c);
    fo::FoTermId fx = arena.mk_app(f, std::array<fo::FoTermId, 1>{x});
    fo::FoTermId fc = arena.mk_app(f, std::array<fo::FoTermId, 1>{tc});
    fo::FoTermId gxy = arena.mk_app(g, std::array<fo::FoTermId, 2>{x, y});

    // Subterm property: f(x) > x, f(c) > c, g(x, y) > x
    CHECK(fo::kbo_compare(arena, fx, x) == fo::KboOrd::GT);
    CHECK(fo::kbo_compare(arena, x, fx) == fo::KboOrd::LT);
    CHECK(fo::kbo_compare(arena, fc, tc) == fo::KboOrd::GT);
    CHECK(fo::kbo_compare(arena, gxy, x) == fo::KboOrd::GT);
    // Incomparable variable balance: f(x) vs f(y)
    CHECK(fo::kbo_compare(arena, fx, arena.mk_app(f, std::array<fo::FoTermId, 1>{y})) == fo::KboOrd::INCOMP);

    // Occurs check rejects x = f(x)
    fo::FoSubst bad;
    CHECK(!fo::fo_unify(arena, x, fx, bad));

    // Valid unification: g(f(x), y) with g(y, f(c)) -> x = c, y = f(c)
    fo::FoSubst good;
    fo::FoTermId t1 = arena.mk_app(g, std::array<fo::FoTermId, 2>{fx, y});
    fo::FoTermId t2 = arena.mk_app(g, std::array<fo::FoTermId, 2>{y, fc});
    CHECK(fo::fo_unify(arena, t1, t2, good));
    CHECK(fo::fo_apply_subst(arena, t1, good) == fo::fo_apply_subst(arena, t2, good));

    std::cout << "[PASS] test_fo_kbo_and_unification\n";
    ++g_passed;
}

static void test_fo_involutive_group_is_abelian() {
    // Classic Superposition benchmark where E-matching fails completely (deep equational rewriting!):
    // Group axioms + `∀x. mul(x, x) = e` => `mul(a, b) = mul(b, a)`!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort G 0)
        (declare-fun mul (G G) G)
        (declare-const e G)
        (declare-const a G)
        (declare-const b G)
        (assert (forall ((x G)) (= (mul e x) x)))
        (assert (forall ((x G)) (= (mul x e) x)))
        (assert (forall ((x G) (y G) (z G)) (= (mul (mul x y) z) (mul x (mul y z)))))
        (assert (forall ((x G)) (= (mul x x) e)))
        (assert (not (= (mul a b) (mul b a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_fo_involutive_group_is_abelian\n";
    ++g_passed;
}

static void test_fo_group_left_right_identity_and_inverse() {
    // Left identity + left inverse + associativity => right identity `mul(a, e) = a`!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort G 0)
        (declare-fun mul (G G) G)
        (declare-fun inv (G) G)
        (declare-const e G)
        (declare-const a G)
        (assert (forall ((x G)) (= (mul e x) x)))
        (assert (forall ((x G)) (= (mul (inv x) x) e)))
        (assert (forall ((x G) (y G) (z G)) (= (mul (mul x y) z) (mul x (mul y z)))))
        (assert (not (= (mul a e) a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_fo_group_left_right_identity_and_inverse\n";
    ++g_passed;
}

static void test_fo_avatar_splitting_and_backtracking() {
    // Disjunctive FO problem requiring AVATAR splitting + backtracking across branches:
    //   (∀x. P(x)) ∨ (∀y. Q(y))
    //   (∀x. P(x) => R(x))
    //   (∀y. Q(y) => S(y))
    //   ¬R(a) ∧ ¬S(b)
    // Branch 1 (∀x. P(x)) derives contradiction ¬R(a) & R(a) -> AVATAR conflict ->
    // backtracks to Branch 2 (∀y. Q(y)) -> derives contradiction ¬S(b) & S(b) -> SAT UNSAT!
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-fun R (U) Bool)
        (declare-fun S (U) Bool)
        (declare-const a U)
        (declare-const b U)
        (assert (or (forall ((x U)) (P x)) (forall ((y U)) (Q y))))
        (assert (forall ((x U)) (=> (P x) (R x))))
        (assert (forall ((y U)) (=> (Q y) (S y))))
        (assert (not (R a)))
        (assert (not (S b)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_fo_avatar_splitting_and_backtracking\n";
    ++g_passed;
}

static void test_fo_sine_needle_in_haystack() {
    // 250 irrelevant axioms + 2 relevant axioms -> SInE selects the needle cleanly!
    std::string smt = "(set-logic UF)\n"
                      "(set-option :fo-sup-mode \"only\")\n"
                      "(set-option :fo-sine true)\n"
                      "(declare-sort U 0)\n"
                      "(declare-fun target_f (U) U)\n"
                      "(declare-const seed U)\n";
    for (int i = 0; i < 200; ++i) {
        smt += "(declare-fun noise_" + std::to_string(i) + " (U) U)\n";
    }
    for (int i = 0; i < 199; ++i) {
        smt += "(assert (forall ((x U)) (= (noise_" + std::to_string(i) + " x) "
               "(noise_" + std::to_string(i + 1) + " (noise_" + std::to_string(i) + " x)))))\n";
    }
    smt += "(assert (forall ((x U)) (= (target_f (target_f x)) x)))\n";
    smt += "(assert (not (= (target_f (target_f (target_f (target_f seed)))) seed)))\n";
    smt += "(check-sat)\n";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_fo_sine_needle_in_haystack\n";
    ++g_passed;
}

static void test_fo_sat_formulas_never_unsat() {
    // Satisfiable cyclic Skolem UF formula: MUST NOT return unsat!
    const std::string sat1 = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 600)
        (declare-sort U 0)
        (declare-fun R (U U) Bool)
        (assert (forall ((x U)) (exists ((y U)) (R x y))))
        (assert (forall ((x U)) (not (R x x))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sat1)) == "unknown");

    // Satisfiable AVATAR backtracking test (branch 1 fails, branch 2 is SAT!):
    // MUST NOT return unsat!
    const std::string sat2 = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 600)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-const a U)
        (assert (or (forall ((x U)) (P x)) (forall ((y U)) (Q y))))
        (assert (not (P a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sat2)) == "unknown");

    std::cout << "[PASS] test_fo_sat_formulas_never_unsat\n";
    ++g_passed;
}

static void test_fo_match_swap_and_predicate_factoring() {
    // Regression: simultaneous `fo_apply_match_subst` MUST terminate cleanly on variable swaps/cycles!
    fo::FoTermArena arena;
    fo::FoSortId sU = arena.add_sort("U");
    fo::FoSymId f = arena.add_sym("f", {sU, sU}, sU, false, false, false);
    arena.assign_kbo_precedences();
    fo::FoTermId x0 = fo::make_var(sU, 0);
    fo::FoTermId x1 = fo::make_var(sU, 1);
    fo::FoTermId f01 = arena.mk_app(f, std::array<fo::FoTermId, 2>{x0, x1});
    fo::FoTermId f10 = arena.mk_app(f, std::array<fo::FoTermId, 2>{x1, x0});
    fo::FoSubst swap_sub;
    CHECK(fo::fo_match(arena, f01, f10, swap_sub));
    CHECK(fo::fo_apply_match_subst(arena, f01, swap_sub) == f10);

    // Self-referential match `{x0 -> f(x0, x1)}` must terminate and substitute simultaneously:
    fo::FoTermId ff = arena.mk_app(f, std::array<fo::FoTermId, 2>{f01, x1});
    fo::FoSubst self_sub;
    CHECK(fo::fo_match(arena, f01, ff, self_sub));
    CHECK(fo::fo_apply_match_subst(arena, f01, self_sub) == ff);

    // Refutational completeness: Ordered Positive Predicate Factoring is REQUIRED for
    //   `(∀x,y. P(x) ∨ P(y)) ∧ (∀u,v. ¬P(u) ∨ ¬P(v))`!
    const std::string factor_smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (assert (forall ((x U) (y U)) (or (P x) (P y))))
        (assert (forall ((u U) (v U)) (or (not (P u)) (not (P v)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(factor_smt)) == "unsat");

    std::cout << "[PASS] test_fo_match_swap_and_predicate_factoring\n";
    ++g_passed;
}

static void test_fo_der_cnf_dist_and_isabelle_encoding() {
    // Tests DER, small CNF distribution `(or (and A B) (and (not A) (not B)))`,
    // Isabelle `(=> (=> A false) false)` double-negation, and n-ary `=>` / chainable `=`:
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun in_s (U U) Bool)
        (declare-fun sing (U) U)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (assert (forall ((x U) (y U))
            (or (and (not (= x y)) (not (in_s x (sing y))))
                (and (= x y) (in_s x (sing y))))))
        (assert (= a b c))
        (assert (=> (=> (in_s a (sing c)) false) false))
        (assert (=> (in_s b (sing a)) (in_s c (sing b)) false))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_fo_der_cnf_dist_and_isabelle_encoding\n";
    ++g_passed;
}

static void test_fo_ufdt_match_and_bool_arg_uf() {
    // UFDT with `match` + `define-fun-rec` + 1-step DT acyclicity:
    const std::string dt_smt = R"(
        (set-logic UFDT)
        (set-option :fo-sup-mode "only")
        (declare-sort E 0)
        (declare-datatype List ((nil) (cons (hd E) (tl List))))
        (define-fun is_nil ((xs List)) Bool
            (match xs ((nil true) ((cons h t) false))))
        (declare-const e E)
        (declare-const xs List)
        (assert (forall ((x List)) (=> (is_nil x) (= x nil))))
        (assert (= (cons e xs) xs))
        (check-sat)
    )";
    CHECK(trim(run_smt2(dt_smt)) == "unsat");

    // Bool-argument uninterpreted function via `@fo_bool` proxy sort:
    const std::string bool_arg_smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun f (Bool U) U)
        (declare-const a U)
        (declare-const c U)
        (assert (forall ((b Bool) (x U)) (= (f b x) c)))
        (assert (not (= (f true a) (f false a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bool_arg_smt)) == "unsat");

    std::cout << "[PASS] test_fo_ufdt_match_and_bool_arg_uf\n";
    ++g_passed;
}

static void test_fo_avatar_freeze_thaw_and_bwd_unit_res() {
    // Exercises AVATAR multi-split backtracking, freeze/thaw immutability, and unit ground propagation:
    const std::string smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (assert (or (= (f a) b) (= (f a) c) (P a)))
        (assert (or (not (= (f a) b)) (Q b)))
        (assert (or (not (= (f a) c)) (Q c)))
        (assert (forall ((x U)) (=> (P x) (Q x))))
        (assert (not (Q a)))
        (assert (not (Q b)))
        (assert (not (Q c)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_fo_avatar_freeze_thaw_and_bwd_unit_res\n";
    ++g_passed;
}

static void test_fo_avatar_twin_bool_dt_and_smart_selection() {
    // 1. Regression: AVATAR newly interned opposite-polarity ground twin ALREADY true in SAT model!
    const std::string twin_smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort S 0)
        (declare-fun P (S) Bool)
        (declare-fun Q (S) Bool)
        (declare-fun R (S) Bool)
        (declare-fun S1 (S) Bool)
        (declare-const a S)
        (declare-const b S)
        (declare-const d S)
        (declare-const e S)
        (assert (or (P a) (Q b)))
        (assert (or (R d) (S1 e)))
        (assert (or (not (P a)) (R d)))
        (assert (forall ((x S)) (P x)))
        (assert (forall ((x S)) (not (R x))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(twin_smt)) == "unsat");

    // 2. Regression: UFDT Bool-field constructor triggers `@fo_bool` proxy axioms (`@fo_true != @fo_false`)!
    const std::string box_smt = R"(
        (set-logic UFDT)
        (set-option :fo-sup-mode "only")
        (declare-datatype Box ((box (val Bool))))
        (declare-const b Box)
        (assert (forall ((x Box) (y Box)) (= x y)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(box_smt)) == "unsat");

    // 3. Smart literal selection + Forward Subsumption Demodulation:
    //    `P(x) => f(x) = g(x)` + deep-embedding equality definition `holds(e, eq(x, y)) <=> ev(e, x) = ev(e, y)`!
    const std::string sel_smt = R"(
        (set-logic UFDT)
        (set-option :fo-sup-mode "only")
        (declare-sort Env 0)
        (declare-sort Expr 0)
        (declare-sort Form 0)
        (declare-datatypes ((Nat 0)) (((S (p Nat)) (Z))))
        (declare-fun add (Nat Nat) Nat)
        (declare-fun ev (Env Expr) Nat)
        (declare-fun holds (Env Form) Bool)
        (declare-fun eqf (Expr Expr) Form)
        (declare-fun e0 () Expr)
        (declare-fun eS (Expr) Expr)
        (declare-fun eP (Expr Expr) Expr)
        (declare-const env Env)
        (assert (forall ((e Env)) (= (ev e e0) Z)))
        (assert (forall ((e Env) (x Expr)) (= (ev e (eS x)) (S (ev e x)))))
        (assert (forall ((e Env) (x Expr) (y Expr)) (= (ev e (eP x y)) (add (ev e x) (ev e y)))))
        (assert (forall ((y Nat)) (= (add Z y) y)))
        (assert (forall ((x Nat) (y Nat)) (= (add (S x) y) (S (add x y)))))
        (assert (forall ((e Env) (x Expr) (y Expr)) (= (= (ev e x) (ev e y)) (holds e (eqf x y)))))
        (assert (not (holds env (eqf (eP (eS e0) (eS (eS e0))) (eS (eS (eS e0)))))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sel_smt)) == "unsat");

    // 4. 2-literal Equality Resolution with smart selection:
    //    `holds(e, eqf(x, y)) \/ ev(e, x) != ev(e, y)` still derives unit reflexivity
    //    `holds(e, eqf(x, x))` even when `holds(...)` is KBO-larger and selected!
    const std::string er2_smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort Env 0)
        (declare-sort Expr 0)
        (declare-sort Form 0)
        (declare-sort Val 0)
        (declare-fun ev (Env Expr) Val)
        (declare-fun holds (Env Form) Bool)
        (declare-fun eqf (Expr Expr) Form)
        (declare-fun ok (Expr) Bool)
        (declare-const env Env)
        (declare-const a Expr)
        (assert (forall ((e Env) (x Expr) (y Expr)) (or (holds e (eqf x y)) (not (= (ev e x) (ev e y))))))
        (assert (forall ((e Env) (x Expr)) (or (not (holds e (eqf x x))) (ok x))))
        (assert (not (ok a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(er2_smt)) == "unsat");

    std::cout << "[PASS] test_fo_avatar_twin_bool_dt_and_smart_selection\n";
    ++g_passed;
}

static void test_fo_ur_res_fv_lpo_ground_cc_and_pure_pred() {
    // 1. LPO comparison properties & ReverseArity precedence
    {
        fo::FoTermArena arena;
        fo::FoSortId sU = arena.add_sort("U");
        fo::FoSymId c = arena.add_sym("c", {}, sU, false, false, false);
        fo::FoSymId g = arena.add_sym("g", {sU}, sU, false, false, false);
        fo::FoSymId f = arena.add_sym("f", {sU, sU}, sU, false, false, false);
        arena.assign_kbo_precedences(fo::PrecOrder::InvFreq);
        arena.set_ordering(fo::TermOrdering::LPO);
        fo::FoTermId x = fo::make_var(sU, 0);
        fo::FoTermId ct = arena.mk_const(c);
        fo::FoTermId gx = arena.mk_app(g, std::array<fo::FoTermId, 1>{x});
        fo::FoTermId fxc = arena.mk_app(f, std::array<fo::FoTermId, 2>{x, ct});
        fo::FoTermId gf = arena.mk_app(g, std::array<fo::FoTermId, 1>{fxc});
        fo::FoTermId fg = arena.mk_app(f, std::array<fo::FoTermId, 2>{gx, ct});
        CHECK(fo::lpo_compare(arena, gx, x) == fo::KboOrd::GT);
        CHECK(fo::lpo_compare(arena, x, gx) == fo::KboOrd::LT);
        CHECK(fo::lpo_compare(arena, gx, gx) == fo::KboOrd::EQ);
        CHECK(fo::kbo_compare(arena, fxc, gx) == fo::KboOrd::GT);
        CHECK(fo::lpo_compare(arena, fg, gf) == fo::KboOrd::INCOMP ||
              fo::lpo_compare(arena, fg, gf) != fo::lpo_compare(arena, gf, fg));

        // ClauseFV necessary-condition filter check
        fo::FoSymId P = arena.add_sym("P", {sU}, fo::kBoolSortId, true, false, false);
        fo::FoSymId Q = arena.add_sym("Q", {sU}, fo::kBoolSortId, true, false, false);
        fo::FoTermId px = arena.mk_app(P, std::array<fo::FoTermId, 1>{x});
        fo::FoTermId pc = arena.mk_app(P, std::array<fo::FoTermId, 1>{ct});
        fo::FoTermId qc = arena.mk_app(Q, std::array<fo::FoTermId, 1>{ct});
        auto fv_pat = fo::compute_clause_fv(arena, {fo::FoLit{true, false, px, fo::kNullTerm}});
        auto fv_tgt = fo::compute_clause_fv(
            arena, {fo::FoLit{true, false, pc, fo::kNullTerm}, fo::FoLit{true, false, qc, fo::kNullTerm}});
        auto fv_miss = fo::compute_clause_fv(arena, {fo::FoLit{true, false, qc, fo::kNullTerm}});
        CHECK(fo::fv_subsumes_possible(fv_pat, fv_tgt));
        CHECK(!fo::fv_subsumes_possible(fv_pat, fv_miss));
    }

    // 2. UR-Resolution on 4-literal Horn chain
    const std::string ur_smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun P1 (U) Bool)
        (declare-fun P2 (U U) Bool)
        (declare-fun P3 (U U) Bool)
        (declare-fun Goal (U U) Bool)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (assert (P1 a))
        (assert (P2 a b))
        (assert (P3 b c))
        (assert (forall ((x U) (y U) (z U)) (=> (and (P1 x) (P2 x y) (P3 y z)) (Goal x z))))
        (assert (not (Goal a c)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ur_smt)) == "unsat");

    // 3. Lightweight Ground Congruence Closure refutation
    const std::string cc_smt = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun f (U U) U)
        (declare-fun P (U) Bool)
        (declare-const a U)
        (declare-const b U)
        (declare-const c U)
        (declare-const d U)
        (declare-const e U)
        (assert (= a b))
        (assert (= b c))
        (assert (= (f a d) e))
        (assert (P (f c d)))
        (assert (not (P e)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(cc_smt)) == "unsat");

    // 4. Pure predicate elimination soundness (SAT stays unknown, UNSAT with pure noise stays unsat)
    const std::string pure_sat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun PureP (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-const a U)
        (assert (forall ((x U)) (or (PureP x) (Q x))))
        (assert (not (Q a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(pure_sat)) == "unknown");

    const std::string pure_unsat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun PureP (U) Bool)
        (declare-fun R (U) Bool)
        (declare-const a U)
        (assert (forall ((x U)) (or (PureP x) (R x))))
        (assert (forall ((x U)) (R x)))
        (assert (not (R a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(pure_unsat)) == "unsat");

    std::cout << "[PASS] test_fo_ur_res_fv_lpo_ground_cc_and_pure_pred\n";
    ++g_passed;
}

static void test_fo_miniscoping_and_global_subsumption() {
    // 1. Miniscoping: push quantifiers inward & drop vacuous variables
    const std::string mini_unsat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U U) Bool)
        (declare-const a U)
        (assert (forall ((x U) (y U) (unused U)) (and (P x) (exists ((z U)) (Q y z)))))
        (assert (not (P a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(mini_unsat)) == "unsat");

    // 2. Ground Global Subsumption: ground SAT entails C, pruning `¬C` from non-ground `∀x. ¬C \/ P(x)`
    const std::string gs_unsat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun A () Bool)
        (declare-fun B () Bool)
        (declare-fun C () Bool)
        (declare-const a U)
        (assert (or A B))
        (assert (or (not A) B))
        (assert (or (not B) C))
        (assert (forall ((x U)) (or (not C) (P x))))
        (assert (not (P a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(gs_unsat)) == "unsat");

    // 3. Soundness: AVATAR split branch whose ground literal is refuted by global SAT must backtrack, not false-unsat!
    const std::string gs_sat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 400)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-fun G () Bool)
        (declare-const a U)
        (assert (not G))
        (assert (or (and G (forall ((x U)) (P x))) (forall ((y U)) (Q y))))
        (assert (not (P a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(gs_sat)) == "unknown");

    std::cout << "[PASS] test_fo_miniscoping_and_global_subsumption\n";
    ++g_passed;
}

static void test_fo_avatar_modulo_helix_theories() {
    // 1. UFLIA: Superposition/Resolution derives ground `(< (+ a 5) 10)` which conflicts with `(>= a 5)` in Helix LIA!
    const std::string uflia_unsat = R"(
        (set-logic UFLIA)
        (set-option :fo-sup-mode "only")
        (declare-fun P (Int) Bool)
        (declare-fun Q (Int) Bool)
        (declare-const a Int)
        (assert (forall ((x Int)) (=> (P x) (< x 10))))
        (assert (forall ((x Int)) (=> (Q x) (P (+ x 5)))))
        (assert (Q a))
        (assert (>= a 5))
        (check-sat)
    )";
    CHECK(trim(run_smt2(uflia_unsat)) == "unsat");

    // 2. UFLIA AVATAR branching + Helix theory backtracking:
    //    Branch 1 `(< a 0)` refuted by `(> a 10)` in Helix -> backtracks to `(P a)` -> `R(a)` vs `¬R(a)`!
    const std::string uflia_branch = R"(
        (set-logic UFLIA)
        (set-option :fo-sup-mode "only")
        (declare-fun P (Int) Bool)
        (declare-fun R (Int) Bool)
        (declare-const a Int)
        (assert (or (< a 0) (P a)))
        (assert (> a 10))
        (assert (forall ((x Int)) (=> (P x) (R x))))
        (assert (not (R a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(uflia_branch)) == "unsat");

    // 3. Theory-predicate protection: `<` only occurs positively (`(< a 0)` and `(< 0 a)`),
    //    so Pure Predicate Elim / BCE MUST NOT delete it; `(= 0 1)` MUST NOT be collapsed!
    const std::string uflia_pure_lt = R"(
        (set-logic UFLIA)
        (set-option :fo-sup-mode "only")
        (declare-const a Int)
        (declare-fun Dummy (Int) Bool)
        (assert (forall ((x Int)) (Dummy x)))
        (assert (< a 0))
        (assert (< 0 a))
        (check-sat)
    )";
    CHECK(trim(run_smt2(uflia_pure_lt)) == "unsat");

    const std::string uflia_zero_eq_one = R"(
        (set-logic UFLIA)
        (set-option :fo-sup-mode "only")
        (declare-fun Dummy (Int) Bool)
        (assert (forall ((x Int)) (Dummy x)))
        (assert (= 0 1))
        (check-sat)
    )";
    CHECK(trim(run_smt2(uflia_zero_eq_one)) == "unsat");

    // 4. UFLIA commutative `+` canonicalization (`(+ x 1)` vs `(+ 1 x)`) & total-order normalization:
    const std::string uflia_comm_ord = R"(
        (set-logic UFLIA)
        (set-option :fo-sup-mode "only")
        (declare-fun f (Int) Int)
        (declare-const a Int)
        (declare-const b Int)
        (assert (forall ((x Int)) (=> (<= b x) (= (f (+ 1 x)) x))))
        (assert (not (> b a)))
        (assert (not (= (f (+ a 1)) a)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(uflia_comm_ord)) == "unsat");

    // 5. UFDTLIA: Datatype with Int fields + selector law + LIA refutation!
    const std::string ufdtlia_unsat = R"(
        (set-logic UFDTLIA)
        (set-option :fo-sup-mode "only")
        (declare-datatype Pair ((mk (fst Int) (snd Int))))
        (declare-fun Good (Pair) Bool)
        (declare-const a Int)
        (assert (forall ((p Pair)) (=> (Good p) (> (fst p) (snd p)))))
        (assert (Good (mk (+ a 1) (+ a 2))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ufdtlia_unsat)) == "unsat");

    // 6. AUFLIA: Array select/store + UF predicate + LIA!
    const std::string auflia_unsat = R"(
        (set-logic AUFLIA)
        (set-option :fo-sup-mode "only")
        (declare-fun P (Int) Bool)
        (declare-const arr (Array Int Int))
        (declare-const i Int)
        (declare-const a Int)
        (declare-const b Int)
        (assert (forall ((x Int)) (=> (P x) (< x 0))))
        (assert (= (select (store arr i (+ a 1)) i) b))
        (assert (P b))
        (assert (>= a 0))
        (check-sat)
    )";
    CHECK(trim(run_smt2(auflia_unsat)) == "unsat");

    // 7. UFBV: BitVec8 + FO quantifier!
    const std::string ufbv_unsat = R"(
        (set-logic UFBV)
        (set-option :fo-sup-mode "only")
        (declare-fun P ((_ BitVec 8)) Bool)
        (declare-const a (_ BitVec 8))
        (assert (forall ((x (_ BitVec 8))) (=> (P x) (bvult x #x05))))
        (assert (P (bvadd a #x01)))
        (assert (bvugt a #x10))
        (assert (bvult a #xf0))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ufbv_unsat)) == "unsat");

    // 8. SAT soundness for UFLIA, UFDTLIA, UFBV (MUST NEVER return unsat!):
    const std::string uflia_sat = R"(
        (set-logic UFLIA)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 400)
        (declare-fun P (Int) Bool)
        (declare-const a Int)
        (assert (forall ((x Int)) (=> (P x) (< x 10))))
        (assert (P a))
        (assert (>= a 5))
        (check-sat)
    )";
    CHECK(trim(run_smt2(uflia_sat)) == "unknown");

    const std::string ufdtlia_sat = R"(
        (set-logic UFDTLIA)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 400)
        (declare-datatype Pair ((mk (fst Int) (snd Int))))
        (declare-fun Good (Pair) Bool)
        (declare-const a Int)
        (assert (forall ((p Pair)) (=> (Good p) (> (fst p) (snd p)))))
        (assert (Good (mk (+ a 2) (+ a 1))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ufdtlia_sat)) == "unknown");

    const std::string ufbv_sat = R"(
        (set-logic UFBV)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 400)
        (declare-fun P ((_ BitVec 8)) Bool)
        (declare-const a (_ BitVec 8))
        (assert (forall ((x (_ BitVec 8))) (=> (P x) (bvult x #x05))))
        (assert (P a))
        (assert (bvult a #x05))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ufbv_sat)) == "unknown");

    std::cout << "[PASS] test_fo_avatar_modulo_helix_theories\n";
    ++g_passed;
}

static void test_fo_bce_and_acyclic_def_elimination() {
    // 1. Chained Acyclic Predicate Definition Elimination (`P <=> Q`, `Q <=> R(f(x))`)
    const std::string pred_def_unsat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-fun R (U) Bool)
        (declare-const a U)
        (assert (forall ((x U)) (= (P x) (Q x))))
        (assert (forall ((x U)) (= (Q x) (R (f x)))))
        (assert (P a))
        (assert (not (R (f a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(pred_def_unsat)) == "unsat");

    // 2. Chained Acyclic Function Definition Elimination (`g(x) = h(x, x)`, `f(x) = g(x)`)
    const std::string fn_def_unsat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun h (U U) U)
        (declare-fun g (U) U)
        (declare-fun f (U) U)
        (declare-const a U)
        (assert (forall ((x U)) (= (g x) (h x x))))
        (assert (forall ((x U)) (= (f x) (g x))))
        (assert (not (= (f a) (h a a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(fn_def_unsat)) == "unsat");

    // 3. BCE Equality-Soundness Regression:
    //    `P(a) ∨ Q`, `¬P(b)`, `a = b`, `¬Q` IS UNSAT!
    //    Naive FO-BCE without flattening would falsely drop `P(a) ∨ Q` because `P(a)` doesn't
    //    syntactically unify with `P(b)`. Our equality-sound flat BCE MUST keep it and prove UNSAT!
    const std::string bce_eq_sound = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q () Bool)
        (declare-fun Dummy (U) Bool)
        (declare-const a U)
        (declare-const b U)
        (assert (forall ((x U)) (Dummy x)))
        (assert (or (P a) Q))
        (assert (not (P b)))
        (assert (= a b))
        (assert (not Q))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bce_eq_sound)) == "unsat");

    // 4. BCE on blocked clauses: SAT stays unknown, UNSAT with extra blocked clauses stays unsat.
    const std::string bce_sat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 400)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-const a U)
        (assert (forall ((x U)) (or (P x) (Q x))))
        (assert (or (not (P a)) (not (Q a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bce_sat)) == "unknown");

    // 5. Direct top-level `ite` lifting on equalities (zero `@fo_sk` indirection!)
    const std::string ite_lift = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-fun g (U) U)
        (declare-fun h (U) U)
        (declare-const a U)
        (declare-const c U)
        (assert (forall ((x U)) (= (ite (= (f x) (f c)) (g c) (g x)) (h x))))
        (assert (not (= (f a) (f c))))
        (assert (not (= (g a) (h a))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ite_lift)) == "unsat");

    std::cout << "[PASS] test_fo_bce_and_acyclic_def_elimination\n";
    ++g_passed;
}

static void test_fo_curried_app_and_extensionality() {
    // 1. Direct `FoTermArena::detect_curried_apps()` check
    {
        fo::FoTermArena arena;
        fo::FoSortId sU = arena.add_sort("U");
        fo::FoSymId app = arena.add_sym("app", {sU, sU}, sU, false);
        fo::FoSymId c = arena.add_sym("c", {}, sU, false);
        fo::FoSymId g = arena.add_sym("g", {sU, sU}, sU, false);
        fo::FoTermId tc = arena.mk_const(c);
        fo::FoTermId cur = tc;
        for (int i = 0; i < 6; ++i) {
            cur = arena.mk_app(app, std::array<fo::FoTermId, 2>{cur, tc});
        }
        (void)arena.mk_app(g, std::array<fo::FoTermId, 2>{tc, tc});
        arena.detect_curried_apps();
        CHECK(arena.sym_info(app).is_curried_app);
        CHECK(!arena.sym_info(g).is_curried_app);
    }

    // 2. Functional Extensionality with curried `app(f, x)` + Extensionality Resolution!
    const std::string ext_unsat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (declare-sort U 0)
        (declare-fun app (U U) U)
        (declare-const f U)
        (declare-const g U)
        (declare-const comp U)
        (declare-const id U)
        (assert (forall ((h1 U) (h2 U))
            (=> (forall ((x U)) (= (app h1 x) (app h2 x))) (= h1 h2))))
        (assert (forall ((x U)) (= (app id x) x)))
        (assert (forall ((h1 U) (h2 U) (x U))
            (= (app (app (app comp h1) h2) x) (app h1 (app h2 x)))))
        (assert (not (= (app (app comp id) f) f)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ext_unsat)) == "unsat");

    // 3. Extensionality SAT soundness (MUST NOT return unsat when `f != g` is satisfiable!)
    const std::string ext_sat = R"(
        (set-logic UF)
        (set-option :fo-sup-mode "only")
        (set-option :timeout 400)
        (declare-sort U 0)
        (declare-fun app (U U) U)
        (declare-const f U)
        (declare-const g U)
        (declare-const a U)
        (declare-const b U)
        (assert (forall ((h1 U) (h2 U))
            (=> (forall ((x U)) (= (app h1 x) (app h2 x))) (= h1 h2))))
        (assert (not (= f g)))
        (assert (= (app f a) b))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ext_sat)) == "unknown");

    std::cout << "[PASS] test_fo_curried_app_and_extensionality\n";
    ++g_passed;
}

static void test_fo_unsat_core_indices() {
    auto solve_and_verify_core = [](const std::string& decls_and_asserts,
                                    const std::vector<uint32_t>& expected_excluded) {
        helix_test::SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-assertions", true);
        HelixSolver hs(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(hs, opts, out);
        parser.parse_string(decls_and_asserts);

        auto asserts = hs.get_assertions();
        TimeoutHandler to;
        to.set_timeout_ms(2000);
        fo::FoSolver fo;
        LBool r = fo.solve(hs.theory(), asserts, /*enable_sine=*/false, &to);
        CHECK(r == LBool::UNSAT);

        const auto& core = fo.used_assertion_indices();
        CHECK(!core.empty());
        // Sorted, strictly increasing, valid bounds
        for (size_t i = 0; i < core.size(); ++i) {
            CHECK(core[i] < asserts.size());
            if (i > 0) CHECK(core[i - 1] < core[i]);
        }
        for (uint32_t ex : expected_excluded) {
            CHECK(std::find(core.begin(), core.end(), ex) == core.end());
        }

        // Independently verify the core subset IS genuinely UNSAT!
        std::vector<Term*> subset;
        subset.reserve(core.size());
        for (uint32_t idx : core) subset.push_back(asserts[idx]);
        fo::FoSolver verify_fo;
        TimeoutHandler to2;
        to2.set_timeout_ms(2000);
        CHECK(verify_fo.solve(hs.theory(), subset, /*enable_sine=*/false, &to2) == LBool::UNSAT);
    };

    // 1. Resolution / Superposition core (asserts 0, 2, 5 are irrelevant noise!)
    solve_and_verify_core(R"(
        (set-logic UF)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-fun Noise (U) Bool)
        (declare-const a U)
        (declare-const b U)
        (assert (Noise a))                                      ; 0: noise
        (assert (forall ((x U)) (=> (P x) (Q x))))              ; 1: needed
        (assert (forall ((x U)) (=> (Noise x) (Noise b))))      ; 2: noise
        (assert (P a))                                          ; 3: needed
        (assert (not (Q a)))                                    ; 4: needed
        (assert (Noise b))                                      ; 5: noise
    )", {0u, 2u, 5u});

    // 2. AVATAR splitting + backtracking core (asserts 0 and 5 are irrelevant disjunctive noise!)
    solve_and_verify_core(R"(
        (set-logic UF)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-fun R (U) Bool)
        (declare-fun S (U) Bool)
        (declare-fun N1 (U) Bool)
        (declare-fun N2 (U) Bool)
        (declare-const a U)
        (declare-const b U)
        (assert (or (forall ((x U)) (N1 x)) (forall ((y U)) (N2 y)))) ; 0: noise split
        (assert (or (forall ((x U)) (P x)) (forall ((y U)) (Q y))))   ; 1: needed
        (assert (forall ((x U)) (=> (P x) (R x))))                    ; 2: needed
        (assert (forall ((y U)) (=> (Q y) (S y))))                    ; 3: needed
        (assert (not (R a)))                                          ; 4: needed
        (assert (or (N1 a) (N2 b)))                                   ; 5: noise split
        (assert (not (S b)))                                          ; 6: needed
    )", {0u, 5u});

    // 3. Proof-Producing GroundCC core (asserts 0 and 4 are irrelevant equalities!)
    solve_and_verify_core(R"(
        (set-logic UF)
        (declare-sort U 0)
        (declare-fun f (U U) U)
        (declare-fun P (U) Bool)
        (declare-const a U) (declare-const b U) (declare-const c U)
        (declare-const d U) (declare-const e U) (declare-const u U) (declare-const v U)
        (assert (= u v))                 ; 0: noise
        (assert (= a b))                 ; 1: needed
        (assert (= b c))                 ; 2: needed
        (assert (= (f a d) e))           ; 3: needed
        (assert (= (f u d) (f v d)))     ; 4: noise
        (assert (P (f c d)))             ; 5: needed
        (assert (not (P e)))             ; 6: needed
    )", {0u, 4u});

    // 4. Clausifier acyclic predicate/function def elim core (asserts 0 and 4 are noise!)
    solve_and_verify_core(R"(
        (set-logic UF)
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-fun g (U) U)
        (declare-fun P (U) Bool)
        (declare-fun Q (U) Bool)
        (declare-fun Noise (U) Bool)
        (declare-const a U)
        (assert (Noise a))                                    ; 0: noise
        (assert (forall ((x U)) (= (f x) (g x))))             ; 1: needed fn def
        (assert (forall ((x U)) (= (P x) (Q (f x)))))         ; 2: needed pred def
        (assert (P a))                                        ; 3: needed
        (assert (forall ((x U)) (=> (Noise x) (Noise (g x))))) ; 4: noise
        (assert (not (Q (g a))))                              ; 5: needed
    )", {0u, 4u});

    // 5. Ground GlobalSubsumption core (propositional ground chain + noise!)
    solve_and_verify_core(R"(
        (set-logic UF)
        (declare-sort U 0)
        (declare-fun P (U) Bool)
        (declare-fun A () Bool) (declare-fun B () Bool) (declare-fun C () Bool)
        (declare-fun N1 () Bool) (declare-fun N2 () Bool)
        (declare-const a U)
        (assert (or N1 N2))                                   ; 0: noise
        (assert (or A B))                                     ; 1: needed
        (assert (or (not A) B))                               ; 2: needed
        (assert (or (not B) C))                               ; 3: needed
        (assert (forall ((x U)) (or (not C) (P x))))          ; 4: needed
        (assert (or (not N1) N2))                             ; 5: noise
        (assert (not (P a)))                                  ; 6: needed
    )", {0u, 5u});

    // 6. AVATAR-modulo-Helix (UFLIA) core (asserts 0 and 4 are irrelevant LIA noise!)
    solve_and_verify_core(R"(
        (set-logic UFLIA)
        (declare-fun P (Int) Bool)
        (declare-fun Q (Int) Bool)
        (declare-const a Int)
        (declare-const z Int)
        (assert (> z 100))                                    ; 0: noise
        (assert (forall ((x Int)) (=> (P x) (< x 10))))       ; 1: needed
        (assert (forall ((x Int)) (=> (Q x) (P (+ x 5)))))    ; 2: needed
        (assert (Q a))                                        ; 3: needed
        (assert (< z 200))                                    ; 4: noise
        (assert (>= a 5))                                     ; 5: needed
    )", {0u, 4u});

    // 7. Calling `solve()` on a SAT formula clears `used_assertion_indices()`!
    {
        helix_test::SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-assertions", true);
        HelixSolver hs(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(hs, opts, out);
        parser.parse_string(R"(
            (set-logic UF)
            (declare-sort U 0)
            (declare-fun P (U) Bool)
            (declare-const a U)
            (assert (P a))
            (assert (not (P a)))
        )");
        fo::FoSolver fo;
        CHECK(fo.solve(hs.theory(), hs.get_assertions(), false, nullptr) == LBool::UNSAT);
        CHECK(fo.used_assertion_indices().size() == 2);

        HelixSolver hs_sat(opts);
        SMTLIB2Parser parser2(hs_sat, opts, out);
        parser2.parse_string(R"(
            (set-logic UF)
            (declare-sort U 0)
            (declare-fun P (U) Bool)
            (declare-const a U)
            (assert (P a))
        )");
        TimeoutHandler to;
        to.set_timeout_ms(200);
        CHECK(fo.solve(hs_sat.theory(), hs_sat.get_assertions(), false, &to) == LBool::UNKNOWN);
        CHECK(fo.used_assertion_indices().empty());
    }

    std::cout << "[PASS] test_fo_unsat_core_indices\n";
    ++g_passed;
}

static void test_fo_conjecture_otter_strategy_slice() {
    helix_test::SilentLogger log;
    OptionMap opts(log, false);
    opts.set(":print-success", false);
    opts.set(":produce-assertions", true);
    HelixSolver hs(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(hs, opts, out);
    parser.parse_string(R"(
        (set-logic UF)
        (declare-sort G 0)
        (declare-fun mul (G G) G)
        (declare-fun noise (G) G)
        (declare-const e G)
        (declare-const a G)
        (declare-const b G)
        (assert (forall ((x G)) (= (noise (noise x)) (noise x))))
        (assert (forall ((x G)) (= (mul e x) x)))
        (assert (forall ((x G)) (= (mul x e) x)))
        (assert (forall ((x G) (y G) (z G)) (= (mul (mul x y) z) (mul x (mul y z)))))
        (assert (forall ((x G)) (= (mul x x) e)))
        (assert (not (= (mul a b) (mul b a))))
    )");
    fo::FoConfig cfg;
    cfg.goal_symbol_boost = true;
    cfg.otter_passive_units = true;
    cfg.smart_selection = true;
    fo::FoSolver fo(cfg);
    TimeoutHandler to;
    to.set_timeout_ms(2000);
    CHECK(fo.solve(hs.theory(), hs.get_assertions(), false, &to) == LBool::UNSAT);
    // Noise assertion (index 0) should not be needed!
    const auto& core = fo.used_assertion_indices();
    CHECK(std::find(core.begin(), core.end(), 0u) == core.end());

    // SAT soundness under Otter + Conjecture-Relative Weight
    HelixSolver hs_sat(opts);
    SMTLIB2Parser parser2(hs_sat, opts, out);
    parser2.parse_string(R"(
        (set-logic UF)
        (declare-sort U 0)
        (declare-fun f (U) U)
        (declare-fun P (U) Bool)
        (declare-const a U)
        (assert (forall ((x U)) (= (f (f x)) x)))
        (assert (P a))
        (assert (not (P (f a))))
    )");
    TimeoutHandler to2;
    to2.set_timeout_ms(300);
    CHECK(fo.solve(hs_sat.theory(), hs_sat.get_assertions(), false, &to2) == LBool::UNKNOWN);

    std::cout << "[PASS] test_fo_conjecture_otter_strategy_slice\n";
    ++g_passed;
}

int run_fo_tests() {
    g_passed = 0;
    test_fo_kbo_and_unification();
    test_fo_involutive_group_is_abelian();
    test_fo_group_left_right_identity_and_inverse();
    test_fo_avatar_splitting_and_backtracking();
    test_fo_sine_needle_in_haystack();
    test_fo_match_swap_and_predicate_factoring();
    test_fo_der_cnf_dist_and_isabelle_encoding();
    test_fo_ufdt_match_and_bool_arg_uf();
    test_fo_avatar_freeze_thaw_and_bwd_unit_res();
    test_fo_avatar_twin_bool_dt_and_smart_selection();
    test_fo_ur_res_fv_lpo_ground_cc_and_pure_pred();
    test_fo_miniscoping_and_global_subsumption();
    test_fo_avatar_modulo_helix_theories();
    test_fo_bce_and_acyclic_def_elimination();
    test_fo_curried_app_and_extensionality();
    test_fo_unsat_core_indices();
    test_fo_conjecture_otter_strategy_slice();
    test_fo_sat_formulas_never_unsat();
    std::cout << "All " << g_passed << " fo unit tests passed!\n";
    return 0;
}
