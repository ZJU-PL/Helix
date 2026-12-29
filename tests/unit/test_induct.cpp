#include "test_helpers.hpp"

#include "induct/induct_analyze.hpp"
#include "induct/induct_solver.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "tptp/tptp_parser.hpp"
#include "option/option_map.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

using namespace helix;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_induct_nat_add_zero_right() {
    // Pattern 1: define-fun-rec + Skolemized ground negated goal
    const std::string skolem_smt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (define-fun-rec add ((x Nat) (y Nat)) Nat
            (match x ((zero y) ((succ x1) (succ (add x1 y))))))
        (declare-const n Nat)
        (assert (not (= (add n zero) n)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(skolem_smt)) == "unsat");

    // Pattern 2: explicit `(not (forall ...))` negated conjecture
    const std::string explicit_smt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (define-fun-rec add ((x Nat) (y Nat)) Nat
            (match x ((zero y) ((succ x1) (succ (add x1 y))))))
        (assert (not (forall ((x Nat)) (= (add x zero) x))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(explicit_smt)) == "unsat");

    std::cout << "[PASS] test_induct_nat_add_zero_right\n";
    ++g_passed;
}

static void test_induct_list_append_assoc() {
    const std::string smt = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (head Int) (tail List))))
        (define-fun-rec app ((xs List) (ys List)) List
            (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
        (declare-const xs List)
        (declare-const ys List)
        (declare-const zs List)
        (assert (not (= (app (app xs ys) zs) (app xs (app ys zs)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_induct_list_append_assoc\n";
    ++g_passed;
}

static void test_induct_list_rev_acc_generalization() {
    // Accumulator theorem: REQUIRES generalizing `ys` in IH (`squashSkolems`)!
    const std::string smt = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (head Int) (tail List))))
        (define-fun-rec app ((xs List) (ys List)) List
            (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
        (define-fun-rec rev ((xs List)) List
            (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
        (define-fun-rec rev_acc ((xs List) (acc List)) List
            (match xs ((nil acc) ((cons h t) (rev_acc t (cons h acc))))))
        ; Assume append associativity as background lemma
        (assert (forall ((a List) (b List) (c List))
            (= (app (app a b) c) (app a (app b c)))))
        (declare-const xs List)
        (declare-const ys List)
        (assert (not (= (rev_acc xs ys) (app (rev xs) ys))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_induct_list_rev_acc_generalization\n";
    ++g_passed;
}

static void test_induct_quant_axioms_len_nonneg() {
    // Pure quantified axioms + ground base-case axiom (no define-fun-rec)
    const std::string smt = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (head Int) (tail List))))
        (declare-fun len (List) Int)
        (assert (= (len nil) 0))
        (assert (forall ((h Int) (t List)) (= (len (cons h t)) (+ 1 (len t)))))
        (declare-const l List)
        (assert (not (>= (len l) 0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(smt)) == "unsat");

    std::cout << "[PASS] test_induct_quant_axioms_len_nonneg\n";
    ++g_passed;
}

static void test_induct_int_upward_and_downward() {
    // Upward integer induction from 0: sum(0)=0, sum(k+1)=sum(k)+k+1 => sum(n) >= 0 for n >= 0
    const std::string up_smt = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun sum (Int) Int)
        (assert (= (sum 0) 0))
        (assert (forall ((k Int)) (=> (>= k 0) (= (sum (+ k 1)) (+ (sum k) (+ k 1))))))
        (declare-const n Int)
        (assert (>= n 0))
        (assert (not (>= (sum n) 0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(up_smt)) == "unsat");

    // Upward integer induction from lower bound 1: f(1)=2, f(k+1)=f(k)+3 => f(n) >= 2 for n >= 1
    const std::string up1_smt = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun f (Int) Int)
        (assert (= (f 1) 2))
        (assert (forall ((k Int)) (=> (>= k 1) (= (f (+ k 1)) (+ (f k) 3)))))
        (declare-const n Int)
        (assert (>= n 1))
        (assert (not (>= (f n) 2)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(up1_smt)) == "unsat");

    // Downward integer induction from 0: g(0)=0, g(k-1)=g(k)-1 => g(n) <= 0 for n <= 0
    const std::string down_smt = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun g (Int) Int)
        (assert (= (g 0) 0))
        (assert (forall ((k Int)) (=> (<= k 0) (= (g (- k 1)) (- (g k) 1)))))
        (declare-const n Int)
        (assert (<= n 0))
        (assert (not (<= (g n) 0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(down_smt)) == "unsat");

    std::cout << "[PASS] test_induct_int_upward_and_downward\n";
    ++g_passed;
}

static void test_induct_false_conjectures_soundness() {
    // False ADT conjecture: add(n, succ(zero)) = n is FALSE (counterexample: n = zero)
    const std::string false_adt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (define-fun-rec add ((x Nat) (y Nat)) Nat
            (match x ((zero y) ((succ x1) (succ (add x1 y))))))
        (declare-const n Nat)
        (assert (not (= (add n (succ zero)) n)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_adt)) == "unknown");

    // False Int conjecture: sum(n) = 0 for n >= 0 is FALSE (counterexample: n = 1)
    const std::string false_int = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun sum (Int) Int)
        (assert (= (sum 0) 0))
        (assert (forall ((k Int)) (=> (>= k 0) (= (sum (+ k 1)) (+ (sum k) (+ k 1))))))
        (declare-const n Int)
        (assert (>= n 0))
        (assert (not (= (sum n) 0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_int)) == "unknown");

    std::cout << "[PASS] test_induct_false_conjectures_soundness\n";
    ++g_passed;
}

static void test_induct_simultaneous_case_split_and_curried_forall() {
    // 3-way simultaneous Nat equality predicate requiring DT constructor case-split + synchronous IH:
    const std::string eq3_smt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (declare-fun eq3 (Nat Nat Nat) Bool)
        (assert (= (eq3 zero zero zero) true))
        (assert (forall ((y Nat) (z Nat)) (= (eq3 zero (succ y) z) false)))
        (assert (forall ((y Nat) (z Nat)) (= (eq3 zero y (succ z)) false)))
        (assert (forall ((x Nat) (z Nat)) (= (eq3 (succ x) zero z) false)))
        (assert (forall ((x Nat) (y Nat)) (= (eq3 (succ x) y zero) false)))
        (assert (forall ((x Nat) (y Nat) (z Nat)) (= (eq3 (succ x) (succ y) (succ z)) (eq3 x y z))))
        (assert (not (forall ((a Nat) (b Nat) (c Nat)) (= (eq3 a b c) (and (= a b) (= b c))))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(eq3_smt)) == "unsat");

    // Curried nested `forall` axioms (common in TIP / Isabelle exports):
    const std::string curried_smt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-sort Elem 0)
        (declare-datatype List ((nil) (cons (head Elem) (tail List))))
        (declare-fun app (List List) List)
        (assert (forall ((y List)) (= (app nil y) y)))
        (assert (forall ((h Elem)) (forall ((t List)) (forall ((y List))
            (= (app (cons h t) y) (cons h (app t y)))))))
        (declare-const xs List)
        (assert (not (= (app xs nil) xs)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(curried_smt)) == "unsat");

    std::cout << "[PASS] test_induct_simultaneous_case_split_and_curried_forall\n";
    ++g_passed;
}

static void test_induct_ite_rec_symbolic_and_strong_int() {
    // `define-fun-rec` using `(ite (= xs nil) ...)` without `match`:
    const std::string ite_rec = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (head Int) (tail List))))
        (define-fun-rec len ((xs List)) Int
            (ite (= xs nil) 0 (+ 1 (len (tail xs)))))
        (declare-const l List)
        (assert (not (>= (len l) 0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ite_rec)) == "unsat");

    // Symbolic lower bound `n >= m` with disjunctive guard `(or (< n m) ...)`:
    const std::string sym_bound = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun f (Int) Int)
        (declare-const m Int)
        (assert (= (f m) m))
        (assert (forall ((k Int)) (=> (>= k m) (= (f (+ k 1)) (+ (f k) 1)))))
        (assert (not (forall ((n Int)) (or (< n m) (>= (f n) m)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sym_bound)) == "unsat");

    // Strong (2-step) integer induction: fib(0)=1, fib(1)=1, fib(k+2)=fib(k+1)+fib(k) => fib(n) >= 1:
    const std::string strong_fib = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun fib (Int) Int)
        (assert (= (fib 0) 1))
        (assert (= (fib 1) 1))
        (assert (forall ((k Int)) (=> (>= k 0) (= (fib (+ k 2)) (+ (fib (+ k 1)) (fib k))))))
        (declare-const n Int)
        (assert (>= n 0))
        (assert (not (>= (fib n) 1)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(strong_fib)) == "unsat");

    std::cout << "[PASS] test_induct_ite_rec_symbolic_and_strong_int\n";
    ++g_passed;
}

static void test_induct_lemma_discovery_and_rev_rev() {
    // 1. `rev(rev(xs)) = xs` with pure quantified axioms (requires Reverse-IH + subterm generalization!)
    const std::string rev_rev = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((Nat 0) (List 0))
            (((S (p Nat)) (Z))
             ((cons (hd Nat) (tl List)) (nil))))
        (declare-fun rev (List) List)
        (declare-fun app (List List) List)
        (assert (= (rev nil) nil))
        (assert (forall ((h Nat) (t List) (y List)) (= (app (cons h t) y) (cons h (app t y)))))
        (assert (forall ((y List)) (= (app nil y) y)))
        (assert (forall ((h Nat) (t List)) (= (rev (cons h t)) (app (rev t) (cons h nil)))))
        (assert (not (forall ((xs List)) (= (rev (rev xs)) xs))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rev_rev)) == "unsat");

    // 2. Peano multiplication commutativity (requires sound multi-lemma discovery: add_0, add_S, add_comm, mul_0, mul_S)
    const std::string mul_comm = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((Nat 0)) (((S (p Nat)) (Z))))
        (declare-fun add (Nat Nat) Nat)
        (declare-fun mul (Nat Nat) Nat)
        (assert (forall ((y Nat)) (= (add Z y) y)))
        (assert (forall ((x Nat) (y Nat)) (= (add (S x) y) (S (add x y)))))
        (assert (forall ((y Nat)) (= (mul Z y) Z)))
        (assert (forall ((x Nat) (y Nat)) (= (mul (S x) y) (add y (mul x y)))))
        (assert (not (forall ((x Nat) (y Nat)) (= (mul x y) (mul y x)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(mul_comm)) == "unsat");

    // 3. `x <= x + y` (requires sound binary predicate & add helper lemma discovery)
    const std::string leq_add = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((Nat 0)) (((S (p Nat)) (Z))))
        (declare-fun leq (Nat Nat) Bool)
        (declare-fun add (Nat Nat) Nat)
        (assert (forall ((x Nat)) (leq x x)))
        (assert (forall ((x Nat) (y Nat)) (=> (leq x y) (leq x (S y)))))
        (assert (forall ((y Nat)) (= (add Z y) y)))
        (assert (forall ((x Nat) (y Nat)) (= (add (S x) y) (S (add x y)))))
        (assert (not (forall ((x Nat) (y Nat)) (leq x (add x y)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(leq_add)) == "unsat");

    // 4. Polymorphic ADT with two instantiations + soundness on mutually recursive false conjecture
    const std::string poly_adt = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List (par (T) ((nil) (cons (head T) (tail (List T))))))
        (define-fun-rec lenI ((xs (List Int))) Int
            (match xs ((nil 0) ((cons h t) (+ 1 (lenI t))))))
        (define-fun-rec lenB ((xs (List Bool))) Int
            (match xs ((nil 0) ((cons h t) (+ 1 (lenB t))))))
        (assert (not (forall ((xs (List Int))) (>= (lenI xs) 0))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(poly_adt)) == "unsat");

    const std::string false_mut = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((Tree 0) (Forest 0))
            (((leaf) (node (val Forest)))
             ((fnil) (fcons (hd Tree) (tl Forest)))))
        (define-fun-rec fcopy ((f Forest)) Forest
            (match f ((fnil fnil) ((fcons h t) (fcons h (fcopy t))))))
        (assert (not (forall ((f Forest)) (= (fcopy f) fnil))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_mut)) == "unknown");

    std::cout << "[PASS] test_induct_lemma_discovery_and_rev_rev\n";
    ++g_passed;
}

static void test_induct_default_off() {
    DefaultLogger log;
    log.set_loglevel(LogProxy::LOGLEVEL_OFF);
    OptionMap opts(log, false);
    CHECK(opts.induct_mode() == SideEngineMode::OFF);
    CHECK(opts.fmb_mode() == SideEngineMode::OFF);
    CHECK(opts.fo_sup_mode() == SideEngineMode::OFF);
    CHECK(opts.fo_sine() == false);

    std::cout << "[PASS] test_induct_default_off\n";
    ++g_passed;
}

static void test_induct_mutual_adt_step2_int_and_eq_nil() {
    // 1. Quantified `(= xs nil)` inside `ite` axiom (no `define-fun-rec`)
    const std::string eq_nil_smt = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))
        (declare-fun len (Lst) Int)
        (assert (forall ((xs Lst)) (= (len xs) (ite (= xs nil) 0 (+ 1 (len (tl xs)))))))
        (assert (not (forall ((xs Lst)) (>= (len xs) 0))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(eq_nil_smt)) == "unsat");

    // 2. Mutual ADT structural induction (`Tree` <-> `Forest`)
    const std::string mutual_true = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatypes ((Tree 0) (Forest 0))
            (((leaf) (node (children Forest)))
             ((fnil) (fcons (thd Tree) (ttl Forest)))))
        (declare-fun tsize (Tree) Int)
        (declare-fun fsize (Forest) Int)
        (assert (= (tsize leaf) 1))
        (assert (forall ((f Forest)) (= (tsize (node f)) (+ 1 (fsize f)))))
        (assert (= (fsize fnil) 0))
        (assert (forall ((t Tree) (f Forest)) (= (fsize (fcons t f)) (+ (tsize t) (fsize f)))))
        (assert (not (forall ((t Tree)) (>= (tsize t) 1))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(mutual_true)) == "unsat");

    // Mutual ADT soundness check: false Tree property MUST NOT return unsat!
    const std::string mutual_false = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatypes ((Tree 0) (Forest 0))
            (((leaf) (node (children Forest)))
             ((fnil) (fcons (thd Tree) (ttl Forest)))))
        (declare-fun tsize (Tree) Int)
        (declare-fun fsize (Forest) Int)
        (assert (= (tsize leaf) 1))
        (assert (forall ((f Forest)) (= (tsize (node f)) (+ 1 (fsize f)))))
        (assert (= (fsize fnil) 0))
        (assert (forall ((t Tree) (f Forest)) (= (fsize (fcons t f)) (+ (tsize t) (fsize f)))))
        (assert (not (forall ((t Tree)) (<= (tsize t) 2))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(mutual_false)) == "unknown");

    // 3. Step-2 / Fibonacci integer induction (`P(0) /\ P(1)` + `P(k) /\ P(k+1) => P(k+2)`)
    const std::string fib_smt = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun fib (Int) Int)
        (assert (= (fib 0) 0))
        (assert (= (fib 1) 1))
        (assert (forall ((n Int)) (=> (>= n 2) (= (fib n) (+ (fib (- n 1)) (fib (- n 2)))))))
        (assert (not (forall ((n Int)) (=> (>= n 0) (>= (fib n) 0)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(fib_smt)) == "unsat");

    const std::string step2_smt = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun step2 (Int) Int)
        (assert (= (step2 0) 0))
        (assert (= (step2 1) 1))
        (assert (forall ((n Int)) (=> (>= n 2) (= (step2 n) (+ (step2 (- n 2)) 2)))))
        (assert (not (forall ((n Int)) (=> (>= n 0) (= (step2 n) n)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(step2_smt)) == "unsat");

    std::cout << "[PASS] test_induct_mutual_adt_step2_int_and_eq_nil\n";
    ++g_passed;
}

static void test_induct_simultaneous_pair_and_homomorphism() {
    // 1. Simultaneous two-variable ADT structural induction: antisymmetry of `leq` on Nat!
    const std::string sim_antisym = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((Nat 0)) (((S (p Nat)) (Z))))
        (declare-fun leq (Nat Nat) Bool)
        (assert (forall ((y Nat)) (leq Z y)))
        (assert (forall ((x Nat)) (not (leq (S x) Z))))
        (assert (forall ((x Nat) (y Nat)) (= (leq (S x) (S y)) (leq x y))))
        (assert (not (forall ((x Nat) (y Nat)) (=> (and (leq x y) (leq y x)) (= x y)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sim_antisym)) == "unsat");

    // 2. Simultaneous two-variable soundness: false binary relation MUST NOT return unsat!
    const std::string sim_false = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((Nat 0)) (((S (p Nat)) (Z))))
        (declare-fun leq (Nat Nat) Bool)
        (assert (forall ((y Nat)) (leq Z y)))
        (assert (forall ((x Nat)) (not (leq (S x) Z))))
        (assert (forall ((x Nat) (y Nat)) (= (leq (S x) (S y)) (leq x y))))
        (assert (not (forall ((x Nat) (y Nat)) (leq x y))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sim_false)) == "unknown");

    // 3. Unary-measure homomorphism lemma `len(app(x, y)) = len(x) + len(y)` discovered automatically!
    const std::string len_hom = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))
        (declare-fun app (Lst Lst) Lst)
        (declare-fun len (Lst) Int)
        (assert (forall ((ys Lst)) (= (app nil ys) ys)))
        (assert (forall ((h Int) (xs Lst) (ys Lst)) (= (app (cons h xs) ys) (cons h (app xs ys)))))
        (assert (= (len nil) 0))
        (assert (forall ((h Int) (xs Lst)) (= (len (cons h xs)) (+ 1 (len xs)))))
        (assert (not (forall ((xs Lst) (ys Lst) (zs Lst))
            (= (len (app (app xs ys) zs)) (+ (+ (len xs) (len ys)) (len zs))))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(len_hom)) == "unsat");

    std::cout << "[PASS] test_induct_simultaneous_pair_and_homomorphism\n";
    ++g_passed;
}

static void test_induct_functional_induction() {
    // 1. Unconditional `define-fun-rec` Int recursion (`ite (<= x 0) 0 (+ x (sum_r (- x 1)))`)
    const std::string sum_uncond = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec sum_r ((x Int)) Int
            (ite (<= x 0) 0 (+ x (sum_r (- x 1)))))
        (assert (not (forall ((x Int)) (>= (sum_r x) 0))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(sum_uncond)) == "unsat");

    // 2. Euclidean subtraction `define-fun-rec` (`ite (<= x y) x (rem_r (- x y) y)` — satisfiable axiom!)
    const std::string rem_rec = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec rem_r ((x Int) (y Int)) Int
            (ite (<= x y) x (rem_r (- x y) y)))
        (assert (not (forall ((x Int) (y Int)) (=> (>= y 1) (<= (rem_r x y) y)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rem_rec)) == "unsat");

    // 3. Quantified `ite (<= x y)` axiom (no `define-fun-rec`) + Skolemized goal (satisfiable axiom!)
    const std::string rem_quant = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun rem_q (Int Int) Int)
        (assert (forall ((x Int) (y Int))
            (= (rem_q x y) (ite (<= x y) x (rem_q (- x y) y)))))
        (declare-const a Int)
        (declare-const b Int)
        (assert (> b 0))
        (assert (not (<= (rem_q a b) b)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rem_quant)) == "unsat");

    // 4. Lexicographic pair decrease: Ackermann function `ack(m, n) > 0` for `m >= 0, n >= 0`
    const std::string ackermann = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec ack ((m Int) (n Int)) Int
            (ite (<= m 0) (+ n 1)
                 (ite (<= n 0) (ack (- m 1) 1)
                      (ack (- m 1) (ack m (- n 1))))))
        (assert (not (forall ((m Int) (n Int))
            (=> (and (>= m 0) (>= n 0)) (> (ack m n) 0)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(ackermann)) == "unsat");

    // 5. Multi-argument nested `match` definition (`le_nat` antisymmetry)
    const std::string multi_match = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (define-fun-rec le_nat ((x Nat) (y Nat)) Bool
            (match x ((zero true)
                      ((succ x1) (match y ((zero false)
                                           ((succ y1) (le_nat x1 y1))))))))
        (assert (not (forall ((x Nat) (y Nat))
            (=> (and (le_nat x y) (le_nat y x)) (= x y)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(multi_match)) == "unsat");

    // 6. CRITICAL SOUNDNESS CHECKS: genuinely SAT non-well-founded `ite (= x 0)` & unguarded `rem_r`
    // MUST NOT return unsat!
    const std::string bad_eq0 = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec bad ((x Int)) Int
            (ite (= x 0) 0 (+ 1 (bad (- x 1)))))
        (assert (not (forall ((x Int)) (>= x 0))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bad_eq0)) == "unknown");

    // Satisfiable model for `rem_r`: rem_r(x, y) = y + 1 whenever x > y and y <= 0;
    // falsifies BOTH `rem_r(x, y) <= y` (at x=1, y=0) AND `y >= 1` (at y=0)!
    const std::string bad_rem_unguarded = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec rem_r ((x Int) (y Int)) Int
            (ite (<= x y) x (rem_r (- x y) y)))
        (assert (not (forall ((x Int) (y Int)) (<= (rem_r x y) y))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bad_rem_unguarded)) == "unknown");

    const std::string bad_rem_y_ge_1 = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec rem_r ((x Int) (y Int)) Int
            (ite (<= x y) x (rem_r (- x y) y)))
        (assert (not (forall ((x Int) (y Int)) (>= y 1))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(bad_rem_y_ge_1)) == "unknown");

    const std::string false_sum = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (define-fun-rec sum_r ((x Int)) Int
            (ite (<= x 0) 0 (+ x (sum_r (- x 1)))))
        (assert (not (forall ((x Int)) (>= (sum_r x) 1))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_sum)) == "unknown");

    std::cout << "[PASS] test_induct_functional_induction\n";
    ++g_passed;
}

static void test_induct_quickcheck_evaluator() {
    DefaultLogger log;
    log.set_loglevel(LogProxy::LOGLEVEL_OFF);
    OptionMap opts(log, false);
    opts.set(":print-success", false);
    opts.set(":produce-assertions", true);
    HelixSolver solver(opts);
    std::ostringstream oss;
    SMTLIB2Parser parser(solver, opts, oss);

    const std::string setup = R"(
        (set-logic UFDTLIA)
        (declare-datatypes ((Nat 0) (List 0) (Tree 0))
            (((Z) (S (pred Nat)))
             ((nil) (cons (hd Int) (tl List)))
             ((leaf) (node (val Int) (left Tree) (right Tree)))))
        (define-fun-rec app ((xs List) (ys List)) List
            (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
        (define-fun-rec rev ((xs List)) List
            (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
        (define-fun-rec len ((xs List)) Int
            (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
        (define-fun-rec mirror ((t Tree)) Tree
            (match t ((leaf leaf) ((node v l r) (node v (mirror r) (mirror l))))))
        (declare-fun add (Nat Nat) Nat)
        (declare-fun mul (Nat Nat) Nat)
        (declare-fun leq (Nat Nat) Bool)
        (assert (forall ((y Nat)) (= (add Z y) y)))
        (assert (forall ((x Nat) (y Nat)) (= (add (S x) y) (S (add x y)))))
        (assert (forall ((y Nat)) (= (mul Z y) Z)))
        (assert (forall ((x Nat) (y Nat)) (= (mul (S x) y) (add y (mul x y)))))
        (assert (forall ((x Nat)) (leq x x)))
        (assert (forall ((x Nat) (y Nat)) (=> (leq x y) (leq x (S y)))))
    )";
    parser.parse_string(setup);

    Theory& th = solver.theory();
    auto asserts = solver.get_assertions();
    induct::GroundQuickChecker qc(th, solver.rec_fun_defs(), asserts);
    CHECK(qc.has_rules());

    Sort* list_s = th.get_sort("List");
    Sort* nat_s = th.get_sort("Nat");
    Sort* tree_s = th.get_sort("Tree");
    FunctionSymbol* app_fn = th.lookup_declared_fun("app");
    FunctionSymbol* rev_fn = th.lookup_declared_fun("rev");
    FunctionSymbol* len_fn = th.lookup_declared_fun("len");
    FunctionSymbol* mir_fn = th.lookup_declared_fun("mirror");
    FunctionSymbol* add_fn = th.lookup_declared_fun("add");
    FunctionSymbol* mul_fn = th.lookup_declared_fun("mul");
    FunctionSymbol* leq_fn = th.lookup_declared_fun("leq");
    FunctionSymbol* nil_fn = th.get_function("nil");
    FunctionSymbol* z_fn = th.get_function("Z");

    TermVariable* xs = th.create_fresh_term_variable("xs", list_s);
    TermVariable* ys = th.create_fresh_term_variable("ys", list_s);
    TermVariable* nx = th.create_fresh_term_variable("nx", nat_s);
    TermVariable* ny = th.create_fresh_term_variable("ny", nat_s);
    TermVariable* tr = th.create_fresh_term_variable("tr", tree_s);

    // True List laws MUST pass QuickCheck
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{xs},
                             th.mk_eq(th.term(app_fn, xs, th.term(nil_fn)), xs)) ==
          induct::QuickCheckResult::Pass);
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{xs},
                             th.mk_eq(th.term(rev_fn, th.term(rev_fn, xs)), xs)) ==
          induct::QuickCheckResult::Pass);
    CHECK(qc.check_universal(std::array<TermVariable*, 2>{xs, ys},
                             th.mk_eq(th.term(rev_fn, th.term(app_fn, xs, ys)),
                                      th.term(app_fn, th.term(rev_fn, ys), th.term(rev_fn, xs)))) ==
          induct::QuickCheckResult::Pass);
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{xs},
                             th.mk_eq(th.term(len_fn, th.term(rev_fn, xs)), th.term(len_fn, xs))) ==
          induct::QuickCheckResult::Pass);

    // False List laws MUST be falsified in microseconds!
    CHECK(qc.check_universal(std::array<TermVariable*, 2>{xs, ys},
                             th.mk_eq(th.term(app_fn, xs, ys), th.term(app_fn, ys, xs))) ==
          induct::QuickCheckResult::Falsified);
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{xs},
                             th.mk_eq(th.term(rev_fn, xs), xs)) ==
          induct::QuickCheckResult::Falsified);
    CHECK(qc.check_universal(std::array<TermVariable*, 2>{xs, ys},
                             th.mk_eq(th.term(rev_fn, th.term(app_fn, xs, ys)),
                                      th.term(app_fn, th.term(rev_fn, xs), th.term(rev_fn, ys)))) ==
          induct::QuickCheckResult::Falsified);
    CHECK(qc.check_universal(std::array<TermVariable*, 2>{xs, ys},
                             th.mk_eq(th.term(len_fn, th.term(app_fn, xs, ys)), th.term(len_fn, xs))) ==
          induct::QuickCheckResult::Falsified);

    // Tree mirror: involution passes, identity falsified by asymmetric tree!
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{tr},
                             th.mk_eq(th.term(mir_fn, th.term(mir_fn, tr)), tr)) ==
          induct::QuickCheckResult::Pass);
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{tr},
                             th.mk_eq(th.term(mir_fn, tr), tr)) ==
          induct::QuickCheckResult::Falsified);

    // Nat mul: commutativity passes, `mul(x, x) = add(x, x)` falsified at `S(S(S(Z)))` = 3!
    CHECK(qc.check_universal(std::array<TermVariable*, 2>{nx, ny},
                             th.mk_eq(th.term(mul_fn, nx, ny), th.term(mul_fn, ny, nx))) ==
          induct::QuickCheckResult::Pass);
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{nx},
                             th.mk_eq(th.term(mul_fn, nx, nx), th.term(add_fn, nx, nx))) ==
          induct::QuickCheckResult::Falsified);

    // Underdefined predicate `leq`: MUST NOT falsely reject valid lemmas!
    CHECK(qc.check_universal(std::array<TermVariable*, 1>{ny},
                             th.term(leq_fn, th.term(z_fn), ny)) ==
          induct::QuickCheckResult::Pass);

    std::cout << "[PASS] test_induct_quickcheck_evaluator\n";
    ++g_passed;
}

static void test_induct_list_tree_lemma_discovery() {
    // 1. `rev(app(xs, ys)) = app(rev(ys), rev(xs))` (automatic right-id + assoc + anti-homomorphism discovery!)
    const std::string rev_app = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (hd Int) (tl List))))
        (define-fun-rec app ((xs List) (ys List)) List
            (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
        (define-fun-rec rev ((xs List)) List
            (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
        (assert (not (forall ((xs List) (ys List))
            (= (rev (app xs ys)) (app (rev ys) (rev xs))))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(rev_app)) == "unsat");

    // 2. `len(rev(xs)) = len(xs)` + verify QuickCheck actively filtered candidates!
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-assertions", true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        const std::string len_rev = R"(
            (set-logic UFDTLIA)
            (declare-datatype List ((nil) (cons (hd Int) (tl List))))
            (define-fun-rec app ((xs List) (ys List)) List
                (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
            (define-fun-rec rev ((xs List)) List
                (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
            (define-fun-rec len ((xs List)) Int
                (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
            (assert (not (forall ((xs List)) (= (len (rev xs)) (len xs)))))
        )";
        parser.parse_string(len_rev);
        TimeoutHandler to;
        to.set_timeout_ms(15000);
        induct::InductConfig icfg;
        icfg.subgoal_timeout_ms = 600;
        induct::InductSolver ind(icfg);
        auto asserts = solver.get_assertions();
        LBool res = ind.solve(solver, asserts, solver.rec_fun_defs(),
                              solver.rec_fun_axioms(), &to);
        CHECK(res == LBool::UNSAT);
        CHECK(ind.stats().quickcheck_tested > 0);
        CHECK(ind.stats().quickcheck_rejected > 0);
    }

    // 3. Binary Tree mirror involution + size preservation
    const std::string tree_mirror = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype Tree ((leaf) (node (val Int) (left Tree) (right Tree))))
        (define-fun-rec mirror ((t Tree)) Tree
            (match t ((leaf leaf) ((node v l r) (node v (mirror r) (mirror l))))))
        (define-fun-rec tsize ((t Tree)) Int
            (match t ((leaf 0) ((node v l r) (+ 1 (+ (tsize l) (tsize r)))))))
        (assert (not (forall ((t Tree))
            (and (= (mirror (mirror t)) t) (= (tsize (mirror t)) (tsize t))))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(tree_mirror)) == "unsat");

    // 4. False List & Tree conjectures MUST NEVER return unsat!
    const std::string false_rev = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (hd Int) (tl List))))
        (define-fun-rec app ((xs List) (ys List)) List
            (match xs ((nil ys) ((cons h t) (cons h (app t ys))))))
        (define-fun-rec rev ((xs List)) List
            (match xs ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
        (assert (not (forall ((xs List)) (= (rev xs) xs))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_rev)) == "unknown");

    const std::string false_mirror = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype Tree ((leaf) (node (val Int) (left Tree) (right Tree))))
        (define-fun-rec mirror ((t Tree)) Tree
            (match t ((leaf leaf) ((node v l r) (node v (mirror r) (mirror l))))))
        (assert (not (forall ((t Tree)) (= (mirror t) t))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_mirror)) == "unknown");

    std::cout << "[PASS] test_induct_list_tree_lemma_discovery\n";
    ++g_passed;
}

static void test_induct_mixed_int_adt_specialization() {
    // 1. Quantified `ite (<= n 0)` axiom specialized on `0` and `k + 1`
    const std::string quant_le0 = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun sum (Int) Int)
        (assert (forall ((n Int)) (= (sum n) (ite (<= n 0) 0 (+ n (sum (- n 1)))))))
        (declare-const k Int)
        (assert (>= k 0))
        (assert (not (>= (sum k) 0)))
        (check-sat)
    )";
    CHECK(trim(run_smt2(quant_le0)) == "unsat");

    // 2. Quantified `ite (= n 0)` axiom specialized on `0` and `k + 1`
    const std::string quant_eq0 = R"(
        (set-logic UFLIA)
        (set-option :induct-mode "only")
        (declare-fun f (Int) Int)
        (assert (forall ((n Int)) (= (f n) (ite (= n 0) 1 (+ 2 (f (- n 1)))))))
        (assert (not (forall ((n Int)) (=> (>= n 0) (>= (f n) 1)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(quant_eq0)) == "unsat");

    // 3. Mixed Int + ADT (`take n xs`) quantified axiom specialization
    const std::string mixed_take = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (hd Int) (tl List))))
        (declare-fun take (Int List) List)
        (declare-fun len (List) Int)
        (assert (= (len nil) 0))
        (assert (forall ((h Int) (t List)) (= (len (cons h t)) (+ 1 (len t)))))
        (assert (forall ((n Int) (xs List))
            (= (take n xs)
               (ite (<= n 0) nil
                    (ite (= xs nil) nil (cons (hd xs) (take (- n 1) (tl xs))))))))
        (assert (not (forall ((n Int) (xs List)) (=> (>= n 0) (<= (len (take n xs)) n)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(mixed_take)) == "unsat");

    // 4. False mixed Int + ADT conjecture (`len(take n xs) = n` fails for `xs = nil, n = 1`)
    const std::string false_take = R"(
        (set-logic UFDTLIA)
        (set-option :induct-mode "only")
        (declare-datatype List ((nil) (cons (hd Int) (tl List))))
        (declare-fun take (Int List) List)
        (declare-fun len (List) Int)
        (assert (= (len nil) 0))
        (assert (forall ((h Int) (t List)) (= (len (cons h t)) (+ 1 (len t)))))
        (assert (forall ((n Int) (xs List))
            (= (take n xs)
               (ite (<= n 0) nil
                    (ite (= xs nil) nil (cons (hd xs) (take (- n 1) (tl xs))))))))
        (assert (not (forall ((n Int) (xs List)) (=> (>= n 0) (= (len (take n xs)) n)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_take)) == "unknown");

    std::cout << "[PASS] test_induct_mixed_int_adt_specialization\n";
    ++g_passed;
}

static void verify_induct_core_case(const std::string& smt,
                                    const std::vector<uint32_t>& expected_excluded_indices) {
    DefaultLogger log;
    log.set_loglevel(LogProxy::LOGLEVEL_OFF);
    OptionMap opts(log, false);
    opts.set(":print-success", false);
    opts.set(":produce-assertions", true);
    HelixSolver solver(opts);
    std::ostringstream oss;
    SMTLIB2Parser parser(solver, opts, oss);
    parser.parse_string(smt);

    TimeoutHandler to;
    to.set_timeout_ms(15000);
    induct::InductConfig icfg;
    icfg.subgoal_timeout_ms = 600;
    induct::InductSolver ind(icfg);
    auto asserts = solver.get_assertions();
    LBool res = ind.solve(solver, asserts, solver.rec_fun_defs(),
                          solver.rec_fun_axioms(), &to);
    CHECK(res == LBool::UNSAT);

    const std::vector<uint32_t>& used = ind.used_assertion_indices();
    CHECK(!used.empty());
    // Must be strictly sorted, deduplicated, and valid 0-based indices into `asserts`.
    for (size_t i = 0; i < used.size(); ++i) {
        CHECK(used[i] < asserts.size());
        if (i > 0) CHECK(used[i - 1] < used[i]);
    }
    // Irrelevant distractor assertions MUST be excluded!
    for (uint32_t excl : expected_excluded_indices) {
        CHECK(std::find(used.begin(), used.end(), excl) == used.end());
    }

    // Independent soundness check: subset of assertions at `used` MUST still be UNSAT!
    std::vector<Term*> core_subset;
    core_subset.reserve(used.size());
    for (uint32_t idx : used) core_subset.push_back(asserts[idx]);
    induct::InductSolver recheck(icfg);
    TimeoutHandler to2;
    to2.set_timeout_ms(15000);
    LBool res2 = recheck.solve(solver, core_subset, solver.rec_fun_defs(),
                               solver.rec_fun_axioms(), &to2);
    CHECK(res2 == LBool::UNSAT);
}

static void test_induct_unsat_core_indices() {
    // Case A: Structural induction with irrelevant distractor axioms at indices 2 & 3
    const std::string case_a = R"(
        (set-logic UFDT)
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (declare-fun add (Nat Nat) Nat)
        (declare-fun dummy (Nat) Nat)
        (declare-const u1 Nat)
        (declare-const u2 Nat)
        (assert (! (forall ((y Nat)) (= (add zero y) y)) :named ax_base))
        (assert (! (forall ((x Nat) (y Nat)) (= (add (succ x) y) (succ (add x y)))) :named ax_step))
        (assert (! (= (dummy u1) u2) :named irrel_1))
        (assert (! (forall ((z Nat)) (= (dummy (succ z)) (dummy z))) :named irrel_2))
        (assert (! (not (forall ((n Nat)) (= (add n zero) n))) :named goal))
    )";
    verify_induct_core_case(case_a, {2, 3});

    // Case B: Stage 2.5 multi-lemma discovery (`len(rev(xs)) = len(xs)`) with distractors at indices 6 & 7
    const std::string case_b = R"(
        (set-logic UFDTLIA)
        (declare-datatype List ((nil) (cons (hd Int) (tl List))))
        (declare-fun app (List List) List)
        (declare-fun rev (List) List)
        (declare-fun len (List) Int)
        (declare-fun noise (Int) Int)
        (assert (! (forall ((ys List)) (= (app nil ys) ys)) :named app_nil))
        (assert (! (forall ((h Int) (t List) (ys List)) (= (app (cons h t) ys) (cons h (app t ys)))) :named app_cons))
        (assert (! (= (rev nil) nil) :named rev_nil))
        (assert (! (forall ((h Int) (t List)) (= (rev (cons h t)) (app (rev t) (cons h nil)))) :named rev_cons))
        (assert (! (= (len nil) 0) :named len_nil))
        (assert (! (forall ((h Int) (t List)) (= (len (cons h t)) (+ 1 (len t)))) :named len_cons))
        (assert (! (= (noise 42) 99) :named irrel_a))
        (assert (! (forall ((k Int)) (= (noise (+ k 1)) (noise k))) :named irrel_b))
        (assert (! (not (forall ((xs List)) (= (len (rev xs)) (len xs)))) :named goal))
    )";
    verify_induct_core_case(case_b, {6, 7});

    // Case C: Functional induction (`rem_q`, consistent axiom!) with distractors at indices 1 & 2
    const std::string case_c = R"(
        (set-logic UFLIA)
        (declare-fun rem_q (Int Int) Int)
        (declare-fun junk (Int) Int)
        (declare-const a Int)
        (declare-const b Int)
        (declare-const c Int)
        (assert (! (forall ((x Int) (y Int))
            (= (rem_q x y) (ite (<= x y) x (rem_q (- x y) y)))) :named def_rem))
        (assert (! (= (junk c) 7) :named irrel_j1))
        (assert (! (>= c 100) :named irrel_j2))
        (assert (! (> b 0) :named pos_b))
        (assert (! (not (<= (rem_q a b) b)) :named goal))
    )";
    verify_induct_core_case(case_c, {1, 2});

    // Case D: False conjecture MUST return UNKNOWN and keep `used_assertion_indices()` empty!
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-assertions", true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        const std::string false_smt = R"(
            (set-logic UFDT)
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (declare-fun add (Nat Nat) Nat)
            (assert (forall ((y Nat)) (= (add zero y) y)))
            (assert (forall ((x Nat) (y Nat)) (= (add (succ x) y) (succ (add x y)))))
            (assert (not (forall ((n Nat)) (= (add n (succ zero)) n))))
        )";
        parser.parse_string(false_smt);
        TimeoutHandler to;
        to.set_timeout_ms(2000);
        induct::InductSolver ind;
        auto asserts = solver.get_assertions();
        LBool res = ind.solve(solver, asserts, solver.rec_fun_defs(),
                              solver.rec_fun_axioms(), &to);
        CHECK(res == LBool::UNKNOWN);
        CHECK(ind.used_assertion_indices().empty());
    }

    std::cout << "[PASS] test_induct_unsat_core_indices\n";
    ++g_passed;
}

// Validates structural and syntactic integrity of an emitted TSTP induction proof skeleton:
//  1. Must parse cleanly under Helix's TPTP FOF parser (`tptp::TptpParser`).
//  2. Every `fof(id, ...)` ID must be unique.
//  3. Every premise ID cited inside `inference(..., [...], [p1, p2, ...])` must have been
//     defined on an EARLIER `fof(...)` line (strict DAG ordering).
//  4. Must contain `fof(refutation, plain, $false, inference(smt_refutation, [status(thm)], [...])).`.
static void validate_tstp_proof_dag(const std::string& tstp,
                                    const std::string& expected_scheme,
                                    size_t min_lemmas = 1) {
    CHECK(!tstp.empty());

    // 1. Parse entire TSTP proof using TptpParser to verify strict TPTP/TSTP syntax validity.
    tptp::TptpParser tptp_parser;
    tptp::TptpProblem parsed = tptp_parser.parse_string(tstp, "induct_proof.tstp");
    CHECK(!parsed.items.empty());

    // 2-4. Line-level DAG validation of step IDs, parent references, scheme, and `$false` refutation.
    std::unordered_set<std::string> defined_ids;
    bool saw_refutation = false;
    bool saw_expected_scheme = expected_scheme.empty();
    size_t lemma_count = 0;

    std::istringstream iss(tstp);
    std::string line;
    while (std::getline(iss, line)) {
        std::string t = trim(line);
        if (t.empty() || t[0] == '%') continue;
        CHECK(t.rfind("fof(", 0) == 0);
        CHECK(t.size() >= 2 && t.substr(t.size() - 2) == ").");

        // Extract formula ID between `fof(` and first `,`.
        size_t c1 = t.find(',', 4);
        CHECK(c1 != std::string::npos);
        std::string id = trim(t.substr(4, c1 - 4));
        CHECK(!id.empty());
        CHECK(!defined_ids.count(id));

        if (id.rfind("lemma_", 0) == 0) {
            ++lemma_count;
            if (!expected_scheme.empty() &&
                t.find("scheme(" + expected_scheme) != std::string::npos) {
                saw_expected_scheme = true;
            }
        }
        if (id == "refutation") {
            CHECK(t.find(", plain, $false, inference(smt_refutation, [status(thm)], [") != std::string::npos);
            saw_refutation = true;
        }

        // If the step has an `inference(...)` clause, verify every parent ID in its final `[...]`
        // list was ALREADY defined earlier!
        size_t inf_pos = t.find("inference(");
        if (inf_pos != std::string::npos) {
            size_t rbr = t.rfind(']');
            CHECK(rbr != std::string::npos && rbr > inf_pos);
            size_t lbr = t.rfind('[', rbr);
            CHECK(lbr != std::string::npos && lbr > inf_pos);
            std::string plist = t.substr(lbr + 1, rbr - lbr - 1);
            std::istringstream pss(plist);
            std::string tok;
            while (std::getline(pss, tok, ',')) {
                std::string pid = trim(tok);
                if (pid.empty()) continue;
                CHECK(defined_ids.count(pid) != 0);
            }
        }

        defined_ids.insert(id);
    }

    if (!saw_expected_scheme) {
        std::cerr << "Expected scheme '" << expected_scheme << "' not found in:\n" << tstp << "\n";
    }
    CHECK(saw_refutation);
    CHECK(saw_expected_scheme);
    CHECK(lemma_count >= min_lemmas);
}

static void run_proof_trace_case(const std::string& smt,
                                 const std::string& problem_name,
                                 const std::string& expected_scheme,
                                 size_t min_lemmas = 1) {
    DefaultLogger log;
    log.set_loglevel(LogProxy::LOGLEVEL_OFF);
    OptionMap opts(log, false);
    opts.set(":print-success", false);
    opts.set(":produce-assertions", true);
    HelixSolver solver(opts);
    std::ostringstream oss;
    SMTLIB2Parser parser(solver, opts, oss);
    parser.parse_string(smt);
    auto asserts = solver.get_assertions();

    // Verify `enable_proof_trace = false` (default) leaves `has_proof_trace() == false`.
    {
        induct::InductConfig off_cfg;
        CHECK(off_cfg.enable_proof_trace == false);
        off_cfg.subgoal_timeout_ms = 600;
        induct::InductSolver ind_off(off_cfg);
        TimeoutHandler to;
        to.set_timeout_ms(15000);
        LBool r = ind_off.solve(solver, asserts, solver.rec_fun_defs(),
                                solver.rec_fun_axioms(), &to);
        CHECK(r == LBool::UNSAT);
        CHECK(!ind_off.has_proof_trace());
        CHECK(ind_off.format_tstp_proof(problem_name).empty());
    }

    // Verify `enable_proof_trace = true` produces a valid, self-contained TSTP proof DAG.
    {
        induct::InductConfig on_cfg;
        on_cfg.enable_proof_trace = true;
        on_cfg.subgoal_timeout_ms = 600;
        induct::InductSolver ind_on(on_cfg);
        TimeoutHandler to;
        to.set_timeout_ms(15000);
        LBool r = ind_on.solve(solver, asserts, solver.rec_fun_defs(),
                               solver.rec_fun_axioms(), &to);
        CHECK(r == LBool::UNSAT);
        CHECK(ind_on.has_proof_trace());
        CHECK(!ind_on.used_assertion_indices().empty());

        const std::string tstp = ind_on.format_tstp_proof(problem_name);
        validate_tstp_proof_dag(tstp, expected_scheme, min_lemmas);
        CHECK(tstp.find(problem_name) != std::string::npos);

        // Verify trace is cleared at the start of a subsequent non-UNSAT solve().
        TimeoutHandler expired;
        expired.set_timeout_ms(0);
        std::vector<Term*> empty_asserts;
        LBool r2 = ind_on.solve(solver, empty_asserts, {}, {}, &expired);
        CHECK(r2 == LBool::UNKNOWN);
        CHECK(!ind_on.has_proof_trace());
        CHECK(ind_on.format_tstp_proof(problem_name).empty());
    }
}

static void test_induct_tstp_proof_skeletons() {
    // (a) ADT structural induction (`add(n, zero) = n`)
    const std::string adt_smt = R"(
        (set-logic UFDT)
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (define-fun-rec add ((x Nat) (y Nat)) Nat
            (match x ((zero y) ((succ x1) (succ (add x1 y))))))
        (assert (not (forall ((n Nat)) (= (add n zero) n))))
    )";
    run_proof_trace_case(adt_smt, "adt_add_zero", "adt_structural", 1);

    // (b) Functional induction (Ackermann `ack(m, n) > 0` for `m >= 0, n >= 0` — lexicographic recursion)
    const std::string func_smt = R"(
        (set-logic UFLIA)
        (define-fun-rec ack ((m Int) (n Int)) Int
            (ite (<= m 0) (+ n 1)
                 (ite (<= n 0) (ack (- m 1) 1)
                      (ack (- m 1) (ack m (- n 1))))))
        (assert (not (forall ((m Int) (n Int))
            (=> (and (>= m 0) (>= n 0)) (> (ack m n) 0)))))
    )";
    run_proof_trace_case(func_smt, "func_ack", "functional_induction", 1);

    // (c0) Bidirectional integer induction (Euclidean remainder `rem_r(x, y) <= y` for `y >= 1`)
    const std::string int_bidir_smt = R"(
        (set-logic UFLIA)
        (define-fun-rec rem_r ((x Int) (y Int)) Int
            (ite (<= x y) x (rem_r (- x y) y)))
        (assert (not (forall ((x Int) (y Int)) (=> (>= y 1) (<= (rem_r x y) y)))))
    )";
    run_proof_trace_case(int_bidir_smt, "int_rem_bidir", "int_bidirectional", 1);

    // (c1) Upward integer induction (`sum(n) >= 0` for `n >= 0`)
    const std::string int_up_smt = R"(
        (set-logic UFLIA)
        (declare-fun sum (Int) Int)
        (assert (= (sum 0) 0))
        (assert (forall ((k Int)) (=> (>= k 0) (= (sum (+ k 1)) (+ (sum k) (+ k 1))))))
        (declare-const n Int)
        (assert (>= n 0))
        (assert (not (>= (sum n) 0)))
    )";
    run_proof_trace_case(int_up_smt, "int_sum_upward", "int_upward", 1);

    // (c2) Downward integer induction (`g(n) <= 0` for `n <= 0`)
    const std::string int_down_smt = R"(
        (set-logic UFLIA)
        (declare-fun g (Int) Int)
        (assert (= (g 0) 0))
        (assert (forall ((k Int)) (=> (<= k 0) (= (g (- k 1)) (- (g k) 1)))))
        (declare-const n Int)
        (assert (<= n 0))
        (assert (not (<= (g n) 0)))
    )";
    run_proof_trace_case(int_down_smt, "int_downward_case", "int_downward", 1);

    // (c3) Step-2 integer induction (`g(0)=c, g(1)=c, g(k+2)=h(g(k)), h(c)=c => g(n)=c` for `n >= 0`).
    // Prefix `"int_upward"` accepts both `int_upward` (strong induction when QuantifierTheory
    // discharges `subgoal_0_1_step_strong` directly) and `int_upward_step2`.
    const std::string int_step2_smt = R"(
        (set-logic UFLIA)
        (declare-sort U 0)
        (declare-const c U)
        (declare-fun h (U) U)
        (declare-fun g (Int) U)
        (assert (= (h c) c))
        (assert (= (g 0) c))
        (assert (= (g 1) c))
        (assert (forall ((k Int)) (=> (>= k 0) (= (g (+ k 2)) (h (g k))))))
        (assert (not (forall ((n Int)) (=> (>= n 0) (= (g n) c)))))
    )";
    run_proof_trace_case(int_step2_smt, "int_step2_uf", "int_upward", 1);

    // (d) Multi-lemma (Stage 2.5 helper lemmas + main lemma): `len(rev(xs)) = len(xs)`
    const std::string multi_lemma_smt = R"(
        (set-logic UFDTLIA)
        (declare-datatype List ((nil) (cons (hd Int) (tl List))))
        (declare-fun app (List List) List)
        (declare-fun rev (List) List)
        (declare-fun len (List) Int)
        (assert (forall ((ys List)) (= (app nil ys) ys)))
        (assert (forall ((h Int) (t List) (ys List)) (= (app (cons h t) ys) (cons h (app t ys)))))
        (assert (= (rev nil) nil))
        (assert (forall ((h Int) (t List)) (= (rev (cons h t)) (app (rev t) (cons h nil)))))
        (assert (= (len nil) 0))
        (assert (forall ((h Int) (t List)) (= (len (cons h t)) (+ 1 (len t)))))
        (assert (not (forall ((xs List)) (= (len (rev xs)) (len xs)))))
    )";
    run_proof_trace_case(multi_lemma_smt, "multi_len_rev", "adt_structural", 2);

    // (e) Mutual ADT induction (`Tree` <-> `Forest`)
    const std::string mutual_smt = R"(
        (set-logic UFDTLIA)
        (declare-datatypes ((Tree 0) (Forest 0))
            (((leaf) (node (children Forest)))
             ((fnil) (fcons (thd Tree) (ttl Forest)))))
        (declare-fun tsize (Tree) Int)
        (declare-fun fsize (Forest) Int)
        (assert (= (tsize leaf) 1))
        (assert (forall ((f Forest)) (= (tsize (node f)) (+ 1 (fsize f)))))
        (assert (= (fsize fnil) 0))
        (assert (forall ((t Tree) (f Forest)) (= (fsize (fcons t f)) (+ (tsize t) (fsize f)))))
        (assert (not (forall ((t Tree)) (>= (tsize t) 1))))
    )";
    run_proof_trace_case(mutual_smt, "mutual_tree_forest", "mutual_adt", 1);

    // (f) Simultaneous pair ADT induction (Pascal recurrence needing BOTH IH(x, S(y)) and IH(S(x), y))
    const std::string sim_smt = R"(
        (set-logic UFDTLIA)
        (declare-datatypes ((Nat 0)) (((S (p Nat)) (Z))))
        (declare-fun pascal (Nat Nat) Int)
        (assert (forall ((y Nat)) (= (pascal Z y) 1)))
        (assert (forall ((x Nat)) (= (pascal x Z) 1)))
        (assert (forall ((x Nat) (y Nat))
            (= (pascal (S x) (S y)) (+ (pascal x (S y)) (pascal (S x) y)))))
        (assert (not (forall ((x Nat) (y Nat)) (>= (pascal x y) 1))))
    )";
    run_proof_trace_case(sim_smt, "sim_pascal", "simultaneous_pair", 1);

    // (g) SAT / false conjecture with `enable_proof_trace = true` MUST NOT return UNSAT
    //     and MUST leave `has_proof_trace() == false` and `used_assertion_indices().empty()`.
    {
        DefaultLogger log;
        log.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":produce-assertions", true);
        HelixSolver solver(opts);
        std::ostringstream oss;
        SMTLIB2Parser parser(solver, opts, oss);
        const std::string sat_smt = R"(
            (set-logic UFDT)
            (declare-datatype Nat ((zero) (succ (pred Nat))))
            (define-fun-rec add ((x Nat) (y Nat)) Nat
                (match x ((zero y) ((succ x1) (succ (add x1 y))))))
            (assert (not (forall ((n Nat)) (= (add n (succ zero)) n))))
        )";
        parser.parse_string(sat_smt);
        induct::InductConfig cfg;
        cfg.enable_proof_trace = true;
        induct::InductSolver ind(cfg);
        TimeoutHandler to;
        to.set_timeout_ms(3000);
        auto asserts = solver.get_assertions();
        LBool r = ind.solve(solver, asserts, solver.rec_fun_defs(),
                            solver.rec_fun_axioms(), &to);
        CHECK(r == LBool::UNKNOWN);
        CHECK(!ind.has_proof_trace());
        CHECK(ind.format_tstp_proof("sat_case").empty());
        CHECK(ind.used_assertion_indices().empty());
    }

    std::cout << "[PASS] test_induct_tstp_proof_skeletons\n";
    ++g_passed;
}

static void test_induct_step2_adt_insort_and_wrapper_adt() {
    // 1. 2-step ADT structural induction (`plus2(a, s(s(b))) = s(s(plus2(a, b)))`)
    const std::string step2_adt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((N 0)) (((s (y N)) (z))))
        (declare-fun plus2 (N N) N)
        (assert (forall ((a N)) (= (plus2 a z) z)))
        (assert (forall ((a N)) (= (plus2 a (s z)) (s z))))
        (assert (forall ((a N) (b N)) (= (plus2 a (s (s b))) (s (s (plus2 a b))))))
        (declare-fun plus1 (N N) N)
        (assert (forall ((a N)) (= (plus1 a z) z)))
        (assert (forall ((a N) (b N)) (= (plus1 a (s b)) (s (plus1 a b)))))
        (assert (not (forall ((a N) (b N)) (= (plus1 a b) (plus2 a b)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(step2_adt)) == "unsat");

    // Soundness check for 2-step ADT: false base case `plus2(a, s(z)) = z` MUST NOT return unsat!
    const std::string false_step2_adt = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatypes ((N 0)) (((s (y N)) (z))))
        (declare-fun plus2 (N N) N)
        (assert (forall ((a N)) (= (plus2 a z) z)))
        (assert (forall ((a N)) (= (plus2 a (s z)) z)))
        (assert (forall ((a N) (b N)) (= (plus2 a (s (s b))) (s (s (plus2 a b))))))
        (declare-fun plus1 (N N) N)
        (assert (forall ((a N)) (= (plus1 a z) z)))
        (assert (forall ((a N) (b N)) (= (plus1 a (s b)) (s (plus1 a b)))))
        (assert (not (forall ((a N) (b N)) (= (plus1 a b) (plus2 a b)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(false_step2_adt)) == "unknown");

    // 2. ADT-valued measure + element-insertion Stage 2.5 lemma (`len(sort(xs)) = len(xs)` over Nat)
    //    AND verify multi-lemma TSTP proof skeleton!
    const std::string insort_len = R"(
        (set-logic UFDT)
        (declare-datatype Nat ((zero) (succ (pred Nat))))
        (declare-datatype Lst ((nil) (cons (head Nat) (tail Lst))))
        (declare-fun less (Nat Nat) Bool)
        (assert (forall ((x Nat)) (= (less x zero) false)))
        (assert (forall ((x Nat)) (= (less zero (succ x)) true)))
        (assert (forall ((x Nat) (y Nat)) (= (less (succ x) (succ y)) (less x y))))
        (declare-fun len (Lst) Nat)
        (assert (= (len nil) zero))
        (assert (forall ((x Nat) (y Lst)) (= (len (cons x y)) (succ (len y)))))
        (declare-fun insort (Nat Lst) Lst)
        (assert (forall ((i Nat)) (= (insort i nil) (cons i nil))))
        (assert (forall ((i Nat) (x Nat) (y Lst))
            (= (insort i (cons x y))
               (ite (less i x) (cons i (cons x y)) (cons x (insort i y))))))
        (declare-fun sort (Lst) Lst)
        (assert (= (sort nil) nil))
        (assert (forall ((x Nat) (y Lst)) (= (sort (cons x y)) (insort x (sort y)))))
        (assert (not (forall ((x Lst)) (= (len (sort x)) (len x)))))
    )";
    run_proof_trace_case(insort_len, "insort_len_sort", "adt_structural", 2);

    // 3. Wrapper-ADT case-split + nested induction (`Integer = P(Nat) | N(Nat)`) + SAT soundness
    const std::string wrapper_true = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (p Nat))))
        (declare-datatype Signed ((P (pos Nat)) (N (neg Nat))))
        (define-fun-rec add ((x Nat) (y Nat)) Nat
            (match x ((zero y) ((succ x1) (succ (add x1 y))))))
        (define-fun abs_n ((s Signed)) Nat
            (match s (((P a) a) ((N a) a))))
        (assert (not (forall ((s Signed)) (= (add (abs_n s) zero) (abs_n s)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(wrapper_true)) == "unsat");

    const std::string wrapper_false = R"(
        (set-logic UFDT)
        (set-option :induct-mode "only")
        (declare-datatype Nat ((zero) (succ (p Nat))))
        (declare-datatype Signed ((P (pos Nat)) (N (neg Nat))))
        (define-fun-rec add ((x Nat) (y Nat)) Nat
            (match x ((zero y) ((succ x1) (succ (add x1 y))))))
        (define-fun abs_n ((s Signed)) Nat
            (match s (((P a) a) ((N a) a))))
        (assert (not (forall ((s Signed)) (= (add (abs_n s) (succ zero)) (abs_n s)))))
        (check-sat)
    )";
    CHECK(trim(run_smt2(wrapper_false)) == "unknown");

    std::cout << "[PASS] test_induct_step2_adt_insort_and_wrapper_adt\n";
    ++g_passed;
}

int run_induct_tests() {
    g_passed = 0;
    test_induct_default_off();
    test_induct_nat_add_zero_right();
    test_induct_list_append_assoc();
    test_induct_list_rev_acc_generalization();
    test_induct_quant_axioms_len_nonneg();
    test_induct_int_upward_and_downward();
    test_induct_simultaneous_case_split_and_curried_forall();
    test_induct_ite_rec_symbolic_and_strong_int();
    test_induct_lemma_discovery_and_rev_rev();
    test_induct_mutual_adt_step2_int_and_eq_nil();
    test_induct_simultaneous_pair_and_homomorphism();
    test_induct_functional_induction();
    test_induct_quickcheck_evaluator();
    test_induct_list_tree_lemma_discovery();
    test_induct_mixed_int_adt_specialization();
    test_induct_unsat_core_indices();
    test_induct_tstp_proof_skeletons();
    test_induct_step2_adt_insort_and_wrapper_adt();
    test_induct_false_conjectures_soundness();
    std::cout << "All " << g_passed << " induct unit tests passed!\n";
    return 0;
}
