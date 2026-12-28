#include "test_helpers.hpp"

#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "option/option_map.hpp"
#include "util/logger.hpp"

#include <iostream>
#include <string>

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
    test_induct_false_conjectures_soundness();
    std::cout << "All " << g_passed << " induct unit tests passed!\n";
    return 0;
}
