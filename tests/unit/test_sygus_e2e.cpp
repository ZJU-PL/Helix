#include "logic/smtlib_constants.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "test_helpers.hpp"

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;

namespace {

struct ScriptRunResult {
    int rc = 0;
    bool had_error = false;
    std::string output;
};

ScriptRunResult run_script(const std::string& input,
                           bool sygus_mode = false,
                           bool check_synth_sol = true,
                           bool check_abducts = true,
                           bool print_success = false) {
    helix_test::SilentLogger log;
    OptionMap opts(log, false);
    opts.set(smtlib::PRINT_SUCCESS, print_success);
    opts.set(smtlib::CHECK_SYNTH_SOL, check_synth_sol);
    opts.set(smtlib::CHECK_ABDUCTS, check_abducts);
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
    if (sygus_mode) {
        parser.set_sygus_mode(true);
    }
    int rc = parser.parse_string(input);
    return ScriptRunResult{rc, parser.had_error(), out.str()};
}

std::vector<std::string> split_nonempty_lines(const std::string& s) {
    std::vector<std::string> lines;
    std::istringstream is(s);
    std::string line;
    while (std::getline(is, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (!line.empty()) lines.push_back(line);
    }
    return lines;
}

// =========================================================================
// 1. SyGuS-IF 2.1 End-to-End: CLIA (max2, max3, max4) + non-UF logic bypass
// =========================================================================

void test_e2e_sygus_clia() {
    // 1a. max2 in LIA (strict_logic_check_ is true, non-UF logic!)
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun max2 ((x Int) (y Int)) Int)
            (declare-var x Int)
            (declare-var y Int)
            (constraint (>= (max2 x y) x))
            (constraint (>= (max2 x y) y))
            (constraint (or (= (max2 x y) x) (= (max2 x y) y)))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun max2 ((x Int) (y Int)) Int") != std::string::npos);
    }

    // 1b. max3 in LIA with explicit SyGuS-IF 2.1 grammar
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun max3 ((x Int) (y Int) (z Int)) Int
              ((I Int) (B Bool))
              ((I Int (x y z (ite B I I)))
               (B Bool ((<= I I)))))
            (declare-var a Int)
            (declare-var b Int)
            (declare-var c Int)
            (constraint (>= (max3 a b c) a))
            (constraint (>= (max3 a b c) b))
            (constraint (>= (max3 a b c) c))
            (constraint (or (= (max3 a b c) a) (= (max3 a b c) b) (= (max3 a b c) c)))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun max3 ((x Int) (y Int) (z Int)) Int") != std::string::npos);
    }

    // 1c. max4 in LIA via CegisUnif + --check-synth-sol
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun max4 ((x1 Int) (x2 Int) (x3 Int) (x4 Int)) Int)
            (declare-var v1 Int)
            (declare-var v2 Int)
            (declare-var v3 Int)
            (declare-var v4 Int)
            (constraint (>= (max4 v1 v2 v3 v4) v1))
            (constraint (>= (max4 v1 v2 v3 v4) v2))
            (constraint (>= (max4 v1 v2 v3 v4) v3))
            (constraint (>= (max4 v1 v2 v3 v4) v4))
            (constraint (or (= (max4 v1 v2 v3 v4) v1)
                            (= (max4 v1 v2 v3 v4) v2)
                            (= (max4 v1 v2 v3 v4) v3)
                            (= (max4 v1 v2 v3 v4) v4)))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun max4") != std::string::npos);
    }

    // 1d. Helper define-fun referencing synth-fun in non-UF LIA logic
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int)
            (define-fun spec ((x Int)) Bool (= (f x) (+ x 1)))
            (declare-var v Int)
            (constraint (spec v))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun f ((x Int)) Int") != std::string::npos);
    }
}

// =========================================================================
// 2. AnyConstant Repair, PBE-Strings FlashFill, and PBE-BV
// =========================================================================

void test_e2e_sygus_anyconst_pbe() {
    // 2a. AnyConstant repair: threshold constant f(x) >= 100
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int
              ((Start Int) (C Int))
              ((Start Int ((+ x C)))
               (C Int ((Constant Int)))))
            (declare-var x Int)
            (constraint (=> (>= x 0) (>= (f x) 100)))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun f ((x Int)) Int") != std::string::npos);
    }

    // 2b. PBE-Strings FlashFill initials in SLIA
    {
        auto r = run_script(R"(
            (set-logic SLIA)
            (synth-fun initials ((x String)) String
              ((S String) (I Int))
              ((S String (x " " "." (str.++ S S) (str.at S I) (str.substr S I I)))
               (I Int (0 1 (+ I I) (str.indexof S S I) (str.len S)))))
            (constraint (= (initials "First Last") "F.L."))
            (constraint (= (initials "John Doe") "J.D."))
            (constraint (= (initials "Ada Lovelace") "A.L."))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun initials ((x String)) String") != std::string::npos);
    }

    // 2c. PBE-BV8 bitwise nibble mixing in BV
    {
        auto r = run_script(R"(
            (set-logic BV)
            (synth-fun mix8 ((x (_ BitVec 8)) (y (_ BitVec 8))) (_ BitVec 8)
              ((V (_ BitVec 8)))
              ((V (_ BitVec 8) (x y #x0f #xf0 (bvand V V) (bvor V V) (bvxor V V)))))
            (constraint (= (mix8 #x12 #x34) #x32))
            (constraint (= (mix8 #xab #xcd) #xcb))
            (constraint (= (mix8 #x00 #xff) #xf0))
            (constraint (= (mix8 #xff #x00) #x0f))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun mix8") != std::string::npos);
    }
}

// =========================================================================
// 3. synth-inv + inv-constraint (Feasible & Infeasible), check-synth-next,
//    Finite Infeasible, SyGuS 1.0 Compat, Push/Pop, and set-feature
// =========================================================================

void test_e2e_sygus_inv_next_compat() {
    // 3a. Feasible synth-inv + inv-constraint via CHC bridge
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-inv inv ((x Int)))
            (define-fun pre ((x Int)) Bool (= x 0))
            (define-fun trans ((x Int) (x! Int)) Bool (= x! (+ x 1)))
            (define-fun post ((x Int)) Bool (>= x 0))
            (inv-constraint inv pre trans post)
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun inv ((x Int)) Bool") != std::string::npos);
    }

    // 3b. Infeasible synth-inv + inv-constraint -> infeasible
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-inv inv ((x Int)))
            (define-fun pre ((x Int)) Bool (= x 0))
            (define-fun trans ((x Int) (x! Int)) Bool (= x! (+ x 1)))
            (define-fun post ((x Int)) Bool (< x 3))
            (inv-constraint inv pre trans post)
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output == "infeasible\n");
    }

    // 3c. check-synth + check-synth-next returning two distinct solutions
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int
              ((Start Int))
              ((Start Int (x 1 (+ Start Start)))))
            (declare-var x Int)
            (constraint (>= (f x) x))
            (check-synth)
            (check-synth-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        size_t first_pos = r.output.find("(define-fun f");
        CHECK(first_pos != std::string::npos);
        size_t second_pos = r.output.find("(define-fun f", first_pos + 1);
        CHECK(second_pos != std::string::npos);
        std::string first_def = r.output.substr(first_pos, r.output.find('\n', first_pos) - first_pos);
        std::string second_def = r.output.substr(second_pos, r.output.find('\n', second_pos) - second_pos);
        CHECK(first_def != second_def);
    }

    // 3d. Finite grammar infeasibility -> infeasible
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun f ((x Int)) Int
              ((Start Int))
              ((Start Int (0 1))))
            (declare-var x Int)
            (constraint (= (f x) (+ x 5)))
            (check-synth)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output == "infeasible\n");
    }

    // 3e. SyGuS 1.0 compatibility (-sygus mode: (BitVec 8), negative literal -1, legacy grammar)
    {
        auto r = run_script(R"(
            (set-logic BV)
            (synth-fun clear_lsb ((x (BitVec 8))) (BitVec 8)
              ((Start (BitVec 8) (x #x00 #x01 (bvand Start Start) (bvsub Start Start)))))
            (declare-var a (BitVec 8))
            (constraint (= (clear_lsb a) (bvand a (bvsub a #x01))))
            (check-synth)
        )", /*sygus_mode=*/true);
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun clear_lsb") != std::string::npos);
    }
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-fun dec1 ((x Int)) Int
              ((Start Int (x -1 (+ Start Start)))))
            (declare-var x Int)
            (constraint (= (dec1 x) (+ x -1)))
            (check-synth)
        )", /*sygus_mode=*/true);
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun dec1") != std::string::npos);
    }

    // 3f. set-feature supported/unsupported & push/pop isolation
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (set-feature :grammars true)
            (set-feature :unknown_feat true)
            (push 1)
            (synth-fun f ((x Int)) Int)
            (declare-var x Int)
            (constraint (= (f x) x))
            (check-synth)
            (pop 1)
            (push 1)
            (synth-fun g ((x Int)) Int)
            (declare-var y Int)
            (constraint (= (g y) (+ y 1)))
            (check-synth)
            (pop 1)
        )", /*sygus_mode=*/false, /*check_synth_sol=*/true, /*check_abducts=*/true,
            /*print_success=*/true);
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("unsupported\n") != std::string::npos);
        CHECK(r.output.find("(define-fun f") != std::string::npos);
        CHECK(r.output.find("(define-fun g") != std::string::npos);
    }

    // 3g. SyGuS define-fun referencing global declare-var inside inv-constraint (nondet inputs)
    {
        auto r = run_script(R"(
            (set-logic LIA)
            (synth-inv inv ((x Int) (ok Bool)))
            (declare-var nondet Int)
            (define-fun pre ((x Int) (ok Bool)) Bool
              (and (>= nondet 0) (= x nondet) (= ok (>= x 0))))
            (define-fun trans ((x Int) (ok Bool) (x! Int) (ok! Bool)) Bool
              (and (>= nondet 0) (= x! (+ x nondet)) (= ok! (>= x! 0))))
            (define-fun post ((x Int) (ok Bool)) Bool ok)
            (inv-constraint inv pre trans post)
            (check-synth)
        )", /*sygus_mode=*/true);
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(error") == std::string::npos);
        CHECK(r.output.find("(define-fun inv") != std::string::npos);
    }

    // 3h. Pure propositional (set-logic SAT) synth-inv + inv-constraint
    {
        auto r = run_script(R"(
            (set-logic SAT)
            (synth-inv inv ((a Bool) (b Bool) (ok Bool)))
            (define-fun pre ((a Bool) (b Bool) (ok Bool)) Bool
              (and a (not b) (= ok (not (and a b)))))
            (define-fun trans ((a Bool) (b Bool) (ok Bool) (a! Bool) (b! Bool) (ok! Bool)) Bool
              (and (= a! b) (= b! a) (= ok! (not (and a! b!)))))
            (define-fun post ((a Bool) (b Bool) (ok Bool)) Bool ok)
            (inv-constraint inv pre trans post)
            (check-synth)
        )", /*sygus_mode=*/true);
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(error") == std::string::npos);
        CHECK(r.output.find("(define-fun inv") != std::string::npos);
    }
}

// =========================================================================
// 4. End-to-End (get-abduct ...) and (get-abduct-next) with --check-abducts
// =========================================================================

void test_e2e_abduction() {
    // 4a. LIA default grammar + get-abduct-next + invalidation on assert
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (set-option :produce-abducts true)
            (declare-const x Int)
            (declare-const y Int)
            (assert (>= x 0))
            (get-abduct A (>= (+ x y) 1))
            (get-abduct-next)
            (assert (>= y 5))
            (get-abduct-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 3);
        CHECK(lines[0].find("(define-fun A () Bool ") == 0);
        CHECK(lines[1].find("(define-fun A () Bool ") == 0);
        CHECK(lines[0] != lines[1]);
        CHECK(lines[2] == "fail"); // invalidated by (assert (>= y 5))
    }

    // 4b. LIA restricted user grammar (no :produce-abducts explicitly needed, preserves >= syntax)
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (assert (>= x 0))
            (get-abduct A_res (>= (+ x y) 0)
              ((Start Bool) (I Int))
              ((Start Bool ((>= I I)))
               (I Int (x y 0))))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun A_res () Bool (>=") != std::string::npos);
        CHECK(r.output.find("<=") == std::string::npos);
    }

    // 4c. BV8 abduction
    {
        auto r = run_script(R"(
            (set-logic QF_BV)
            (declare-const x (_ BitVec 8))
            (declare-const y (_ BitVec 8))
            (assert (= x #x01))
            (get-abduct A_bv (= (bvadd x y) #x02))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun A_bv () Bool ") != std::string::npos);
    }

    // 4d. UF abduction
    {
        auto r = run_script(R"(
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-fun f (U) U)
            (get-abduct A_uf (= (f a) (f b)))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun A_uf () Bool ") != std::string::npos);
    }

    // 4e. String abduction
    {
        auto r = run_script(R"(
            (set-logic QF_SLIA)
            (declare-const s String)
            (declare-const t String)
            (assert (>= (str.len s) 2))
            (get-abduct A_str (= (str.++ s t) (str.++ s "a")))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(define-fun A_str () Bool ") != std::string::npos);
    }
}

// =========================================================================
// 5. End-to-End (find-synth ...) and (find-synth-next) Across All 5 Targets
// =========================================================================

void test_e2e_find_synth() {
    // 5a. :enum + find-synth-next
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (find-synth :enum
              ((I Int))
              ((I Int (x 0 1 (+ I I)))))
            (find-synth-next)
            (find-synth-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 3);
        CHECK(lines[0] != "fail" && lines[1] != "fail" && lines[2] != "fail");
        CHECK(lines[0] != lines[1] && lines[1] != lines[2] && lines[0] != lines[2]);
    }

    // 5b. :rewrite + find-synth-next discovering verified identities
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (find-synth :rewrite
              ((I Int))
              ((I Int (x y 0 (+ I I) (- I I)))))
            (find-synth-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 2);
        CHECK(lines[0].find("(= ") == 0);
        CHECK(lines[1].find("(= ") == 0);
        CHECK(lines[0] != lines[1]);
    }

    // 5c. :rewrite_unsound auditing SygusRewriter -> fail (0 unsound rewrites!)
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (set-option :sygus-max-size 3)
            (declare-const x Int)
            (find-synth :rewrite_unsound
              ((I Int))
              ((I Int (x 0 1 (+ I I) (- I I)))))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output == "fail\n");
    }

    // 5d. :rewrite_input abstracting assertions and finding verified rewrites
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const a Int)
            (declare-const b Int)
            (assert (= (+ a 0) (- b 0)))
            (find-synth :rewrite_input)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output.find("(= ") == 0);
    }

    // 5e. :query synthesizing non-trivial Boolean query formulas
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (find-synth :query
              ((B Bool) (I Int))
              ((B Bool ((= I I) (<= I I) (not B)))
               (I Int (x y 0 1))))
            (find-synth-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 2);
        CHECK(lines[0] != "fail" && lines[1] != "fail");
        CHECK(lines[0] != lines[1]);
    }
}

// =========================================================================
// 6. End-to-End :sygus-inference (off | try | on) with Models & get-value
// =========================================================================

void test_e2e_sygus_inference() {
    // 6a. Quantified UFLIA SAT with :sygus-inference "on": (forall ((x Int)) (> (f x) x))
    //     + get-model contains (define-fun f ...) + get-value ((f 5)) returns int > 5!
    {
        auto r = run_script(R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (set-option :sygus-inference "on")
            (declare-fun f (Int) Int)
            (assert (forall ((x Int)) (> (f x) x)))
            (check-sat)
            (get-model)
            (get-value ((f 5)))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(!lines.empty() && lines[0] == "sat");
        CHECK(r.output.find("(define-fun f ") != std::string::npos);
        // Extract value from `(((f 5) <val>))`
        size_t pos = r.output.find("(((f 5) ");
        CHECK(pos != std::string::npos);
        size_t vstart = pos + 8;
        size_t vend = r.output.find(')', vstart);
        CHECK(vend != std::string::npos);
        int val = std::stoi(r.output.substr(vstart, vend - vstart));
        CHECK(val > 5);
    }

    // 6b. Quantified UFLIA 2-arg UF SAT with :sygus-inference "on":
    //     (forall ((x Int) (y Int)) (and (>= (g x y) x) (>= (g x y) y)))
    {
        auto r = run_script(R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (set-option :sygus-inference "on")
            (declare-fun g (Int Int) Int)
            (assert (forall ((x Int) (y Int)) (and (>= (g x y) x) (>= (g x y) y))))
            (check-sat)
            (get-model)
            (get-value ((g 3 9)))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(!lines.empty() && lines[0] == "sat");
        CHECK(r.output.find("(define-fun g ") != std::string::npos);
        size_t pos = r.output.find("(((g 3 9) ");
        CHECK(pos != std::string::npos);
        size_t vstart = pos + 10;
        size_t vend = r.output.find(')', vstart);
        CHECK(vend != std::string::npos);
        int val = std::stoi(r.output.substr(vstart, vend - vstart));
        CHECK(val >= 9);
    }

    // 6c. Quantified UFBV SAT with :sygus-inference "try" + valid model + get-value
    {
        auto r = run_script(R"(
            (set-logic UFBV)
            (set-option :produce-models true)
            (set-option :sygus-inference "try")
            (declare-fun h ((_ BitVec 8)) (_ BitVec 8))
            (assert (forall ((x (_ BitVec 8))) (= (h (bvnot x)) (bvnot (h x)))))
            (check-sat)
            (get-model)
            (get-value ((= (h (bvnot #x0f)) (bvnot (h #x0f)))))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(!lines.empty() && lines[0] == "sat");
        CHECK(r.output.find("(define-fun h ") != std::string::npos);
        CHECK(r.output.find("true))") != std::string::npos);
    }

    // 6d. Quantified UFLIA UNSAT with :sygus-inference "on" MUST return unsat (never unsound sat!)
    {
        auto r = run_script(R"(
            (set-logic UFLIA)
            (set-option :sygus-inference "on")
            (declare-fun f (Int) Int)
            (assert (forall ((x Int)) (and (> (f x) x) (< (f x) x))))
            (check-sat)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output == "unsat\n");
    }

    // 6e. Incremental push/pop clears cached inference model and subsequent check-sat behaves cleanly
    {
        auto r = run_script(R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (set-option :sygus-inference "on")
            (declare-fun f (Int) Int)
            (push 1)
            (assert (forall ((x Int)) (> (f x) x)))
            (check-sat)
            (get-value ((f 2)))
            (pop 1)
            (push 1)
            (assert (forall ((x Int)) (and (> (f x) x) (< (f x) x))))
            (check-sat)
            (pop 1)
            (assert (forall ((x Int)) (< (f x) x)))
            (check-sat)
            (get-value ((f 10)))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 5);
        CHECK(lines[0] == "sat");
        CHECK(lines[1].find("(((f 2) ") == 0);
        CHECK(lines[2] == "unsat");
        CHECK(lines[3] == "sat");
        CHECK(lines[4].find("(((f 10) ") == 0);
    }

    // 6f. check-sat-assuming with :sygus-inference "on"
    {
        auto r = run_script(R"(
            (set-logic UFLIA)
            (set-option :produce-models true)
            (set-option :sygus-inference "on")
            (declare-fun f (Int) Int)
            (declare-const p Bool)
            (assert (=> p (forall ((x Int)) (> (f x) x))))
            (check-sat-assuming (p))
            (get-value ((> (f 7) 7)))
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 2);
        CHECK(lines[0] == "sat");
        CHECK(lines[1].find("true))") != std::string::npos);
    }

    // 6g. Default :sygus-inference "off" does not regress existing UFLIA UNSAT / QF_LIA SAT
    {
        auto r = run_script(R"(
            (set-logic UFLIA)
            (set-option :sygus-inference "off")
            (declare-fun f (Int) Int)
            (assert (forall ((x Int)) (and (> (f x) x) (< (f x) x))))
            (check-sat)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        CHECK(r.output == "unsat\n");
    }
}

} // namespace

int run_sygus_e2e_tests() {
    test_e2e_sygus_clia();
    test_e2e_sygus_anyconst_pbe();
    test_e2e_sygus_inv_next_compat();
    test_e2e_abduction();
    test_e2e_find_synth();
    test_e2e_sygus_inference();
    std::cout << "test_sygus_e2e: ALL PASSED\n";
    return 0;
}
