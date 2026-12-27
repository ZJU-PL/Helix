#include "test_helpers.hpp"

#include "chc/chc_parser.hpp"
#include "sygus/sygus_grammar.hpp"

#include <chrono>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <sstream>
#include <string>
#include <unordered_set>

using helix_test::SilentLogger;
using helix_test::run_smt2;
using helix_test::trim;

static int g_passed = 0;

static void test_stream_chunk_boundaries() {
    namespace fs = std::filesystem;
    auto tmp_dir = fs::temp_directory_path() /
                   ("helix_parser_test_" + std::to_string(
                        std::chrono::steady_clock::now().time_since_epoch().count()));
    fs::create_directories(tmp_dir);
    fs::path main_file = tmp_dir / "boundary.smt2";

    // Build an SMT-LIB 2 file whose tokens explicitly straddle the 65536-byte buffer boundary.
    auto check_boundary = [&](const std::string& prefix_logic,
                              const std::string& payload,
                              const std::string& expected_suffix) {
        std::string head = "(set-logic " + prefix_logic + ")\n;";
        const size_t target = 65536;
        // Place the payload so it starts a few bytes before 65536.
        size_t pad = (target > head.size() + 6) ? (target - head.size() - 6) : 0;
        std::string content = head + std::string(pad, 'a') + "\n" + payload + "\n";
        std::ofstream ofs(main_file, std::ios::binary);
        ofs << content;
        ofs.close();

        SilentLogger log;
        helix::OptionMap opts(log, false);
        opts.set(":print-success", false);
        helix::HelixSolver solver(opts);
        std::ostringstream out;
        helix::SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_file(main_file.string());
        if (rc != 0 || trim(out.str()) != expected_suffix) {
            std::cerr << "Boundary failure (" << prefix_logic << ") rc=" << rc
                      << " got=[" << out.str() << "] expected=[" << expected_suffix << "]\n";
        }
        CHECK(rc == 0);
        CHECK(trim(out.str()) == expected_suffix);
    };

    // Simple symbol crossing boundary
    check_boundary("QF_LIA",
                   "(declare-const long_boundary_symbol_xyz Int)\n"
                   "(assert (= long_boundary_symbol_xyz 42))\n(check-sat)",
                   "sat");

    // Quoted symbol crossing boundary
    check_boundary("QF_LIA",
                   "(declare-const |quoted boundary sym\nnext| Int)\n"
                   "(assert (= |quoted boundary sym\nnext| 7))\n(check-sat)",
                   "sat");

    // Hex / binary / decimal literals crossing boundary
    check_boundary("QF_BV",
                   "(declare-const x (_ BitVec 32))\n"
                   "(assert (= x #x01234567))\n"
                   "(assert (= x #b00000001001000110100010101100111))\n"
                   "(check-sat)",
                   "sat");

    check_boundary("QF_LRA",
                   "(declare-const r Real)\n"
                   "(assert (= r 1234567890.25))\n(check-sat)",
                   "sat");

    // String literal with escaped quotes crossing boundary
    check_boundary("QF_LIA",
                   "(echo \"abc\"\"defghij\")\n(check-sat)",
                   "\"abc\"\"defghij\"\nsat");

    // Keyword / comment / multiline quoted symbol crossing boundary
    check_boundary("QF_LIA",
                   "(set-info :boundary-key \"ok\")\n"
                   "(declare-const k Int)\n(assert (= k 1))\n(check-sat)",
                   "sat");

    // Test relative (include ...) via parse_file
    {
        fs::path inc_file = tmp_dir / "inc_sub.smt2";
        {
            std::ofstream inc(inc_file, std::ios::binary);
            inc << "(declare-const z Int)\n(assert (= z 99))\n";
        }
        std::ofstream ofs(main_file, std::ios::binary);
        ofs << "(set-logic QF_LIA)\n(include \"inc_sub.smt2\")\n(assert (> z 100))\n(check-sat)\n";
        ofs.close();

        SilentLogger log;
        helix::OptionMap opts(log, false);
        opts.set(":print-success", false);
        helix::HelixSolver solver(opts);
        std::ostringstream out;
        helix::SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_file(main_file.string());
        CHECK(rc == 0);
        CHECK(trim(out.str()) == "unsat");
    }

    fs::remove_all(tmp_dir);
    std::cout << "[PASS] test_stream_chunk_boundaries\n";
    ++g_passed;
}

static void test_interactive_stream_mode() {
    // Exercise interactive byte-by-byte lazy mode (filename == "<stdin>").
    std::istringstream in(
        "(set-logic QF_LIA)"
        "(declare-const x Int)"
        "(assert (= x 12))"
        "(check-sat)"
        "(push 1)"
        "(assert (= x 13))"
        "(check-sat)"
        "(pop 1)"
        "(check-sat)"
        "(exit)"
    );
    SilentLogger log;
    helix::OptionMap opts(log, false);
    opts.set(":print-success", false);
    helix::HelixSolver solver(opts);
    std::ostringstream out;
    helix::SMTLIB2Parser parser(solver, opts, out);
    int rc = parser.parse_stream(in, "<stdin>");
    CHECK(rc == 0);
    CHECK(trim(out.str()) == "sat\nunsat\nsat");

    std::cout << "[PASS] test_interactive_stream_mode\n";
    ++g_passed;
}

static void test_deep_iterative_nesting() {
    // Deep term nesting (not / let / app)
    {
        const int depth = 2500;
        std::string smt = "(set-logic QF_UF)\n(declare-const p Bool)\n(assert ";
        for (int i = 0; i < depth; ++i) smt += "(not ";
        smt += "p";
        for (int i = 0; i < depth; ++i) smt += ")";
        smt += ")\n(assert (not p))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt)) == "unsat");
    }

    // Deep nested let bindings
    {
        const int depth = 500;
        std::string smt = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x ";
        for (int i = 0; i < depth; ++i) {
            smt += "(let ((v" + std::to_string(i) + " ";
            if (i == 0) smt += "1";
            else smt += "(+ v" + std::to_string(i - 1) + " 1)";
            smt += ")) ";
        }
        smt += "v" + std::to_string(depth - 1);
        for (int i = 0; i < depth; ++i) smt += ")";
        smt += "))\n(assert (= x " + std::to_string(depth) + "))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    // Deep nested sort parsing
    {
        const int depth = 400;
        std::string sort_str = "Bool";
        for (int i = 0; i < depth; ++i) {
            sort_str = "(Array Int " + sort_str + ")";
        }
        std::string smt = "(set-logic ALL)\n(declare-const a " + sort_str + ")\n"
                          "(assert (= a a))\n(check-sat)\n";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    // Deep nested sexpr metadata in set-info
    {
        const int depth = 1500;
        std::string sx;
        for (int i = 0; i < depth; ++i) sx += "(";
        sx += "leaf";
        for (int i = 0; i < depth; ++i) sx += ")";
        std::string smt = "(set-logic QF_LIA)\n(set-info :nested " + sx + ")\n(check-sat)\n";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    std::cout << "[PASS] test_deep_iterative_nesting\n";
    ++g_passed;
}

static void test_qualified_annot_match_and_recovery() {
    // Parametric datatype (par (T) ...), nested match, quoted keyword-like symbol |let|
    {
        std::string smt = R"(
            (set-logic ALL)
            (declare-datatype Pair (par (A B) ((mk (fst A) (snd B)))))
            (declare-fun |let| (Int) Int)
            (declare-const p (Pair Int Int))
            (assert (= (match p (((mk a b) (match p (((mk c d) (+ a d))))))) 10))
            (assert (= (fst p) 4))
            (assert (= (snd p) 6))
            (assert (= (|let| 1) 2))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    // Annotations (:named, :pattern, nested annotations inside pattern) and quantifier shadowing
    {
        std::string smt = R"(
            (set-logic UFLIA)
            (declare-fun f (Int) Int)
            (assert (! (forall ((x Int))
                          (! (= (f x) (let ((x (+ x 1))) x))
                             :pattern ((f x))))
                       :named ax1))
            (assert (= (f 5) 5))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt)) == "unsat");
    }

    // Error recovery inside let scope must unwind var_bindings_ cleanly via RAII StackGuard.
    {
        std::string smt = R"(
            (set-option :continue-on-error true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (let ((x 99)) (+ x :bad)))
            (assert (= x 1))
            (check-sat)
        )";
        std::string r = trim(run_smt2(smt));
        CHECK(r.find("(error") != std::string::npos);
        CHECK(r.rfind("sat") == r.size() - 3);
    }

    // Error recovery across parens inside strings, quoted symbols, comments, and nested errors.
    {
        std::string smt = R"(
            (set-option :continue-on-error true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (bad "paren ) inside str" |paren ) in sym| ; paren ) in comment
                :bad))
            (assert (()))
            (assert (= x 42))
            (check-sat)
        )";
        std::string r = trim(run_smt2(smt));
        CHECK(r.find("(error") != std::string::npos);
        CHECK(r.rfind("sat") == r.size() - 3);
    }

    // Standalone indexed/as identifiers and zero-arg app
    {
        std::string smt = R"(
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
            (assert (= a ((as const (Array (_ BitVec 8) (_ BitVec 8))) (_ bv5 8))))
            (assert (= (select a #x01) #x05))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    // Mutual datatypes via declare-datatypes
    {
        std::string smt = R"(
            (set-logic ALL)
            (declare-datatypes ((Even 0) (Odd 0))
                (((zero) (esucc (epred Odd)))
                 ((osucc (opred Even)))))
            (declare-const e Even)
            (assert (= e (esucc (osucc zero))))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    std::cout << "[PASS] test_qualified_annot_match_and_recovery\n";
    ++g_passed;
}

static void test_print_success_default_and_opt_in() {
    auto run_default = [](const std::string& smt) {
        SilentLogger log;
        helix::OptionMap opts(log, false);
        helix::HelixSolver solver(opts);
        std::ostringstream out;
        helix::SMTLIB2Parser parser(solver, opts, out);
        int rc = parser.parse_string(smt);
        CHECK(rc == 0);
        return trim(out.str());
    };

    CHECK(run_default("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 1))\n(check-sat)\n") == "sat");
    CHECK(run_default("(set-option :print-success true)\n(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 1))\n(check-sat)\n") ==
          "success\nsuccess\nsuccess\nsuccess\nsat");

    std::cout << "[PASS] test_print_success_default_and_opt_in\n";
    ++g_passed;
}

static void test_chc_define_fun_rec() {
    // 1. Int sum: safe (sum(n) >= 0) & unsafe (sum(n) = 6) + user relation get-model hides internal @rec_
    {
        std::string safe_sum = R"(
            (set-logic HORN)
            (define-fun-rec sum ((n Int)) Int
              (ite (<= n 0) 0 (+ n (sum (- n 1)))))
            (assert (forall ((n Int)) (=> (< (sum n) 0) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(safe_sum)) == "sat");

        std::string unsafe_sum = R"(
            (set-logic HORN)
            (define-fun-rec sum ((n Int)) Int
              (ite (<= n 0) 0 (+ n (sum (- n 1)))))
            (assert (forall ((n Int)) (=> (= (sum n) 6) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(unsafe_sum)) == "unsat");

        std::string sum_with_rel = R"(
            (set-logic HORN)
            (define-fun-rec sum ((n Int)) Int
              (ite (<= n 0) 0 (+ n (sum (- n 1)))))
            (declare-fun P (Int) Bool)
            (assert (forall ((n Int)) (=> (= n (sum 3)) (P n))))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
            (check-sat)
            (get-model)
        )";
        std::string out = trim(run_smt2(sum_with_rel));
        CHECK(out.rfind("sat\n", 0) == 0);
        CHECK(out.find("define-fun P") != std::string::npos);
        CHECK(out.find("@rec_") == std::string::npos);
    }

    // 2. Int fact: safe (fact(n) >= 1) & unsafe (fact(4) = 24)
    {
        std::string safe_fact = R"(
            (set-logic HORN)
            (define-fun-rec fact ((n Int)) Int
              (ite (<= n 0) 1 (* n (fact (- n 1)))))
            (assert (forall ((n Int)) (=> (< (fact n) 1) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(safe_fact)) == "sat");

        std::string unsafe_fact = R"(
            (set-logic HORN)
            (define-fun-rec fact ((n Int)) Int
              (ite (<= n 0) 1 (* n (fact (- n 1)))))
            (assert (=> (= (fact 4) 24) false))
            (check-sat)
        )";
        CHECK(trim(run_smt2(unsafe_fact)) == "unsat");
    }

    // 3. Nested recursive calls (McCarthy 91), nested ite inside expression, let, and define-fun expansion
    {
        std::string mc91 = R"(
            (set-logic HORN)
            (define-fun-rec mc91 ((n Int)) Int
              (ite (> n 100) (- n 10) (mc91 (mc91 (+ n 11)))))
            (assert (forall ((n Int)) (=> (and (<= n 100) (not (= (mc91 n) 91))) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mc91)) == "sat");

        std::string nested_ite_let = R"(
            (set-logic HORN)
            (define-fun dec ((x Int)) Int (- x 1))
            (define-fun-rec f ((n Int)) Int
              (+ 1 (ite (<= n 0) 0 (let ((p (f (dec n)))) p))))
            (assert (forall ((n Int)) (=> (< (f n) 1) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(nested_ite_let)) == "sat");
    }

    // 4. Mutual define-funs-rec Bool is_even / is_odd: safe & unsafe queries, plus or/and form
    {
        std::string mutual_disjoint = R"(
            (set-logic HORN)
            (define-funs-rec
              ((is_even ((n Int)) Bool)
               (is_odd ((n Int)) Bool))
              ((ite (<= n 0) true (is_odd (- n 1)))
               (ite (<= n 0) false (is_even (- n 1)))))
            (assert (forall ((n Int)) (=> (and (>= n 0) (is_even n) (is_odd n)) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mutual_disjoint)) == "sat");

        std::string mutual_shift = R"(
            (set-logic HORN)
            (define-funs-rec
              ((is_even ((n Int)) Bool)
               (is_odd ((n Int)) Bool))
              ((ite (<= n 0) true (is_odd (- n 1)))
               (ite (<= n 0) false (is_even (- n 1)))))
            (assert (forall ((n Int)) (=> (and (>= n 0) (is_even n) (not (is_odd (+ n 1)))) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mutual_shift)) == "sat");

        std::string mutual_safe_const = R"(
            (set-logic HORN)
            (define-funs-rec
              ((is_even ((n Int)) Bool)
               (is_odd ((n Int)) Bool))
              ((ite (<= n 0) true (is_odd (- n 1)))
               (ite (<= n 0) false (is_even (- n 1)))))
            (assert (=> (is_odd 4) false))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mutual_safe_const)) == "sat");

        std::string mutual_unsafe_const = R"(
            (set-logic HORN)
            (define-funs-rec
              ((is_even ((n Int)) Bool)
               (is_odd ((n Int)) Bool))
              ((ite (<= n 0) true (is_odd (- n 1)))
               (ite (<= n 0) false (is_even (- n 1)))))
            (assert (=> (is_even 4) false))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mutual_unsafe_const)) == "unsat");

        std::string mutual_unsafe_neg = R"(
            (set-logic HORN)
            (define-funs-rec
              ((is_even ((n Int)) Bool)
               (is_odd ((n Int)) Bool))
              ((ite (<= n 0) true (is_odd (- n 1)))
               (ite (<= n 0) false (is_even (- n 1)))))
            (assert (=> (not (is_odd 4)) false))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mutual_unsafe_neg)) == "unsat");

        std::string mutual_or_and = R"(
            (set-logic HORN)
            (define-funs-rec
              ((is_even ((n Int)) Bool)
               (is_odd ((n Int)) Bool))
              ((or (= n 0) (and (> n 0) (is_odd (- n 1))))
               (and (> n 0) (is_even (- n 1)))))
            (assert (=> (is_even 4) false))
            (check-sat)
        )";
        CHECK(trim(run_smt2(mutual_or_and)) == "unsat");
    }

    // 5. ADT len over List: safe & unsafe queries, plus BitVec and Real define-fun-rec
    {
        std::string adt_safe = R"(
            (set-logic HORN)
            (declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))
            (define-fun-rec len ((xs List)) Int
              (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
            (assert (forall ((xs List)) (=> (< (len xs) 0) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(adt_safe)) == "sat");

        std::string adt_unsafe = R"(
            (set-logic HORN)
            (declare-datatypes ((List 0)) (((nil) (cons (hd Int) (tl List)))))
            (define-fun-rec len ((xs List)) Int
              (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
            (assert (=> (= (len (cons 1 (cons 2 nil))) 2) false))
            (check-sat)
        )";
        CHECK(trim(run_smt2(adt_unsafe)) == "unsat");

        std::string bv_rec = R"(
            (set-logic HORN)
            (define-fun-rec bvdown ((x (_ BitVec 8))) (_ BitVec 8)
              (ite (= x #x00) #x00 (bvdown (bvsub x #x01))))
            (assert (forall ((x (_ BitVec 8))) (=> (not (= (bvdown x) #x00)) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(bv_rec)) == "sat");

        std::string real_rec = R"(
            (set-logic HORN)
            (define-fun-rec rsum ((x Real)) Real
              (ite (<= x 0.0) 0.0 (+ x (rsum (- x 1.0)))))
            (assert (forall ((x Real)) (=> (< (rsum x) 0.0) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(real_rec)) == "sat");
    }

    // 6. Base-case-less SCC soundness guard (direct ChcParser check + HORN check-sat never returns sat)
    {
        auto check_rejected = [](const std::string& script) {
            SilentLogger log;
            helix::OptionMap opts(log, false);
            opts.set(":print-success", false);
            opts.set(":produce-assertions", true);
            helix::HelixSolver hs(opts);
            std::ostringstream out;
            helix::SMTLIB2Parser parser(hs, opts, out);
            int rc = parser.parse_string(script);
            CHECK(rc == 0);
            auto pr = helix::chc::ChcParser::parse_assertions(
                hs.theory(), hs.get_assertions(), {}, hs.rec_fun_defs());
            CHECK(!pr.ok);
            CHECK(pr.error.find("base case") != std::string::npos);
            CHECK(hs.check_sat() == helix::LBool::UNKNOWN);
        };

        check_rejected(R"(
            (set-logic HORN)
            (define-fun-rec loop ((x Int)) Int (loop x))
            (assert (forall ((x Int)) (=> (= (loop x) 0) false)))
        )");

        check_rejected(R"(
            (set-logic HORN)
            (define-funs-rec
              ((f ((x Int)) Int) (g ((x Int)) Int))
              ((g x) (f x)))
            (assert (forall ((x Int)) (=> (= (f x) 0) false)))
        )");

        check_rejected(R"(
            (set-logic HORN)
            (define-fun-rec dead ((x Int)) Int (ite (= 0 1) 0 (dead x)))
            (assert (forall ((x Int)) (=> (= (dead x) 0) false)))
        )");
    }

    // 7. Non-HORN SMT regression: define-fun-rec / define-funs-rec still assert standard axioms
    {
        std::string non_horn_int = R"(
            (set-logic ALL)
            (define-fun-rec f ((x Int)) Int (ite (<= x 0) 0 (+ x (f (- x 1)))))
            (assert (not (= (f 3) 6)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(non_horn_int)) == "unsat");

        std::string non_horn_mutual = R"(
            (set-logic UFLIA)
            (define-funs-rec
              ((ev ((x Int)) Bool) (od ((x Int)) Bool))
              ((ite (<= x 0) true (od (- x 1)))
               (ite (<= x 0) false (ev (- x 1)))))
            (assert (not (ev 2)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(non_horn_mutual)) == "unsat");
    }

    std::cout << "[PASS] test_chc_define_fun_rec\n";
    ++g_passed;
}

static void test_native_fixedpoint_syntax() {
    // 1. Bare 0-ary rel query: safe (unsat) + get-model prints verified invariant
    {
        std::string smt = R"(
            (declare-rel Inv (Int) :print-certificate true)
            (declare-rel Bad ())
            (declare-var x Int)
            (rule (Inv 0) init)
            (rule (=> (and (Inv x) (< x 100)) (Inv (+ x 1))) step)
            (rule (=> (and (Inv x) (< x 0)) Bad) err)
            (query Bad :print-answer true)
            (get-model)
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out.rfind("unsat\n", 0) == 0);
        CHECK(out.find("define-fun Inv") != std::string::npos);
        CHECK(out.find("define-fun Bad") != std::string::npos);
    }

    // 2. Bare 0-ary rel query: unsafe (sat) and get-model rejects cleanly
    {
        std::string smt = R"(
            (set-option :continue-on-error true)
            (declare-rel Inv (Int))
            (declare-rel Bad ())
            (declare-var x Int)
            (rule (Inv 0))
            (rule (=> (Inv x) (Inv (+ x 1))))
            (rule (=> (and (Inv x) (= x 4)) Bad))
            (query Bad)
            (get-model)
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out.rfind("sat\n", 0) == 0);
        CHECK(out.find("(error \"No model available\")") != std::string::npos);
    }

    // 3. Bare k-ary rel query (reachable sat & unreachable unsat)
    {
        std::string sat_k = R"(
            (declare-rel P (Int Int))
            (declare-var a Int)
            (declare-var b Int)
            (rule (P 1 2))
            (query P)
        )";
        CHECK(trim(run_smt2(sat_k)) == "sat");

        std::string unsat_k = R"(
            (declare-rel P (Int Int))
            (declare-var a Int)
            (declare-var b Int)
            (rule (=> (P a b) (P (+ a 1) (+ b 1))))
            (query P)
        )";
        CHECK(trim(run_smt2(unsat_k)) == "unsat");
    }

    // 4. Formula query wrapping free fp_vars + unused declare-var + let/forall shadowing
    {
        std::string smt = R"(
            (declare-rel P (Int))
            (declare-var x Int)
            (declare-var unused Int)
            (rule (let ((x 0)) (P x)))
            (rule (=> (and (P x) (< x 10)) (P (+ x 1))))
            (query (and (P x) (< x 0)))
            (get-model)
            (query (and (P x) (= x 5)))
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out.rfind("unsat\n", 0) == 0);
        CHECK(out.find("define-fun P") != std::string::npos);
        CHECK(out.rfind("\nsat") == out.size() - 4);
    }

    // 5. declare-var does not pollute declare-const
    {
        std::string smt = R"(
            (declare-var fp_only Int)
            (assert (= fp_only 5))
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out.find("(error") != std::string::npos);
    }

    // 6. push/pop scoping of declare-rel, declare-var, and rule
    {
        std::string smt = R"(
            (declare-rel P (Int))
            (declare-var x Int)
            (rule (P 0))
            (rule (=> (P x) (P (+ x 1))))
            (query (and (P x) (< x 0)))
            (push 1)
            (declare-var y Int)
            (rule (P (- 3)))
            (query (and (P y) (< y 0)))
            (pop 1)
            (query (and (P x) (< x 0)))
        )";
        CHECK(trim(run_smt2(smt)) == "unsat\nsat\nunsat");

        std::string pop_rollback = R"(
            (set-option :continue-on-error true)
            (declare-rel P (Int))
            (push 1)
            (declare-rel Q (Int))
            (declare-var y Int)
            (rule (Q 0))
            (query Q)
            (pop 1)
            (query Q)
            (rule (P y))
        )";
        std::string out = trim(run_smt2(pop_rollback));
        CHECK(out.rfind("sat\n", 0) == 0);
        CHECK(out.find("Unknown function symbol: Q") != std::string::npos);
        CHECK(out.find("Unknown function symbol: y") != std::string::npos);
    }

    // 7. Combined define-fun-rec + Fixedpoint query + get-model omits @rec_
    {
        std::string smt = R"(
            (define-fun-rec sum ((n Int)) Int (ite (<= n 0) 0 (+ n (sum (- n 1)))))
            (declare-rel Bad ())
            (declare-var n Int)
            (rule (=> (< (sum n) 0) Bad))
            (query Bad)
            (get-model)
            (query (= (sum 3) 6))
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out.rfind("unsat\n", 0) == 0);
        CHECK(out.find("define-fun Bad") != std::string::npos);
        CHECK(out.find("@rec_") == std::string::npos);
        CHECK(out.rfind("\nsat") == out.size() - 4);
    }

    // 8. Relation-free existential formula queries (both satisfiable/reachable and unsatisfiable)
    {
        std::string rel_free_sat = R"(
            (declare-rel P (Int))
            (declare-var x Int)
            (rule (P 0))
            (query (= x 0))
        )";
        CHECK(trim(run_smt2(rel_free_sat)) == "sat");

        std::string rel_free_unsat = R"(
            (declare-rel P (Int))
            (declare-var x Int)
            (rule (P 0))
            (query (and (= x 0) (= x 1)))
        )";
        CHECK(trim(run_smt2(rel_free_unsat)) == "unsat");

        std::string rel_free_nested_ex = R"(
            (declare-rel P (Int))
            (declare-var x Int)
            (rule (P 0))
            (query (exists ((y Int)) (and (= x 2) (= y (+ x 1)))))
        )";
        CHECK(trim(run_smt2(rel_free_nested_ex)) == "sat");
    }

    // 9. SMTLIB2Parser::had_error() tracks errors even under :continue-on-error true
    {
        SilentLogger log;
        helix::OptionMap opts(log, false);
        opts.set(":print-success", false);
        helix::HelixSolver hs(opts);
        std::ostringstream out;
        helix::SMTLIB2Parser parser(hs, opts, out);
        parser.set_ignore_check(true);
        int rc = parser.parse_string(
            "(set-option :continue-on-error true)\n"
            "(declare-rel P (Int))\n"
            "(rule (P unknown_var))\n");
        CHECK(rc == 0);
        CHECK(parser.had_error());
    }

    // 10. HORN polarity (sat=safe, unsat=unsafe) remains unchanged
    {
        std::string horn_safe = R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(horn_safe)) == "sat");

        std::string horn_unsafe = R"(
            (set-logic HORN)
            (declare-fun P (Int) Bool)
            (assert (P 0))
            (assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
            (assert (forall ((x Int)) (=> (and (P x) (= x 2)) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(horn_unsafe)) == "unsat");
    }

    std::cout << "[PASS] test_native_fixedpoint_syntax\n";
    ++g_passed;
}

static void test_legacy_declare_datatypes() {
    // 1. Legacy 2.0 monomorphic List with unparenthesized nullary ctor in Fixedpoint & HORN
    {
        std::string fp_list = R"(
            (declare-datatypes () ((MyList nil (cons (hd Int) (tl MyList)))))
            (declare-rel R (MyList Int))
            (declare-rel Bad ())
            (declare-var xs MyList)
            (declare-var n Int)
            (rule (R nil 0))
            (rule (=> (R xs n) (R (cons 1 xs) (+ n 1))))
            (rule (=> (and (R xs n) (< n 0)) Bad))
            (query Bad)
        )";
        CHECK(trim(run_smt2(fp_list)) == "unsat");

        std::string horn_len = R"(
            (set-logic HORN)
            (declare-datatypes () ((List nil (cons (hd Int) (tl List)))))
            (define-fun-rec len ((xs List)) Int
              (match xs ((nil 0) ((cons h t) (+ 1 (len t))))))
            (assert (forall ((xs List)) (=> (< (len xs) 0) false)))
            (check-sat)
        )";
        CHECK(trim(run_smt2(horn_len)) == "sat");
    }

    // 2. Legacy 2.0 mutual datatypes + parametric datatypes alongside 2.6 syntax
    {
        std::string smt = R"(
            (set-logic ALL)
            (declare-datatypes () ((Even zero (esucc (epred Odd))) (Odd (osucc (opred Even)))))
            (declare-datatypes (T) ((MyBox (mk_box (unbox T)))))
            (declare-datatypes ((Opt 0)) (((none) (some (val Int)))))
            (declare-const e Even)
            (declare-const b (MyBox Int))
            (declare-const o Opt)
            (assert (= e (esucc (osucc zero))))
            (assert (= (unbox b) 42))
            (assert (= o (some 7)))
            (assert (= (val o) 7))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt)) == "sat");
    }

    std::cout << "[PASS] test_legacy_declare_datatypes\n";
    ++g_passed;
}

static void test_model_diagnostics() {
    auto count_substr = [](const std::string& s, const std::string& needle) -> size_t {
        size_t n = 0, pos = 0;
        while ((pos = s.find(needle, pos)) != std::string::npos) {
            ++n;
            pos += needle.size();
        }
        return n;
    };

    // 1. block-model (:literals, :values) and block-model-values full LIA enumeration
    {
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (or (= x 4) (= x 5) (= x 6) (= x 7)))
            (check-sat)
            (block-model :literals)
            (check-sat)
            (block-model :values)
            (check-sat)
            (block-model-values ((+ x 1)))
            (check-sat)
            (block-model :values)
            (check-sat)
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out == "sat\nsat\nsat\nsat\nunsat");
    }

    // 2. block-model :literals on compound Bool connectives (ite, xor, =>, distinct)
    //    plus push/pop scoping and model invalidation after block-model
    {
        std::string smt = R"(
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const a Bool)
            (declare-const b Bool)
            (declare-const x Int)
            (assert (ite a (= x 1) (= x 2)))
            (assert (=> b (= x 1)))
            (assert (xor a b))
            (push 1)
            (check-sat)
            (block-model :literals)
            (check-sat)
            (pop 1)
            (check-sat)
        )";
        // Only (a=true, b=false, x=1) satisfies all 3: (a=false, b=true) demands both x=2 and x=1.
        // Inside push: blocking its literals yields unsat; after pop: blocker is removed -> sat!
        std::string out = trim(run_smt2(smt));
        CHECK(out == "sat\nunsat\nsat");
    }

    // 3. block-model invalidates current model (subsequent get-value / get-model must error)
    {
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :continue-on-error true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (= x 0))
            (check-sat)
            (block-model :values)
            (get-value (x))
        )";
        std::string out = run_smt2(smt);
        CHECK(out.find("sat\n") != std::string::npos);
        CHECK(out.find("error") != std::string::npos);
    }

    // 4. block-model :values on QF_UF uninterpreted sort (non-closed @k domain elements)
    //    3 elements have exactly Bell(3) = 5 equivalence-class partitions!
    {
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-check-mode true)
            (set-logic QF_UF)
            (declare-sort U 0)
            (declare-const a U)
            (declare-const b U)
            (declare-const c U)
            (assert (or (= a b) (not (= a b))))
            (assert (or (= b c) (not (= b c))))
            (check-sat) (block-model :values)
            (check-sat) (block-model :values)
            (check-sat) (block-model :values)
            (check-sat) (block-model :values)
            (check-sat) (block-model :values)
            (check-sat)
        )";
        std::string out = trim(run_smt2(smt));
        CHECK(out == "sat\nsat\nsat\nsat\nsat\nunsat");
    }

    // 5. block-model-values on QF_BV and QF_S
    {
        std::string smt_bv = R"(
            (set-option :produce-models true)
            (set-logic QF_BV)
            (declare-const x (_ BitVec 2))
            (assert (bvule x #b01))
            (check-sat) (block-model-values (x))
            (check-sat) (block-model-values (x))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt_bv)) == "sat\nsat\nunsat");

        std::string smt_str = R"(
            (set-option :produce-models true)
            (set-logic QF_S)
            (declare-const s String)
            (assert (or (= s "a") (= s "b")))
            (check-sat) (block-model-values (s))
            (check-sat) (block-model-values (s))
            (check-sat)
        )";
        CHECK(trim(run_smt2(smt_str)) == "sat\nsat\nunsat");
    }

    // 6. :model-cores simple (disjunctive relevance + constant UF + singular/absorbing args)
    {
        std::string smt = R"(
            (set-option :produce-models true)
            (set-option :model-cores simple)
            (set-logic QF_UFLIA)
            (declare-fun x () Int)
            (declare-fun y () Int)
            (declare-fun z () Int)
            (declare-fun w () Int)
            (declare-fun f (Int) Int)
            (assert (= (f x) 0))
            (assert (or (> z 5) (> y 5)))
            (assert (= (* 0 w) 0))
            (check-sat)
            (get-model)
        )";
        std::string out = run_smt2(smt);
        CHECK(out.find("sat\n") == 0);
        // Constant f(x)=0 drops x, disjunctive (or (> z 5) (> y 5)) drops one of y/z, (* 0 w) drops w!
        CHECK(count_substr(out, "(define-fun ") == 2);
        CHECK(out.find("define-fun w ") == std::string::npos);
        CHECK(out.find("define-fun x ") == std::string::npos);
    }

    // 7. :model-cores non-implied on linear & BV chains + explicit (get-model-core)
    {
        std::string smt_lia = R"(
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-fun x () Int)
            (declare-fun y () Int)
            (declare-fun z () Int)
            (declare-fun w () Int)
            (declare-fun u () Int)
            (declare-fun v () Int)
            (assert (and (= x y) (= y z) (= y w) (= (+ u 1) w)))
            (check-sat)
            (get-model-core :simple)
            (get-model-core :non-implied)
        )";
        std::string out = run_smt2(smt_lia);
        CHECK(out.find("sat\n") == 0);
        // simple keeps 5 (drops unused v); non-implied keeps only 1! Total = 6 define-funs.
        CHECK(count_substr(out, "(define-fun ") == 6);

        std::string smt_bv = R"(
            (set-option :produce-models true)
            (set-option :model-cores non-implied)
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (declare-const b (_ BitVec 8))
            (declare-const c (_ BitVec 8))
            (declare-const unused (_ BitVec 8))
            (assert (= (bvadd a #x01) b))
            (assert (= (bvxor b #x0f) c))
            (check-sat)
            (get-model)
        )";
        std::string out_bv = run_smt2(smt_bv);
        CHECK(out_bv.find("sat\n") == 0);
        CHECK(count_substr(out_bv, "(define-fun ") == 1);
    }

    // 8. get-timeout-core: empty -> sat, satisfiable -> sat + follow-up get-model,
    //    unsat -> minimal core (:named and :print-cores-full), assuming mode, and real timeout!
    {
        // 8a. Empty assertions -> sat
        CHECK(trim(run_smt2("(set-logic ALL)\n(get-timeout-core)\n")) == "sat");

        // 8b. Satisfiable + immediate get-model & get-value
        std::string tc_sat = R"(
            (set-option :produce-models true)
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (> x 10))
            (get-timeout-core)
            (get-model)
            (get-value ((> x 10)))
        )";
        std::string out_sat = run_smt2(tc_sat);
        CHECK(out_sat.find("sat\n") == 0);
        CHECK(out_sat.find("define-fun x") != std::string::npos);
        CHECK(out_sat.find("true)") != std::string::npos);

        // 8c. Unsat with irrelevant assertions -> isolates minimal :named core
        std::string tc_unsat = R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (assert (! (> x 0) :named a1))
            (assert (! (< y 0) :named a2))
            (assert (! false :named a3))
            (get-timeout-core)
        )";
        CHECK(trim(run_smt2(tc_unsat)) == "unsat\n(\na3\n)");

        // 8d. get-timeout-core-assuming with :print-cores-full true
        std::string tc_assump = R"(
            (set-option :print-cores-full true)
            (set-logic QF_UF)
            (declare-const A Bool)
            (declare-const B Bool)
            (assert A)
            (get-timeout-core-assuming (B (not A)))
        )";
        CHECK(trim(run_smt2(tc_assump)) == "unsat\n(\n(not A)\n)");

        // 8e. Genuine hard NIA timeout isolated from irrelevant easy assertions
        std::string tc_to = R"(
            (set-option :timeout-core-timeout 120)
            (set-logic QF_NIA)
            (declare-const a Int)
            (declare-const b Int)
            (declare-const p Int)
            (declare-const q Int)
            (assert (! (> a 0) :named easy1))
            (assert (! (< b 10) :named easy2))
            (assert (! (and (> p 1) (> q 1) (= (* p q) 1000000007)) :named hard_prime))
            (get-timeout-core)
        )";
        std::string out_to = trim(run_smt2(tc_to));
        CHECK(out_to == "unknown\n(\nhard_prime\n)");
    }

    std::cout << "[PASS] test_model_diagnostics\n";
    ++g_passed;
}

namespace {

// Lightweight mock Script recording all SyGuS, abduction, and find-synth commands
// for standalone parser testing without invoking any synthesis backend.
class RecordingSygusScript final : public helix::Script {
public:
    explicit RecordingSygusScript(helix::OptionMap& opts) : options_(opts) {}

    struct RecordedSynthFun {
        std::string name;
        std::vector<helix::TermVariable*> params;
        helix::Sort* ret_sort = nullptr;
        bool is_inv = false;
        std::optional<helix::sygus::SygusGrammar> grammar;
    };
    struct RecordedInvConstraint {
        helix::FunctionSymbol* inv = nullptr;
        helix::FunctionSymbol* pre = nullptr;
        helix::FunctionSymbol* trans = nullptr;
        helix::FunctionSymbol* post = nullptr;
    };
    struct RecordedAbduct {
        std::string name;
        helix::Term* goal = nullptr;
        std::optional<helix::sygus::SygusGrammar> grammar;
    };
    struct RecordedFindSynth {
        std::string target;
        std::optional<helix::sygus::SygusGrammar> grammar;
    };

    std::vector<RecordedSynthFun> synth_funs;
    std::vector<helix::TermVariable*> sygus_vars;
    std::vector<helix::Term*> constraints;
    std::vector<helix::Term*> assumes;
    std::vector<RecordedInvConstraint> inv_constraints;
    std::vector<std::pair<std::string, bool>> features;
    std::vector<RecordedAbduct> abducts;
    std::vector<RecordedFindSynth> find_synths;
    int check_synth_calls = 0;
    int check_synth_next_calls = 0;
    int get_abduct_next_calls = 0;
    int find_synth_next_calls = 0;

    std::deque<helix::SynthResult> next_synth_results;
    std::deque<helix::AbductResult> next_abduct_results;
    std::deque<helix::Term*> next_find_synth_results;
    bool reject_unknown_features = false;

    helix::Theory& theory() override { return theory_; }
    void set_logic(const std::string& logic) override {
        theory_.set_logic(helix::Logics::value_of(logic));
    }
    void set_option(std::string_view opt, const helix::OptionValue& value) override {
        options_.set(opt, value);
    }
    helix::OptionValue get_option(std::string_view opt) const override {
        return options_.get(opt);
    }
    void set_info(std::string_view, const std::string&) override {}
    std::string get_info(std::string_view) const override { return "unsupported"; }
    void declare_sort(std::string_view sort, uint32_t arity) override {
        theory_.declare_sort(sort, arity);
    }
    void define_sort(std::string_view sort, std::span<helix::Sort* const> params,
                     helix::Sort* def) override {
        theory_.define_sort(sort, params, def);
    }
    void declare_datatypes(const std::vector<helix::Theory::RawDatatypeDecl>& decls) override {
        theory_.declare_datatypes(decls);
    }
    void declare_fun(std::string_view fun, std::span<helix::Sort* const> param_sorts,
                     helix::Sort* result_sort) override {
        theory_.declare_fun(fun, param_sorts, result_sort);
    }
    void define_fun(std::string_view fun, std::span<helix::TermVariable* const> params,
                    helix::Sort* result_sort, helix::Term* definition) override {
        theory_.define_fun(fun, params, result_sort, definition);
    }
    void push(uint32_t levels = 1) override {
        for (uint32_t i = 0; i < levels; ++i) theory_.push();
    }
    void pop(uint32_t levels = 1) override {
        for (uint32_t i = 0; i < levels; ++i) theory_.pop();
    }
    helix::LBool assert_term(helix::Term* term) override {
        assertions_.push_back(term);
        return helix::LBool::UNKNOWN;
    }
    helix::LBool check_sat() override { return helix::LBool::UNKNOWN; }
    helix::LBool check_sat_assuming(std::span<helix::Term* const>) override {
        return helix::LBool::UNKNOWN;
    }
    std::vector<helix::Term*> get_assertions() const override { return assertions_; }
    helix::Term* get_proof() override { return nullptr; }
    std::vector<helix::Term*> get_unsat_core() override { return {}; }
    std::vector<helix::Term*> get_unsat_assumptions() override { return {}; }
    std::vector<helix::GetValueResult> get_value(std::span<helix::Term* const>) override {
        return {};
    }
    std::vector<std::pair<std::string, bool>> get_assignment() override { return {}; }
    std::string get_model_string() override { return "()"; }
    std::vector<helix::Term*> get_interpolants(std::span<helix::Term* const>,
                                               std::span<const int>) override {
        return {};
    }
    helix::Term* simplify(helix::Term* term) override { return term; }
    std::vector<std::vector<helix::Term*>> check_all_sat(std::span<helix::Term* const>) override {
        return {};
    }
    std::vector<std::vector<helix::Term*>> find_implied_equality(
        std::span<helix::Term* const>, std::span<helix::Term* const>) override {
        return {};
    }
    void reset() override {
        theory_.reset();
        assertions_.clear();
        named_.clear();
    }
    void reset_assertions() override { assertions_.clear(); }
    void register_named_term(std::string_view name, helix::Term* term) override {
        named_[std::string(name)] = term;
    }
    helix::Term* lookup_named_term(std::string_view name) const override {
        auto it = named_.find(std::string(name));
        return (it != named_.end()) ? it->second : nullptr;
    }
    void register_pattern(helix::Term*, const std::vector<std::vector<helix::Term*>>&) override {}

    // SyGuS / Abduct / FindSynth overrides
    void synth_fun(std::string_view name,
                   std::span<helix::TermVariable* const> params,
                   helix::Sort* ret_sort,
                   const helix::sygus::SygusGrammar* grammar = nullptr) override {
        std::vector<helix::Sort*> ps;
        ps.reserve(params.size());
        for (helix::TermVariable* v : params) ps.push_back(v->sort());
        theory_.declare_fun(name, ps, ret_sort);
        RecordedSynthFun rec;
        rec.name = std::string(name);
        rec.params.assign(params.begin(), params.end());
        rec.ret_sort = ret_sort;
        rec.is_inv = false;
        if (grammar) rec.grammar = *grammar;
        synth_funs.push_back(std::move(rec));
    }
    void synth_inv(std::string_view name,
                   std::span<helix::TermVariable* const> params,
                   const helix::sygus::SygusGrammar* grammar = nullptr) override {
        std::vector<helix::Sort*> ps;
        ps.reserve(params.size());
        for (helix::TermVariable* v : params) ps.push_back(v->sort());
        theory_.declare_fun(name, ps, theory_.bool_sort());
        RecordedSynthFun rec;
        rec.name = std::string(name);
        rec.params.assign(params.begin(), params.end());
        rec.ret_sort = theory_.bool_sort();
        rec.is_inv = true;
        if (grammar) rec.grammar = *grammar;
        synth_funs.push_back(std::move(rec));
    }
    void declare_sygus_var(helix::TermVariable* var) override {
        sygus_vars.push_back(var);
    }
    void add_sygus_constraint(helix::Term* constraint) override {
        constraints.push_back(constraint);
    }
    void add_sygus_assume(helix::Term* assumption) override {
        assumes.push_back(assumption);
    }
    void add_inv_constraint(helix::FunctionSymbol* inv_fn,
                            helix::FunctionSymbol* pre_fn,
                            helix::FunctionSymbol* trans_fn,
                            helix::FunctionSymbol* post_fn) override {
        inv_constraints.push_back({inv_fn, pre_fn, trans_fn, post_fn});
    }
    helix::SynthResult check_synth() override {
        ++check_synth_calls;
        if (!next_synth_results.empty()) {
            auto r = std::move(next_synth_results.front());
            next_synth_results.pop_front();
            return r;
        }
        return {helix::SynthStatus::UNKNOWN, {}};
    }
    helix::SynthResult check_synth_next() override {
        ++check_synth_next_calls;
        if (!next_synth_results.empty()) {
            auto r = std::move(next_synth_results.front());
            next_synth_results.pop_front();
            return r;
        }
        return {helix::SynthStatus::NO_SOLUTION, {}};
    }
    void set_sygus_feature(std::string_view feature, bool enabled) override {
        if (reject_unknown_features && feature == ":oracles") {
            throw helix::UnsupportedOperationException("oracles unsupported");
        }
        features.emplace_back(std::string(feature), enabled);
    }
    helix::AbductResult get_abduct(std::string_view name,
                                   helix::Term* goal,
                                   const helix::sygus::SygusGrammar* grammar = nullptr) override {
        RecordedAbduct rec;
        rec.name = std::string(name);
        rec.goal = goal;
        if (grammar) rec.grammar = *grammar;
        abducts.push_back(std::move(rec));
        if (!next_abduct_results.empty()) {
            auto r = std::move(next_abduct_results.front());
            next_abduct_results.pop_front();
            return r;
        }
        return {helix::LBool::UNKNOWN, std::string(name), nullptr};
    }
    helix::AbductResult get_abduct_next() override {
        ++get_abduct_next_calls;
        if (!next_abduct_results.empty()) {
            auto r = std::move(next_abduct_results.front());
            next_abduct_results.pop_front();
            return r;
        }
        return {helix::LBool::UNSAT, "", nullptr};
    }
    helix::Term* find_synth(std::string_view target,
                            const helix::sygus::SygusGrammar* grammar = nullptr) override {
        RecordedFindSynth rec;
        rec.target = std::string(target);
        if (grammar) rec.grammar = *grammar;
        find_synths.push_back(std::move(rec));
        if (!next_find_synth_results.empty()) {
            auto* r = next_find_synth_results.front();
            next_find_synth_results.pop_front();
            return r;
        }
        return nullptr;
    }
    helix::Term* find_synth_next() override {
        ++find_synth_next_calls;
        if (!next_find_synth_results.empty()) {
            auto* r = next_find_synth_results.front();
            next_find_synth_results.pop_front();
            return r;
        }
        return nullptr;
    }

private:
    helix::OptionMap& options_;
    helix::Theory theory_;
    std::vector<helix::Term*> assertions_;
    std::unordered_map<std::string, helix::Term*> named_;
};

} // namespace

static void test_sygus_abduct_find_synth_parser() {
    using namespace helix;
    using namespace helix::sygus;

    // 1. SyGuS-IF 2.1 two-list grammar: meta-rules, chain rules, OP_APP, compound templates
    //    with repeated nonterminal slots, placeholder disjointness, assume/constraint,
    //    set-feature, and check-synth / check-synth-next output formatting.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        RecordingSygusScript rec(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);
        CHECK(!parser.sygus_mode());

        std::string script = R"(
            (set-logic LIA)
            (set-feature :grammars true)
            (synth-fun max2 ((x Int) (y Int)) Int
              ((Start Int) (B Bool) (Sub Int))
              ((Start Int (0 1 (- 1) Sub
                           (Constant Int)
                           (Variable Int)
                           (InputVariable Int)
                           (+ Start Start)
                           (+ (* 2 Start) Start)
                           (+ x 1)
                           (ite B Start Start)))
               (B Bool (true false (<= Start Start) (and B B)))
               (Sub Int ((LocalVariable Int) 7))))
            (declare-var x Int)
            (declare-var y Int)
            (assume (>= x 0))
            (constraint (>= (max2 x y) x))
            (constraint (>= (max2 x y) y))
        )";
        int rc = parser.parse_string(script);
        CHECK(rc == 0);
        CHECK(!parser.had_error());
        CHECK(parser.sygus_mode());

        CHECK(rec.features.size() == 1);
        CHECK(rec.features[0].first == ":grammars" && rec.features[0].second == true);
        CHECK(rec.synth_funs.size() == 1);
        CHECK(rec.synth_funs[0].name == "max2");
        CHECK(!rec.synth_funs[0].is_inv);
        CHECK(rec.synth_funs[0].params.size() == 2);
        CHECK(rec.synth_funs[0].ret_sort->is_int_sort());
        CHECK(rec.synth_funs[0].grammar.has_value());

        const SygusGrammar& g = *rec.synth_funs[0].grammar;
        CHECK(g.formal_params.size() == 2);
        CHECK(g.num_nonterminals() == 3);
        CHECK(g.start_nt == 0);
        CHECK(g.nt(0).name == "Start");
        CHECK(g.nt(1).name == "B");
        CHECK(g.nt(2).name == "Sub");
        CHECK(g.is_well_founded());
        CHECK(g.has_ite());
        CHECK(g.has_bool_connectives());

        // Count rule kinds in Start:
        //   0, 1, (- 1) -> 3 CONSTANT
        //   Sub -> 1 TEMPLATE_TERM (chain rule: 1 slot -> Sub)
        //   (Constant Int) -> 1 ANY_CONSTANT
        //   (Variable Int) + (InputVariable Int) -> 4 VAR (x, y twice)
        //   (+ Start Start), (ite B Start Start) -> 2 OP_APP
        //   (+ (* 2 Start) Start) -> 1 TEMPLATE_TERM with 2 DISTINCT slots -> {0, 0}
        //   (+ x 1) -> 1 TEMPLATE_TERM with 0 slots
        size_t n_const = 0, n_any = 0, n_var = 0, n_op = 0, n_tmpl = 0;
        const GrammarRule* double_start_rule = nullptr;
        const GrammarRule* chain_rule = nullptr;
        const GrammarRule* zero_slot_tmpl = nullptr;
        for (const auto& r : g.nt(0).rules) {
            if (r.kind == GrammarRule::Kind::CONSTANT) ++n_const;
            else if (r.kind == GrammarRule::Kind::ANY_CONSTANT) ++n_any;
            else if (r.kind == GrammarRule::Kind::VAR) ++n_var;
            else if (r.kind == GrammarRule::Kind::OP_APP) ++n_op;
            else if (r.kind == GrammarRule::Kind::TEMPLATE_TERM) {
                ++n_tmpl;
                if (r.template_slots.size() == 2) double_start_rule = &r;
                else if (r.template_slots.size() == 1 && r.payload == r.template_slots[0]) {
                    chain_rule = &r;
                } else if (r.template_slots.empty()) {
                    zero_slot_tmpl = &r;
                }
            }
        }
        CHECK(n_const == 3);
        CHECK(n_any == 1);
        CHECK(n_var == 4);
        CHECK(n_op == 2);
        CHECK(n_tmpl == 3);
        CHECK(chain_rule != nullptr && chain_rule->arg_nts.size() == 1 && chain_rule->arg_nts[0] == 2);
        CHECK(zero_slot_tmpl != nullptr && zero_slot_tmpl->arg_nts.empty());
        CHECK(double_start_rule != nullptr);
        CHECK(double_start_rule->arg_nts.size() == 2);
        CHECK(double_start_rule->arg_nts[0] == 0 && double_start_rule->arg_nts[1] == 0);
        // Crucial: the two occurrences of Start must have DISTINCT slot TermVariables,
        // and neither may collide with formal_params or declare-var!
        CHECK(double_start_rule->template_slots[0] != double_start_rule->template_slots[1]);
        for (TermVariable* slot : double_start_rule->template_slots) {
            for (TermVariable* fp : g.formal_params) CHECK(slot != fp);
            for (TermVariable* dv : rec.sygus_vars) CHECK(slot != dv);
        }
        // Instantiating (+ (* 2 Start) Start) with (x, y) must yield (+ (* 2 x) y)!
        Term* children[2] = {g.formal_params[0], g.formal_params[1]};
        Term* inst = SygusGrammar::instantiate_rule(rec.theory(), *double_start_rule, children);
        CHECK(inst != nullptr);
        CHECK(inst->to_string() == "(+ (* 2 x) y)");

        // LocalVariable expanded to x, y in Sub plus constant 7
        CHECK(g.nt(2).rules.size() == 3);

        // declare-var, assume, constraint recorded
        CHECK(rec.sygus_vars.size() == 2);
        CHECK(rec.assumes.size() == 1);
        CHECK(rec.constraints.size() == 2);

        // Test check-synth & check-synth-next output formatting for SOLUTION, NO_SOLUTION, UNKNOWN
        Theory& th = rec.theory();
        TermVariable* px = rec.synth_funs[0].params[0];
        TermVariable* py = rec.synth_funs[0].params[1];
        Term* ge_args[2] = {px, py};
        Term* ge = th.term(">=", ge_args);
        Term* ite_body = th.mk_ite(ge, px, py);

        rec.next_synth_results.push_back(
            {SynthStatus::SOLUTION, {{"max2", {px, py}, th.int_sort(), ite_body}}});
        rec.next_synth_results.push_back({SynthStatus::NO_SOLUTION, {}});
        rec.next_synth_results.push_back({SynthStatus::UNKNOWN, {}});

        out.str("");
        out.clear();
        rc = parser.parse_string("(check-synth)\n(check-synth-next)\n(check-synth-next)\n");
        CHECK(rc == 0);
        CHECK(rec.check_synth_calls == 1);
        CHECK(rec.check_synth_next_calls == 2);
        std::string expected_out =
            "(\n(define-fun max2 ((x Int) (y Int)) Int (ite (>= x y) x y))\n)\n"
            "infeasible\n"
            "fail\n";
        CHECK(out.str() == expected_out);
    }

    // 2. Legacy SyGuS 1.0 single-list grammar (with forward NT ref), unindexed (BitVec w),
    //    signed numerals (-1, -42, -2.5), declare-primed-var, and strict SMT-LIB rejection
    //    when sygus_mode is false.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        RecordingSygusScript rec(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);

        // Verify strict SMT-LIB mode rejects (BitVec 4) and -1 before sygus_mode is active
        {
            SilentLogger log2;
            OptionMap opts2(log2, false);
            opts2.set(":print-success", false);
            opts2.set(":continue-on-error", true);
            RecordingSygusScript rec2(opts2);
            std::ostringstream out2;
            SMTLIB2Parser strict_p(rec2, opts2, out2);
            strict_p.parse_string("(set-logic ALL)\n(declare-const b (BitVec 4))\n"
                                  "(declare-const k Int)\n(assert (= k -1))\n");
            CHECK(strict_p.had_error());
            CHECK(out2.str().find("(error") != std::string::npos);
        }

        parser.set_sygus_mode(true);
        std::string sygus1 = R"(
            (set-logic ALL)
            (declare-primed-var s Int)
            (synth-fun f ((a (BitVec 4)) (b (BitVec 4))) (BitVec 4)
              ((Start (BitVec 4) ((Variable (BitVec 4)) (Constant (BitVec 4))
                                  (ite Cond Start Start)
                                  (bvadd Start Start)))
               (Cond Bool ((= Start Start)))))
            (synth-fun g ((x Int)) Int
              ((Start Int (x -1 -42 (+ Start Start)))))
            (declare-const arr (Array (BitVec 4) (BitVec 4)))
            (declare-var z (BitVec 4))
            (constraint (= s! (+ s -1)))
            (constraint (= (g -42) -1))
            (constraint (= (f z z) (select arr z)))
        )";
        int rc = parser.parse_string(sygus1);
        CHECK(rc == 0);
        CHECK(!parser.had_error());
        CHECK(rec.sygus_vars.size() == 3); // s, s!, z
        CHECK(rec.sygus_vars[0]->name() == "s");
        CHECK(rec.sygus_vars[1]->name() == "s!");
        CHECK(rec.sygus_vars[2]->name() == "z");
        CHECK(rec.sygus_vars[2]->sort()->is_bitvec_sort());
        CHECK(rec.sygus_vars[2]->sort()->bitvec_width() == 4);

        CHECK(rec.synth_funs.size() == 2);
        CHECK(rec.synth_funs[0].grammar.has_value());
        CHECK(rec.synth_funs[0].grammar->num_nonterminals() == 2);
        CHECK(rec.synth_funs[0].grammar->is_well_founded());
        CHECK(rec.synth_funs[0].grammar->has_ite());
        CHECK(rec.synth_funs[1].grammar.has_value());
        // Check -1 and -42 parsed as (- 1) and (- 42) in grammar
        const auto& g_rules = rec.synth_funs[1].grammar->nt(0).rules;
        CHECK(g_rules.size() == 4);
        CHECK(g_rules[1].kind == GrammarRule::Kind::CONSTANT);
        CHECK(g_rules[1].payload->to_string() == "(- 1)");
        CHECK(g_rules[2].kind == GrammarRule::Kind::CONSTANT);
        CHECK(g_rules[2].payload->to_string() == "(- 42)");
        CHECK(rec.constraints.size() == 3);
    }

    // 3. synth-inv (default nullptr grammar + explicit grammar) and inv-constraint
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        RecordingSygusScript rec(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);

        std::string inv_script = R"(
            (set-logic LIA)
            (synth-inv inv_f ((x Int) (y Int)))
            (define-fun pre_f ((x Int) (y Int)) Bool (and (= x 0) (= y 0)))
            (define-fun trans_f ((x Int) (y Int) (x! Int) (y! Int)) Bool
              (and (= x! (+ x 1)) (= y! (+ y 1))))
            (define-fun post_f ((x Int) (y Int)) Bool (= x y))
            (inv-constraint inv_f pre_f trans_f post_f)
        )";
        int rc = parser.parse_string(inv_script);
        CHECK(rc == 0);
        CHECK(!parser.had_error());
        CHECK(rec.synth_funs.size() == 1);
        CHECK(rec.synth_funs[0].is_inv);
        CHECK(!rec.synth_funs[0].grammar.has_value());
        CHECK(rec.inv_constraints.size() == 1);
        CHECK(rec.inv_constraints[0].inv->name() == "inv_f");
        CHECK(rec.inv_constraints[0].pre->name() == "pre_f");
        CHECK(rec.inv_constraints[0].trans->name() == "trans_f");
        CHECK(rec.inv_constraints[0].post->name() == "post_f");

        // inv-constraint arity mismatch must report an error
        opts.set(":continue-on-error", true);
        parser.parse_string(
            "(define-fun bad_post ((x Int)) Bool (>= x 0))\n"
            "(inv-constraint inv_f pre_f trans_f bad_post)\n");
        CHECK(parser.had_error());
        CHECK(out.str().find("Arity mismatch") != std::string::npos);
    }

    // 4. get-abduct / get-abduct-next (no grammar + 2.1 grammar with declared symbols & generalize_from_symbols)
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        RecordingSygusScript rec(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);

        int rc = parser.parse_string(
            "(set-logic QF_LIA)\n"
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            "(assert (>= x 0))\n");
        CHECK(rc == 0);

        Theory& th = rec.theory();
        Term* xt = th.term("x");
        Term* yt = th.term("y");
        Term* gt_args[2] = {xt, th.numeral("0")};
        Term* abd1 = th.term(">", gt_args);
        Term* ge_args[2] = {xt, yt};
        Term* abd2 = th.term(">=", ge_args);

        rec.next_abduct_results.push_back({LBool::SAT, "A1", abd1});
        rec.next_abduct_results.push_back({LBool::SAT, "A2", abd2});
        rec.next_abduct_results.push_back({LBool::UNSAT, "", nullptr});

        std::string abd_script = R"(
            (get-abduct A1 (> (+ x 1) 1))
            (get-abduct A2 (>= (+ x y) 0)
              ((Start Bool) (I Int))
              ((Start Bool ((>= I I) (<= I I) (and Start Start)))
               (I Int (x y 0 (Constant Int)))))
            (get-abduct-next)
        )";
        rc = parser.parse_string(abd_script);
        CHECK(rc == 0);
        CHECK(!parser.had_error());
        CHECK(!parser.sygus_mode()); // get-abduct keeps standard SMT-LIB 2 mode
        CHECK(rec.abducts.size() == 2);
        CHECK(rec.abducts[0].name == "A1" && !rec.abducts[0].grammar.has_value());
        CHECK(rec.abducts[1].name == "A2" && rec.abducts[1].grammar.has_value());
        CHECK(rec.get_abduct_next_calls == 1);

        // Verify generalize_from_symbols converts declared constants x, y in the abduct grammar
        SygusGrammar ag = *rec.abducts[1].grammar;
        CHECK(ag.formal_params.empty());
        Term* syms[2] = {xt, yt};
        auto new_fps = ag.generalize_from_symbols(th, syms);
        CHECK(new_fps.size() == 2);
        CHECK(ag.formal_params.size() == 2);
        CHECK(ag.is_well_founded());

        std::string expected_out =
            "(define-fun A1 () Bool (> x 0))\n"
            "(define-fun A2 () Bool (>= x y))\n"
            "fail\n";
        CHECK(out.str() == expected_out);
    }

    // 5. find-synth / find-synth-next across all 5 targets + invalid target rejection
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        opts.set(":continue-on-error", true);
        RecordingSygusScript rec(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);

        parser.parse_string("(set-logic QF_LIA)\n(declare-const x Int)\n");
        Theory& th = rec.theory();
        Term* xt = th.term("x");
        Term* plus_args[2] = {xt, th.numeral("0")};
        Term* rw = th.mk_eq(th.term("+", plus_args), xt);

        rec.next_find_synth_results.push_back(xt);
        rec.next_find_synth_results.push_back(rw);
        rec.next_find_synth_results.push_back(nullptr); // rewrite_unsound -> fail
        rec.next_find_synth_results.push_back(rw);      // rewrite_input
        rec.next_find_synth_results.push_back(th.true_term()); // query
        rec.next_find_synth_results.push_back(nullptr); // find-synth-next -> fail

        std::string fs_script = R"(
            (find-synth :enum ((I Int)) ((I Int ((Variable Int) 0 (+ I I)))))
            (find-synth :rewrite)
            (find-synth :rewrite_unsound)
            (find-synth :rewrite_input)
            (find-synth :query)
            (find-synth-next)
        )";
        int rc = parser.parse_string(fs_script);
        CHECK(rc == 0);
        CHECK(!parser.had_error());
        CHECK(rec.find_synths.size() == 5);
        CHECK(rec.find_synths[0].target == ":enum");
        CHECK(rec.find_synths[0].grammar.has_value());
        // (Variable Int) expanded to declared 0-ary constant x
        CHECK(rec.find_synths[0].grammar->nt(0).rules.size() == 3);
        CHECK(rec.find_synths[1].target == ":rewrite" && !rec.find_synths[1].grammar.has_value());
        CHECK(rec.find_synths[2].target == ":rewrite_unsound");
        CHECK(rec.find_synths[3].target == ":rewrite_input");
        CHECK(rec.find_synths[4].target == ":query");
        CHECK(rec.find_synth_next_calls == 1);
        CHECK(out.str() == "x\n(= (+ x 0) x)\nfail\n(= (+ x 0) x)\ntrue\nfail\n");

        // Invalid find-synth target must error
        out.str("");
        out.clear();
        parser.parse_string("(find-synth :bogus_target)\n");
        CHECK(parser.had_error());
        CHECK(out.str().find("Invalid find-synth target") != std::string::npos);
    }

    // 6. set-feature prints unsupported when Script rejects feature, and collect_top_level_decl_names
    //    recognizes synth-fun and synth-inv.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", true);
        RecordingSygusScript rec(opts);
        rec.reject_unknown_features = true;
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);
        int rc = parser.parse_string("(set-feature :grammars true)\n(set-feature :oracles true)\n");
        CHECK(rc == 0);
        CHECK(out.str() == "success\nunsupported\n");

        std::unordered_set<std::string> funs, sorts;
        SMTLIB2Parser::collect_top_level_decl_names(
            "(declare-sort U 0)\n"
            "(declare-fun f (Int) Int)\n"
            "(synth-fun g ((x Int)) Int)\n"
            "(synth-inv inv_p ((x Int)))\n",
            funs, sorts);
        CHECK(sorts.count("U") == 1);
        CHECK(funs.count("f") == 1);
        CHECK(funs.count("g") == 1);
        CHECK(funs.count("inv_p") == 1);
    }

    // 7. Grammar error diagnostics (start sort mismatch, duplicate NT, undeclared NT, rule sort mismatch)
    {
        auto expect_parse_error = [](const std::string& smt) {
            SilentLogger log;
            OptionMap opts(log, false);
            opts.set(":print-success", false);
            opts.set(":continue-on-error", true);
            RecordingSygusScript rec(opts);
            std::ostringstream out;
            SMTLIB2Parser parser(rec, opts, out);
            parser.parse_string(smt);
            CHECK(parser.had_error());
            CHECK(out.str().find("(error") != std::string::npos);
        };
        expect_parse_error("(set-logic LIA)\n(synth-fun f ((x Int)) Int ((Start Bool)) ((Start Bool (true))))\n");
        expect_parse_error("(set-logic LIA)\n(synth-fun f ((x Int)) Int ((S Int) (S Int)) ((S Int (0))))\n");
        expect_parse_error("(set-logic LIA)\n(synth-fun f ((x Int)) Int ((S Int)) ((U Int (0))))\n");
        expect_parse_error("(set-logic LIA)\n(synth-fun f ((x Int)) Int ((S Int)) ((S Int (true))))\n");
        expect_parse_error("(set-logic LIA)\n(synth-fun f ((x Int)) Int ((S Int)) ((S Int ((Constant Bool)))))\n");
        expect_parse_error("(set-logic LIA)\n(constraint (+ 1 2))\n");
    }

    // 8. Indexed/qualified grammar ops, legacy 1.0 string escapes & quoted symbols, 0-ary synth-fun,
    //    and declare-var coexistence with Fixedpoint rule/query.
    {
        SilentLogger log;
        OptionMap opts(log, false);
        opts.set(":print-success", false);
        RecordingSygusScript rec(opts);
        std::ostringstream out;
        SMTLIB2Parser parser(rec, opts, out);

        std::string extra = R"(
            (set-logic ALL)
            (synth-fun c0 () Int ((Start Int)) ((Start Int (0 1))))
            (synth-fun ext4 ((x (_ BitVec 8))) (_ BitVec 4)
              ((S4 (_ BitVec 4)) (S8 (_ BitVec 8)))
              ((S4 (_ BitVec 4) (((_ extract 3 0) S8) #x0))
               (S8 (_ BitVec 8) (x))))
            (synth-fun s1 ((|my var| String)) String
              ((Start String (|my var| "a""b" (str.++ Start Start)))))
            (declare-var k Int)
            (constraint (= c0 k))
        )";
        int rc = parser.parse_string(extra);
        CHECK(rc == 0);
        CHECK(!parser.had_error());
        CHECK(rec.synth_funs.size() == 3);
        CHECK(rec.synth_funs[0].params.empty());
        // Indexed extract rule preserved as OP_APP with indices {"3", "0"}
        const SygusGrammar& g_ext = *rec.synth_funs[1].grammar;
        CHECK(g_ext.nt(0).rules.size() == 2);
        CHECK(g_ext.nt(0).rules[0].kind == GrammarRule::Kind::OP_APP);
        CHECK(g_ext.nt(0).rules[0].op_name == "extract");
        CHECK(g_ext.nt(0).rules[0].op_indices.size() == 2);
        CHECK(g_ext.nt(0).rules[0].op_indices[0] == "3" && g_ext.nt(0).rules[0].op_indices[1] == "0");
        // Legacy 1.0 quoted symbol & escaped string preserved losslessly across 2-pass capture
        const SygusGrammar& g_str = *rec.synth_funs[2].grammar;
        CHECK(g_str.nt(0).rules.size() == 3);
        CHECK(g_str.nt(0).rules[0].kind == GrammarRule::Kind::VAR);
        CHECK(g_str.nt(0).rules[0].payload->as_var()->name() == "my var");
        CHECK(g_str.nt(0).rules[1].kind == GrammarRule::Kind::CONSTANT);
        CHECK(g_str.nt(0).rules[1].payload->as_const()->raw_string() == "a\"b");

        // Coexistence: declare-var + CHC rule/query still works cleanly on HelixSolver
        std::string fp_coexist = R"(
            (declare-rel Inv (Int))
            (declare-var x Int)
            (rule (Inv 0))
            (rule (=> (Inv x) (Inv (+ x 1))))
            (query (and (Inv x) (< x 0)))
        )";
        CHECK(trim(run_smt2(fp_coexist)) == "unsat");
    }

    std::cout << "[PASS] test_sygus_abduct_find_synth_parser\n";
    ++g_passed;
}

int run_parser_tests() {
    test_stream_chunk_boundaries();
    test_interactive_stream_mode();
    test_deep_iterative_nesting();
    test_qualified_annot_match_and_recovery();
    test_print_success_default_and_opt_in();
    test_chc_define_fun_rec();
    test_native_fixedpoint_syntax();
    test_legacy_declare_datatypes();
    test_model_diagnostics();
    test_sygus_abduct_find_synth_parser();
    std::cout << "All " << g_passed << " parser tests passed!\n";
    return 0;
}
