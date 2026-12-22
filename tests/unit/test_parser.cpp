#include "test_helpers.hpp"

#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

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

int run_parser_tests() {
    test_stream_chunk_boundaries();
    test_interactive_stream_mode();
    test_deep_iterative_nesting();
    test_qualified_annot_match_and_recovery();
    test_print_success_default_and_opt_in();
    std::cout << "All " << g_passed << " parser tests passed!\n";
    return 0;
}
