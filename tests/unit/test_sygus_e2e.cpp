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

ScriptRunResult run_script(const std::string& input) {
    helix_test::SilentLogger log;
    OptionMap opts(log, false);
    opts.set(smtlib::PRINT_SUCCESS, false);
    opts.set(smtlib::CHECK_SYNTH_SOL, true);
    opts.set(smtlib::CHECK_ABDUCTS, true);
    HelixSolver solver(opts);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, opts, out);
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

// Programmatic distinctness invariants for *-next commands that text .expect sentinels cannot express.
void test_e2e_next_distinctness() {
    // 1. check-synth-next produces a syntactically distinct second solution.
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

    // 2. get-abduct-next yields a distinct abduct before invalidation by assert.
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
        CHECK(lines[2] == "fail");
    }

    // 3. find-synth-next yields pairwise distinct terms/rewrites/queries.
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (find-synth :enum ((I Int)) ((I Int (x 0 1 (+ I I)))))
            (find-synth-next)
            (find-synth-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 3);
        CHECK(lines[0] != lines[1] && lines[1] != lines[2] && lines[0] != lines[2]);
    }
    {
        auto r = run_script(R"(
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (find-synth :rewrite ((I Int)) ((I Int (x y 0 (+ I I) (- I I)))))
            (find-synth-next)
        )");
        CHECK(r.rc == 0 && !r.had_error);
        auto lines = split_nonempty_lines(r.output);
        CHECK(lines.size() == 2);
        CHECK(lines[0].find("(= ") == 0 && lines[1].find("(= ") == 0);
        CHECK(lines[0] != lines[1]);
    }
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
        CHECK(lines[0] != "fail" && lines[1] != "fail" && lines[0] != lines[1]);
    }
}

} // namespace

int run_sygus_e2e_tests() {
    test_e2e_next_distinctness();
    std::cout << "test_sygus_e2e: ALL PASSED\n";
    return 0;
}
