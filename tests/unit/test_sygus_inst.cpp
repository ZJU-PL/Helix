#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#define CHECK(cond)                                                              \
    do {                                                                         \
        if (!(cond)) {                                                           \
            std::cerr << "FAIL " << __FILE__ << ":" << __LINE__ << ": " #cond    \
                      << "\n";                                                   \
            std::exit(1);                                                        \
        }                                                                        \
    } while (0)

using namespace helix;

namespace {
int g_passed = 0;

struct SilentLogger : public LogProxy {
    SilentLogger() { set_loglevel(LOGLEVEL_OFF); }
    void log(int, const std::string&) override {}
};

std::string run_one(const std::string& script_text,
                    const std::vector<std::pair<std::string, std::string>>& opts = {}) {
    SilentLogger log;
    OptionMap options(log, false);
    options.set(":print-success", false);
    options.set(":timeout", int64_t{5000});
    for (const auto& [k, v] : opts) {
        options.set_from_string(k, v);
    }
    HelixSolver solver(options);
    std::ostringstream out;
    SMTLIB2Parser parser(solver, options, out);
    parser.parse_string(script_text);

    std::vector<std::string> results;
    std::istringstream iss(out.str());
    std::string line;
    while (std::getline(iss, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line == "sat" || line == "unsat" || line == "unknown") {
            results.push_back(line);
        }
    }
    if (results.size() != 1) {
        std::cerr << "Unexpected output (" << results.size() << " results):\n"
                  << out.str() << "\nFor script:\n" << script_text << "\n";
        std::exit(1);
    }
    return results[0];
}

// -----------------------------------------------------------------------------
// Exhaustive 3x3x3 option-matrix check (:sygus-inst-mode x scope x term-sel)
// -----------------------------------------------------------------------------
void test_options_matrix() {
    const std::string q = R"(
        (set-logic NIA)
        (declare-const a Int)
        (assert (= a 3))
        (assert (forall ((x Int)) (not (= (* x x) (* a a)))))
        (check-sat)
    )";
    for (const char* mode : {"priority-inst", "priority-eval", "interleave"}) {
        for (const char* scope : {"in", "out", "both"}) {
            for (const char* sel : {"min", "max", "both"}) {
                CHECK(run_one(q, {
                                     {":sygus-inst", "only"},
                                     {":sygus-inst-mode", mode},
                                     {":sygus-inst-scope", scope},
                                     {":sygus-inst-term-sel", sel},
                                 }) == "unsat");
            }
        }
    }

    std::cout << "[PASS] test_options_matrix\n";
    ++g_passed;
}
} // namespace

int run_sygus_inst_tests() {
    g_passed = 0;
    test_options_matrix();
    std::cout << "All " << g_passed << " SyGuS-Inst unit test suites passed.\n";
    return 0;
}
