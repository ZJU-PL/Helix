#pragma once

#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "util/logger.hpp"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace helix_test {

class SilentLogger : public helix::LogProxy {
public:
    void log(int, const std::string&) override {}
};

inline void check(bool cond, const char* msg, int line) {
    if (!cond) {
        std::cerr << "FAIL at line " << line << ": " << msg << "\n";
        std::exit(1);
    }
}

#define CHECK(c) ::helix_test::check((c), #c, __LINE__)

inline std::string run_smt2(const std::string& input,
                            const std::vector<std::pair<std::string, std::string>>& opts = {}) {
    SilentLogger log;
    helix::OptionMap options(log, false);
    options.set(":print-success", false);
    for (const auto& [k, v] : opts) options.set_from_string(k, v);
    helix::HelixSolver solver(options);
    std::ostringstream out;
    helix::SMTLIB2Parser parser(solver, options, out);
    parser.parse_string(input);
    return out.str();
}

inline std::string trim(std::string s) {
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r' || s.back() == ' ')) s.pop_back();
    size_t p = 0;
    while (p < s.size() && (s[p] == '\n' || s[p] == '\r' || s[p] == ' ')) ++p;
    return s.substr(p);
}

} // namespace helix_test
