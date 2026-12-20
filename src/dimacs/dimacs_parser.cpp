#include "dimacs/dimacs_parser.hpp"

#include <fstream>
#include <sstream>
#include <vector>

namespace smtinterpol {

DIMACSParser::DIMACSParser(Script& script, OptionMap& options, std::ostream& out)
    : script_(script), options_(options), out_(out) {}

int DIMACSParser::parse_file(const std::string& filename) {
    std::ifstream ifs(filename);
    if (!ifs.is_open()) {
        std::cerr << "Cannot open DIMACS file: " << filename << "\n";
        return 1;
    }
    return parse_stream(ifs);
}

int DIMACSParser::parse_stream(std::istream& in) {
    script_.set_logic("QF_UF");
    Theory& th = script_.theory();
    std::vector<Term*> vars;
    std::string line;
    std::vector<Term*> cur_clause;

    auto ensure_var = [&](int v) -> Term* {
        int idx = v < 0 ? -v : v;
        while (static_cast<int>(vars.size()) <= idx) {
            int n = static_cast<int>(vars.size());
            if (n == 0) {
                vars.push_back(nullptr);
            } else {
                std::string name = "x" + std::to_string(n);
                FunctionSymbol* fs = th.declare_fun(name, {}, th.bool_sort());
                vars.push_back(th.term(fs));
            }
        }
        return v < 0 ? th.mk_not(vars[idx]) : vars[idx];
    };

    while (std::getline(in, line)) {
        size_t pos = 0;
        while (pos < line.size() && (line[pos] == ' ' || line[pos] == '\t' || line[pos] == '\r')) ++pos;
        if (pos >= line.size() || line[pos] == 'c' || line[pos] == '%') continue;
        if (line[pos] == 'p') {
            std::istringstream iss(line.substr(pos));
            std::string p, fmt;
            int nvars = 0, nclauses = 0;
            iss >> p >> fmt >> nvars >> nclauses;
            for (int i = 1; i <= nvars; ++i) ensure_var(i);
            continue;
        }
        std::istringstream iss(line.substr(pos));
        int lit = 0;
        while (iss >> lit) {
            if (lit == 0) {
                script_.assert_term(th.mk_or(cur_clause));
                cur_clause.clear();
            } else {
                cur_clause.push_back(ensure_var(lit));
            }
        }
    }
    if (!cur_clause.empty()) {
        script_.assert_term(th.mk_or(cur_clause));
    }

    LBool res = script_.check_sat();
    if (res == LBool::SAT) {
        out_ << "s SATISFIABLE\n";
        if (options_.produce_models()) {
            out_ << "v";
            std::vector<Term*> query;
            for (size_t i = 1; i < vars.size(); ++i) query.push_back(vars[i]);
            auto vals = script_.get_value(query);
            for (size_t i = 0; i < vals.size(); ++i) {
                out_ << " " << (vals[i].value == th.true_term() ? "" : "-") << (i + 1);
            }
            out_ << " 0\n";
        }
    } else if (res == LBool::UNSAT) {
        out_ << "s UNSATISFIABLE\n";
    } else {
        out_ << "s UNKNOWN\n";
    }
    out_.flush();
    return 0;
}

} // namespace smtinterpol
