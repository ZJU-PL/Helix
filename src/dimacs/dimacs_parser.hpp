#pragma once

#include "logic/script.hpp"
#include "option/option_map.hpp"

#include <iostream>
#include <string>

namespace smtinterpol {

// DIMACS CNF frontend matching SMTInterpol's -d flag.
class DIMACSParser {
public:
    DIMACSParser(Script& script, OptionMap& options, std::ostream& out);
    int parse_stream(std::istream& in);
    int parse_file(const std::string& filename);

private:
    Script& script_;
    OptionMap& options_;
    std::ostream& out_;
};

} // namespace smtinterpol
