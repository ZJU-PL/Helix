#pragma once

#include "logic/script.hpp"
#include "option/option_map.hpp"

#include <iostream>
#include <string>

namespace helix {

// DIMACS CNF frontend (invoked via -d).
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

} // namespace helix
