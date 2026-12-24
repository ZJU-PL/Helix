#pragma once

#include "option/option_map.hpp"

#include <iostream>
#include <string>

namespace helix::opt {

// MaxSAT WCNF frontend (invoked via -wcnf).
// Supports legacy `p wcnf <nvars> <nclauses> <top>`, unweighted `p cnf`,
// and headerless MaxSAT-Eval 2022+ (`h <lits> 0` / `<weight> <lits> 0`).
class WCNFParser {
public:
    WCNFParser(OptionMap& options, std::ostream& out);
    int parse_stream(std::istream& in);
    int parse_file(const std::string& filename);

private:
    OptionMap& options_;
    std::ostream& out_;
};

// Pseudo-Boolean Optimization OPB frontend (invoked via -opb).
// Supports `*` comments, `min:` / `max:` linear objectives, `x_i` / `~x_i` literals,
// and `>=`, `<=`, `=`, `>`, `<` constraints terminated by `;`.
class OPBParser {
public:
    OPBParser(OptionMap& options, std::ostream& out);
    int parse_stream(std::istream& in);
    int parse_file(const std::string& filename);

private:
    OptionMap& options_;
    std::ostream& out_;
};

} // namespace helix::opt
