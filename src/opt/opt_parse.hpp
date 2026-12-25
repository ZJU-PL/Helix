#pragma once

#include "logic/term.hpp"
#include "option/option_map.hpp"

#include <iostream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::opt {

class OptContext;

enum class OptInputFormat {
    SMT2,
    WCNF,
    OPB,
    LP,
};

// Detects WCNF / OPB / LP / SMT2 input format from optional filename extension
// and/or content heuristics.
OptInputFormat detect_opt_format(std::string_view content, std::string_view filename = "");

// Applies all optimization & solver-routing options from OptionMap to OptContext.
void apply_option_map_to_opt(OptContext& opt, const OptionMap& options);

// Reusable parsers that populate an existing OptContext directly (used by CLI and C/C++/Python API).
bool parse_wcnf_into(OptContext& opt,
                     std::istream& in,
                     std::string* err = nullptr,
                     std::vector<Term*>* out_vars = nullptr,
                     unsigned* out_soft_idx = nullptr,
                     bool* out_has_soft = nullptr);

bool parse_opb_into(OptContext& opt,
                    std::istream& in,
                    std::string* err = nullptr,
                    std::vector<std::string>* out_var_order = nullptr,
                    std::unordered_map<std::string, Term*>* out_var_map = nullptr,
                    unsigned* out_obj_idx = nullptr,
                    bool* out_has_obj = nullptr,
                    bool* out_is_max = nullptr);

bool parse_lp_into(OptContext& opt,
                   std::istream& in,
                   std::string* err = nullptr,
                   std::vector<std::string>* out_var_order = nullptr,
                   std::unordered_map<std::string, Term*>* out_var_map = nullptr,
                   unsigned* out_obj_idx = nullptr,
                   bool* out_has_obj = nullptr,
                   bool* out_is_max = nullptr);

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
// Supports `*` comments, `min:` / `max:` linear & nonlinear product objectives,
// `x_i` / `~x_i` literals, native PB constraints (`pble`/`pbge`/`pbeq`),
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

// CPLEX LP optimization frontend (invoked via -lp).
// Supports `\` comments, Minimize/Maximize, Subject To / Such That / st / s.t.,
// indicator constraints `b = 1 -> expr <= rhs`, Bounds (`lo <= x <= hi`, `-inf`,
// `+inf`, `free`, `=`), General/Generals/Gen, Binary/Binaries/Bin, End.
class LPParser {
public:
    LPParser(OptionMap& options, std::ostream& out);
    int parse_stream(std::istream& in);
    int parse_file(const std::string& filename);

private:
    OptionMap& options_;
    std::ostream& out_;
};

} // namespace helix::opt
