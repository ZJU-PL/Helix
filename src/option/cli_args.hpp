#pragma once

#include <cstdint>
#include <ostream>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace helix {

enum class CliAction : uint8_t {
    Run = 0,
    ShowHelp,
    ShowVersion,
    ShowParams,      // -p
    ShowParamsDescr, // -pd
    ShowModules,     // -pm (bare) or -pp (bare)
    ShowModule,      // -pm:<name>
    ShowModuleMd,    // -pmmd:<name>
    ShowParamDescr,  // -pp:<name>
};

enum class CliInputMode : uint8_t {
    Auto = 0,
    Smt2,
    Dimacs,
    Wcnf,
    Opb,
    Lp,
    Tptp,
};

struct CliParseResult {
    bool ok = true;
    std::string error;
    CliAction action = CliAction::Run;
    std::string query_target; // module or parameter name for -pm / -pmmd / -pp

    CliInputMode mode = CliInputMode::Auto;
    bool horn_mode = false;
    bool sygus_mode = false;
    bool read_stdin = false;
    std::string input_file;

    bool print_stats = false;
    bool ddfriendly = false;
    bool user_set_side_engines = false;
    bool tptp_print_model = false;
    bool tptp_print_proof = false;
    bool explicit_produce_models = false;

    bool use_portfolio = false;
    bool portfolio_dry_run = false;
    uint32_t portfolio_jobs = 1;
    bool portfolio_incremental = false;

    // Ordered list of (canonical_option_key, raw_value) pairs to apply.
    std::vector<std::pair<std::string, std::string>> options;
};

// Parses Helix command-line arguments in any order (flags, module.param=value assignments,
// and input filename may appear in arbitrary order).
CliParseResult parse_cli_args(std::span<const std::string_view> args);
CliParseResult parse_cli_args(int argc, const char* const* argv);

// Resolves CliInputMode::Auto using input_file extension (defaults to Smt2).
CliInputMode resolve_cli_input_mode(const CliParseResult& parsed, bool& out_sygus_mode);

void format_cli_usage(std::ostream& out);
void format_cli_version(std::ostream& out);

} // namespace helix
