#include "dimacs/dimacs_parser.hpp"
#include "logic/smtlib_constants.hpp"
#include "opt/opt_parse.hpp"
#include "option/cli_args.hpp"
#include "option/option_map.hpp"
#include "option/option_registry.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/portfolio_driver.hpp"
#include "smtlib2/side_engine_hooks.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "tptp/tptp_driver.hpp"
#include "util/logger.hpp"
#include "util/signal_handler.hpp"

#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

using namespace helix;

int main(int argc, char** argv) {
    helix::register_all_side_engines();

    CliParseResult parsed = parse_cli_args(argc, argv);
    if (!parsed.ok) {
        std::cerr << "Error: " << parsed.error << "\n";
        return 1;
    }

    if (parsed.action == CliAction::ShowHelp) {
        format_cli_usage(std::cout);
        return 0;
    }
    if (parsed.action == CliAction::ShowVersion) {
        format_cli_version(std::cout);
        return 0;
    }

    DefaultLogger logger;
    OptionMap options(logger, true);

    try {
        for (const auto& [k, v] : parsed.options) {
            options.set_from_string(k, v);
        }
    } catch (const std::exception& ex) {
        std::cerr << "Error: " << ex.what() << "\n";
        return 1;
    }

    // Handle Z3-style parameter / module introspection actions.
    switch (parsed.action) {
        case CliAction::ShowParams:
            OptionRegistry::display_all(std::cout, options, /*include_descr=*/false);
            return 0;
        case CliAction::ShowParamsDescr:
            OptionRegistry::display_all(std::cout, options, /*include_descr=*/true);
            return 0;
        case CliAction::ShowModules:
            OptionRegistry::display_modules(std::cout);
            return 0;
        case CliAction::ShowModule:
            if (!OptionRegistry::display_module(std::cout, parsed.query_target, options, false)) {
                std::cerr << "Error: unknown parameter module '" << parsed.query_target << "'\n";
                OptionRegistry::display_modules(std::cerr);
                return 1;
            }
            return 0;
        case CliAction::ShowModuleMd:
            if (!OptionRegistry::display_module(std::cout, parsed.query_target, options, true)) {
                std::cerr << "Error: unknown parameter module '" << parsed.query_target << "'\n";
                OptionRegistry::display_modules(std::cerr);
                return 1;
            }
            return 0;
        case CliAction::ShowParamDescr:
            if (!OptionRegistry::display_parameter(std::cout, parsed.query_target, options)) {
                std::cerr << "Error: " << OptionRegistry::format_unknown_error(parsed.query_target) << "\n";
                return 1;
            }
            return 0;
        case CliAction::ShowHelp:
        case CliAction::ShowVersion:
        case CliAction::Run:
            break;
    }

    bool sygus_mode = false;
    CliInputMode mode = resolve_cli_input_mode(parsed, sygus_mode);
    const bool horn_mode = parsed.horn_mode;
    const std::string& filename = parsed.input_file;

    // Optimization file formats default to producing models unless overridden by the user.
    if ((mode == CliInputMode::Wcnf || mode == CliInputMode::Opb || mode == CliInputMode::Lp) &&
        !parsed.explicit_produce_models) {
        options.set(smtlib::PRODUCE_MODELS, true);
    }
    if (mode == CliInputMode::Tptp && parsed.tptp_print_model && !options.produce_models()) {
        options.set(smtlib::PRODUCE_MODELS, true);
    }

    SignalGuard signal_guard;
    HelixSolver solver(options);
    solver.attach_signal_flags(SignalHandler::cancel_flag(), SignalHandler::timeout_flag());
    try {
        for (const auto& [k, _] : parsed.options) {
            solver.set_option(k, options.get(k));
        }
        if (options.produce_models()) {
            solver.set_option(smtlib::PRODUCE_MODELS, true);
        }
    } catch (const std::exception& ex) {
        std::cerr << "Error: " << ex.what() << "\n";
        return 1;
    }
    options.started();

    (void)parsed.ddfriendly;
    bool print_stats = parsed.print_stats;
    int rc = 0;

    if (mode == CliInputMode::Dimacs) {
        DIMACSParser parser(solver, options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == CliInputMode::Wcnf) {
        opt::WCNFParser parser(options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == CliInputMode::Opb) {
        opt::OPBParser parser(options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == CliInputMode::Lp) {
        opt::LPParser parser(options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == CliInputMode::Tptp) {
        tptp::TptpDriverConfig tcfg;
        tcfg.respect_user_side_engines = parsed.user_set_side_engines;
        tcfg.print_model = parsed.tptp_print_model || options.produce_models();
        tcfg.print_proof = parsed.tptp_print_proof || options.produce_proofs();
        tptp::TptpDriver driver(solver, options, std::cout, tcfg);
        rc = filename.empty() ? driver.run_stream(std::cin, "<stdin>") : driver.run_file(filename);
    } else if (parsed.use_portfolio && !horn_mode && !sygus_mode && !parsed.portfolio_incremental) {
        std::string content;
        std::string src_name = filename.empty() ? "<stdin>" : filename;
        if (filename.empty()) {
            std::ostringstream ss;
            ss << std::cin.rdbuf();
            content = ss.str();
        } else {
            std::ifstream ifs(filename, std::ios::binary);
            if (!ifs.is_open()) {
                std::cerr << "(error \"Cannot open file: " << filename << "\")\n";
                return 1;
            }
            std::ostringstream ss;
            ss << ifs.rdbuf();
            content = ss.str();
        }
        PortfolioConfig pcfg;
        pcfg.dry_run = parsed.portfolio_dry_run;
        pcfg.max_jobs = parsed.portfolio_jobs;
        pcfg.incremental = parsed.portfolio_incremental;
        pcfg.print_stats = print_stats;
        PortfolioDriver driver(solver, options, std::cout, pcfg);
        rc = driver.run_script(content, src_name);
        // Stats are printed by the winning child (when forked); avoid duplicate parent stats.
        print_stats = false;
    } else if (parsed.use_portfolio && parsed.portfolio_incremental && parsed.portfolio_dry_run) {
        std::cout << "; portfolio mode=incremental (streaming single-process, no fork)\n";
        std::cout.flush();
        rc = 0;
        print_stats = false;
    } else {
        SMTLIB2Parser parser(solver, options, std::cout);
        if (horn_mode) parser.set_horn_mode(true);
        if (sygus_mode) parser.set_sygus_mode(true);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    }

    if (print_stats) {
        std::cerr << solver.statistics_report();
        std::cerr.flush();
    }
    int sig = SignalHandler::received_signal();
    if (sig != 0) {
        return SignalHandler::canonical_exit_code(sig);
    }
    return rc;
}
