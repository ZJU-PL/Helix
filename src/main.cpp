#include "dimacs/dimacs_parser.hpp"
#include "logic/smtlib_constants.hpp"
#include "opt/opt_parse.hpp"
#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/portfolio_driver.hpp"
#include "smtlib2/side_engine_hooks.hpp"
#include "smtlib2/smtlib2_parser.hpp"
#include "tptp/tptp_driver.hpp"
#include "util/logger.hpp"
#include "util/signal_handler.hpp"

#include <cctype>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace helix;

static void usage() {
    std::cerr
        << "USAGE: helix [OPTION]... [INPUTFILE]\n"
        << "If no INPUTFILE is given, stdin is used.\n"
        << "  -no-success          Don't print success messages.\n"
        << "  -o <opt>=<value>     Set option :opt to value. The default value is true.\n"
        << "  -q                   Only print error messages.\n"
        << "  -w                   Don't print statistics and models.\n"
        << "  -v                   Print debugging messages.\n"
        << "  -trace               Print trace messages.\n"
        << "  -t <num>             Set the timeout per check-sat call to <num> milliseconds.\n"
        << "  -l <num>             Set the reproducible resource limit per check-sat call to <num>.\n"
        << "  -r <num>             Use a different random seed.\n"
        << "  -smt2                Parse input as SMTLIB 2 script.\n"
        << "  -horn                Parse input as CHC/Horn SMTLIB 2 (implicit HORN logic & EOF check-sat).\n"
        << "  -sygus, --sygus      Parse input as SyGuS-IF synthesis script (auto-enabled for .sl/.sy).\n"
        << "  -tptp, --tptp        Parse input as TPTP (CNF/FOF/TFF) benchmark (auto-enabled for .p/.tptp).\n"
        << "  --tptp-print-model   Print SZS FiniteModel output for Satisfiable/CounterSatisfiable TPTP benchmarks.\n"
        << "  --tptp-print-proof   Print SZS Proof (TSTP) output for Theorem/Unsatisfiable TPTP benchmarks.\n"
        << "  -d                   Parse input as DIMACS benchmark.\n"
        << "  -wcnf                Parse input as MaxSAT WCNF benchmark.\n"
        << "  -opb                 Parse input as Pseudo-Boolean OPB benchmark.\n"
        << "  -lp                  Parse input as CPLEX LP optimization benchmark.\n"
        << "  -ddfriendly          Exit with error code indicating problems.\n"
        << "  --check-models       Enable internal model construction and assertion checking.\n"
        << "  --model-cores=<m>    Restrict get-model output to a model core (none|simple|non-implied).\n"
        << "  --timeout-core-timeout=<ms> Per-subsolver timeout for get-timeout-core (default: 1000).\n"
        << "  --print-cores-full   Print full assertion terms instead of :named labels in timeout cores.\n"
        << "  --strings-fmf        Enable finite model finding for strings (length-bounded search).\n"
        << "  --strings-sat-bmc    Enable CaDiCaL bounded SAT solver for word equations.\n"
        << "  --check-synth-sol    Independently verify every synthesized SyGuS solution.\n"
        << "  --produce-abducts    Enable abduction generation (get-abduct / get-abduct-next).\n"
        << "  --check-abducts      Enable and independently verify every produced abduct.\n"
        << "  --sygus-inst[=mode]  Set SyGuS quantifier instantiation mode (off|auto|on|only; default if bare: on).\n"
        << "  --sygus-inference[=mode] Set SyGuS function inference mode (off|try|on; default if bare: on).\n"
        << "  --sygus-enum=<mode>  Set SyGuS AST enumerator mode (auto|fast|smart; default: auto).\n"
        << "  --sygus-stream       Stream multiple SyGuS solutions.\n"
        << "  --induct[=mode]      Enable black-box structural/integer induction (off|try|only; default if bare: try).\n"
        << "  --fmb[=mode]         Enable standalone Finite Model Builder (off|try|only; default if bare: try).\n"
        << "  --fo-sup[=mode]      Enable standalone Superposition + AVATAR (off|try|only; default if bare: try).\n"
        << "  --fo-sine            Enable SInE premise filtering inside --fo-sup.\n"
        << "  --use-portfolio      Enable built-in C++ staged portfolio driver (parse once, fork COW).\n"
        << "  --portfolio-dry-run  Print portfolio strategy stages for the input logic and exit.\n"
        << "  --portfolio-jobs <N> Max concurrent portfolio worker processes (default: 1).\n"
        << "  --incremental        Hint incremental mode for portfolio driver (single-process).\n"
        << "  --stats              Print statistics and phase timings to stderr on exit.\n"
        << "  -version             Print version and exit.\n";
}

int main(int argc, char** argv) {
    helix::register_all_side_engines();
    DefaultLogger logger;
    OptionMap options(logger, true);

    enum class Mode { SMT2, DIMACS, WCNF, OPB, LP, TPTP };
    Mode mode = Mode::SMT2;
    bool mode_explicit = false;
    bool horn_mode = false;
    bool sygus_mode = false;
    bool user_set_side_engines = false;
    bool tptp_print_model = false;
    bool tptp_print_proof = false;
    std::vector<std::pair<std::string, std::string>> pending_opts;
    bool ddfriendly = false;
    bool print_stats = false;
    bool use_portfolio = false;
    PortfolioConfig portfolio_cfg;

    int i = 1;
    while (i < argc && argv[i][0] == '-') {
        std::string arg = argv[i];
        if (arg == "--") {
            ++i;
            break;
        } else if (arg == "-no-success") {
            pending_opts.emplace_back(smtlib::PRINT_SUCCESS, "false");
        } else if (arg == "-v") {
            pending_opts.emplace_back(smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_DEBUG));
        } else if (arg == "-w") {
            pending_opts.emplace_back(smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_WARN));
        } else if (arg == "-q") {
            pending_opts.emplace_back(smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_ERROR));
            pending_opts.emplace_back(smtlib::PRINT_SUCCESS, "false");
        } else if (arg == "-trace") {
            pending_opts.emplace_back(smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_TRACE));
        } else if (arg == "-t" && i + 1 < argc) {
            pending_opts.emplace_back(smtlib::TIMEOUT, argv[++i]);
        } else if (arg == "-l" && i + 1 < argc) {
            pending_opts.emplace_back(smtlib::REPRODUCIBLE_RESOURCE_LIMIT, argv[++i]);
        } else if (arg == "-r" && i + 1 < argc) {
            pending_opts.emplace_back(smtlib::RANDOM_SEED, argv[++i]);
        } else if (arg == "-o" && i + 1 < argc) {
            std::string opt = argv[++i];
            size_t eq = opt.find('=');
            std::string opt_key = (eq == std::string::npos) ? (":" + opt) : (":" + opt.substr(0, eq));
            std::string opt_val = (eq == std::string::npos) ? "true" : opt.substr(eq + 1);
            if (opt_key == smtlib::FO_SUP_MODE || opt_key == smtlib::FMB_MODE ||
                opt_key == smtlib::INDUCT_MODE || opt_key == smtlib::FO_SINE) {
                user_set_side_engines = true;
            }
            pending_opts.emplace_back(std::move(opt_key), std::move(opt_val));
        } else if (arg == "-smt2") {
            mode = Mode::SMT2;
            mode_explicit = true;
        } else if (arg == "-horn" || arg == "--horn" || arg == "--chc") {
            mode = Mode::SMT2;
            mode_explicit = true;
            horn_mode = true;
        } else if (arg == "-sygus" || arg == "--sygus") {
            mode = Mode::SMT2;
            mode_explicit = true;
            sygus_mode = true;
        } else if (arg == "-tptp" || arg == "--tptp") {
            mode = Mode::TPTP;
            mode_explicit = true;
        } else if (arg == "--tptp-print-model") {
            tptp_print_model = true;
        } else if (arg == "--tptp-print-proof") {
            tptp_print_proof = true;
        } else if (arg == "-d") {
            mode = Mode::DIMACS;
            mode_explicit = true;
        } else if (arg == "-wcnf") {
            mode = Mode::WCNF;
            mode_explicit = true;
            pending_opts.emplace_back(smtlib::PRODUCE_MODELS, "true");
        } else if (arg == "-opb") {
            mode = Mode::OPB;
            mode_explicit = true;
            pending_opts.emplace_back(smtlib::PRODUCE_MODELS, "true");
        } else if (arg == "-lp") {
            mode = Mode::LP;
            mode_explicit = true;
            pending_opts.emplace_back(smtlib::PRODUCE_MODELS, "true");
        } else if (arg == "-ddfriendly") {
            ddfriendly = true;
        } else if (arg == "--check-models") {
            pending_opts.emplace_back(smtlib::PRODUCE_MODELS, "true");
            pending_opts.emplace_back(smtlib::MODEL_CHECK_MODE, "true");
        } else if (arg == "--produce-models") {
            pending_opts.emplace_back(smtlib::PRODUCE_MODELS, "true");
        } else if (arg.rfind("--model-cores=", 0) == 0) {
            pending_opts.emplace_back(smtlib::MODEL_CORES, arg.substr(14));
        } else if (arg == "--model-cores" && i + 1 < argc) {
            pending_opts.emplace_back(smtlib::MODEL_CORES, argv[++i]);
        } else if (arg.rfind("--timeout-core-timeout=", 0) == 0) {
            pending_opts.emplace_back(smtlib::TIMEOUT_CORE_TIMEOUT, arg.substr(23));
        } else if (arg == "--timeout-core-timeout" && i + 1 < argc) {
            pending_opts.emplace_back(smtlib::TIMEOUT_CORE_TIMEOUT, argv[++i]);
        } else if (arg == "--print-cores-full") {
            pending_opts.emplace_back(smtlib::PRINT_CORES_FULL, "true");
        } else if (arg == "--strings-fmf") {
            pending_opts.emplace_back(smtlib::STRINGS_FMF, "true");
        } else if (arg == "--strings-sat-bmc") {
            pending_opts.emplace_back(smtlib::STRINGS_SAT_BMC, "true");
        } else if (arg == "--check-synth-sol") {
            pending_opts.emplace_back(smtlib::CHECK_SYNTH_SOL, "true");
        } else if (arg == "--produce-abducts") {
            pending_opts.emplace_back(smtlib::PRODUCE_ABDUCTS, "true");
        } else if (arg == "--check-abducts") {
            pending_opts.emplace_back(smtlib::PRODUCE_ABDUCTS, "true");
            pending_opts.emplace_back(smtlib::CHECK_ABDUCTS, "true");
        } else if (arg == "--sygus-inst") {
            pending_opts.emplace_back(smtlib::SYGUS_INST, "on");
        } else if (constexpr std::string_view pfx = "--sygus-inst="; arg.rfind(pfx, 0) == 0) {
            pending_opts.emplace_back(smtlib::SYGUS_INST, arg.substr(pfx.size()));
        } else if (arg == "--sygus-inference") {
            pending_opts.emplace_back(smtlib::SYGUS_INFERENCE, "on");
        } else if (constexpr std::string_view pfx = "--sygus-inference="; arg.rfind(pfx, 0) == 0) {
            pending_opts.emplace_back(smtlib::SYGUS_INFERENCE, arg.substr(pfx.size()));
        } else if (constexpr std::string_view pfx = "--sygus-enum="; arg.rfind(pfx, 0) == 0) {
            pending_opts.emplace_back(smtlib::OPT_SYGUS_ENUM, arg.substr(pfx.size()));
        } else if (arg == "--sygus-enum" && i + 1 < argc) {
            pending_opts.emplace_back(smtlib::OPT_SYGUS_ENUM, argv[++i]);
        } else if (arg == "--sygus-stream") {
            pending_opts.emplace_back(smtlib::SYGUS_STREAM, "true");
        } else if (arg == "--induct") {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::INDUCT_MODE, "try");
        } else if (constexpr std::string_view pfx = "--induct="; arg.rfind(pfx, 0) == 0) {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::INDUCT_MODE, arg.substr(pfx.size()));
        } else if (arg == "--fmb") {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::FMB_MODE, "try");
        } else if (constexpr std::string_view pfx = "--fmb="; arg.rfind(pfx, 0) == 0) {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::FMB_MODE, arg.substr(pfx.size()));
        } else if (arg == "--fo-sup") {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::FO_SUP_MODE, "try");
        } else if (constexpr std::string_view pfx = "--fo-sup="; arg.rfind(pfx, 0) == 0) {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::FO_SUP_MODE, arg.substr(pfx.size()));
        } else if (arg == "--fo-sine") {
            user_set_side_engines = true;
            pending_opts.emplace_back(smtlib::FO_SINE, "true");
        } else if (arg == "--use-portfolio") {
            use_portfolio = true;
        } else if (arg == "--portfolio-dry-run") {
            use_portfolio = true;
            portfolio_cfg.dry_run = true;
        } else if (arg == "--portfolio-jobs" && i + 1 < argc) {
            try {
                int j = std::stoi(argv[++i]);
                if (j < 1) { usage(); return 1; }
                portfolio_cfg.max_jobs = static_cast<uint32_t>(j);
            } catch (...) {
                usage();
                return 1;
            }
        } else if (arg == "--incremental") {
            portfolio_cfg.incremental = true;
        } else if (arg == "--stats" || arg == "-stats") {
            print_stats = true;
        } else if (arg == "-version") {
            std::cerr << "Helix 0.1.0\n";
            return 0;
        } else {
            usage();
            return 1;
        }
        ++i;
    }

    std::string filename;
    if (i < argc) {
        filename = argv[i++];
    }
    if (i != argc) {
        usage();
        return 1;
    }

    auto ends_ci = [](std::string_view path, std::string_view suffix) -> bool {
        if (path.size() < suffix.size()) return false;
        const size_t off = path.size() - suffix.size();
        for (size_t j = 0; j < suffix.size(); ++j) {
            const auto a = static_cast<unsigned char>(path[off + j]);
            const auto b = static_cast<unsigned char>(suffix[j]);
            if (std::tolower(a) != std::tolower(b)) return false;
        }
        return true;
    };
    if (mode == Mode::SMT2 && !filename.empty()) {
        if (!mode_explicit && !horn_mode && !sygus_mode &&
            (ends_ci(filename, ".p") || ends_ci(filename, ".tptp"))) {
            mode = Mode::TPTP;
        } else if (ends_ci(filename, ".sl") || ends_ci(filename, ".sy")) {
            sygus_mode = true;
        }
    }

    SignalGuard signal_guard;
    HelixSolver solver(options);
    solver.attach_signal_flags(SignalHandler::cancel_flag(), SignalHandler::timeout_flag());
    try {
        for (const auto& [k, v] : pending_opts) {
            options.set_from_string(k, v);
            solver.set_option(k, options.get(k));
        }
        if (mode == Mode::TPTP && tptp_print_model && !options.produce_models()) {
            options.set_from_string(smtlib::PRODUCE_MODELS, "true");
            solver.set_option(smtlib::PRODUCE_MODELS, options.get(smtlib::PRODUCE_MODELS));
        }
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << "\n";
        return 1;
    }
    options.started();

    (void)ddfriendly;
    int rc = 0;
    if (mode == Mode::DIMACS) {
        DIMACSParser parser(solver, options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == Mode::WCNF) {
        opt::WCNFParser parser(options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == Mode::OPB) {
        opt::OPBParser parser(options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == Mode::LP) {
        opt::LPParser parser(options, std::cout);
        rc = filename.empty() ? parser.parse_stream(std::cin) : parser.parse_file(filename);
    } else if (mode == Mode::TPTP) {
        tptp::TptpDriverConfig tcfg;
        tcfg.respect_user_side_engines = user_set_side_engines;
        tcfg.print_model = tptp_print_model || options.produce_models();
        tcfg.print_proof = tptp_print_proof || options.produce_proofs();
        tptp::TptpDriver driver(solver, options, std::cout, tcfg);
        rc = filename.empty() ? driver.run_stream(std::cin, "<stdin>") : driver.run_file(filename);
    } else if (use_portfolio && !horn_mode && !sygus_mode && !portfolio_cfg.incremental) {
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
        portfolio_cfg.print_stats = print_stats;
        PortfolioDriver driver(solver, options, std::cout, portfolio_cfg);
        rc = driver.run_script(content, src_name);
        // Stats are printed by the winning child (when forked); avoid duplicate parent stats.
        print_stats = false;
    } else if (use_portfolio && portfolio_cfg.incremental && portfolio_cfg.dry_run) {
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
