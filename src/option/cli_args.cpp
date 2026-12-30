#include "option/cli_args.hpp"
#include "logic/smtlib_constants.hpp"
#include "option/option_registry.hpp"
#include "util/logger.hpp"

#include <cctype>
#include <charconv>
#include <limits>

namespace helix {

namespace {

bool ends_ci(std::string_view s, std::string_view suffix) noexcept {
    if (s.size() < suffix.size()) return false;
    const size_t off = s.size() - suffix.size();
    for (size_t i = 0; i < suffix.size(); ++i) {
        auto a = static_cast<unsigned char>(s[off + i]);
        auto b = static_cast<unsigned char>(suffix[i]);
        if (std::tolower(a) != std::tolower(b)) return false;
    }
    return true;
}

bool parse_i64_strict(std::string_view s, int64_t& out) noexcept {
    if (s.empty()) return false;
    const char* first = s.data();
    const char* last = s.data() + s.size();
    auto [ptr, ec] = std::from_chars(first, last, out);
    return ec == std::errc{} && ptr == last;
}

bool parse_u64_strict(std::string_view s, uint64_t& out) noexcept {
    if (s.empty()) return false;
    const char* first = s.data();
    const char* last = s.data() + s.size();
    auto [ptr, ec] = std::from_chars(first, last, out);
    return ec == std::errc{} && ptr == last;
}

bool has_known_input_extension(std::string_view path) noexcept {
    static constexpr std::string_view kExts[] = {
        ".smt2", ".smt", ".sy", ".sl", ".p", ".tptp", ".fof", ".tff",
        ".dimacs", ".cnf", ".wcnf", ".opb", ".lp",
    };
    for (std::string_view ext : kExts) {
        if (ends_ci(path, ext)) return true;
    }
    return false;
}

bool is_side_engine_key(std::string_view canon) noexcept {
    return canon == smtlib::FO_SUP_MODE || canon == smtlib::FMB_MODE ||
           canon == smtlib::INDUCT_MODE || canon == smtlib::FO_SINE;
}

void push_opt(CliParseResult& res, std::string_view canon_key, std::string val) {
    if (is_side_engine_key(canon_key)) res.user_set_side_engines = true;
    if (canon_key == smtlib::PRODUCE_MODELS) res.explicit_produce_models = true;
    res.options.emplace_back(std::string(canon_key), std::move(val));
}

bool fail(CliParseResult& res, std::string msg) {
    res.ok = false;
    res.error = std::move(msg);
    return false;
}

bool assign_input_file(CliParseResult& res, std::string_view path) {
    if (!res.input_file.empty()) {
        return fail(res, "multiple input files specified ('" + res.input_file +
                         "' and '" + std::string(path) + "')");
    }
    res.input_file = std::string(path);
    return true;
}

// Splits a flag like "--foo=bar", "-pm:opt", or "-t:5000" into (name_without_leading_dashes, has_inline_val, inline_val).
void split_flag(std::string_view arg,
                std::string_view& name,
                bool& has_val,
                std::string_view& val) noexcept {
    std::string_view body = arg;
    if (!body.empty() && body.front() == '-') body.remove_prefix(1);
    if (!body.empty() && body.front() == '-') body.remove_prefix(1);
    size_t sep = body.find_first_of(":=");
    if (sep == std::string_view::npos) {
        name = body;
        has_val = false;
        val = {};
    } else {
        name = body.substr(0, sep);
        has_val = true;
        val = body.substr(sep + 1);
    }
}

} // namespace

CliParseResult parse_cli_args(int argc, const char* const* argv) {
    std::vector<std::string_view> args;
    if (argc > 1) {
        args.reserve(static_cast<size_t>(argc - 1));
        for (int i = 1; i < argc; ++i) {
            args.emplace_back(argv[i]);
        }
    }
    return parse_cli_args(args);
}

CliParseResult parse_cli_args(std::span<const std::string_view> args) {
    CliParseResult res;
    size_t i = 0;
    const size_t n = args.size();

    auto require_value = [&](std::string_view flag_disp, bool has_inline,
                             std::string_view inline_val, std::string_view& out) -> bool {
        if (has_inline) {
            if (inline_val.empty()) {
                return fail(res, "missing argument for option '" + std::string(flag_disp) + "'");
            }
            out = inline_val;
            return true;
        }
        if (i + 1 >= n) {
            return fail(res, "missing argument for option '" + std::string(flag_disp) + "'");
        }
        out = args[++i];
        return true;
    };

    while (i < n) {
        std::string_view arg = args[i];

        // "--" ends option parsing; remaining argument is treated verbatim as input filename.
        if (arg == "--") {
            ++i;
            if (i >= n) {
                fail(res, "expected input filename after '--'");
                return res;
            }
            if (!assign_input_file(res, args[i])) return res;
            ++i;
            if (i < n) {
                fail(res, "unexpected extra argument '" + std::string(args[i]) + "' after input filename");
                return res;
            }
            break;
        }

        // Bare "-" explicitly selects stdin.
        if (arg == "-") {
            res.read_stdin = true;
            ++i;
            continue;
        }

        // Option / flag starting with '-'.
        if (!arg.empty() && arg.front() == '-') {
            std::string_view name;
            bool has_val = false;
            std::string_view val;
            split_flag(arg, name, has_val, val);

            // ---- Help & Version ----
            if (!has_val && (name == "h" || name == "?" || name == "help")) {
                res.action = CliAction::ShowHelp;
                return res;
            }
            if (!has_val && (name == "version" || name == "V")) {
                res.action = CliAction::ShowVersion;
                return res;
            }

            // ---- Parameter introspection (Z3-style) ----
            if (!has_val && (name == "p" || name == "params")) {
                res.action = CliAction::ShowParams;
                return res;
            }
            if (!has_val && name == "pd") {
                res.action = CliAction::ShowParamsDescr;
                return res;
            }
            if (name == "pm") {
                if (has_val) {
                    if (val.empty()) {
                        res.action = CliAction::ShowModules;
                    } else {
                        res.action = CliAction::ShowModule;
                        res.query_target = std::string(val);
                    }
                } else if (i + 1 < n && !args[i + 1].empty() && args[i + 1].front() != '-' &&
                           args[i + 1].find_first_of("/\\.") == std::string_view::npos &&
                           (args[i + 1] == "global" || OptionRegistry::find_module(args[i + 1]) != nullptr)) {
                    res.action = CliAction::ShowModule;
                    res.query_target = std::string(args[++i]);
                } else {
                    res.action = CliAction::ShowModules;
                }
                return res;
            }
            if (name == "pmmd") {
                if (has_val && !val.empty()) {
                    res.action = CliAction::ShowModuleMd;
                    res.query_target = std::string(val);
                } else if (!has_val && i + 1 < n && !args[i + 1].empty() && args[i + 1].front() != '-') {
                    res.action = CliAction::ShowModuleMd;
                    res.query_target = std::string(args[++i]);
                } else {
                    res.action = CliAction::ShowModules;
                }
                return res;
            }
            if (name == "pp") {
                if (has_val && !val.empty()) {
                    res.action = CliAction::ShowParamDescr;
                    res.query_target = std::string(val);
                } else if (!has_val && i + 1 < n && !args[i + 1].empty() && args[i + 1].front() != '-') {
                    res.action = CliAction::ShowParamDescr;
                    res.query_target = std::string(args[++i]);
                } else {
                    res.action = CliAction::ShowModules;
                }
                return res;
            }

            // ---- Input format & source ----
            if (!has_val && name == "smt2") {
                res.mode = CliInputMode::Smt2;
            } else if (!has_val && (name == "horn" || name == "chc")) {
                res.mode = CliInputMode::Smt2;
                res.horn_mode = true;
            } else if (!has_val && name == "sygus") {
                res.mode = CliInputMode::Smt2;
                res.sygus_mode = true;
            } else if (!has_val && name == "tptp") {
                res.mode = CliInputMode::Tptp;
            } else if (!has_val && (name == "d" || name == "dimacs")) {
                res.mode = CliInputMode::Dimacs;
            } else if (!has_val && name == "wcnf") {
                res.mode = CliInputMode::Wcnf;
            } else if (!has_val && (name == "opb" || name == "pbo")) {
                res.mode = CliInputMode::Opb;
            } else if (!has_val && name == "lp") {
                res.mode = CliInputMode::Lp;
            } else if (!has_val && (name == "in" || name == "stdin")) {
                res.read_stdin = true;
            } else if (name == "file") {
                std::string_view fv;
                if (!require_value(arg, has_val, val, fv)) return res;
                if (!assign_input_file(res, fv)) return res;

            // ---- Resources ----
            } else if (name == "T") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                uint64_t secs = 0;
                if (!parse_u64_strict(sv, secs) ||
                    secs > static_cast<uint64_t>(std::numeric_limits<int64_t>::max() / 1000)) {
                    fail(res, "invalid argument for -T (expected non-negative integer seconds): '" +
                              std::string(sv) + "'");
                    return res;
                }
                push_opt(res, smtlib::TIMEOUT, std::to_string(secs * 1000ULL));
            } else if (name == "t" || name == "timeout") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                int64_t ms = 0;
                if (!parse_i64_strict(sv, ms) || ms < 0) {
                    fail(res, "invalid argument for -t (expected non-negative integer milliseconds): '" +
                              std::string(sv) + "'");
                    return res;
                }
                push_opt(res, smtlib::TIMEOUT, std::string(sv));
            } else if (name == "l" || name == "rlimit") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                int64_t rl = 0;
                if (!parse_i64_strict(sv, rl) || rl < 0) {
                    fail(res, "invalid argument for -l/--rlimit (expected non-negative integer): '" +
                              std::string(sv) + "'");
                    return res;
                }
                push_opt(res, smtlib::REPRODUCIBLE_RESOURCE_LIMIT, std::string(sv));
            } else if (name == "r" || name == "seed" || name == "random-seed") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                int64_t sd = 0;
                if (!parse_i64_strict(sv, sd)) {
                    fail(res, "invalid argument for -r/--seed (expected integer): '" + std::string(sv) + "'");
                    return res;
                }
                push_opt(res, smtlib::RANDOM_SEED, std::string(sv));

            // ---- Output & verbosity ----
            } else if (!has_val && (name == "st" || name == "stats")) {
                res.print_stats = true;
            } else if (!has_val && (name == "no-success")) {
                push_opt(res, smtlib::PRINT_SUCCESS, "false");
            } else if (!has_val && (name == "q" || name == "quiet")) {
                push_opt(res, smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_ERROR));
                push_opt(res, smtlib::PRINT_SUCCESS, "false");
            } else if (!has_val && name == "nw") {
                push_opt(res, smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_ERROR));
            } else if (!has_val && name == "w") {
                push_opt(res, smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_WARN));
            } else if (name == "v") {
                if (!has_val) {
                    push_opt(res, smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_DEBUG));
                } else {
                    int64_t lvl = 0;
                    if (!parse_i64_strict(val, lvl) || lvl < 0) {
                        fail(res, "invalid argument for -v:<level> (expected non-negative integer): '" +
                                  std::string(val) + "'");
                        return res;
                    }
                    push_opt(res, smtlib::VERBOSITY, std::string(val));
                }
            } else if (!has_val && name == "trace") {
                push_opt(res, smtlib::VERBOSITY, std::to_string(LogProxy::LOGLEVEL_TRACE));
            } else if (!has_val && (name == "model" || name == "produce-models")) {
                push_opt(res, smtlib::PRODUCE_MODELS, "true");
            } else if (!has_val && name == "check-models") {
                push_opt(res, smtlib::PRODUCE_MODELS, "true");
                push_opt(res, smtlib::MODEL_CHECK_MODE, "true");
            } else if (name == "model-cores") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                push_opt(res, smtlib::MODEL_CORES, std::string(sv));
            } else if (name == "timeout-core-timeout") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                push_opt(res, smtlib::TIMEOUT_CORE_TIMEOUT, std::string(sv));
            } else if (!has_val && name == "print-cores-full") {
                push_opt(res, smtlib::PRINT_CORES_FULL, "true");
            } else if (!has_val && name == "tptp-print-model") {
                res.tptp_print_model = true;
            } else if (!has_val && name == "tptp-print-proof") {
                res.tptp_print_proof = true;
            } else if (!has_val && name == "ddfriendly") {
                res.ddfriendly = true;

            // ---- Generic -o <opt>[=<val>] ----
            } else if (name == "o") {
                std::string_view spec;
                if (!require_value(arg, has_val, val, spec)) return res;
                size_t eq = spec.find('=');
                std::string_view raw_k = (eq == std::string_view::npos) ? spec : spec.substr(0, eq);
                std::string_view raw_v = (eq == std::string_view::npos) ? std::string_view("true") : spec.substr(eq + 1);
                std::string_view canon = OptionRegistry::resolve_key(raw_k);
                if (canon.empty()) {
                    fail(res, OptionRegistry::format_unknown_error(raw_k));
                    return res;
                }
                push_opt(res, canon, std::string(raw_v));

            // ---- Theory / side-engine convenience switches ----
            } else if (!has_val && name == "strings-fmf") {
                push_opt(res, smtlib::STRINGS_FMF, "true");
            } else if (!has_val && name == "strings-sat-bmc") {
                push_opt(res, smtlib::STRINGS_SAT_BMC, "true");
            } else if (!has_val && name == "check-synth-sol") {
                push_opt(res, smtlib::CHECK_SYNTH_SOL, "true");
            } else if (!has_val && name == "produce-abducts") {
                push_opt(res, smtlib::PRODUCE_ABDUCTS, "true");
            } else if (!has_val && name == "check-abducts") {
                push_opt(res, smtlib::PRODUCE_ABDUCTS, "true");
                push_opt(res, smtlib::CHECK_ABDUCTS, "true");
            } else if (name == "sygus-inst") {
                push_opt(res, smtlib::SYGUS_INST, has_val ? std::string(val) : "on");
            } else if (name == "sygus-inference") {
                push_opt(res, smtlib::SYGUS_INFERENCE, has_val ? std::string(val) : "on");
            } else if (name == "sygus-enum") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                push_opt(res, smtlib::OPT_SYGUS_ENUM, std::string(sv));
            } else if (!has_val && name == "sygus-stream") {
                push_opt(res, smtlib::SYGUS_STREAM, "true");
            } else if (name == "induct") {
                push_opt(res, smtlib::INDUCT_MODE, has_val ? std::string(val) : "try");
            } else if (name == "fmb") {
                push_opt(res, smtlib::FMB_MODE, has_val ? std::string(val) : "try");
            } else if (name == "fo-sup") {
                push_opt(res, smtlib::FO_SUP_MODE, has_val ? std::string(val) : "try");
            } else if (!has_val && name == "fo-sine") {
                push_opt(res, smtlib::FO_SINE, "true");

            // ---- Portfolio driver switches ----
            } else if (!has_val && name == "use-portfolio") {
                res.use_portfolio = true;
            } else if (!has_val && name == "portfolio-dry-run") {
                res.use_portfolio = true;
                res.portfolio_dry_run = true;
            } else if (name == "portfolio-jobs") {
                std::string_view sv;
                if (!require_value(arg, has_val, val, sv)) return res;
                uint64_t j = 0;
                if (!parse_u64_strict(sv, j) || j < 1 || j > 1024) {
                    fail(res, "invalid argument for --portfolio-jobs (expected integer >= 1): '" +
                              std::string(sv) + "'");
                    return res;
                }
                res.portfolio_jobs = static_cast<uint32_t>(j);
            } else if (!has_val && name == "incremental") {
                res.portfolio_incremental = true;

            // ---- Generic GNU-style --<param>=<val> / --<module>.<param>=<val> ----
            } else if (has_val) {
                if (std::string_view canon = OptionRegistry::resolve_key(name); !canon.empty()) {
                    push_opt(res, canon, std::string(val));
                } else {
                    fail(res, "unknown command line option '" + std::string(arg) +
                              "'\n" + OptionRegistry::format_unknown_error(name));
                    return res;
                }
            } else {
                // Accept bare boolean flag (--<module>.<bool_param> -> true) or
                // space-separated non-boolean option (--<module>.<param> <value>).
                const OptionDescriptor* d = OptionRegistry::find(name);
                if (d) {
                    if (d->kind == OptionKind::Bool) {
                        push_opt(res, d->canonical_key, "true");
                    } else {
                        std::string_view sv;
                        if (!require_value(arg, false, {}, sv)) return res;
                        push_opt(res, d->canonical_key, std::string(sv));
                    }
                } else {
                    fail(res, "unknown command line option: '" + std::string(arg) +
                              "'\nFor usage information: helix -h");
                    return res;
                }
            }
            ++i;
            continue;
        }

        // Non-flag argument: either Z3-style `param=value` / `module.param=value` or an input file.
        size_t eq = arg.find('=');
        if (eq != std::string_view::npos && !arg.empty() && arg.front() != '"') {
            std::string_view lhs = arg.substr(0, eq);
            std::string_view rhs = arg.substr(eq + 1);
            if (std::string_view canon = OptionRegistry::resolve_key(lhs); !canon.empty()) {
                push_opt(res, canon, std::string(rhs));
                ++i;
                continue;
            }
            // A dotted key without path separators denotes a module parameter even if rhs looks like a path.
            const bool dotted_mod_key = (lhs.find('.') != std::string_view::npos &&
                                         lhs.find_first_of("/\\") == std::string_view::npos);
            if (dotted_mod_key) {
                fail(res, OptionRegistry::format_unknown_error(lhs));
                return res;
            }
            // Otherwise, if the token looks like a file path or has a known input extension, treat as filename.
            const bool looks_like_file = (arg.find_first_of("/\\") != std::string_view::npos) ||
                                         has_known_input_extension(arg);
            if (looks_like_file && res.input_file.empty()) {
                if (!assign_input_file(res, arg)) return res;
                ++i;
                continue;
            }
            fail(res, OptionRegistry::format_unknown_error(lhs));
            return res;
        }

        // Positional input filename.
        if (!assign_input_file(res, arg)) return res;
        ++i;
    }

    if (res.read_stdin && !res.input_file.empty()) {
        fail(res, "cannot specify both '-in' (stdin) and input file '" + res.input_file + "'");
        return res;
    }
    return res;
}

CliInputMode resolve_cli_input_mode(const CliParseResult& parsed, bool& out_sygus_mode) {
    out_sygus_mode = parsed.sygus_mode;
    if (parsed.mode != CliInputMode::Auto) return parsed.mode;
    if (parsed.horn_mode || parsed.sygus_mode || parsed.input_file.empty()) {
        return CliInputMode::Smt2;
    }
    const std::string_view f = parsed.input_file;
    if (ends_ci(f, ".p") || ends_ci(f, ".tptp") || ends_ci(f, ".fof") || ends_ci(f, ".tff")) {
        return CliInputMode::Tptp;
    }
    if (ends_ci(f, ".sl") || ends_ci(f, ".sy")) {
        out_sygus_mode = true;
        return CliInputMode::Smt2;
    }
    if (ends_ci(f, ".wcnf")) return CliInputMode::Wcnf;
    if (ends_ci(f, ".opb"))  return CliInputMode::Opb;
    if (ends_ci(f, ".lp"))   return CliInputMode::Lp;
    if (ends_ci(f, ".dimacs") || ends_ci(f, ".cnf")) return CliInputMode::Dimacs;
    return CliInputMode::Smt2;
}

void format_cli_version(std::ostream& out) {
    out << "Helix 0.1.0 ("
#if defined(__LP64__) || defined(_WIN64)
        << "64-bit"
#else
        << "32-bit"
#endif
        << ")\n";
}

void format_cli_usage(std::ostream& out) {
    format_cli_version(out);
    out << "Usage: helix [options] [param=value ...] [module.param=value ...] [file]\n"
        << "Arguments may appear in any order. If no file is given, stdin is read.\n"
        << "\nInput format:\n"
        << "  -smt2                  Parse input as SMT-LIB 2.6 script (default).\n"
        << "  -horn, --chc           Parse input as CHC/Horn SMT-LIB 2 (implicit HORN logic & EOF check-sat).\n"
        << "  -sygus, --sygus        Parse input as SyGuS-IF script (auto-detected for .sl/.sy).\n"
        << "  -tptp, --tptp          Parse input as TPTP CNF/FOF/TFF/TF1 (auto-detected for .p/.tptp).\n"
        << "  -dimacs, -d            Parse input as DIMACS CNF (auto-detected for .dimacs/.cnf).\n"
        << "  -wcnf                  Parse input as MaxSAT WCNF (auto-detected for .wcnf).\n"
        << "  -opb, -pbo             Parse input as Pseudo-Boolean OPB (auto-detected for .opb).\n"
        << "  -lp                    Parse input as CPLEX LP (auto-detected for .lp).\n"
        << "  -in, --stdin           Read input explicitly from standard input.\n"
        << "  -file:<path>           Specify input file explicitly.\n"
        << "  --                     Stop option parsing; treat next argument as input filename.\n"
        << "\nParameters & introspection (Z3-style):\n"
        << "  param=value            Set a global parameter (e.g. timeout=5000, produce_models=true).\n"
        << "  module.param=value     Set a module parameter (e.g. opt.priority=box, opt.bv_box_engine=bit_level,\n"
        << "                         opt.bv_box_threads=4, chc.engine=spacer, sat.solver=cadical).\n"
        << "  -o <opt>[=<value>]     Set SMT-LIB option :<opt> (default value: true).\n"
        << "  -p                     Display all global and module parameters with current values.\n"
        << "  -pd                    Display all global and module parameters with descriptions.\n"
        << "  -pm[:<module>]         List parameter modules, or display all parameters of <module>.\n"
        << "  -pmmd:<module>         Display parameters of <module> in Markdown format.\n"
        << "  -pp:<name>             Display full description of parameter or module <name>.\n"
        << "\nResources:\n"
        << "  -T:<sec>               Set per check-sat timeout in seconds.\n"
        << "  -t:<ms>, -t <ms>       Set per check-sat timeout in milliseconds.\n"
        << "  -l <num>, --rlimit=<n> Set reproducible resource limit per check-sat.\n"
        << "  -r <num>, --seed=<n>   Set random seed.\n"
        << "\nOutput & diagnostics:\n"
        << "  -st, --stats           Print statistics and phase timings to stderr on exit.\n"
        << "  -model, --produce-models  Enable model production (:produce-models true).\n"
        << "  --check-models         Enable model production and internal assertion checking.\n"
        << "  --model-cores=<m>      Restrict get-model output to a model core (none|simple|non-implied).\n"
        << "  --timeout-core-timeout=<ms>  Per-subsolver timeout for get-timeout-core (default: 1000).\n"
        << "  --print-cores-full     Print full assertions instead of :named labels in timeout cores.\n"
        << "  --tptp-print-model     Print SZS FiniteModel output for TPTP benchmarks.\n"
        << "  --tptp-print-proof     Print SZS Proof (TSTP) output for TPTP benchmarks.\n"
        << "  -no-success            Suppress 'success' responses (:print-success false).\n"
        << "  -q, --quiet            Error-only verbosity and suppress 'success'.\n"
        << "  -nw                    Disable warnings (error-only verbosity).\n"
        << "  -w                     Warning verbosity level.\n"
        << "  -v[:<level>]           Debug verbosity (bare -v) or explicit level 0..6 (-v:3).\n"
        << "  -trace                 Trace verbosity level.\n"
        << "\nSide engines & portfolio:\n"
        << "  --induct[=mode]        Standalone induction engine (off|try|only; bare: try).\n"
        << "  --fmb[=mode]           Standalone Finite Model Builder (off|try|only; bare: try).\n"
        << "  --fo-sup[=mode]        Standalone Superposition + AVATAR (off|try|only; bare: try).\n"
        << "  --fo-sine              Enable SInE premise filtering inside --fo-sup.\n"
        << "  --strings-fmf          Enable length-bounded finite model finding for strings.\n"
        << "  --strings-sat-bmc      Enable CaDiCaL bounded SAT solver for word equations.\n"
        << "  --check-synth-sol      Independently verify every synthesized SyGuS solution.\n"
        << "  --produce-abducts      Enable abduction generation (get-abduct / get-abduct-next).\n"
        << "  --check-abducts        Enable and verify every produced abduct.\n"
        << "  --sygus-inst[=mode]    SyGuS quantifier instantiation (off|auto|on|only; bare: on).\n"
        << "  --sygus-inference[=m]  SyGuS function inference (off|try|on; bare: on).\n"
        << "  --sygus-enum=<mode>    SyGuS AST enumerator (auto|fast|smart).\n"
        << "  --sygus-stream         Stream multiple SyGuS solutions.\n"
        << "  --use-portfolio        Enable staged C++ portfolio driver (parse once, fork COW).\n"
        << "  --portfolio-dry-run    Print selected portfolio strategy stages and exit.\n"
        << "  --portfolio-jobs <N>   Max concurrent portfolio worker processes (default: 1).\n"
        << "  --incremental          Hint incremental mode for portfolio driver.\n"
        << "\nMiscellaneous:\n"
        << "  -h, -?, --help         Print this help message and exit.\n"
        << "  -version, --version    Print version information and exit.\n"
        << "  -ddfriendly            Accepted for compatibility with delta-debugging harnesses.\n";
}

} // namespace helix
