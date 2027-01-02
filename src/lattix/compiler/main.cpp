#include "ast.hpp"
#include "codegen.hpp"
#include "hir.hpp"
#include "mir.hpp"
#include "opt_covering.hpp"
#include "opt_join_wcoj.hpp"
#include "opt_magic.hpp"
#include "parser.hpp"
#include "souffle_parser.hpp"
#include "souffle_sema.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifndef _WIN32
#include <sys/wait.h>
#endif

namespace fs = std::filesystem;

namespace {

void print_usage(std::ostream& os) {
    os << "Usage:\n"
       << "  lattixc <input.lattix|input.ascent|input.dl> -o <output.hpp> [options]\n"
       << "  lattixc --run <input.lattix|input.ascent|input.dl> [options] [-- arg...]\n\n"
       << "Options:\n"
       << "  -o <file>               Output C++20 header path\n"
       << "  --namespace <ns>        Wrap generated struct in namespace <ns>\n"
       << "  --frontend <mode>       Select frontend: auto (default), lattix, souffle\n"
       << "  --souffle               Alias for --frontend souffle\n"
       << "  --souffle-parse-only    Parse Souffle .dl file and exit (syntax check)\n"
       << "  --emit-lattix           Print lowered Lattix IR for Souffle .dl input\n"
       << "  --emit-main             Emit Souffle-compatible CLI main() in generated header\n"
       << "  --struct <name>         Generated struct name for Souffle input (default: SouffleProgram)\n"
       << "  -F <dir>, --fact-dir    Souffle input fact directory (for --run)\n"
       << "  -D <dir>, --output-dir  Souffle output directory or '-' for stdout (for --run)\n"
       << "  -j <n>, --jobs <n>      Number of threads (for --run; >1 enables --par)\n"
       << "  --par                   Enable lock-free parallel execution\n"
       << "  --inter-rule-par        Enable inter-rule parallelism (implies --par)\n"
       << "  --wcoj                  Enable WCOJ Leapfrog Triejoin planner\n"
       << "  --covering              Enable Dilworth minimal covering B-Tree indices\n"
       << "  --magic                 Enable query-driven Magic Sets demand rewriting\n"
       << "  --measure-rule-times    Record per-rule execution timings\n"
       << "  --no-line               Omit #line directives in generated header\n"
       << "  --emit-mir              Print MIR summary\n"
       << "  --emit-dot              Print SCC dependency graph in Graphviz DOT format\n"
       << "  -I <dir>                Add include directory (for include_source!, Souffle #include, --run)\n"
       << "  --run                   Compile with C++20 -O3 (content-hashed cache) and run\n"
       << "  --cxx <compiler>        C++ compiler for --run (default: $CXX or clang++)\n"
       << "  -h, --help              Show this help\n";
}

bool ends_with_ci(std::string_view s, std::string_view suffix) {
    if (s.size() < suffix.size()) return false;
    const std::size_t off = s.size() - suffix.size();
    for (std::size_t i = 0; i < suffix.size(); ++i) {
        unsigned char a = static_cast<unsigned char>(s[off + i]);
        unsigned char b = static_cast<unsigned char>(suffix[i]);
        if (std::tolower(a) != std::tolower(b)) return false;
    }
    return true;
}

std::uint64_t fnv1a_64(std::string_view data) {
    std::uint64_t h = 14695981039346656037ULL;
    for (unsigned char c : data) {
        h ^= static_cast<std::uint64_t>(c);
        h *= 1099511628211ULL;
    }
    return h;
}

std::string hex64(std::uint64_t v) {
    std::ostringstream os;
    os << std::hex << std::setw(16) << std::setfill('0') << v;
    return os.str();
}

std::string shell_quote(const std::string& s) {
    std::string out = "'";
    for (char c : s) {
        if (c == '\'') {
            out += "'\\''";
        } else {
            out.push_back(c);
        }
    }
    out.push_back('\'');
    return out;
}

int decode_exit_code(int raw_status) {
#ifndef _WIN32
    if (WIFEXITED(raw_status)) {
        return WEXITSTATUS(raw_status);
    }
    if (WIFSIGNALED(raw_status)) {
        return 128 + WTERMSIG(raw_status);
    }
#endif
    return raw_status;
}

bool has_user_main(const lattix::compiler::MirProgram& mir) {
    auto check = [](const std::string& code) {
        return code.find("main(") != std::string::npos ||
               code.find("main (") != std::string::npos;
    };
    for (const auto& vb : mir.bottom_verbatim) {
        if (check(vb.code)) return true;
    }
    for (const auto& vb : mir.top_verbatim) {
        if (check(vb.code)) return true;
    }
    return false;
}

std::vector<std::string> detect_runtime_include_dirs(
    const char* argv0,
    const std::vector<std::string>& user_includes) {
    std::vector<std::string> dirs;
    auto try_add = [&](const fs::path& p) {
        std::error_code ec;
        if (fs::exists(p / "lattix" / "lattix.hpp", ec)) {
            std::string s = fs::weakly_canonical(p, ec).string();
            if (!ec && std::find(dirs.begin(), dirs.end(), s) == dirs.end()) {
                dirs.push_back(s);
            }
        }
    };

    for (const auto& inc : user_includes) {
        try_add(fs::path(inc));
    }

#ifdef LATTIX_DEFAULT_INCLUDE_DIR
    try_add(fs::path(LATTIX_DEFAULT_INCLUDE_DIR));
#endif

    // Search relative to current working directory and executable location
    std::error_code ec;
    fs::path cwd = fs::current_path(ec);
    if (!ec) {
        try_add(cwd / "src");
        try_add(cwd / "src" / "lattix" / "include");
        try_add(cwd);
    }

    if (argv0 && argv0[0] != '\0') {
        fs::path exe = fs::weakly_canonical(fs::path(argv0), ec);
        if (!ec) {
            fs::path cur = exe.parent_path();
            for (int depth = 0; depth < 6 && !cur.empty(); ++depth) {
                try_add(cur / "src");
                try_add(cur / "include");
                try_add(cur);
                if (cur == cur.parent_path()) break;
                cur = cur.parent_path();
            }
        }
    }
    return dirs;
}

int run_jit_cache(
    const char* argv0,
    const lattix::compiler::MirProgram& mir,
    const std::string& generated_hpp,
    const std::string& cxx_override,
    const std::vector<std::string>& user_includes,
    const std::vector<std::string>& run_args) {
    std::string cxx = cxx_override;
    if (cxx.empty()) {
        if (const char* env_cxx = std::getenv("CXX"); env_cxx && env_cxx[0] != '\0') {
            cxx = env_cxx;
        } else {
            cxx = "clang++";
        }
    }

    // Build wrapper .cpp source (strip leading `#pragma once` so clang/gcc emits 0 warnings in .cpp)
    std::string_view body_view = generated_hpp;
    if (body_view.rfind("#pragma once\n", 0) == 0) {
        body_view.remove_prefix(13);
    }
    std::ostringstream cpp_os;
    cpp_os << body_view << "\n";
    if (!has_user_main(mir)) {
        cpp_os << "#include <iostream>\n";
        cpp_os << "int main() {\n";
        std::string qual = mir.config.target_namespace.empty()
                               ? mir.struct_decl.name
                               : (mir.config.target_namespace + "::" + mir.struct_decl.name);
        cpp_os << "    " << qual << " prog;\n";
        cpp_os << "    prog.run();\n";
        cpp_os << "    std::cout << prog.relation_sizes_summary();\n";
        cpp_os << "    return 0;\n";
        cpp_os << "}\n";
    }
    const std::string cpp_src = cpp_os.str();

    auto runtime_inc_dirs = detect_runtime_include_dirs(argv0, user_includes);

    // Content hash covers generated source + compiler + include paths
    std::ostringstream hash_input;
    hash_input << cxx << "\n" << cpp_src << "\n";
    for (const auto& d : user_includes) hash_input << "I:" << d << "\n";
    for (const auto& d : runtime_inc_dirs) hash_input << "R:" << d << "\n";
    const std::string key = hex64(fnv1a_64(hash_input.str()));

    std::error_code ec;
    fs::path cache_dir = fs::temp_directory_path(ec) / "lattixc_cache";
    if (ec) {
        cache_dir = fs::path("/tmp/lattixc_cache");
    }
    fs::create_directories(cache_dir, ec);

    fs::path src_path = cache_dir / (key + ".cpp");
    fs::path bin_path = cache_dir / (key + ".bin");

    if (!fs::exists(bin_path, ec)) {
        {
            std::ofstream ofs(src_path);
            if (!ofs) {
                std::cerr << "lattixc: error: cannot write temporary source `" << src_path.string() << "`\n";
                return 1;
            }
            ofs << cpp_src;
        }

        fs::path tmp_bin = cache_dir / (key + ".tmp.bin");
        std::ostringstream cmd;
        cmd << shell_quote(cxx) << " -std=c++20 -O3 -pthread";
        for (const auto& d : user_includes) {
            cmd << " -I" << shell_quote(d);
        }
        for (const auto& d : runtime_inc_dirs) {
            cmd << " -I" << shell_quote(d);
        }
        cmd << " " << shell_quote(src_path.string())
            << " -o " << shell_quote(tmp_bin.string());

        int compile_rc = std::system(cmd.str().c_str());
        if (compile_rc != 0) {
            std::cerr << "lattixc: C++ compilation failed (command: " << cmd.str() << ")\n";
            return decode_exit_code(compile_rc);
        }
        fs::rename(tmp_bin, bin_path, ec);
        if (ec) {
            // Concurrent process may have populated cache; fallback to tmp_bin if rename failed
            if (!fs::exists(bin_path)) {
                bin_path = tmp_bin;
            }
        }
    }

    std::ostringstream run_cmd;
    run_cmd << shell_quote(bin_path.string());
    for (const auto& a : run_args) {
        run_cmd << " " << shell_quote(a);
    }
    int run_rc = std::system(run_cmd.str().c_str());
    return decode_exit_code(run_rc);
}

} // namespace

int main(int argc, char** argv) {
    using namespace lattix::compiler;

    CompilerOptions opts;
    std::string input_file;
    std::string output_file;
    std::string cxx_override;
    std::string frontend_mode = "auto";
    std::string souffle_struct_name = "SouffleProgram";
    std::string fact_dir;
    std::string out_dir;
    int jobs = 0;
    bool run_mode = false;
    bool emit_mir = false;
    bool emit_dot = false;
    bool emit_lattix = false;
    bool emit_main = false;
    bool souffle_parse_only = false;
    std::vector<std::string> run_args;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--") {
            for (int j = i + 1; j < argc; ++j) {
                run_args.emplace_back(argv[j]);
            }
            break;
        }
        if (arg == "-h" || arg == "--help") {
            print_usage(std::cout);
            return 0;
        }
        if (arg == "-o" || arg == "--out") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing filename after `" << arg << "`\n";
                return 1;
            }
            output_file = argv[++i];
        } else if (arg == "--namespace") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing namespace name after `--namespace`\n";
                return 1;
            }
            opts.target_namespace = argv[++i];
        } else if (arg == "--frontend") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing mode after `--frontend`\n";
                return 1;
            }
            frontend_mode = argv[++i];
            if (frontend_mode == "ascent") {
                frontend_mode = "lattix"; // backward-compatible alias
            }
            if (frontend_mode != "auto" && frontend_mode != "lattix" && frontend_mode != "souffle") {
                std::cerr << "lattixc: error: unknown frontend `" << frontend_mode
                          << "` (expected auto, lattix, or souffle)\n";
                return 1;
            }
        } else if (arg == "--souffle") {
            frontend_mode = "souffle";
        } else if (arg == "--souffle-parse-only") {
            souffle_parse_only = true;
            frontend_mode = "souffle";
        } else if (arg == "--emit-lattix" || arg == "--emit-ascent") {
            emit_lattix = true;
        } else if (arg == "--emit-main") {
            emit_main = true;
        } else if (arg == "--struct") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing name after `--struct`\n";
                return 1;
            }
            souffle_struct_name = argv[++i];
        } else if (arg == "-F" || arg == "--fact-dir") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing directory after `" << arg << "`\n";
                return 1;
            }
            fact_dir = argv[++i];
        } else if (arg.rfind("-F", 0) == 0 && arg.size() > 2) {
            fact_dir = arg.substr(2);
        } else if (arg == "-D" || arg == "--output-dir") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing directory after `" << arg << "`\n";
                return 1;
            }
            out_dir = argv[++i];
        } else if (arg.rfind("-D", 0) == 0 && arg.size() > 2) {
            out_dir = arg.substr(2);
        } else if (arg == "-j" || arg == "--jobs") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing thread count after `" << arg << "`\n";
                return 1;
            }
            jobs = std::atoi(argv[++i]);
            if (jobs > 1) opts.parallel = true;
        } else if (arg.rfind("-j", 0) == 0 && arg.size() > 2) {
            jobs = std::atoi(arg.c_str() + 2);
            if (jobs > 1) opts.parallel = true;
        } else if (arg == "-I") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing directory after `-I`\n";
                return 1;
            }
            opts.include_dirs.emplace_back(argv[++i]);
        } else if (arg.rfind("-I", 0) == 0 && arg.size() > 2) {
            opts.include_dirs.emplace_back(arg.substr(2));
        } else if (arg == "--par") {
            opts.parallel = true;
        } else if (arg == "--inter-rule-par") {
            opts.parallel = true;
            opts.inter_rule_parallelism = true;
        } else if (arg == "--wcoj") {
            opts.wcoj = true;
        } else if (arg == "--covering") {
            opts.covering_indices = true;
        } else if (arg == "--magic") {
            opts.magic_sets = true;
        } else if (arg == "--measure-rule-times") {
            opts.measure_rule_times = true;
        } else if (arg == "--no-line") {
            opts.emit_line_directives = false;
        } else if (arg == "--emit-mir") {
            emit_mir = true;
        } else if (arg == "--emit-dot") {
            emit_dot = true;
        } else if (arg == "--run") {
            run_mode = true;
        } else if (arg == "--cxx") {
            if (i + 1 >= argc) {
                std::cerr << "lattixc: error: missing compiler path after `--cxx`\n";
                return 1;
            }
            cxx_override = argv[++i];
        } else if (!arg.empty() && arg[0] == '-') {
            std::cerr << "lattixc: error: unknown option `" << arg << "`\n";
            return 1;
        } else {
            if (!input_file.empty()) {
                std::cerr << "lattixc: error: multiple input files specified (`" << input_file
                          << "` and `" << arg << "`)\n";
                return 1;
            }
            input_file = arg;
        }
    }

    if (input_file.empty()) {
        std::cerr << "lattixc: error: no input file specified\n";
        print_usage(std::cerr);
        return 1;
    }

    const bool is_souffle =
        (frontend_mode == "souffle") ||
        (frontend_mode == "auto" && ends_with_ci(input_file, ".dl"));

    try {
        ProgramAst ast;
        if (is_souffle) {
            souffle::ParseOptions popts;
            popts.include_dirs = opts.include_dirs;
            souffle::SouffleProgram sprog = souffle::parse_souffle_file(input_file, popts);
            if (souffle_parse_only) {
                return 0;
            }
            souffle::LowerOptions lopts;
            lopts.struct_name = souffle_struct_name;
            lopts.target_namespace = opts.target_namespace;
            lopts.emit_main = run_mode || emit_main;
            lopts.emit_lattix_debug = emit_lattix;
            lopts.parallel = opts.parallel;
            souffle::LowerResult lowered = souffle::lower_souffle_to_lattix(sprog, lopts);
            if (emit_lattix) {
                std::ostream& target =
                    (output_file.empty() && !run_mode) ? std::cout : std::cerr;
                target << lowered.lattix_debug_text;
            }
            ast = std::move(lowered.lattix_ast);

            // Forward Souffle runtime CLI flags (-F, -D, -j) to the cached runnable binary
            if (run_mode) {
                std::vector<std::string> souffle_args;
                if (!fact_dir.empty()) {
                    souffle_args.emplace_back("-F");
                    souffle_args.emplace_back(fact_dir);
                }
                if (!out_dir.empty()) {
                    souffle_args.emplace_back("-D");
                    souffle_args.emplace_back(out_dir);
                }
                if (jobs > 0) {
                    souffle_args.emplace_back("-j");
                    souffle_args.emplace_back(std::to_string(jobs));
                }
                souffle_args.insert(souffle_args.end(), run_args.begin(), run_args.end());
                run_args = std::move(souffle_args);
            }
        } else {
            ast = parse_lattix_file(input_file, opts.include_dirs);
        }

        HirProgram hir = compile_to_hir(ast, opts);

        if (hir.config.magic_sets && !hir.queries.empty()) {
            (void)apply_magic_sets(hir);
        }

        MirProgram mir = compile_hir_to_mir(hir);
        optimize_mir_join_and_wcoj(mir);
        compute_covering_indices(mir);

        if (emit_mir) {
            std::ostream& target = (output_file.empty() && !run_mode) ? std::cout : std::cerr;
            target << emit_mir_text(mir);
        }
        if (emit_dot) {
            std::ostream& target = (output_file.empty() && !run_mode) ? std::cout : std::cerr;
            target << emit_dot_graph(mir);
        }

        if (run_mode) {
            std::string hpp = generate_cpp_header(mir);
            return run_jit_cache(argv[0], mir, hpp, cxx_override, opts.include_dirs, run_args);
        }

        if (!output_file.empty()) {
            std::string hpp = generate_cpp_header(mir);
            fs::path out_p(output_file);
            if (out_p.has_parent_path()) {
                std::error_code ec;
                fs::create_directories(out_p.parent_path(), ec);
            }
            std::ofstream ofs(out_p);
            if (!ofs) {
                std::cerr << "lattixc: error: cannot write output file `" << output_file << "`\n";
                return 1;
            }
            ofs << hpp;
        } else if (!emit_mir && !emit_dot && !emit_lattix) {
            std::cout << generate_cpp_header(mir);
        }
    } catch (const CompileError& err) {
        std::cerr << err.what() << "\n";
        return 1;
    } catch (const std::exception& err) {
        std::cerr << "lattixc: internal error: " << err.what() << "\n";
        return 1;
    }

    return 0;
}
