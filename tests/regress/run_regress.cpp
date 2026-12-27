// Lightweight SMT-LIB 2 and SyGuS-IF regression runner for Helix.
//
// Usage:
//   helix_run_regress <helix-binary> <test.(smt2|sy|sl)> [<extra-opt>...]
//
// Expected output resolution:
//   1. If a sibling <stem>.expect file exists:
//      - If no line starts with '@', stdout must match it verbatim
//        (ignoring \r and leading/trailing whitespace).
//      - Sentinel directives for synthesis / abduction / find-synth outputs:
//        `@synth-sat [N]`      : stdout starts with '(', ends with ')', contains >= N `(define-fun `
//                                (default N=1), and contains no `(error`.
//        `@abduct-sat [N]`     : stdout contains >= N `(define-fun ` lines (default N=1), no `fail`,
//                                and no `(error`.
//        `@nonempty-output`    : non-empty stdout without `(error` or `fail`.
//        `@nonempty-lines N`   : >= N non-empty non-`fail` lines without `(error`.
//        Multi-line `.expect` files may combine `@abduct-sat`, `@nonempty-output`, `@any-nonerror`,
//        and literal lines matched line-by-line.
//   2. Otherwise:
//      - For `.sy`/`.sl` files, defaults to `@synth-sat` (solutions are independently verified
//        when `--check-synth-sol` is passed).
//      - For `.smt2` files, expected check-sat results are read in order from
//        `(set-info :status sat|unsat|unknown)` directives.
//
// In all modes the solver must exit with status 0 and emit nothing on stderr.

#include <cctype>
#include <cerrno>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <poll.h>
#include <sstream>
#include <string>
#include <string_view>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

namespace {

std::string strip(std::string_view s) {
    constexpr std::string_view ws = " \t\n\r\v\f";
    size_t start = s.find_first_not_of(ws);
    if (start == std::string_view::npos) {
        return "";
    }
    size_t end = s.find_last_not_of(ws);
    return std::string(s.substr(start, end - start + 1));
}

std::string read_file(const std::filesystem::path& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        throw std::runtime_error("cannot open file: " + path.string());
    }
    std::ostringstream ss;
    ss << in.rdbuf();
    std::string text = ss.str();
    std::erase(text, '\r');
    return text;
}

std::string normalize_lines(std::string_view s) {
    std::string out;
    size_t pos = 0;
    while (pos <= s.size()) {
        size_t nl = s.find('\n', pos);
        std::string_view line = (nl == std::string_view::npos) ? s.substr(pos) : s.substr(pos, nl - pos);
        std::string trimmed = strip(line);
        if (!trimmed.empty()) {
            if (!out.empty()) {
                out.push_back('\n');
            }
            out += trimmed;
        }
        if (nl == std::string_view::npos) {
            break;
        }
        pos = nl + 1;
    }
    return out;
}

std::vector<std::string> tokenize_smtlib(std::string_view text) {
    std::vector<std::string> tokens;
    size_t i = 0;
    const size_t n = text.size();
    while (i < n) {
        char c = text[i];
        if (std::isspace(static_cast<unsigned char>(c))) {
            ++i;
            continue;
        }
        if (c == ';') {
            while (i < n && text[i] != '\n') {
                ++i;
            }
            continue;
        }
        if (c == '(' || c == ')') {
            tokens.emplace_back(1, c);
            ++i;
            continue;
        }
        if (c == '"') {
            size_t start = i++;
            while (i < n) {
                if (text[i] == '"') {
                    ++i;
                    if (i < n && text[i] == '"') {
                        ++i; // escaped quote ""
                        continue;
                    }
                    break;
                }
                ++i;
            }
            tokens.emplace_back(text.substr(start, i - start));
            continue;
        }
        if (c == '|') {
            size_t start = i++;
            while (i < n && text[i] != '|') {
                ++i;
            }
            if (i < n) {
                ++i;
            }
            tokens.emplace_back(text.substr(start, i - start));
            continue;
        }
        size_t start = i;
        while (i < n && !std::isspace(static_cast<unsigned char>(text[i])) &&
               text[i] != '(' && text[i] != ')' && text[i] != ';') {
            ++i;
        }
        tokens.emplace_back(text.substr(start, i - start));
    }
    return tokens;
}

std::vector<std::string> extract_expected_statuses(std::string_view smt_text) {
    auto tokens = tokenize_smtlib(smt_text);
    std::vector<std::string> statuses;
    for (size_t i = 0; i + 4 < tokens.size(); ++i) {
        if (tokens[i] == "(" && tokens[i + 1] == "set-info" &&
            tokens[i + 2] == ":status" && tokens[i + 4] == ")") {
            const auto& val = tokens[i + 3];
            if (val == "sat" || val == "unsat" || val == "unknown") {
                statuses.push_back(val);
            }
        }
    }
    return statuses;
}

struct ProcResult {
    int exit_code = -1;
    int term_signal = 0;
    std::string stdout_text;
    std::string stderr_text;
};

ProcResult run_process(const std::vector<std::string>& args) {
    int out_pipe[2] = {-1, -1};
    int err_pipe[2] = {-1, -1};
    if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0) {
        throw std::runtime_error(std::string("pipe failed: ") + std::strerror(errno));
    }

    pid_t pid = fork();
    if (pid < 0) {
        int saved = errno;
        close(out_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[0]);
        close(err_pipe[1]);
        throw std::runtime_error(std::string("fork failed: ") + std::strerror(saved));
    }

    if (pid == 0) {
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[0]);
        close(err_pipe[1]);

        std::vector<char*> argv;
        argv.reserve(args.size() + 1);
        for (const auto& a : args) {
            argv.push_back(const_cast<char*>(a.c_str()));
        }
        argv.push_back(nullptr);
        execvp(argv[0], argv.data());
        _exit(127);
    }

    close(out_pipe[1]);
    close(err_pipe[1]);

    pollfd fds[2] = {
        {out_pipe[0], POLLIN, 0},
        {err_pipe[0], POLLIN, 0},
    };
    bool open[2] = {true, true};
    ProcResult res;
    char buf[8192];

    while (open[0] || open[1]) {
        int pr = poll(fds, 2, -1);
        if (pr < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        for (int idx = 0; idx < 2; ++idx) {
            if (!open[idx] || (fds[idx].revents & (POLLIN | POLLHUP | POLLERR)) == 0) {
                continue;
            }
            ssize_t n = read(fds[idx].fd, buf, sizeof(buf));
            if (n > 0) {
                std::string& dst = (idx == 0) ? res.stdout_text : res.stderr_text;
                dst.append(buf, static_cast<size_t>(n));
            } else if (n == 0 || (n < 0 && errno != EINTR)) {
                close(fds[idx].fd);
                fds[idx].fd = -1;
                open[idx] = false;
            }
        }
    }
    if (open[0]) close(out_pipe[0]);
    if (open[1]) close(err_pipe[0]);

    int status = 0;
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {
    }
    if (WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        res.term_signal = WTERMSIG(status);
    }

    std::erase(res.stdout_text, '\r');
    std::erase(res.stderr_text, '\r');
    return res;
}

std::vector<std::string> split_nonempty_lines(std::string_view s) {
    std::vector<std::string> lines;
    size_t pos = 0;
    while (pos <= s.size()) {
        size_t nl = s.find('\n', pos);
        std::string_view line = (nl == std::string_view::npos) ? s.substr(pos) : s.substr(pos, nl - pos);
        std::string trimmed = strip(line);
        if (!trimmed.empty()) {
            lines.push_back(std::move(trimmed));
        }
        if (nl == std::string_view::npos) {
            break;
        }
        pos = nl + 1;
    }
    return lines;
}

size_t count_substring(std::string_view haystack, std::string_view needle) {
    if (needle.empty()) return 0;
    size_t count = 0;
    size_t pos = 0;
    while ((pos = haystack.find(needle, pos)) != std::string_view::npos) {
        ++count;
        pos += needle.size();
    }
    return count;
}

bool check_sentinel_expect(const std::vector<std::string>& exp_lines,
                           const std::string& actual_out,
                           std::string& out_reason) {
    if (actual_out.find("(error") != std::string::npos) {
        out_reason = "output contains solver error";
        return false;
    }
    if (exp_lines.size() == 1) {
        const std::string& d = exp_lines[0];
        if (d == "@synth-sat" || d.starts_with("@synth-sat ")) {
            size_t min_defs = 1;
            if (d.starts_with("@synth-sat ")) {
                min_defs = static_cast<size_t>(std::stoul(strip(std::string_view(d).substr(11))));
            }
            if (actual_out.empty() || actual_out.front() != '(' || actual_out.back() != ')') {
                out_reason = "expected parenthesized SyGuS solution output";
                return false;
            }
            size_t found = count_substring(actual_out, "(define-fun ");
            if (found < min_defs) {
                out_reason = "expected at least " + std::to_string(min_defs) +
                             " (define-fun ...) entries, got " + std::to_string(found);
                return false;
            }
            return true;
        }
        if (d == "@abduct-sat" || d.starts_with("@abduct-sat ")) {
            size_t min_defs = 1;
            if (d.starts_with("@abduct-sat ")) {
                min_defs = static_cast<size_t>(std::stoul(strip(std::string_view(d).substr(12))));
            }
            auto act_lines = split_nonempty_lines(actual_out);
            size_t def_count = 0;
            for (const auto& ln : act_lines) {
                if (ln == "fail") {
                    out_reason = "unexpected fail in abduction output";
                    return false;
                }
                if (ln.starts_with("(define-fun ")) ++def_count;
            }
            if (def_count < min_defs) {
                out_reason = "expected at least " + std::to_string(min_defs) +
                             " abduct (define-fun ...) lines, got " + std::to_string(def_count);
                return false;
            }
            return true;
        }
        if (d == "@nonempty-output") {
            if (actual_out.empty() || actual_out == "fail") {
                out_reason = "expected non-empty non-fail output";
                return false;
            }
            return true;
        }
        if (d.starts_with("@nonempty-lines ")) {
            size_t min_lines = static_cast<size_t>(std::stoul(strip(std::string_view(d).substr(16))));
            auto act_lines = split_nonempty_lines(actual_out);
            size_t ok_lines = 0;
            for (const auto& ln : act_lines) {
                if (ln != "fail") ++ok_lines;
            }
            if (ok_lines < min_lines) {
                out_reason = "expected at least " + std::to_string(min_lines) +
                             " non-fail output lines, got " + std::to_string(ok_lines);
                return false;
            }
            return true;
        }
    }

    auto act_lines = split_nonempty_lines(actual_out);
    if (act_lines.size() != exp_lines.size()) {
        out_reason = "expected " + std::to_string(exp_lines.size()) +
                     " output lines, got " + std::to_string(act_lines.size());
        return false;
    }
    for (size_t i = 0; i < exp_lines.size(); ++i) {
        const std::string& e = exp_lines[i];
        const std::string& a = act_lines[i];
        if (e == "@abduct-sat") {
            if (!a.starts_with("(define-fun ")) {
                out_reason = "line " + std::to_string(i + 1) + ": expected (define-fun ...), got: " + a;
                return false;
            }
        } else if (e == "@nonempty-output") {
            if (a.empty() || a == "fail") {
                out_reason = "line " + std::to_string(i + 1) + ": expected non-fail output, got: " + a;
                return false;
            }
        } else if (e == "@any-nonerror") {
            if (a.empty()) {
                out_reason = "line " + std::to_string(i + 1) + ": expected non-empty output";
                return false;
            }
        } else if (a != e) {
            out_reason = "line " + std::to_string(i + 1) + ": expected '" + e + "', got '" + a + "'";
            return false;
        }
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "usage: " << argv[0] << " <helix-binary> <test.(smt2|sy|sl)> [<extra-opt>...]\n";
        return 2;
    }

    const std::filesystem::path binary = argv[1];
    const std::filesystem::path test_file = argv[2];
    const std::string ext = test_file.extension().string();
    const bool is_sygus_ext = (ext == ".sy" || ext == ".sl");
    std::filesystem::path expect_file = test_file;
    expect_file.replace_extension(".expect");

    try {
        std::string expected;
        std::vector<std::string> sentinel_lines;
        bool use_sentinel = false;
        bool has_expect = std::filesystem::exists(expect_file);
        if (has_expect) {
            expected = strip(read_file(expect_file));
            auto elines = split_nonempty_lines(expected);
            for (const auto& ln : elines) {
                if (!ln.empty() && ln.front() == '@') {
                    use_sentinel = true;
                    break;
                }
            }
            if (use_sentinel) {
                sentinel_lines = std::move(elines);
            }
        } else if (is_sygus_ext) {
            use_sentinel = true;
            sentinel_lines.push_back("@synth-sat");
        } else {
            auto statuses = extract_expected_statuses(read_file(test_file));
            if (statuses.empty()) {
                std::cerr << "FAIL " << test_file.string()
                          << ": missing .expect file and no (set-info :status ...) found\n";
                return 1;
            }
            for (size_t i = 0; i < statuses.size(); ++i) {
                if (i > 0) {
                    expected.push_back('\n');
                }
                expected += statuses[i];
            }
        }

        std::vector<std::string> cmd = {
            binary.string(), "-no-success", is_sygus_ext ? "-sygus" : "-smt2", "-t", "10000"
        };
        for (int i = 3; i < argc; ++i) {
            cmd.emplace_back(argv[i]);
        }
        cmd.push_back(test_file.string());

        ProcResult proc = run_process(cmd);
        std::string actual_out = (has_expect || use_sentinel) ? strip(proc.stdout_text)
                                                              : normalize_lines(proc.stdout_text);
        std::string actual_err = strip(proc.stderr_text);

        if (proc.term_signal != 0) {
            std::cerr << "FAIL " << test_file.string()
                      << ": terminated by signal " << proc.term_signal << "\n";
            if (!actual_err.empty()) {
                std::cerr << "stderr:\n" << actual_err << "\n";
            }
            return 1;
        }
        if (proc.exit_code != 0) {
            std::cerr << "FAIL " << test_file.string()
                      << ": exit code " << proc.exit_code << "\n";
            if (!actual_err.empty()) {
                std::cerr << "stderr:\n" << actual_err << "\n";
            }
            if (!actual_out.empty()) {
                std::cerr << "stdout:\n" << actual_out << "\n";
            }
            return 1;
        }
        if (!actual_err.empty()) {
            std::cerr << "FAIL " << test_file.string()
                      << ": unexpected stderr:\n" << actual_err << "\n";
            return 1;
        }
        if (use_sentinel) {
            std::string reason;
            if (!check_sentinel_expect(sentinel_lines, actual_out, reason)) {
                std::cerr << "FAIL " << test_file.string() << ": " << reason << "\n"
                          << "actual:\n" << actual_out << "\n";
                return 1;
            }
        } else if (actual_out != expected) {
            std::cerr << "FAIL " << test_file.string() << ": output mismatch\n"
                      << "expected:\n" << expected << "\n"
                      << "actual:\n" << actual_out << "\n";
            return 1;
        }
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "FAIL " << test_file.string() << ": " << ex.what() << "\n";
        return 1;
    }
}
