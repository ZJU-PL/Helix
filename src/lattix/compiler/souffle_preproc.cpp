#include "lattix/compiler/souffle_preproc.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

namespace lattix::compiler::souffle {

namespace {

// ============================================================================
// Small Character / String Helpers
// ============================================================================

inline bool is_ident_start(char c) noexcept {
    unsigned char uc = static_cast<unsigned char>(c);
    return std::isalpha(uc) || c == '_';
}

inline bool is_ident_cont(char c) noexcept {
    unsigned char uc = static_cast<unsigned char>(c);
    return std::isalnum(uc) || c == '_';
}

inline bool is_horiz_ws(char c) noexcept {
    return c == ' ' || c == '\t' || c == '\r' || c == '\v' || c == '\f';
}

inline std::string trim_ws(std::string_view sv) {
    std::size_t b = 0;
    while (b < sv.size() && std::isspace(static_cast<unsigned char>(sv[b]))) ++b;
    std::size_t e = sv.size();
    while (e > b && std::isspace(static_cast<unsigned char>(sv[e - 1]))) --e;
    return std::string(sv.substr(b, e - b));
}

inline std::string escape_for_line_directive(const std::string& path) {
    std::string out;
    out.reserve(path.size());
    for (char c : path) {
        if (c == '\\' || c == '"') out.push_back('\\');
        out.push_back(c);
    }
    return out;
}

inline std::string stringify_arg(const std::string& raw) {
    std::string trimmed = trim_ws(raw);
    std::string out;
    out.reserve(trimmed.size() + 2);
    out.push_back('"');
    bool in_str = false;
    bool in_char = false;
    bool prev_ws = false;
    for (std::size_t i = 0; i < trimmed.size(); ++i) {
        char c = trimmed[i];
        if (in_str) {
            if (c == '\\' && i + 1 < trimmed.size()) {
                out += "\\\\";
                char nxt = trimmed[++i];
                if (nxt == '"' || nxt == '\\') out.push_back('\\');
                out.push_back(nxt);
            } else if (c == '"') {
                out += "\\\"";
                in_str = false;
            } else {
                out.push_back(c);
            }
            prev_ws = false;
            continue;
        }
        if (in_char) {
            if (c == '\\' && i + 1 < trimmed.size()) {
                out += "\\\\";
                char nxt = trimmed[++i];
                if (nxt == '"' || nxt == '\\') out.push_back('\\');
                out.push_back(nxt);
            } else if (c == '\'') {
                out.push_back('\'');
                in_char = false;
            } else {
                out.push_back(c);
            }
            prev_ws = false;
            continue;
        }
        if (std::isspace(static_cast<unsigned char>(c))) {
            if (!prev_ws) {
                out.push_back(' ');
                prev_ws = true;
            }
            continue;
        }
        prev_ws = false;
        if (c == '"') {
            in_str = true;
            out += "\\\"";
        } else if (c == '\'') {
            in_char = true;
            out.push_back('\'');
        } else if (c == '\\') {
            out += "\\\\";
        } else {
            out.push_back(c);
        }
    }
    out.push_back('"');
    return out;
}

// ============================================================================
// Macro Definition
// ============================================================================

struct Macro {
    std::string name;
    bool is_function = false;
    bool is_variadic = false;
    std::string vararg_name = "__VA_ARGS__";
    std::vector<std::string> params;
    std::string body;
};

// ============================================================================
// Preprocessor Tokenization (for macro body substitution, #, ##, expansion)
// ============================================================================

enum class PPTokKind : uint8_t {
    Ident,
    Number,
    String,
    Char,
    Whitespace,
    Hash,
    HashHash,
    Other,
};

struct PPTok {
    PPTokKind kind = PPTokKind::Other;
    std::string text;
};

std::vector<PPTok> tokenize_pp(std::string_view src) {
    std::vector<PPTok> toks;
    std::size_t i = 0;
    const std::size_t n = src.size();
    while (i < n) {
        char c = src[i];
        if (std::isspace(static_cast<unsigned char>(c))) {
            std::size_t s = i;
            while (i < n && std::isspace(static_cast<unsigned char>(src[i]))) ++i;
            toks.push_back({PPTokKind::Whitespace, std::string(src.substr(s, i - s))});
            continue;
        }
        if (c == '"') {
            std::size_t s = i++;
            while (i < n) {
                if (src[i] == '\\' && i + 1 < n) {
                    i += 2;
                } else if (src[i] == '"') {
                    ++i;
                    break;
                } else {
                    ++i;
                }
            }
            toks.push_back({PPTokKind::String, std::string(src.substr(s, i - s))});
            continue;
        }
        if (c == '\'') {
            // Note: only treat as char literal if short/closed on same line, otherwise single char punct
            std::size_t s = i;
            std::size_t j = i + 1;
            bool closed = false;
            while (j < n && j - s <= 8 && src[j] != '\n') {
                if (src[j] == '\\' && j + 1 < n) {
                    j += 2;
                } else if (src[j] == '\'') {
                    ++j;
                    closed = true;
                    break;
                } else {
                    ++j;
                }
            }
            if (closed) {
                toks.push_back({PPTokKind::Char, std::string(src.substr(s, j - s))});
                i = j;
                continue;
            }
            toks.push_back({PPTokKind::Other, "'"});
            ++i;
            continue;
        }
        if (is_ident_start(c)) {
            std::size_t s = i++;
            while (i < n && is_ident_cont(src[i])) ++i;
            toks.push_back({PPTokKind::Ident, std::string(src.substr(s, i - s))});
            continue;
        }
        if (std::isdigit(static_cast<unsigned char>(c))) {
            std::size_t s = i++;
            while (i < n && (std::isalnum(static_cast<unsigned char>(src[i])) || src[i] == '_' ||
                                    src[i] == '.')) {
                ++i;
            }
            toks.push_back({PPTokKind::Number, std::string(src.substr(s, i - s))});
            continue;
        }
        if (c == '#') {
            if (i + 1 < n && src[i + 1] == '#') {
                toks.push_back({PPTokKind::HashHash, "##"});
                i += 2;
            } else {
                toks.push_back({PPTokKind::Hash, "#"});
                ++i;
            }
            continue;
        }
        // Preserve multi-char C operators so #if expression parsing stays tidy
        if (i + 1 < n) {
            std::string_view two = src.substr(i, 2);
            if (two == "==" || two == "!=" || two == "<=" || two == ">=" || two == "&&" ||
                two == "||" || two == "<<" || two == ">>" || two == "->" || two == "::" ||
                two == ":-" || two == "<:" || two == "@!") {
                toks.push_back({PPTokKind::Other, std::string(two)});
                i += 2;
                continue;
            }
        }
        toks.push_back({PPTokKind::Other, std::string(1, c)});
        ++i;
    }
    return toks;
}

// ============================================================================
// Integer Constant Expression Evaluator for #if / #elif
// ============================================================================

class IfExprEvaluator {
public:
    explicit IfExprEvaluator(const std::string& expr, const SourceSpan& span)
        : toks_(lex_if_expr(expr)), span_(span) {}

    int64_t eval() {
        if (toks_.empty()) return 0;
        return parse_ternary();
    }

private:
    struct Tok {
        enum Kind { Num, Op, End } kind = End;
        int64_t num = 0;
        std::string op;
    };

    static std::vector<Tok> lex_if_expr(std::string_view s) {
        std::vector<Tok> out;
        std::size_t i = 0;
        const std::size_t n = s.size();
        while (i < n) {
            if (std::isspace(static_cast<unsigned char>(s[i]))) {
                ++i;
                continue;
            }
            if (std::isdigit(static_cast<unsigned char>(s[i]))) {
                std::size_t start = i;
                int base = 10;
                if (s[i] == '0' && i + 1 < n && (s[i + 1] == 'x' || s[i + 1] == 'X')) {
                    base = 16;
                    i += 2;
                    start = i;
                    while (i < n && std::isxdigit(static_cast<unsigned char>(s[i]))) ++i;
                } else if (s[i] == '0' && i + 1 < n && (s[i + 1] == 'b' || s[i + 1] == 'B')) {
                    base = 2;
                    i += 2;
                    start = i;
                    while (i < n && (s[i] == '0' || s[i] == '1')) ++i;
                } else if (s[i] == '0' && i + 1 < n && std::isdigit(static_cast<unsigned char>(s[i + 1]))) {
                    base = 8;
                    while (i < n && s[i] >= '0' && s[i] <= '7') ++i;
                } else {
                    while (i < n && std::isdigit(static_cast<unsigned char>(s[i]))) ++i;
                }
                std::string digits(s.substr(start, i - start));
                // Skip integer suffixes (u, U, l, L)
                while (i < n && (s[i] == 'u' || s[i] == 'U' || s[i] == 'l' || s[i] == 'L')) ++i;
                uint64_t val = 0;
                try {
                    val = digits.empty() ? 0 : std::stoull(digits, nullptr, base);
                } catch (...) {
                    val = 0;
                }
                out.push_back({Tok::Num, static_cast<int64_t>(val), ""});
                continue;
            }
            if (s[i] == '\'') {
                ++i;
                int64_t ch = 0;
                if (i < n && s[i] == '\\' && i + 1 < n) {
                    ++i;
                    switch (s[i++]) {
                        case 'n': ch = '\n'; break;
                        case 't': ch = '\t'; break;
                        case 'r': ch = '\r'; break;
                        case '0': ch = '\0'; break;
                        case '\\': ch = '\\'; break;
                        case '\'': ch = '\''; break;
                        default: ch = static_cast<unsigned char>(s[i - 1]); break;
                    }
                } else if (i < n) {
                    ch = static_cast<unsigned char>(s[i++]);
                }
                if (i < n && s[i] == '\'') ++i;
                out.push_back({Tok::Num, ch, ""});
                continue;
            }
            if (is_ident_start(s[i])) {
                std::size_t start = i++;
                while (i < n && is_ident_cont(s[i])) ++i;
                std::string_view id = s.substr(start, i - start);
                // C standard: remaining undefined identifiers in #if evaluate to 0 (`true` -> 1)
                int64_t v = (id == "true") ? 1 : 0;
                out.push_back({Tok::Num, v, ""});
                continue;
            }
            if (i + 1 < n) {
                std::string_view two = s.substr(i, 2);
                if (two == "||" || two == "&&" || two == "==" || two == "!=" ||
                    two == "<=" || two == ">=" || two == "<<" || two == ">>") {
                    out.push_back({Tok::Op, 0, std::string(two)});
                    i += 2;
                    continue;
                }
            }
            out.push_back({Tok::Op, 0, std::string(1, s[i])});
            ++i;
        }
        return out;
    }

    const Tok& peek() const {
        static const Tok eof{Tok::End, 0, ""};
        return pos_ < toks_.size() ? toks_[pos_] : eof;
    }
    bool match_op(std::string_view op) {
        if (peek().kind == Tok::Op && peek().op == op) {
            ++pos_;
            return true;
        }
        return false;
    }

    int64_t parse_ternary() {
        int64_t cond = parse_lor();
        if (match_op("?")) {
            int64_t t = parse_ternary();
            if (!match_op(":")) {
                throw CompileError(span_, "expected ':' in #if ternary expression");
            }
            int64_t f = parse_ternary();
            return cond ? t : f;
        }
        return cond;
    }
    int64_t parse_lor() {
        int64_t v = parse_land();
        while (match_op("||")) {
            int64_t r = parse_land();
            v = (v != 0 || r != 0) ? 1 : 0;
        }
        return v;
    }
    int64_t parse_land() {
        int64_t v = parse_bor();
        while (match_op("&&")) {
            int64_t r = parse_bor();
            v = (v != 0 && r != 0) ? 1 : 0;
        }
        return v;
    }
    int64_t parse_bor() {
        int64_t v = parse_bxor();
        while (match_op("|")) v |= parse_bxor();
        return v;
    }
    int64_t parse_bxor() {
        int64_t v = parse_band();
        while (match_op("^")) v ^= parse_band();
        return v;
    }
    int64_t parse_band() {
        int64_t v = parse_eq();
        while (match_op("&")) v &= parse_eq();
        return v;
    }
    int64_t parse_eq() {
        int64_t v = parse_rel();
        while (true) {
            if (match_op("==")) v = (v == parse_rel()) ? 1 : 0;
            else if (match_op("!=")) v = (v != parse_rel()) ? 1 : 0;
            else break;
        }
        return v;
    }
    int64_t parse_rel() {
        int64_t v = parse_shift();
        while (true) {
            if (match_op("<")) v = (v < parse_shift()) ? 1 : 0;
            else if (match_op("<=")) v = (v <= parse_shift()) ? 1 : 0;
            else if (match_op(">")) v = (v > parse_shift()) ? 1 : 0;
            else if (match_op(">=")) v = (v >= parse_shift()) ? 1 : 0;
            else break;
        }
        return v;
    }
    int64_t parse_shift() {
        int64_t v = parse_add();
        while (true) {
            if (match_op("<<")) {
                uint64_t sh = static_cast<uint64_t>(parse_add()) & 63ULL;
                v = static_cast<int64_t>(static_cast<uint64_t>(v) << sh);
            } else if (match_op(">>")) {
                uint64_t sh = static_cast<uint64_t>(parse_add()) & 63ULL;
                v = v >> sh;
            } else {
                break;
            }
        }
        return v;
    }
    int64_t parse_add() {
        int64_t v = parse_mul();
        while (true) {
            if (match_op("+")) {
                v = static_cast<int64_t>(static_cast<uint64_t>(v) + static_cast<uint64_t>(parse_mul()));
            } else if (match_op("-")) {
                v = static_cast<int64_t>(static_cast<uint64_t>(v) - static_cast<uint64_t>(parse_mul()));
            } else {
                break;
            }
        }
        return v;
    }
    int64_t parse_mul() {
        int64_t v = parse_unary();
        while (true) {
            if (match_op("*")) {
                v = static_cast<int64_t>(static_cast<uint64_t>(v) * static_cast<uint64_t>(parse_unary()));
            } else if (match_op("/")) {
                int64_t r = parse_unary();
                v = (r == 0) ? 0 : (v / r);
            } else if (match_op("%")) {
                int64_t r = parse_unary();
                v = (r == 0) ? 0 : (v % r);
            } else {
                break;
            }
        }
        return v;
    }
    int64_t parse_unary() {
        if (match_op("+")) return parse_unary();
        if (match_op("-")) return static_cast<int64_t>(0ULL - static_cast<uint64_t>(parse_unary()));
        if (match_op("!")) return parse_unary() == 0 ? 1 : 0;
        if (match_op("~")) return ~parse_unary();
        return parse_primary();
    }
    int64_t parse_primary() {
        if (match_op("(")) {
            int64_t v = parse_ternary();
            if (!match_op(")")) {
                throw CompileError(span_, "expected ')' in #if expression");
            }
            return v;
        }
        if (peek().kind == Tok::Num) {
            return toks_[pos_++].num;
        }
        throw CompileError(span_, "unexpected token in #if expression: '" + peek().op + "'");
    }

    std::vector<Tok> toks_;
    std::size_t pos_ = 0;
    SourceSpan span_;
};

// ============================================================================
// Comment & Backslash-Continuation Cleaner (preserving exact line counts)
// ============================================================================

// Normalizes line endings, strips normal /* ... */ and // comments (preserving
// Souffle doc comments `///` and `//!` outside directives, and preserving exact
// newline counts), then produces logical lines with backslash-newline splicing.
struct LogicalLine {
    std::string text;
    int start_line = 1;
    int physical_lines = 1;
    bool has_doc_comment = false;
};

std::string strip_comments_preserve_lines(const std::string& raw, const std::string& filename) {
    // Step 1: normalize \r\n and \r -> \n
    std::string src;
    src.reserve(raw.size());
    for (std::size_t i = 0; i < raw.size(); ++i) {
        if (raw[i] == '\r') {
            src.push_back('\n');
            if (i + 1 < raw.size() && raw[i + 1] == '\n') ++i;
        } else {
            src.push_back(raw[i]);
        }
    }

    // Step 2: strip /* ... */ and non-doc // comments while respecting string literals
    // and keeping exact \n counts.
    std::string out;
    out.reserve(src.size());
    int line = 1;
    bool in_string = false;
    bool line_is_directive = false;
    bool at_line_start = true;
    const std::size_t n = src.size();

    for (std::size_t i = 0; i < n;) {
        char c = src[i];
        if (in_string) {
            out.push_back(c);
            if (c == '\\' && i + 1 < n) {
                char nxt = src[i + 1];
                out.push_back(nxt);
                if (nxt == '\n') ++line;
                i += 2;
            } else {
                if (c == '"') in_string = false;
                if (c == '\n') {
                    in_string = false;
                    ++line;
                    at_line_start = true;
                    line_is_directive = false;
                }
                ++i;
            }
            continue;
        }

        if (c == '\n') {
            out.push_back('\n');
            ++line;
            at_line_start = true;
            line_is_directive = false;
            ++i;
            continue;
        }

        if (at_line_start) {
            if (is_horiz_ws(c)) {
                out.push_back(c);
                ++i;
                continue;
            }
            if (c == '#') {
                line_is_directive = true;
            }
            at_line_start = false;
        }

        if (c == '"') {
            in_string = true;
            out.push_back(c);
            ++i;
            continue;
        }

        // Line comment
        if (c == '/' && i + 1 < n && src[i + 1] == '/') {
            // Preserve Souffle doc comments `///` and `//!` on non-directive lines
            bool is_doc = !line_is_directive && (i + 2 < n) && (src[i + 2] == '/' || src[i + 2] == '!');
            if (is_doc) {
                while (i < n && src[i] != '\n') {
                    out.push_back(src[i++]);
                }
            } else {
                // Consume until newline (respecting backslash continuation only on directive lines?
                // In C, // comment eats \\\n too; keep newlines so line numbers match!)
                while (i < n) {
                    if (src[i] == '\\' && i + 1 < n && src[i + 1] == '\n') {
                        out.push_back('\n');
                        ++line;
                        i += 2;
                        continue;
                    }
                    if (src[i] == '\n') break;
                    ++i;
                }
            }
            continue;
        }

        // Block comment
        if (c == '/' && i + 1 < n && src[i + 1] == '*') {
            int start_line = line;
            out.push_back(' ');
            i += 2;
            bool closed = false;
            while (i < n) {
                if (src[i] == '*' && i + 1 < n && src[i + 1] == '/') {
                    i += 2;
                    closed = true;
                    break;
                }
                if (src[i] == '\n') {
                    out.push_back('\n');
                    ++line;
                }
                ++i;
            }
            if (!closed) {
                throw CompileError(SourceSpan{filename, start_line, 1, line, 1},
                        "unterminated block comment '/*'");
            }
            continue;
        }

        out.push_back(c);
        ++i;
    }
    return out;
}

std::vector<LogicalLine> split_logical_lines(const std::string& cleaned) {
    std::vector<LogicalLine> lines;
    std::size_t i = 0;
    const std::size_t n = cleaned.size();
    int cur_line = 1;

    while (i < n) {
        LogicalLine ll;
        ll.start_line = cur_line;
        ll.physical_lines = 0;
        while (i < n) {
            std::size_t nl = cleaned.find('\n', i);
            std::size_t end = (nl == std::string::npos) ? n : nl;
            std::string_view seg(cleaned.data() + i, end - i);
            ++ll.physical_lines;
            ++cur_line;
            if (!seg.empty() && seg.back() == '\\' && nl != std::string::npos) {
                // Backslash-newline continuation
                ll.text.append(seg.data(), seg.size() - 1);
                i = nl + 1;
                continue;
            }
            ll.text.append(seg.data(), seg.size());
            i = (nl == std::string::npos) ? n : (nl + 1);
            break;
        }
        lines.push_back(std::move(ll));
    }
    return lines;
}

// ============================================================================
// Core Preprocessor Engine
// ============================================================================

class Preprocessor {
public:
    explicit Preprocessor(const PreprocOptions& opts) : opts_(opts) {
        // Default Souffle 32-bit domain macro (overridable via opts.defines)
        macros_["RAM_DOMAIN_SIZE"] = Macro{"RAM_DOMAIN_SIZE", false, false, "__VA_ARGS__", {}, "32"};
        for (const auto& [k, v] : opts.defines) {
            Macro m;
            m.name = k;
            m.is_function = false;
            m.body = v;
            macros_[k] = std::move(m);
        }
    }

    std::string run(const std::string& source, const std::string& filename) {
        std::ostringstream out;
        if (opts_.emit_line_directives && !filename.empty()) {
            out << "# 1 \"" << escape_for_line_directive(filename) << "\"\n";
        }
        process_buffer(source, filename, 0, out);
        return out.str();
    }

private:
    struct CondState {
        bool parent_active = true;
        bool this_active = true;
        bool any_taken = false;
        bool seen_else = false;
        SourceSpan span;
    };

    bool is_active(const std::vector<CondState>& conds) const noexcept {
        return conds.empty() || conds.back().this_active;
    }

    void emit_line_marker(std::ostringstream& out, int line, const std::string& file, int flag = 0) {
        if (!opts_.emit_line_directives) return;
        out << "# " << line << " \"" << escape_for_line_directive(file) << "\"";
        if (flag != 0) out << " " << flag;
        out << "\n";
    }

    void process_buffer(
            const std::string& raw_source, const std::string& filename, int depth, std::ostringstream& out) {
        if (depth > opts_.max_include_depth) {
            throw CompileError(SourceSpan{filename, 1, 1, 1, 1},
                    "maximum #include depth exceeded (possible include cycle)");
        }

        const std::string cleaned = strip_comments_preserve_lines(raw_source, filename);
        const auto lines = split_logical_lines(cleaned);

        std::vector<CondState> conds;
        std::string current_file = filename;
        int line_offset = 0; // adjusted by #line
        int emitted_line = 1;

        for (std::size_t idx = 0; idx < lines.size(); ++idx) {
            const auto& ll = lines[idx];
            const int reported_line = ll.start_line + line_offset;
            SourceSpan span{current_file, reported_line, 1, reported_line, 1};

            // Check if directive line (optional horizontal whitespace followed by '#')
            std::size_t p = 0;
            while (p < ll.text.size() && is_horiz_ws(ll.text[p])) ++p;

            if (p < ll.text.size() && ll.text[p] == '#') {
                std::size_t q = p + 1;
                while (q < ll.text.size() && is_horiz_ws(ll.text[q])) ++q;

                // Empty directive `#`
                if (q == ll.text.size()) {
                    for (int k = 0; k < ll.physical_lines; ++k) {
                        out << '\n';
                        ++emitted_line;
                    }
                    continue;
                }

                // Already a linemarker `# <num> "file" [flag]`
                if (std::isdigit(static_cast<unsigned char>(ll.text[q]))) {
                    if (is_active(conds)) {
                        out << ll.text << '\n';
                        // Sync line/file if parseable
                        int num = 0;
                        char fbuf[1024] = {0};
                        if (std::sscanf(ll.text.c_str() + q, "%d \"%1023[^\"]\"", &num, fbuf) >= 1) {
                            if (fbuf[0] != '\0') current_file = fbuf;
                            line_offset = num - (ll.start_line + ll.physical_lines);
                            emitted_line = num;
                        }
                    } else {
                        for (int k = 0; k < ll.physical_lines; ++k) {
                            out << '\n';
                            ++emitted_line;
                        }
                    }
                    continue;
                }

                std::size_t dir_start = q;
                while (q < ll.text.size() && is_ident_cont(ll.text[q])) ++q;
                std::string directive = ll.text.substr(dir_start, q - dir_start);
                std::string rest = (q < ll.text.size()) ? ll.text.substr(q) : "";

                if (directive == "ifdef" || directive == "ifndef" || directive == "if") {
                    bool parent = is_active(conds);
                    bool cond_val = false;
                    if (parent) {
                        if (directive == "ifdef") {
                            std::string name = extract_first_ident(rest, span, "#ifdef");
                            cond_val = macros_.find(name) != macros_.end();
                        } else if (directive == "ifndef") {
                            std::string name = extract_first_ident(rest, span, "#ifndef");
                            cond_val = macros_.find(name) == macros_.end();
                        } else {
                            cond_val = eval_if_condition(rest, span);
                        }
                    }
                    conds.push_back(CondState{parent, parent && cond_val, cond_val, false, span});
                } else if (directive == "elif") {
                    if (conds.empty() || conds.back().seen_else) {
                        throw CompileError(span, "unexpected #elif without matching #if");
                    }
                    auto& top = conds.back();
                    if (!top.parent_active || top.any_taken) {
                        top.this_active = false;
                    } else {
                        bool cond_val = eval_if_condition(rest, span);
                        top.this_active = cond_val;
                        top.any_taken = cond_val;
                    }
                } else if (directive == "else") {
                    if (conds.empty() || conds.back().seen_else) {
                        throw CompileError(span, "unexpected #else without matching #if");
                    }
                    auto& top = conds.back();
                    top.seen_else = true;
                    top.this_active = top.parent_active && !top.any_taken;
                    top.any_taken = true;
                } else if (directive == "endif") {
                    if (conds.empty()) {
                        throw CompileError(span, "unexpected #endif without matching #if");
                    }
                    conds.pop_back();
                } else if (!is_active(conds)) {
                    // Inactive branch: skip directive
                } else if (directive == "define") {
                    handle_define(rest, span);
                } else if (directive == "undef") {
                    std::string name = extract_first_ident(rest, span, "#undef");
                    macros_.erase(name);
                } else if (directive == "include") {
                    handle_include(rest, current_file, reported_line + ll.physical_lines, span, depth, out);
                    emitted_line = reported_line + ll.physical_lines;
                    continue;
                } else if (directive == "line") {
                    std::string expanded = expand_text(rest, span);
                    std::istringstream iss(expanded);
                    int num = 0;
                    if (iss >> num) {
                        std::string fname;
                        if (iss >> fname && fname.size() >= 2 && fname.front() == '"' && fname.back() == '"') {
                            current_file = fname.substr(1, fname.size() - 2);
                        }
                        line_offset = num - (ll.start_line + ll.physical_lines);
                        emit_line_marker(out, num, current_file, 0);
                        emitted_line = num;
                        continue;
                    }
                } else if (directive == "error") {
                    throw CompileError(span, "#error " + trim_ws(rest));
                } else if (directive == "warning" || directive == "pragma") {
                    // Ignore C #pragma / #warning cleanly
                } else {
                    throw CompileError(span, "unknown preprocessor directive '#" + directive + "'");
                }

                // Keep physical line numbers aligned
                for (int k = 0; k < ll.physical_lines; ++k) {
                    out << '\n';
                    ++emitted_line;
                }
                continue;
            }

            // Regular (non-directive) line
            if (!is_active(conds)) {
                for (int k = 0; k < ll.physical_lines; ++k) {
                    out << '\n';
                    ++emitted_line;
                }
                continue;
            }

            // Check if this line might contain an unclosed multi-line function-like macro invocation.
            // Gather continuation lines if needed while preserving exact physical line counts.
            std::string combined = ll.text;
            int total_phys = ll.physical_lines;
            while (needs_more_macro_arg_lines(combined) && idx + 1 < lines.size()) {
                // Stop if next line is a preprocessor directive
                const auto& nxt = lines[idx + 1];
                std::size_t np = 0;
                while (np < nxt.text.size() && is_horiz_ws(nxt.text[np])) ++np;
                if (np < nxt.text.size() && nxt.text[np] == '#') break;
                ++idx;
                combined.push_back('\n');
                combined += nxt.text;
                total_phys += nxt.physical_lines;
            }

            if (reported_line != emitted_line) {
                emit_line_marker(out, reported_line, current_file, 0);
                emitted_line = reported_line;
            }

            std::string expanded = expand_code_line_preserving_doc_comments(combined, span);
            out << expanded << '\n';

            // Count newlines emitted in `expanded` + trailing '\n'
            int out_newlines = 1 + static_cast<int>(std::count(expanded.begin(), expanded.end(), '\n'));
            emitted_line += out_newlines;
            int expected_next = reported_line + total_phys;
            if (emitted_line < expected_next) {
                // Emit blank lines to stay synced without extra #line noise
                while (emitted_line < expected_next) {
                    out << '\n';
                    ++emitted_line;
                }
            } else if (emitted_line != expected_next) {
                emit_line_marker(out, expected_next, current_file, 0);
                emitted_line = expected_next;
            }
        }

        if (!conds.empty()) {
            throw CompileError(conds.back().span, "unterminated conditional directive (#if/#ifdef/#ifndef)");
        }
    }

    // Detects whether a line ends mid-way through a call to a defined function-like macro `M(...)`
    bool needs_more_macro_arg_lines(const std::string& text) const {
        if (macros_.empty()) return false;
        auto toks = tokenize_pp(text);
        for (std::size_t i = 0; i < toks.size(); ++i) {
            if (toks[i].kind != PPTokKind::Ident) continue;
            auto it = macros_.find(toks[i].text);
            if (it == macros_.end() || !it->second.is_function) continue;
            std::size_t j = i + 1;
            while (j < toks.size() && toks[j].kind == PPTokKind::Whitespace) ++j;
            if (j < toks.size() && toks[j].kind == PPTokKind::Other && toks[j].text == "(") {
                int depth = 0;
                for (std::size_t k = j; k < toks.size(); ++k) {
                    if (toks[k].kind == PPTokKind::Other) {
                        if (toks[k].text == "(") ++depth;
                        else if (toks[k].text == ")") {
                            --depth;
                            if (depth == 0) {
                                i = k;
                                break;
                            }
                        }
                    }
                }
                if (depth > 0) return true;
            }
        }
        return false;
    }

    // Expands macros in code while leaving trailing Souffle doc comments (`///` / `//!`) untouched.
    std::string expand_code_line_preserving_doc_comments(const std::string& text, const SourceSpan& span) {
        if (macros_.empty()) return text;
        // Fast scan for `///` or `//!` outside strings
        bool in_str = false;
        std::size_t doc_pos = std::string::npos;
        for (std::size_t i = 0; i < text.size(); ++i) {
            if (in_str) {
                if (text[i] == '\\' && i + 1 < text.size()) ++i;
                else if (text[i] == '"') in_str = false;
                continue;
            }
            if (text[i] == '"') {
                in_str = true;
            } else if (text[i] == '/' && i + 2 < text.size() && text[i + 1] == '/' &&
                       (text[i + 2] == '/' || text[i + 2] == '!')) {
                doc_pos = i;
                break;
            }
        }
        if (doc_pos != std::string::npos) {
            return expand_text(text.substr(0, doc_pos), span) + text.substr(doc_pos);
        }
        return expand_text(text, span);
    }

    static std::string extract_first_ident(
            const std::string& rest, const SourceSpan& span, const char* dir_name) {
        std::size_t i = 0;
        while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
        if (i >= rest.size() || !is_ident_start(rest[i])) {
            throw CompileError(span, std::string("expected identifier after ") + dir_name);
        }
        std::size_t s = i++;
        while (i < rest.size() && is_ident_cont(rest[i])) ++i;
        return rest.substr(s, i - s);
    }

    void handle_define(const std::string& rest, const SourceSpan& span) {
        std::size_t i = 0;
        while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
        if (i >= rest.size() || !is_ident_start(rest[i])) {
            throw CompileError(span, "expected macro name after #define");
        }
        std::size_t name_start = i++;
        while (i < rest.size() && is_ident_cont(rest[i])) ++i;

        Macro m;
        m.name = rest.substr(name_start, i - name_start);

        // Function-like macro ONLY if '(' immediately follows macro name with NO whitespace!
        if (i < rest.size() && rest[i] == '(') {
            m.is_function = true;
            ++i;
            while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
            if (i < rest.size() && rest[i] == ')') {
                ++i;
            } else {
                while (true) {
                    while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
                    if (i + 2 < rest.size() && rest.compare(i, 3, "...") == 0) {
                        m.is_variadic = true;
                        m.vararg_name = "__VA_ARGS__";
                        i += 3;
                        while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
                        if (i >= rest.size() || rest[i] != ')') {
                            throw CompileError(span, "expected ')' after '...' in #define " + m.name);
                        }
                        ++i;
                        break;
                    }
                    if (i >= rest.size() || !is_ident_start(rest[i])) {
                        throw CompileError(span, "expected parameter name in #define " + m.name);
                    }
                    std::size_t ps = i++;
                    while (i < rest.size() && is_ident_cont(rest[i])) ++i;
                    std::string pname = rest.substr(ps, i - ps);
                    while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
                    // GCC named variadic parameter: `args...`
                    if (i + 2 < rest.size() && rest.compare(i, 3, "...") == 0) {
                        m.is_variadic = true;
                        m.vararg_name = pname;
                        i += 3;
                        while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
                        if (i >= rest.size() || rest[i] != ')') {
                            throw CompileError(span, "expected ')' after '" + pname + "...' in #define");
                        }
                        ++i;
                        break;
                    }
                    m.params.push_back(std::move(pname));
                    if (i < rest.size() && rest[i] == ',') {
                        ++i;
                        continue;
                    }
                    if (i < rest.size() && rest[i] == ')') {
                        ++i;
                        break;
                    }
                    throw CompileError(span, "expected ',' or ')' in #define " + m.name + " parameter list");
                }
            }
        }

        while (i < rest.size() && is_horiz_ws(rest[i])) ++i;
        m.body = trim_ws(rest.substr(i));
        macros_[m.name] = std::move(m);
    }

    bool eval_if_condition(const std::string& raw_expr, const SourceSpan& span) {
        // Step 1: resolve `defined(NAME)` and `defined NAME` BEFORE macro expansion!
        auto toks = tokenize_pp(raw_expr);
        std::string pre;
        for (std::size_t i = 0; i < toks.size(); ++i) {
            if (toks[i].kind == PPTokKind::Ident && toks[i].text == "defined") {
                std::size_t j = i + 1;
                while (j < toks.size() && toks[j].kind == PPTokKind::Whitespace) ++j;
                bool has_paren = false;
                if (j < toks.size() && toks[j].kind == PPTokKind::Other && toks[j].text == "(") {
                    has_paren = true;
                    ++j;
                    while (j < toks.size() && toks[j].kind == PPTokKind::Whitespace) ++j;
                }
                if (j >= toks.size() || toks[j].kind != PPTokKind::Ident) {
                    throw CompileError(span, "expected identifier after 'defined'");
                }
                bool is_def = macros_.find(toks[j].text) != macros_.end();
                ++j;
                if (has_paren) {
                    while (j < toks.size() && toks[j].kind == PPTokKind::Whitespace) ++j;
                    if (j >= toks.size() || toks[j].kind != PPTokKind::Other || toks[j].text != ")") {
                        throw CompileError(span, "expected ')' after defined(identifier)");
                    }
                    ++j;
                }
                pre += is_def ? "1" : "0";
                i = j - 1;
            } else {
                pre += toks[i].text;
            }
        }
        // Step 2: expand macros on remaining expression
        std::string expanded = expand_text(pre, span);
        // Step 3: evaluate constant integer expression
        IfExprEvaluator ev(expanded, span);
        return ev.eval() != 0;
    }

    void handle_include(const std::string& rest, const std::string& cur_file, int resume_line,
            const SourceSpan& span, int depth, std::ostringstream& out) {
        std::string trimmed = trim_ws(rest);
        if (trimmed.empty() || (trimmed.front() != '"' && trimmed.front() != '<')) {
            trimmed = trim_ws(expand_text(trimmed, span));
        }
        if (trimmed.size() < 2) {
            throw CompileError(span, "malformed #include directive");
        }
        bool is_quoted = (trimmed.front() == '"');
        char close_ch = is_quoted ? '"' : (trimmed.front() == '<' ? '>' : '\0');
        if (close_ch == '\0') {
            throw CompileError(span, "expected '\"filename\"' or '<filename>' after #include");
        }
        std::size_t end_q = trimmed.find(close_ch, 1);
        if (end_q == std::string::npos) {
            throw CompileError(span, "unterminated filename in #include directive");
        }
        std::string req = trimmed.substr(1, end_q - 1);

        std::optional<std::filesystem::path> resolved = resolve_include_path(req, cur_file, is_quoted);
        if (!resolved) {
            throw CompileError(span, "cannot find #include file '" + req + "'");
        }

        std::ifstream ifs(*resolved, std::ios::in | std::ios::binary);
        if (!ifs.is_open()) {
            throw CompileError(span, "cannot open #include file '" + resolved->string() + "'");
        }
        std::ostringstream buf;
        buf << ifs.rdbuf();

        std::string inc_path = resolved->string();
        emit_line_marker(out, 1, inc_path, 1);
        process_buffer(buf.str(), inc_path, depth + 1, out);
        emit_line_marker(out, resume_line, cur_file, 2);
    }

    std::optional<std::filesystem::path> resolve_include_path(
            const std::string& req, const std::string& cur_file, bool search_relative_first) const {
        std::filesystem::path p(req);
        std::error_code ec;
        if (p.is_absolute()) {
            if (std::filesystem::is_regular_file(p, ec)) return p;
            return std::nullopt;
        }
        if (search_relative_first && !cur_file.empty() && cur_file != "<input>") {
            std::filesystem::path base = std::filesystem::path(cur_file).parent_path();
            std::filesystem::path cand = base.empty() ? p : (base / p);
            if (std::filesystem::is_regular_file(cand, ec)) return cand;
        }
        for (const auto& dir : opts_.include_dirs) {
            std::filesystem::path cand = std::filesystem::path(dir) / p;
            if (std::filesystem::is_regular_file(cand, ec)) return cand;
        }
        if (!search_relative_first && !cur_file.empty() && cur_file != "<input>") {
            std::filesystem::path base = std::filesystem::path(cur_file).parent_path();
            std::filesystem::path cand = base.empty() ? p : (base / p);
            if (std::filesystem::is_regular_file(cand, ec)) return cand;
        }
        if (std::filesystem::is_regular_file(p, ec)) return p;
        return std::nullopt;
    }

    // ---- Macro Expansion with Hide-Set (Blue Paint), #, and ## ----

    std::string expand_text(const std::string& input, const SourceSpan& span) {
        if (macros_.empty()) return input;
        auto toks = tokenize_pp(input);
        std::unordered_set<std::string> hidden;
        auto expanded = expand_tokens(toks, hidden, span, 0);
        std::string out;
        for (const auto& t : expanded) out += t.text;
        return out;
    }

    std::vector<PPTok> expand_tokens(const std::vector<PPTok>& toks,
            const std::unordered_set<std::string>& hidden, const SourceSpan& span, int depth) {
        if (depth > 256) {
            throw CompileError(span, "maximum macro expansion depth exceeded");
        }
        std::vector<PPTok> out;
        out.reserve(toks.size());

        for (std::size_t i = 0; i < toks.size(); ++i) {
            const auto& tok = toks[i];
            if (tok.kind != PPTokKind::Ident) {
                out.push_back(tok);
                continue;
            }
            if (hidden.find(tok.text) != hidden.end()) {
                out.push_back(tok);
                continue;
            }
            auto it = macros_.find(tok.text);
            if (it == macros_.end()) {
                out.push_back(tok);
                continue;
            }
            const Macro& m = it->second;

            if (!m.is_function) {
                // Object-like macro
                auto body_toks = tokenize_pp(m.body);
                body_toks = apply_token_pasting(body_toks);
                auto next_hidden = hidden;
                next_hidden.insert(m.name);
                auto res = expand_tokens(body_toks, next_hidden, span, depth + 1);
                out.insert(out.end(), res.begin(), res.end());
                continue;
            }

            // Function-like macro: must be followed (ignoring whitespace) by '('
            std::size_t j = i + 1;
            while (j < toks.size() && toks[j].kind == PPTokKind::Whitespace) ++j;
            if (j >= toks.size() || toks[j].kind != PPTokKind::Other || toks[j].text != "(") {
                out.push_back(tok);
                continue;
            }

            // Collect raw macro arguments
            std::vector<std::vector<PPTok>> raw_args;
            std::vector<PPTok> cur_arg;
            int paren_depth = 1;
            std::size_t k = j + 1;
            bool closed = false;
            while (k < toks.size()) {
                const auto& t = toks[k];
                if (t.kind == PPTokKind::Other && t.text == "(") {
                    ++paren_depth;
                    cur_arg.push_back(t);
                } else if (t.kind == PPTokKind::Other && t.text == ")") {
                    --paren_depth;
                    if (paren_depth == 0) {
                        raw_args.push_back(std::move(cur_arg));
                        closed = true;
                        break;
                    }
                    cur_arg.push_back(t);
                } else if (t.kind == PPTokKind::Other && t.text == "," && paren_depth == 1) {
                    raw_args.push_back(std::move(cur_arg));
                    cur_arg.clear();
                } else {
                    cur_arg.push_back(t);
                }
                ++k;
            }
            if (!closed) {
                throw CompileError(span, "unterminated argument list for macro '" + m.name + "'");
            }

            // Handle 0-parameter function-like macro `M()` where raw_args has 1 empty/ws element
            if (m.params.empty() && !m.is_variadic && raw_args.size() == 1 && is_ws_only(raw_args[0])) {
                raw_args.clear();
            }

            // Build parameter -> raw & expanded argument maps
            std::unordered_map<std::string, std::vector<PPTok>> raw_map;
            std::unordered_map<std::string, std::vector<PPTok>> exp_map;
            bool empty_va_args = false;

            if (!m.is_variadic) {
                if (raw_args.size() != m.params.size()) {
                    throw CompileError(span, "macro '" + m.name + "' expects " +
                                    std::to_string(m.params.size()) + " argument(s), got " +
                                    std::to_string(raw_args.size()));
                }
                for (std::size_t p = 0; p < m.params.size(); ++p) {
                    auto trimmed_raw = trim_tok_ws(raw_args[p]);
                    exp_map[m.params[p]] = expand_tokens(trimmed_raw, hidden, span, depth + 1);
                    raw_map[m.params[p]] = std::move(trimmed_raw);
                }
            } else {
                if (raw_args.size() < m.params.size()) {
                    throw CompileError(span, "variadic macro '" + m.name + "' expects at least " +
                                    std::to_string(m.params.size()) + " argument(s), got " +
                                    std::to_string(raw_args.size()));
                }
                for (std::size_t p = 0; p < m.params.size(); ++p) {
                    auto trimmed_raw = trim_tok_ws(raw_args[p]);
                    exp_map[m.params[p]] = expand_tokens(trimmed_raw, hidden, span, depth + 1);
                    raw_map[m.params[p]] = std::move(trimmed_raw);
                }
                std::vector<PPTok> va_raw;
                for (std::size_t p = m.params.size(); p < raw_args.size(); ++p) {
                    if (p > m.params.size()) {
                        va_raw.push_back({PPTokKind::Other, ","});
                        va_raw.push_back({PPTokKind::Whitespace, " "});
                    }
                    auto part = trim_tok_ws(raw_args[p]);
                    va_raw.insert(va_raw.end(), part.begin(), part.end());
                }
                empty_va_args = va_raw.empty();
                exp_map[m.vararg_name] = expand_tokens(va_raw, hidden, span, depth + 1);
                raw_map[m.vararg_name] = std::move(va_raw);
            }

            // Substitute parameters in macro body (handling #, ##, and , ## __VA_ARGS__)
            auto substituted = substitute_macro_body(m, raw_map, exp_map, empty_va_args);
            auto next_hidden = hidden;
            next_hidden.insert(m.name);
            auto res = expand_tokens(substituted, next_hidden, span, depth + 1);
            out.insert(out.end(), res.begin(), res.end());
            i = k;
        }
        return out;
    }

    static bool is_ws_only(const std::vector<PPTok>& ts) noexcept {
        for (const auto& t : ts) {
            if (t.kind != PPTokKind::Whitespace) return false;
        }
        return true;
    }

    static std::vector<PPTok> trim_tok_ws(const std::vector<PPTok>& ts) {
        std::size_t b = 0;
        while (b < ts.size() && ts[b].kind == PPTokKind::Whitespace) ++b;
        std::size_t e = ts.size();
        while (e > b && ts[e - 1].kind == PPTokKind::Whitespace) --e;
        return std::vector<PPTok>(ts.begin() + static_cast<std::ptrdiff_t>(b),
                ts.begin() + static_cast<std::ptrdiff_t>(e));
    }

    static std::string join_toks(const std::vector<PPTok>& ts) {
        std::string s;
        for (const auto& t : ts) s += t.text;
        return s;
    }

    static std::vector<PPTok> apply_token_pasting(const std::vector<PPTok>& body) {
        std::vector<PPTok> out;
        for (std::size_t i = 0; i < body.size(); ++i) {
            if (body[i].kind == PPTokKind::HashHash) {
                // Pop trailing whitespace in `out`
                while (!out.empty() && out.back().kind == PPTokKind::Whitespace) out.pop_back();
                // Skip leading whitespace after `##`
                std::size_t j = i + 1;
                while (j < body.size() && body[j].kind == PPTokKind::Whitespace) ++j;
                if (!out.empty() && j < body.size()) {
                    std::string pasted = out.back().text + body[j].text;
                    out.pop_back();
                    auto reparsed = tokenize_pp(pasted);
                    out.insert(out.end(), reparsed.begin(), reparsed.end());
                    i = j;
                } else if (j < body.size()) {
                    out.push_back(body[j]);
                    i = j;
                }
                continue;
            }
            out.push_back(body[i]);
        }
        return out;
    }

    static std::vector<PPTok> substitute_macro_body(const Macro& m,
            const std::unordered_map<std::string, std::vector<PPTok>>& raw_map,
            const std::unordered_map<std::string, std::vector<PPTok>>& exp_map, bool empty_va_args) {
        auto body = tokenize_pp(m.body);
        std::vector<PPTok> stage1;
        stage1.reserve(body.size());

        auto next_non_ws = [&](std::size_t pos) -> std::size_t {
            while (pos < body.size() && body[pos].kind == PPTokKind::Whitespace) ++pos;
            return pos;
        };

        auto prev_non_ws_is_hh = [&](std::size_t pos) -> bool {
            while (pos > 0) {
                --pos;
                if (body[pos].kind == PPTokKind::Whitespace) continue;
                return body[pos].kind == PPTokKind::HashHash;
            }
            return false;
        };

        for (std::size_t i = 0; i < body.size(); ++i) {
            const auto& t = body[i];

            // Handle GCC `, ## __VA_ARGS__` elision when variadic arg is empty
            if (m.is_variadic && empty_va_args && t.kind == PPTokKind::Other && t.text == ",") {
                std::size_t j = next_non_ws(i + 1);
                if (j < body.size() && body[j].kind == PPTokKind::HashHash) {
                    std::size_t k = next_non_ws(j + 1);
                    if (k < body.size() && body[k].kind == PPTokKind::Ident && body[k].text == m.vararg_name) {
                        i = k;
                        continue;
                    }
                }
            }

            // Handle `#param` stringification
            if (t.kind == PPTokKind::Hash) {
                std::size_t j = next_non_ws(i + 1);
                if (j < body.size() && body[j].kind == PPTokKind::Ident) {
                    auto rit = raw_map.find(body[j].text);
                    if (rit != raw_map.end()) {
                        stage1.push_back({PPTokKind::String, stringify_arg(join_toks(rit->second))});
                        i = j;
                        continue;
                    }
                }
                stage1.push_back(t);
                continue;
            }

            if (t.kind == PPTokKind::Ident) {
                auto rit = raw_map.find(t.text);
                if (rit != raw_map.end()) {
                    // C standard: operands adjacent to ## are NOT pre-expanded before pasting!
                    std::size_t nxt = next_non_ws(i + 1);
                    bool adj_hh = prev_non_ws_is_hh(i) ||
                                  (nxt < body.size() && body[nxt].kind == PPTokKind::HashHash);
                    const auto& repl = adj_hh ? rit->second : exp_map.at(t.text);
                    stage1.insert(stage1.end(), repl.begin(), repl.end());
                    continue;
                }
            }

            stage1.push_back(t);
        }

        return apply_token_pasting(stage1);
    }

    PreprocOptions opts_;
    std::unordered_map<std::string, Macro> macros_;
};

} // namespace

std::string preprocess_souffle(
        const std::string& source, const std::string& filename, const PreprocOptions& opts) {
    Preprocessor pp(opts);
    return pp.run(source, filename);
}

std::string preprocess_souffle_file(const std::string& filepath, const PreprocOptions& opts) {
    std::ifstream ifs(filepath, std::ios::in | std::ios::binary);
    if (!ifs.is_open()) {
        throw CompileError(SourceSpan{filepath, 1, 1, 1, 1}, "cannot open Souffle source file: " + filepath);
    }
    std::ostringstream buf;
    buf << ifs.rdbuf();
    return preprocess_souffle(buf.str(), filepath, opts);
}

} // namespace lattix::compiler::souffle
