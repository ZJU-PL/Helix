#include "lattix/compiler/souffle_lexer.hpp"

#include <cctype>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <optional>
#include <sstream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

namespace lattix::compiler::souffle {

const char* token_kind_name(TokKind kind) noexcept {
    switch (kind) {
        case TokKind::Eof: return "end of input";
        case TokKind::Enter: return "start of included file";
        case TokKind::Leave: return "end of included file";
        case TokKind::Ident: return "identifier";
        case TokKind::String: return "string";
        case TokKind::Number: return "number";
        case TokKind::Unsigned: return "unsigned";
        case TokKind::Float: return "float";
        case TokKind::OuterDocComment: return "outer doc comment";
        case TokKind::InnerDocComment: return "inner doc comment";
        case TokKind::Decl: return ".decl";
        case TokKind::Functor: return ".functor";
        case TokKind::InputDecl: return ".input";
        case TokKind::OutputDecl: return ".output";
        case TokKind::PrintSizeDecl: return ".printsize";
        case TokKind::LimitSizeDecl: return ".limitsize";
        case TokKind::Type: return ".type";
        case TokKind::Component: return ".comp";
        case TokKind::Init: return ".init";
        case TokKind::NumberType: return ".number_type";
        case TokKind::SymbolType: return ".symbol_type";
        case TokKind::Override: return ".override";
        case TokKind::Pragma: return ".pragma";
        case TokKind::Plan: return ".plan";
        case TokKind::Lattice: return ".lattice";
        case TokKind::DebugDelta: return "debug_delta";
        case TokKind::Autoinc: return "autoinc";
        case TokKind::Iteration: return "recursive_iteration_cnt";
        case TokKind::ChoiceDomain: return "choice-domain";
        case TokKind::Stateful: return "stateful";
        case TokKind::As: return "as";
        case TokKind::Nil: return "nil";
        case TokKind::Underscore: return "_";
        case TokKind::TrueLit: return "true";
        case TokKind::FalseLit: return "false";
        case TokKind::BwAnd: return "band";
        case TokKind::BwOr: return "bor";
        case TokKind::BwXor: return "bxor";
        case TokKind::BwNot: return "bnot";
        case TokKind::BwShl: return "bshl";
        case TokKind::BwShr: return "bshr";
        case TokKind::BwShru: return "bshru";
        case TokKind::LAnd: return "land";
        case TokKind::LOr: return "lor";
        case TokKind::LXor: return "lxor";
        case TokKind::LNot: return "lnot";
        case TokKind::TMatch: return "match";
        case TokKind::TContains: return "contains";
        case TokKind::Cat: return "cat";
        case TokKind::Ord: return "ord";
        case TokKind::Range: return "range";
        case TokKind::Strlen: return "strlen";
        case TokKind::Substr: return "substr";
        case TokKind::ToFloat: return "to_float";
        case TokKind::ToNumber: return "to_number";
        case TokKind::ToString: return "to_string";
        case TokKind::ToUnsigned: return "to_unsigned";
        case TokKind::Count: return "count";
        case TokKind::Min: return "min";
        case TokKind::Max: return "max";
        case TokKind::Sum: return "sum";
        case TokKind::Mean: return "mean";
        case TokKind::OutputQual: return "output";
        case TokKind::InputQual: return "input";
        case TokKind::OverridableQual: return "overridable";
        case TokKind::PrintSizeQual: return "printsize";
        case TokKind::EqRelQual: return "eqrel";
        case TokKind::InlineQual: return "inline";
        case TokKind::NoInlineQual: return "no_inline";
        case TokKind::MagicQual: return "magic";
        case TokKind::NoMagicQual: return "no_magic";
        case TokKind::BrieQual: return "brie";
        case TokKind::BTreeDeleteQual: return "btree_delete";
        case TokKind::BTreeQual: return "btree";
        case TokKind::Pipe: return "|";
        case TokKind::LBracket: return "[";
        case TokKind::RBracket: return "]";
        case TokKind::Dollar: return "$";
        case TokKind::Plus: return "+";
        case TokKind::MapsTo: return "->";
        case TokKind::Minus: return "-";
        case TokKind::LParen: return "(";
        case TokKind::RParen: return ")";
        case TokKind::Comma: return ",";
        case TokKind::DoubleColon: return "::";
        case TokKind::Colon: return ":";
        case TokKind::Semicolon: return ";";
        case TokKind::Dot: return ".";
        case TokKind::Subtype: return "<:";
        case TokKind::Le: return "<=";
        case TokKind::Ge: return ">=";
        case TokKind::Ne: return "!=";
        case TokKind::Equals: return "=";
        case TokKind::Exclamation: return "!";
        case TokKind::Star: return "*";
        case TokKind::Slash: return "/";
        case TokKind::Caret: return "^";
        case TokKind::Percent: return "%";
        case TokKind::LBrace: return "{";
        case TokKind::RBrace: return "}";
        case TokKind::Lt: return "<";
        case TokKind::Gt: return ">";
        case TokKind::If: return ":-";
        case TokKind::AtNot: return "@!";
        case TokKind::At: return "@";
    }
    return "<unknown>";
}

namespace {

inline bool is_horiz_ws(char c) noexcept {
    return c == ' ' || c == '\t' || c == '\r' || c == '\v' || c == '\f';
}

inline bool is_ident_char(char c) noexcept {
    unsigned char uc = static_cast<unsigned char>(c);
    return std::isalnum(uc) || c == '_' || c == '?';
}

inline bool is_ident_start_char(char c) noexcept {
    unsigned char uc = static_cast<unsigned char>(c);
    return std::isalpha(uc) || c == '_' || c == '?';
}

inline std::string unescape_string(std::string_view raw, const SourceSpan& /*span*/) {
    std::string out;
    out.reserve(raw.size());
    for (std::size_t i = 0; i < raw.size(); ++i) {
        if (raw[i] == '\\' && i + 1 < raw.size()) {
            char nxt = raw[++i];
            switch (nxt) {
                case '"': out.push_back('"'); break;
                case '\'': out.push_back('\''); break;
                case '\\': out.push_back('\\'); break;
                case 'a': out.push_back('\a'); break;
                case 'b': out.push_back('\b'); break;
                case 'f': out.push_back('\f'); break;
                case 'n': out.push_back('\n'); break;
                case 'r': out.push_back('\r'); break;
                case 't': out.push_back('\t'); break;
                case 'v': out.push_back('\v'); break;
                default:
                    // Preserve unknown escapes (e.g. regex `\.` in Doop benchmarks) literally.
                    out.push_back('\\');
                    out.push_back(nxt);
                    break;
            }
        } else {
            out.push_back(raw[i]);
        }
    }
    return out;
}

const std::unordered_map<std::string_view, TokKind>& keyword_table() {
    static const std::unordered_map<std::string_view, TokKind> tbl = {
        {"debug_delta", TokKind::DebugDelta},
        {"autoinc", TokKind::Autoinc},
        {"band", TokKind::BwAnd},
        {"bor", TokKind::BwOr},
        {"bxor", TokKind::BwXor},
        {"bnot", TokKind::BwNot},
        {"bshl", TokKind::BwShl},
        {"bshr", TokKind::BwShr},
        {"bshru", TokKind::BwShru},
        {"land", TokKind::LAnd},
        {"lor", TokKind::LOr},
        {"lxor", TokKind::LXor},
        {"lnot", TokKind::LNot},
        {"match", TokKind::TMatch},
        {"mean", TokKind::Mean},
        {"cat", TokKind::Cat},
        {"ord", TokKind::Ord},
        {"range", TokKind::Range},
        {"strlen", TokKind::Strlen},
        {"substr", TokKind::Substr},
        {"stateful", TokKind::Stateful},
        {"contains", TokKind::TContains},
        {"output", TokKind::OutputQual},
        {"input", TokKind::InputQual},
        {"overridable", TokKind::OverridableQual},
        {"printsize", TokKind::PrintSizeQual},
        {"eqrel", TokKind::EqRelQual},
        {"inline", TokKind::InlineQual},
        {"no_inline", TokKind::NoInlineQual},
        {"magic", TokKind::MagicQual},
        {"no_magic", TokKind::NoMagicQual},
        {"brie", TokKind::BrieQual},
        {"btree_delete", TokKind::BTreeDeleteQual},
        {"btree", TokKind::BTreeQual},
        {"min", TokKind::Min},
        {"max", TokKind::Max},
        {"as", TokKind::As},
        {"nil", TokKind::Nil},
        {"count", TokKind::Count},
        {"sum", TokKind::Sum},
        {"true", TokKind::TrueLit},
        {"false", TokKind::FalseLit},
        {"to_float", TokKind::ToFloat},
        {"to_number", TokKind::ToNumber},
        {"to_string", TokKind::ToString},
        {"to_unsigned", TokKind::ToUnsigned},
        {"recursive_iteration_cnt", TokKind::Iteration},
    };
    return tbl;
}

const std::unordered_map<std::string_view, TokKind>& dot_directive_table() {
    static const std::unordered_map<std::string_view, TokKind> tbl = {
        {".decl", TokKind::Decl},
        {".functor", TokKind::Functor},
        {".input", TokKind::InputDecl},
        {".output", TokKind::OutputDecl},
        {".printsize", TokKind::PrintSizeDecl},
        {".limitsize", TokKind::LimitSizeDecl},
        {".type", TokKind::Type},
        {".comp", TokKind::Component},
        {".init", TokKind::Init},
        {".number_type", TokKind::NumberType},
        {".symbol_type", TokKind::SymbolType},
        {".override", TokKind::Override},
        {".pragma", TokKind::Pragma},
        {".plan", TokKind::Plan},
        {".lattice", TokKind::Lattice},
    };
    return tbl;
}

struct IncludeFrame {
    std::string reported_file;
    std::string physical_file;
    int include_line = 1;
    int include_col = 1;
};

class Lexer {
public:
    Lexer(const LexerOptions& opts) : opts_(opts) {}

    std::vector<Token> run(const std::string& source, const std::string& filename) {
        std::vector<Token> tokens;
        include_stack_.push_back(IncludeFrame{filename, filename, 1, 1});
        lex_buffer(source, filename, 0, tokens);
        SourceSpan eof_span{current_reported_file(), last_line_, last_col_, last_line_, last_col_};
        tokens.push_back(Token{TokKind::Eof, "", eof_span});
        return tokens;
    }

private:
    const std::string& current_reported_file() const {
        static const std::string kInput = "<input>";
        return include_stack_.empty() ? kInput : include_stack_.back().reported_file;
    }

    const std::string& current_physical_file() const {
        static const std::string kInput = "<input>";
        return include_stack_.empty() ? kInput : include_stack_.back().physical_file;
    }

    std::string format_incl_macro() const {
        if (include_stack_.size() <= 1) return "";
        std::ostringstream os;
        bool first = true;
        // Bottom-up include positions
        for (std::size_t i = 0; i + 1 < include_stack_.size(); ++i) {
            if (!first) os << ';';
            first = false;
            os << include_stack_[i].reported_file << ':' << include_stack_[i + 1].include_line << ':'
               << include_stack_[i + 1].include_col;
        }
        return os.str();
    }

    std::optional<std::filesystem::path> resolve_dot_include(const std::string& req) const {
        std::filesystem::path p(req);
        std::error_code ec;
        if (p.is_absolute()) {
            if (std::filesystem::is_regular_file(p, ec)) return p;
            return std::nullopt;
        }
        const std::string& cur = current_physical_file();
        if (!cur.empty() && cur != "<input>") {
            std::filesystem::path base = std::filesystem::path(cur).parent_path();
            std::filesystem::path cand = base.empty() ? p : (base / p);
            if (std::filesystem::is_regular_file(cand, ec)) return cand;
        }
        for (const auto& dir : opts_.include_dirs) {
            std::filesystem::path cand = std::filesystem::path(dir) / p;
            if (std::filesystem::is_regular_file(cand, ec)) return cand;
        }
        if (std::filesystem::is_regular_file(p, ec)) return p;
        return std::nullopt;
    }

    void lex_buffer(const std::string& src, const std::string& buf_file, int depth,
            std::vector<Token>& out) {
        if (depth > opts_.max_include_depth) {
            throw CompileError(SourceSpan{buf_file, 1, 1, 1, 1},
                    "maximum .include depth exceeded (possible include cycle)");
        }

        const std::size_t n = src.size();
        std::size_t i = 0;
        int line = 1;
        int col = 1;

        auto advance = [&](std::size_t count = 1) {
            for (std::size_t k = 0; k < count && i < n; ++k) {
                if (src[i] == '\n') {
                    ++line;
                    col = 1;
                } else {
                    ++col;
                }
                ++i;
            }
        };

        auto make_span = [&](int sl, int sc) -> SourceSpan {
            return SourceSpan{current_reported_file(), sl, sc, line, col};
        };

        while (i < n) {
            char c = src[i];

            // Whitespace & newlines
            if (c == '\n' || is_horiz_ws(c)) {
                advance();
                continue;
            }

            const int start_line = line;
            const int start_col = col;

            // C preprocessor linemarker: `# ...`
            if (c == '#') {
                std::size_t line_start = i;
                while (i < n && src[i] != '\n') advance();
                std::string marker = src.substr(line_start, i - line_start);
                int lineno = 0;
                int flag = 0;
                std::vector<char> fbuf(marker.size() + 1, '\0');
                if ((std::sscanf(marker.c_str(), "# %d \"%[^\"]\" %d", &lineno, fbuf.data(), &flag) >= 2) ||
                    (std::sscanf(marker.c_str(), "#line %d \"%[^\"]\" %d", &lineno, fbuf.data(), &flag) >= 1)) {
                    if (fbuf[0] != '\0') {
                        std::string fname = unescape_string(fbuf.data(), make_span(start_line, start_col));
                        if (flag == 0) {
                            if (!include_stack_.empty()) {
                                include_stack_.back().reported_file = fname;
                            }
                            line = lineno - 1;
                            col = 1;
                        } else if (flag == 1) {
                            include_stack_.push_back(IncludeFrame{fname, fname, start_line, start_col});
                            line = lineno - 1;
                            col = 1;
                        } else if (flag == 2) {
                            if (include_stack_.size() > 1) {
                                include_stack_.pop_back();
                            }
                            if (!include_stack_.empty()) {
                                include_stack_.back().reported_file = fname;
                            }
                            line = lineno - 1;
                            col = 1;
                        }
                    } else {
                        line = lineno - 1;
                        col = 1;
                    }
                }
                continue;
            }

            // Comments (line `//`, outer doc `///`, inner doc `//!`, block `/* ... */`)
            if (c == '/' && i + 1 < n && src[i + 1] == '/') {
                if (i + 2 < n && (src[i + 2] == '/' || src[i + 2] == '!')) {
                    const char doc_ch = src[i + 2];
                    const TokKind kind = (doc_ch == '/') ? TokKind::OuterDocComment : TokKind::InnerDocComment;
                    std::string content;
                    advance(3);
                    while (true) {
                        std::size_t seg_start = i;
                        while (i < n && src[i] != '\r' && src[i] != '\n') advance();
                        content.append(src, seg_start, i - seg_start);
                        // Check if next line continues the same doc comment
                        std::size_t look = i;
                        if (look < n && src[look] == '\r') ++look;
                        if (look < n && src[look] == '\n') ++look;
                        while (look < n && is_horiz_ws(src[look])) ++look;
                        if (look + 2 < n && src[look] == '/' && src[look + 1] == '/' &&
                            src[look + 2] == doc_ch) {
                            advance((look + 3) - i);
                            content.push_back('\n');
                            continue;
                        }
                        if (i < n && src[i] == '\r') advance();
                        if (i < n && src[i] == '\n') advance();
                        break;
                    }
                    out.push_back(Token{kind, std::move(content), make_span(start_line, start_col)});
                    continue;
                }
                // Normal line comment
                while (i < n && src[i] != '\n') advance();
                continue;
            }

            if (c == '/' && i + 1 < n && src[i + 1] == '*') {
                advance(2);
                bool closed = false;
                while (i < n) {
                    if (src[i] == '*' && i + 1 < n && src[i + 1] == '/') {
                        advance(2);
                        closed = true;
                        break;
                    }
                    advance();
                }
                if (!closed) {
                    throw CompileError(make_span(start_line, start_col),
                            "unterminated comment block, missing '*/'");
                }
                continue;
            }

            // String literal
            if (c == '"') {
                advance(); // opening '"'
                std::size_t raw_start = i;
                bool closed = false;
                while (i < n) {
                    if (src[i] == '\\' && i + 1 < n) {
                        advance(2);
                    } else if (src[i] == '"') {
                        std::size_t raw_end = i;
                        advance(); // closing '"'
                        SourceSpan sp = make_span(start_line, start_col);
                        std::string val = unescape_string(
                                std::string_view(src.data() + raw_start, raw_end - raw_start), sp);
                        out.push_back(Token{TokKind::String, std::move(val), sp});
                        closed = true;
                        break;
                    } else {
                        advance();
                    }
                }
                if (!closed) {
                    throw CompileError(make_span(start_line, start_col), "unterminated string literal");
                }
                continue;
            }

            // Dot-directives (`.decl`, `.type`, `.include`, `.once`, etc.) vs plain `.`
            if (c == '.') {
                std::size_t j = i + 1;
                while (j < n && (std::isalpha(static_cast<unsigned char>(src[j])) || src[j] == '_')) ++j;
                if (j > i + 1) {
                    std::string_view word(src.data() + i, j - i);
                    // `.once` does not require trailing horizontal whitespace
                    if (word == ".once" && (j == n || !is_ident_char(src[j]))) {
                        advance(word.size());
                        std::error_code ec;
                        std::string canon = current_physical_file();
                        auto cp = std::filesystem::weakly_canonical(canon, ec);
                        if (!ec) canon = cp.string();
                        if (!entered_once_.insert(canon).second) {
                            // Already included once — stop scanning this buffer immediately
                            last_line_ = line;
                            last_col_ = col;
                            return;
                        }
                        continue;
                    }
                    // `.include` followed by horizontal whitespace (or newline)
                    if (word == ".include" && j < n && is_horiz_ws(src[j])) {
                        advance(word.size());
                        while (i < n && is_horiz_ws(src[i])) advance();
                        if (i >= n || src[i] != '"') {
                            throw CompileError(make_span(start_line, start_col),
                                    "expected quoted filename after .include");
                        }
                        int str_line = line;
                        int str_col = col;
                        advance(); // opening '"'
                        std::size_t raw_start = i;
                        while (i < n && src[i] != '"') {
                            if (src[i] == '\\' && i + 1 < n) advance(2);
                            else advance();
                        }
                        if (i >= n) {
                            throw CompileError(make_span(str_line, str_col),
                                    "unterminated filename in .include");
                        }
                        std::string inc_rel = unescape_string(
                                std::string_view(src.data() + raw_start, i - raw_start),
                                make_span(str_line, str_col));
                        advance(); // closing '"'

                        auto resolved = resolve_dot_include(inc_rel);
                        if (!resolved) {
                            throw CompileError(make_span(start_line, start_col),
                                    "cannot find include file \"" + inc_rel + "\"");
                        }
                        std::ifstream ifs(*resolved, std::ios::in | std::ios::binary);
                        if (!ifs.is_open()) {
                            throw CompileError(make_span(start_line, start_col),
                                    "cannot read include file \"" + resolved->string() + "\"");
                        }
                        std::ostringstream buf;
                        buf << ifs.rdbuf();

                        std::string path_str = resolved->string();
                        include_stack_.push_back(IncludeFrame{path_str, path_str, start_line, start_col});
                        out.push_back(Token{TokKind::Enter, "", SourceSpan{path_str, 1, 1, 1, 1}});
                        lex_buffer(buf.str(), path_str, depth + 1, out);
                        include_stack_.pop_back();
                        out.push_back(Token{TokKind::Leave, "", make_span(line, col)});
                        continue;
                    }
                    // Other dot-directives match `/{WS}` (matching scanner.ll)
                    if (j < n && is_horiz_ws(src[j])) {
                        auto it = dot_directive_table().find(word);
                        if (it != dot_directive_table().end()) {
                            advance(word.size());
                            out.push_back(Token{it->second, std::string(word), make_span(start_line, start_col)});
                            continue;
                        }
                    }
                }
                advance();
                out.push_back(Token{TokKind::Dot, ".", make_span(start_line, start_col)});
                continue;
            }

            // Numeric literals (IPv4, Float, 0x Hex, 0b Bin, Decimal, with optional trailing 'u')
            if (std::isdigit(static_cast<unsigned char>(c))) {
                // Check hex `0x...` or binary `0b...`
                if (c == '0' && i + 1 < n && src[i + 1] == 'x' && i + 2 < n &&
                    std::isxdigit(static_cast<unsigned char>(src[i + 2]))) {
                    std::size_t s = i;
                    advance(2);
                    while (i < n && std::isxdigit(static_cast<unsigned char>(src[i]))) advance();
                    if (i < n && src[i] == 'u') {
                        advance();
                        out.push_back(Token{TokKind::Unsigned, src.substr(s, i - s), make_span(start_line, start_col)});
                    } else {
                        out.push_back(Token{TokKind::Number, src.substr(s, i - s), make_span(start_line, start_col)});
                    }
                    continue;
                }
                if (c == '0' && i + 1 < n && src[i + 1] == 'b' && i + 2 < n &&
                    (src[i + 2] == '0' || src[i + 2] == '1')) {
                    std::size_t s = i;
                    advance(2);
                    while (i < n && (src[i] == '0' || src[i] == '1')) advance();
                    if (i < n && src[i] == 'u') {
                        advance();
                        out.push_back(Token{TokKind::Unsigned, src.substr(s, i - s), make_span(start_line, start_col)});
                    } else {
                        out.push_back(Token{TokKind::Number, src.substr(s, i - s), make_span(start_line, start_col)});
                    }
                    continue;
                }

                // Check IPv4: [0-9]+.[0-9]+.[0-9]+.[0-9]+
                {
                    std::size_t p = i;
                    int octets[4] = {0, 0, 0, 0};
                    bool is_ip = true;
                    bool ip_overflow = false;
                    for (int part = 0; part < 4; ++part) {
                        if (part > 0) {
                            if (p >= n || src[p] != '.') {
                                is_ip = false;
                                break;
                            }
                            ++p;
                        }
                        if (p >= n || !std::isdigit(static_cast<unsigned char>(src[p]))) {
                            is_ip = false;
                            break;
                        }
                        long long v = 0;
                        while (p < n && std::isdigit(static_cast<unsigned char>(src[p]))) {
                            v = v * 10 + (src[p] - '0');
                            if (v > 255) ip_overflow = true;
                            ++p;
                        }
                        octets[part] = static_cast<int>(v);
                    }
                    if (is_ip) {
                        advance(p - i);
                        SourceSpan sp = make_span(start_line, start_col);
                        if (ip_overflow) {
                            throw CompileError(sp, "IP address octet out of range (must be 0..255)");
                        }
                        uint32_t ip_u = (static_cast<uint32_t>(octets[0]) << 24) |
                                        (static_cast<uint32_t>(octets[1]) << 16) |
                                        (static_cast<uint32_t>(octets[2]) << 8) |
                                        static_cast<uint32_t>(octets[3]);
                        int32_t ip_val = static_cast<int32_t>(ip_u);
                        out.push_back(Token{TokKind::Number, std::to_string(ip_val), sp});
                        continue;
                    }
                }

                // Decimal integer, unsigned, or float
                std::size_t s = i;
                while (i < n && std::isdigit(static_cast<unsigned char>(src[i]))) advance();
                if (i + 1 < n && src[i] == '.' && std::isdigit(static_cast<unsigned char>(src[i + 1]))) {
                    advance(); // '.'
                    while (i < n && std::isdigit(static_cast<unsigned char>(src[i]))) advance();
                    out.push_back(Token{TokKind::Float, src.substr(s, i - s), make_span(start_line, start_col)});
                } else if (i < n && src[i] == 'u') {
                    advance();
                    out.push_back(Token{TokKind::Unsigned, src.substr(s, i - s), make_span(start_line, start_col)});
                } else {
                    out.push_back(Token{TokKind::Number, src.substr(s, i - s), make_span(start_line, start_col)});
                }
                continue;
            }

            // Identifiers, `_`, `choice-domain`, keywords, and `__FILE__`/`__LINE__`/`__INCL__`
            if (is_ident_start_char(c)) {
                std::size_t s = i;
                advance();
                while (i < n && is_ident_char(src[i])) advance();
                std::string word = src.substr(s, i - s);

                // Special hyphenated keyword `choice-domain`
                if (word == "choice" && i + 7 <= n && src.compare(i, 7, "-domain") == 0 &&
                    (i + 7 == n || !is_ident_char(src[i + 7]))) {
                    advance(7);
                    out.push_back(Token{TokKind::ChoiceDomain, "choice-domain", make_span(start_line, start_col)});
                    continue;
                }

                SourceSpan sp = make_span(start_line, start_col);
                if (word == "_") {
                    out.push_back(Token{TokKind::Underscore, "_", sp});
                    continue;
                }
                if (word == "__FILE__") {
                    out.push_back(Token{TokKind::String, current_reported_file(), sp});
                    continue;
                }
                if (word == "__LINE__") {
                    out.push_back(Token{TokKind::Number, std::to_string(start_line), sp});
                    continue;
                }
                if (word == "__INCL__") {
                    out.push_back(Token{TokKind::String, format_incl_macro(), sp});
                    continue;
                }

                auto it = keyword_table().find(word);
                if (it != keyword_table().end()) {
                    out.push_back(Token{it->second, std::move(word), sp});
                } else {
                    out.push_back(Token{TokKind::Ident, std::move(word), sp});
                }
                continue;
            }

            // Multi-character operators & punctuation
            if (i + 1 < n) {
                char c2 = src[i + 1];
                std::optional<TokKind> two_kind;
                if (c == '-' && c2 == '>') two_kind = TokKind::MapsTo;
                else if (c == ':' && c2 == ':') two_kind = TokKind::DoubleColon;
                else if (c == ':' && c2 == '-') two_kind = TokKind::If;
                else if (c == '<' && c2 == ':') two_kind = TokKind::Subtype;
                else if (c == '<' && c2 == '=') two_kind = TokKind::Le;
                else if (c == '>' && c2 == '=') two_kind = TokKind::Ge;
                else if (c == '!' && c2 == '=') two_kind = TokKind::Ne;
                else if (c == '@' && c2 == '!') two_kind = TokKind::AtNot;

                if (two_kind) {
                    std::string txt = src.substr(i, 2);
                    advance(2);
                    out.push_back(Token{*two_kind, std::move(txt), make_span(start_line, start_col)});
                    continue;
                }
            }

            // Single-character operators & punctuation
            std::optional<TokKind> one_kind;
            switch (c) {
                case '|': one_kind = TokKind::Pipe; break;
                case '[': one_kind = TokKind::LBracket; break;
                case ']': one_kind = TokKind::RBracket; break;
                case '$': one_kind = TokKind::Dollar; break;
                case '+': one_kind = TokKind::Plus; break;
                case '-': one_kind = TokKind::Minus; break;
                case '(': one_kind = TokKind::LParen; break;
                case ')': one_kind = TokKind::RParen; break;
                case ',': one_kind = TokKind::Comma; break;
                case ':': one_kind = TokKind::Colon; break;
                case ';': one_kind = TokKind::Semicolon; break;
                case '=': one_kind = TokKind::Equals; break;
                case '!': one_kind = TokKind::Exclamation; break;
                case '*': one_kind = TokKind::Star; break;
                case '/': one_kind = TokKind::Slash; break;
                case '^': one_kind = TokKind::Caret; break;
                case '%': one_kind = TokKind::Percent; break;
                case '{': one_kind = TokKind::LBrace; break;
                case '}': one_kind = TokKind::RBrace; break;
                case '<': one_kind = TokKind::Lt; break;
                case '>': one_kind = TokKind::Gt; break;
                case '@': one_kind = TokKind::At; break;
                default: break;
            }
            if (one_kind) {
                std::string txt(1, c);
                advance();
                out.push_back(Token{*one_kind, std::move(txt), make_span(start_line, start_col)});
                continue;
            }

            std::string bad(1, c);
            advance();
            throw CompileError(make_span(start_line, start_col), "unexpected character '" + bad + "'");
        }

        last_line_ = line;
        last_col_ = col;
    }

    LexerOptions opts_;
    std::vector<IncludeFrame> include_stack_;
    std::unordered_set<std::string> entered_once_;
    int last_line_ = 1;
    int last_col_ = 1;
};

} // namespace

std::vector<Token> lex_souffle(
        const std::string& source, const std::string& filename, const LexerOptions& opts) {
    Lexer lx(opts);
    return lx.run(source, filename);
}

} // namespace lattix::compiler::souffle
