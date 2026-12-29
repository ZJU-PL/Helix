#include "tptp/tptp_parser.hpp"

#include <cctype>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace helix::tptp {

namespace {

std::string format_parse_error(const std::string& msg,
                               const std::string& file,
                               uint32_t line,
                               uint32_t col) {
    std::ostringstream oss;
    if (!file.empty()) {
        oss << file;
        if (line > 0) {
            oss << ":" << line;
            if (col > 0) oss << ":" << col;
        }
        oss << ": ";
    } else if (line > 0) {
        oss << "line " << line;
        if (col > 0) oss << ", col " << col;
        oss << ": ";
    }
    oss << "TPTP parse error: " << msg;
    return oss.str();
}

enum class TokKind : uint8_t {
    Eof = 0,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Dot,
    Colon,
    ColonEq,
    Star,
    Gt,
    Bang,
    BangGt,
    Question,
    Tilde,
    Amp,
    Pipe,
    Eq,
    Neq,
    Implies,
    ReverseImplies,
    Iff,
    Xor,
    Nand,
    Nor,
    LowerWord,
    UpperWord,
    DollarWord,
    SingleQuoted,
    DistinctObj,
    Integer,
    Rational,
    Real,
    OtherPunct, // e.g. '-' or '/' occurring inside skipped annotations
};

struct Token {
    TokKind kind = TokKind::Eof;
    std::string text;
    uint32_t line = 1;
    uint32_t col = 1;
};

bool is_ident_char(unsigned char c) noexcept {
    return std::isalnum(c) != 0 || c == '_';
}

bool is_digit(unsigned char c) noexcept {
    return c >= '0' && c <= '9';
}

class TptpLexer {
public:
    TptpLexer(std::string_view input, std::string file)
        : input_(input), file_(std::move(file)) {}

    std::vector<Token> tokenize() {
        std::vector<Token> tokens;
        tokens.reserve(input_.size() / 4 + 16);

        while (true) {
            skip_ws_and_comments();
            if (pos_ >= input_.size()) {
                tokens.push_back(Token{TokKind::Eof, "", line_, col_});
                break;
            }

            const uint32_t start_line = line_;
            const uint32_t start_col = col_;
            const char c = cur();

            switch (c) {
                case '(': advance(); tokens.push_back({TokKind::LParen, "(", start_line, start_col}); continue;
                case ')': advance(); tokens.push_back({TokKind::RParen, ")", start_line, start_col}); continue;
                case '[': advance(); tokens.push_back({TokKind::LBracket, "[", start_line, start_col}); continue;
                case ']': advance(); tokens.push_back({TokKind::RBracket, "]", start_line, start_col}); continue;
                case ',': advance(); tokens.push_back({TokKind::Comma, ",", start_line, start_col}); continue;
                case '.': advance(); tokens.push_back({TokKind::Dot, ".", start_line, start_col}); continue;
                case ':':
                    advance();
                    if (cur() == '=') {
                        advance();
                        tokens.push_back({TokKind::ColonEq, ":=", start_line, start_col});
                    } else {
                        tokens.push_back({TokKind::Colon, ":", start_line, start_col});
                    }
                    continue;
                case '*': advance(); tokens.push_back({TokKind::Star, "*", start_line, start_col}); continue;
                case '>': advance(); tokens.push_back({TokKind::Gt, ">", start_line, start_col}); continue;
                case '&': advance(); tokens.push_back({TokKind::Amp, "&", start_line, start_col}); continue;
                case '|': advance(); tokens.push_back({TokKind::Pipe, "|", start_line, start_col}); continue;
                case '?': advance(); tokens.push_back({TokKind::Question, "?", start_line, start_col}); continue;
                case '!':
                    advance();
                    if (cur() == '=') {
                        advance();
                        tokens.push_back({TokKind::Neq, "!=", start_line, start_col});
                    } else if (cur() == '>') {
                        advance();
                        tokens.push_back({TokKind::BangGt, "!>", start_line, start_col});
                    } else {
                        tokens.push_back({TokKind::Bang, "!", start_line, start_col});
                    }
                    continue;
                case '~':
                    advance();
                    if (cur() == '&') {
                        advance();
                        tokens.push_back({TokKind::Nand, "~&", start_line, start_col});
                    } else if (cur() == '|') {
                        advance();
                        tokens.push_back({TokKind::Nor, "~|", start_line, start_col});
                    } else {
                        tokens.push_back({TokKind::Tilde, "~", start_line, start_col});
                    }
                    continue;
                case '=':
                    advance();
                    if (cur() == '>') {
                        advance();
                        tokens.push_back({TokKind::Implies, "=>", start_line, start_col});
                    } else {
                        tokens.push_back({TokKind::Eq, "=", start_line, start_col});
                    }
                    continue;
                case '<':
                    if (peek(1) == '=' && peek(2) == '>') {
                        advance(); advance(); advance();
                        tokens.push_back({TokKind::Iff, "<=>", start_line, start_col});
                    } else if (peek(1) == '~' && peek(2) == '>') {
                        advance(); advance(); advance();
                        tokens.push_back({TokKind::Xor, "<~>", start_line, start_col});
                    } else if (peek(1) == '=') {
                        advance(); advance();
                        tokens.push_back({TokKind::ReverseImplies, "<=", start_line, start_col});
                    } else {
                        throw TptpParseError("Unexpected character '<'", file_, start_line, start_col);
                    }
                    continue;
                case '\'':
                    tokens.push_back(lex_quoted('\'', TokKind::SingleQuoted, start_line, start_col));
                    continue;
                case '"':
                    tokens.push_back(lex_quoted('"', TokKind::DistinctObj, start_line, start_col));
                    continue;
                case '$':
                    tokens.push_back(lex_dollar_word(start_line, start_col));
                    continue;
                default:
                    break;
            }

            if ((c == '+' || c == '-') && is_digit(static_cast<unsigned char>(peek(1)))) {
                tokens.push_back(lex_number(start_line, start_col));
                continue;
            }
            if (is_digit(static_cast<unsigned char>(c))) {
                tokens.push_back(lex_number(start_line, start_col));
                continue;
            }
            if (c >= 'a' && c <= 'z') {
                size_t s = pos_;
                while (pos_ < input_.size() && is_ident_char(static_cast<unsigned char>(cur()))) {
                    advance();
                }
                tokens.push_back({TokKind::LowerWord, std::string(input_.substr(s, pos_ - s)), start_line, start_col});
                continue;
            }
            if (c >= 'A' && c <= 'Z') {
                size_t s = pos_;
                while (pos_ < input_.size() && is_ident_char(static_cast<unsigned char>(cur()))) {
                    advance();
                }
                tokens.push_back({TokKind::UpperWord, std::string(input_.substr(s, pos_ - s)), start_line, start_col});
                continue;
            }

            // Allow punctuation such as '-' / '/' / '@' to tokenize as OtherPunct so optional
            // TPTP source/useful_info annotations never trip lexing; parser rejects them in formulas.
            if (c == '-' || c == '+' || c == '/' || c == '@' || c == '^' || c == ';') {
                std::string ch(1, c);
                advance();
                tokens.push_back({TokKind::OtherPunct, std::move(ch), start_line, start_col});
                continue;
            }

            throw TptpParseError(std::string("Unexpected character '") + c + "'",
                                 file_, start_line, start_col);
        }

        return tokens;
    }

private:
    char cur() const noexcept {
        return pos_ < input_.size() ? input_[pos_] : '\0';
    }

    char peek(size_t offset) const noexcept {
        return (pos_ + offset) < input_.size() ? input_[pos_ + offset] : '\0';
    }

    void advance() noexcept {
        if (pos_ >= input_.size()) return;
        if (input_[pos_] == '\n') {
            ++line_;
            col_ = 1;
        } else {
            ++col_;
        }
        ++pos_;
    }

    void skip_ws_and_comments() {
        while (pos_ < input_.size()) {
            const unsigned char c = static_cast<unsigned char>(cur());
            if (std::isspace(c)) {
                advance();
                continue;
            }
            if (c == '%') {
                while (pos_ < input_.size() && cur() != '\n') advance();
                continue;
            }
            if (c == '/' && peek(1) == '*') {
                const uint32_t c_line = line_;
                const uint32_t c_col = col_;
                advance();
                advance();
                bool closed = false;
                while (pos_ < input_.size()) {
                    if (cur() == '*' && peek(1) == '/') {
                        advance();
                        advance();
                        closed = true;
                        break;
                    }
                    advance();
                }
                if (!closed) {
                    throw TptpParseError("Unterminated block comment '/" "*'", file_, c_line, c_col);
                }
                continue;
            }
            break;
        }
    }

    Token lex_quoted(char quote, TokKind kind, uint32_t start_line, uint32_t start_col) {
        advance(); // opening quote
        std::string val;
        while (pos_ < input_.size()) {
            char c = cur();
            if (c == quote) {
                advance();
                return Token{kind, std::move(val), start_line, start_col};
            }
            if (c == '\n' || c == '\r') {
                throw TptpParseError("Unterminated quoted token before newline", file_, start_line, start_col);
            }
            if (c == '\\') {
                advance();
                if (pos_ >= input_.size()) {
                    throw TptpParseError("Unterminated escape in quoted token", file_, start_line, start_col);
                }
                char esc = cur();
                if (esc == quote || esc == '\\') {
                    val.push_back(esc);
                } else {
                    val.push_back('\\');
                    val.push_back(esc);
                }
                advance();
                continue;
            }
            val.push_back(c);
            advance();
        }
        throw TptpParseError("Unterminated quoted token at EOF", file_, start_line, start_col);
    }

    Token lex_dollar_word(uint32_t start_line, uint32_t start_col) {
        size_t s = pos_;
        advance(); // first '$'
        if (cur() == '$') advance(); // optional second '$'
        if (!std::isalpha(static_cast<unsigned char>(cur()))) {
            throw TptpParseError("Expected identifier after '$'", file_, start_line, start_col);
        }
        while (pos_ < input_.size() && is_ident_char(static_cast<unsigned char>(cur()))) {
            advance();
        }
        return Token{TokKind::DollarWord, std::string(input_.substr(s, pos_ - s)), start_line, start_col};
    }

    Token lex_number(uint32_t start_line, uint32_t start_col) {
        size_t s = pos_;
        if (cur() == '+' || cur() == '-') advance();
        while (pos_ < input_.size() && is_digit(static_cast<unsigned char>(cur()))) advance();

        // Rational: [+-]?[0-9]+/[0-9]+ (guard against '/*' comment)
        if (cur() == '/' && is_digit(static_cast<unsigned char>(peek(1)))) {
            advance();
            while (pos_ < input_.size() && is_digit(static_cast<unsigned char>(cur()))) advance();
            return Token{TokKind::Rational, std::string(input_.substr(s, pos_ - s)), start_line, start_col};
        }

        bool is_real = false;
        if (cur() == '.' && is_digit(static_cast<unsigned char>(peek(1)))) {
            is_real = true;
            advance();
            while (pos_ < input_.size() && is_digit(static_cast<unsigned char>(cur()))) advance();
        }
        if ((cur() == 'e' || cur() == 'E') &&
            (is_digit(static_cast<unsigned char>(peek(1))) ||
             ((peek(1) == '+' || peek(1) == '-') && is_digit(static_cast<unsigned char>(peek(2)))))) {
            is_real = true;
            advance();
            if (cur() == '+' || cur() == '-') advance();
            while (pos_ < input_.size() && is_digit(static_cast<unsigned char>(cur()))) advance();
        }

        return Token{is_real ? TokKind::Real : TokKind::Integer,
                     std::string(input_.substr(s, pos_ - s)),
                     start_line, start_col};
    }

    std::string_view input_;
    std::string file_;
    size_t pos_ = 0;
    uint32_t line_ = 1;
    uint32_t col_ = 1;
};

struct IncludeState {
    std::unordered_set<std::string> active_files;
    std::unordered_set<std::string> included_whole_files;
    uint32_t depth = 0;
    bool has_unsupported_thf = false;
};

TptpRole parse_role_name(std::string_view r, const std::string& file, uint32_t line, uint32_t col) {
    if (r == "axiom") return TptpRole::Axiom;
    if (r == "hypothesis") return TptpRole::Hypothesis;
    if (r == "definition") return TptpRole::Definition;
    if (r == "assumption") return TptpRole::Assumption;
    if (r == "lemma") return TptpRole::Lemma;
    if (r == "theorem") return TptpRole::Theorem;
    if (r == "corollary") return TptpRole::Corollary;
    if (r == "conjecture") return TptpRole::Conjecture;
    if (r == "negated_conjecture") return TptpRole::NegatedConjecture;
    if (r == "plain") return TptpRole::Plain;
    if (r == "type") return TptpRole::Type;
    if (r == "fi_domain") return TptpRole::FiDomain;
    if (r == "fi_functors") return TptpRole::FiFunctors;
    if (r == "fi_predicates") return TptpRole::FiPredicates;
    if (r == "unknown") return TptpRole::Unknown;
    throw TptpParseError("Unknown TPTP formula role '" + std::string(r) + "'", file, line, col);
}

std::string resolve_include_path(const std::string& raw_path,
                                 const std::string& base_dir,
                                 const TptpParserOptions& opts,
                                 const std::string& cur_file,
                                 uint32_t line,
                                 uint32_t col) {
    namespace fs = std::filesystem;
    std::error_code ec;
    fs::path p(raw_path);
    if (p.is_absolute()) {
        if (fs::exists(p, ec) && fs::is_regular_file(p, ec)) {
            return p.string();
        }
        throw TptpParseError("Included file not found: '" + raw_path + "'", cur_file, line, col);
    }

    // 1. Relative to current input file directory
    if (!base_dir.empty()) {
        fs::path cand = fs::path(base_dir) / p;
        if (fs::exists(cand, ec) && fs::is_regular_file(cand, ec)) {
            return cand.string();
        }
    }

    // 2. Configured include directories
    for (const auto& dir : opts.include_dirs) {
        if (dir.empty()) continue;
        fs::path cand = fs::path(dir) / p;
        if (fs::exists(cand, ec) && fs::is_regular_file(cand, ec)) {
            return cand.string();
        }
    }

    // 3. $TPTP environment variable
    if (const char* tptp_env = std::getenv("TPTP"); tptp_env != nullptr && *tptp_env != '\0') {
        fs::path cand = fs::path(tptp_env) / p;
        if (fs::exists(cand, ec) && fs::is_regular_file(cand, ec)) {
            return cand.string();
        }
    }

    // 4. Ancestor directory discovery (e.g., Problems/<DOM>/prob.p including 'Axioms/...')
    if (!base_dir.empty()) {
        fs::path cur = fs::weakly_canonical(fs::path(base_dir), ec);
        if (ec || cur.empty()) cur = fs::path(base_dir);
        for (int up = 0; up < 4; ++up) {
            fs::path parent = cur.parent_path();
            if (parent.empty() || parent == cur) break;
            fs::path cand = parent / p;
            if (fs::exists(cand, ec) && fs::is_regular_file(cand, ec)) {
                return cand.string();
            }
            cur = std::move(parent);
        }
    }

    // 5. Relative to current working directory when base_dir is empty (stdin/string)
    if (base_dir.empty()) {
        if (fs::exists(p, ec) && fs::is_regular_file(p, ec)) {
            return p.string();
        }
    }

    throw TptpParseError("Included file not found: '" + raw_path + "'", cur_file, line, col);
}

class TptpUnitParser {
public:
    TptpUnitParser(std::vector<Token> tokens,
                   std::string file,
                   std::string base_dir,
                   const TptpParserOptions& opts,
                   IncludeState& inc_state)
        : tokens_(std::move(tokens)),
          file_(std::move(file)),
          base_dir_(std::move(base_dir)),
          opts_(opts),
          inc_state_(inc_state) {}

    void parse_into(std::vector<TptpAnnotatedFormula>& out_items,
                    const std::unordered_set<std::string>* selection_filter = nullptr) {
        while (!at_eof()) {
            const Token& tok = peek();
            if (tok.kind != TokKind::LowerWord) {
                throw error_at(tok, "Expected 'cnf', 'fof', 'tff', or 'include', got '" + tok.text + "'");
            }
            if (tok.text == "include") {
                parse_include(out_items, selection_filter);
            } else if (tok.text == "cnf") {
                parse_annotated_formula(TptpLang::CNF, out_items, selection_filter);
            } else if (tok.text == "fof") {
                parse_annotated_formula(TptpLang::FOF, out_items, selection_filter);
            } else if (tok.text == "tff") {
                parse_annotated_formula(TptpLang::TFF, out_items, selection_filter);
            } else if (tok.text == "thf") {
                inc_state_.has_unsupported_thf = true;
                return;
            } else {
                throw error_at(tok, "Unsupported TPTP language/directive '" + tok.text + "'");
            }
        }
    }

private:
    struct DepthGuard {
        uint32_t& depth;
        DepthGuard(uint32_t& d, uint32_t max_d, const std::string& file, const Token& tok) : depth(d) {
            if (depth >= max_d) {
                throw TptpParseError("Maximum nesting depth exceeded", file, tok.line, tok.col);
            }
            ++depth;
        }
        ~DepthGuard() { --depth; }
    };

    const Token& peek(size_t offset = 0) const noexcept {
        size_t idx = pos_ + offset;
        if (idx >= tokens_.size()) return tokens_.back();
        return tokens_[idx];
    }

    bool at_eof() const noexcept {
        return peek().kind == TokKind::Eof;
    }

    const Token& next() noexcept {
        const Token& t = peek();
        if (pos_ + 1 < tokens_.size()) ++pos_;
        return t;
    }

    bool match(TokKind k) noexcept {
        if (peek().kind == k) {
            next();
            return true;
        }
        return false;
    }

    const Token& expect(TokKind k, const char* desc) {
        const Token& t = peek();
        if (t.kind != k) {
            throw error_at(t, std::string("Expected ") + desc + ", got '" +
                                  (t.kind == TokKind::Eof ? "<EOF>" : t.text) + "'");
        }
        return next();
    }

    TptpParseError error_at(const Token& t, const std::string& msg) const {
        return TptpParseError(msg, file_, t.line, t.col);
    }

    std::string parse_formula_name() {
        const Token& t = peek();
        if (t.kind == TokKind::LowerWord || t.kind == TokKind::SingleQuoted) {
            std::string s = t.text;
            next();
            return s;
        }
        if (t.kind == TokKind::Integer && !t.text.empty() && t.text[0] != '+' && t.text[0] != '-') {
            std::string s = t.text;
            next();
            return s;
        }
        throw error_at(t, "Expected formula name (lower_word, single_quoted, or unsigned integer)");
    }

    void parse_include(std::vector<TptpAnnotatedFormula>& out_items,
                       const std::unordered_set<std::string>* outer_filter) {
        const Token& kw = next(); // 'include'
        expect(TokKind::LParen, "'(' after 'include'");
        const Token& path_tok = expect(TokKind::SingleQuoted, "single-quoted file path in include(...)");
        const std::string raw_path = path_tok.text;

        bool has_selection = false;
        std::unordered_set<std::string> inner_selection;
        if (match(TokKind::Comma)) {
            if (peek().kind == TokKind::LowerWord && peek().text == "all") {
                next();
            } else {
                has_selection = true;
                expect(TokKind::LBracket, "'[' for formula selection list");
                if (peek().kind != TokKind::RBracket) {
                    inner_selection.insert(parse_formula_name());
                    while (match(TokKind::Comma)) {
                        inner_selection.insert(parse_formula_name());
                    }
                }
                expect(TokKind::RBracket, "']' closing formula selection list");
            }
        }
        expect(TokKind::RParen, "')' closing include(...)");
        expect(TokKind::Dot, "'.' after include(...)");

        if (inc_state_.depth >= opts_.max_include_depth) {
            throw error_at(kw, "Maximum include depth (" + std::to_string(opts_.max_include_depth) + ") exceeded");
        }

        const std::string resolved = resolve_include_path(raw_path, base_dir_, opts_, file_, path_tok.line, path_tok.col);
        namespace fs = std::filesystem;
        std::error_code ec;
        std::string canonical = fs::weakly_canonical(fs::path(resolved), ec).string();
        if (ec || canonical.empty()) canonical = resolved;

        if (inc_state_.active_files.count(canonical) != 0) {
            throw error_at(path_tok, "Cyclic include detected: '" + raw_path + "'");
        }
        if (!has_selection && !outer_filter && inc_state_.included_whole_files.count(canonical) != 0) {
            return;
        }

        std::ifstream ifs(resolved, std::ios::binary);
        if (!ifs.is_open()) {
            throw error_at(path_tok, "Cannot open included file: '" + resolved + "'");
        }
        std::ostringstream ss;
        ss << ifs.rdbuf();
        const std::string content = ss.str();

        TptpLexer inc_lex(content, resolved);
        std::vector<Token> inc_tokens = inc_lex.tokenize();
        std::string inc_base_dir = fs::path(resolved).parent_path().string();

        // Combine inner selection and outer filter (if both are present, intersect them).
        std::unordered_set<std::string> combined_filter;
        const std::unordered_set<std::string>* active_filter = nullptr;
        if (has_selection && outer_filter) {
            for (const auto& nm : inner_selection) {
                if (outer_filter->count(nm) != 0) combined_filter.insert(nm);
            }
            active_filter = &combined_filter;
        } else if (has_selection) {
            active_filter = &inner_selection;
        } else if (outer_filter) {
            active_filter = outer_filter;
        }

        inc_state_.active_files.insert(canonical);
        ++inc_state_.depth;
        struct IncGuard {
            IncludeState& st;
            std::string key;
            ~IncGuard() {
                --st.depth;
                st.active_files.erase(key);
            }
        } guard{inc_state_, canonical};

        TptpUnitParser sub_parser(std::move(inc_tokens), resolved, std::move(inc_base_dir), opts_, inc_state_);
        sub_parser.parse_into(out_items, active_filter);

        if (!has_selection && !outer_filter) {
            inc_state_.included_whole_files.insert(canonical);
        }
    }

    void skip_optional_annotations() {
        while (match(TokKind::Comma)) {
            int paren_depth = 0;
            int bracket_depth = 0;
            while (!at_eof()) {
                TokKind k = peek().kind;
                if (paren_depth == 0 && bracket_depth == 0 && (k == TokKind::Comma || k == TokKind::RParen)) {
                    break;
                }
                if (k == TokKind::LParen) ++paren_depth;
                else if (k == TokKind::RParen) {
                    if (paren_depth == 0) break;
                    --paren_depth;
                } else if (k == TokKind::LBracket) ++bracket_depth;
                else if (k == TokKind::RBracket) {
                    if (bracket_depth == 0) {
                        throw error_at(peek(), "Unmatched ']' in annotation");
                    }
                    --bracket_depth;
                }
                next();
            }
            if (paren_depth != 0 || bracket_depth != 0) {
                throw error_at(peek(), "Unclosed delimiter in formula annotation");
            }
        }
    }

    void parse_annotated_formula(TptpLang lang,
                                 std::vector<TptpAnnotatedFormula>& out_items,
                                 const std::unordered_set<std::string>* selection_filter) {
        const Token& kw = next(); // cnf / fof / tff
        expect(TokKind::LParen, "'(' after language keyword");
        const std::string name = parse_formula_name();
        expect(TokKind::Comma, "',' after formula name");
        const Token& role_tok = expect(TokKind::LowerWord, "formula role");
        const TptpRole role = parse_role_name(role_tok.text, file_, role_tok.line, role_tok.col);
        std::string subrole;
        if (peek().kind == TokKind::OtherPunct && peek().text == "-") {
            next(); // '-'
            const Token& sub_tok = peek();
            if (sub_tok.kind != TokKind::LowerWord && sub_tok.kind != TokKind::SingleQuoted) {
                throw error_at(sub_tok, "Expected subrole name after '-' in formula role");
            }
            subrole = sub_tok.text;
            next();
            if (peek().kind == TokKind::LParen) {
                int depth = 0;
                while (!at_eof()) {
                    if (peek().kind == TokKind::LParen) {
                        ++depth;
                    } else if (peek().kind == TokKind::RParen) {
                        --depth;
                        next();
                        if (depth == 0) break;
                        continue;
                    }
                    next();
                }
                if (depth != 0) {
                    throw error_at(sub_tok, "Unclosed '(' in formula subrole");
                }
            }
        }
        expect(TokKind::Comma, "',' after formula role");

        TptpAnnotatedFormula item;
        item.lang = lang;
        item.name = name;
        item.role = role;
        item.subrole = std::move(subrole);
        item.line = kw.line;

        if (role == TptpRole::Type) {
            if (lang != TptpLang::TFF) {
                throw error_at(role_tok, "Role 'type' is only valid in tff(...) declarations");
            }
            item.type_decl = parse_type_decl(name);
        } else if (lang == TptpLang::CNF) {
            item.formula = parse_cnf_formula();
        } else {
            item.formula = parse_formula();
        }

        skip_optional_annotations();
        expect(TokKind::RParen, "')' closing annotated formula");
        expect(TokKind::Dot, "'.' terminating annotated formula");

        if (!selection_filter || selection_filter->count(name) != 0) {
            out_items.push_back(std::move(item));
        }
    }

    // ---- TFF / TF1 Type Declarations ----

    // Find the index of the matching ')' for the '(' at `start_idx`, or `tokens_.size()` if none.
    size_t find_matching_rparen(size_t start_idx) const noexcept {
        int depth = 0;
        for (size_t i = start_idx; i < tokens_.size(); ++i) {
            TokKind k = tokens_[i].kind;
            if (k == TokKind::LParen) {
                ++depth;
            } else if (k == TokKind::RParen) {
                --depth;
                if (depth == 0) return i;
            }
        }
        return tokens_.size();
    }

    // True iff '(' at pos_ wraps the entire type expression (not LHS of '>' or factor of '*').
    bool lparen_is_whole_type_expr() const noexcept {
        if (peek().kind != TokKind::LParen) return false;
        size_t close_idx = find_matching_rparen(pos_);
        if (close_idx >= tokens_.size()) return false;
        TokKind after = (close_idx + 1 < tokens_.size()) ? tokens_[close_idx + 1].kind : TokKind::Eof;
        return after != TokKind::Gt && after != TokKind::Star;
    }

    // True iff '(' at pos_ is a parenthesized product/unitary LHS before '>',
    // containing no top-level '>' and not starting with '!>'.
    bool lparen_is_product_before_gt() const noexcept {
        if (peek().kind != TokKind::LParen) return false;
        if (peek(1).kind == TokKind::BangGt) return false;
        int depth = 0;
        for (size_t i = pos_; i < tokens_.size(); ++i) {
            TokKind k = tokens_[i].kind;
            if (k == TokKind::LParen) {
                ++depth;
            } else if (k == TokKind::RParen) {
                --depth;
                if (depth == 0) {
                    return (i + 1 < tokens_.size()) && tokens_[i + 1].kind == TokKind::Gt;
                }
            } else if (k == TokKind::Gt && depth == 1) {
                return false;
            }
        }
        return false;
    }

    TptpTypeNode parse_type_node() {
        DepthGuard dg(rec_depth_, opts_.max_recursion_depth, file_, peek());
        const Token& t = peek();

        if (t.kind == TokKind::LParen) {
            next(); // '('
            if (peek().kind == TokKind::BangGt) {
                (void)parse_type_expr();
                expect(TokKind::RParen, "')' closing parenthesized polymorphic type");
                TptpTypeNode ho;
                ho.kind = TptpTypeNode::Kind::Arrow;
                ho.name = "!>";
                ho.line = t.line;
                return ho;
            }
            std::vector<TptpTypeNode> items;
            if (peek().kind == TokKind::LParen && lparen_is_product_before_gt()) {
                next(); // inner '('
                items.push_back(parse_type_node());
                while (match(TokKind::Star)) {
                    items.push_back(parse_type_node());
                }
                expect(TokKind::RParen, "')' closing product type");
            } else {
                items.push_back(parse_type_node());
                while (match(TokKind::Star)) {
                    items.push_back(parse_type_node());
                }
            }
            if (match(TokKind::Gt)) {
                TptpTypeNode ret = parse_type_node();
                while (match(TokKind::Gt)) {
                    TptpTypeNode next_ret = parse_type_node();
                    TptpTypeNode cur_arrow;
                    cur_arrow.kind = TptpTypeNode::Kind::Arrow;
                    cur_arrow.line = ret.line;
                    cur_arrow.args.push_back(std::move(ret));
                    cur_arrow.args.push_back(std::move(next_ret));
                    ret = std::move(cur_arrow);
                }
                expect(TokKind::RParen, "')' closing arrow type");
                TptpTypeNode arrow;
                arrow.kind = TptpTypeNode::Kind::Arrow;
                arrow.line = t.line;
                arrow.args = std::move(items);
                arrow.args.push_back(std::move(ret));
                return arrow;
            }
            expect(TokKind::RParen, "')' closing parenthesized type");
            if (items.size() != 1) {
                throw error_at(t, "Expected '>' after product type");
            }
            return std::move(items[0]);
        }

        if (t.kind == TokKind::UpperWord) {
            TptpTypeNode node;
            node.kind = TptpTypeNode::Kind::Var;
            node.name = t.text;
            node.line = t.line;
            next();
            return node;
        }

        if (t.kind == TokKind::DollarWord) {
            if (t.text == "$tType" || t.text == "$i" || t.text == "$o" ||
                t.text == "$int" || t.text == "$real" || t.text == "$rat") {
                TptpTypeNode node;
                node.kind = TptpTypeNode::Kind::Atomic;
                node.name = t.text;
                node.line = t.line;
                next();
                return node;
            }
            throw error_at(t, "Unsupported built-in TFF type '" + t.text + "'");
        }

        if (t.kind == TokKind::LowerWord || t.kind == TokKind::SingleQuoted) {
            TptpTypeNode node;
            node.kind = TptpTypeNode::Kind::Atomic;
            node.name = t.text;
            node.line = t.line;
            next();
            if (match(TokKind::LParen)) {
                if (peek().kind != TokKind::RParen) {
                    node.args.push_back(parse_type_node());
                    while (match(TokKind::Comma)) {
                        node.args.push_back(parse_type_node());
                    }
                }
                expect(TokKind::RParen, "')' closing type constructor arguments");
            }
            return node;
        }

        throw error_at(t, "Expected TFF type, got '" +
                              (t.kind == TokKind::Eof ? "<EOF>" : t.text) + "'");
    }

    TptpTypeExpr parse_type_expr() {
        DepthGuard dg(rec_depth_, opts_.max_recursion_depth, file_, peek());
        if (peek().kind == TokKind::LParen && lparen_is_whole_type_expr()) {
            next(); // '('
            TptpTypeExpr inner = parse_type_expr();
            expect(TokKind::RParen, "')' closing parenthesized type");
            return inner;
        }

        // TF1 polymorphic type quantifier: !>[A: $tType, B: $tType] : <type_expr>
        if (peek().kind == TokKind::BangGt) {
            next(); // '!>'
            expect(TokKind::LBracket, "'[' after '!>'");
            std::vector<std::string> tparams;
            bool non_ttype_param = false;
            while (true) {
                const Token& vt = expect(TokKind::UpperWord, "type variable (UpperWord) in '!>[...]'");
                tparams.push_back(vt.text);
                if (match(TokKind::Colon)) {
                    TptpTypeNode kind_ty = parse_type_node();
                    if (!kind_ty.is_tType()) {
                        non_ttype_param = true;
                    }
                }
                if (!match(TokKind::Comma)) break;
            }
            expect(TokKind::RBracket, "']' closing '!>[...]'");
            expect(TokKind::Colon, "':' after '!>[...]'");
            TptpTypeExpr body = parse_type_expr();
            tparams.insert(tparams.end(), body.type_params.begin(), body.type_params.end());
            body.type_params = std::move(tparams);
            if (non_ttype_param) {
                body.has_higher_order_type = true;
            }
            return body;
        }

        std::vector<TptpTypeNode> lhs_nodes;
        if (peek().kind == TokKind::LParen && lparen_is_product_before_gt()) {
            next(); // '('
            lhs_nodes.push_back(parse_type_node());
            while (match(TokKind::Star)) {
                lhs_nodes.push_back(parse_type_node());
            }
            expect(TokKind::RParen, "')' closing product type");
        } else {
            lhs_nodes.push_back(parse_type_node());
            while (match(TokKind::Star)) {
                lhs_nodes.push_back(parse_type_node());
            }
        }

        TptpTypeExpr ty;
        if (match(TokKind::Gt)) {
            if (peek().kind == TokKind::BangGt) {
                (void)parse_type_expr();
                ty.has_higher_order_type = true;
                return ty;
            }
            TptpTypeNode ret = parse_type_node();
            while (match(TokKind::Gt)) {
                TptpTypeNode next_ret = parse_type_node();
                TptpTypeNode cur_arrow;
                cur_arrow.kind = TptpTypeNode::Kind::Arrow;
                cur_arrow.line = ret.line;
                cur_arrow.args.push_back(std::move(ret));
                cur_arrow.args.push_back(std::move(next_ret));
                ret = std::move(cur_arrow);
            }

            // Parameterized type constructor: ($tType * ... * $tType) > $tType
            if (ret.is_tType()) {
                bool all_tType = !lhs_nodes.empty();
                for (const auto& a : lhs_nodes) {
                    if (!a.is_tType()) {
                        all_tType = false;
                        break;
                    }
                }
                if (all_tType) {
                    ty.is_tType = true;
                    ty.type_ctor_arity = static_cast<uint32_t>(lhs_nodes.size());
                    ty.ret_type = std::move(ret);
                    ty.ret_sort = "$tType";
                    return ty;
                }
                ty.has_higher_order_type = true;
                return ty;
            }

            bool has_ho = ret.contains_arrow();
            for (const auto& a : lhs_nodes) {
                if (a.contains_arrow() || a.is_tType()) {
                    has_ho = true;
                }
            }
            ty.has_higher_order_type = has_ho;
            ty.arg_types = std::move(lhs_nodes);
            ty.ret_type = std::move(ret);
            ty.arg_sorts.reserve(ty.arg_types.size());
            for (const auto& a : ty.arg_types) {
                ty.arg_sorts.push_back(a.is_simple_atomic() ? a.name : std::string{});
            }
            if (ty.ret_type.is_simple_atomic()) {
                ty.ret_sort = ty.ret_type.name;
            }
            return ty;
        }

        if (lhs_nodes.size() != 1) {
            throw error_at(peek(), "Expected '>' after product type");
        }
        TptpTypeNode single = std::move(lhs_nodes[0]);
        if (single.is_tType()) {
            ty.is_tType = true;
            ty.type_ctor_arity = 0;
            ty.ret_type = std::move(single);
            ty.ret_sort = "$tType";
        } else {
            ty.has_higher_order_type = single.contains_arrow();
            if (single.is_simple_atomic()) {
                ty.ret_sort = single.name;
            }
            ty.ret_type = std::move(single);
        }
        return ty;
    }

    std::unique_ptr<TptpTypeDecl> parse_type_decl(const std::string& formula_name) {
        int outer_parens = 0;
        while (match(TokKind::LParen)) {
            ++outer_parens;
        }
        const Token& sym_tok = peek();
        if (sym_tok.kind != TokKind::LowerWord && sym_tok.kind != TokKind::SingleQuoted) {
            throw error_at(sym_tok, "Expected symbol name in tff type declaration");
        }
        std::string sym_name = sym_tok.text;
        uint32_t decl_line = sym_tok.line;
        next();

        expect(TokKind::Colon, "':' in tff type declaration");
        TptpTypeExpr type_expr = parse_type_expr();

        while (outer_parens > 0) {
            expect(TokKind::RParen, "')' closing parenthesized tff type declaration");
            --outer_parens;
        }

        auto decl = std::make_unique<TptpTypeDecl>();
        decl->formula_name = formula_name;
        decl->symbol_name = std::move(sym_name);
        decl->type = std::move(type_expr);
        decl->line = decl_line;
        return decl;
    }

    // ---- CNF Formulas ----

    std::unique_ptr<TptpFormula> parse_cnf_formula() {
        DepthGuard dg(rec_depth_, opts_.max_recursion_depth, file_, peek());
        if (match(TokKind::LParen)) {
            auto inner = parse_cnf_disjunction();
            expect(TokKind::RParen, "')' closing cnf clause");
            return inner;
        }
        return parse_cnf_disjunction();
    }

    std::unique_ptr<TptpFormula> parse_cnf_disjunction() {
        auto first = parse_cnf_literal();
        if (peek().kind != TokKind::Pipe) {
            return first;
        }
        auto disj = std::make_unique<TptpFormula>();
        disj->kind = TptpFormula::Kind::Or;
        disj->line = first->line;
        disj->sub.push_back(std::move(first));
        while (match(TokKind::Pipe)) {
            disj->sub.push_back(parse_cnf_literal());
        }
        return disj;
    }

    std::unique_ptr<TptpFormula> parse_cnf_literal() {
        DepthGuard dg(rec_depth_, opts_.max_recursion_depth, file_, peek());
        if (match(TokKind::LParen)) {
            auto inner = parse_cnf_disjunction();
            expect(TokKind::RParen, "')' in cnf literal");
            return inner;
        }
        if (peek().kind == TokKind::Tilde) {
            const Token& t = next();
            auto f = std::make_unique<TptpFormula>();
            f->kind = TptpFormula::Kind::Not;
            f->line = t.line;
            f->sub.push_back(parse_cnf_literal());
            return f;
        }
        return parse_atomic_formula();
    }

    // ---- FOF / TFF Formulas ----

    std::unique_ptr<TptpFormula> parse_formula() {
        return parse_iff();
    }

    std::unique_ptr<TptpFormula> parse_iff() {
        auto lhs = parse_impl();
        while (peek().kind == TokKind::Iff || peek().kind == TokKind::Xor) {
            const Token& op = next();
            auto rhs = parse_impl();
            auto node = std::make_unique<TptpFormula>();
            node->kind = (op.kind == TokKind::Iff) ? TptpFormula::Kind::Iff : TptpFormula::Kind::Xor;
            node->line = op.line;
            node->sub.push_back(std::move(lhs));
            node->sub.push_back(std::move(rhs));
            lhs = std::move(node);
        }
        return lhs;
    }

    std::unique_ptr<TptpFormula> parse_impl() {
        auto lhs = parse_or();
        const TokKind k = peek().kind;
        if (k == TokKind::Implies) {
            const Token& op = next();
            auto rhs = parse_impl(); // right-associative
            auto node = std::make_unique<TptpFormula>();
            node->kind = TptpFormula::Kind::Implies;
            node->line = op.line;
            node->sub.push_back(std::move(lhs));
            node->sub.push_back(std::move(rhs));
            return node;
        }
        if (k == TokKind::ReverseImplies || k == TokKind::Nand || k == TokKind::Nor) {
            const Token& op = next();
            auto rhs = parse_or();
            auto node = std::make_unique<TptpFormula>();
            if (k == TokKind::ReverseImplies) node->kind = TptpFormula::Kind::ReverseImplies;
            else if (k == TokKind::Nand) node->kind = TptpFormula::Kind::Nand;
            else node->kind = TptpFormula::Kind::Nor;
            node->line = op.line;
            node->sub.push_back(std::move(lhs));
            node->sub.push_back(std::move(rhs));
            return node;
        }
        return lhs;
    }

    std::unique_ptr<TptpFormula> parse_or() {
        auto first = parse_and();
        if (peek().kind != TokKind::Pipe) {
            return first;
        }
        auto disj = std::make_unique<TptpFormula>();
        disj->kind = TptpFormula::Kind::Or;
        disj->line = first->line;
        disj->sub.push_back(std::move(first));
        while (match(TokKind::Pipe)) {
            disj->sub.push_back(parse_and());
        }
        return disj;
    }

    std::unique_ptr<TptpFormula> parse_and() {
        auto first = parse_unit_formula();
        if (peek().kind != TokKind::Amp) {
            return first;
        }
        auto conj = std::make_unique<TptpFormula>();
        conj->kind = TptpFormula::Kind::And;
        conj->line = first->line;
        conj->sub.push_back(std::move(first));
        while (match(TokKind::Amp)) {
            conj->sub.push_back(parse_unit_formula());
        }
        return conj;
    }

    std::unique_ptr<TptpFormula> parse_unit_formula() {
        DepthGuard dg(rec_depth_, opts_.max_recursion_depth, file_, peek());
        const Token& t = peek();

        if (t.kind == TokKind::Tilde) {
            next();
            auto node = std::make_unique<TptpFormula>();
            node->kind = TptpFormula::Kind::Not;
            node->line = t.line;
            node->sub.push_back(parse_unit_formula());
            return node;
        }

        if (t.kind == TokKind::Bang || t.kind == TokKind::Question) {
            const bool is_forall = (t.kind == TokKind::Bang);
            next();
            expect(TokKind::LBracket, "'[' after quantifier");
            std::vector<TptpTypedVar> vars;
            while (true) {
                const Token& vt = expect(TokKind::UpperWord, "quantified variable (UpperWord)");
                TptpTypedVar tv;
                tv.name = vt.text;
                tv.line = vt.line;
                if (match(TokKind::Colon)) {
                    tv.type_node = parse_type_node();
                    if (tv.type_node.is_tType()) {
                        tv.is_type_var = true;
                        tv.sort_name = "$tType";
                    } else if (tv.type_node.is_simple_atomic()) {
                        tv.sort_name = tv.type_node.name;
                    }
                }
                vars.push_back(std::move(tv));
                if (!match(TokKind::Comma)) break;
            }
            expect(TokKind::RBracket, "']' closing quantifier variable list");
            expect(TokKind::Colon, "':' after quantifier variable list");
            auto body = parse_unit_formula();
            auto node = std::make_unique<TptpFormula>();
            node->kind = is_forall ? TptpFormula::Kind::Forall : TptpFormula::Kind::Exists;
            node->line = t.line;
            node->bound_vars = std::move(vars);
            node->sub.push_back(std::move(body));
            return node;
        }

        if (t.kind == TokKind::LParen) {
            next();
            auto inner = parse_formula();
            expect(TokKind::RParen, "')' closing parenthesized formula");
            return inner;
        }

        return parse_atomic_formula();
    }

    // Parse `$let(<types>, <defns>, ...)` header up to the comma before the body.
    std::vector<TptpLetBinding> parse_let_bindings() {
        std::vector<std::pair<std::string, TptpTypeExpr>> type_list;
        auto parse_one_let_type = [&]() {
            int parens = 0;
            while (match(TokKind::LParen)) ++parens;
            const Token& st = peek();
            if (st.kind != TokKind::LowerWord && st.kind != TokKind::SingleQuoted) {
                throw error_at(st, "Expected symbol name in $let type declaration");
            }
            std::string sname = st.text;
            next();
            expect(TokKind::Colon, "':' in $let type declaration");
            TptpTypeExpr ty = parse_type_expr();
            while (parens > 0) {
                expect(TokKind::RParen, "')' closing $let type declaration");
                --parens;
            }
            type_list.emplace_back(std::move(sname), std::move(ty));
        };

        if (match(TokKind::LBracket)) {
            if (peek().kind != TokKind::RBracket) {
                parse_one_let_type();
                while (match(TokKind::Comma)) parse_one_let_type();
            }
            expect(TokKind::RBracket, "']' closing $let type list");
        } else {
            parse_one_let_type();
        }
        expect(TokKind::Comma, "',' after $let types");

        std::unordered_map<std::string, TptpTypeExpr> type_map;
        for (auto& [k, v] : type_list) type_map[k] = v;

        std::vector<TptpLetBinding> bindings;
        auto parse_one_let_defn = [&]() {
            int parens = 0;
            while (match(TokKind::LParen)) ++parens;
            const Token& st = peek();
            if (st.kind != TokKind::LowerWord && st.kind != TokKind::SingleQuoted) {
                throw error_at(st, "Expected symbol name on LHS of $let definition");
            }
            TptpLetBinding b;
            b.name = st.text;
            b.line = st.line;
            next();
            if (match(TokKind::LParen)) {
                if (peek().kind != TokKind::RParen) {
                    const Token& vt = expect(TokKind::UpperWord, "parameter variable in $let LHS");
                    b.params.push_back(vt.text);
                    while (match(TokKind::Comma)) {
                        const Token& vt2 = expect(TokKind::UpperWord, "parameter variable in $let LHS");
                        b.params.push_back(vt2.text);
                    }
                }
                expect(TokKind::RParen, "')' closing $let LHS parameter list");
            }
            if (auto it = type_map.find(b.name); it != type_map.end()) {
                b.type = it->second;
            }
            expect(TokKind::ColonEq, "':=' in $let definition");
            bool is_bool_def =
                (!b.type.ret_sort.empty() && b.type.ret_sort == "$o") ||
                (b.type.ret_type.is_simple_atomic() && b.type.ret_type.name == "$o");
            if (is_bool_def) {
                b.form_def = parse_formula();
            } else {
                b.term_def = parse_term();
            }
            while (parens > 0) {
                expect(TokKind::RParen, "')' closing $let definition");
                --parens;
            }
            bindings.push_back(std::move(b));
        };

        if (match(TokKind::LBracket)) {
            if (peek().kind != TokKind::RBracket) {
                parse_one_let_defn();
                while (match(TokKind::Comma)) parse_one_let_defn();
            }
            expect(TokKind::RBracket, "']' closing $let definition list");
        } else {
            parse_one_let_defn();
        }
        expect(TokKind::Comma, "',' after $let definitions");
        return bindings;
    }

    // Check whether a '$ite(...)' / '$let(...)' token starting at pos_ is immediately followed by '=' or '!='.
    bool ite_followed_by_eq_or_neq() const noexcept {
        if (peek(1).kind != TokKind::LParen) return false;
        int depth = 0;
        for (size_t i = pos_ + 1; i < tokens_.size(); ++i) {
            TokKind k = tokens_[i].kind;
            if (k == TokKind::LParen) {
                ++depth;
            } else if (k == TokKind::RParen) {
                --depth;
                if (depth == 0) {
                    if (i + 1 < tokens_.size()) {
                        TokKind after = tokens_[i + 1].kind;
                        return after == TokKind::Eq || after == TokKind::Neq;
                    }
                    return false;
                }
            }
        }
        return false;
    }

    std::unique_ptr<TptpFormula> parse_atomic_formula() {
        const Token& t = peek();

        if (t.kind == TokKind::DollarWord) {
            if (t.text == "$true") {
                next();
                auto f = std::make_unique<TptpFormula>();
                f->kind = TptpFormula::Kind::True;
                f->line = t.line;
                return f;
            }
            if (t.text == "$false") {
                next();
                auto f = std::make_unique<TptpFormula>();
                f->kind = TptpFormula::Kind::False;
                f->line = t.line;
                return f;
            }
            if (t.text == "$ite_f" || (t.text == "$ite" && !ite_followed_by_eq_or_neq())) {
                next();
                expect(TokKind::LParen, "'(' after $ite");
                auto cond = parse_formula();
                expect(TokKind::Comma, "',' after $ite condition");
                auto then_f = parse_formula();
                expect(TokKind::Comma, "',' after $ite then-branch");
                auto else_f = parse_formula();
                expect(TokKind::RParen, "')' closing $ite");
                auto f = std::make_unique<TptpFormula>();
                f->kind = TptpFormula::Kind::Ite;
                f->line = t.line;
                f->sub.push_back(std::move(cond));
                f->sub.push_back(std::move(then_f));
                f->sub.push_back(std::move(else_f));
                return f;
            }
            if (t.text == "$let" && !ite_followed_by_eq_or_neq()) {
                next();
                expect(TokKind::LParen, "'(' after $let");
                auto bindings = parse_let_bindings();
                auto body = parse_formula();
                expect(TokKind::RParen, "')' closing $let");
                auto f = std::make_unique<TptpFormula>();
                f->kind = TptpFormula::Kind::Let;
                f->line = t.line;
                f->let_bindings = std::move(bindings);
                f->sub.push_back(std::move(body));
                return f;
            }
        }

        // Parse a term first: handles both `t1 = t2` / `t1 != t2` (including `$sum(X,1) = 2`,
        // `$ite(c, t1, t2) = t3`, `X != Y`, `1 = 1`) AND predicate atoms `p(t1, ...)` / `$less(...)`!
        auto lhs = parse_term();

        if (peek().kind == TokKind::Eq || peek().kind == TokKind::Neq) {
            const Token& op = next();
            auto rhs = parse_term();
            auto f = std::make_unique<TptpFormula>();
            f->kind = (op.kind == TokKind::Eq) ? TptpFormula::Kind::Eq : TptpFormula::Kind::Neq;
            f->line = op.line;
            f->term_args.push_back(std::move(lhs));
            f->term_args.push_back(std::move(rhs));
            return f;
        }

        if (lhs->kind == TptpTerm::Kind::App) {
            auto f = std::make_unique<TptpFormula>();
            f->kind = TptpFormula::Kind::Pred;
            f->pred_name = std::move(lhs->name);
            f->is_defined_pred = lhs->is_defined;
            f->term_args = std::move(lhs->args);
            f->line = lhs->line;
            return f;
        }

        if (lhs->kind == TptpTerm::Kind::Var) {
            auto f = std::make_unique<TptpFormula>();
            f->kind = TptpFormula::Kind::BoolVar;
            f->pred_name = std::move(lhs->name);
            f->line = lhs->line;
            return f;
        }

        throw error_at(t, "Expected atomic formula or equality, got non-predicate term");
    }

    // ---- Terms ----

    std::unique_ptr<TptpTerm> parse_term() {
        DepthGuard dg(rec_depth_, opts_.max_recursion_depth, file_, peek());
        const Token& t = peek();

        if (t.kind == TokKind::UpperWord) {
            next();
            auto term = std::make_unique<TptpTerm>();
            term->kind = TptpTerm::Kind::Var;
            term->name = t.text;
            term->line = t.line;
            return term;
        }

        if (t.kind == TokKind::DistinctObj) {
            next();
            auto term = std::make_unique<TptpTerm>();
            term->kind = TptpTerm::Kind::DistinctObj;
            term->name = t.text;
            term->line = t.line;
            return term;
        }

        if (t.kind == TokKind::Integer || t.kind == TokKind::Rational || t.kind == TokKind::Real) {
            next();
            auto term = std::make_unique<TptpTerm>();
            if (t.kind == TokKind::Integer) term->kind = TptpTerm::Kind::IntLit;
            else if (t.kind == TokKind::Rational) term->kind = TptpTerm::Kind::RatLit;
            else term->kind = TptpTerm::Kind::RealLit;
            term->name = t.text;
            term->line = t.line;
            return term;
        }

        if (t.kind == TokKind::DollarWord && (t.text == "$ite" || t.text == "$ite_t")) {
            next();
            expect(TokKind::LParen, "'(' after $ite");
            auto cond = parse_formula();
            expect(TokKind::Comma, "',' after $ite condition");
            auto then_t = parse_term();
            expect(TokKind::Comma, "',' after $ite then-term");
            auto else_t = parse_term();
            expect(TokKind::RParen, "')' closing $ite");
            auto term = std::make_unique<TptpTerm>();
            term->kind = TptpTerm::Kind::Ite;
            term->is_defined = true;
            term->name = "$ite";
            term->ite_cond = std::move(cond);
            term->args.push_back(std::move(then_t));
            term->args.push_back(std::move(else_t));
            term->line = t.line;
            return term;
        }

        if (t.kind == TokKind::DollarWord && t.text == "$let") {
            next();
            expect(TokKind::LParen, "'(' after $let");
            auto bindings = parse_let_bindings();
            auto body = parse_term();
            expect(TokKind::RParen, "')' closing $let");
            auto term = std::make_unique<TptpTerm>();
            term->kind = TptpTerm::Kind::Let;
            term->is_defined = true;
            term->name = "$let";
            term->let_bindings = std::move(bindings);
            term->args.push_back(std::move(body));
            term->line = t.line;
            return term;
        }

        if (t.kind == TokKind::LowerWord || t.kind == TokKind::SingleQuoted || t.kind == TokKind::DollarWord) {
            const bool is_def = (t.kind == TokKind::DollarWord);
            std::string sym = t.text;
            uint32_t ln = t.line;
            next();
            auto term = std::make_unique<TptpTerm>();
            term->kind = TptpTerm::Kind::App;
            term->name = std::move(sym);
            term->is_defined = is_def;
            term->line = ln;
            if (match(TokKind::LParen)) {
                if (peek().kind != TokKind::RParen) {
                    term->args.push_back(parse_term());
                    while (match(TokKind::Comma)) {
                        term->args.push_back(parse_term());
                    }
                }
                expect(TokKind::RParen, "')' closing argument list");
            }
            return term;
        }

        throw error_at(t, "Expected term, got '" + (t.kind == TokKind::Eof ? "<EOF>" : t.text) + "'");
    }

    std::vector<Token> tokens_;
    std::string file_;
    std::string base_dir_;
    const TptpParserOptions& opts_;
    IncludeState& inc_state_;
    size_t pos_ = 0;
    uint32_t rec_depth_ = 0;
};

} // namespace

TptpParseError::TptpParseError(const std::string& msg, std::string file, uint32_t line, uint32_t col)
    : std::runtime_error(format_parse_error(msg, file, line, col)),
      file_(std::move(file)),
      line_(line),
      col_(col) {}

TptpParser::TptpParser(TptpParserOptions opts) : opts_(std::move(opts)) {}

TptpProblem TptpParser::parse_string(std::string_view input,
                                     const std::string& source_name,
                                     const std::string& base_dir) {
    TptpLexer lexer(input, source_name);
    std::vector<Token> tokens = lexer.tokenize();

    IncludeState inc_state;
    TptpProblem problem;
    problem.source_name = source_name;

    TptpUnitParser unit_parser(std::move(tokens), source_name, base_dir, opts_, inc_state);
    unit_parser.parse_into(problem.items);
    problem.has_unsupported_thf = inc_state.has_unsupported_thf;
    return problem;
}

TptpProblem TptpParser::parse_stream(std::istream& in,
                                     const std::string& source_name,
                                     const std::string& base_dir) {
    std::ostringstream ss;
    ss << in.rdbuf();
    return parse_string(ss.str(), source_name, base_dir);
}

TptpProblem TptpParser::parse_file(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs.is_open()) {
        throw TptpParseError("Cannot open TPTP file: '" + path + "'", path, 0, 0);
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    const std::string content = ss.str();

    namespace fs = std::filesystem;
    std::error_code ec;
    fs::path fsp(path);
    std::string canonical = fs::weakly_canonical(fsp, ec).string();
    if (ec || canonical.empty()) canonical = path;
    std::string base_dir = fsp.parent_path().string();

    TptpLexer lexer(content, path);
    std::vector<Token> tokens = lexer.tokenize();

    IncludeState inc_state;
    inc_state.active_files.insert(canonical);
    inc_state.included_whole_files.insert(canonical);

    TptpProblem problem;
    problem.source_name = path;

    TptpUnitParser unit_parser(std::move(tokens), path, base_dir, opts_, inc_state);
    unit_parser.parse_into(problem.items);
    problem.has_unsupported_thf = inc_state.has_unsupported_thf;
    return problem;
}

} // namespace helix::tptp
