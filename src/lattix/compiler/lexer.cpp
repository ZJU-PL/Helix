#include "lexer.hpp"

#include <cctype>
#include <sstream>

namespace lattix::compiler {

namespace {

bool is_ident_start(char c) {
    unsigned char uc = static_cast<unsigned char>(c);
    return std::isalpha(uc) || c == '_';
}

bool is_ident_continue(char c) {
    unsigned char uc = static_cast<unsigned char>(c);
    return std::isalnum(uc) || c == '_';
}

bool is_word_token(TokenKind k) {
    return k == TokenKind::Ident || k == TokenKind::IntLit || k == TokenKind::FloatLit;
}

class Lexer {
public:
    Lexer(std::string_view src, std::string filename, int start_line, int start_col, int origin_macro_id)
        : src_(src),
          file_(std::move(filename)),
          line_(start_line),
          col_(start_col),
          origin_macro_id_(origin_macro_id) {}

    std::vector<Token> run() {
        std::vector<Token> tokens;
        while (!eof()) {
            std::string ws = consume_ws_and_comments();
            if (eof()) {
                Token tok;
                tok.kind = TokenKind::Eof;
                tok.leading_ws = std::move(ws);
                tok.span = make_span(line_, col_, line_, col_);
                tok.origin_macro_id = origin_macro_id_;
                tokens.push_back(std::move(tok));
                return tokens;
            }
            Token tok = next_token();
            tok.leading_ws = std::move(ws);
            tok.origin_macro_id = origin_macro_id_;
            tokens.push_back(std::move(tok));
        }
        Token eof_tok;
        eof_tok.kind = TokenKind::Eof;
        eof_tok.span = make_span(line_, col_, line_, col_);
        eof_tok.origin_macro_id = origin_macro_id_;
        tokens.push_back(std::move(eof_tok));
        return tokens;
    }

private:
    std::string_view src_;
    std::string file_;
    std::size_t pos_ = 0;
    int line_ = 1;
    int col_ = 1;
    int origin_macro_id_ = 0;

    [[nodiscard]] bool eof() const noexcept { return pos_ >= src_.size(); }
    [[nodiscard]] char peek(std::size_t offset = 0) const noexcept {
        return (pos_ + offset < src_.size()) ? src_[pos_ + offset] : '\0';
    }

    char advance() noexcept {
        char c = src_[pos_++];
        if (c == '\n') {
            ++line_;
            col_ = 1;
        } else {
            ++col_;
        }
        return c;
    }

    [[nodiscard]] SourceSpan make_span(int sl, int sc, int el, int ec) const {
        return SourceSpan{file_, sl, sc, el, ec};
    }

    std::string consume_ws_and_comments() {
        std::string ws;
        while (!eof()) {
            char c = peek();
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                ws.push_back(advance());
            } else if (c == '/' && peek(1) == '/') {
                advance();
                advance();
                while (!eof() && peek() != '\n') {
                    advance();
                }
                ws.push_back(' ');
            } else if (c == '/' && peek(1) == '*') {
                int sl = line_;
                int sc = col_;
                advance();
                advance();
                bool closed = false;
                while (!eof()) {
                    if (peek() == '*' && peek(1) == '/') {
                        advance();
                        advance();
                        closed = true;
                        break;
                    }
                    advance();
                }
                if (!closed) {
                    throw CompileError(make_span(sl, sc, line_, col_), "unterminated block comment");
                }
                ws.push_back(' ');
            } else {
                break;
            }
        }
        return ws;
    }

    bool try_lex_raw_string(int sl, int sc, std::size_t prefix_len, Token& out) {
        // Expect src_[pos_ + prefix_len] == 'R' and src_[pos_ + prefix_len + 1] == '"'
        if (peek(prefix_len) != 'R' || peek(prefix_len + 1) != '"') {
            return false;
        }
        std::size_t start_pos = pos_;
        for (std::size_t i = 0; i < prefix_len + 2; ++i) {
            advance();
        }
        std::string delim;
        while (!eof() && peek() != '(') {
            char c = peek();
            if (c == ')' || c == '\\' || c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                throw CompileError(make_span(sl, sc, line_, col_), "invalid raw string literal delimiter");
            }
            delim.push_back(advance());
        }
        if (eof()) {
            throw CompileError(make_span(sl, sc, line_, col_), "unterminated raw string literal");
        }
        advance(); // '('
        std::string terminator = ")" + delim + "\"";
        while (!eof()) {
            if (pos_ + terminator.size() <= src_.size() &&
                src_.substr(pos_, terminator.size()) == terminator) {
                for (std::size_t i = 0; i < terminator.size(); ++i) {
                    advance();
                }
                out.kind = TokenKind::StringLit;
                out.text = std::string(src_.substr(start_pos, pos_ - start_pos));
                out.span = make_span(sl, sc, line_, col_);
                return true;
            }
            advance();
        }
        throw CompileError(make_span(sl, sc, line_, col_), "unterminated raw string literal");
    }

    Token lex_quoted_string(int sl, int sc, std::size_t prefix_len) {
        std::size_t start_pos = pos_;
        for (std::size_t i = 0; i < prefix_len; ++i) {
            advance();
        }
        advance(); // opening '"'
        while (!eof()) {
            char c = advance();
            if (c == '\\') {
                if (eof()) {
                    throw CompileError(make_span(sl, sc, line_, col_), "unterminated string escape");
                }
                advance();
            } else if (c == '"') {
                Token tok;
                tok.kind = TokenKind::StringLit;
                tok.text = std::string(src_.substr(start_pos, pos_ - start_pos));
                tok.span = make_span(sl, sc, line_, col_);
                return tok;
            } else if (c == '\n') {
                throw CompileError(make_span(sl, sc, line_, col_), "unterminated string literal");
            }
        }
        throw CompileError(make_span(sl, sc, line_, col_), "unterminated string literal");
    }

    Token lex_char_literal(int sl, int sc, std::size_t prefix_len) {
        std::size_t start_pos = pos_;
        for (std::size_t i = 0; i < prefix_len; ++i) {
            advance();
        }
        advance(); // opening '\''
        while (!eof()) {
            char c = advance();
            if (c == '\\') {
                if (eof()) {
                    throw CompileError(make_span(sl, sc, line_, col_), "unterminated char escape");
                }
                advance();
            } else if (c == '\'') {
                Token tok;
                tok.kind = TokenKind::CharLit;
                tok.text = std::string(src_.substr(start_pos, pos_ - start_pos));
                tok.span = make_span(sl, sc, line_, col_);
                return tok;
            } else if (c == '\n') {
                throw CompileError(make_span(sl, sc, line_, col_), "unterminated char literal");
            }
        }
        throw CompileError(make_span(sl, sc, line_, col_), "unterminated char literal");
    }

    Token lex_number(int sl, int sc) {
        std::size_t start_pos = pos_;
        bool is_float = false;
        if (peek() == '0' && (peek(1) == 'x' || peek(1) == 'X' || peek(1) == 'b' || peek(1) == 'B')) {
            advance();
            advance();
            while (!eof()) {
                char c = peek();
                if (std::isxdigit(static_cast<unsigned char>(c)) || c == '\'') {
                    advance();
                } else {
                    break;
                }
            }
            if (peek() == '.' || peek() == 'p' || peek() == 'P') {
                is_float = true;
                if (peek() == '.') {
                    advance();
                    while (!eof() && (std::isxdigit(static_cast<unsigned char>(peek())) || peek() == '\'')) {
                        advance();
                    }
                }
                if (peek() == 'p' || peek() == 'P') {
                    advance();
                    if (peek() == '+' || peek() == '-') advance();
                    while (!eof() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '\'')) {
                        advance();
                    }
                }
            }
        } else {
            while (!eof() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '\'')) {
                advance();
            }
            if (peek() == '.' && std::isdigit(static_cast<unsigned char>(peek(1)))) {
                is_float = true;
                advance();
                while (!eof() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '\'')) {
                    advance();
                }
            }
            if (peek() == 'e' || peek() == 'E') {
                is_float = true;
                advance();
                if (peek() == '+' || peek() == '-') advance();
                while (!eof() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '\'')) {
                    advance();
                }
            }
        }
        // Optional literal suffix (u, ull, f, l, user-defined suffix like _u32)
        while (!eof() && is_ident_continue(peek())) {
            advance();
        }
        Token tok;
        tok.kind = is_float ? TokenKind::FloatLit : TokenKind::IntLit;
        tok.text = std::string(src_.substr(start_pos, pos_ - start_pos));
        tok.span = make_span(sl, sc, line_, col_);
        return tok;
    }

    Token next_token() {
        int sl = line_;
        int sc = col_;
        char c = peek();

        // Verbatim C++ block: %{ ... }%
        if (c == '%' && peek(1) == '{') {
            advance();
            advance();
            int body_line = line_;
            int body_col = col_;
            std::size_t body_start = pos_;
            while (!eof()) {
                if (peek() == '}' && peek(1) == '%') {
                    std::size_t body_end = pos_;
                    advance();
                    advance();
                    Token tok;
                    tok.kind = TokenKind::Verbatim;
                    tok.text = std::string(src_.substr(body_start, body_end - body_start));
                    tok.span = make_span(body_line, body_col, line_, col_);
                    return tok;
                }
                advance();
            }
            throw CompileError(make_span(sl, sc, line_, col_), "unterminated verbatim block `%{ ... }%`");
        }

        // Prefixed string/raw string/char literals: u8"...", u8R"...", L"...", u"...", U"...", R"..."
        if (c == 'u' && peek(1) == '8') {
            Token out;
            if (try_lex_raw_string(sl, sc, 2, out)) return out;
            if (peek(2) == '"') return lex_quoted_string(sl, sc, 2);
            if (peek(2) == '\'') return lex_char_literal(sl, sc, 2);
        }
        if (c == 'L' || c == 'u' || c == 'U') {
            Token out;
            if (try_lex_raw_string(sl, sc, 1, out)) return out;
            if (peek(1) == '"') return lex_quoted_string(sl, sc, 1);
            if (peek(1) == '\'') return lex_char_literal(sl, sc, 1);
        }
        if (c == 'R' && peek(1) == '"') {
            Token out;
            if (try_lex_raw_string(sl, sc, 0, out)) return out;
        }
        if (c == '"') {
            return lex_quoted_string(sl, sc, 0);
        }
        if (c == '\'') {
            return lex_char_literal(sl, sc, 0);
        }

        // Identifier
        if (is_ident_start(c)) {
            std::size_t start_pos = pos_;
            advance();
            while (!eof() && is_ident_continue(peek())) {
                advance();
            }
            Token tok;
            tok.kind = TokenKind::Ident;
            tok.text = std::string(src_.substr(start_pos, pos_ - start_pos));
            tok.span = make_span(sl, sc, line_, col_);
            return tok;
        }

        // Number
        if (std::isdigit(static_cast<unsigned char>(c))) {
            return lex_number(sl, sc);
        }

        // 3-char operators
        if (c == '<' && peek(1) == '-' && peek(2) == '-') {
            advance(); advance(); advance();
            return Token{TokenKind::ArrowLeft, "<--", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '#' && peek(1) == '!' && peek(2) == '[') {
            advance(); advance(); advance();
            return Token{TokenKind::HashBangLBracket, "#![", "", make_span(sl, sc, line_, col_), 0};
        }

        // 2-char operators
        if (c == '#' && peek(1) == '[') {
            advance(); advance();
            return Token{TokenKind::HashLBracket, "#[", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == ':' && peek(1) == ':') {
            advance(); advance();
            return Token{TokenKind::ColonColon, "::", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '-' && peek(1) == '>') {
            advance(); advance();
            return Token{TokenKind::ArrowRight, "->", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '|' && peek(1) == '|') {
            advance(); advance();
            return Token{TokenKind::OrOr, "||", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '&' && peek(1) == '&') {
            advance(); advance();
            return Token{TokenKind::AndAnd, "&&", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '=' && peek(1) == '=') {
            advance(); advance();
            return Token{TokenKind::EqEq, "==", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '!' && peek(1) == '=') {
            advance(); advance();
            return Token{TokenKind::BangEq, "!=", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '<' && peek(1) == '=') {
            advance(); advance();
            return Token{TokenKind::Le, "<=", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '>' && peek(1) == '=') {
            advance(); advance();
            return Token{TokenKind::Ge, ">=", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '<' && peek(1) == '<') {
            advance(); advance();
            return Token{TokenKind::Shl, "<<", "", make_span(sl, sc, line_, col_), 0};
        }
        if (c == '>' && peek(1) == '>') {
            advance(); advance();
            return Token{TokenKind::Shr, ">>", "", make_span(sl, sc, line_, col_), 0};
        }

        // Single-char tokens
        advance();
        std::string txt(1, c);
        TokenKind kind = TokenKind::Other;
        switch (c) {
            case '#': kind = TokenKind::Hash; break;
            case '(': kind = TokenKind::LParen; break;
            case ')': kind = TokenKind::RParen; break;
            case '[': kind = TokenKind::LBracket; break;
            case ']': kind = TokenKind::RBracket; break;
            case '{': kind = TokenKind::LBrace; break;
            case '}': kind = TokenKind::RBrace; break;
            case '<': kind = TokenKind::LAngle; break;
            case '>': kind = TokenKind::RAngle; break;
            case ',': kind = TokenKind::Comma; break;
            case ';': kind = TokenKind::Semi; break;
            case ':': kind = TokenKind::Colon; break;
            case '.': kind = TokenKind::Dot; break;
            case '=': kind = TokenKind::Eq; break;
            case '!': kind = TokenKind::Bang; break;
            case '?': kind = TokenKind::Question; break;
            case '|': kind = TokenKind::Pipe; break;
            case '&': kind = TokenKind::Amp; break;
            case '$': kind = TokenKind::Dollar; break;
            case '*': kind = TokenKind::Star; break;
            case '+': kind = TokenKind::Plus; break;
            case '-': kind = TokenKind::Minus; break;
            case '/': kind = TokenKind::Slash; break;
            case '%': kind = TokenKind::Percent; break;
            case '^': kind = TokenKind::Caret; break;
            case '~': kind = TokenKind::Tilde; break;
            default: kind = TokenKind::Other; break;
        }
        return Token{kind, std::move(txt), "", make_span(sl, sc, line_, col_), 0};
    }
};

} // namespace

std::vector<Token> lex_lattix(
    std::string_view source,
    const std::string& filename,
    int start_line,
    int start_col,
    int origin_macro_id) {
    Lexer lexer(source, filename, start_line, start_col, origin_macro_id);
    return lexer.run();
}

std::string reconstruct_tokens(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    std::string out;
    if (begin >= end || begin >= tokens.size()) {
        return out;
    }
    if (end > tokens.size()) {
        end = tokens.size();
    }
    for (std::size_t i = begin; i < end; ++i) {
        if (i > begin) {
            if (!tokens[i].leading_ws.empty()) {
                out += tokens[i].leading_ws;
            } else if (is_word_token(tokens[i - 1].kind) && is_word_token(tokens[i].kind)) {
                out.push_back(' ');
            }
        }
        out += tokens[i].text;
    }
    return trim_ws(out);
}

std::string unquote_string_literal(std::string_view lit, const SourceSpan& span) {
    // Handle raw string R"delim(...)delim"
    std::size_t rpos = lit.find("R\"");
    if (rpos != std::string_view::npos && rpos <= 2) {
        std::size_t lparen = lit.find('(', rpos + 2);
        if (lparen == std::string_view::npos) {
            throw CompileError(span, "malformed raw string literal");
        }
        std::string_view delim = lit.substr(rpos + 2, lparen - (rpos + 2));
        std::size_t suffix_len = 1 + delim.size() + 1;
        if (lit.size() < lparen + 1 + suffix_len) {
            throw CompileError(span, "malformed raw string literal");
        }
        return std::string(lit.substr(lparen + 1, lit.size() - lparen - 1 - suffix_len));
    }
    std::size_t q = lit.find('"');
    if (q == std::string_view::npos || lit.size() < q + 2 || lit.back() != '"') {
        throw CompileError(span, "expected string literal");
    }
    std::string out;
    for (std::size_t i = q + 1; i + 1 < lit.size(); ++i) {
        char c = lit[i];
        if (c == '\\' && i + 2 < lit.size()) {
            char next = lit[++i];
            switch (next) {
                case 'n': out.push_back('\n'); break;
                case 't': out.push_back('\t'); break;
                case 'r': out.push_back('\r'); break;
                case '\\': out.push_back('\\'); break;
                case '"': out.push_back('"'); break;
                case '\'': out.push_back('\''); break;
                case '0': out.push_back('\0'); break;
                default: out.push_back(next); break;
            }
        } else {
            out.push_back(c);
        }
    }
    return out;
}

std::string trim_ws(std::string_view s) {
    std::size_t b = 0;
    while (b < s.size() && std::isspace(static_cast<unsigned char>(s[b]))) {
        ++b;
    }
    std::size_t e = s.size();
    while (e > b && std::isspace(static_cast<unsigned char>(s[e - 1]))) {
        --e;
    }
    return std::string(s.substr(b, e - b));
}

} // namespace lattix::compiler
