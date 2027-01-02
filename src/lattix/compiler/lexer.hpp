#pragma once

#include "ast.hpp"

#include <string>
#include <string_view>
#include <vector>

namespace lattix::compiler {

enum class TokenKind {
    Eof,
    Verbatim,         // %{ ... }%
    Ident,            // identifier (keywords checked via is_kw)
    IntLit,           // integer literal
    FloatLit,         // floating-point literal
    StringLit,        // "..." or R"d(...)d"
    CharLit,          // '...'
    ArrowLeft,        // <--
    HashBangLBracket, // #![
    HashLBracket,     // #[
    Hash,             // #
    ColonColon,       // ::
    ArrowRight,       // ->
    OrOr,             // ||
    AndAnd,           // &&
    EqEq,             // ==
    BangEq,           // !=
    Le,               // <=
    Ge,               // >=
    Shl,              // <<
    Shr,              // >>
    LParen,           // (
    RParen,           // )
    LBracket,         // [
    RBracket,         // ]
    LBrace,           // {
    RBrace,           // }
    LAngle,           // <
    RAngle,           // >
    Comma,            // ,
    Semi,             // ;
    Colon,            // :
    Dot,              // .
    Eq,               // =
    Bang,             // !
    Question,         // ?
    Pipe,             // |
    Amp,              // &
    Dollar,           // $
    Star,             // *
    Plus,             // +
    Minus,            // -
    Slash,            // /
    Percent,          // %
    Caret,            // ^
    Tilde,            // ~
    Other
};

struct Token {
    TokenKind kind = TokenKind::Eof;
    std::string text;
    std::string leading_ws;
    SourceSpan span;
    int origin_macro_id = 0; // 0 = user source, >0 = hygienic macro expansion id

    [[nodiscard]] bool is(TokenKind k) const noexcept { return kind == k; }
    [[nodiscard]] bool is_kw(std::string_view kw) const noexcept {
        return kind == TokenKind::Ident && text == kw;
    }
};

// Lex a complete .lattix source (or macro body fragment).
// If start_line/start_col are supplied (e.g. for macro bodies), spans are offset accordingly.
[[nodiscard]] std::vector<Token> lex_lattix(
    std::string_view source,
    const std::string& filename = "<input>",
    int start_line = 1,
    int start_col = 1,
    int origin_macro_id = 0);

// Reconstruct exact C++ text from a contiguous range of tokens [begin, end).
[[nodiscard]] std::string reconstruct_tokens(const std::vector<Token>& tokens, std::size_t begin, std::size_t end);

// Unquote a standard C++ string literal token text ("..." or R"d(...)d").
[[nodiscard]] std::string unquote_string_literal(std::string_view lit, const SourceSpan& span);

// Trim leading and trailing ASCII whitespace.
[[nodiscard]] std::string trim_ws(std::string_view s);

} // namespace lattix::compiler
