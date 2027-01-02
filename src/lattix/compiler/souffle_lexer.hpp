#pragma once

#include "lattix/compiler/ast.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace lattix::compiler::souffle {

enum class TokKind : uint16_t {
    Eof = 0,
    Enter, // entered .include file
    Leave, // left .include file

    // Literals & Identifiers
    Ident,
    String,
    Number,   // signed decimal, 0x hex, 0b bin, or IPv4 converted to integer
    Unsigned, // 42u, 0xffu, 0b101u (raw text includes trailing 'u')
    Float,    // 3.14

    // Doc Comments (syntactic sugar for annotations)
    OuterDocComment, // ///...
    InnerDocComment, // //!...

    // Dot-Directives
    Decl,       // .decl
    Functor,    // .functor
    InputDecl,  // .input
    OutputDecl, // .output
    PrintSizeDecl, // .printsize
    LimitSizeDecl, // .limitsize
    Type,       // .type
    Component,  // .comp
    Init,       // .init
    NumberType, // .number_type
    SymbolType, // .symbol_type
    Override,   // .override
    Pragma,     // .pragma
    Plan,       // .plan
    Lattice,    // .lattice

    // Keywords & Built-ins
    DebugDelta,
    Autoinc,
    Iteration, // recursive_iteration_cnt
    ChoiceDomain, // choice-domain
    Stateful,
    As,
    Nil,
    Underscore, // _
    TrueLit,
    FalseLit,

    // Bitwise & Logical Operator Keywords
    BwAnd,   // band
    BwOr,    // bor
    BwXor,   // bxor
    BwNot,   // bnot
    BwShl,   // bshl
    BwShr,   // bshr
    BwShru,  // bshru
    LAnd,    // land
    LOr,     // lor
    LXor,    // lxor
    LNot,    // lnot

    // Built-in Constraints & Functors
    TMatch,     // match
    TContains,  // contains
    Cat,        // cat
    Ord,        // ord
    Range,      // range
    Strlen,     // strlen
    Substr,     // substr
    ToFloat,    // to_float
    ToNumber,   // to_number
    ToString,   // to_string
    ToUnsigned, // to_unsigned

    // Aggregators
    Count,
    Min,
    Max,
    Sum,
    Mean,

    // Relation Qualifiers & Representations
    OutputQual,
    InputQual,
    OverridableQual,
    PrintSizeQual,
    EqRelQual,
    InlineQual,
    NoInlineQual,
    MagicQual,
    NoMagicQual,
    BrieQual,
    BTreeDeleteQual,
    BTreeQual,

    // Punctuation & Operators
    Pipe,        // |
    LBracket,    // [
    RBracket,    // ]
    Dollar,      // $
    Plus,        // +
    MapsTo,      // ->
    Minus,       // -
    LParen,      // (
    RParen,      // )
    Comma,       // ,
    DoubleColon, // ::
    Colon,       // :
    Semicolon,   // ;
    Dot,         // .
    Subtype,     // <:
    Le,          // <=
    Ge,          // >=
    Ne,          // !=
    Equals,      // =
    Exclamation, // !
    Star,        // *
    Slash,       // /
    Caret,       // ^
    Percent,     // %
    LBrace,      // {
    RBrace,      // }
    Lt,          // <
    Gt,          // >
    If,          // :-
    AtNot,       // @!
    At,          // @
};

struct Token {
    TokKind kind = TokKind::Eof;
    std::string text;
    SourceSpan span;
};

struct LexerOptions {
    std::vector<std::string> include_dirs;
    int max_include_depth = 128;
};

[[nodiscard]] const char* token_kind_name(TokKind kind) noexcept;

// Lexes Souffle 2.5 source text (including C preprocessor `# line "file" [flag]` markers,
// native `.include "..."`, `.once`, `__FILE__`, `__LINE__`, `__INCL__`, doc comments, IPv4, etc.).
[[nodiscard]] std::vector<Token> lex_souffle(
        const std::string& source,
        const std::string& filename = "<input>",
        const LexerOptions& opts = {});

} // namespace lattix::compiler::souffle
