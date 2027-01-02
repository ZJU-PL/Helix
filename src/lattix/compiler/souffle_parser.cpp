#include "lattix/compiler/souffle_parser.hpp"

#include "lattix/compiler/souffle_lexer.hpp"
#include "lattix/compiler/souffle_preproc.hpp"

#include <cstdint>
#include <fstream>
#include <sstream>
#include <string_view>
#include <unordered_set>

namespace lattix::compiler::souffle {

namespace {

int64_t parse_int_literal(const std::string& raw, const SourceSpan& span) {
    try {
        bool neg = (!raw.empty() && raw[0] == '-');
        std::string_view sv = raw;
        if (neg) sv.remove_prefix(1);
        int base = 10;
        if (sv.size() >= 2 && sv[0] == '0' && (sv[1] == 'x' || sv[1] == 'X')) {
            base = 16;
            sv.remove_prefix(2);
        } else if (sv.size() >= 2 && sv[0] == '0' && (sv[1] == 'b' || sv[1] == 'B')) {
            base = 2;
            sv.remove_prefix(2);
        }
        uint64_t mag = std::stoull(std::string(sv), nullptr, base);
        if (neg) {
            return static_cast<int64_t>(0ULL - mag);
        }
        return static_cast<int64_t>(mag);
    } catch (...) {
        throw CompileError(span, "invalid integer literal: '" + raw + "'");
    }
}

uint64_t parse_uint_literal(const std::string& raw, const SourceSpan& span) {
    try {
        std::string_view sv = raw;
        if (!sv.empty() && (sv.back() == 'u' || sv.back() == 'U')) {
            sv.remove_suffix(1);
        }
        int base = 10;
        if (sv.size() >= 2 && sv[0] == '0' && (sv[1] == 'x' || sv[1] == 'X')) {
            base = 16;
            sv.remove_prefix(2);
        } else if (sv.size() >= 2 && sv[0] == '0' && (sv[1] == 'b' || sv[1] == 'B')) {
            base = 2;
            sv.remove_prefix(2);
        }
        return std::stoull(std::string(sv), nullptr, base);
    } catch (...) {
        throw CompileError(span, "invalid unsigned integer literal: '" + raw + "'");
    }
}

double parse_float_literal(const std::string& raw, const SourceSpan& span) {
    try {
        return std::stod(raw);
    } catch (...) {
        throw CompileError(span, "invalid float literal: '" + raw + "'");
    }
}

bool is_math_builtin_name(std::string_view name) noexcept {
    static const std::unordered_set<std::string_view> kMath = {
        "sin", "cos", "tan", "asin", "acos", "atan",
        "sinh", "cosh", "tanh", "asinh", "acosh", "atanh",
        "log", "exp", "abs", "floor", "ceil", "round",
    };
    return kMath.find(name) != kMath.end();
}

bool is_ident_like_for_annotation(TokKind k) noexcept {
    switch (k) {
        case TokKind::Ident:
        case TokKind::As:
        case TokKind::Autoinc:
        case TokKind::BrieQual:
        case TokKind::BTreeDeleteQual:
        case TokKind::BTreeQual:
        case TokKind::BwAnd:
        case TokKind::BwNot:
        case TokKind::BwOr:
        case TokKind::BwShl:
        case TokKind::BwShr:
        case TokKind::BwShru:
        case TokKind::BwXor:
        case TokKind::Cat:
        case TokKind::ChoiceDomain:
        case TokKind::Count:
        case TokKind::EqRelQual:
        case TokKind::FalseLit:
        case TokKind::InlineQual:
        case TokKind::InputQual:
        case TokKind::LAnd:
        case TokKind::LNot:
        case TokKind::LOr:
        case TokKind::LXor:
        case TokKind::MagicQual:
        case TokKind::Max:
        case TokKind::Mean:
        case TokKind::Min:
        case TokKind::Nil:
        case TokKind::NoInlineQual:
        case TokKind::NoMagicQual:
        case TokKind::Ord:
        case TokKind::OutputQual:
        case TokKind::OverridableQual:
        case TokKind::PrintSizeQual:
        case TokKind::Range:
        case TokKind::Stateful:
        case TokKind::Strlen:
        case TokKind::Substr:
        case TokKind::Sum:
        case TokKind::TContains:
        case TokKind::TMatch:
        case TokKind::ToFloat:
        case TokKind::ToNumber:
        case TokKind::ToString:
        case TokKind::ToUnsigned:
        case TokKind::TrueLit:
            return true;
        default:
            return false;
    }
}

bool is_builtin_functor_tok(TokKind k) noexcept {
    switch (k) {
        case TokKind::Cat:
        case TokKind::Ord:
        case TokKind::Range:
        case TokKind::Strlen:
        case TokKind::Substr:
        case TokKind::ToFloat:
        case TokKind::ToNumber:
        case TokKind::ToString:
        case TokKind::ToUnsigned:
            return true;
        default:
            return false;
    }
}

bool is_agg_tok(TokKind k) noexcept {
    switch (k) {
        case TokKind::Count:
        case TokKind::Min:
        case TokKind::Max:
        case TokKind::Sum:
        case TokKind::Mean:
            return true;
        default:
            return false;
    }
}

AggOp tok_to_agg_op(TokKind k) noexcept {
    switch (k) {
        case TokKind::Count: return AggOp::Count;
        case TokKind::Min: return AggOp::Min;
        case TokKind::Max: return AggOp::Max;
        case TokKind::Sum: return AggOp::Sum;
        case TokKind::Mean: return AggOp::Mean;
        default: return AggOp::Count;
    }
}

bool is_comparison_tok(TokKind k) noexcept {
    switch (k) {
        case TokKind::Equals:
        case TokKind::Ne:
        case TokKind::Lt:
        case TokKind::Le:
        case TokKind::Gt:
        case TokKind::Ge:
            return true;
        default:
            return false;
    }
}

BinaryConstraintOp tok_to_comparison_op(TokKind k) noexcept {
    switch (k) {
        case TokKind::Equals: return BinaryConstraintOp::Eq;
        case TokKind::Ne: return BinaryConstraintOp::Ne;
        case TokKind::Lt: return BinaryConstraintOp::Lt;
        case TokKind::Le: return BinaryConstraintOp::Le;
        case TokKind::Gt: return BinaryConstraintOp::Gt;
        case TokKind::Ge: return BinaryConstraintOp::Ge;
        default: return BinaryConstraintOp::Eq;
    }
}

// Pratt operator precedence table (exact match to Souffle parser.yy lines 295-306)
struct InfixInfo {
    BinaryOp op;
    int lbp;
    int rbp;
};

constexpr int PREC_UNARY = 100;

std::optional<InfixInfo> infix_info(TokKind k) noexcept {
    switch (k) {
        case TokKind::LOr:     return InfixInfo{BinaryOp::LOr,   10, 11};
        case TokKind::LXor:    return InfixInfo{BinaryOp::LXor,  20, 21};
        case TokKind::LAnd:    return InfixInfo{BinaryOp::LAnd,  30, 31};
        case TokKind::BwOr:    return InfixInfo{BinaryOp::BOr,   40, 41};
        case TokKind::BwXor:   return InfixInfo{BinaryOp::BXor,  50, 51};
        case TokKind::BwAnd:   return InfixInfo{BinaryOp::BAnd,  60, 61};
        case TokKind::BwShl:   return InfixInfo{BinaryOp::BShl,  70, 71};
        case TokKind::BwShr:   return InfixInfo{BinaryOp::BShr,  70, 71};
        case TokKind::BwShru:  return InfixInfo{BinaryOp::BShru, 70, 71};
        case TokKind::Plus:    return InfixInfo{BinaryOp::Add,   80, 81};
        case TokKind::Minus:   return InfixInfo{BinaryOp::Sub,   80, 81};
        case TokKind::Star:    return InfixInfo{BinaryOp::Mul,   90, 91};
        case TokKind::Slash:   return InfixInfo{BinaryOp::Div,   90, 91};
        case TokKind::Percent: return InfixInfo{BinaryOp::Mod,   90, 91};
        // Right-associative AND higher precedence than unary prefix (PREC_UNARY = 100)
        case TokKind::Caret:   return InfixInfo{BinaryOp::Pow,  110, 109};
        default: return std::nullopt;
    }
}

class Parser {
public:
    Parser(std::vector<Token> tokens, std::string source_file)
        : toks_(std::move(tokens)), source_file_(std::move(source_file)) {}

    SouffleProgram parse_program() {
        SouffleProgram prog;
        prog.source_file = source_file_;

        while (!at_eof()) {
            // Skip .include enter/leave markers
            if (check(TokKind::Enter) || check(TokKind::Leave)) {
                bump();
                continue;
            }

            auto anns = parse_outer_annotations();

            if (at_eof() || check(TokKind::Enter) || check(TokKind::Leave)) {
                if (check(TokKind::Enter) || check(TokKind::Leave)) bump();
                continue;
            }

            if (check(TokKind::Type) || check(TokKind::NumberType) || check(TokKind::SymbolType)) {
                auto td = parse_type_decl();
                td.annotations = std::move(anns);
                prog.types.push_back(std::move(td));
            } else if (check(TokKind::Lattice)) {
                auto ld = parse_lattice_decl();
                ld.annotations = std::move(anns);
                prog.lattices.push_back(std::move(ld));
            } else if (check(TokKind::Functor)) {
                auto fd = parse_functor_decl();
                fd.annotations = std::move(anns);
                prog.functors.push_back(std::move(fd));
            } else if (check(TokKind::Decl)) {
                auto rels = parse_relation_decl();
                for (auto& r : rels) {
                    r.annotations = anns;
                    prog.relations.push_back(std::move(r));
                }
            } else if (check(TokKind::InputDecl) || check(TokKind::OutputDecl) ||
                       check(TokKind::PrintSizeDecl) || check(TokKind::LimitSizeDecl)) {
                auto dirs = parse_directive_head();
                for (auto& d : dirs) {
                    d.annotations = anns;
                    prog.directives.push_back(std::move(d));
                }
            } else if (check(TokKind::Pragma)) {
                auto pr = parse_pragma();
                pr.annotations = std::move(anns);
                prog.pragmas.push_back(std::move(pr));
            } else if (check(TokKind::Component)) {
                auto comp = parse_component_decl(std::move(anns));
                prog.components.push_back(std::move(comp));
            } else if (check(TokKind::Init)) {
                auto ci = parse_component_init();
                ci.annotations = std::move(anns);
                prog.inits.push_back(std::move(ci));
            } else {
                // Fact, Rule, Multi-head Rule, or Subsumptive Rule
                auto cl = parse_clause(std::move(anns));
                prog.clauses.push_back(std::move(cl));
            }
        }

        return prog;
    }

private:
    const Token& peek(std::size_t offset = 0) const {
        static const Token kEof{TokKind::Eof, "", {}};
        std::size_t idx = pos_ + offset;
        return idx < toks_.size() ? toks_[idx] : kEof;
    }

    bool at_eof() const noexcept { return peek().kind == TokKind::Eof; }
    bool check(TokKind k, std::size_t offset = 0) const noexcept { return peek(offset).kind == k; }

    const Token& bump() {
        const Token& t = peek();
        if (pos_ < toks_.size() && toks_[pos_].kind != TokKind::Eof) {
            ++pos_;
        }
        return t;
    }

    bool eat(TokKind k) {
        if (check(k)) {
            bump();
            return true;
        }
        return false;
    }

    const Token& expect(TokKind k, std::string_view context = {}) {
        if (!check(k)) {
            std::string msg = std::string("expected '") + token_kind_name(k) + "'";
            if (!context.empty()) {
                msg.push_back(' ');
                msg += context;
            }
            msg += ", got '" + (peek().text.empty() ? std::string(token_kind_name(peek().kind)) : peek().text) + "'";
            throw CompileError(peek().span, std::move(msg));
        }
        return bump();
    }

    // ---- Annotations (`@[...]`, `@![...]`, `///`, `//!`) ----

    std::vector<SouffleAnnotation> parse_outer_annotations() {
        std::vector<SouffleAnnotation> out;
        while (true) {
            if (check(TokKind::OuterDocComment)) {
                const Token& t = bump();
                SouffleAnnotation a;
                a.kind = SouffleAnnotation::Kind::DocComment;
                a.style = SouffleAnnotation::Style::Outer;
                a.key = "doc";
                a.raw_tokens = t.text;
                a.span = t.span;
                out.push_back(std::move(a));
            } else if (check(TokKind::At) && check(TokKind::LBracket, 1)) {
                out.push_back(parse_bracket_annotation(SouffleAnnotation::Style::Outer));
            } else {
                break;
            }
        }
        return out;
    }

    std::vector<SouffleAnnotation> parse_inner_annotations() {
        std::vector<SouffleAnnotation> out;
        while (true) {
            if (check(TokKind::InnerDocComment)) {
                const Token& t = bump();
                SouffleAnnotation a;
                a.kind = SouffleAnnotation::Kind::DocComment;
                a.style = SouffleAnnotation::Style::Inner;
                a.key = "doc";
                a.raw_tokens = t.text;
                a.span = t.span;
                out.push_back(std::move(a));
            } else if (check(TokKind::AtNot) && check(TokKind::LBracket, 1)) {
                out.push_back(parse_bracket_annotation(SouffleAnnotation::Style::Inner));
            } else {
                break;
            }
        }
        return out;
    }

    SouffleAnnotation parse_bracket_annotation(SouffleAnnotation::Style style) {
        SourceSpan start = peek().span;
        bump(); // '@' or '@!'
        expect(TokKind::LBracket, "to start annotation");
        if (!is_ident_like_for_annotation(peek().kind)) {
            throw CompileError(peek().span, "expected identifier at start of annotation");
        }
        SouffleAnnotation ann;
        ann.kind = SouffleAnnotation::Kind::Normal;
        ann.style = style;
        ann.key = bump().text;
        ann.raw_tokens = parse_annotation_input();
        const Token& rb = expect(TokKind::RBracket, "to close annotation");
        ann.span = merge_span(start, rb.span);
        return ann;
    }

    std::string parse_annotation_input() {
        std::ostringstream os;
        if (check(TokKind::RBracket)) {
            return "";
        }
        if (eat(TokKind::Equals)) {
            os << "=";
            // Read balanced token stream until matching outer ']'
            if (check(TokKind::LParen) || check(TokKind::LBrace) || check(TokKind::LBracket)) {
                os << " " << parse_delim_token_tree();
                // Allow additional tokens if not closing bracket? parser.yy has `= delim` OR `= token token_stream`
                while (!at_eof() && !check(TokKind::RBracket)) {
                    os << " " << parse_one_annotation_token();
                }
            } else {
                if (at_eof() || check(TokKind::RBracket)) {
                    throw CompileError(peek().span, "expected token after '=' in annotation");
                }
                while (!at_eof() && !check(TokKind::RBracket)) {
                    os << " " << parse_one_annotation_token();
                }
            }
            return os.str();
        }
        if (check(TokKind::LParen) || check(TokKind::LBrace) || check(TokKind::LBracket)) {
            return parse_delim_token_tree();
        }
        throw CompileError(peek().span, "unexpected token in annotation input");
    }

    std::string parse_one_annotation_token() {
        if (check(TokKind::LParen) || check(TokKind::LBrace) || check(TokKind::LBracket)) {
            return parse_delim_token_tree();
        }
        const Token& t = bump();
        if (t.kind == TokKind::String) {
            return "\"" + t.text + "\"";
        }
        return t.text;
    }

    std::string parse_delim_token_tree() {
        TokKind open_k = peek().kind;
        TokKind close_k = TokKind::RParen;
        if (open_k == TokKind::LParen) close_k = TokKind::RParen;
        else if (open_k == TokKind::LBrace) close_k = TokKind::RBrace;
        else if (open_k == TokKind::LBracket) close_k = TokKind::RBracket;
        else throw CompileError(peek().span, "expected opening delimiter in annotation");

        std::ostringstream os;
        os << bump().text;
        bool first = true;
        while (!at_eof() && !check(close_k)) {
            if (!first) os << ' ';
            first = false;
            os << parse_one_annotation_token();
        }
        os << expect(close_k, "to close delimited annotation group").text;
        return os.str();
    }

    static SourceSpan merge_span(const SourceSpan& a, const SourceSpan& b) {
        return SourceSpan{a.file, a.line, a.col, b.end_line, b.end_col};
    }

    // ---- Qualified Name ----

    QualifiedName parse_qualified_name() {
        const Token& first = expect(TokKind::Ident, "in qualified name");
        QualifiedName qn;
        qn.parts.push_back(first.text);
        qn.span = first.span;
        while (check(TokKind::Dot) && check(TokKind::Ident, 1)) {
            bump(); // '.'
            const Token& nxt = bump();
            qn.parts.push_back(nxt.text);
            qn.span = merge_span(qn.span, nxt.span);
        }
        return qn;
    }

    // ---- Type Declarations ----

    TypeDecl parse_type_decl() {
        TypeDecl td;
        SourceSpan start = peek().span;

        if (eat(TokKind::NumberType)) {
            const Token& id = expect(TokKind::Ident, "after .number_type");
            td.kind = TypeDeclKind::Subset;
            td.name = id.text;
            td.base_type = QualifiedName{{"number"}, id.span};
            td.is_deprecated = true;
            td.span = merge_span(start, id.span);
            return td;
        }
        if (eat(TokKind::SymbolType)) {
            const Token& id = expect(TokKind::Ident, "after .symbol_type");
            td.kind = TypeDeclKind::Subset;
            td.name = id.text;
            td.base_type = QualifiedName{{"symbol"}, id.span};
            td.is_deprecated = true;
            td.span = merge_span(start, id.span);
            return td;
        }

        expect(TokKind::Type);
        const Token& id = expect(TokKind::Ident, "after .type");
        td.name = id.text;

        if (eat(TokKind::Subtype)) {
            td.kind = TypeDeclKind::Subset;
            td.base_type = parse_qualified_name();
            td.span = merge_span(start, td.base_type.span);
            return td;
        }

        if (eat(TokKind::Equals)) {
            // Case 1: Record type `[...]`
            if (check(TokKind::LBracket)) {
                td.kind = TypeDeclKind::Record;
                bump(); // '['
                if (!check(TokKind::RBracket)) {
                    td.record_fields = parse_non_empty_attributes();
                }
                const Token& rb = expect(TokKind::RBracket, "to close record type");
                td.span = merge_span(start, rb.span);
                return td;
            }

            // Case 2: ADT with outer annotations on first branch, or `IDENT { ... }`
            bool is_adt = false;
            if (check(TokKind::OuterDocComment) || (check(TokKind::At) && check(TokKind::LBracket, 1))) {
                is_adt = true;
            } else if (check(TokKind::Ident) && check(TokKind::LBrace, 1)) {
                is_adt = true;
            }

            if (is_adt) {
                td.kind = TypeDeclKind::Adt;
                auto first_anns = parse_outer_annotations();
                auto first_br = parse_adt_branch();
                // Prepend outer annotations before branch's inner annotations
                first_anns.insert(first_anns.end(), first_br.annotations.begin(), first_br.annotations.end());
                first_br.annotations = std::move(first_anns);
                SourceSpan last_sp = first_br.span;
                td.adt_branches.push_back(std::move(first_br));

                while (eat(TokKind::Pipe)) {
                    auto br_anns = parse_outer_annotations();
                    auto br = parse_adt_branch();
                    br_anns.insert(br_anns.end(), br.annotations.begin(), br.annotations.end());
                    br.annotations = std::move(br_anns);
                    last_sp = br.span;
                    td.adt_branches.push_back(std::move(br));
                }
                td.span = merge_span(start, last_sp);
                return td;
            }

            // Case 3: Alias (`T = A`) or Union (`T = A | B | ...`)
            std::vector<QualifiedName> members;
            members.push_back(parse_qualified_name());
            while (eat(TokKind::Pipe)) {
                members.push_back(parse_qualified_name());
            }
            SourceSpan last_sp = members.back().span;
            if (members.size() == 1) {
                td.kind = TypeDeclKind::Alias;
                td.base_type = std::move(members[0]);
            } else {
                td.kind = TypeDeclKind::Union;
                td.union_types = std::move(members);
            }
            td.span = merge_span(start, last_sp);
            return td;
        }

        // Deprecated `.type T` (implicit subtype of symbol)
        td.kind = TypeDeclKind::Subset;
        td.base_type = QualifiedName{{"symbol"}, id.span};
        td.is_deprecated = true;
        td.span = merge_span(start, id.span);
        return td;
    }

    AdtBranchDecl parse_adt_branch() {
        const Token& name = expect(TokKind::Ident, "for ADT branch name");
        expect(TokKind::LBrace, "after ADT branch name");
        auto inner_anns = parse_inner_annotations();
        AdtBranchDecl br;
        br.name = name.text;
        br.annotations = std::move(inner_anns);
        if (!check(TokKind::RBrace)) {
            br.fields = parse_non_empty_attributes();
        }
        const Token& rb = expect(TokKind::RBrace, "to close ADT branch");
        br.span = merge_span(name.span, rb.span);
        return br;
    }

    // ---- Attributes ----

    std::vector<Attribute> parse_attributes_list() {
        expect(TokKind::LParen, "for attribute list");
        std::vector<Attribute> attrs;
        if (!check(TokKind::RParen)) {
            attrs = parse_non_empty_attributes();
        }
        expect(TokKind::RParen, "to close attribute list");
        return attrs;
    }

    std::vector<Attribute> parse_non_empty_attributes() {
        std::vector<Attribute> attrs;
        attrs.push_back(parse_attribute());
        while (eat(TokKind::Comma)) {
            attrs.push_back(parse_attribute());
        }
        return attrs;
    }

    Attribute parse_attribute() {
        auto anns = parse_outer_annotations();
        const Token& name = expect(TokKind::Ident, "for attribute name");
        expect(TokKind::Colon, "after attribute name");
        QualifiedName ty = parse_qualified_name();
        bool is_lat = false;
        SourceSpan end_sp = ty.span;
        if (check(TokKind::Lt) && check(TokKind::Gt, 1)) {
            bump(); // '<'
            const Token& gt = bump(); // '>'
            is_lat = true;
            end_sp = gt.span;
        }
        Attribute attr;
        attr.name = name.text;
        attr.type = std::move(ty);
        attr.is_lattice = is_lat;
        attr.annotations = std::move(anns);
        attr.span = merge_span(name.span, end_sp);
        return attr;
    }

    // ---- Lattice Declarations ----

    LatticeDecl parse_lattice_decl() {
        SourceSpan start = expect(TokKind::Lattice).span;
        const Token& name = expect(TokKind::Ident, "after .lattice");
        expect(TokKind::Lt, "after lattice name");
        expect(TokKind::Gt, "for lattice <>");
        expect(TokKind::LBrace, "for lattice body");

        LatticeDecl ld;
        ld.name = name.text;
        while (true) {
            const Token& op_tok = expect(TokKind::Ident, "for lattice operator");
            LatticeOp op;
            if (op_tok.text == "Bottom") op = LatticeOp::Bottom;
            else if (op_tok.text == "Top") op = LatticeOp::Top;
            else if (op_tok.text == "Lub") op = LatticeOp::Lub;
            else if (op_tok.text == "Glb") op = LatticeOp::Glb;
            else if (op_tok.text == "Leq") op = LatticeOp::Leq;
            else {
                throw CompileError(op_tok.span, "unrecognized lattice operator '" + op_tok.text + "'");
            }
            expect(TokKind::MapsTo, "after lattice operator");
            ExprPtr rhs = parse_arg();
            ld.operators.emplace_back(op, std::move(rhs));
            if (!eat(TokKind::Comma)) break;
        }
        const Token& rb = expect(TokKind::RBrace, "to close lattice declaration");
        ld.span = merge_span(start, rb.span);
        return ld;
    }

    // ---- Relation Declarations ----

    std::vector<RelationDecl> parse_relation_decl() {
        SourceSpan start = expect(TokKind::Decl).span;
        const Token& first_name = expect(TokKind::Ident, "after .decl");

        // Special case: `.decl delta = debug_delta(name) [tags]`
        if (eat(TokKind::Equals)) {
            expect(TokKind::DebugDelta, "after '=' in .decl");
            expect(TokKind::LParen, "after debug_delta");
            QualifiedName target = parse_qualified_name();
            const Token& rp = expect(TokKind::RParen, "after debug_delta target");

            RelationDecl r;
            r.name = first_name.text;
            r.debug_delta_of = std::move(target);
            parse_relation_tags(r);
            r.span = merge_span(start, rp.span);
            std::vector<RelationDecl> out;
            out.push_back(std::move(r));
            return out;
        }

        // Standard `.decl r1, r2, ...(attrs) [tags] [choice-domain ...]`
        std::vector<std::pair<std::string, SourceSpan>> names;
        names.emplace_back(first_name.text, first_name.span);
        while (eat(TokKind::Comma)) {
            const Token& n = expect(TokKind::Ident, "in relation name list");
            names.emplace_back(n.text, n.span);
        }

        auto attrs = parse_attributes_list();

        RelationDecl proto;
        proto.attributes = std::move(attrs);
        parse_relation_tags(proto);

        if (eat(TokKind::ChoiceDomain)) {
            proto.choice_domains = parse_choice_domain_list();
        }

        std::vector<RelationDecl> out;
        out.reserve(names.size());
        for (const auto& [nm, sp] : names) {
            RelationDecl r = proto;
            r.name = nm;
            r.span = merge_span(start, sp);
            out.push_back(std::move(r));
        }
        return out;
    }

    void parse_relation_tags(RelationDecl& r) {
        while (true) {
            switch (peek().kind) {
                case TokKind::OverridableQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::Overridable);
                    break;
                case TokKind::InlineQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::Inline);
                    break;
                case TokKind::NoInlineQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::NoInline);
                    break;
                case TokKind::MagicQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::Magic);
                    break;
                case TokKind::NoMagicQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::NoMagic);
                    break;
                case TokKind::OutputQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::Output);
                    break;
                case TokKind::InputQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::Input);
                    break;
                case TokKind::PrintSizeQual:
                    bump();
                    r.qualifiers.push_back(RelationQualifier::PrintSize);
                    break;
                case TokKind::BrieQual:
                    bump();
                    r.repr = RelationRepr::Brie;
                    break;
                case TokKind::BTreeQual:
                    bump();
                    r.repr = RelationRepr::BTree;
                    break;
                case TokKind::BTreeDeleteQual:
                    bump();
                    r.repr = RelationRepr::BTreeDelete;
                    break;
                case TokKind::EqRelQual:
                    bump();
                    r.repr = RelationRepr::EqRel;
                    break;
                default:
                    return;
            }
        }
    }

    std::vector<ChoiceDomain> parse_choice_domain_list() {
        std::vector<ChoiceDomain> out;
        while (true) {
            ChoiceDomain cd;
            SourceSpan sp = peek().span;
            if (eat(TokKind::LParen)) {
                cd.keys.push_back(expect(TokKind::Ident, "in choice-domain").text);
                while (eat(TokKind::Comma)) {
                    cd.keys.push_back(expect(TokKind::Ident, "in choice-domain").text);
                }
                const Token& rp = expect(TokKind::RParen, "to close choice-domain tuple");
                cd.span = merge_span(sp, rp.span);
            } else {
                const Token& k = expect(TokKind::Ident, "in choice-domain");
                cd.keys.push_back(k.text);
                cd.span = k.span;
            }
            out.push_back(std::move(cd));
            if (!eat(TokKind::Comma)) break;
        }
        return out;
    }

    // ---- Functor Declarations ----

    FunctorDecl parse_functor_decl() {
        SourceSpan start = expect(TokKind::Functor).span;
        const Token& name = expect(TokKind::Ident, "after .functor");
        expect(TokKind::LParen, "after functor name");

        FunctorDecl fd;
        fd.name = name.text;
        if (!check(TokKind::RParen)) {
            while (true) {
                auto anns = parse_outer_annotations();
                Attribute attr;
                attr.annotations = std::move(anns);
                if (check(TokKind::Ident) && check(TokKind::Colon, 1)) {
                    const Token& pname = bump();
                    bump(); // ':'
                    attr.name = pname.text;
                    attr.type = parse_qualified_name();
                    attr.span = merge_span(pname.span, attr.type.span);
                } else {
                    attr.type = parse_qualified_name();
                    attr.span = attr.type.span;
                }
                fd.params.push_back(std::move(attr));
                if (!eat(TokKind::Comma)) break;
            }
        }
        expect(TokKind::RParen, "to close functor parameter list");
        expect(TokKind::Colon, "before functor return type");
        fd.return_type = parse_qualified_name();
        SourceSpan end_sp = fd.return_type.span;
        if (check(TokKind::Stateful)) {
            end_sp = bump().span;
            fd.stateful = true;
        }
        fd.span = merge_span(start, end_sp);
        return fd;
    }

    // ---- Directives (.input / .output / .printsize / .limitsize) & .pragma ----

    std::vector<Directive> parse_directive_head() {
        const Token& kw = bump();
        DirectiveKind kind = DirectiveKind::Input;
        switch (kw.kind) {
            case TokKind::InputDecl: kind = DirectiveKind::Input; break;
            case TokKind::OutputDecl: kind = DirectiveKind::Output; break;
            case TokKind::PrintSizeDecl: kind = DirectiveKind::PrintSize; break;
            case TokKind::LimitSizeDecl: kind = DirectiveKind::LimitSize; break;
            default: break;
        }

        std::vector<Directive> dirs;
        while (true) {
            QualifiedName qn = parse_qualified_name();
            Directive d;
            d.kind = kind;
            d.span = merge_span(kw.span, qn.span);
            d.relation = std::move(qn);
            dirs.push_back(std::move(d));
            if (!eat(TokKind::Comma)) break;
        }

        if (eat(TokKind::LParen)) {
            std::vector<std::pair<std::string, std::string>> kvps;
            if (!check(TokKind::RParen)) {
                while (true) {
                    const Token& k = expect(TokKind::Ident, "for directive parameter key");
                    expect(TokKind::Equals, "after directive parameter key");
                    std::string val = parse_kvp_value();
                    kvps.emplace_back(k.text, std::move(val));
                    if (!eat(TokKind::Comma)) break;
                }
            }
            const Token& rp = expect(TokKind::RParen, "to close directive parameters");
            for (auto& d : dirs) {
                d.params = kvps;
                d.span = merge_span(kw.span, rp.span);
            }
        }
        return dirs;
    }

    std::string parse_kvp_value() {
        switch (peek().kind) {
            case TokKind::String:
            case TokKind::Ident:
            case TokKind::Number:
                return bump().text;
            case TokKind::TrueLit:
                bump();
                return "true";
            case TokKind::FalseLit:
                bump();
                return "false";
            default:
                throw CompileError(peek().span, "expected directive parameter value (string, identifier, number, or boolean)");
        }
    }

    Pragma parse_pragma() {
        SourceSpan start = expect(TokKind::Pragma).span;
        const Token& key = expect(TokKind::String, "after .pragma");
        Pragma pr;
        pr.key = key.text;
        SourceSpan end_sp = key.span;
        if (check(TokKind::String)) {
            const Token& val = bump();
            pr.value = val.text;
            end_sp = val.span;
        }
        pr.span = merge_span(start, end_sp);
        return pr;
    }

    // ---- Components & Instantiation ----

    ComponentTypeRef parse_component_type_ref() {
        const Token& name = expect(TokKind::Ident, "for component name");
        ComponentTypeRef ref;
        ref.name = name.text;
        ref.span = name.span;
        if (eat(TokKind::Lt)) {
            ref.type_params.push_back(parse_qualified_name());
            while (eat(TokKind::Comma)) {
                ref.type_params.push_back(parse_qualified_name());
            }
            const Token& gt = expect(TokKind::Gt, "to close component type parameters");
            ref.span = merge_span(ref.span, gt.span);
        }
        return ref;
    }

    ComponentDecl parse_component_decl(std::vector<SouffleAnnotation> outer_anns) {
        SourceSpan start = expect(TokKind::Component).span;
        ComponentDecl comp;
        comp.annotations = std::move(outer_anns);
        comp.head = parse_component_type_ref();

        while (check(TokKind::Colon) || check(TokKind::Comma)) {
            bump();
            comp.base_components.push_back(parse_component_type_ref());
        }

        expect(TokKind::LBrace, "to open component body");
        auto inner_anns = parse_inner_annotations();
        comp.annotations.insert(comp.annotations.end(), inner_anns.begin(), inner_anns.end());

        while (!at_eof() && !check(TokKind::RBrace)) {
            if (check(TokKind::Enter) || check(TokKind::Leave)) {
                bump();
                continue;
            }
            auto item_anns = parse_outer_annotations();
            if (check(TokKind::RBrace) || at_eof() || check(TokKind::Enter) || check(TokKind::Leave)) {
                if (check(TokKind::Enter) || check(TokKind::Leave)) bump();
                continue;
            }

            if (check(TokKind::Type) || check(TokKind::NumberType) || check(TokKind::SymbolType)) {
                auto td = parse_type_decl();
                td.annotations = std::move(item_anns);
                comp.types.push_back(std::move(td));
            } else if (check(TokKind::Lattice)) {
                auto ld = parse_lattice_decl();
                ld.annotations = std::move(item_anns);
                comp.lattices.push_back(std::move(ld));
            } else if (check(TokKind::Decl)) {
                auto rels = parse_relation_decl();
                for (auto& r : rels) {
                    r.annotations = item_anns;
                    comp.relations.push_back(std::move(r));
                }
            } else if (check(TokKind::InputDecl) || check(TokKind::OutputDecl) ||
                       check(TokKind::PrintSizeDecl) || check(TokKind::LimitSizeDecl)) {
                auto dirs = parse_directive_head();
                for (auto& d : dirs) {
                    d.annotations = item_anns;
                    comp.directives.push_back(std::move(d));
                }
            } else if (eat(TokKind::Override)) {
                const Token& ov = expect(TokKind::Ident, "after .override");
                comp.overrides.push_back(ov.text);
            } else if (check(TokKind::Init)) {
                auto ci = parse_component_init();
                ci.annotations = std::move(item_anns);
                comp.inits.push_back(std::move(ci));
            } else if (check(TokKind::Component)) {
                auto nested = parse_component_decl(std::move(item_anns));
                comp.nested_components.push_back(std::move(nested));
            } else {
                auto cl = parse_clause(std::move(item_anns));
                comp.clauses.push_back(std::move(cl));
            }
        }

        const Token& rb = expect(TokKind::RBrace, "to close component body");
        comp.span = merge_span(start, rb.span);
        return comp;
    }

    ComponentInit parse_component_init() {
        SourceSpan start = expect(TokKind::Init).span;
        const Token& inst = expect(TokKind::Ident, "after .init");
        expect(TokKind::Equals, "after component instance name");
        ComponentTypeRef ref = parse_component_type_ref();
        ComponentInit ci;
        ci.instance_name = inst.text;
        ci.span = merge_span(start, ref.span);
        ci.component_type = std::move(ref);
        return ci;
    }

    // ---- Clauses (Facts, Rules, Multi-Head Rules, Subsumptive Rules) ----

    Clause parse_clause(std::vector<SouffleAnnotation> first_anns) {
        Atom first_head = parse_atom();
        first_head.annotations = std::move(first_anns);
        SourceSpan start = first_head.span;

        // Fact: `atom.`
        if (check(TokKind::Dot)) {
            const Token& dot = bump();
            Clause cl;
            cl.annotations = first_head.annotations;
            cl.heads.push_back(std::move(first_head));
            cl.span = merge_span(start, dot.span);
            return cl;
        }

        // Subsumptive rule: `less <= greater :- body. [.plan ...]`
        if (eat(TokKind::Le)) {
            Atom greater = parse_atom();
            expect(TokKind::If, "in subsumptive rule");
            auto inner_anns = parse_inner_annotations();
            auto body = parse_body();
            const Token& dot = expect(TokKind::Dot, "at end of subsumptive rule");

            Clause cl;
            cl.is_subsumptive = true;
            cl.annotations = first_head.annotations;
            cl.annotations.insert(cl.annotations.end(), inner_anns.begin(), inner_anns.end());
            cl.heads.push_back(clone_atom(first_head));
            cl.subsumed_head = std::move(first_head);
            cl.subsuming_head = std::move(greater);
            cl.body = std::move(body);
            SourceSpan end_sp = dot.span;
            if (check(TokKind::Plan)) {
                cl.plan = parse_query_plan();
                end_sp = cl.plan->span;
            }
            cl.span = merge_span(start, end_sp);
            return cl;
        }

        // Standard or multi-head rule: `h1, h2, ... :- body. [.plan ...]`
        Clause cl;
        cl.annotations = first_head.annotations;
        cl.heads.push_back(std::move(first_head));
        while (eat(TokKind::Comma)) {
            auto h_anns = parse_outer_annotations();
            Atom h = parse_atom();
            h.annotations = std::move(h_anns);
            cl.heads.push_back(std::move(h));
        }

        expect(TokKind::If, "after rule head(s)");
        auto inner_anns = parse_inner_annotations();
        cl.annotations.insert(cl.annotations.end(), inner_anns.begin(), inner_anns.end());
        cl.body = parse_body();
        const Token& dot = expect(TokKind::Dot, "at end of rule");
        SourceSpan end_sp = dot.span;
        if (check(TokKind::Plan)) {
            cl.plan = parse_query_plan();
            end_sp = cl.plan->span;
        }
        cl.span = merge_span(start, end_sp);
        return cl;
    }

    ExecutionPlan parse_query_plan() {
        SourceSpan start = expect(TokKind::Plan).span;
        ExecutionPlan ep;
        SourceSpan end_sp = start;
        while (true) {
            const Token& ver_tok = expect(TokKind::Number, "for .plan version number");
            int32_t ver = static_cast<int32_t>(parse_int_literal(ver_tok.text, ver_tok.span));
            expect(TokKind::Colon, "after .plan version number");
            expect(TokKind::LParen, "for .plan order list");
            std::vector<uint32_t> order;
            if (!check(TokKind::RParen)) {
                while (true) {
                    const Token& idx_tok = expect(TokKind::Number, "in .plan order");
                    order.push_back(static_cast<uint32_t>(parse_int_literal(idx_tok.text, idx_tok.span)));
                    if (!eat(TokKind::Comma)) break;
                }
            }
            end_sp = expect(TokKind::RParen, "to close .plan order").span;
            ep.orders.emplace_back(ver, std::move(order));
            if (!eat(TokKind::Comma)) break;
        }
        ep.span = merge_span(start, end_sp);
        return ep;
    }

    // ---- Rule Body: Disjunction (`;`), Conjunction (`,`), Terms (`!`, `(..)`, Atom, Constraint) ----

    std::vector<BodyLiteral> parse_body() {
        return parse_disjunction_as_list();
    }

    std::vector<BodyLiteral> parse_disjunction_as_list() {
        std::vector<std::vector<BodyLiteral>> branches;
        SourceSpan start = peek().span;
        branches.push_back(parse_conjunction());
        while (eat(TokKind::Semicolon)) {
            branches.push_back(parse_conjunction());
        }
        if (branches.size() == 1) {
            return std::move(branches[0]);
        }
        SourceSpan end_sp = branches.back().empty() ? start : branches.back().back().span;
        DisjunctionLit disj;
        disj.branches = std::move(branches);
        disj.span = merge_span(start, end_sp);
        std::vector<BodyLiteral> out;
        out.push_back(BodyLiteral{std::move(disj), disj.span});
        return out;
    }

    std::vector<BodyLiteral> parse_conjunction() {
        std::vector<BodyLiteral> lits;
        lits.push_back(parse_term());
        while (eat(TokKind::Comma)) {
            lits.push_back(parse_term());
        }
        return lits;
    }

    BodyLiteral parse_term() {
        SourceSpan start = peek().span;

        // Negation: `! term`
        if (eat(TokKind::Exclamation)) {
            BodyLiteral inner = parse_term();
            SourceSpan sp = merge_span(start, inner.span);
            return BodyLiteral{NegationLit{std::make_unique<BodyLiteral>(std::move(inner)), sp}, sp};
        }

        // Boolean constraints: `true` / `false`
        if (eat(TokKind::TrueLit)) {
            return BodyLiteral{BooleanConstraint{true, start}, start};
        }
        if (eat(TokKind::FalseLit)) {
            return BodyLiteral{BooleanConstraint{false, start}, start};
        }

        // Prefix binary constraints: `match(a, b)`, `contains(a, b)`
        if (check(TokKind::TMatch) || check(TokKind::TContains)) {
            BinaryConstraintOp op =
                    (bump().kind == TokKind::TMatch) ? BinaryConstraintOp::Match : BinaryConstraintOp::Contains;
            expect(TokKind::LParen, "after match/contains");
            ExprPtr a0 = parse_arg();
            expect(TokKind::Comma, "in match/contains");
            ExprPtr a1 = parse_arg();
            const Token& rp = expect(TokKind::RParen, "to close match/contains");
            SourceSpan sp = merge_span(start, rp.span);
            return BodyLiteral{BinaryConstraint{op, std::move(a0), std::move(a1), sp}, sp};
        }

        // Parenthesized disjunction `( disjunction )` vs parenthesized arithmetic constraint `(x + 1) = y`
        if (check(TokKind::LParen)) {
            const std::size_t saved = pos_;
            bool is_expr_constraint = false;
            ExprPtr lhs_try;
            try {
                lhs_try = parse_arg();
                if (is_comparison_tok(peek().kind)) {
                    is_expr_constraint = true;
                }
            } catch (const CompileError&) {
                is_expr_constraint = false;
            }

            if (is_expr_constraint) {
                BinaryConstraintOp op = tok_to_comparison_op(bump().kind);
                ExprPtr rhs = parse_arg();
                SourceSpan sp = merge_span(start, rhs->span);
                return BodyLiteral{BinaryConstraint{op, std::move(lhs_try), std::move(rhs), sp}, sp};
            }

            // Backtrack and parse `( disjunction )`
            pos_ = saved;
            expect(TokKind::LParen);
            auto inner_branches_list = parse_disjunction_as_list();
            const Token& rp = expect(TokKind::RParen, "to close grouped body");
            SourceSpan sp = merge_span(start, rp.span);
            if (inner_branches_list.size() == 1) {
                inner_branches_list[0].span = sp;
                return std::move(inner_branches_list[0]);
            }
            DisjunctionLit wrap;
            wrap.branches.push_back(std::move(inner_branches_list));
            wrap.span = sp;
            return BodyLiteral{std::move(wrap), sp};
        }

        // Check for Atom: `qualified_name ( arg_list )`
        // Note: if `IDENT (` is a math builtin followed by a comparison operator (e.g. `sin(x) = y`),
        // prefer parsing it as an expression constraint!
        if (looks_like_atom_start()) {
            if (check(TokKind::Ident) && check(TokKind::LParen, 1) && is_math_builtin_name(peek().text)) {
                const std::size_t saved = pos_;
                bool is_expr_constraint = false;
                ExprPtr lhs_try;
                try {
                    lhs_try = parse_arg();
                    if (is_comparison_tok(peek().kind)) {
                        is_expr_constraint = true;
                    }
                } catch (const CompileError&) {
                    is_expr_constraint = false;
                }
                if (is_expr_constraint) {
                    BinaryConstraintOp op = tok_to_comparison_op(bump().kind);
                    ExprPtr rhs = parse_arg();
                    SourceSpan sp = merge_span(start, rhs->span);
                    return BodyLiteral{BinaryConstraint{op, std::move(lhs_try), std::move(rhs), sp}, sp};
                }
                pos_ = saved;
            }
            Atom a = parse_atom();
            SourceSpan sp = a.span;
            return BodyLiteral{std::move(a), sp};
        }

        // Otherwise must be binary infix constraint: `arg <op> arg`
        ExprPtr lhs = parse_arg();
        if (!is_comparison_tok(peek().kind)) {
            throw CompileError(peek().span,
                    "expected comparison operator (=, !=, <, <=, >, >=) after expression in rule body, got '" +
                            (peek().text.empty() ? std::string(token_kind_name(peek().kind)) : peek().text) + "'");
        }
        BinaryConstraintOp op = tok_to_comparison_op(bump().kind);
        ExprPtr rhs = parse_arg();
        SourceSpan sp = merge_span(lhs->span, rhs->span);
        return BodyLiteral{BinaryConstraint{op, std::move(lhs), std::move(rhs), sp}, sp};
    }

    bool looks_like_atom_start() const noexcept {
        if (!check(TokKind::Ident)) return false;
        std::size_t k = 1;
        while (check(TokKind::Dot, k) && check(TokKind::Ident, k + 1)) {
            k += 2;
        }
        return check(TokKind::LParen, k);
    }

    Atom parse_atom() {
        QualifiedName rel = parse_qualified_name();
        expect(TokKind::LParen, "after relation name");
        auto args = parse_arg_list();
        const Token& rp = expect(TokKind::RParen, "to close atom arguments");
        Atom a;
        a.span = merge_span(rel.span, rp.span);
        a.rel = std::move(rel);
        a.args = std::move(args);
        return a;
    }

    // ---- Argument Lists & Expressions (Pratt Parser) ----

    std::vector<ExprPtr> parse_arg_list() {
        std::vector<ExprPtr> args;
        if (check(TokKind::RParen) || check(TokKind::RBracket)) {
            return args;
        }
        args.push_back(parse_arg());
        while (eat(TokKind::Comma)) {
            args.push_back(parse_arg());
        }
        return args;
    }

    ExprPtr parse_arg(int min_bp = 0) {
        ExprPtr lhs = parse_prefix_arg();

        while (true) {
            auto info = infix_info(peek().kind);
            if (!info || info->lbp < min_bp) {
                break;
            }
            bump();
            ExprPtr rhs = parse_arg(info->rbp);
            SourceSpan sp = merge_span(lhs->span, rhs->span);
            auto bin = std::make_unique<Expr>();
            bin->span = sp;
            bin->node = BinaryExpr{info->op, std::move(lhs), std::move(rhs)};
            lhs = std::move(bin);
        }

        return lhs;
    }

    // Checks if `min(...)` / `max(...)` has a top-level comma inside `(...)`, which makes it a
    // functor call `min(a, b, ...)` rather than an aggregator `min (expr) : { body }`.
    bool parens_have_top_level_comma(std::size_t lparen_offset) const noexcept {
        if (!check(TokKind::LParen, lparen_offset)) return false;
        int depth = 0;
        for (std::size_t k = lparen_offset; pos_ + k < toks_.size(); ++k) {
            TokKind tk = peek(k).kind;
            if (tk == TokKind::LParen || tk == TokKind::LBracket || tk == TokKind::LBrace) {
                ++depth;
            } else if (tk == TokKind::RParen || tk == TokKind::RBracket || tk == TokKind::RBrace) {
                --depth;
                if (depth == 0) return false;
            } else if (tk == TokKind::Comma && depth == 1) {
                return true;
            }
        }
        return false;
    }

    std::vector<BodyLiteral> parse_aggregate_body() {
        if (eat(TokKind::LBrace)) {
            auto b = parse_body();
            expect(TokKind::RBrace, "to close aggregate body");
            return b;
        }
        Atom a = parse_atom();
        SourceSpan sp = a.span;
        std::vector<BodyLiteral> out;
        out.push_back(BodyLiteral{std::move(a), sp});
        return out;
    }

    ExprPtr parse_prefix_arg() {
        const Token& tok = peek();
        SourceSpan start = tok.span;

        // Unary prefix operators: `-`, `bnot`, `lnot`
        if (eat(TokKind::Minus)) {
            ExprPtr operand = parse_arg(PREC_UNARY);
            // Fold unary minus directly into positive numeric constants (exact Souffle parser.yy behavior!)
            if (auto* il = std::get_if<IntLitExpr>(&operand->node)) {
                if (il->raw.empty() || il->raw[0] != '-') {
                    il->raw = "-" + il->raw;
                    il->value = parse_int_literal(il->raw, operand->span);
                    operand->span = merge_span(start, operand->span);
                    return operand;
                }
            } else if (auto* fl = std::get_if<FloatLitExpr>(&operand->node)) {
                if (fl->raw.empty() || fl->raw[0] != '-') {
                    fl->raw = "-" + fl->raw;
                    fl->value = -fl->value;
                    operand->span = merge_span(start, operand->span);
                    return operand;
                }
            }
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, operand->span);
            e->node = UnaryExpr{UnaryOp::Neg, std::move(operand)};
            return e;
        }
        if (eat(TokKind::BwNot)) {
            ExprPtr operand = parse_arg(PREC_UNARY);
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, operand->span);
            e->node = UnaryExpr{UnaryOp::BNot, std::move(operand)};
            return e;
        }
        if (eat(TokKind::LNot)) {
            ExprPtr operand = parse_arg(PREC_UNARY);
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, operand->span);
            e->node = UnaryExpr{UnaryOp::LNot, std::move(operand)};
            return e;
        }

        // Literals
        if (check(TokKind::String)) {
            const Token& t = bump();
            auto e = std::make_unique<Expr>();
            e->span = t.span;
            e->node = StringLitExpr{t.text};
            return e;
        }
        if (check(TokKind::Float)) {
            const Token& t = bump();
            auto e = std::make_unique<Expr>();
            e->span = t.span;
            e->node = FloatLitExpr{t.text, parse_float_literal(t.text, t.span)};
            return e;
        }
        if (check(TokKind::Unsigned)) {
            const Token& t = bump();
            std::string raw = t.text;
            if (!raw.empty() && (raw.back() == 'u' || raw.back() == 'U')) raw.pop_back();
            auto e = std::make_unique<Expr>();
            e->span = t.span;
            e->node = UintLitExpr{raw, parse_uint_literal(t.text, t.span)};
            return e;
        }
        if (check(TokKind::Number)) {
            const Token& t = bump();
            auto e = std::make_unique<Expr>();
            e->span = t.span;
            e->node = IntLitExpr{t.text, parse_int_literal(t.text, t.span)};
            return e;
        }
        if (eat(TokKind::Nil)) {
            auto e = std::make_unique<Expr>();
            e->span = start;
            e->node = NilExpr{};
            return e;
        }
        if (eat(TokKind::Underscore)) {
            auto e = std::make_unique<Expr>();
            e->span = start;
            e->node = WildcardExpr{};
            return e;
        }

        // `autoinc()` / `recursive_iteration_cnt()`
        if (eat(TokKind::Autoinc)) {
            expect(TokKind::LParen, "after autoinc");
            const Token& rp = expect(TokKind::RParen, "after autoinc(");
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, rp.span);
            e->node = CounterExpr{};
            return e;
        }
        if (eat(TokKind::Iteration)) {
            expect(TokKind::LParen, "after recursive_iteration_cnt");
            const Token& rp = expect(TokKind::RParen, "after recursive_iteration_cnt(");
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, rp.span);
            e->node = IterationCounterExpr{};
            return e;
        }

        // `$Branch(args...)` or deprecated `$` counter
        if (eat(TokKind::Dollar)) {
            if (check(TokKind::Ident)) {
                QualifiedName branch = parse_qualified_name();
                expect(TokKind::LParen, "after ADT branch constructor $" + branch.str());
                auto args = parse_arg_list();
                const Token& rp = expect(TokKind::RParen, "to close ADT branch constructor");
                auto e = std::make_unique<Expr>();
                e->span = merge_span(start, rp.span);
                e->node = BranchInitExpr{std::move(branch), std::move(args)};
                return e;
            }
            auto e = std::make_unique<Expr>();
            e->span = start;
            e->node = CounterExpr{};
            return e;
        }

        // Record init: `[arg_list]`
        if (eat(TokKind::LBracket)) {
            auto fields = parse_arg_list();
            const Token& rb = expect(TokKind::RBracket, "to close record literal");
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, rb.span);
            e->node = RecordInitExpr{std::move(fields)};
            return e;
        }

        // Parenthesized expression: `( arg )`
        if (eat(TokKind::LParen)) {
            ExprPtr inner = parse_arg();
            const Token& rp = expect(TokKind::RParen, "to close parenthesized expression");
            inner->span = merge_span(start, rp.span);
            return inner;
        }

        // Type cast: `as(arg, qualified_name)`
        if (eat(TokKind::As)) {
            expect(TokKind::LParen, "after 'as'");
            ExprPtr inner = parse_arg();
            expect(TokKind::Comma, "in 'as(expr, Type)'");
            QualifiedName ty = parse_qualified_name();
            const Token& rp = expect(TokKind::RParen, "to close 'as(...)'");
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, rp.span);
            e->node = TypeCastExpr{std::move(inner), std::move(ty)};
            return e;
        }

        // User-defined functor `@name(args...)` OR user-defined aggregator `@@name [expr] : init, agg_body`
        if (eat(TokKind::At)) {
            if (eat(TokKind::At)) {
                const Token& name = expect(TokKind::Ident, "after '@@'");
                ExprPtr target;
                if (!check(TokKind::Colon)) {
                    target = parse_arg();
                }
                expect(TokKind::Colon, "in user-defined aggregator '@@" + name.text + "'");
                ExprPtr init_e = parse_arg();
                expect(TokKind::Comma, "before body of user-defined aggregator '@@" + name.text + "'");
                auto body = parse_aggregate_body();
                SourceSpan end_sp = body.empty() ? init_e->span : body.back().span;
                auto e = std::make_unique<Expr>();
                e->span = merge_span(start, end_sp);
                e->node = UserAggregateExpr{name.text, std::move(init_e), std::move(target), std::move(body)};
                return e;
            }
            const Token& name = expect(TokKind::Ident, "after '@'");
            expect(TokKind::LParen, "after user functor '@" + name.text + "'");
            auto args = parse_arg_list();
            const Token& rp = expect(TokKind::RParen, "to close user functor arguments");
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, rp.span);
            e->node = UserFunctorExpr{name.text, std::move(args)};
            return e;
        }

        // Built-in functors (`cat`, `ord`, `range`, `strlen`, `substr`, `to_*`)
        if (is_builtin_functor_tok(tok.kind)) {
            const Token& fn_tok = bump();
            expect(TokKind::LParen, "after built-in functor");
            auto args = parse_arg_list();
            const Token& rp = expect(TokKind::RParen, "to close built-in functor arguments");
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, rp.span);
            e->node = IntrinsicFunctorExpr{fn_tok.text, std::move(args)};
            return e;
        }

        // Aggregators (`count`, `min`, `max`, `sum`, `mean`) OR multi-arg `min(a, b, ...)` / `max(a, b, ...)`
        if (is_agg_tok(tok.kind)) {
            const Token& agg_tok = bump();
            AggOp op = tok_to_agg_op(agg_tok.kind);

            // Disambiguate `min(a, b, ...)` / `max(a, b, ...)` functor vs `min (a) : { body }` aggregate
            if ((op == AggOp::Min || op == AggOp::Max) && check(TokKind::LParen) &&
                parens_have_top_level_comma(0)) {
                expect(TokKind::LParen);
                auto args = parse_arg_list();
                const Token& rp = expect(TokKind::RParen, "to close min/max functor");
                auto e = std::make_unique<Expr>();
                e->span = merge_span(start, rp.span);
                e->node = IntrinsicFunctorExpr{agg_tok.text, std::move(args)};
                return e;
            }

            ExprPtr target;
            if (!check(TokKind::Colon)) {
                if (op == AggOp::Count) {
                    throw CompileError(peek().span, "'count' aggregate does not take a target expression before ':'");
                }
                target = parse_arg();
            } else if (op != AggOp::Count) {
                throw CompileError(peek().span,
                        "aggregate '" + agg_tok.text + "' requires a target expression before ':'");
            }
            expect(TokKind::Colon, "in aggregate expression");
            auto body = parse_aggregate_body();
            SourceSpan end_sp = body.empty() ? start : body.back().span;
            auto e = std::make_unique<Expr>();
            e->span = merge_span(start, end_sp);
            e->node = AggregateExpr{op, std::move(target), std::move(body)};
            return e;
        }

        // Variable or math intrinsic functor call (e.g., `sin(x)`)
        if (check(TokKind::Ident)) {
            const Token& id = bump();
            if (check(TokKind::LParen) && is_math_builtin_name(id.text)) {
                bump(); // '('
                auto args = parse_arg_list();
                const Token& rp = expect(TokKind::RParen, "to close math functor arguments");
                auto e = std::make_unique<Expr>();
                e->span = merge_span(start, rp.span);
                e->node = IntrinsicFunctorExpr{id.text, std::move(args)};
                return e;
            }
            auto e = std::make_unique<Expr>();
            e->span = id.span;
            e->node = VarExpr{id.text};
            return e;
        }

        throw CompileError(start,
                "unexpected token in expression: '" +
                        (tok.text.empty() ? std::string(token_kind_name(tok.kind)) : tok.text) + "'");
    }

    std::vector<Token> toks_;
    std::string source_file_;
    std::size_t pos_ = 0;
};

} // namespace

SouffleProgram parse_souffle(
        const std::string& source, const std::string& filename, const ParseOptions& opts) {
    std::string text = source;
    if (opts.run_preprocessor) {
        PreprocOptions popts;
        popts.include_dirs = opts.include_dirs;
        popts.defines = opts.defines;
        popts.emit_line_directives = true;
        text = preprocess_souffle(source, filename, popts);
    }
    LexerOptions lopts;
    lopts.include_dirs = opts.include_dirs;
    auto tokens = lex_souffle(text, filename, lopts);
    Parser parser(std::move(tokens), filename);
    return parser.parse_program();
}

SouffleProgram parse_souffle_file(const std::string& filepath, const ParseOptions& opts) {
    std::ifstream ifs(filepath, std::ios::in | std::ios::binary);
    if (!ifs.is_open()) {
        throw CompileError(SourceSpan{filepath, 1, 1, 1, 1}, "cannot open Souffle source file: " + filepath);
    }
    std::ostringstream buf;
    buf << ifs.rdbuf();
    return parse_souffle(buf.str(), filepath, opts);
}

} // namespace lattix::compiler::souffle
