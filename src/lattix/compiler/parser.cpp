#include "parser.hpp"
#include "cpp_expr_scan.hpp"

#include <filesystem>
#include <fstream>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace lattix::compiler {

namespace {

namespace fs = std::filesystem;

std::string read_text_file(const fs::path& p, const SourceSpan& span) {
    std::ifstream ifs(p);
    if (!ifs) {
        throw CompileError(span, "cannot open included file `" + p.string() + "`");
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    return ss.str();
}

fs::path resolve_include_path(
    const std::string& inc,
    const std::string& current_file,
    const std::vector<std::string>& include_dirs,
    const SourceSpan& span) {
    fs::path inc_path(inc);
    if (inc_path.is_absolute() && fs::exists(inc_path)) {
        return fs::weakly_canonical(inc_path);
    }
    if (!current_file.empty() && current_file != "<input>") {
        fs::path cur_dir = fs::path(current_file).parent_path();
        if (!cur_dir.empty()) {
            fs::path cand = cur_dir / inc_path;
            if (fs::exists(cand)) {
                return fs::weakly_canonical(cand);
            }
        }
    }
    for (const auto& dir : include_dirs) {
        fs::path cand = fs::path(dir) / inc_path;
        if (fs::exists(cand)) {
            return fs::weakly_canonical(cand);
        }
    }
    if (fs::exists(inc_path)) {
        return fs::weakly_canonical(inc_path);
    }
    throw CompileError(span, "could not find included file `" + inc + "`");
}

// Check if toks[lt_idx] (`<`) starts a balanced C++ template argument list `<...>`.
// Returns the index of the closing `>` (or `>>`) token, or std::nullopt if `<` is a comparison op.
std::optional<std::size_t> try_match_template_angle(
    const std::vector<Token>& toks, std::size_t lt_idx, std::size_t end) {
    if (lt_idx >= end || !toks[lt_idx].is(TokenKind::LAngle)) {
        return std::nullopt;
    }
    if (lt_idx == 0) return std::nullopt;
    TokenKind prev = toks[lt_idx - 1].kind;
    if (prev != TokenKind::Ident && prev != TokenKind::RAngle && prev != TokenKind::Shr) {
        return std::nullopt;
    }
    int angle = 0;
    int paren = 0;
    int brack = 0;
    for (std::size_t i = lt_idx; i < end; ++i) {
        TokenKind k = toks[i].kind;
        if (k == TokenKind::LParen) ++paren;
        else if (k == TokenKind::RParen) {
            if (paren == 0) return std::nullopt;
            --paren;
        } else if (k == TokenKind::LBracket) ++brack;
        else if (k == TokenKind::RBracket) {
            if (brack == 0) return std::nullopt;
            --brack;
        } else if (paren == 0 && brack == 0) {
            if (k == TokenKind::LAngle) {
                ++angle;
            } else if (k == TokenKind::RAngle) {
                --angle;
                if (angle == 0) {
                    if (i + 1 == end) {
                        return i;
                    }
                    TokenKind nxt = toks[i + 1].kind;
                    if (nxt == TokenKind::LParen || nxt == TokenKind::LBrace ||
                        nxt == TokenKind::ColonColon || nxt == TokenKind::Comma ||
                        nxt == TokenKind::RParen || nxt == TokenKind::Semi ||
                        nxt == TokenKind::Star || nxt == TokenKind::Amp) {
                        return i;
                    }
                    return std::nullopt;
                }
            } else if (k == TokenKind::Shr) {
                angle -= 2;
                if (angle == 0) {
                    if (i + 1 == end) {
                        return i;
                    }
                    TokenKind nxt = toks[i + 1].kind;
                    if (nxt == TokenKind::LParen || nxt == TokenKind::LBrace ||
                        nxt == TokenKind::ColonColon || nxt == TokenKind::Comma ||
                        nxt == TokenKind::RParen || nxt == TokenKind::Semi ||
                        nxt == TokenKind::Star || nxt == TokenKind::Amp) {
                        return i;
                    }
                    return std::nullopt;
                }
                if (angle < 0) return std::nullopt;
            } else if (k == TokenKind::Semi || k == TokenKind::LBrace || k == TokenKind::RBrace ||
                       k == TokenKind::AndAnd || k == TokenKind::OrOr ||
                       k == TokenKind::EqEq || k == TokenKind::BangEq ||
                       k == TokenKind::Le || k == TokenKind::Ge ||
                       k == TokenKind::Question || k == TokenKind::Eq ||
                       k == TokenKind::Pipe) {
                return std::nullopt;
            }
        }
    }
    return std::nullopt;
}

// Parse a comma-separated list of balanced items inside [begin, end).
std::vector<std::pair<std::size_t, std::size_t>> split_balanced_commas(
    const std::vector<Token>& toks, std::size_t begin, std::size_t end) {
    std::vector<std::pair<std::size_t, std::size_t>> res;
    std::size_t cur = begin;
    int paren = 0, brack = 0, brace = 0;
    for (std::size_t i = begin; i < end; ++i) {
        switch (toks[i].kind) {
            case TokenKind::LParen: ++paren; break;
            case TokenKind::RParen: if (paren > 0) --paren; break;
            case TokenKind::LBracket: ++brack; break;
            case TokenKind::RBracket: if (brack > 0) --brack; break;
            case TokenKind::LBrace: ++brace; break;
            case TokenKind::RBrace: if (brace > 0) --brace; break;
            case TokenKind::LAngle:
                if (paren == 0 && brack == 0 && brace == 0) {
                    if (auto close_ang = try_match_template_angle(toks, i, end)) {
                        i = *close_ang;
                    }
                }
                break;
            case TokenKind::Comma:
                if (paren == 0 && brack == 0 && brace == 0) {
                    res.emplace_back(cur, i);
                    cur = i + 1;
                }
                break;
            default:
                break;
        }
    }
    if (cur < end) {
        res.emplace_back(cur, end);
    }
    return res;
}

class Parser {
public:
    Parser(
        std::vector<Token> tokens,
        std::string filename,
        std::vector<std::string> include_dirs,
        std::set<std::string> include_stack)
        : toks_(std::move(tokens)),
          file_(std::move(filename)),
          include_dirs_(std::move(include_dirs)),
          include_stack_(std::move(include_stack)) {}

    ProgramAst parse_program() {
        ProgramAst prog;
        prog.source_file = file_;
        bool seen_decl = false;

        while (!at_eof()) {
            if (cur().is(TokenKind::Verbatim)) {
                VerbatimBlock vb{cur().text, cur().span};
                advance();
                if (!seen_decl) {
                    prog.top_verbatim.push_back(std::move(vb));
                } else {
                    prog.bottom_verbatim.push_back(std::move(vb));
                }
                continue;
            }

            if (cur().is(TokenKind::HashBangLBracket)) {
                prog.inner_attrs.push_back(parse_attribute(true));
                continue;
            }

            std::vector<Attribute> outer_attrs;
            while (cur().is(TokenKind::HashLBracket)) {
                outer_attrs.push_back(parse_attribute(false));
            }

            if (at_eof()) {
                if (!outer_attrs.empty()) {
                    throw CompileError(outer_attrs[0].span, "dangling outer attribute at end of file");
                }
                break;
            }

            // Optional `pub` prefix (Rust Ascent compatibility)
            if (cur().is_kw("pub") && peek(1).is_kw("struct")) {
                advance();
            }

            if (cur().is_kw("struct")) {
                seen_decl = true;
                if (prog.struct_decl.has_value()) {
                    throw CompileError(cur().span, "duplicate `struct` declaration in Lattix program");
                }
                prog.struct_decl = parse_struct_decl();
            } else if (cur().is_kw("relation") || cur().is_kw("lattice")) {
                seen_decl = true;
                RelationDecl rel = parse_relation_decl();
                rel.attrs = std::move(outer_attrs);
                prog.relations.push_back(std::move(rel));
            } else if (cur().is_kw("query")) {
                seen_decl = true;
                if (!outer_attrs.empty()) {
                    throw CompileError(outer_attrs[0].span, "unexpected attribute on `query`");
                }
                prog.queries.push_back(parse_query_decl());
            } else if (cur().is_kw("macro")) {
                seen_decl = true;
                if (!outer_attrs.empty()) {
                    throw CompileError(outer_attrs[0].span, "unexpected attribute on `macro`");
                }
                prog.macros.push_back(parse_macro_def());
            } else if (cur().is_kw("include_source") && peek(1).is(TokenKind::Bang)) {
                if (!outer_attrs.empty()) {
                    throw CompileError(outer_attrs[0].span, "unexpected attribute on `include_source!`");
                }
                parse_and_splice_include(prog, seen_decl);
            } else {
                seen_decl = true;
                if (!outer_attrs.empty()) {
                    throw CompileError(outer_attrs[0].span, "unexpected attribute on rule");
                }
                prog.rules.push_back(parse_rule());
            }
        }

        return prog;
    }

    std::vector<BodyItem> parse_body_items_only() {
        std::vector<BodyItem> items;
        while (!at_eof()) {
            items.push_back(parse_body_item());
            if (cur().is(TokenKind::Comma)) {
                advance();
            } else {
                break;
            }
        }
        if (!at_eof()) {
            throw CompileError(cur().span, "unexpected token `" + cur().text + "` in expanded macro body");
        }
        return items;
    }

    std::vector<HeadItem> parse_head_items_only() {
        std::vector<HeadItem> items;
        while (!at_eof()) {
            items.push_back(parse_head_item());
            if (cur().is(TokenKind::Comma)) {
                advance();
            } else {
                break;
            }
        }
        if (!at_eof()) {
            throw CompileError(cur().span, "unexpected token `" + cur().text + "` in expanded macro head");
        }
        return items;
    }

    Pattern parse_pattern() {
        return parse_pattern_impl();
    }

    // Tracks which macro expansion ids bound which variable names (used for hygiene).
    struct MacroBoundInfo {
        std::string var;
        int origin_macro_id = 0;
    };
    const std::vector<MacroBoundInfo>& recorded_bound_vars() const { return bound_info_; }

private:
    std::vector<Token> toks_;
    std::size_t pos_ = 0;
    std::string file_;
    std::vector<std::string> include_dirs_;
    std::set<std::string> include_stack_;
    std::vector<MacroBoundInfo> bound_info_;

    [[nodiscard]] const Token& cur() const { return toks_[pos_]; }
    [[nodiscard]] const Token& peek(std::size_t offset) const {
        return (pos_ + offset < toks_.size()) ? toks_[pos_ + offset] : toks_.back();
    }
    [[nodiscard]] bool at_eof() const { return pos_ >= toks_.size() || toks_[pos_].kind == TokenKind::Eof; }

    const Token& advance() {
        const Token& t = toks_[pos_];
        if (pos_ + 1 < toks_.size()) ++pos_;
        return t;
    }

    const Token& expect(TokenKind k, const std::string& what) {
        if (!cur().is(k)) {
            throw CompileError(cur().span, "expected " + what + ", found `" + cur().text + "`");
        }
        return advance();
    }

    const Token& expect_kw(std::string_view kw) {
        if (!cur().is_kw(kw)) {
            throw CompileError(cur().span, "expected `" + std::string(kw) + "`, found `" + cur().text + "`");
        }
        return advance();
    }

    // Skip a balanced bracketed group starting at pos_ (LParen/LBracket/LBrace).
    // Returns index of matching closing token and advances pos_ past it.
    std::size_t consume_balanced_group(TokenKind open_k, TokenKind close_k, const std::string& what) {
        SourceSpan start_span = cur().span;
        expect(open_k, what);
        int depth = 1;
        while (!at_eof()) {
            if (cur().is(open_k)) {
                ++depth;
            } else if (cur().is(close_k)) {
                --depth;
                if (depth == 0) {
                    std::size_t close_idx = pos_;
                    advance();
                    return close_idx;
                }
            }
            advance();
        }
        throw CompileError(start_span, "unterminated " + what);
    }

    Attribute parse_attribute(bool is_inner) {
        SourceSpan start = cur().span;
        expect(is_inner ? TokenKind::HashBangLBracket : TokenKind::HashLBracket,
               is_inner ? "`#![`" : "`#[`");
        const Token& name_tok = expect(TokenKind::Ident, "attribute name");
        Attribute attr;
        attr.is_inner = is_inner;
        attr.name = name_tok.text;
        attr.span = start;

        if (cur().is(TokenKind::LParen)) {
            std::size_t args_start = pos_ + 1;
            std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
            attr.raw_args = reconstruct_tokens(toks_, args_start, args_end);

            // For #[ds(provider: arg1, arg2)] or #[ds(provider, arg1, arg2)],
            // split first segment on top-level single `:` if present, then commas.
            std::size_t colon_pos = args_end;
            int p = 0, b = 0, br = 0, a = 0;
            for (std::size_t i = args_start; i < args_end; ++i) {
                if (toks_[i].is(TokenKind::LParen)) ++p;
                else if (toks_[i].is(TokenKind::RParen) && p > 0) --p;
                else if (toks_[i].is(TokenKind::LBracket)) ++b;
                else if (toks_[i].is(TokenKind::RBracket) && b > 0) --b;
                else if (toks_[i].is(TokenKind::LBrace)) ++br;
                else if (toks_[i].is(TokenKind::RBrace) && br > 0) --br;
                else if (toks_[i].is(TokenKind::LAngle)) ++a;
                else if (toks_[i].is(TokenKind::RAngle) && a > 0) --a;
                else if (toks_[i].is(TokenKind::Colon) && p == 0 && b == 0 && br == 0 && a == 0) {
                    colon_pos = i;
                    break;
                }
            }
            if (colon_pos < args_end) {
                std::string head = reconstruct_tokens(toks_, args_start, colon_pos);
                if (!head.empty()) attr.args.push_back(std::move(head));
                auto rest = split_balanced_commas(toks_, colon_pos + 1, args_end);
                for (auto [rb, re] : rest) {
                    std::string s = reconstruct_tokens(toks_, rb, re);
                    if (!s.empty()) attr.args.push_back(std::move(s));
                }
            } else {
                auto parts = split_balanced_commas(toks_, args_start, args_end);
                for (auto [pb, pe] : parts) {
                    std::string s = reconstruct_tokens(toks_, pb, pe);
                    if (!s.empty()) attr.args.push_back(std::move(s));
                }
            }
        }
        expect(TokenKind::RBracket, "`]`");
        return attr;
    }

    StructDecl parse_struct_decl() {
        SourceSpan start = cur().span;
        expect_kw("struct");
        StructDecl sd;
        sd.span = start;
        sd.name = expect(TokenKind::Ident, "struct name").text;

        if (cur().is(TokenKind::LAngle)) {
            advance(); // '<'
            std::size_t params_start = pos_;
            int angle_depth = 1;
            int paren_depth = 0;
            while (!at_eof() && angle_depth > 0) {
                if (cur().is(TokenKind::LParen)) ++paren_depth;
                else if (cur().is(TokenKind::RParen) && paren_depth > 0) --paren_depth;
                else if (paren_depth == 0 && cur().is(TokenKind::LAngle)) ++angle_depth;
                else if (paren_depth == 0 && cur().is(TokenKind::RAngle)) {
                    --angle_depth;
                    if (angle_depth == 0) break;
                } else if (paren_depth == 0 && cur().is(TokenKind::Shr)) {
                    angle_depth -= 2;
                    if (angle_depth <= 0) break;
                }
                advance();
            }
            std::size_t params_end = pos_;
            if (cur().is(TokenKind::RAngle)) {
                advance();
            } else {
                throw CompileError(start, "unterminated template parameter list on `struct " + sd.name + "`");
            }

            auto parts = split_balanced_commas(toks_, params_start, params_end);
            for (auto [pb, pe] : parts) {
                if (pb >= pe) continue;
                // Support Rust-like `N: Clone + Eq` by stripping `: ...` if single colon present
                std::size_t effective_end = pe;
                for (std::size_t k = pb; k < pe; ++k) {
                    if (toks_[k].is(TokenKind::Colon)) {
                        effective_end = k;
                        break;
                    }
                }
                std::string raw = reconstruct_tokens(toks_, pb, effective_end);
                if (raw.empty()) continue;

                // Extract parameter name (last Ident before optional `=`)
                std::size_t name_end = effective_end;
                for (std::size_t k = pb; k < effective_end; ++k) {
                    if (toks_[k].is(TokenKind::Eq)) {
                        name_end = k;
                        break;
                    }
                }
                std::string param_name;
                for (std::size_t k = name_end; k > pb; --k) {
                    if (toks_[k - 1].is(TokenKind::Ident)) {
                        param_name = toks_[k - 1].text;
                        break;
                    }
                }
                // If single identifier `T`, normalize to `typename T`
                if (name_end == pb + 1 && toks_[pb].is(TokenKind::Ident)) {
                    sd.template_params.push_back("typename " + raw);
                } else {
                    sd.template_params.push_back(raw);
                }
                sd.template_arg_names.push_back(param_name.empty() ? raw : param_name);
            }
        }

        // Optional `requires ...` clause
        if (cur().is_kw("requires")) {
            advance();
            std::size_t req_start = pos_;
            while (!at_eof() && !cur().is(TokenKind::Semi)) {
                advance();
            }
            sd.requires_clause = reconstruct_tokens(toks_, req_start, pos_);
        }

        expect(TokenKind::Semi, "`;` after struct declaration");
        return sd;
    }

    RelationDecl parse_relation_decl() {
        SourceSpan start = cur().span;
        bool is_lat = cur().is_kw("lattice");
        advance(); // relation or lattice
        RelationDecl rel;
        rel.is_lattice = is_lat;
        rel.span = start;
        rel.name = expect(TokenKind::Ident, "relation name").text;

        std::size_t args_start = pos_ + 1;
        std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
        auto parts = split_balanced_commas(toks_, args_start, args_end);
        for (auto [pb, pe] : parts) {
            std::string ty = reconstruct_tokens(toks_, pb, pe);
            if (!ty.empty()) {
                rel.field_types.push_back(std::move(ty));
            }
        }
        if (is_lat && rel.field_types.empty()) {
            throw CompileError(start, "lattice `" + rel.name + "` must have at least one column (the lattice column)");
        }

        if (cur().is(TokenKind::Eq)) {
            advance();
            std::size_t init_start = pos_;
            int paren = 0, brack = 0, brace = 0;
            while (!at_eof()) {
                if (paren == 0 && brack == 0 && brace == 0 && cur().is(TokenKind::Semi)) {
                    break;
                }
                if (cur().is(TokenKind::LParen)) ++paren;
                else if (cur().is(TokenKind::RParen) && paren > 0) --paren;
                else if (cur().is(TokenKind::LBracket)) ++brack;
                else if (cur().is(TokenKind::RBracket) && brack > 0) --brack;
                else if (cur().is(TokenKind::LBrace)) ++brace;
                else if (cur().is(TokenKind::RBrace) && brace > 0) --brace;
                advance();
            }
            rel.init_expr = reconstruct_tokens(toks_, init_start, pos_);
        }

        expect(TokenKind::Semi, "`;` after relation declaration");
        return rel;
    }

    QueryDecl parse_query_decl() {
        SourceSpan start = cur().span;
        expect_kw("query");
        QueryDecl q;
        q.span = start;
        q.rel = expect(TokenKind::Ident, "query relation name").text;
        if (cur().is(TokenKind::LParen)) {
            std::size_t args_start = pos_ + 1;
            std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
            auto parts = split_balanced_commas(toks_, args_start, args_end);
            for (auto [pb, pe] : parts) {
                std::string arg = reconstruct_tokens(toks_, pb, pe);
                if (!arg.empty()) {
                    q.args.push_back(std::move(arg));
                }
            }
        }
        expect(TokenKind::Semi, "`;` after query declaration");
        return q;
    }

    MacroDef parse_macro_def() {
        SourceSpan start = cur().span;
        expect_kw("macro");
        MacroDef def;
        def.span = start;
        def.name = expect(TokenKind::Ident, "macro name").text;

        expect(TokenKind::LParen, "`(`");
        while (!at_eof() && !cur().is(TokenKind::RParen)) {
            SourceSpan pspan = cur().span;
            expect(TokenKind::Dollar, "`$` before macro parameter name");
            std::string pname = expect(TokenKind::Ident, "macro parameter name").text;
            expect(TokenKind::Colon, "`:`");
            const Token& kind_tok = expect(TokenKind::Ident, "`expr` or `ident`");
            MacroParam::Kind pkind = MacroParam::Kind::Expr;
            if (kind_tok.text == "expr") {
                pkind = MacroParam::Kind::Expr;
            } else if (kind_tok.text == "ident") {
                pkind = MacroParam::Kind::Ident;
            } else {
                throw CompileError(kind_tok.span, "expected macro parameter kind `expr` or `ident`, found `" + kind_tok.text + "`");
            }
            def.params.push_back(MacroParam{std::move(pname), pkind, pspan});
            if (cur().is(TokenKind::Comma)) {
                advance();
            } else {
                break;
            }
        }
        expect(TokenKind::RParen, "`)`");

        SourceSpan body_start_span = cur().span;
        std::size_t body_start = pos_ + 1;
        std::size_t body_end = consume_balanced_group(TokenKind::LBrace, TokenKind::RBrace, "`{`");
        def.body_span = (body_start < body_end) ? toks_[body_start].span : body_start_span;
        def.body_source = reconstruct_tokens(toks_, body_start, body_end);
        return def;
    }

    void parse_and_splice_include(ProgramAst& prog, bool seen_decl) {
        SourceSpan start = cur().span;
        expect_kw("include_source");
        expect(TokenKind::Bang, "`!`");
        expect(TokenKind::LParen, "`(`");

        std::string inc_target;
        if (cur().is(TokenKind::StringLit)) {
            inc_target = unquote_string_literal(cur().text, cur().span);
            advance();
        } else {
            // Rust-style path fallback: mod::name -> mod/name.lattix
            std::size_t p_start = pos_;
            while (!at_eof() && !cur().is(TokenKind::RParen)) {
                advance();
            }
            std::string raw = reconstruct_tokens(toks_, p_start, pos_);
            std::string converted;
            for (std::size_t i = 0; i < raw.size(); ++i) {
                if (i + 1 < raw.size() && raw[i] == ':' && raw[i + 1] == ':') {
                    converted.push_back('/');
                    ++i;
                } else if (!std::isspace(static_cast<unsigned char>(raw[i]))) {
                    converted.push_back(raw[i]);
                }
            }
            if (!converted.ends_with(".lattix") && !converted.ends_with(".ascent")) {
                converted += ".lattix";
            }
            inc_target = std::move(converted);
        }
        expect(TokenKind::RParen, "`)`");
        expect(TokenKind::Semi, "`;`");

        fs::path resolved = resolve_include_path(inc_target, file_, include_dirs_, start);
        std::string canonical = resolved.string();
        if (include_stack_.contains(canonical)) {
            throw CompileError(start, "cyclic `include_source!` involving `" + canonical + "`");
        }
        std::string inc_src = read_text_file(resolved, start);
        auto inc_toks = lex_lattix(inc_src, canonical);
        auto next_stack = include_stack_;
        next_stack.insert(canonical);

        Parser sub_parser(std::move(inc_toks), canonical, include_dirs_, std::move(next_stack));
        ProgramAst sub = sub_parser.parse_program();

        for (auto& a : sub.inner_attrs) prog.inner_attrs.push_back(std::move(a));
        for (auto& v : sub.top_verbatim) {
            if (!seen_decl) prog.top_verbatim.push_back(std::move(v));
            else prog.bottom_verbatim.push_back(std::move(v));
        }
        for (auto& v : sub.bottom_verbatim) prog.bottom_verbatim.push_back(std::move(v));
        if (!prog.struct_decl.has_value() && sub.struct_decl.has_value()) {
            prog.struct_decl = std::move(sub.struct_decl);
        }
        for (auto& r : sub.relations) prog.relations.push_back(std::move(r));
        for (auto& q : sub.queries) prog.queries.push_back(std::move(q));
        for (auto& m : sub.macros) prog.macros.push_back(std::move(m));
        for (auto& r : sub.rules) prog.rules.push_back(std::move(r));
    }

    RuleDecl parse_rule() {
        RuleDecl rule;
        rule.span = cur().span;

        if (cur().is(TokenKind::LBrace)) {
            advance();
            while (!at_eof() && !cur().is(TokenKind::RBrace)) {
                rule.heads.push_back(parse_head_item());
                if (cur().is(TokenKind::Comma)) {
                    advance();
                } else {
                    break;
                }
            }
            expect(TokenKind::RBrace, "`}`");
        } else {
            while (!at_eof()) {
                rule.heads.push_back(parse_head_item());
                if (cur().is(TokenKind::Comma)) {
                    advance();
                } else {
                    break;
                }
            }
        }

        if (cur().is(TokenKind::Semi)) {
            advance();
            return rule;
        }

        expect(TokenKind::ArrowLeft, "`<--` or `;`");
        while (!at_eof() && !cur().is(TokenKind::Semi)) {
            rule.body.push_back(parse_body_item());
            if (cur().is(TokenKind::Comma)) {
                advance();
            } else {
                break;
            }
        }
        expect(TokenKind::Semi, "`;` at end of rule");
        return rule;
    }

    HeadItem parse_head_item() {
        SourceSpan start = cur().span;
        const Token& name_tok = expect(TokenKind::Ident, "head relation or macro name");
        if (cur().is(TokenKind::Bang)) {
            advance();
            return parse_macro_call_after_bang(name_tok.text, start);
        }
        std::size_t args_start = pos_ + 1;
        std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
        HeadClause hc;
        hc.rel = name_tok.text;
        hc.span = start;
        auto parts = split_balanced_commas(toks_, args_start, args_end);
        for (auto [pb, pe] : parts) {
            std::string arg = reconstruct_tokens(toks_, pb, pe);
            if (!arg.empty()) {
                hc.args.push_back(std::move(arg));
            }
        }
        return hc;
    }

    MacroCall parse_macro_call_after_bang(std::string name, SourceSpan start) {
        std::size_t args_start = pos_ + 1;
        std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
        MacroCall mc;
        mc.name = std::move(name);
        mc.span = start;
        auto parts = split_balanced_commas(toks_, args_start, args_end);
        for (auto [pb, pe] : parts) {
            std::string arg = reconstruct_tokens(toks_, pb, pe);
            if (!arg.empty()) {
                mc.args.push_back(std::move(arg));
            }
        }
        return mc;
    }

    // Consume a C++ expression in a body clause position, stopping at top-level `,`, `;`, `)`, `|`,
    // or (when stop_at_inline_cond is true) a trailing `if`/`let` keyword that starts a CondClause.
    std::string parse_body_expr(bool stop_at_pipe, bool stop_at_inline_cond = false) {
        std::size_t start = pos_;
        int paren = 0, brack = 0, brace = 0;
        while (!at_eof()) {
            if (paren == 0 && brack == 0 && brace == 0) {
                if (cur().is(TokenKind::Comma) || cur().is(TokenKind::Semi) || cur().is(TokenKind::RParen)) {
                    break;
                }
                if (stop_at_pipe && (cur().is(TokenKind::Pipe) || cur().is(TokenKind::OrOr))) {
                    // Only stop on single `|` in disjunctions unless inside `if`; wait:
                    // inside `if a || b`, `||` is logical OR, NOT disjunction!
                    // In Lattix, disjunction uses `|` (single pipe), and in C++ single `|` can be
                    // bitwise OR, so inside disjunctions only stop on `|` when stop_at_pipe is true
                    // and not `||`!
                    if (cur().is(TokenKind::Pipe)) {
                        break;
                    }
                }
                if (stop_at_inline_cond && pos_ > start && (cur().is_kw("if") || cur().is_kw("let"))) {
                    break;
                }
            }
            if (cur().is(TokenKind::LParen)) ++paren;
            else if (cur().is(TokenKind::RParen) && paren > 0) --paren;
            else if (cur().is(TokenKind::LBracket)) ++brack;
            else if (cur().is(TokenKind::RBracket) && brack > 0) --brack;
            else if (cur().is(TokenKind::LBrace)) ++brace;
            else if (cur().is(TokenKind::RBrace) && brace > 0) --brace;
            else if (paren == 0 && brack == 0 && brace == 0 && cur().is(TokenKind::LAngle)) {
                if (auto close_ang = try_match_template_angle(toks_, pos_, toks_.size())) {
                    pos_ = *close_ang;
                }
            }
            advance();
        }
        return reconstruct_tokens(toks_, start, pos_);
    }

    CondClause parse_cond_clause(bool in_disjunction) {
        SourceSpan start = cur().span;
        if (cur().is_kw("if")) {
            advance();
            if (cur().is_kw("let")) {
                advance();
                Pattern pat = parse_pattern_impl();
                expect(TokenKind::Eq, "`=` in `if let` clause");
                std::string expr = parse_body_expr(in_disjunction, true);
                return CondClause{CondClause::Kind::IfLet, std::move(pat), std::move(expr), start};
            }
            std::string cond = parse_body_expr(in_disjunction, true);
            return CondClause{CondClause::Kind::If, Pattern{}, std::move(cond), start};
        }
        expect_kw("let");
        Pattern pat = parse_pattern_impl();
        expect(TokenKind::Eq, "`=` in `let` clause");
        std::string expr = parse_body_expr(in_disjunction, true);
        return CondClause{CondClause::Kind::Let, std::move(pat), std::move(expr), start};
    }

    BodyItem parse_body_item(bool in_disjunction = false) {
        SourceSpan start = cur().span;

        // 1. Disjunction: ( item1, item2 | item3 )
        if (cur().is(TokenKind::LParen)) {
            advance();
            DisjunctionClause disj;
            disj.span = start;
            while (!at_eof() && !cur().is(TokenKind::RParen)) {
                std::vector<BodyItem> branch;
                while (!at_eof() && !cur().is(TokenKind::RParen) &&
                       !cur().is(TokenKind::Pipe) && !cur().is(TokenKind::OrOr)) {
                    branch.push_back(parse_body_item(true));
                    if (cur().is(TokenKind::Comma)) {
                        advance();
                    } else {
                        break;
                    }
                }
                disj.disjuncts.push_back(std::move(branch));
                if (cur().is(TokenKind::Pipe) || cur().is(TokenKind::OrOr)) {
                    advance();
                } else {
                    break;
                }
            }
            expect(TokenKind::RParen, "`)` closing disjunction");
            return disj;
        }

        // 2. Generator: for pat in expr
        if (cur().is_kw("for")) {
            advance();
            Pattern pat = parse_pattern_impl();
            expect_kw("in");
            std::string expr = parse_body_expr(in_disjunction, false);
            return GeneratorClause{std::move(pat), std::move(expr), start};
        }

        // 3. Aggregator: agg pat = agg_expr(bound_args...) in rel(rel_args...)
        if (cur().is_kw("agg")) {
            advance();
            Pattern pat = parse_pattern_impl();
            expect(TokenKind::Eq, "`=` in `agg` clause");

            // Scan tokens up to top-level `in` keyword
            std::size_t agg_start = pos_;
            int paren = 0, brack = 0, brace = 0;
            std::size_t last_open_paren = std::string::npos;
            std::size_t last_close_paren = std::string::npos;
            while (!at_eof()) {
                if (paren == 0 && brack == 0 && brace == 0 && cur().is_kw("in")) {
                    break;
                }
                if (cur().is(TokenKind::LParen)) {
                    if (paren == 0 && brack == 0 && brace == 0) {
                        last_open_paren = pos_;
                    }
                    ++paren;
                } else if (cur().is(TokenKind::RParen)) {
                    if (paren > 0) --paren;
                    if (paren == 0 && brack == 0 && brace == 0) {
                        last_close_paren = pos_;
                    }
                } else if (cur().is(TokenKind::LBracket)) {
                    ++brack;
                } else if (cur().is(TokenKind::RBracket) && brack > 0) {
                    --brack;
                } else if (cur().is(TokenKind::LBrace)) {
                    ++brace;
                } else if (cur().is(TokenKind::RBrace) && brace > 0) {
                    --brace;
                }
                advance();
            }
            std::size_t in_pos = pos_;
            expect_kw("in");
            if (last_open_paren == std::string::npos || last_close_paren != in_pos - 1) {
                throw CompileError(start, "malformed `agg` clause: expected `aggregator(cols...) in rel(...)`");
            }
            std::string agg_expr = reconstruct_tokens(toks_, agg_start, last_open_paren);
            std::vector<std::string> bound_args;
            auto bparts = split_balanced_commas(toks_, last_open_paren + 1, last_close_paren);
            for (auto [pb, pe] : bparts) {
                std::string b = reconstruct_tokens(toks_, pb, pe);
                if (!b.empty()) {
                    bound_args.push_back(std::move(b));
                }
            }

            std::string rel = expect(TokenKind::Ident, "relation name in `agg`").text;
            std::size_t rargs_start = pos_ + 1;
            std::size_t rargs_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
            std::vector<std::string> rel_args;
            auto rparts = split_balanced_commas(toks_, rargs_start, rargs_end);
            for (auto [pb, pe] : rparts) {
                std::string a = reconstruct_tokens(toks_, pb, pe);
                if (!a.empty()) {
                    rel_args.push_back(std::move(a));
                }
            }
            return AggClause{
                std::move(pat),
                std::move(agg_expr),
                std::move(bound_args),
                std::move(rel),
                std::move(rel_args),
                start};
        }

        // 4. Conditional / Let: if, if let, let
        if (cur().is_kw("if") || cur().is_kw("let")) {
            return parse_cond_clause(in_disjunction);
        }

        // 5. Negation: !rel(args...)
        if (cur().is(TokenKind::Bang)) {
            advance();
            std::string rel = expect(TokenKind::Ident, "relation name after `!`").text;
            std::size_t args_start = pos_ + 1;
            std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
            NegationClause neg;
            neg.rel = std::move(rel);
            neg.span = start;
            auto parts = split_balanced_commas(toks_, args_start, args_end);
            for (auto [pb, pe] : parts) {
                std::string a = reconstruct_tokens(toks_, pb, pe);
                if (!a.empty()) neg.args.push_back(std::move(a));
            }
            return neg;
        }

        // 6. Macro invocation or BodyClause
        const Token& name_tok = expect(TokenKind::Ident, "body clause");
        if (cur().is(TokenKind::Bang)) {
            advance();
            return parse_macro_call_after_bang(name_tok.text, start);
        }

        std::size_t args_start = pos_ + 1;
        std::size_t args_end = consume_balanced_group(TokenKind::LParen, TokenKind::RParen, "`(`");
        BodyClause bc;
        bc.rel = name_tok.text;
        bc.span = start;
        auto parts = split_balanced_commas(toks_, args_start, args_end);
        for (auto [pb, pe] : parts) {
            if (pb >= pe) continue;
            BodyClauseArg barg;
            barg.span = toks_[pb].span;
            if (toks_[pb].is(TokenKind::Question)) {
                barg.is_pattern = true;
                // Parse pattern from toks_[pb+1 .. pe)
                std::vector<Token> sub_toks(toks_.begin() + static_cast<std::ptrdiff_t>(pb + 1),
                                            toks_.begin() + static_cast<std::ptrdiff_t>(pe));
                Token eof_t;
                eof_t.kind = TokenKind::Eof;
                eof_t.span = toks_[pe - 1].span;
                sub_toks.push_back(eof_t);
                Parser pat_parser(std::move(sub_toks), file_, include_dirs_, include_stack_);
                barg.pat = pat_parser.parse_pattern();
                for (const auto& bi : pat_parser.recorded_bound_vars()) {
                    bound_info_.push_back(bi);
                }
            } else {
                barg.is_pattern = false;
                barg.expr = reconstruct_tokens(toks_, pb, pe);
                // Record simple identifier arg for macro hygiene tracking
                if (pe == pb + 1 && toks_[pb].is(TokenKind::Ident) &&
                    !is_cpp_keyword_or_builtin(toks_[pb].text)) {
                    bound_info_.push_back(MacroBoundInfo{toks_[pb].text, toks_[pb].origin_macro_id});
                }
            }
            bc.args.push_back(std::move(barg));
        }

        // Optional trailing inline cond clauses without comma (e.g. `foo(x) if x > 0`)
        while (!at_eof() && (cur().is_kw("if") || cur().is_kw("let"))) {
            bc.cond_clauses.push_back(parse_cond_clause(in_disjunction));
        }
        return bc;
    }

    Pattern parse_pattern_impl() {
        SourceSpan start = cur().span;
        bool is_ref = false;
        if (cur().is(TokenKind::Amp)) {
            is_ref = true;
            advance();
        }
        if (cur().is_kw("mut") || cur().is_kw("ref")) {
            advance();
        }

        // Tuple or grouped pattern: (), (a, b), (a)
        if (cur().is(TokenKind::LParen)) {
            std::size_t open_pos = pos_;
            advance();
            Pattern pat;
            pat.kind = PatternKind::Tuple;
            pat.span = start;
            pat.is_ref = is_ref;
            bool saw_comma = false;
            while (!at_eof() && !cur().is(TokenKind::RParen)) {
                pat.subpats.push_back(parse_pattern_impl());
                if (cur().is(TokenKind::Comma)) {
                    saw_comma = true;
                    advance();
                } else {
                    break;
                }
            }
            std::size_t close_pos = pos_;
            expect(TokenKind::RParen, "`)` in pattern");
            pat.raw_text = reconstruct_tokens(toks_, open_pos, close_pos + 1);
            if (pat.subpats.size() == 1 && !saw_comma) {
                pat.subpats[0].is_ref = pat.subpats[0].is_ref || is_ref;
                return std::move(pat.subpats[0]);
            }
            return pat;
        }

        // Wildcard: _
        if (cur().is(TokenKind::Ident) && cur().text == "_") {
            Pattern pat;
            pat.kind = PatternKind::Wildcard;
            pat.name = "_";
            pat.span = start;
            pat.raw_text = "_";
            advance();
            return pat;
        }

        // Negative numeric literal
        if (cur().is(TokenKind::Minus) &&
            (peek(1).is(TokenKind::IntLit) || peek(1).is(TokenKind::FloatLit))) {
            std::string lit = "-" + peek(1).text;
            advance();
            advance();
            return Pattern{PatternKind::Literal, lit, {}, {}, false, start, lit};
        }

        // Literals
        if (cur().is(TokenKind::IntLit) || cur().is(TokenKind::FloatLit) ||
            cur().is(TokenKind::StringLit) || cur().is(TokenKind::CharLit) ||
            cur().is_kw("true") || cur().is_kw("false")) {
            std::string lit = cur().text;
            advance();
            return Pattern{PatternKind::Literal, lit, {}, {}, false, start, lit};
        }

        // Identifier or qualified path (Var or Constructor)
        if (cur().is(TokenKind::Ident) || cur().is(TokenKind::ColonColon)) {
            std::size_t path_start = pos_;
            std::string path;
            bool is_qualified = false;
            if (cur().is(TokenKind::ColonColon)) {
                path += "::";
                is_qualified = true;
                advance();
            }
            const Token& first_ident = expect(TokenKind::Ident, "pattern identifier");
            path += first_ident.text;
            int first_origin = first_ident.origin_macro_id;
            while (cur().is(TokenKind::ColonColon)) {
                is_qualified = true;
                advance();
                path += "::" + expect(TokenKind::Ident, "identifier after `::`").text;
            }
            // Optional template args on constructor, e.g. Dual<uint32_t>(x)
            if (cur().is(TokenKind::LAngle)) {
                int depth = 1;
                path += "<";
                advance();
                while (!at_eof() && depth > 0) {
                    if (cur().is(TokenKind::LAngle)) ++depth;
                    else if (cur().is(TokenKind::RAngle)) --depth;
                    else if (cur().is(TokenKind::Shr)) depth -= 2;
                    path += cur().text;
                    advance();
                }
            }

            // Constructor with parens: Dual(x), Some(x), Variant(a, b)
            if (cur().is(TokenKind::LParen)) {
                advance();
                Pattern pat;
                pat.kind = PatternKind::Constructor;
                pat.name = path;
                pat.span = start;
                pat.is_ref = is_ref;
                while (!at_eof() && !cur().is(TokenKind::RParen)) {
                    pat.subpats.push_back(parse_pattern_impl());
                    if (cur().is(TokenKind::Comma)) {
                        advance();
                    } else {
                        break;
                    }
                }
                expect(TokenKind::RParen, "`)` in constructor pattern");
                pat.raw_text = reconstruct_tokens(toks_, path_start, pos_);
                return pat;
            }

            // Struct destructuring: Point { x, y: b }
            if (cur().is(TokenKind::LBrace)) {
                advance();
                Pattern pat;
                pat.kind = PatternKind::Constructor;
                pat.name = path;
                pat.span = start;
                pat.is_ref = is_ref;
                while (!at_eof() && !cur().is(TokenKind::RBrace)) {
                    if (cur().is(TokenKind::Dot) && peek(1).is(TokenKind::Dot)) {
                        advance(); advance();
                        break;
                    }
                    const Token& fname = expect(TokenKind::Ident, "struct field name");
                    pat.field_names.push_back(fname.text);
                    if (cur().is(TokenKind::Colon)) {
                        advance();
                        pat.subpats.push_back(parse_pattern_impl());
                    } else {
                        Pattern v;
                        v.kind = PatternKind::Var;
                        v.name = fname.text;
                        v.span = fname.span;
                        v.raw_text = fname.text;
                        bound_info_.push_back(MacroBoundInfo{fname.text, fname.origin_macro_id});
                        pat.subpats.push_back(std::move(v));
                    }
                    if (cur().is(TokenKind::Comma)) {
                        advance();
                    } else {
                        break;
                    }
                }
                expect(TokenKind::RBrace, "`}` in struct pattern");
                pat.raw_text = reconstruct_tokens(toks_, path_start, pos_);
                return pat;
            }

            // Nullary constructor (`None`, `std::nullopt`, `Top`, `Bottom`, or qualified enum variant `Foo::Bar`)
            if (is_qualified || path == "None" || path == "nullopt" || path == "Top" || path == "Bottom") {
                return Pattern{PatternKind::Constructor, path, {}, {}, is_ref, start, path};
            }

            // Plain variable binding
            bound_info_.push_back(MacroBoundInfo{path, first_origin});
            return Pattern{PatternKind::Var, path, {}, {}, is_ref, start, path};
        }

        throw CompileError(cur().span, "expected pattern, found `" + cur().text + "`");
    }
};

// Substitute `$param` references in a macro body token stream.
std::vector<Token> substitute_macro_tokens(
    const MacroDef& def,
    const MacroCall& call,
    int exp_id) {
    if (call.args.size() != def.params.size()) {
        throw CompileError(
            call.span,
            "macro `" + def.name + "!` expects " + std::to_string(def.params.size()) +
                " argument(s), found " + std::to_string(call.args.size()));
    }

    std::unordered_map<std::string, std::vector<Token>> param_tokens;
    for (std::size_t i = 0; i < def.params.size(); ++i) {
        const auto& param = def.params[i];
        const auto& arg_str = call.args[i];
        if (param.kind == MacroParam::Kind::Ident) {
            if (!expr_as_simple_ident(arg_str).has_value() && trim_ws(arg_str) != "_") {
                throw CompileError(
                    call.span,
                    "macro `" + def.name + "!` parameter `$" + param.name +
                        ": ident` requires an identifier, found `" + arg_str + "`");
            }
        }
        auto arg_toks = lex_lattix(arg_str, call.span.file, call.span.line, call.span.col, /*origin_macro_id=*/0);
        if (!arg_toks.empty() && arg_toks.back().kind == TokenKind::Eof) {
            arg_toks.pop_back();
        }
        param_tokens[param.name] = std::move(arg_toks);
    }

    auto body_toks = lex_lattix(
        def.body_source, def.body_span.file, def.body_span.line, def.body_span.col, exp_id);
    std::vector<Token> out;
    out.reserve(body_toks.size());

    for (std::size_t i = 0; i < body_toks.size(); ++i) {
        if (body_toks[i].kind == TokenKind::Dollar && i + 1 < body_toks.size() &&
            body_toks[i + 1].kind == TokenKind::Ident) {
            const std::string& pname = body_toks[i + 1].text;
            auto it = param_tokens.find(pname);
            if (it == param_tokens.end()) {
                throw CompileError(body_toks[i].span, "unknown macro parameter `$" + pname + "`");
            }
            const auto& repl = it->second;
            for (std::size_t k = 0; k < repl.size(); ++k) {
                Token t = repl[k];
                if (k == 0) {
                    t.leading_ws = body_toks[i].leading_ws;
                }
                out.push_back(std::move(t));
            }
            ++i; // skip param ident
        } else {
            out.push_back(std::move(body_toks[i]));
        }
    }
    return out;
}

// Rename macro-originated local variables (`origin_macro_id == exp_id`) in a token stream.
void rename_hygienic_tokens(
    std::vector<Token>& toks,
    int exp_id,
    const std::unordered_map<std::string, std::string>& mapping) {
    for (std::size_t i = 0; i < toks.size(); ++i) {
        if (toks[i].kind != TokenKind::Ident || toks[i].origin_macro_id != exp_id) {
            continue;
        }
        auto it = mapping.find(toks[i].text);
        if (it == mapping.end()) {
            continue;
        }
        // Don't rename member accesses, qualified names, or direct relation/macro/function callees
        if (i > 0 && (toks[i - 1].is(TokenKind::Dot) ||
                      toks[i - 1].is(TokenKind::ArrowRight) ||
                      toks[i - 1].is(TokenKind::ColonColon))) {
            continue;
        }
        if (i + 1 < toks.size() &&
            (toks[i + 1].is(TokenKind::ColonColon) ||
             toks[i + 1].is(TokenKind::LParen) ||
             toks[i + 1].is(TokenKind::Bang))) {
            continue;
        }
        toks[i].text = it->second;
    }
}

class MacroExpander {
public:
    explicit MacroExpander(const std::vector<MacroDef>& defs) {
        for (const auto& d : defs) {
            macros_[d.name] = &d;
        }
    }

    void expand_program(ProgramAst& prog) {
        for (auto& rule : prog.rules) {
            std::vector<HeadItem> new_heads;
            for (auto& hi : rule.heads) {
                auto exp = expand_head_item(std::move(hi), 100);
                for (auto& x : exp) new_heads.push_back(std::move(x));
            }
            rule.heads = std::move(new_heads);

            std::vector<BodyItem> new_body;
            for (auto& bi : rule.body) {
                auto exp = expand_body_item(std::move(bi), 100);
                for (auto& x : exp) new_body.push_back(std::move(x));
            }
            rule.body = std::move(new_body);
        }
    }

private:
    std::unordered_map<std::string, const MacroDef*> macros_;
    int next_exp_id_ = 1;

    std::vector<HeadItem> expand_head_item(HeadItem hi, int depth) {
        if (depth <= 0) {
            throw CompileError(SourceSpan{}, "recursively defined Lattix macro exceeded depth limit");
        }
        if (auto* mc = std::get_if<MacroCall>(&hi)) {
            auto it = macros_.find(mc->name);
            if (it == macros_.end()) {
                throw CompileError(mc->span, "undefined macro `" + mc->name + "!`");
            }
            int exp_id = next_exp_id_++;
            auto toks = substitute_macro_tokens(*it->second, *mc, exp_id);
            Parser p(std::move(toks), mc->span.file, {}, {});
            auto parsed = p.parse_head_items_only();
            std::vector<HeadItem> out;
            for (auto& sub : parsed) {
                auto rec = expand_head_item(std::move(sub), depth - 1);
                for (auto& x : rec) out.push_back(std::move(x));
            }
            return out;
        }
        std::vector<HeadItem> out;
        out.push_back(std::move(hi));
        return out;
    }

    std::vector<BodyItem> expand_body_item(BodyItem bi, int depth) {
        if (depth <= 0) {
            throw CompileError(SourceSpan{}, "recursively defined Lattix macro exceeded depth limit");
        }
        if (auto* mc = std::get_if<MacroCall>(&bi)) {
            auto it = macros_.find(mc->name);
            if (it == macros_.end()) {
                throw CompileError(mc->span, "undefined macro `" + mc->name + "!`");
            }
            int exp_id = next_exp_id_++;
            auto toks = substitute_macro_tokens(*it->second, *mc, exp_id);

            // Pass 1: parse to find all variables bound by tokens originating in this macro body.
            Parser p1(toks, mc->span.file, {}, {});
            auto parsed1 = p1.parse_body_items_only();

            std::unordered_map<std::string, std::string> rename_map;
            for (const auto& info : p1.recorded_bound_vars()) {
                if (info.origin_macro_id == exp_id && !rename_map.contains(info.var)) {
                    rename_map[info.var] = "__m" + std::to_string(exp_id) + "_" + info.var;
                }
            }

            std::vector<BodyItem> parsed;
            if (!rename_map.empty()) {
                // Pass 2: hygienically rename only macro-originated tokens, then re-parse.
                rename_hygienic_tokens(toks, exp_id, rename_map);
                Parser p2(std::move(toks), mc->span.file, {}, {});
                parsed = p2.parse_body_items_only();
            } else {
                parsed = std::move(parsed1);
            }

            std::vector<BodyItem> out;
            for (auto& sub : parsed) {
                auto rec = expand_body_item(std::move(sub), depth - 1);
                for (auto& x : rec) out.push_back(std::move(x));
            }
            return out;
        }
        if (auto* disj = std::get_if<DisjunctionClause>(&bi)) {
            DisjunctionClause nd;
            nd.span = disj->span;
            for (auto& branch : disj->disjuncts) {
                std::vector<BodyItem> new_branch;
                for (auto& item : branch) {
                    auto exp = expand_body_item(std::move(item), depth - 1);
                    for (auto& x : exp) new_branch.push_back(std::move(x));
                }
                nd.disjuncts.push_back(std::move(new_branch));
            }
            std::vector<BodyItem> out;
            out.push_back(std::move(nd));
            return out;
        }
        std::vector<BodyItem> out;
        out.push_back(std::move(bi));
        return out;
    }
};

} // namespace

ProgramAst parse_lattix_source(
    std::string_view source,
    const std::string& filename,
    const std::vector<std::string>& include_dirs) {
    auto toks = lex_lattix(source, filename);
    std::set<std::string> stack;
    if (!filename.empty() && filename != "<input>") {
        std::error_code ec;
        auto canon = fs::weakly_canonical(fs::path(filename), ec);
        if (!ec) stack.insert(canon.string());
    }
    Parser parser(std::move(toks), filename, include_dirs, std::move(stack));
    ProgramAst prog = parser.parse_program();
    MacroExpander expander(prog.macros);
    expander.expand_program(prog);
    return prog;
}

ProgramAst parse_lattix_file(
    const std::string& filepath,
    const std::vector<std::string>& include_dirs) {
    SourceSpan span{filepath, 1, 1, 1, 1};
    std::string src = read_text_file(fs::path(filepath), span);
    return parse_lattix_source(src, filepath, include_dirs);
}

Pattern parse_pattern_string(std::string_view text, const SourceSpan& span) {
    auto toks = lex_lattix(text, span.file.empty() ? "<pattern>" : span.file, span.line, span.col);
    Parser p(std::move(toks), span.file, {}, {});
    return p.parse_pattern();
}

} // namespace lattix::compiler
