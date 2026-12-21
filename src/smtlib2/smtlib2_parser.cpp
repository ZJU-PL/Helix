#include "smtlib2/smtlib2_parser.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <cctype>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <sstream>

namespace helix {

namespace {

inline bool is_smt_symbol_char(unsigned char c) noexcept {
    if (std::isalnum(c)) return true;
    switch (c) {
        case '~': case '!': case '@': case '$': case '%': case '^': case '&':
        case '*': case '_': case '-': case '+': case '=': case '<': case '>':
        case '.': case '?': case '/':
            return true;
        default:
            return false;
    }
}

[[maybe_unused]] bool is_all_digits(std::string_view s) noexcept {
    if (s.empty()) return false;
    for (unsigned char c : s) {
        if (!std::isdigit(c)) return false;
    }
    return true;
}

} // namespace

// === Lexer ===

void SMTLIB2Parser::Lexer::skip_ws_and_comments() {
    while (pos_ < src_.size()) {
        unsigned char c = static_cast<unsigned char>(src_[pos_]);
        if (c == ' ' || c == '\t' || c == '\r' || c == '\f') {
            ++pos_;
        } else if (c == '\n') {
            ++pos_;
            ++line_;
        } else if (c == ';') {
            while (pos_ < src_.size() && src_[pos_] != '\n') ++pos_;
        } else {
            break;
        }
    }
}

SMTLIB2Parser::Token SMTLIB2Parser::Lexer::peek() {
    if (!has_peek_) {
        peek_tok_ = read_token();
        has_peek_ = true;
    }
    return peek_tok_;
}

SMTLIB2Parser::Token SMTLIB2Parser::Lexer::next() {
    Token tok;
    if (has_peek_) {
        has_peek_ = false;
        tok = std::move(peek_tok_);
    } else {
        tok = read_token();
    }
    if (tok.kind == TokKind::LParen) ++paren_depth_;
    else if (tok.kind == TokKind::RParen && paren_depth_ > 0) --paren_depth_;
    return tok;
}

void SMTLIB2Parser::Lexer::skip_to_sync() {
    if (paren_depth_ == 0 && has_peek_ && (peek_tok_.kind == TokKind::Eof || peek_tok_.kind == TokKind::LParen)) {
        return;
    }
    has_peek_ = false;
    while (paren_depth_ > 0 && pos_ < src_.size()) {
        char c = src_[pos_++];
        if (c == '\n') ++line_;
        else if (c == ';') {
            while (pos_ < src_.size() && src_[pos_] != '\n') ++pos_;
        } else if (c == '"') {
            while (pos_ < src_.size()) {
                char sc = src_[pos_++];
                if (sc == '\n') ++line_;
                else if (sc == '"') {
                    if (pos_ < src_.size() && src_[pos_] == '"') ++pos_;
                    else break;
                }
            }
        } else if (c == '|') {
            while (pos_ < src_.size()) {
                char qc = src_[pos_++];
                if (qc == '\n') ++line_;
                else if (qc == '|') break;
            }
        } else if (c == '(') {
            ++paren_depth_;
        } else if (c == ')') {
            --paren_depth_;
        }
    }
    if (paren_depth_ == 0) {
        while (pos_ < src_.size()) {
            char c = src_[pos_];
            if (std::isspace(static_cast<unsigned char>(c))) {
                if (c == '\n') ++line_;
                ++pos_;
            } else if (c == ';') {
                while (pos_ < src_.size() && src_[pos_] != '\n') ++pos_;
            } else if (c == '(') {
                break;
            } else {
                ++pos_;
            }
        }
    }
}

SMTLIB2Parser::Token SMTLIB2Parser::Lexer::read_token() {
    skip_ws_and_comments();
    Token tok;
    tok.line = line_;
    if (pos_ >= src_.size()) {
        tok.kind = TokKind::Eof;
        return tok;
    }

    char c = src_[pos_];
    if (c == '(') { ++pos_; tok.kind = TokKind::LParen; tok.text = "("; return tok; }
    if (c == ')') { ++pos_; tok.kind = TokKind::RParen; tok.text = ")"; return tok; }

    // Quoted symbol |...|
    if (c == '|') {
        ++pos_;
        size_t start = pos_;
        while (pos_ < src_.size() && src_[pos_] != '|') {
            if (src_[pos_] == '\n') ++line_;
            ++pos_;
        }
        tok.kind = TokKind::Symbol;
        tok.quoted_symbol = true;
        tok.text = std::string(src_.substr(start, pos_ - start));
        if (pos_ >= src_.size()) {
            throw SMTLIBException("Unterminated quoted symbol at line " + std::to_string(tok.line));
        }
        ++pos_;
        return tok;
    }

    // String literal "..." with "" escape
    if (c == '"') {
        ++pos_;
        std::string s;
        while (pos_ < src_.size()) {
            char ch = src_[pos_++];
            if (ch == '\n') ++line_;
            if (ch == '"') {
                if (pos_ < src_.size() && src_[pos_] == '"') {
                    s.push_back('"');
                    ++pos_;
                } else {
                    tok.kind = TokKind::String;
                    tok.text = std::move(s);
                    return tok;
                }
            } else {
                s.push_back(ch);
            }
        }
        throw SMTLIBException("Unterminated string literal at line " + std::to_string(tok.line));
    }

    // Keyword :...
    if (c == ':') {
        size_t start = pos_++;
        while (pos_ < src_.size() && is_smt_symbol_char(static_cast<unsigned char>(src_[pos_]))) {
            ++pos_;
        }
        tok.kind = TokKind::Keyword;
        tok.text = std::string(src_.substr(start, pos_ - start));
        return tok;
    }

    // Hex / Binary literals #x..., #b...
    if (c == '#' && pos_ + 1 < src_.size()) {
        char n = src_[pos_ + 1];
        if (n == 'x' || n == 'X') {
            size_t start = pos_;
            pos_ += 2;
            while (pos_ < src_.size() && std::isxdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
            tok.kind = TokKind::Hex;
            tok.text = std::string(src_.substr(start, pos_ - start));
            return tok;
        }
        if (n == 'b' || n == 'B') {
            size_t start = pos_;
            pos_ += 2;
            while (pos_ < src_.size() && (src_[pos_] == '0' || src_[pos_] == '1')) ++pos_;
            tok.kind = TokKind::Binary;
            tok.text = std::string(src_.substr(start, pos_ - start));
            return tok;
        }
        if (n == 'f' || n == 'F') {
            size_t start = pos_;
            pos_ += 2;
            if (pos_ < src_.size() && src_[pos_] == '-') ++pos_;
            size_t val_start = pos_;
            while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
            if (pos_ == val_start || pos_ >= src_.size() || (src_[pos_] != 'm' && src_[pos_] != 'M')) {
                throw SMTLIBException("Malformed finite field literal at line " + std::to_string(tok.line));
            }
            ++pos_;
            size_t mod_start = pos_;
            while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
            if (pos_ == mod_start) {
                throw SMTLIBException("Malformed finite field literal modulus at line " + std::to_string(tok.line));
            }
            tok.kind = TokKind::FiniteField;
            tok.text = std::string(src_.substr(start, pos_ - start));
            return tok;
        }
    }

    // Numeral / Decimal
    if (std::isdigit(static_cast<unsigned char>(c))) {
        size_t start = pos_;
        while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
        if (pos_ < src_.size() && src_[pos_] == '.') {
            ++pos_;
            while (pos_ < src_.size() && std::isdigit(static_cast<unsigned char>(src_[pos_]))) ++pos_;
            tok.kind = TokKind::Decimal;
            tok.text = std::string(src_.substr(start, pos_ - start));
            return tok;
        }
        tok.kind = TokKind::Numeral;
        tok.text = std::string(src_.substr(start, pos_ - start));
        return tok;
    }

    // Simple symbol
    if (is_smt_symbol_char(static_cast<unsigned char>(c))) {
        size_t start = pos_;
        while (pos_ < src_.size() && is_smt_symbol_char(static_cast<unsigned char>(src_[pos_]))) ++pos_;
        tok.kind = TokKind::Symbol;
        tok.text = std::string(src_.substr(start, pos_ - start));
        return tok;
    }

    ++pos_;
    throw SMTLIBException(std::string("Unexpected character '") + c + "' at line " + std::to_string(tok.line));
}

// === Parser ===

SMTLIB2Parser::SMTLIB2Parser(Script& script, OptionMap& options, std::ostream& out)
    : script_(script), options_(options), default_out_(out) {}

std::ostream& SMTLIB2Parser::out_stream() {
    if (options_.regular_output_channel() == "stderr") return std::cerr;
    return default_out_;
}

void SMTLIB2Parser::print_success() {
    if (options_.print_success()) {
        out_stream() << "success\n";
        out_stream().flush();
    }
}

void SMTLIB2Parser::print_error(const std::string& msg) {
    had_error_ = true;
    std::string escaped;
    for (char c : msg) {
        if (c == '"') escaped.push_back('"');
        if (c == '\n' || c == '\r') escaped.push_back(' ');
        else escaped.push_back(c);
    }
    out_stream() << "(error \"" << escaped << "\")\n";
    out_stream().flush();
}

void SMTLIB2Parser::print_unsupported() {
    out_stream() << "unsupported\n";
    out_stream().flush();
}

void SMTLIB2Parser::expect(Lexer& lex, TokKind k, const char* what) {
    Token t = lex.next();
    if (t.kind != k) {
        throw SMTLIBException(std::string("Expected ") + what + ", got '" + t.text +
                              "' at line " + std::to_string(t.line));
    }
}

std::string SMTLIB2Parser::expect_symbol(Lexer& lex, const char* what) {
    Token t = lex.next();
    if (t.kind != TokKind::Symbol) {
        throw SMTLIBException(std::string("Expected ") + what + ", got '" + t.text +
                              "' at line " + std::to_string(t.line));
    }
    return t.text;
}

void SMTLIB2Parser::push_var_scope() { scope_vars_.emplace_back(); }
void SMTLIB2Parser::pop_var_scope() {
    auto& names = scope_vars_.back();
    for (auto it = names.rbegin(); it != names.rend(); ++it) {
        auto bit = var_bindings_.find(*it);
        if (bit != var_bindings_.end()) {
            bit->second.pop_back();
            if (bit->second.empty()) var_bindings_.erase(bit);
        }
    }
    scope_vars_.pop_back();
}
void SMTLIB2Parser::bind_var(const std::string& name, Term* t) {
    var_bindings_[name].push_back(t);
    scope_vars_.back().push_back(name);
}

Term* SMTLIB2Parser::lookup_local_var(const std::string& name) const {
    auto it = var_bindings_.find(name);
    if (it != var_bindings_.end() && !it->second.empty()) return it->second.back();
    return nullptr;
}

int SMTLIB2Parser::parse_stream(std::istream& in, const std::string& filename) {
    if (filename == "<stdin>") {
        // Incremental command-by-command reading so interactive SMT-LIB 2 pipes work without EOF.
        std::string cmd;
        int depth = 0;
        bool in_str = false;
        bool in_quoted = false;
        bool in_comment = false;
        char ch = 0;
        while (!exited_ && in.get(ch)) {
            if (in_comment) {
                cmd.push_back(ch);
                if (ch == '\n') in_comment = false;
                continue;
            }
            if (in_str) {
                cmd.push_back(ch);
                if (ch == '"') {
                    if (in.peek() == '"') {
                        cmd.push_back(static_cast<char>(in.get()));
                    } else {
                        in_str = false;
                    }
                }
                continue;
            }
            if (in_quoted) {
                cmd.push_back(ch);
                if (ch == '|') in_quoted = false;
                continue;
            }
            if (ch == ';') {
                in_comment = true;
                cmd.push_back(ch);
                continue;
            }
            if (ch == '"') {
                in_str = true;
                cmd.push_back(ch);
                continue;
            }
            if (ch == '|') {
                in_quoted = true;
                cmd.push_back(ch);
                continue;
            }
            if (ch == '(') {
                ++depth;
                cmd.push_back(ch);
                continue;
            }
            if (ch == ')') {
                cmd.push_back(ch);
                if (depth > 0) --depth;
                if (depth == 0) {
                    int rc = parse_string(cmd, filename);
                    cmd.clear();
                    if (rc != 0 && !options_.continue_on_error()) return rc;
                }
                continue;
            }
            if (depth > 0 || !std::isspace(static_cast<unsigned char>(ch))) {
                cmd.push_back(ch);
            }
        }
        if (!exited_ && !cmd.empty()) {
            bool has_non_ws = false;
            for (char c : cmd) {
                if (!std::isspace(static_cast<unsigned char>(c))) { has_non_ws = true; break; }
            }
            if (has_non_ws) return parse_string(cmd, filename);
        }
        return (had_error_ && !options_.continue_on_error()) ? 1 : 0;
    }
    std::ostringstream ss;
    ss << in.rdbuf();
    std::string content = ss.str();
    std::filesystem::path p(filename);
    if (p.has_parent_path()) current_dir_ = p.parent_path().string();
    return parse_string(content, filename);
}

int SMTLIB2Parser::parse_file(const std::string& filename) {
    std::ifstream ifs(filename);
    if (!ifs.is_open()) {
        print_error("Cannot open file: " + filename);
        return 1;
    }
    std::filesystem::path p(filename);
    std::string old_dir = current_dir_;
    if (p.has_parent_path()) current_dir_ = p.parent_path().string();
    std::ostringstream ss;
    ss << ifs.rdbuf();
    int rc = parse_string(ss.str(), filename);
    current_dir_ = old_dir;
    return rc;
}

int SMTLIB2Parser::parse_string(const std::string& content, const std::string& name) {
    Lexer lex(content);
    run_lexer(lex, name);
    return (had_error_ && !options_.continue_on_error()) ? 1 : 0;
}

Term* SMTLIB2Parser::parse_term_from_string(const std::string& content) {
    Lexer lex(content);
    return parse_term(lex);
}

void SMTLIB2Parser::run_lexer(Lexer& lex, const std::string& /*filename*/) {
    while (!exited_) {
        try {
            Token t = lex.peek();
            if (t.kind == TokKind::Eof) break;
            if (t.kind != TokKind::LParen) {
                lex.next(); // consume unexpected token so continue-on-error always makes progress
                throw SMTLIBException("Expected '(' to start command at line " + std::to_string(t.line));
            }
            lex.reset_depth();
            lex.next(); // consume '('
            Token cmd = lex.next();
            if (cmd.kind != TokKind::Symbol) {
                throw SMTLIBException("Expected command name at line " + std::to_string(cmd.line));
            }
            const std::string& c = cmd.text;

            if (c == "exit") {
                expect(lex, TokKind::RParen, "')'");
                script_.exit();
                exited_ = true;
                print_success();
            } else if (c == "set-logic") {
                std::string logic = expect_symbol(lex, "logic name");
                expect(lex, TokKind::RParen, "')'");
                script_.set_logic(logic);
                print_success();
            } else if (c == "set-option") {
                Token kw = lex.next();
                if (kw.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected option keyword at line " + std::to_string(kw.line));
                }
                std::string val = parse_attr_value_string(lex);
                expect(lex, TokKind::RParen, "')'");
                try {
                    script_.set_option(kw.text, val);
                    print_success();
                } catch (const UnsupportedOperationException&) {
                    print_unsupported();
                }
            } else if (c == "get-option") {
                Token kw = lex.next();
                if (kw.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected option keyword at line " + std::to_string(kw.line));
                }
                expect(lex, TokKind::RParen, "')'");
                try {
                    OptionValue v = script_.get_option(kw.text);
                    if (std::holds_alternative<bool>(v)) out_stream() << (std::get<bool>(v) ? "true\n" : "false\n");
                    else if (std::holds_alternative<int64_t>(v)) out_stream() << std::get<int64_t>(v) << "\n";
                    else if (std::holds_alternative<double>(v)) out_stream() << std::get<double>(v) << "\n";
                    else out_stream() << std::get<std::string>(v) << "\n";
                    out_stream().flush();
                } catch (const UnsupportedOperationException&) {
                    print_unsupported();
                }
            } else if (c == "set-info") {
                Token kw = lex.next();
                if (kw.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected info keyword at line " + std::to_string(kw.line));
                }
                std::string val = parse_attr_value_string(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.set_info(kw.text, val);
                print_success();
            } else if (c == "get-info") {
                Token kw = lex.next();
                if (kw.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected info keyword at line " + std::to_string(kw.line));
                }
                expect(lex, TokKind::RParen, "')'");
                std::string info = script_.get_info(kw.text);
                if (info == "unsupported") {
                    print_unsupported();
                } else {
                    out_stream() << "(" << kw.text << " " << info << ")\n";
                    out_stream().flush();
                }
            } else if (c == "declare-sort") {
                std::string name = expect_symbol(lex, "sort name");
                Token ar = lex.next();
                if (ar.kind != TokKind::Numeral) {
                    throw SMTLIBException("Expected sort arity numeral at line " + std::to_string(ar.line));
                }
                uint32_t arity = static_cast<uint32_t>(std::stoul(ar.text));
                expect(lex, TokKind::RParen, "')'");
                script_.declare_sort(name, arity);
                print_success();
            } else if (c == "define-sort") {
                std::string name = expect_symbol(lex, "sort name");
                expect(lex, TokKind::LParen, "'('");
                std::unordered_map<std::string, Sort*> sp;
                std::vector<Sort*> params;
                while (lex.peek().kind != TokKind::RParen) {
                    std::string pn = expect_symbol(lex, "sort parameter");
                    Sort* sv = script_.theory().create_sort_variable(pn, static_cast<uint32_t>(params.size()));
                    sp[pn] = sv;
                    params.push_back(sv);
                }
                expect(lex, TokKind::RParen, "')'");
                Sort* def = parse_sort(lex, sp);
                expect(lex, TokKind::RParen, "')'");
                script_.define_sort(name, params, def);
                print_success();
            } else if (c == "declare-datatype") {
                if (options_.strict_logic_check() && script_.theory().has_logic() &&
                    !script_.theory().logic().is_datatype()) {
                    throw SMTLIBException("Datatype declarations are not allowed in logic " +
                                          script_.theory().logic().name());
                }
                std::string dt_name = expect_symbol(lex, "datatype name");
                // Peek (par (...) ...) to determine arity before pre-declaring for recursive refs
                uint32_t dt_arity = 0;
                if (lex.peek().kind == TokKind::LParen) {
                    Lexer probe = lex;
                    probe.next();
                    if (probe.peek().kind == TokKind::Symbol && probe.peek().text == "par") {
                        probe.next();
                        if (probe.peek().kind == TokKind::LParen) {
                            probe.next();
                            while (probe.peek().kind != TokKind::RParen && probe.peek().kind != TokKind::Eof) {
                                probe.next();
                                ++dt_arity;
                            }
                        }
                    }
                }
                SortSymbol* dsym = script_.theory().declare_datatype_symbol(dt_name, dt_arity);
                std::unordered_map<std::string, Sort*> sp;
                std::vector<Sort*> params;
                if (lex.peek().kind == TokKind::LParen) {
                    // Look ahead: could be (par (...) (...)) or ((ctor ...) ...)
                    lex.next();
                    if (lex.peek().kind == TokKind::Symbol && lex.peek().text == "par") {
                        lex.next();
                        expect(lex, TokKind::LParen, "'('");
                        while (lex.peek().kind != TokKind::RParen) {
                            std::string pn = expect_symbol(lex, "sort parameter");
                            Sort* sv = script_.theory().create_sort_variable(pn, static_cast<uint32_t>(params.size()));
                            sp[pn] = sv;
                            params.push_back(sv);
                        }
                        expect(lex, TokKind::RParen, "')'");
                        expect(lex, TokKind::LParen, "'('");
                    }
                    std::vector<DataTypeConstructor> ctors;
                    while (lex.peek().kind != TokKind::RParen) {
                        expect(lex, TokKind::LParen, "'('");
                        DataTypeConstructor dc;
                        dc.name = script_.theory().intern_string(expect_symbol(lex, "constructor name"));
                        while (lex.peek().kind != TokKind::RParen) {
                            expect(lex, TokKind::LParen, "'('");
                            dc.selectors.push_back(script_.theory().intern_string(expect_symbol(lex, "selector name")));
                            dc.selector_sorts.push_back(parse_sort(lex, sp));
                            expect(lex, TokKind::RParen, "')'");
                        }
                        expect(lex, TokKind::RParen, "')'");
                        ctors.push_back(std::move(dc));
                    }
                    expect(lex, TokKind::RParen, "')'");
                    if (!params.empty()) {
                        // Update arity not needed if we re-declare? Just register directly.
                        expect(lex, TokKind::RParen, "')'");
                    }
                    script_.theory().register_datatype_constructors(dsym, params, std::move(ctors));
                }
                expect(lex, TokKind::RParen, "')'");
                print_success();
            } else if (c == "declare-datatypes") {
                if (options_.strict_logic_check() && script_.theory().has_logic() &&
                    !script_.theory().logic().is_datatype()) {
                    throw SMTLIBException("Datatype declarations are not allowed in logic " +
                                          script_.theory().logic().name());
                }
                expect(lex, TokKind::LParen, "'('");
                std::vector<std::pair<std::string, uint32_t>> headers;
                while (lex.peek().kind != TokKind::RParen) {
                    expect(lex, TokKind::LParen, "'('");
                    std::string dn = expect_symbol(lex, "datatype name");
                    Token ar = lex.next();
                    if (ar.kind != TokKind::Numeral) throw SMTLIBException("Expected datatype arity");
                    headers.emplace_back(std::move(dn), static_cast<uint32_t>(std::stoul(ar.text)));
                    expect(lex, TokKind::RParen, "')'");
                }
                expect(lex, TokKind::RParen, "')'");
                // Pre-declare all mutually recursive datatype symbols
                std::vector<SortSymbol*> dsyms;
                for (auto& [dn, ar] : headers) {
                    dsyms.push_back(script_.theory().declare_datatype_symbol(dn, ar));
                }
                expect(lex, TokKind::LParen, "'('");
                for (size_t i = 0; i < headers.size(); ++i) {
                    std::unordered_map<std::string, Sort*> sp;
                    std::vector<Sort*> params;
                    expect(lex, TokKind::LParen, "'('");
                    if (lex.peek().kind == TokKind::Symbol && lex.peek().text == "par") {
                        lex.next();
                        expect(lex, TokKind::LParen, "'('");
                        while (lex.peek().kind != TokKind::RParen) {
                            std::string pn = expect_symbol(lex, "sort parameter");
                            Sort* sv = script_.theory().create_sort_variable(pn, static_cast<uint32_t>(params.size()));
                            sp[pn] = sv;
                            params.push_back(sv);
                        }
                        expect(lex, TokKind::RParen, "')'");
                        expect(lex, TokKind::LParen, "'('");
                    }
                    std::vector<DataTypeConstructor> ctors;
                    while (lex.peek().kind != TokKind::RParen) {
                        expect(lex, TokKind::LParen, "'('");
                        DataTypeConstructor dc;
                        dc.name = script_.theory().intern_string(expect_symbol(lex, "constructor name"));
                        while (lex.peek().kind != TokKind::RParen) {
                            expect(lex, TokKind::LParen, "'('");
                            dc.selectors.push_back(script_.theory().intern_string(expect_symbol(lex, "selector name")));
                            dc.selector_sorts.push_back(parse_sort(lex, sp));
                            expect(lex, TokKind::RParen, "')'");
                        }
                        expect(lex, TokKind::RParen, "')'");
                        ctors.push_back(std::move(dc));
                    }
                    expect(lex, TokKind::RParen, "')'");
                    if (!params.empty()) expect(lex, TokKind::RParen, "')'");
                    script_.theory().register_datatype_constructors(dsyms[i], params, std::move(ctors));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                print_success();
            } else if (c == "declare-fun") {
                std::string name = expect_symbol(lex, "function name");
                expect(lex, TokKind::LParen, "'('");
                std::vector<Sort*> ps;
                while (lex.peek().kind != TokKind::RParen) {
                    ps.push_back(parse_sort(lex, {}));
                }
                expect(lex, TokKind::RParen, "')'");
                Sort* ret = parse_sort(lex, {});
                expect(lex, TokKind::RParen, "')'");
                script_.declare_fun(name, ps, ret);
                print_success();
            } else if (c == "declare-const") {
                std::string name = expect_symbol(lex, "constant name");
                Sort* ret = parse_sort(lex, {});
                expect(lex, TokKind::RParen, "')'");
                script_.declare_fun(name, {}, ret);
                print_success();
            } else if (c == "define-const") {
                std::string name = expect_symbol(lex, "constant name");
                Sort* ret = parse_sort(lex, {});
                Term* body = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.define_fun(name, {}, ret, body);
                print_success();
            } else if (c == "define-fun") {
                std::string name = expect_symbol(lex, "function name");
                auto vars = parse_sorted_var_list(lex);
                Sort* ret = parse_sort(lex, {});
                push_var_scope();
                for (TermVariable* v : vars) bind_var(std::string(v->name()), v);
                Term* body = parse_term(lex);
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                script_.define_fun(name, vars, ret, body);
                print_success();
            } else if (c == "define-fun-rec") {
                std::string name = expect_symbol(lex, "function name");
                auto vars = parse_sorted_var_list(lex);
                Sort* ret = parse_sort(lex, {});
                std::vector<Sort*> arg_sorts;
                arg_sorts.reserve(vars.size());
                for (TermVariable* v : vars) arg_sorts.push_back(v->sort());
                script_.declare_fun(name, arg_sorts, ret);
                FunctionSymbol* fn = script_.theory().get_function_with_result(name, {}, ret, arg_sorts);
                push_var_scope();
                for (TermVariable* v : vars) bind_var(std::string(v->name()), v);
                Term* body = parse_term(lex);
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                std::vector<Term*> args(vars.begin(), vars.end());
                Term* lhs = args.empty() ? script_.theory().term(fn) : script_.theory().term(fn, args);
                Term* eq = script_.theory().mk_eq(lhs, body);
                script_.assert_term(vars.empty() ? eq : script_.theory().forall(vars, eq));
                print_success();
            } else if (c == "define-funs-rec") {
                expect(lex, TokKind::LParen, "'('");
                struct RecDecl {
                    FunctionSymbol* fn = nullptr;
                    std::vector<TermVariable*> vars;
                };
                std::vector<RecDecl> decls;
                while (lex.peek().kind != TokKind::RParen) {
                    expect(lex, TokKind::LParen, "'('");
                    std::string name = expect_symbol(lex, "function name");
                    auto vars = parse_sorted_var_list(lex);
                    Sort* ret = parse_sort(lex, {});
                    expect(lex, TokKind::RParen, "')'");
                    std::vector<Sort*> arg_sorts;
                    arg_sorts.reserve(vars.size());
                    for (TermVariable* v : vars) arg_sorts.push_back(v->sort());
                    script_.declare_fun(name, arg_sorts, ret);
                    FunctionSymbol* fn = script_.theory().get_function_with_result(name, {}, ret, arg_sorts);
                    decls.push_back({fn, std::move(vars)});
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::LParen, "'('");
                for (const auto& d : decls) {
                    push_var_scope();
                    for (TermVariable* v : d.vars) bind_var(std::string(v->name()), v);
                    Term* body = parse_term(lex);
                    pop_var_scope();
                    std::vector<Term*> args(d.vars.begin(), d.vars.end());
                    Term* lhs = args.empty() ? script_.theory().term(d.fn) : script_.theory().term(d.fn, args);
                    Term* eq = script_.theory().mk_eq(lhs, body);
                    script_.assert_term(d.vars.empty() ? eq : script_.theory().forall(d.vars, eq));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                print_success();
            } else if (c == "push") {
                uint32_t levels = 1;
                if (lex.peek().kind == TokKind::Numeral) {
                    levels = static_cast<uint32_t>(std::stoul(lex.next().text));
                }
                expect(lex, TokKind::RParen, "')'");
                script_.push(levels);
                print_success();
            } else if (c == "pop") {
                uint32_t levels = 1;
                if (lex.peek().kind == TokKind::Numeral) {
                    levels = static_cast<uint32_t>(std::stoul(lex.next().text));
                }
                expect(lex, TokKind::RParen, "')'");
                script_.pop(levels);
                print_success();
            } else if (c == "assert") {
                Term* t = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.assert_term(t);
                print_success();
            } else if (c == "check-sat") {
                expect(lex, TokKind::RParen, "')'");
                LBool res = script_.check_sat();
                out_stream() << lbool_to_string(res) << "\n";
                out_stream().flush();
            } else if (c == "check-sat-assuming") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> assump;
                while (lex.peek().kind != TokKind::RParen) {
                    assump.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                LBool res = script_.check_sat_assuming(assump);
                out_stream() << lbool_to_string(res) << "\n";
                out_stream().flush();
            } else if (c == "check-allsat") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> preds;
                while (lex.peek().kind != TokKind::RParen) {
                    preds.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                auto models = script_.check_all_sat(preds);
                out_stream() << "(";
                for (size_t i = 0; i < models.size(); ++i) {
                    if (i > 0) out_stream() << " ";
                    out_stream() << "(";
                    for (size_t j = 0; j < models[i].size(); ++j) {
                        if (j > 0) out_stream() << " ";
                        out_stream() << print_term::format_term(models[i][j], options_.print_terms_cse());
                    }
                    out_stream() << ")";
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "find-implied-equality") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> x, y;
                while (lex.peek().kind != TokKind::RParen) x.push_back(parse_term(lex));
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::LParen, "'('");
                while (lex.peek().kind != TokKind::RParen) y.push_back(parse_term(lex));
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                auto eqs = script_.find_implied_equality(x, y);
                out_stream() << "(";
                for (size_t i = 0; i < eqs.size(); ++i) {
                    if (i > 0) out_stream() << " ";
                    out_stream() << "(";
                    for (size_t j = 0; j < eqs[i].size(); ++j) {
                        if (j > 0) out_stream() << " ";
                        out_stream() << print_term::format_term(eqs[i][j], options_.print_terms_cse());
                    }
                    out_stream() << ")";
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "get-assertions") {
                expect(lex, TokKind::RParen, "')'");
                auto as = script_.get_assertions();
                out_stream() << "(";
                for (size_t i = 0; i < as.size(); ++i) {
                    if (i > 0) out_stream() << "\n ";
                    out_stream() << print_term::format_term(as[i], options_.print_terms_cse());
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "get-proof") {
                expect(lex, TokKind::RParen, "')'");
                if (options_.proof_format() == "alethe") {
                    std::string alethe = script_.get_proof_string();
                    out_stream() << alethe;
                    if (!alethe.empty() && alethe.back() != '\n') out_stream() << "\n";
                } else {
                    Term* proof = script_.get_proof();
                    out_stream() << print_term::format_term(proof, options_.print_terms_cse()) << "\n";
                }
                out_stream().flush();
            } else if (c == "get-unsat-core") {
                expect(lex, TokKind::RParen, "')'");
                auto core = script_.get_unsat_core();
                out_stream() << "(";
                for (size_t i = 0; i < core.size(); ++i) {
                    if (i > 0) out_stream() << " ";
                    out_stream() << print_term::format_term(core[i], false);
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "get-unsat-assumptions") {
                expect(lex, TokKind::RParen, "')'");
                auto ua = script_.get_unsat_assumptions();
                out_stream() << "(";
                for (size_t i = 0; i < ua.size(); ++i) {
                    if (i > 0) out_stream() << " ";
                    out_stream() << print_term::format_term(ua[i], false);
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "get-value") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> ts;
                while (lex.peek().kind != TokKind::RParen) {
                    ts.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                auto vals = script_.get_value(ts);
                out_stream() << "(";
                for (size_t i = 0; i < vals.size(); ++i) {
                    if (i > 0) out_stream() << "\n ";
                    out_stream() << "(" << print_term::format_term(vals[i].term, options_.print_terms_cse())
                                 << " " << print_term::format_term(vals[i].value, options_.print_terms_cse()) << ")";
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "get-assignment") {
                expect(lex, TokKind::RParen, "')'");
                auto as = script_.get_assignment();
                out_stream() << "(";
                for (size_t i = 0; i < as.size(); ++i) {
                    if (i > 0) out_stream() << "\n ";
                    out_stream() << "(" << print_term::quote_identifier(as[i].first)
                                 << " " << (as[i].second ? "true" : "false") << ")";
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "get-model") {
                expect(lex, TokKind::RParen, "')'");
                out_stream() << script_.get_model_string() << "\n";
                out_stream().flush();
            } else if (c == "get-interpolants") {
                std::vector<Term*> partition;
                std::vector<int> start_of_subtree;
                while (lex.peek().kind != TokKind::RParen) {
                    parse_partition_node(lex, partition, start_of_subtree, 0);
                }
                expect(lex, TokKind::RParen, "')'");
                auto itps = script_.get_interpolants(partition, start_of_subtree);
                out_stream() << "(";
                for (size_t i = 0; i < itps.size(); ++i) {
                    if (i > 0) out_stream() << "\n ";
                    out_stream() << print_term::format_term(itps[i], options_.print_terms_cse());
                }
                out_stream() << ")\n";
                out_stream().flush();
            } else if (c == "simplify") {
                Term* t = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                Term* s = script_.simplify(t);
                out_stream() << print_term::format_term(s, options_.print_terms_cse()) << "\n";
                out_stream().flush();
            } else if (c == "echo") {
                Token str = lex.next();
                if (str.kind != TokKind::String) throw SMTLIBException("Expected string for echo");
                expect(lex, TokKind::RParen, "')'");
                std::string msg = script_.echo(str.text);
                out_stream() << print_term::quote_string(msg) << "\n";
                out_stream().flush();
            } else if (c == "include") {
                Token str = lex.next();
                if (str.kind != TokKind::String) throw SMTLIBException("Expected string filename for include");
                expect(lex, TokKind::RParen, "')'");
                std::filesystem::path ip(str.text);
                if (ip.is_relative() && !current_dir_.empty()) {
                    ip = std::filesystem::path(current_dir_) / ip;
                }
                parse_file(ip.string());
            } else if (c == "reset") {
                expect(lex, TokKind::RParen, "')'");
                script_.reset();
                print_success();
            } else if (c == "reset-assertions") {
                expect(lex, TokKind::RParen, "')'");
                script_.reset_assertions();
                print_success();
            } else if (c == "timed") {
                // (timed <cmd>)
                auto t0 = std::chrono::steady_clock::now();
                // Re-parse inner command by balancing parens
                SExpr inner = parse_sexpr(lex);
                expect(lex, TokKind::RParen, "')'");
                parse_string(inner.to_string(), "<timed>");
                auto t1 = std::chrono::steady_clock::now();
                double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
                options_.logger().info("Time: " + std::to_string(ms) + " ms");
            } else {
                // Skip remaining sexpr and report unsupported
                int depth = 1;
                while (depth > 0) {
                    Token st = lex.next();
                    if (st.kind == TokKind::Eof) break;
                    if (st.kind == TokKind::LParen) ++depth;
                    else if (st.kind == TokKind::RParen) --depth;
                }
                print_error("Unsupported command: " + c);
            }
        } catch (const SMTLIBException& ex) {
            print_error(ex.what());
            if (!options_.continue_on_error()) break;
            lex.skip_to_sync();
        } catch (const UnsupportedOperationException&) {
            print_unsupported();
        } catch (const std::exception& ex) {
            print_error(ex.what());
            if (!options_.continue_on_error()) break;
            lex.skip_to_sync();
        }
    }
}

void SMTLIB2Parser::parse_partition_node(Lexer& lex, std::vector<Term*>& partition,
                                         std::vector<int>& start_of_subtree, int current_sub_start) {
    Token t = lex.peek();
    if (t.kind == TokKind::LParen) {
        Lexer probe = lex;
        probe.next(); // '('
        Token first = probe.peek();
        bool is_subtree = false;
        if (first.kind == TokKind::LParen) {
            probe.next();
            Token inner = probe.peek();
            if (!(inner.kind == TokKind::Symbol && (inner.text == "_" || inner.text == "as"))) {
                is_subtree = true;
            }
        } else if (first.kind == TokKind::Symbol) {
            const std::string& fn = first.text;
            if (script_.lookup_named_term(fn) != nullptr &&
                script_.theory().lookup_declared_fun(fn) == nullptr) {
                is_subtree = true;
            }
        }
        if (is_subtree) {
            int sub_start = static_cast<int>(partition.size());
            lex.next(); // consume '('
            while (lex.peek().kind != TokKind::RParen) {
                parse_partition_node(lex, partition, start_of_subtree, sub_start);
            }
            expect(lex, TokKind::RParen, "')'");
            if (!start_of_subtree.empty() && static_cast<int>(partition.size()) > sub_start) {
                start_of_subtree.back() = sub_start;
            }
            return;
        }
    }
    Term* p = parse_term(lex);
    partition.push_back(p);
    start_of_subtree.push_back(current_sub_start);
}

void SMTLIB2Parser::parse_identifier(Lexer& lex, std::string& name, std::vector<std::string>& indices) {
    indices.clear();
    if (lex.peek().kind == TokKind::LParen) {
        lex.next(); // '('
        Token u = lex.next();
        if (u.kind != TokKind::Symbol || u.text != "_") {
            throw SMTLIBException("Expected '_' in indexed identifier at line " + std::to_string(u.line));
        }
        name = expect_symbol(lex, "indexed symbol name");
        while (lex.peek().kind != TokKind::RParen) {
            Token idx = lex.next();
            if (idx.kind != TokKind::Numeral && idx.kind != TokKind::Symbol) {
                throw SMTLIBException("Expected index numeral or symbol at line " + std::to_string(idx.line));
            }
            indices.push_back(idx.text);
        }
        expect(lex, TokKind::RParen, "')'");
    } else {
        name = expect_symbol(lex, "identifier");
    }
}

void SMTLIB2Parser::parse_qual_identifier(Lexer& lex, std::string& name,
                                          std::vector<std::string>& indices, Sort*& as_sort) {
    as_sort = nullptr;
    if (lex.peek().kind == TokKind::LParen) {
        Lexer probe = lex;
        probe.next(); // '('
        Token first = probe.peek();
        if (first.kind == TokKind::Symbol && first.text == "as") {
            lex.next(); // '('
            lex.next(); // 'as'
            parse_identifier(lex, name, indices);
            as_sort = parse_sort(lex, {});
            expect(lex, TokKind::RParen, "')'");
            return;
        }
    }
    parse_identifier(lex, name, indices);
}

Sort* SMTLIB2Parser::parse_sort(Lexer& lex, const std::unordered_map<std::string, Sort*>& sort_params) {
    Token t = lex.peek();
    if (t.kind == TokKind::Symbol) {
        std::string name = lex.next().text;
        return resolve_sort_app(name, {}, {}, sort_params);
    }
    if (t.kind == TokKind::LParen) {
        lex.next(); // '('
        std::string name;
        std::vector<std::string> indices;
        if (lex.peek().kind == TokKind::Symbol && lex.peek().text == "_") {
            lex.next(); // '_'
            name = expect_symbol(lex, "indexed sort name");
            while (lex.peek().kind != TokKind::RParen) {
                Token idx = lex.next();
                indices.push_back(idx.text);
            }
            expect(lex, TokKind::RParen, "')'");
            return resolve_sort_app(name, indices, {}, sort_params);
        }
        parse_identifier(lex, name, indices);
        std::vector<Sort*> args;
        while (lex.peek().kind != TokKind::RParen) {
            args.push_back(parse_sort(lex, sort_params));
        }
        expect(lex, TokKind::RParen, "')'");
        return resolve_sort_app(name, indices, args, sort_params);
    }
    throw SMTLIBException("Expected sort at line " + std::to_string(t.line));
}

Sort* SMTLIB2Parser::resolve_sort_app(const std::string& name,
                                      const std::vector<std::string>& indices,
                                      const std::vector<Sort*>& args,
                                      const std::unordered_map<std::string, Sort*>& sort_params) {
    if (indices.empty() && args.empty()) {
        auto it = sort_params.find(name);
        if (it != sort_params.end()) return it->second;
    }
    if (!script_.theory().has_logic()) {
        script_.set_logic("ALL");
    }
    std::vector<std::string_view> idx_sv(indices.begin(), indices.end());
    return script_.theory().get_sort(name, idx_sv, args);
}

std::vector<TermVariable*> SMTLIB2Parser::parse_sorted_var_list(Lexer& lex,
    const std::unordered_map<std::string, Sort*>& sort_params) {
    expect(lex, TokKind::LParen, "'('");
    std::vector<TermVariable*> vars;
    while (lex.peek().kind != TokKind::RParen) {
        expect(lex, TokKind::LParen, "'('");
        std::string vn = expect_symbol(lex, "variable name");
        Sort* vs = parse_sort(lex, sort_params);
        expect(lex, TokKind::RParen, "')'");
        vars.push_back(script_.theory().create_term_variable(vn, vs));
    }
    expect(lex, TokKind::RParen, "')'");
    return vars;
}

Term* SMTLIB2Parser::parse_term(Lexer& lex) {
    Theory& th = script_.theory();
    // Fully iterative term parser covering applications, let, forall, exists, lambda, match, and '!'.
    struct Frame {
        enum class Kind { App, LetVal, LetBody, QuantBody, LambdaBody, AnnotSub, AnnotPat, MatchScrut, MatchBody };
        Kind kind = Kind::App;
        // App fields
        std::string fname;
        std::vector<std::string> indices;
        Sort* as_sort = nullptr;
        std::vector<Term*> args;
        // Let fields
        std::string cur_var_name;
        std::vector<TermVariable*> vars;
        std::vector<Term*> vals;
        // Quant fields
        int quant = QuantifiedFormula::FORALL;
        // Annot fields
        Term* annot_sub = nullptr;
        std::vector<Annotation> annots;
        std::vector<std::vector<Term*>> patterns;
        std::vector<Term*> cur_pat;
        // Match fields
        Sort* match_dsort = nullptr;
        SortSymbol* match_dsym = nullptr;
        Term* match_scrut = nullptr;
        std::vector<MatchTerm::Case> match_cases;
        MatchTerm::Case cur_case;
    };
    std::vector<Frame> stack;

    auto start_next_match_case = [&](Frame& f) -> bool {
        if (lex.peek().kind == TokKind::RParen) {
            return false;
        }
        expect(lex, TokKind::LParen, "'('");
        f.cur_case = MatchTerm::Case{};
        push_var_scope();
        if (lex.peek().kind == TokKind::LParen) {
            lex.next();
            std::string cname = expect_symbol(lex, "constructor pattern");
            const auto& ctors = f.match_dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == cname) {
                    f.cur_case.constructor = th.instantiate_dt_constructor(f.match_dsym, ci, f.match_dsort->args());
                    break;
                }
            }
            if (!f.cur_case.constructor) throw SMTLIBException("Unknown constructor in match: " + cname);
            size_t idx = 0;
            while (lex.peek().kind != TokKind::RParen) {
                std::string vn = expect_symbol(lex, "pattern variable");
                if (idx >= f.cur_case.constructor->param_sorts().size()) {
                    throw SMTLIBException("Too many arguments for constructor " + cname + " in match");
                }
                Sort* vs = f.cur_case.constructor->param_sorts()[idx++];
                TermVariable* tv = th.create_term_variable(vn, vs);
                f.cur_case.vars.push_back(tv);
                bind_var(vn, tv);
            }
            if (idx != f.cur_case.constructor->param_sorts().size()) {
                throw SMTLIBException("Wrong number of arguments for constructor " + cname + " in match");
            }
            expect(lex, TokKind::RParen, "')'");
        } else {
            std::string pname = expect_symbol(lex, "pattern");
            const auto& ctors = f.match_dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == pname && ctors[ci].selector_sorts.empty()) {
                    f.cur_case.constructor = th.instantiate_dt_constructor(f.match_dsym, ci, f.match_dsort->args());
                    break;
                }
            }
            if (!f.cur_case.constructor) {
                TermVariable* tv = th.create_term_variable(pname, f.match_dsort);
                f.cur_case.vars.push_back(tv);
                bind_var(pname, tv);
            }
        }
        f.kind = Frame::Kind::MatchBody;
        return true;
    };

    // Consume annotation items after `sub` (or after a `:pattern (...)` finishes);
    // returns true if a `:pattern` term must be parsed next, false if the `!` form is complete.
    auto parse_annot_tail = [&](Frame& f, Term*& out_term) -> bool {
        while (lex.peek().kind != TokKind::RParen) {
            Token akw = lex.next();
            if (akw.kind != TokKind::Keyword) {
                throw SMTLIBException("Expected annotation keyword at line " + std::to_string(akw.line));
            }
            Annotation ann;
            ann.key = th.intern_string(akw.text);
            if (akw.text == ":named") {
                std::string n = expect_symbol(lex, "named label");
                ann.value = th.intern_string(n);
                script_.register_named_term(n, f.annot_sub);
                f.annots.push_back(std::move(ann));
            } else if (akw.text == ":pattern") {
                expect(lex, TokKind::LParen, "'('");
                f.cur_pat.clear();
                f.annots.push_back(std::move(ann));
                if (lex.peek().kind == TokKind::RParen) {
                    lex.next();
                    f.annots.back().value = f.cur_pat;
                    f.patterns.push_back(std::move(f.cur_pat));
                    f.cur_pat.clear();
                    continue;
                }
                f.kind = Frame::Kind::AnnotPat;
                return true;
            } else if (lex.peek().kind == TokKind::Keyword || lex.peek().kind == TokKind::RParen) {
                ann.value = std::monostate{};
                f.annots.push_back(std::move(ann));
            } else {
                SExpr sx = parse_sexpr(lex);
                ann.value = th.intern_string(sx.to_string());
                f.annots.push_back(std::move(ann));
            }
        }
        expect(lex, TokKind::RParen, "')'");
        if (!f.patterns.empty()) {
            script_.register_pattern(f.annot_sub, f.patterns);
        }
        out_term = th.annotated_term(f.annots, f.annot_sub);
        return false;
    };

    auto build_parsed_app = [&](std::string_view fname,
                                std::span<const std::string_view> idx_sv,
                                Sort* as_sort,
                                std::span<Term* const> args) -> Term* {
        if (idx_sv.empty() && !as_sort && !th.lookup_declared_fun(fname)) {
            if (args.size() == 1 && args[0]->sort()->is_bitvec_sort()) {
                Term* x = args[0];
                uint32_t w = x->sort()->bitvec_width();
                if (fname == "bvredor") {
                    if (w == 1) return x;
                    return th.mk_ite(th.mk_eq(x, th.bitvec_const(BigInt(0), w)),
                                     th.bitvec_const(BigInt(0), 1), th.bitvec_const(BigInt(1), 1));
                }
                if (fname == "bvredand") {
                    if (w == 1) return x;
                    return th.mk_ite(th.mk_eq(x, th.bitvec_const(BigInt::pow2(w) - BigInt(1), w)),
                                     th.bitvec_const(BigInt(1), 1), th.bitvec_const(BigInt(0), 1));
                }
                if (fname == "bvredxor") {
                    if (w == 1) return x;
                    std::string s0 = "0";
                    std::string_view idx0[2] = {s0, s0};
                    Term* xa[1] = {x};
                    Term* acc = th.term("extract", idx0, nullptr, xa);
                    for (uint32_t bi = 1; bi < w; ++bi) {
                        std::string si = std::to_string(bi);
                        std::string_view idxi[2] = {si, si};
                        Term* b = th.term("extract", idxi, nullptr, xa);
                        Term* pair[2] = {acc, b};
                        acc = th.term("bvxor", {}, nullptr, pair);
                    }
                    return acc;
                }
                if (fname == "bvinc" || fname == "bvdec") {
                    Term* pair[2] = {x, th.bitvec_const(BigInt(1), w)};
                    return th.term(fname == "bvinc" ? "bvadd" : "bvsub", {}, nullptr, pair);
                }
            } else if (args.size() == 2 && args[0]->sort()->is_bitvec_sort() &&
                       args[1]->sort()->is_bitvec_sort() &&
                       (fname == "bvrol" || fname == "bvror")) {
                Term* x = args[0];
                Term* y = args[1];
                uint32_t w = x->sort()->bitvec_width();
                if (w == 1) return x;
                Term* wc = th.bitvec_const(BigInt(w), w);
                Term* yp[2] = {y, wc};
                Term* sh = th.term("bvurem", {}, nullptr, yp);
                Term* sp[2] = {wc, sh};
                Term* rsh = th.term("bvsub", {}, nullptr, sp);
                Term* p1[2] = {x, sh};
                Term* p2[2] = {x, rsh};
                Term* l = th.term(fname == "bvrol" ? "bvshl" : "bvlshr", {}, nullptr, p1);
                Term* r = th.term(fname == "bvrol" ? "bvlshr" : "bvshl", {}, nullptr, p2);
                Term* op[2] = {l, r};
                return th.term("bvor", {}, nullptr, op);
            }
        }
        return th.term(fname, idx_sv, as_sort, args);
    };

    auto finish_term = [&](Term* t) -> Term* {
        while (!stack.empty()) {
            Frame& f = stack.back();
            if (f.kind == Frame::Kind::App) {
                f.args.push_back(t);
                if (lex.peek().kind != TokKind::RParen) return nullptr;
                lex.next(); // consume ')'
                Frame done = std::move(f);
                stack.pop_back();
                std::vector<std::string_view> idx_sv(done.indices.begin(), done.indices.end());
                t = build_parsed_app(done.fname, idx_sv, done.as_sort, done.args);
            } else if (f.kind == Frame::Kind::LetVal) {
                expect(lex, TokKind::RParen, "')'");
                f.vars.push_back(th.create_term_variable(f.cur_var_name, t->sort()));
                f.vals.push_back(t);
                if (lex.peek().kind != TokKind::RParen) {
                    expect(lex, TokKind::LParen, "'('");
                    f.cur_var_name = expect_symbol(lex, "let variable name");
                    return nullptr;
                }
                expect(lex, TokKind::RParen, "')'");
                push_var_scope();
                for (size_t i = 0; i < f.vars.size(); ++i) {
                    bind_var(std::string(f.vars[i]->name()), f.vars[i]);
                }
                f.kind = Frame::Kind::LetBody;
                return nullptr;
            } else if (f.kind == Frame::Kind::LetBody) {
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                Frame done = std::move(f);
                stack.pop_back();
                t = th.let(done.vars, done.vals, t);
            } else if (f.kind == Frame::Kind::QuantBody) {
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                Frame done = std::move(f);
                stack.pop_back();
                t = th.quantified_formula(done.quant, done.vars, t);
            } else if (f.kind == Frame::Kind::LambdaBody) {
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                Frame done = std::move(f);
                stack.pop_back();
                t = th.lambda(done.vars, t);
            } else if (f.kind == Frame::Kind::AnnotSub) {
                f.annot_sub = t;
                if (parse_annot_tail(f, t)) return nullptr;
                stack.pop_back();
            } else if (f.kind == Frame::Kind::AnnotPat) {
                f.cur_pat.push_back(t);
                if (lex.peek().kind != TokKind::RParen) return nullptr;
                lex.next();
                f.annots.back().value = f.cur_pat;
                f.patterns.push_back(std::move(f.cur_pat));
                f.cur_pat.clear();
                if (parse_annot_tail(f, t)) return nullptr;
                stack.pop_back();
            } else if (f.kind == Frame::Kind::MatchScrut) {
                f.match_scrut = t;
                f.match_dsort = t->sort()->real_sort();
                if (!f.match_dsort->is_datatype_sort()) {
                    throw SMTLIBException("match scrutinee must be datatype sort");
                }
                f.match_dsym = f.match_dsort->symbol();
                expect(lex, TokKind::LParen, "'('");
                if (start_next_match_case(f)) return nullptr;
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                Frame done = std::move(f);
                stack.pop_back();
                t = th.match(done.match_scrut, done.match_cases);
            } else { // Frame::Kind::MatchBody
                f.cur_case.body = t;
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                f.match_cases.push_back(std::move(f.cur_case));
                if (start_next_match_case(f)) return nullptr;
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                Frame done = std::move(f);
                stack.pop_back();
                t = th.match(done.match_scrut, done.match_cases);
            }
        }
        return t;
    };

    while (true) {
        Token t = lex.peek();
        Term* leaf = nullptr;
        if (t.kind == TokKind::Numeral) { lex.next(); leaf = th.numeral(t.text); }
        else if (t.kind == TokKind::Decimal) { lex.next(); leaf = th.decimal(t.text); }
        else if (t.kind == TokKind::Hex) { lex.next(); leaf = th.hexadecimal(t.text); }
        else if (t.kind == TokKind::Binary) { lex.next(); leaf = th.binary(t.text); }
        else if (t.kind == TokKind::FiniteField) {
            lex.next();
            std::string_view sv = t.text;
            sv.remove_prefix(2); // "#f"
            size_t mpos = sv.find_first_of("mM");
            BigInt val(sv.substr(0, mpos));
            BigInt p(sv.substr(mpos + 1));
            leaf = th.ff_const(val, p);
        }
        else if (t.kind == TokKind::String) { lex.next(); leaf = th.string_lit(t.text); }
        else if (t.kind == TokKind::Symbol) {
            lex.next();
            if (Term* local = lookup_local_var(t.text)) leaf = local;
            else if (!t.quoted_symbol && t.text == "true") leaf = th.true_term();
            else if (!t.quoted_symbol && t.text == "false") leaf = th.false_term();
            else if (Term* named = script_.lookup_named_term(t.text)) leaf = named;
            else leaf = th.term(t.text);
        } else if (t.kind == TokKind::LParen) {
            Lexer probe = lex;
            probe.next();
            Token first = probe.peek();
            if (first.kind == TokKind::Symbol && !first.quoted_symbol) {
                const std::string& kw = first.text;
                if (kw == "let") {
                    lex.next(); // '('
                    lex.next(); // 'let'
                    expect(lex, TokKind::LParen, "'('");
                    Frame f;
                    f.kind = Frame::Kind::LetVal;
                    if (lex.peek().kind == TokKind::RParen) {
                        lex.next();
                        push_var_scope();
                        f.kind = Frame::Kind::LetBody;
                    } else {
                        expect(lex, TokKind::LParen, "'('");
                        f.cur_var_name = expect_symbol(lex, "let variable name");
                    }
                    stack.push_back(std::move(f));
                    continue;
                }
                if (kw == "forall" || kw == "exists") {
                    lex.next(); // '('
                    lex.next(); // kw
                    Frame f;
                    f.kind = Frame::Kind::QuantBody;
                    f.quant = (kw == "forall") ? QuantifiedFormula::FORALL : QuantifiedFormula::EXISTS;
                    f.vars = parse_sorted_var_list(lex);
                    push_var_scope();
                    for (TermVariable* v : f.vars) bind_var(std::string(v->name()), v);
                    stack.push_back(std::move(f));
                    continue;
                }
                if (kw == "lambda") {
                    lex.next(); // '('
                    lex.next(); // 'lambda'
                    Frame f;
                    f.kind = Frame::Kind::LambdaBody;
                    f.vars = parse_sorted_var_list(lex);
                    push_var_scope();
                    for (TermVariable* v : f.vars) bind_var(std::string(v->name()), v);
                    stack.push_back(std::move(f));
                    continue;
                }
                if (kw == "match") {
                    lex.next(); // '('
                    lex.next(); // 'match'
                    Frame f;
                    f.kind = Frame::Kind::MatchScrut;
                    stack.push_back(std::move(f));
                    continue;
                }
                if (kw == "!") {
                    lex.next(); // '('
                    lex.next(); // '!'
                    Frame f;
                    f.kind = Frame::Kind::AnnotSub;
                    stack.push_back(std::move(f));
                    continue;
                }
                if (kw == "_" || kw == "as") {
                    leaf = parse_term_list_head(lex);
                } else {
                    lex.next(); // '('
                    Frame f;
                    f.kind = Frame::Kind::App;
                    parse_qual_identifier(lex, f.fname, f.indices, f.as_sort);
                    if (lex.peek().kind == TokKind::RParen) {
                        lex.next();
                        std::vector<std::string_view> idx_sv(f.indices.begin(), f.indices.end());
                        leaf = th.term(f.fname, idx_sv, f.as_sort, {});
                    } else {
                        stack.push_back(std::move(f));
                        continue;
                    }
                }
            } else {
                // Qualified head ((_ ...) ...) or ((as ...) ...)
                lex.next(); // '('
                Frame f;
                f.kind = Frame::Kind::App;
                parse_qual_identifier(lex, f.fname, f.indices, f.as_sort);
                if (lex.peek().kind == TokKind::RParen) {
                    lex.next();
                    std::vector<std::string_view> idx_sv(f.indices.begin(), f.indices.end());
                    leaf = th.term(f.fname, idx_sv, f.as_sort, {});
                } else {
                    stack.push_back(std::move(f));
                    continue;
                }
            }
        } else {
            throw SMTLIBException("Unexpected token '" + t.text + "' in term at line " + std::to_string(t.line));
        }

        if (Term* done = finish_term(leaf)) {
            return done;
        }
    }
}

Term* SMTLIB2Parser::parse_term_list_head(Lexer& lex) {
    Theory& th = script_.theory();
    expect(lex, TokKind::LParen, "'('");
    Token first = lex.peek();

    if (first.kind == TokKind::Symbol && !first.quoted_symbol) {
        const std::string& kw = first.text;
        if (kw == "let") {
            lex.next(); // 'let'
            expect(lex, TokKind::LParen, "'('");
            std::vector<TermVariable*> vars;
            std::vector<Term*> vals;
            while (lex.peek().kind != TokKind::RParen) {
                expect(lex, TokKind::LParen, "'('");
                std::string vn = expect_symbol(lex, "let variable name");
                Term* v = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                vars.push_back(th.create_term_variable(vn, v->sort()));
                vals.push_back(v);
            }
            expect(lex, TokKind::RParen, "')'");
            push_var_scope();
            for (size_t i = 0; i < vars.size(); ++i) bind_var(std::string(vars[i]->name()), vars[i]);
            Term* body = parse_term(lex);
            pop_var_scope();
            expect(lex, TokKind::RParen, "')'");
            return th.let(vars, vals, body);
        }
        if (kw == "forall" || kw == "exists") {
            lex.next();
            int quant = (kw == "forall") ? QuantifiedFormula::FORALL : QuantifiedFormula::EXISTS;
            auto vars = parse_sorted_var_list(lex);
            push_var_scope();
            for (TermVariable* v : vars) bind_var(std::string(v->name()), v);
            Term* body = parse_term(lex);
            pop_var_scope();
            expect(lex, TokKind::RParen, "')'");
            return th.quantified_formula(quant, vars, body);
        }
        if (kw == "lambda") {
            lex.next();
            auto vars = parse_sorted_var_list(lex);
            push_var_scope();
            for (TermVariable* v : vars) bind_var(std::string(v->name()), v);
            Term* body = parse_term(lex);
            pop_var_scope();
            expect(lex, TokKind::RParen, "')'");
            return th.lambda(vars, body);
        }
        if (kw == "match") {
            lex.next();
            Term* scrut = parse_term(lex);
            Sort* dsort = scrut->sort()->real_sort();
            if (!dsort->is_datatype_sort()) throw SMTLIBException("match scrutinee must be datatype sort");
            SortSymbol* dsym = dsort->symbol();
            expect(lex, TokKind::LParen, "'('");
            std::vector<MatchTerm::Case> cases;
            while (lex.peek().kind != TokKind::RParen) {
                expect(lex, TokKind::LParen, "'('");
                MatchTerm::Case mc;
                push_var_scope();
                if (lex.peek().kind == TokKind::LParen) {
                    lex.next();
                    std::string cname = expect_symbol(lex, "constructor pattern");
                    const auto& ctors = dsym->dt_constructors();
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        if (ctors[ci].name == cname) {
                            mc.constructor = th.instantiate_dt_constructor(dsym, ci, dsort->args());
                            break;
                        }
                    }
                    if (!mc.constructor) throw SMTLIBException("Unknown constructor in match: " + cname);
                    size_t idx = 0;
                    while (lex.peek().kind != TokKind::RParen) {
                        std::string vn = expect_symbol(lex, "pattern variable");
                        if (idx >= mc.constructor->param_sorts().size()) {
                            throw SMTLIBException("Too many arguments for constructor " + cname + " in match");
                        }
                        Sort* vs = mc.constructor->param_sorts()[idx++];
                        TermVariable* tv = th.create_term_variable(vn, vs);
                        mc.vars.push_back(tv);
                        bind_var(vn, tv);
                    }
                    if (idx != mc.constructor->param_sorts().size()) {
                        throw SMTLIBException("Wrong number of arguments for constructor " + cname + " in match");
                    }
                    expect(lex, TokKind::RParen, "')'");
                } else {
                    std::string pname = expect_symbol(lex, "pattern");
                    const auto& ctors = dsym->dt_constructors();
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        if (ctors[ci].name == pname && ctors[ci].selector_sorts.empty()) {
                            mc.constructor = th.instantiate_dt_constructor(dsym, ci, dsort->args());
                            break;
                        }
                    }
                    if (!mc.constructor) {
                        TermVariable* tv = th.create_term_variable(pname, dsort);
                        mc.vars.push_back(tv);
                        bind_var(pname, tv);
                    }
                }
                mc.body = parse_term(lex);
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                cases.push_back(std::move(mc));
            }
            expect(lex, TokKind::RParen, "')'");
            expect(lex, TokKind::RParen, "')'");
            return th.match(scrut, cases);
        }
        if (kw == "!") {
            lex.next();
            Term* sub = parse_term(lex);
            std::vector<Annotation> annots;
            std::vector<std::vector<Term*>> patterns;
            while (lex.peek().kind != TokKind::RParen) {
                Token akw = lex.next();
                if (akw.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected annotation keyword at line " + std::to_string(akw.line));
                }
                Annotation ann;
                ann.key = th.intern_string(akw.text);
                if (akw.text == ":named") {
                    std::string n = expect_symbol(lex, "named label");
                    ann.value = th.intern_string(n);
                    script_.register_named_term(n, sub);
                } else if (akw.text == ":pattern") {
                    expect(lex, TokKind::LParen, "'('");
                    std::vector<Term*> pat;
                    while (lex.peek().kind != TokKind::RParen) {
                        pat.push_back(parse_term(lex));
                    }
                    expect(lex, TokKind::RParen, "')'");
                    ann.value = pat;
                    patterns.push_back(std::move(pat));
                } else if (lex.peek().kind == TokKind::Keyword || lex.peek().kind == TokKind::RParen) {
                    ann.value = std::monostate{};
                } else {
                    SExpr sx = parse_sexpr(lex);
                    ann.value = th.intern_string(sx.to_string());
                }
                annots.push_back(std::move(ann));
            }
            expect(lex, TokKind::RParen, "')'");
            if (!patterns.empty()) {
                script_.register_pattern(sub, patterns);
            }
            return th.annotated_term(annots, sub);
        }
        if (kw == "_") {
            // Standalone indexed identifier as 0-ary term: (_ bv5 8)
            lex.next(); // '_'
            std::string name = expect_symbol(lex, "indexed symbol name");
            std::vector<std::string> indices;
            while (lex.peek().kind != TokKind::RParen) {
                indices.push_back(lex.next().text);
            }
            expect(lex, TokKind::RParen, "')'");
            std::vector<std::string_view> idx_sv(indices.begin(), indices.end());
            return th.term(name, idx_sv, nullptr, {});
        }
        if (kw == "as") {
            // Standalone (as const (Array Int Int)) or (as nil (List Int))
            lex.next(); // 'as'
            std::string name;
            std::vector<std::string> indices;
            parse_identifier(lex, name, indices);
            Sort* as_sort = parse_sort(lex, {});
            expect(lex, TokKind::RParen, "')'");
            std::vector<std::string_view> idx_sv(indices.begin(), indices.end());
            return th.term(name, idx_sv, as_sort, {});
        }
    }

    // Function application: (qual_identifier term+)
    std::string fname;
    std::vector<std::string> indices;
    Sort* as_sort = nullptr;
    parse_qual_identifier(lex, fname, indices, as_sort);
    std::vector<Term*> args;
    while (lex.peek().kind != TokKind::RParen) {
        args.push_back(parse_term(lex));
    }
    expect(lex, TokKind::RParen, "')'");
    std::vector<std::string_view> idx_sv(indices.begin(), indices.end());
    if (idx_sv.empty() && !as_sort && !th.lookup_declared_fun(fname)) {
        if (args.size() == 1 && args[0]->sort()->is_bitvec_sort() &&
            (fname == "bvredor" || fname == "bvredand" || fname == "bvredxor" ||
             fname == "bvinc" || fname == "bvdec")) {
            Term* x = args[0];
            uint32_t w = x->sort()->bitvec_width();
            if (fname == "bvredor") {
                return w == 1 ? x : th.mk_ite(th.mk_eq(x, th.bitvec_const(BigInt(0), w)),
                                              th.bitvec_const(BigInt(0), 1), th.bitvec_const(BigInt(1), 1));
            }
            if (fname == "bvredand") {
                return w == 1 ? x : th.mk_ite(th.mk_eq(x, th.bitvec_const(BigInt::pow2(w) - BigInt(1), w)),
                                              th.bitvec_const(BigInt(1), 1), th.bitvec_const(BigInt(0), 1));
            }
            if (fname == "bvredxor") {
                if (w == 1) return x;
                std::string s0 = "0";
                std::string_view idx0[2] = {s0, s0};
                Term* xa[1] = {x};
                Term* acc = th.term("extract", idx0, nullptr, xa);
                for (uint32_t bi = 1; bi < w; ++bi) {
                    std::string si = std::to_string(bi);
                    std::string_view idxi[2] = {si, si};
                    Term* b = th.term("extract", idxi, nullptr, xa);
                    Term* pair[2] = {acc, b};
                    acc = th.term("bvxor", {}, nullptr, pair);
                }
                return acc;
            }
            Term* pair[2] = {x, th.bitvec_const(BigInt(1), w)};
            return th.term(fname == "bvinc" ? "bvadd" : "bvsub", {}, nullptr, pair);
        }
    }
    return th.term(fname, idx_sv, as_sort, args);
}

SExpr SMTLIB2Parser::parse_sexpr(Lexer& lex) {
    Token t = lex.next();
    SExpr sx;
    if (t.kind == TokKind::LParen) {
        sx.kind = SExpr::Kind::List;
        while (lex.peek().kind != TokKind::RParen && lex.peek().kind != TokKind::Eof) {
            sx.children.push_back(parse_sexpr(lex));
        }
        expect(lex, TokKind::RParen, "')'");
        return sx;
    }
    if (t.kind == TokKind::String) {
        sx.kind = SExpr::Kind::String;
        sx.text = t.text;
        return sx;
    }
    if (t.kind == TokKind::Keyword) {
        sx.kind = SExpr::Kind::Keyword;
        sx.text = t.text;
        return sx;
    }
    sx.kind = SExpr::Kind::Atom;
    sx.text = t.text;
    return sx;
}

std::string SMTLIB2Parser::parse_attr_value_string(Lexer& lex) {
    Token t = lex.peek();
    if (t.kind == TokKind::String) {
        return lex.next().text;
    }
    return parse_sexpr(lex).to_string();
}

} // namespace helix
