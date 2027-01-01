#include "smtlib2/smtlib2_parser.hpp"
#include "smtlib2/helix_solver.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <chrono>
#include <filesystem>
#include <fstream>
#include <optional>
#include <span>

namespace helix {

namespace {

enum CharFlags : uint8_t {
    CC_NONE   = 0,
    CC_SPACE  = 1 << 0,
    CC_DIGIT  = 1 << 1,
    CC_HEX    = 1 << 2,
    CC_SYMBOL = 1 << 3,
};

constexpr std::array<uint8_t, 256> make_char_table() {
    std::array<uint8_t, 256> t{};
    t[static_cast<unsigned char>(' ')]  |= CC_SPACE;
    t[static_cast<unsigned char>('\t')] |= CC_SPACE;
    t[static_cast<unsigned char>('\r')] |= CC_SPACE;
    t[static_cast<unsigned char>('\f')] |= CC_SPACE;
    t[static_cast<unsigned char>('\n')] |= CC_SPACE;

    for (unsigned char c = '0'; c <= '9'; ++c) {
        t[c] |= static_cast<uint8_t>(CC_DIGIT | CC_HEX | CC_SYMBOL);
    }
    for (unsigned char c = 'a'; c <= 'f'; ++c) {
        t[c] |= static_cast<uint8_t>(CC_HEX | CC_SYMBOL);
    }
    for (unsigned char c = 'g'; c <= 'z'; ++c) {
        t[c] |= CC_SYMBOL;
    }
    for (unsigned char c = 'A'; c <= 'F'; ++c) {
        t[c] |= static_cast<uint8_t>(CC_HEX | CC_SYMBOL);
    }
    for (unsigned char c = 'G'; c <= 'Z'; ++c) {
        t[c] |= CC_SYMBOL;
    }
    const char syms[] = "~!@$%^&*_+-=<>?/.";
    for (char c : syms) {
        if (c != '\0') t[static_cast<unsigned char>(c)] |= CC_SYMBOL;
    }
    return t;
}

constexpr auto kCharTable = make_char_table();

inline bool is_space_char(int c) noexcept {
    return c >= 0 && (kCharTable[static_cast<unsigned char>(c)] & CC_SPACE) != 0;
}

inline bool is_digit_char(int c) noexcept {
    return c >= 0 && (kCharTable[static_cast<unsigned char>(c)] & CC_DIGIT) != 0;
}

inline bool is_hex_char(int c) noexcept {
    return c >= 0 && (kCharTable[static_cast<unsigned char>(c)] & CC_HEX) != 0;
}

inline bool is_smt_symbol_char(int c) noexcept {
    return c >= 0 && (kCharTable[static_cast<unsigned char>(c)] & CC_SYMBOL) != 0;
}

bool sort_alpha_eq(Sort* a, Sort* b) {
    if (!a || !b) return a == b;
    a = a->real_sort();
    b = b->real_sort();
    if (a == b) return true;
    const SortSymbol* sa = a->symbol();
    const SortSymbol* sb = b->symbol();
    if (sa->is_sort_variable() && sb->is_sort_variable()) {
        return sa->sort_var_pos() == sb->sort_var_pos();
    }
    if (sa != sb || a->num_indices() != b->num_indices() || a->num_args() != b->num_args()) {
        return false;
    }
    for (uint32_t i = 0; i < a->num_indices(); ++i) {
        if (a->indices()[i] != b->indices()[i]) return false;
    }
    for (uint32_t i = 0; i < a->num_args(); ++i) {
        if (!sort_alpha_eq(a->args()[i], b->args()[i])) return false;
    }
    return true;
}

bool datatype_def_matches(const SortSymbol* existing,
                          std::span<Sort* const> params,
                          std::span<const DataTypeConstructor> ctors) {
    if (!existing || !existing->is_datatype()) return false;
    if (existing->num_params() != params.size()) return false;
    const auto& ectors = existing->dt_constructors();
    if (ectors.size() != ctors.size()) return false;
    for (size_t i = 0; i < ectors.size(); ++i) {
        if (ectors[i].name != ctors[i].name) return false;
        if (ectors[i].selectors.size() != ctors[i].selectors.size()) return false;
        if (ectors[i].selector_sorts.size() != ctors[i].selector_sorts.size()) return false;
        for (size_t j = 0; j < ectors[i].selectors.size(); ++j) {
            if (ectors[i].selectors[j] != ctors[i].selectors[j]) return false;
            if (!sort_alpha_eq(ectors[i].selector_sorts[j], ctors[i].selector_sorts[j])) return false;
        }
    }
    return true;
}

} // namespace

// === Lexer ===

SMTLIB2Parser::Lexer::Lexer(std::string_view src)
    : data_(src.data()), bpos_(0), bend_(src.size()) {}

SMTLIB2Parser::Lexer::Lexer(std::istream& in, bool interactive)
    : stream_(&in), interactive_(interactive) {
    if (!interactive_) {
        buf_.resize(kStreamBufSize);
        data_ = buf_.data();
    }
}

void SMTLIB2Parser::Lexer::fill_buffer() {
    if (!stream_ || interactive_) {
        at_eof_ = true;
        return;
    }
    stream_->read(buf_.data(), static_cast<std::streamsize>(buf_.size()));
    bend_ = static_cast<size_t>(stream_->gcount());
    bpos_ = 0;
    if (bend_ == 0) {
        at_eof_ = true;
    }
}

int SMTLIB2Parser::Lexer::peek_char() {
    if (have_ch_) return cur_ch_;
    if (at_eof_) return -1;
    if (interactive_) {
        int c = stream_->get();
        if (c == std::char_traits<char>::eof()) {
            at_eof_ = true;
            return -1;
        }
        cur_ch_ = static_cast<unsigned char>(c);
        have_ch_ = true;
        return cur_ch_;
    }
    if (bpos_ >= bend_) {
        fill_buffer();
        if (at_eof_) return -1;
    }
    cur_ch_ = static_cast<unsigned char>(data_[bpos_]);
    have_ch_ = true;
    return cur_ch_;
}

int SMTLIB2Parser::Lexer::consume_char() {
    int c = have_ch_ ? cur_ch_ : peek_char();
    if (c < 0) return -1;
    have_ch_ = false;
    if (!interactive_) {
        ++bpos_;
    }
    if (c == '\n') {
        ++line_;
    }
    return c;
}

void SMTLIB2Parser::Lexer::skip_ws_and_comments() {
    while (true) {
        int c = peek_char();
        if (c < 0) return;
        if (is_space_char(c)) {
            consume_char();
            if (!interactive_) {
                while (bpos_ < bend_) {
                    unsigned char bc = static_cast<unsigned char>(data_[bpos_]);
                    if ((kCharTable[bc] & CC_SPACE) == 0) break;
                    if (bc == '\n') ++line_;
                    ++bpos_;
                }
            }
        } else if (c == ';') {
            consume_char();
            while (true) {
                if (!interactive_) {
                    while (bpos_ < bend_) {
                        unsigned char bc = static_cast<unsigned char>(data_[bpos_]);
                        ++bpos_;
                        if (bc == '\n') {
                            ++line_;
                            goto comment_done;
                        }
                    }
                }
                int cc = consume_char();
                if (cc < 0 || cc == '\n') break;
            }
        comment_done:
            continue;
        } else {
            return;
        }
    }
}

const SMTLIB2Parser::Token& SMTLIB2Parser::Lexer::peek(size_t k) {
    while (count_ <= k) {
        read_token_into(slots_[(head_ + count_) & (kLookaheadCap - 1)]);
        ++count_;
    }
    return slots_[(head_ + k) & (kLookaheadCap - 1)];
}

const SMTLIB2Parser::Token& SMTLIB2Parser::Lexer::next() {
    if (count_ > 0) {
        std::swap(cur_tok_, slots_[head_]);
        head_ = static_cast<uint8_t>((head_ + 1) & (kLookaheadCap - 1));
        --count_;
    } else {
        read_token_into(cur_tok_);
    }
    if (cur_tok_.kind == TokKind::LParen) ++paren_depth_;
    else if (cur_tok_.kind == TokKind::RParen && paren_depth_ > 0) --paren_depth_;
    return cur_tok_;
}

void SMTLIB2Parser::Lexer::skip_to_sync() {
    while (count_ > 0) {
        const Token& tok = slots_[head_];
        if (paren_depth_ == 0 && (tok.kind == TokKind::Eof || tok.kind == TokKind::LParen)) {
            return;
        }
        if (tok.kind == TokKind::LParen) ++paren_depth_;
        else if (tok.kind == TokKind::RParen && paren_depth_ > 0) --paren_depth_;
        head_ = static_cast<uint8_t>((head_ + 1) & (kLookaheadCap - 1));
        --count_;
    }
    head_ = 0;
    while (paren_depth_ > 0) {
        int c = consume_char();
        if (c < 0) break;
        if (c == ';') {
            while (true) {
                int cc = consume_char();
                if (cc < 0 || cc == '\n') break;
            }
        } else if (c == '"') {
            while (true) {
                int sc = consume_char();
                if (sc < 0) break;
                if (sc == '"') {
                    if (peek_char() == '"') consume_char();
                    else break;
                }
            }
        } else if (c == '|') {
            while (true) {
                int qc = consume_char();
                if (qc < 0 || qc == '|') break;
            }
        } else if (c == '(') {
            ++paren_depth_;
        } else if (c == ')') {
            --paren_depth_;
        }
    }
    if (paren_depth_ == 0) {
        while (true) {
            int c = peek_char();
            if (c < 0) break;
            if (is_space_char(c) || c == '\v') {
                consume_char();
            } else if (c == ';') {
                consume_char();
                while (true) {
                    int cc = consume_char();
                    if (cc < 0 || cc == '\n') break;
                }
            } else if (c == '(') {
                break;
            } else {
                consume_char();
            }
        }
    }
}

void SMTLIB2Parser::Lexer::read_token_into(Token& tok) {
    skip_ws_and_comments();
    tok.quoted_symbol = false;
    tok.line = line_;
    tok.text.clear();

    int c = peek_char();
    if (c < 0) {
        tok.kind = TokKind::Eof;
        return;
    }

    if (c == '(') { consume_char(); tok.kind = TokKind::LParen; return; }
    if (c == ')') { consume_char(); tok.kind = TokKind::RParen; return; }

    // Quoted symbol |...|
    if (c == '|') {
        consume_char();
        tok.kind = TokKind::Symbol;
        tok.quoted_symbol = true;
        while (true) {
            if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                size_t start = bpos_;
                while (bpos_ < bend_) {
                    unsigned char bc = static_cast<unsigned char>(data_[bpos_]);
                    if (bc == '|') {
                        tok.text.append(data_ + start, bpos_ - start);
                        ++bpos_;
                        return;
                    }
                    if (bc == '\n') ++line_;
                    ++bpos_;
                }
                tok.text.append(data_ + start, bpos_ - start);
            }
            int ch = consume_char();
            if (ch < 0) {
                throw SMTLIBException("Unterminated quoted symbol at line " + std::to_string(tok.line));
            }
            if (ch == '|') {
                return;
            }
            tok.text.push_back(static_cast<char>(ch));
        }
    }

    // String literal "..." with "" escape
    if (c == '"') {
        consume_char();
        tok.kind = TokKind::String;
        while (true) {
            int ch = consume_char();
            if (ch < 0) {
                throw SMTLIBException("Unterminated string literal at line " + std::to_string(tok.line));
            }
            if (ch == '"') {
                if (peek_char() == '"') {
                    consume_char();
                    tok.text.push_back('"');
                } else {
                    return;
                }
            } else {
                tok.text.push_back(static_cast<char>(ch));
            }
        }
    }

    // Keyword :...
    if (c == ':') {
        consume_char();
        tok.kind = TokKind::Keyword;
        tok.text.push_back(':');
        while (true) {
            if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                size_t start = bpos_;
                while (bpos_ < bend_ && (kCharTable[static_cast<unsigned char>(data_[bpos_])] & CC_SYMBOL)) {
                    ++bpos_;
                }
                tok.text.append(data_ + start, bpos_ - start);
                if (bpos_ < bend_) return;
            }
            int ch = peek_char();
            if (!is_smt_symbol_char(ch)) return;
            tok.text.push_back(static_cast<char>(consume_char()));
        }
    }

    // Hex / Binary / FiniteField literals #x..., #b..., #f...m...
    if (c == '#') {
        consume_char();
        int n = peek_char();
        if (n == 'x' || n == 'X') {
            consume_char();
            tok.kind = TokKind::Hex;
            tok.text.push_back('#');
            tok.text.push_back(static_cast<char>(n));
            while (true) {
                if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                    size_t start = bpos_;
                    while (bpos_ < bend_ && (kCharTable[static_cast<unsigned char>(data_[bpos_])] & CC_HEX)) {
                        ++bpos_;
                    }
                    tok.text.append(data_ + start, bpos_ - start);
                    if (bpos_ < bend_) return;
                }
                int ch = peek_char();
                if (!is_hex_char(ch)) return;
                tok.text.push_back(static_cast<char>(consume_char()));
            }
        }
        if (n == 'b' || n == 'B') {
            consume_char();
            tok.kind = TokKind::Binary;
            tok.text.push_back('#');
            tok.text.push_back(static_cast<char>(n));
            while (true) {
                if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                    size_t start = bpos_;
                    while (bpos_ < bend_ && (data_[bpos_] == '0' || data_[bpos_] == '1')) {
                        ++bpos_;
                    }
                    tok.text.append(data_ + start, bpos_ - start);
                    if (bpos_ < bend_) return;
                }
                int ch = peek_char();
                if (ch != '0' && ch != '1') return;
                tok.text.push_back(static_cast<char>(consume_char()));
            }
        }
        if (n == 'f' || n == 'F') {
            consume_char();
            tok.kind = TokKind::FiniteField;
            tok.text.push_back('#');
            tok.text.push_back(static_cast<char>(n));
            if (peek_char() == '-') {
                tok.text.push_back(static_cast<char>(consume_char()));
            }
            size_t val_start = tok.text.size();
            while (is_digit_char(peek_char())) {
                tok.text.push_back(static_cast<char>(consume_char()));
            }
            int m = peek_char();
            if (tok.text.size() == val_start || (m != 'm' && m != 'M')) {
                throw SMTLIBException("Malformed finite field literal at line " + std::to_string(tok.line));
            }
            tok.text.push_back(static_cast<char>(consume_char()));
            size_t mod_start = tok.text.size();
            while (is_digit_char(peek_char())) {
                tok.text.push_back(static_cast<char>(consume_char()));
            }
            if (tok.text.size() == mod_start) {
                throw SMTLIBException("Malformed finite field literal modulus at line " + std::to_string(tok.line));
            }
            return;
        }
        throw SMTLIBException(std::string("Unexpected character '#' at line ") + std::to_string(tok.line));
    }

    // Numeral / Decimal
    if (is_digit_char(c)) {
        tok.kind = TokKind::Numeral;
        while (true) {
            if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                size_t start = bpos_;
                while (bpos_ < bend_ && (kCharTable[static_cast<unsigned char>(data_[bpos_])] & CC_DIGIT)) {
                    ++bpos_;
                }
                tok.text.append(data_ + start, bpos_ - start);
                if (bpos_ < bend_) break;
            }
            int ch = peek_char();
            if (!is_digit_char(ch)) break;
            tok.text.push_back(static_cast<char>(consume_char()));
        }
        if (peek_char() == '.') {
            tok.kind = TokKind::Decimal;
            tok.text.push_back(static_cast<char>(consume_char()));
            while (true) {
                if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                    size_t start = bpos_;
                    while (bpos_ < bend_ && (kCharTable[static_cast<unsigned char>(data_[bpos_])] & CC_DIGIT)) {
                        ++bpos_;
                    }
                    tok.text.append(data_ + start, bpos_ - start);
                    if (bpos_ < bend_) break;
                }
                int ch = peek_char();
                if (!is_digit_char(ch)) break;
                tok.text.push_back(static_cast<char>(consume_char()));
            }
        }
        return;
    }

    // Simple symbol
    if (is_smt_symbol_char(c)) {
        tok.kind = TokKind::Symbol;
        while (true) {
            if (!interactive_ && !have_ch_ && bpos_ < bend_) {
                size_t start = bpos_;
                while (bpos_ < bend_ && (kCharTable[static_cast<unsigned char>(data_[bpos_])] & CC_SYMBOL)) {
                    ++bpos_;
                }
                tok.text.append(data_ + start, bpos_ - start);
                if (bpos_ < bend_) return;
            }
            int ch = peek_char();
            if (!is_smt_symbol_char(ch)) return;
            tok.text.push_back(static_cast<char>(consume_char()));
        }
    }

    consume_char();
    throw SMTLIBException(std::string("Unexpected character '") + static_cast<char>(c) +
                          "' at line " + std::to_string(tok.line));
}

// === Parser ===

std::string_view SMTLIB2Parser::token_display(const Token& t) noexcept {
    if (t.kind == TokKind::LParen) return "(";
    if (t.kind == TokKind::RParen) return ")";
    if (t.kind == TokKind::Eof) return "<eof>";
    return t.text;
}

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
    const Token& t = lex.next();
    if (t.kind != k) {
        throw SMTLIBException(std::string("Expected ") + what + ", got '" + std::string(token_display(t)) +
                              "' at line " + std::to_string(t.line));
    }
}

std::string SMTLIB2Parser::expect_symbol(Lexer& lex, const char* what) {
    return std::string(expect_symbol_view(lex, what));
}

std::string_view SMTLIB2Parser::expect_symbol_view(Lexer& lex, const char* what) {
    const Token& t = lex.next();
    if (t.kind != TokKind::Symbol) {
        throw SMTLIBException(std::string("Expected ") + what + ", got '" + std::string(token_display(t)) +
                              "' at line " + std::to_string(t.line));
    }
    return t.text;
}

void SMTLIB2Parser::push_var_scope() {
    var_marks_.push_back(var_trail_.size());
}

void SMTLIB2Parser::pop_var_scope() {
    size_t mark = var_marks_.back();
    var_marks_.pop_back();
    while (var_trail_.size() > mark) {
        VarTrailEntry entry = var_trail_.back();
        var_trail_.pop_back();
        if (entry.prev == nullptr) {
            var_bindings_.erase(entry.name);
        } else {
            var_bindings_[entry.name] = entry.prev;
        }
    }
}

void SMTLIB2Parser::bind_var(std::string_view name, Term* t) {
    auto [it, inserted] = var_bindings_.emplace(name, t);
    if (inserted) {
        var_trail_.push_back({name, nullptr});
    } else {
        var_trail_.push_back({name, it->second});
        it->second = t;
    }
}

Term* SMTLIB2Parser::lookup_local_var(std::string_view name) const noexcept {
    auto it = var_bindings_.find(name);
    return (it != var_bindings_.end()) ? it->second : nullptr;
}

void SMTLIB2Parser::push_fp_var_scope() {
    fp_var_marks_.push_back(fp_var_trail_.size());
}

void SMTLIB2Parser::pop_fp_var_scope() {
    if (fp_var_marks_.empty()) return;
    size_t mark = fp_var_marks_.back();
    fp_var_marks_.pop_back();
    if (options_.global_declarations()) {
        fp_var_trail_.resize(mark);
        return;
    }
    while (fp_var_trail_.size() > mark) {
        FpVarTrailEntry entry = std::move(fp_var_trail_.back());
        fp_var_trail_.pop_back();
        if (entry.prev == nullptr) {
            fp_vars_.erase(entry.name);
        } else {
            fp_vars_[entry.name] = entry.prev;
        }
    }
}

void SMTLIB2Parser::declare_fp_var(const std::string& name, TermVariable* tv) {
    auto [it, inserted] = fp_vars_.emplace(name, tv);
    if (inserted) {
        fp_var_trail_.push_back({name, nullptr});
    } else {
        fp_var_trail_.push_back({name, it->second});
        it->second = tv;
    }
}

void SMTLIB2Parser::reset_fp_vars() {
    fp_vars_.clear();
    fp_var_trail_.clear();
    fp_var_marks_.clear();
}

void SMTLIB2Parser::collect_top_level_decl_names(
    std::string_view content,
    std::unordered_set<std::string>& out_funs,
    std::unordered_set<std::string>& out_sorts) {
    out_funs.clear();
    out_sorts.clear();
    try {
        Lexer lex(content);
        auto skip_rest_of_list = [&](int depth) {
            while (depth > 0) {
                const Token& t = lex.next();
                if (t.kind == TokKind::Eof) break;
                if (t.kind == TokKind::LParen) ++depth;
                else if (t.kind == TokKind::RParen) --depth;
            }
        };
        while (true) {
            const Token& t = lex.next();
            if (t.kind == TokKind::Eof) break;
            if (t.kind != TokKind::LParen) continue;
            const Token& cmd = lex.next();
            if (cmd.kind == TokKind::Eof) break;
            if (cmd.kind == TokKind::RParen) continue;
            if (cmd.kind != TokKind::Symbol) {
                skip_rest_of_list(cmd.kind == TokKind::LParen ? 2 : 1);
                continue;
            }
            std::string c = cmd.text;
            if (c == "declare-rel" || c == "declare-fun" || c == "declare-const" ||
                c == "define-fun" || c == "define-const" || c == "define-fun-rec" ||
                c == "synth-fun" || c == "synth-inv") {
                const Token& nm = lex.next();
                if (nm.kind == TokKind::Symbol) out_funs.insert(nm.text);
                if (nm.kind == TokKind::RParen) continue;
                skip_rest_of_list(nm.kind == TokKind::LParen ? 2 : 1);
            } else if (c == "define-funs-rec") {
                const Token& lp = lex.next();
                if (lp.kind != TokKind::LParen) {
                    if (lp.kind != TokKind::RParen) skip_rest_of_list(1);
                    continue;
                }
                while (lex.peek().kind == TokKind::LParen) {
                    lex.next(); // '('
                    const Token& nm = lex.next();
                    if (nm.kind == TokKind::Symbol) out_funs.insert(nm.text);
                    if (nm.kind != TokKind::RParen) skip_rest_of_list(nm.kind == TokKind::LParen ? 2 : 1);
                }
                skip_rest_of_list(2);
            } else if (c == "declare-sort" || c == "define-sort" || c == "declare-datatype") {
                const Token& nm = lex.next();
                if (nm.kind == TokKind::Symbol) out_sorts.insert(nm.text);
                if (nm.kind == TokKind::RParen) continue;
                skip_rest_of_list(nm.kind == TokKind::LParen ? 2 : 1);
            } else if (c == "declare-datatypes") {
                const Token& lp1 = lex.next();
                if (lp1.kind != TokKind::LParen) {
                    if (lp1.kind != TokKind::RParen) skip_rest_of_list(1);
                    continue;
                }
                if (lex.peek().kind == TokKind::LParen) {
                    // SMT-LIB 2.6: ((DT1 arity1) (DT2 arity2) ...)
                    while (lex.peek().kind == TokKind::LParen) {
                        lex.next();
                        const Token& nm = lex.next();
                        if (nm.kind == TokKind::Symbol) out_sorts.insert(nm.text);
                        if (nm.kind != TokKind::RParen) skip_rest_of_list(nm.kind == TokKind::LParen ? 2 : 1);
                    }
                    skip_rest_of_list(2);
                } else {
                    // Legacy SMT-LIB 2.0: (<params>*) ((DT1 ...) (DT2 ...))
                    skip_rest_of_list(1); // finish first list
                    const Token& lp2 = lex.next();
                    if (lp2.kind == TokKind::LParen) {
                        while (lex.peek().kind == TokKind::LParen) {
                            lex.next();
                            const Token& nm = lex.next();
                            if (nm.kind == TokKind::Symbol) out_sorts.insert(nm.text);
                            if (nm.kind != TokKind::RParen) skip_rest_of_list(nm.kind == TokKind::LParen ? 2 : 1);
                        }
                        skip_rest_of_list(2);
                    } else if (lp2.kind != TokKind::RParen) {
                        skip_rest_of_list(1);
                    }
                }
            } else {
                skip_rest_of_list(1);
            }
        }
    } catch (...) {
        // Leave real syntax errors for parse_string() to report cleanly.
    }
}

int SMTLIB2Parser::parse_stream(std::istream& in, const std::string& filename) {
    std::string old_dir = current_dir_;
    if (filename != "<stdin>") {
        std::filesystem::path p(filename);
        if (p.has_parent_path()) current_dir_ = p.parent_path().string();
    }
    Lexer lex(in, /*interactive=*/(filename == "<stdin>"));
    run_lexer(lex, filename);
    current_dir_ = old_dir;
    return (had_error_ && !options_.continue_on_error()) ? 1 : 0;
}

int SMTLIB2Parser::parse_file(const std::string& filename) {
    std::ifstream ifs(filename, std::ios::binary);
    if (!ifs.is_open()) {
        print_error("Cannot open file: " + filename);
        return 1;
    }
    std::filesystem::path p(filename);
    std::string old_dir = current_dir_;
    if (p.has_parent_path()) current_dir_ = p.parent_path().string();
    Lexer lex(ifs, /*interactive=*/false);
    run_lexer(lex, filename);
    current_dir_ = old_dir;
    return (had_error_ && !options_.continue_on_error()) ? 1 : 0;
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

void SMTLIB2Parser::run_lexer(Lexer& lex, const std::string& filename) {
    std::string cmd_name;
    while (!exited_) {
        try {
            const Token& t = lex.peek();
            if (t.kind == TokKind::Eof) break;
            if (t.kind != TokKind::LParen) {
                uint32_t err_line = t.line;
                lex.next(); // consume unexpected token so continue-on-error always makes progress
                throw SMTLIBException("Expected '(' to start command at line " + std::to_string(err_line));
            }
            lex.reset_depth();
            lex.next(); // consume '('
            const Token& cmd = lex.next();
            if (cmd.kind != TokKind::Symbol) {
                throw SMTLIBException("Expected command name at line " + std::to_string(cmd.line));
            }
            cmd_name.assign(cmd.text);
            const std::string& c = cmd_name;

            // Dispatch most frequent SMT-LIB 2 commands first.
            if (c == "assert") {
                Term* term = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.assert_term(term);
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
            } else if (c == "define-fun") {
                std::string name = expect_symbol(lex, "function name");
                auto vars = parse_sorted_var_list(lex);
                Sort* ret = parse_sort(lex, {});
                push_var_scope();
                Term* body = nullptr;
                try {
                    // SyGuS-IF allows `define-fun` bodies (e.g. `init`/`trans` in inv-constraint)
                    // to reference globally declared `declare-var` symbols; formal params shadow them.
                    if (sygus_mode_) {
                        for (const auto& [_, tv] : fp_vars_) {
                            bind_var(tv->name(), tv);
                        }
                    }
                    for (TermVariable* v : vars) bind_var(v->name(), v);
                    body = parse_term(lex);
                    pop_var_scope();
                } catch (...) {
                    pop_var_scope();
                    throw;
                }
                expect(lex, TokKind::RParen, "')'");
                script_.define_fun(name, vars, ret, body);
                print_success();
            } else if (c == "define-const") {
                std::string name = expect_symbol(lex, "constant name");
                Sort* ret = parse_sort(lex, {});
                Term* body = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.define_fun(name, {}, ret, body);
                print_success();
            } else if (c == "check-sat") {
                expect(lex, TokKind::RParen, "')'");
                const bool first_check = !had_check_sat_;
                had_check_sat_ = true;
                if (!ignore_check_) {
                    if (!script_.theory().has_logic()) {
                        script_.set_logic(horn_mode_ ? "HORN" : "ALL");
                    }
                    if (first_check && !had_push_pop_ && portfolio_hook_) {
                        auto hook = std::move(portfolio_hook_);
                        auto cont = [&]() { run_lexer(lex, filename); };
                        if (hook(cont)) {
                            exited_ = true;
                            return;
                        }
                    }
                    LBool res = script_.check_sat();
                    out_stream() << lbool_to_string(res) << "\n";
                    out_stream().flush();
                }
            } else if (c == "push") {
                uint32_t levels = 1;
                if (lex.peek().kind == TokKind::Numeral) {
                    levels = static_cast<uint32_t>(std::stoul(lex.next().text));
                }
                expect(lex, TokKind::RParen, "')'");
                had_push_pop_ = true;
                script_.push(levels);
                for (uint32_t li = 0; li < levels; ++li) push_fp_var_scope();
                print_success();
            } else if (c == "pop") {
                uint32_t levels = 1;
                if (lex.peek().kind == TokKind::Numeral) {
                    levels = static_cast<uint32_t>(std::stoul(lex.next().text));
                }
                expect(lex, TokKind::RParen, "')'");
                had_push_pop_ = true;
                script_.pop(levels);
                for (uint32_t li = 0; li < levels; ++li) pop_fp_var_scope();
                print_success();
            } else if (c == "check-sat-assuming") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> assump;
                while (lex.peek().kind != TokKind::RParen) {
                    assump.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                had_check_sat_ = true;
                if (!ignore_check_) {
                    LBool res = script_.check_sat_assuming(assump);
                    out_stream() << lbool_to_string(res) << "\n";
                    out_stream().flush();
                }
            } else if (c == "exit") {
                expect(lex, TokKind::RParen, "')'");
                script_.exit();
                exited_ = true;
                print_success();
            } else if (c == "set-logic") {
                std::string logic = expect_symbol(lex, "logic name");
                expect(lex, TokKind::RParen, "')'");
                if (sygus_mode_ && logic == "ALL_SUPPORTED") {
                    logic = "ALL";
                }
                script_.set_logic(logic);
                print_success();
            } else if (c == "set-option") {
                const Token& kw_tok = lex.next();
                if (kw_tok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected option keyword at line " + std::to_string(kw_tok.line));
                }
                std::string kw = kw_tok.text;
                std::string val = parse_attr_value_string(lex);
                expect(lex, TokKind::RParen, "')'");
                try {
                    script_.set_option(kw, val);
                    print_success();
                } catch (const UnsupportedOperationException&) {
                    print_unsupported();
                }
            } else if (c == "get-option") {
                const Token& kw_tok = lex.next();
                if (kw_tok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected option keyword at line " + std::to_string(kw_tok.line));
                }
                std::string kw = kw_tok.text;
                expect(lex, TokKind::RParen, "')'");
                try {
                    OptionValue v = script_.get_option(kw);
                    if (std::holds_alternative<bool>(v)) out_stream() << (std::get<bool>(v) ? "true\n" : "false\n");
                    else if (std::holds_alternative<int64_t>(v)) out_stream() << std::get<int64_t>(v) << "\n";
                    else if (std::holds_alternative<double>(v)) out_stream() << std::get<double>(v) << "\n";
                    else out_stream() << std::get<std::string>(v) << "\n";
                    out_stream().flush();
                } catch (const UnsupportedOperationException&) {
                    print_unsupported();
                }
            } else if (c == "set-info") {
                const Token& kw_tok = lex.next();
                if (kw_tok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected info keyword at line " + std::to_string(kw_tok.line));
                }
                std::string kw = kw_tok.text;
                std::string val = parse_attr_value_string(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.set_info(kw, val);
                print_success();
            } else if (c == "get-info") {
                const Token& kw_tok = lex.next();
                if (kw_tok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected info keyword at line " + std::to_string(kw_tok.line));
                }
                std::string kw = kw_tok.text;
                expect(lex, TokKind::RParen, "')'");
                std::string info = script_.get_info(kw);
                if (info == "unsupported") {
                    print_unsupported();
                } else {
                    out_stream() << "(" << kw << " " << info << ")\n";
                    out_stream().flush();
                }
            } else if (c == "declare-sort") {
                std::string name = expect_symbol(lex, "sort name");
                const Token& ar = lex.next();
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
                std::unordered_map<std::string, Sort*> sp;
                std::vector<Sort*> params;
                bool has_par = false;
                if (lex.peek().kind == TokKind::LParen) {
                    lex.next(); // consume '('
                    if (lex.peek().kind == TokKind::Symbol && !lex.peek().quoted_symbol && lex.peek().text == "par") {
                        has_par = true;
                        lex.next(); // consume 'par'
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
                    bool is_redecl = preseeded_dts_ && preseeded_dts_->count(dt_name) && !script_dts_.count(dt_name);
                    SortSymbol* dsym = nullptr;
                    if (is_redecl) {
                        dsym = script_.theory().lookup_sort_symbol(dt_name);
                        if (!dsym || !dsym->is_datatype() || dsym->num_params() != params.size()) {
                            throw SMTLIBException("Sort " + dt_name + " already declared");
                        }
                    } else {
                        dsym = script_.theory().declare_datatype_symbol(dt_name, static_cast<uint32_t>(params.size()));
                    }
                    std::vector<DataTypeConstructor> ctors;
                    while (lex.peek().kind != TokKind::RParen) {
                        if (lex.peek().kind == TokKind::Symbol) {
                            // Accept legacy SMT-LIB 2.0 unparenthesized nullary constructor
                            DataTypeConstructor dc;
                            dc.name = script_.theory().intern_string(expect_symbol_view(lex, "constructor name"));
                            ctors.push_back(std::move(dc));
                            continue;
                        }
                        expect(lex, TokKind::LParen, "'('");
                        DataTypeConstructor dc;
                        dc.name = script_.theory().intern_string(expect_symbol_view(lex, "constructor name"));
                        while (lex.peek().kind != TokKind::RParen) {
                            expect(lex, TokKind::LParen, "'('");
                            dc.selectors.push_back(script_.theory().intern_string(expect_symbol_view(lex, "selector name")));
                            dc.selector_sorts.push_back(parse_sort(lex, sp));
                            expect(lex, TokKind::RParen, "')'");
                        }
                        expect(lex, TokKind::RParen, "')'");
                        ctors.push_back(std::move(dc));
                    }
                    expect(lex, TokKind::RParen, "')'");
                    if (has_par) {
                        expect(lex, TokKind::RParen, "')'");
                    }
                    if (is_redecl) {
                        if (!datatype_def_matches(dsym, params, ctors)) {
                            throw SMTLIBException("Sort " + dt_name + " already declared");
                        }
                    } else {
                        script_.theory().register_datatype_constructors(dsym, params, std::move(ctors));
                    }
                    script_dts_.insert(dt_name);
                } else {
                    bool is_redecl = preseeded_dts_ && preseeded_dts_->count(dt_name) && !script_dts_.count(dt_name);
                    if (is_redecl) {
                        SortSymbol* dsym = script_.theory().lookup_sort_symbol(dt_name);
                        if (!dsym || !dsym->is_datatype() || dsym->num_params() != 0 ||
                            !dsym->dt_constructors().empty()) {
                            throw SMTLIBException("Sort " + dt_name + " already declared");
                        }
                    } else {
                        script_.theory().declare_datatype_symbol(dt_name, 0);
                    }
                    script_dts_.insert(dt_name);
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
                if (lex.peek().kind == TokKind::RParen || lex.peek().kind == TokKind::Symbol) {
                    // Legacy SMT-LIB 2.0 syntax:
                    //   (declare-datatypes (<sort-param>*) ((<dt> <ctor>*) ...))
                    std::unordered_map<std::string, Sort*> sp;
                    std::vector<Sort*> params;
                    while (lex.peek().kind != TokKind::RParen) {
                        std::string pn = expect_symbol(lex, "sort parameter");
                        Sort* sv = script_.theory().create_sort_variable(
                            pn, static_cast<uint32_t>(params.size()));
                        sp[pn] = sv;
                        params.push_back(sv);
                    }
                    expect(lex, TokKind::RParen, "')'");
                    SExpr dt_list = parse_sexpr(lex);
                    expect(lex, TokKind::RParen, "')'");
                    if (dt_list.kind != SExpr::Kind::List) {
                        throw SMTLIBException("Expected datatype definition list in declare-datatypes");
                    }
                    const uint32_t arity = static_cast<uint32_t>(params.size());
                    std::vector<std::string> dt_names;
                    std::vector<SortSymbol*> dsyms;
                    std::vector<bool> is_redecl;
                    dt_names.reserve(dt_list.children.size());
                    dsyms.reserve(dt_list.children.size());
                    is_redecl.reserve(dt_list.children.size());
                    for (const SExpr& dt_def : dt_list.children) {
                        if (dt_def.kind != SExpr::Kind::List || dt_def.children.empty() ||
                            dt_def.children[0].kind != SExpr::Kind::Atom) {
                            throw SMTLIBException("Expected (datatype-name ctor ...) in legacy declare-datatypes");
                        }
                        const std::string& dn = dt_def.children[0].text;
                        bool re = preseeded_dts_ && preseeded_dts_->count(dn) && !script_dts_.count(dn);
                        if (re) {
                            SortSymbol* dsym = script_.theory().lookup_sort_symbol(dn);
                            if (!dsym || !dsym->is_datatype() || dsym->num_params() != arity) {
                                throw SMTLIBException("Sort " + dn + " already declared");
                            }
                            dsyms.push_back(dsym);
                        } else {
                            dsyms.push_back(script_.theory().declare_datatype_symbol(dn, arity));
                        }
                        dt_names.push_back(dn);
                        is_redecl.push_back(re);
                        script_dts_.insert(dn);
                    }
                    for (size_t i = 0; i < dt_list.children.size(); ++i) {
                        const SExpr& dt_def = dt_list.children[i];
                        std::vector<DataTypeConstructor> ctors;
                        for (size_t ci = 1; ci < dt_def.children.size(); ++ci) {
                            const SExpr& csx = dt_def.children[ci];
                            if (csx.kind == SExpr::Kind::Atom) {
                                DataTypeConstructor dc;
                                dc.name = script_.theory().intern_string(csx.text);
                                ctors.push_back(std::move(dc));
                            } else if (csx.kind == SExpr::Kind::List && !csx.children.empty() &&
                                       csx.children[0].kind == SExpr::Kind::Atom) {
                                DataTypeConstructor dc;
                                dc.name = script_.theory().intern_string(csx.children[0].text);
                                for (size_t si = 1; si < csx.children.size(); ++si) {
                                    const SExpr& ssx = csx.children[si];
                                    if (ssx.kind != SExpr::Kind::List || ssx.children.size() != 2 ||
                                        ssx.children[0].kind != SExpr::Kind::Atom) {
                                        throw SMTLIBException(
                                            "Expected (selector sort) in legacy declare-datatypes");
                                    }
                                    dc.selectors.push_back(script_.theory().intern_string(ssx.children[0].text));
                                    dc.selector_sorts.push_back(resolve_sort_from_sexpr(ssx.children[1], sp));
                                }
                                ctors.push_back(std::move(dc));
                            } else {
                                throw SMTLIBException("Invalid constructor in legacy declare-datatypes");
                            }
                        }
                        if (is_redecl[i]) {
                            if (!datatype_def_matches(dsyms[i], params, ctors)) {
                                throw SMTLIBException("Sort " + dt_names[i] + " already declared");
                            }
                        } else {
                            script_.theory().register_datatype_constructors(dsyms[i], params, std::move(ctors));
                        }
                    }
                    print_success();
                } else {
                    std::vector<std::pair<std::string, uint32_t>> headers;
                    while (lex.peek().kind != TokKind::RParen) {
                        expect(lex, TokKind::LParen, "'('");
                        std::string dn = expect_symbol(lex, "datatype name");
                        const Token& ar = lex.next();
                        if (ar.kind != TokKind::Numeral) throw SMTLIBException("Expected datatype arity");
                        headers.emplace_back(std::move(dn), static_cast<uint32_t>(std::stoul(ar.text)));
                        expect(lex, TokKind::RParen, "')'");
                    }
                    expect(lex, TokKind::RParen, "')'");
                    std::vector<SortSymbol*> dsyms;
                    std::vector<bool> is_redecl;
                    dsyms.reserve(headers.size());
                    is_redecl.reserve(headers.size());
                    for (auto& [dn, ar] : headers) {
                        bool re = preseeded_dts_ && preseeded_dts_->count(dn) && !script_dts_.count(dn);
                        if (re) {
                            SortSymbol* dsym = script_.theory().lookup_sort_symbol(dn);
                            if (!dsym || !dsym->is_datatype() || dsym->num_params() != ar) {
                                throw SMTLIBException("Sort " + dn + " already declared");
                            }
                            dsyms.push_back(dsym);
                        } else {
                            dsyms.push_back(script_.theory().declare_datatype_symbol(dn, ar));
                        }
                        is_redecl.push_back(re);
                        script_dts_.insert(dn);
                    }
                    expect(lex, TokKind::LParen, "'('");
                    for (size_t i = 0; i < headers.size(); ++i) {
                        std::unordered_map<std::string, Sort*> sp;
                        std::vector<Sort*> params;
                        bool has_par = false;
                        expect(lex, TokKind::LParen, "'('");
                        if (lex.peek().kind == TokKind::Symbol && !lex.peek().quoted_symbol && lex.peek().text == "par") {
                            has_par = true;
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
                            if (lex.peek().kind == TokKind::Symbol) {
                                // Accept legacy SMT-LIB 2.0 unparenthesized nullary constructor
                                DataTypeConstructor dc;
                                dc.name = script_.theory().intern_string(expect_symbol_view(lex, "constructor name"));
                                ctors.push_back(std::move(dc));
                                continue;
                            }
                            expect(lex, TokKind::LParen, "'('");
                            DataTypeConstructor dc;
                            dc.name = script_.theory().intern_string(expect_symbol_view(lex, "constructor name"));
                            while (lex.peek().kind != TokKind::RParen) {
                                expect(lex, TokKind::LParen, "'('");
                                dc.selectors.push_back(script_.theory().intern_string(expect_symbol_view(lex, "selector name")));
                                dc.selector_sorts.push_back(parse_sort(lex, sp));
                                expect(lex, TokKind::RParen, "')'");
                            }
                            expect(lex, TokKind::RParen, "')'");
                            ctors.push_back(std::move(dc));
                        }
                        expect(lex, TokKind::RParen, "')'");
                        if (has_par) expect(lex, TokKind::RParen, "')'");
                        if (is_redecl[i]) {
                            if (!datatype_def_matches(dsyms[i], params, ctors)) {
                                throw SMTLIBException("Sort " + headers[i].first + " already declared");
                            }
                        } else {
                            script_.theory().register_datatype_constructors(dsyms[i], params, std::move(ctors));
                        }
                    }
                    expect(lex, TokKind::RParen, "')'");
                    expect(lex, TokKind::RParen, "')'");
                    print_success();
                }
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
                Term* body = nullptr;
                try {
                    for (TermVariable* v : vars) bind_var(v->name(), v);
                    body = parse_term(lex);
                    pop_var_scope();
                } catch (...) {
                    pop_var_scope();
                    throw;
                }
                expect(lex, TokKind::RParen, "')'");
                if (auto* hs = dynamic_cast<HelixSolver*>(&script_)) {
                    hs->define_fun_rec(fn, vars, body);
                } else {
                    std::vector<Term*> args(vars.begin(), vars.end());
                    Term* lhs = args.empty() ? script_.theory().term(fn) : script_.theory().term(fn, args);
                    Term* eq = script_.theory().mk_eq(lhs, body);
                    script_.assert_term(vars.empty() ? eq : script_.theory().forall(vars, eq));
                }
                print_success();
            } else if (c == "define-funs-rec") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<RecFunDef> defs;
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
                    defs.push_back(RecFunDef{fn, std::move(vars), nullptr});
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::LParen, "'('");
                for (auto& d : defs) {
                    if (lex.peek().kind == TokKind::RParen) {
                        throw SMTLIBException("Too few function bodies in define-funs-rec");
                    }
                    push_var_scope();
                    try {
                        for (TermVariable* v : d.params) bind_var(v->name(), v);
                        d.body = parse_term(lex);
                        pop_var_scope();
                    } catch (...) {
                        pop_var_scope();
                        throw;
                    }
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                if (auto* hs = dynamic_cast<HelixSolver*>(&script_)) {
                    hs->define_funs_rec(defs);
                } else {
                    for (const auto& d : defs) {
                        std::vector<Term*> args(d.params.begin(), d.params.end());
                        Term* lhs = args.empty() ? script_.theory().term(d.fn) : script_.theory().term(d.fn, args);
                        Term* eq = script_.theory().mk_eq(lhs, d.body);
                        script_.assert_term(d.params.empty() ? eq : script_.theory().forall(d.params, eq));
                    }
                }
                print_success();
            } else if (c == "declare-rel") {
                std::string name = expect_symbol(lex, "relation name");
                expect(lex, TokKind::LParen, "'('");
                std::vector<Sort*> ps;
                while (lex.peek().kind != TokKind::RParen) {
                    ps.push_back(parse_sort(lex, {}));
                }
                expect(lex, TokKind::RParen, "')'");
                while (lex.peek().kind != TokKind::RParen) {
                    const Token& akw = lex.next();
                    if (akw.kind != TokKind::Keyword) {
                        throw SMTLIBException("Expected attribute keyword in declare-rel at line " +
                                              std::to_string(akw.line));
                    }
                    if (lex.peek().kind != TokKind::Keyword && lex.peek().kind != TokKind::RParen) {
                        (void)parse_sexpr(lex);
                    }
                }
                expect(lex, TokKind::RParen, "')'");
                if (!script_.theory().has_logic()) {
                    script_.set_logic("ALL");
                }
                Sort* bsort = script_.theory().bool_sort();
                script_.declare_fun(name, ps, bsort);
                if (auto* hs = dynamic_cast<HelixSolver*>(&script_)) {
                    FunctionSymbol* fn = script_.theory().get_function_with_result(name, {}, bsort, ps);
                    hs->register_fp_rel(fn);
                }
                print_success();
            } else if (c == "declare-var") {
                std::string name = expect_symbol(lex, "variable name");
                Sort* vs = parse_sort(lex, {});
                expect(lex, TokKind::RParen, "')'");
                TermVariable* tv = script_.theory().create_term_variable(name, vs);
                declare_fp_var(name, tv);
                try {
                    script_.declare_sygus_var(tv);
                } catch (const UnsupportedOperationException&) {
                    // Fixedpoint scripts on Scripts without SyGuS support still use fp_vars_.
                }
                print_success();
            } else if (c == "declare-primed-var") {
                sygus_mode_ = true;
                std::string name = expect_symbol(lex, "variable name");
                Sort* vs = parse_sort(lex, {});
                expect(lex, TokKind::RParen, "')'");
                std::string primed_name = name + "!";
                TermVariable* tv = script_.theory().create_term_variable(name, vs);
                TermVariable* tv_primed = script_.theory().create_term_variable(primed_name, vs);
                declare_fp_var(name, tv);
                declare_fp_var(primed_name, tv_primed);
                try {
                    script_.declare_sygus_var(tv);
                    script_.declare_sygus_var(tv_primed);
                } catch (const UnsupportedOperationException&) {
                    // Allow parsing on Scripts without SyGuS support.
                }
                print_success();
            } else if (c == "synth-fun") {
                sygus_mode_ = true;
                std::string name = expect_symbol(lex, "function name");
                auto params = parse_sorted_var_list(lex);
                Sort* ret = parse_sort(lex, {});
                std::optional<sygus::SygusGrammar> grammar;
                if (lex.peek().kind != TokKind::RParen) {
                    grammar = parse_sygus_grammar(lex, params, ret, /*is_abduct_or_find_synth=*/false);
                }
                expect(lex, TokKind::RParen, "')'");
                script_.synth_fun(name, params, ret, grammar ? &*grammar : nullptr);
                print_success();
            } else if (c == "synth-inv") {
                sygus_mode_ = true;
                std::string name = expect_symbol(lex, "invariant name");
                auto params = parse_sorted_var_list(lex);
                if (!script_.theory().has_logic()) {
                    script_.set_logic("ALL");
                }
                Sort* bsort = script_.theory().bool_sort();
                std::optional<sygus::SygusGrammar> grammar;
                if (lex.peek().kind != TokKind::RParen) {
                    grammar = parse_sygus_grammar(lex, params, bsort, /*is_abduct_or_find_synth=*/false);
                }
                expect(lex, TokKind::RParen, "')'");
                script_.synth_inv(name, params, grammar ? &*grammar : nullptr);
                print_success();
            } else if (c == "constraint" || c == "assume") {
                sygus_mode_ = true;
                push_var_scope();
                Term* body = nullptr;
                try {
                    for (const auto& [_, tv] : fp_vars_) {
                        bind_var(tv->name(), tv);
                    }
                    body = parse_term(lex);
                    pop_var_scope();
                } catch (...) {
                    pop_var_scope();
                    throw;
                }
                expect(lex, TokKind::RParen, "')'");
                if (!body->sort()->is_bool_sort()) {
                    throw SMTLIBException("SyGuS " + c + " must have sort Bool");
                }
                if (c == "constraint") {
                    script_.add_sygus_constraint(body);
                } else {
                    script_.add_sygus_assume(body);
                }
                print_success();
            } else if (c == "inv-constraint") {
                sygus_mode_ = true;
                std::string inv_name = expect_symbol(lex, "invariant function name");
                std::string pre_name = expect_symbol(lex, "pre-condition function name");
                std::string trans_name = expect_symbol(lex, "transition function name");
                std::string post_name = expect_symbol(lex, "post-condition function name");
                expect(lex, TokKind::RParen, "')'");
                Theory& th = script_.theory();
                auto lookup_inv_fn = [&](const std::string& fn_name, const char* role) -> FunctionSymbol* {
                    FunctionSymbol* fs = th.lookup_declared_fun(fn_name);
                    if (!fs) {
                        throw SMTLIBException(std::string("Unknown ") + role +
                                              " function in inv-constraint: " + fn_name);
                    }
                    if (!fs->return_sort()->is_bool_sort()) {
                        throw SMTLIBException(std::string("inv-constraint ") + role +
                                              " function '" + fn_name + "' must return Bool");
                    }
                    return fs;
                };
                FunctionSymbol* inv_fn = lookup_inv_fn(inv_name, "invariant");
                FunctionSymbol* pre_fn = lookup_inv_fn(pre_name, "pre-condition");
                FunctionSymbol* trans_fn = lookup_inv_fn(trans_name, "transition");
                FunctionSymbol* post_fn = lookup_inv_fn(post_name, "post-condition");
                const uint32_t arity = inv_fn->num_params();
                if (pre_fn->num_params() != arity || post_fn->num_params() != arity ||
                    trans_fn->num_params() != 2 * arity) {
                    throw SMTLIBException("Arity mismatch in inv-constraint for '" + inv_name + "'");
                }
                for (uint32_t ai = 0; ai < arity; ++ai) {
                    Sort* s = inv_fn->param_sorts()[ai]->real_sort();
                    if (!pre_fn->param_sorts()[ai]->real_sort()->equals_sort(s) ||
                        !post_fn->param_sorts()[ai]->real_sort()->equals_sort(s) ||
                        !trans_fn->param_sorts()[ai]->real_sort()->equals_sort(s) ||
                        !trans_fn->param_sorts()[arity + ai]->real_sort()->equals_sort(s)) {
                        throw SMTLIBException("Parameter sort mismatch in inv-constraint for '" +
                                              inv_name + "'");
                    }
                }
                script_.add_inv_constraint(inv_fn, pre_fn, trans_fn, post_fn);
                print_success();
            } else if (c == "check-synth" || c == "check-synth-next") {
                sygus_mode_ = true;
                expect(lex, TokKind::RParen, "')'");
                had_check_sat_ = true;
                if (!ignore_check_) {
                    SynthResult sr = (c == "check-synth")
                                         ? script_.check_synth()
                                         : script_.check_synth_next();
                    if (sr.status == SynthStatus::SOLUTION) {
                        out_stream() << "(\n";
                        for (const auto& sol : sr.solutions) {
                            out_stream() << "(define-fun "
                                         << print_term::quote_identifier(sol.name) << " (";
                            for (size_t pi = 0; pi < sol.params.size(); ++pi) {
                                if (pi > 0) out_stream() << " ";
                                out_stream() << "("
                                             << print_term::quote_identifier(sol.params[pi]->name())
                                             << " " << sol.params[pi]->sort()->to_string() << ")";
                            }
                            out_stream() << ") "
                                         << (sol.ret_sort ? sol.ret_sort->to_string() : "Bool")
                                         << " "
                                         << (sol.body ? print_term::format_term(sol.body, options_.print_terms_cse())
                                                      : "true")
                                         << ")\n";
                        }
                        out_stream() << ")\n";
                    } else if (sr.status == SynthStatus::NO_SOLUTION) {
                        out_stream() << smtlib::INFEASIBLE << "\n";
                    } else {
                        out_stream() << "fail\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "set-feature") {
                sygus_mode_ = true;
                const Token& kw_tok = lex.next();
                if (kw_tok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected feature keyword at line " +
                                          std::to_string(kw_tok.line));
                }
                std::string kw = kw_tok.text;
                const Token& val_tok = lex.next();
                bool enabled = false;
                if (val_tok.kind == TokKind::Symbol && !val_tok.quoted_symbol &&
                    val_tok.text == "true") {
                    enabled = true;
                } else if (val_tok.kind == TokKind::Symbol && !val_tok.quoted_symbol &&
                           val_tok.text == "false") {
                    enabled = false;
                } else {
                    throw SMTLIBException("Expected boolean value in set-feature at line " +
                                          std::to_string(val_tok.line));
                }
                expect(lex, TokKind::RParen, "')'");
                try {
                    script_.set_sygus_feature(kw, enabled);
                    print_success();
                } catch (const UnsupportedOperationException&) {
                    print_unsupported();
                }
            } else if (c == "get-abduct") {
                std::string name = expect_symbol(lex, "abduct name");
                Term* goal = parse_term(lex);
                if (!goal->sort()->is_bool_sort()) {
                    throw SMTLIBException("get-abduct goal must have sort Bool");
                }
                std::optional<sygus::SygusGrammar> grammar;
                if (lex.peek().kind != TokKind::RParen) {
                    grammar = parse_sygus_grammar(lex, {}, script_.theory().bool_sort(),
                                                  /*is_abduct_or_find_synth=*/true);
                }
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    AbductResult ar = script_.get_abduct(name, goal, grammar ? &*grammar : nullptr);
                    if (ar.status == LBool::SAT && ar.abduct != nullptr) {
                        std::string aname = ar.name.empty() ? name : ar.name;
                        out_stream() << "(define-fun " << print_term::quote_identifier(aname)
                                     << " () Bool "
                                     << print_term::format_term(ar.abduct, options_.print_terms_cse())
                                     << ")\n";
                    } else {
                        out_stream() << "fail\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "get-abduct-next") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    AbductResult ar = script_.get_abduct_next();
                    if (ar.status == LBool::SAT && ar.abduct != nullptr) {
                        std::string aname = ar.name.empty() ? std::string("A") : ar.name;
                        out_stream() << "(define-fun " << print_term::quote_identifier(aname)
                                     << " () Bool "
                                     << print_term::format_term(ar.abduct, options_.print_terms_cse())
                                     << ")\n";
                    } else {
                        out_stream() << "fail\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "find-synth") {
                const Token& kw_tok = lex.next();
                if (kw_tok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected find-synth target keyword at line " +
                                          std::to_string(kw_tok.line));
                }
                std::string target = kw_tok.text;
                if (target != ":enum" && target != ":rewrite" &&
                    target != ":rewrite_unsound" && target != ":rewrite_input" &&
                    target != ":query") {
                    throw SMTLIBException(
                        "Invalid find-synth target: " + target +
                        " (expected :enum, :rewrite, :rewrite_unsound, :rewrite_input, or :query)");
                }
                std::optional<sygus::SygusGrammar> grammar;
                if (lex.peek().kind != TokKind::RParen) {
                    grammar = parse_sygus_grammar(lex, {}, /*expected_start_sort=*/nullptr,
                                                  /*is_abduct_or_find_synth=*/true);
                }
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    Term* res = script_.find_synth(target, grammar ? &*grammar : nullptr);
                    if (res != nullptr) {
                        out_stream() << print_term::format_term(res, options_.print_terms_cse()) << "\n";
                    } else {
                        out_stream() << "fail\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "find-synth-next") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    Term* res = script_.find_synth_next();
                    if (res != nullptr) {
                        out_stream() << print_term::format_term(res, options_.print_terms_cse()) << "\n";
                    } else {
                        out_stream() << "fail\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "rule") {
                push_var_scope();
                Term* body = nullptr;
                try {
                    for (const auto& [_, tv] : fp_vars_) {
                        bind_var(tv->name(), tv);
                    }
                    body = parse_term(lex);
                    pop_var_scope();
                } catch (...) {
                    pop_var_scope();
                    throw;
                }
                std::string rule_name;
                if (lex.peek().kind != TokKind::RParen) {
                    rule_name = expect_symbol(lex, "rule name");
                }
                expect(lex, TokKind::RParen, "')'");
                if (!body->sort()->is_bool_sort()) {
                    throw SMTLIBException("Fixedpoint rule must have sort Bool");
                }
                std::vector<TermVariable*> free_fp_vars;
                if (!fp_vars_.empty()) {
                    std::unordered_set<TermVariable*> fp_set;
                    fp_set.reserve(fp_vars_.size() * 2 + 1);
                    for (const auto& [_, tv] : fp_vars_) fp_set.insert(tv);
                    std::unordered_set<TermVariable*> seen;
                    for (TermVariable* fv : body->free_vars()) {
                        if (fp_set.count(fv) && seen.insert(fv).second) {
                            free_fp_vars.push_back(fv);
                        }
                    }
                }
                Term* rule_term = free_fp_vars.empty()
                    ? body
                    : static_cast<Term*>(script_.theory().forall(free_fp_vars, body));
                if (auto* hs = dynamic_cast<HelixSolver*>(&script_)) {
                    hs->add_fp_rule(rule_term, rule_name);
                } else {
                    script_.assert_term(rule_term);
                }
                print_success();
            } else if (c == "query") {
                had_check_sat_ = true;
                Theory& th = script_.theory();
                auto* hs = dynamic_cast<HelixSolver*>(&script_);
                Term* query_term = nullptr;
                const Token& pk = lex.peek();
                if (pk.kind == TokKind::Symbol) {
                    std::string_view sym_name = pk.text;
                    FunctionSymbol* fn = th.lookup_declared_fun(sym_name);
                    bool is_rel_sym = fn && fn->return_sort()->is_bool_sort() &&
                                      ((hs && hs->is_fp_rel(fn)) ||
                                       fn->num_params() > 0 ||
                                       !fp_vars_.count(std::string(sym_name)));
                    if (is_rel_sym) {
                        lex.next(); // consume relation symbol
                        if (fn->num_params() == 0) {
                            query_term = th.term(fn);
                        } else {
                            std::vector<TermVariable*> qvars;
                            std::vector<Term*> qargs;
                            qvars.reserve(fn->num_params());
                            qargs.reserve(fn->num_params());
                            for (uint32_t qi = 0; qi < fn->num_params(); ++qi) {
                                TermVariable* qv = th.create_fresh_term_variable(
                                    "q_" + std::to_string(qi), fn->param_sorts()[qi]);
                                qvars.push_back(qv);
                                qargs.push_back(qv);
                            }
                            query_term = th.exists(qvars, th.term(fn, qargs));
                        }
                    }
                }
                if (!query_term) {
                    push_var_scope();
                    Term* body = nullptr;
                    try {
                        for (const auto& [_, tv] : fp_vars_) {
                            bind_var(tv->name(), tv);
                        }
                        body = parse_term(lex);
                        pop_var_scope();
                    } catch (...) {
                        pop_var_scope();
                        throw;
                    }
                    if (!body->sort()->is_bool_sort()) {
                        throw SMTLIBException("Fixedpoint query must have sort Bool");
                    }
                    std::vector<TermVariable*> free_fp_vars;
                    if (!fp_vars_.empty()) {
                        std::unordered_set<TermVariable*> fp_set;
                        fp_set.reserve(fp_vars_.size() * 2 + 1);
                        for (const auto& [_, tv] : fp_vars_) fp_set.insert(tv);
                        std::unordered_set<TermVariable*> seen;
                        for (TermVariable* fv : body->free_vars()) {
                            if (fp_set.count(fv) && seen.insert(fv).second) {
                                free_fp_vars.push_back(fv);
                            }
                        }
                    }
                    query_term = free_fp_vars.empty()
                        ? body
                        : static_cast<Term*>(th.exists(free_fp_vars, body));
                }
                while (lex.peek().kind != TokKind::RParen) {
                    const Token& akw = lex.next();
                    if (akw.kind != TokKind::Keyword) {
                        throw SMTLIBException("Expected attribute keyword in query at line " +
                                              std::to_string(akw.line));
                    }
                    if (lex.peek().kind != TokKind::Keyword && lex.peek().kind != TokKind::RParen) {
                        (void)parse_sexpr(lex);
                    }
                }
                expect(lex, TokKind::RParen, "')'");
                if (hs) {
                    if (ignore_check_) {
                        hs->record_fp_query(query_term);
                    } else {
                        LBool res = hs->fp_query(query_term);
                        out_stream() << lbool_to_string(res) << "\n";
                        out_stream().flush();
                    }
                } else {
                    print_unsupported();
                }
            } else if (c == "check-allsat") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> preds;
                while (lex.peek().kind != TokKind::RParen) {
                    preds.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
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
                }
            } else if (c == "find-implied-equality") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> x, y;
                while (lex.peek().kind != TokKind::RParen) x.push_back(parse_term(lex));
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::LParen, "'('");
                while (lex.peek().kind != TokKind::RParen) y.push_back(parse_term(lex));
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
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
                }
            } else if (c == "get-consequences") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> asms, vars;
                while (lex.peek().kind != TokKind::RParen) asms.push_back(parse_term(lex));
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::LParen, "'('");
                while (lex.peek().kind != TokKind::RParen) vars.push_back(parse_term(lex));
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    std::vector<Term*> conseq;
                    LBool res = script_.get_consequences(asms, vars, conseq);
                    out_stream() << lbool_to_string(res) << "\n(";
                    for (size_t i = 0; i < conseq.size(); ++i) {
                        if (i > 0) out_stream() << "\n ";
                        out_stream() << print_term::format_term(conseq[i], options_.print_terms_cse());
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "set-initial-value") {
                Term* var = parse_term(lex);
                Term* val = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.set_initial_value(var, val);
                print_success();
            } else if (c == "prefer") {
                Term* fml = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.prefer(fml);
                print_success();
            } else if (c == "reset-preferences") {
                expect(lex, TokKind::RParen, "')'");
                script_.reset_preferences();
                print_success();
            } else if (c == "assert-soft") {
                Term* f = parse_term(lex);
                Rational weight = Rational::one();
                std::string id;
                while (lex.peek().kind == TokKind::Keyword) {
                    std::string kw = lex.next().text;
                    if (kw == ":weight") {
                        if (lex.peek().kind == TokKind::LParen) {
                            lex.next();
                            std::string op = expect_symbol(lex, "weight operator");
                            if (op == "/") {
                                Token ntok = lex.next();
                                Token dtok = lex.next();
                                expect(lex, TokKind::RParen, "')'");
                                if ((ntok.kind != TokKind::Numeral && ntok.kind != TokKind::Decimal) ||
                                    (dtok.kind != TokKind::Numeral && dtok.kind != TokKind::Decimal)) {
                                    throw SMTLIBException("Expected numeric operands in :weight division at line " +
                                                          std::to_string(ntok.line));
                                }
                                Rational nr = (ntok.kind == TokKind::Decimal)
                                    ? Rational::from_decimal_string(ntok.text)
                                    : Rational::value_of(BigInt(ntok.text));
                                Rational dr = (dtok.kind == TokKind::Decimal)
                                    ? Rational::from_decimal_string(dtok.text)
                                    : Rational::value_of(BigInt(dtok.text));
                                if (dr.is_zero()) {
                                    throw SMTLIBException("Division by zero in :weight at line " +
                                                          std::to_string(dtok.line));
                                }
                                weight = nr.div(dr);
                            } else {
                                throw SMTLIBException("Unsupported :weight expression at line " + std::to_string(lex.peek().line));
                            }
                        } else {
                            Token wt = lex.next();
                            if (wt.kind == TokKind::Numeral) {
                                weight = Rational::value_of(BigInt(wt.text));
                            } else if (wt.kind == TokKind::Decimal) {
                                weight = Rational::from_decimal_string(wt.text);
                            } else {
                                throw SMTLIBException("Expected numeric :weight at line " + std::to_string(wt.line));
                            }
                        }
                        if (!weight.is_rational() || weight.is_negative()) {
                            throw SMTLIBException("Soft constraint :weight must be finite and non-negative");
                        }
                    } else if (kw == ":id") {
                        id = expect_symbol(lex, "soft constraint id");
                    } else {
                        (void)parse_attr_value_string(lex);
                    }
                }
                expect(lex, TokKind::RParen, "')'");
                script_.assert_soft(f, weight, id);
                print_success();
            } else if (c == "maximize") {
                Term* obj = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.maximize(obj);
                print_success();
            } else if (c == "minimize") {
                Term* obj = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                script_.minimize(obj);
                print_success();
            } else if (c == "get-objectives") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    std::string objs = script_.get_objectives();
                    out_stream() << objs;
                    if (!objs.empty() && objs.back() != '\n') out_stream() << "\n";
                    out_stream().flush();
                }
            } else if (c == "get-assertions") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    auto as = script_.get_assertions();
                    out_stream() << "(";
                    for (size_t i = 0; i < as.size(); ++i) {
                        if (i > 0) out_stream() << "\n ";
                        out_stream() << print_term::format_term(as[i], options_.print_terms_cse());
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "get-proof") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    std::string ptxt = script_.get_proof_string();
                    if (!ptxt.empty()) {
                        out_stream() << ptxt;
                        if (ptxt.back() != '\n') out_stream() << "\n";
                    } else {
                        Term* proof = script_.get_proof();
                        out_stream() << print_term::format_term(proof, options_.print_terms_cse()) << "\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "get-unsat-core") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    auto core = script_.get_unsat_core();
                    out_stream() << "(";
                    for (size_t i = 0; i < core.size(); ++i) {
                        if (i > 0) out_stream() << " ";
                        out_stream() << print_term::format_term(core[i], false);
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "get-unsat-assumptions") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    auto ua = script_.get_unsat_assumptions();
                    out_stream() << "(";
                    for (size_t i = 0; i < ua.size(); ++i) {
                        if (i > 0) out_stream() << " ";
                        out_stream() << print_term::format_term(ua[i], false);
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "get-value") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> ts;
                while (lex.peek().kind != TokKind::RParen) {
                    ts.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    auto vals = script_.get_value(ts);
                    out_stream() << "(";
                    for (size_t i = 0; i < vals.size(); ++i) {
                        if (i > 0) out_stream() << "\n ";
                        out_stream() << "(" << print_term::format_term(vals[i].term, options_.print_terms_cse())
                                     << " " << print_term::format_term(vals[i].value, options_.print_terms_cse()) << ")";
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "get-assignment") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    auto as = script_.get_assignment();
                    out_stream() << "(";
                    for (size_t i = 0; i < as.size(); ++i) {
                        if (i > 0) out_stream() << "\n ";
                        out_stream() << "(" << print_term::quote_identifier(as[i].first)
                                     << " " << (as[i].second ? "true" : "false") << ")";
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "get-model") {
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    if (horn_mode_ && !had_check_sat_) {
                        if (!script_.theory().has_logic()) {
                            script_.set_logic("HORN");
                        }
                        LBool res = script_.check_sat();
                        out_stream() << lbool_to_string(res) << "\n";
                        out_stream().flush();
                        had_check_sat_ = true;
                    }
                    out_stream() << script_.get_model_string() << "\n";
                    out_stream().flush();
                }
            } else if (c == "get-model-core") {
                ModelCoresMode mode_override = ModelCoresMode::NONE;
                if (lex.peek().kind == TokKind::Keyword) {
                    std::string kw = lex.next().text;
                    if (kw == ":simple") mode_override = ModelCoresMode::SIMPLE;
                    else if (kw == ":non-implied") mode_override = ModelCoresMode::NON_IMPLIED;
                    else throw SMTLIBException("Invalid get-model-core mode: " + kw);
                }
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    out_stream() << script_.get_model_core_string(mode_override) << "\n";
                    out_stream().flush();
                }
            } else if (c == "block-model") {
                const Token& mtok = lex.next();
                if (mtok.kind != TokKind::Keyword) {
                    throw SMTLIBException("Expected :literals or :values in block-model at line " +
                                          std::to_string(mtok.line));
                }
                BlockModelsMode bmode;
                if (mtok.text == ":literals") bmode = BlockModelsMode::LITERALS;
                else if (mtok.text == ":values") bmode = BlockModelsMode::VALUES;
                else throw SMTLIBException("Invalid block-model mode: " + mtok.text +
                                           " (expected :literals or :values)");
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    script_.block_model(bmode);
                    print_success();
                }
            } else if (c == "block-model-values") {
                expect(lex, TokKind::LParen, "'('");
                std::vector<Term*> ts;
                while (lex.peek().kind != TokKind::RParen) {
                    ts.push_back(parse_term(lex));
                }
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    script_.block_model_values(ts);
                    print_success();
                }
            } else if (c == "get-timeout-core" || c == "get-timeout-core-assuming") {
                std::vector<Term*> assumps;
                if (c == "get-timeout-core-assuming") {
                    expect(lex, TokKind::LParen, "'('");
                    while (lex.peek().kind != TokKind::RParen) {
                        assumps.push_back(parse_term(lex));
                    }
                    expect(lex, TokKind::RParen, "')'");
                }
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    TimeoutCoreResult tc = script_.get_timeout_core(assumps);
                    out_stream() << lbool_to_string(tc.status) << "\n";
                    if (tc.status == LBool::UNSAT ||
                        (tc.status == LBool::UNKNOWN && tc.reason == ReasonUnknown::TIMEOUT)) {
                        out_stream() << "(\n";
                        const bool print_full = options_.print_cores_full();
                        for (size_t i = 0; i < tc.core.size(); ++i) {
                            if (!print_full && i < tc.core_names.size() && !tc.core_names[i].empty()) {
                                out_stream() << print_term::quote_identifier(tc.core_names[i]) << "\n";
                            } else {
                                Term* item = tc.core[i];
                                while (item && item->is_annotated()) item = item->as_annot()->subterm();
                                out_stream() << print_term::format_term(item ? item : tc.core[i], false) << "\n";
                            }
                        }
                        out_stream() << ")\n";
                    }
                    out_stream().flush();
                }
            } else if (c == "get-interpolants") {
                std::vector<Term*> partition;
                std::vector<int> start_of_subtree;
                while (lex.peek().kind != TokKind::RParen) {
                    parse_partition_node(lex, partition, start_of_subtree, 0);
                }
                expect(lex, TokKind::RParen, "')'");
                if (!ignore_check_) {
                    auto itps = script_.get_interpolants(partition, start_of_subtree);
                    out_stream() << "(";
                    for (size_t i = 0; i < itps.size(); ++i) {
                        if (i > 0) out_stream() << "\n ";
                        out_stream() << print_term::format_term(itps[i], options_.print_terms_cse());
                    }
                    out_stream() << ")\n";
                    out_stream().flush();
                }
            } else if (c == "simplify") {
                Term* term = parse_term(lex);
                expect(lex, TokKind::RParen, "')'");
                Term* s = script_.simplify(term);
                out_stream() << print_term::format_term(s, options_.print_terms_cse()) << "\n";
                out_stream().flush();
            } else if (c == "echo") {
                const Token& str_tok = lex.next();
                if (str_tok.kind != TokKind::String) throw SMTLIBException("Expected string for echo");
                std::string msg = script_.echo(str_tok.text);
                expect(lex, TokKind::RParen, "')'");
                out_stream() << print_term::quote_string(msg) << "\n";
                out_stream().flush();
            } else if (c == "include") {
                const Token& str_tok = lex.next();
                if (str_tok.kind != TokKind::String) throw SMTLIBException("Expected string filename for include");
                std::filesystem::path ip(str_tok.text);
                expect(lex, TokKind::RParen, "')'");
                if (ip.is_relative() && !current_dir_.empty()) {
                    ip = std::filesystem::path(current_dir_) / ip;
                }
                ++include_depth_;
                parse_file(ip.string());
                --include_depth_;
            } else if (c == "reset") {
                expect(lex, TokKind::RParen, "')'");
                script_.reset();
                script_dts_.clear();
                preseeded_dts_ = nullptr;
                had_check_sat_ = false;
                reset_fp_vars();
                print_success();
            } else if (c == "reset-assertions") {
                expect(lex, TokKind::RParen, "')'");
                script_.reset_assertions();
                while (!fp_var_marks_.empty()) pop_fp_var_scope();
                print_success();
            } else if (c == "timed") {
                auto t0 = std::chrono::steady_clock::now();
                SExpr inner = parse_sexpr(lex);
                expect(lex, TokKind::RParen, "')'");
                parse_string(inner.to_string(), "<timed>");
                auto t1 = std::chrono::steady_clock::now();
                double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
                options_.logger().info("Time: " + std::to_string(ms) + " ms");
            } else {
                int depth = 1;
                while (depth > 0) {
                    const Token& st = lex.next();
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
    if (horn_mode_ && include_depth_ == 0 && !exited_ && !had_error_ && !ignore_check_ && !had_check_sat_) {
        try {
            if (!script_.theory().has_logic()) {
                script_.set_logic("HORN");
            }
            LBool res = script_.check_sat();
            out_stream() << lbool_to_string(res) << "\n";
            out_stream().flush();
            had_check_sat_ = true;
        } catch (const std::exception& ex) {
            print_error(ex.what());
        }
    }
}

void SMTLIB2Parser::parse_partition_node(Lexer& lex, std::vector<Term*>& partition,
                                         std::vector<int>& start_of_subtree, int current_sub_start) {
    const Token& t = lex.peek(0);
    if (t.kind == TokKind::LParen) {
        const Token& first = lex.peek(1);
        bool is_subtree = false;
        if (first.kind == TokKind::LParen) {
            const Token& inner = lex.peek(2);
            if (!(inner.kind == TokKind::Symbol && (inner.text == "_" || inner.text == "as"))) {
                is_subtree = true;
            }
        } else if (first.kind == TokKind::Symbol) {
            std::string_view fn = first.text;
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
        const Token& u = lex.next();
        if (u.kind != TokKind::Symbol || u.text != "_") {
            throw SMTLIBException("Expected '_' in indexed identifier at line " + std::to_string(u.line));
        }
        name = expect_symbol(lex, "indexed symbol name");
        while (lex.peek().kind != TokKind::RParen) {
            const Token& idx = lex.next();
            if (idx.kind != TokKind::Numeral && idx.kind != TokKind::Symbol && idx.kind != TokKind::Hex) {
                throw SMTLIBException("Expected index numeral, symbol, or hexadecimal at line " + std::to_string(idx.line));
            }
            indices.push_back(idx.text);
        }
        expect(lex, TokKind::RParen, "')'");
    } else {
        name = expect_symbol(lex, "identifier");
    }
}

void SMTLIB2Parser::parse_identifier_to_stack(Lexer& lex, std::string_view& name, size_t indices_pos) {
    Theory& th = script_.theory();
    term_indices_stack_.resize(indices_pos);
    if (lex.peek().kind == TokKind::LParen) {
        lex.next(); // '('
        const Token& u = lex.next();
        if (u.kind != TokKind::Symbol || u.text != "_") {
            throw SMTLIBException("Expected '_' in indexed identifier at line " + std::to_string(u.line));
        }
        name = th.intern_string(expect_symbol_view(lex, "indexed symbol name"));
        while (lex.peek().kind != TokKind::RParen) {
            // Support Z3 qualified relation syntax inside (_ transitive-closure ((_ tree-order 0) (S S) Bool))
            // or (_ transitive-closure (R (S S) Bool))
            if (name == smtlib::TRANSITIVE_CLOSURE && lex.peek().kind == TokKind::LParen) {
                lex.next(); // '('
                size_t nested_ipos = term_indices_stack_.size();
                std::string_view inner_name;
                parse_identifier_to_stack(lex, inner_name, nested_ipos);
                std::vector<std::string_view> inner_idxs;
                for (size_t k = nested_ipos; k < term_indices_stack_.size(); ++k) {
                    inner_idxs.push_back(term_indices_stack_[k]);
                }
                term_indices_stack_.resize(nested_ipos);
                expect(lex, TokKind::LParen, "'('");
                std::vector<Sort*> dom;
                while (lex.peek().kind != TokKind::RParen) {
                    dom.push_back(parse_sort(lex, {}));
                }
                expect(lex, TokKind::RParen, "')'");
                Sort* ret = parse_sort(lex, {});
                expect(lex, TokKind::RParen, "')'");
                FunctionSymbol* base_fn = th.get_function_with_result(inner_name, inner_idxs, ret, dom);
                term_indices_stack_.emplace_back(th.register_tc_index_alias(base_fn));
                continue;
            }
            const Token& idx = lex.next();
            if (idx.kind != TokKind::Numeral && idx.kind != TokKind::Symbol && idx.kind != TokKind::Hex) {
                throw SMTLIBException("Expected index numeral, symbol, or hexadecimal at line " + std::to_string(idx.line));
            }
            term_indices_stack_.push_back(idx.text);
        }
        expect(lex, TokKind::RParen, "')'");
    } else {
        name = th.intern_string(expect_symbol_view(lex, "identifier"));
    }
}

void SMTLIB2Parser::parse_qual_identifier_to_stack(Lexer& lex, std::string_view& name,
                                                   size_t indices_pos, Sort*& as_sort) {
    as_sort = nullptr;
    if (lex.peek(0).kind == TokKind::LParen) {
        const Token& first = lex.peek(1);
        if (first.kind == TokKind::Symbol && first.text == "as") {
            lex.next(); // '('
            lex.next(); // 'as'
            parse_identifier_to_stack(lex, name, indices_pos);
            as_sort = parse_sort(lex, {});
            expect(lex, TokKind::RParen, "')'");
            return;
        }
    }
    parse_identifier_to_stack(lex, name, indices_pos);
}

Sort* SMTLIB2Parser::parse_sort(Lexer& lex, const std::unordered_map<std::string, Sort*>& sort_params) {
    struct SortFrame {
        std::string name;
        size_t indices_pos = 0;
        size_t args_pos = 0;
    };
    std::vector<SortFrame> frames;
    std::vector<std::string> idx_buf;

    const size_t base_args = sort_args_stack_.size();
    struct SortGuard {
        std::vector<Sort*>& st;
        size_t base;
        ~SortGuard() { st.resize(base); }
    } guard{sort_args_stack_, base_args};

    auto finish_sort = [&](Sort* s) -> Sort* {
        while (!frames.empty()) {
            SortFrame& f = frames.back();
            sort_args_stack_.push_back(s);
            if (lex.peek().kind != TokKind::RParen) return nullptr;
            lex.next(); // consume ')'
            SortFrame done = std::move(f);
            frames.pop_back();
            std::span<const std::string> idx_span(idx_buf.data() + done.indices_pos,
                                                  idx_buf.size() - done.indices_pos);
            std::span<Sort* const> args_span(sort_args_stack_.data() + done.args_pos,
                                             sort_args_stack_.size() - done.args_pos);
            s = resolve_sort_app(done.name, idx_span, args_span, sort_params);
            sort_args_stack_.resize(done.args_pos);
            idx_buf.resize(done.indices_pos);
        }
        return s;
    };

    while (true) {
        const Token& t = lex.peek();
        Sort* leaf = nullptr;
        if (t.kind == TokKind::Symbol) {
            std::string_view name = lex.next().text;
            leaf = resolve_sort_app(name, {}, {}, sort_params);
        } else if (t.kind == TokKind::LParen) {
            lex.next(); // '('
            if (lex.peek().kind == TokKind::Symbol && lex.peek().text == "_") {
                lex.next(); // '_'
                std::string name = expect_symbol(lex, "indexed sort name");
                size_t ipos = idx_buf.size();
                while (lex.peek().kind != TokKind::RParen) {
                    const Token& idx = lex.next();
                    if (idx.kind != TokKind::Numeral && idx.kind != TokKind::Symbol && idx.kind != TokKind::Hex) {
                        throw SMTLIBException("Expected index numeral, symbol, or hexadecimal at line " + std::to_string(idx.line));
                    }
                    idx_buf.push_back(idx.text);
                }
                expect(lex, TokKind::RParen, "')'");
                std::span<const std::string> idx_span(idx_buf.data() + ipos, idx_buf.size() - ipos);
                leaf = resolve_sort_app(name, idx_span, {}, sort_params);
                idx_buf.resize(ipos);
            } else {
                SortFrame f;
                f.indices_pos = idx_buf.size();
                f.args_pos = sort_args_stack_.size();
                if (lex.peek().kind == TokKind::LParen) {
                    lex.next(); // '('
                    const Token& u = lex.next();
                    if (u.kind != TokKind::Symbol || u.text != "_") {
                        throw SMTLIBException("Expected '_' in indexed identifier at line " + std::to_string(u.line));
                    }
                    f.name = expect_symbol(lex, "indexed symbol name");
                    while (lex.peek().kind != TokKind::RParen) {
                        const Token& idx = lex.next();
                        if (idx.kind != TokKind::Numeral && idx.kind != TokKind::Symbol && idx.kind != TokKind::Hex) {
                            throw SMTLIBException("Expected index numeral, symbol, or hexadecimal at line " + std::to_string(idx.line));
                        }
                        idx_buf.push_back(idx.text);
                    }
                    expect(lex, TokKind::RParen, "')'");
                } else {
                    f.name = expect_symbol(lex, "identifier");
                }
                if (sygus_mode_ && f.indices_pos == idx_buf.size() &&
                    f.name == smtlib::BITVEC && lex.peek().kind == TokKind::Numeral) {
                    std::string width_str = lex.next().text;
                    expect(lex, TokKind::RParen, "')'");
                    std::string width_arr[1] = {std::move(width_str)};
                    leaf = resolve_sort_app(smtlib::BITVEC, width_arr, {}, sort_params);
                } else if (lex.peek().kind == TokKind::RParen) {
                    lex.next();
                    std::span<const std::string> idx_span(idx_buf.data() + f.indices_pos,
                                                          idx_buf.size() - f.indices_pos);
                    leaf = resolve_sort_app(f.name, idx_span, {}, sort_params);
                    idx_buf.resize(f.indices_pos);
                } else {
                    frames.push_back(std::move(f));
                    continue;
                }
            }
        } else {
            throw SMTLIBException("Expected sort at line " + std::to_string(t.line));
        }

        if (Sort* done = finish_sort(leaf)) {
            return done;
        }
    }
}

Sort* SMTLIB2Parser::resolve_sort_app(std::string_view name,
                                      std::span<const std::string> indices,
                                      std::span<Sort* const> args,
                                      const std::unordered_map<std::string, Sort*>& sort_params) {
    if (indices.empty() && args.empty()) {
        if (!sort_params.empty()) {
            auto it = sort_params.find(std::string(name));
            if (it != sort_params.end()) return it->second;
        }
    }
    if (!script_.theory().has_logic()) {
        script_.set_logic("ALL");
    }
    sort_idx_sv_scratch_.clear();
    sort_idx_sv_scratch_.reserve(indices.size());
    for (const auto& s : indices) sort_idx_sv_scratch_.push_back(s);
    return script_.theory().get_sort(name, sort_idx_sv_scratch_, args);
}

Sort* SMTLIB2Parser::resolve_sort_from_sexpr(const SExpr& sx,
                                             const std::unordered_map<std::string, Sort*>& sort_params) {
    if (sx.kind == SExpr::Kind::Atom) {
        return resolve_sort_app(sx.text, {}, {}, sort_params);
    }
    if (sx.kind != SExpr::Kind::List || sx.children.empty()) {
        throw SMTLIBException("Expected sort expression");
    }
    if (sx.children[0].kind == SExpr::Kind::Atom && sx.children[0].text == "_") {
        if (sx.children.size() < 3 || sx.children[1].kind != SExpr::Kind::Atom) {
            throw SMTLIBException("Invalid indexed sort expression");
        }
        std::vector<std::string> indices;
        indices.reserve(sx.children.size() - 2);
        for (size_t i = 2; i < sx.children.size(); ++i) {
            if (sx.children[i].kind != SExpr::Kind::Atom) {
                throw SMTLIBException("Invalid sort index");
            }
            indices.push_back(sx.children[i].text);
        }
        return resolve_sort_app(sx.children[1].text, indices, {}, sort_params);
    }
    std::string name;
    std::vector<std::string> indices;
    if (sx.children[0].kind == SExpr::Kind::List && !sx.children[0].children.empty() &&
        sx.children[0].children[0].kind == SExpr::Kind::Atom &&
        sx.children[0].children[0].text == "_") {
        const auto& head = sx.children[0].children;
        if (head.size() < 3 || head[1].kind != SExpr::Kind::Atom) {
            throw SMTLIBException("Invalid indexed parametric sort");
        }
        name = head[1].text;
        for (size_t i = 2; i < head.size(); ++i) {
            if (head[i].kind != SExpr::Kind::Atom) throw SMTLIBException("Invalid sort index");
            indices.push_back(head[i].text);
        }
    } else if (sx.children[0].kind == SExpr::Kind::Atom) {
        name = sx.children[0].text;
        if (sygus_mode_ && name == smtlib::BITVEC && sx.children.size() == 2 &&
            sx.children[1].kind == SExpr::Kind::Atom && !sx.children[1].text.empty()) {
            bool all_digits = true;
            for (char ch : sx.children[1].text) {
                if (!is_digit_char(static_cast<unsigned char>(ch))) {
                    all_digits = false;
                    break;
                }
            }
            if (all_digits) {
                std::string width_arr[1] = {sx.children[1].text};
                return resolve_sort_app(smtlib::BITVEC, width_arr, {}, sort_params);
            }
        }
    } else {
        throw SMTLIBException("Expected sort constructor name");
    }
    std::vector<Sort*> args;
    args.reserve(sx.children.size() - 1);
    for (size_t i = 1; i < sx.children.size(); ++i) {
        args.push_back(resolve_sort_from_sexpr(sx.children[i], sort_params));
    }
    return resolve_sort_app(name, indices, args, sort_params);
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

Term* SMTLIB2Parser::parse_standalone_qualified_term(Lexer& lex, bool is_as) {
    Theory& th = script_.theory();
    lex.next(); // '('
    lex.next(); // '_' or 'as'
    if (!is_as) {
        std::string_view name = th.intern_string(expect_symbol_view(lex, "indexed symbol name"));
        size_t ipos = term_indices_stack_.size();
        while (lex.peek().kind != TokKind::RParen) {
            const Token& idx = lex.next();
            if (idx.kind != TokKind::Numeral && idx.kind != TokKind::Symbol && idx.kind != TokKind::Hex) {
                throw SMTLIBException("Expected index numeral, symbol, or hexadecimal at line " + std::to_string(idx.line));
            }
            term_indices_stack_.push_back(idx.text);
        }
        expect(lex, TokKind::RParen, "')'");
        term_idx_sv_scratch_.clear();
        for (size_t i = ipos; i < term_indices_stack_.size(); ++i) {
            term_idx_sv_scratch_.push_back(term_indices_stack_[i]);
        }
        Term* res = th.term(name, term_idx_sv_scratch_, nullptr, {});
        term_indices_stack_.resize(ipos);
        return res;
    }
    size_t ipos = term_indices_stack_.size();
    std::string_view name;
    parse_identifier_to_stack(lex, name, ipos);
    Sort* as_sort = parse_sort(lex, {});
    expect(lex, TokKind::RParen, "')'");
    term_idx_sv_scratch_.clear();
    for (size_t i = ipos; i < term_indices_stack_.size(); ++i) {
        term_idx_sv_scratch_.push_back(term_indices_stack_[i]);
    }
    Term* res = th.term(name, term_idx_sv_scratch_, as_sort, {});
    term_indices_stack_.resize(ipos);
    return res;
}

Term* SMTLIB2Parser::parse_term(Lexer& lex) {
    if (!script_.theory().has_logic()) {
        script_.set_logic(horn_mode_ ? "HORN" : "ALL");
    }
    Theory& th = script_.theory();

    struct StackGuard {
        SMTLIB2Parser& p;
        size_t args_sz, vars_sz, idx_sz, ann_sz, pat_sz, cpat_sz, mc_sz, vm_sz;
        ~StackGuard() {
            p.term_args_stack_.resize(args_sz);
            p.term_vars_stack_.resize(vars_sz);
            p.term_indices_stack_.resize(idx_sz);
            p.term_annots_stack_.resize(ann_sz);
            p.term_patterns_stack_.resize(pat_sz);
            p.term_cur_pat_stack_.resize(cpat_sz);
            p.term_match_cases_stack_.resize(mc_sz);
            while (p.var_marks_.size() > vm_sz) {
                p.pop_var_scope();
            }
        }
    } guard{
        *this,
        term_args_stack_.size(),
        term_vars_stack_.size(),
        term_indices_stack_.size(),
        term_annots_stack_.size(),
        term_patterns_stack_.size(),
        term_cur_pat_stack_.size(),
        term_match_cases_stack_.size(),
        var_marks_.size()
    };

    // Compact frame storing only offsets into the parser's reusable shared stacks.
    struct Frame {
        enum class Kind : uint8_t {
            App, LetVal, LetBody, QuantBody, LambdaBody, AnnotSub, AnnotPat, MatchScrut, MatchBody
        };
        Kind kind = Kind::App;
        int8_t quant = QuantifiedFormula::FORALL;
        std::string_view fname{};
        Sort* sort_ptr = nullptr;     // App: as_sort; Match: match_dsort
        SortSymbol* dsym = nullptr;   // Match: match_dsym
        Term* term_ptr = nullptr;     // Annot: annot_sub; Match: match_scrut
        size_t pos_a = 0;             // App: args_pos; Let: vals_pos; Annot: annots_pos; Match: cases_pos
        size_t pos_b = 0;             // App: indices_pos; Let/Quant/Lambda: vars_pos; Annot: patterns_pos
        size_t pos_c = 0;             // Annot: cur_pat_pos
    };
    std::vector<Frame> stack;

    auto start_next_match_case = [&](Frame& f) -> bool {
        if (lex.peek().kind == TokKind::RParen) {
            return false;
        }
        expect(lex, TokKind::LParen, "'('");
        MatchTerm::Case mc{};
        push_var_scope();
        if (lex.peek().kind == TokKind::LParen) {
            lex.next();
            std::string_view cname = th.intern_string(expect_symbol_view(lex, "constructor pattern"));
            const auto& ctors = f.dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == cname) {
                    mc.constructor = th.instantiate_dt_constructor(f.dsym, ci, f.sort_ptr->args());
                    break;
                }
            }
            if (!mc.constructor) throw SMTLIBException("Unknown constructor in match: " + std::string(cname));
            size_t idx = 0;
            while (lex.peek().kind != TokKind::RParen) {
                std::string_view vn = th.intern_string(expect_symbol_view(lex, "pattern variable"));
                if (idx >= mc.constructor->param_sorts().size()) {
                    throw SMTLIBException("Too many arguments for constructor " + std::string(cname) + " in match");
                }
                Sort* vs = mc.constructor->param_sorts()[idx++];
                TermVariable* tv = th.create_term_variable(vn, vs);
                mc.vars.push_back(tv);
                bind_var(tv->name(), tv);
            }
            if (idx != mc.constructor->param_sorts().size()) {
                throw SMTLIBException("Wrong number of arguments for constructor " + std::string(cname) + " in match");
            }
            expect(lex, TokKind::RParen, "')'");
        } else {
            std::string_view pname = th.intern_string(expect_symbol_view(lex, "pattern"));
            const auto& ctors = f.dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == pname && ctors[ci].selector_sorts.empty()) {
                    mc.constructor = th.instantiate_dt_constructor(f.dsym, ci, f.sort_ptr->args());
                    break;
                }
            }
            if (!mc.constructor) {
                TermVariable* tv = th.create_term_variable(pname, f.sort_ptr);
                mc.vars.push_back(tv);
                bind_var(tv->name(), tv);
            }
        }
        term_match_cases_stack_.push_back(std::move(mc));
        f.kind = Frame::Kind::MatchBody;
        return true;
    };

    auto parse_annot_tail = [&](Frame& f, Term*& out_term) -> bool {
        while (lex.peek().kind != TokKind::RParen) {
            const Token& akw = lex.next();
            if (akw.kind != TokKind::Keyword) {
                throw SMTLIBException("Expected annotation keyword at line " + std::to_string(akw.line));
            }
            Annotation ann;
            ann.key = th.intern_string(akw.text);
            if (akw.text == ":named") {
                std::string_view n = th.intern_string(expect_symbol_view(lex, "named label"));
                ann.value = n;
                script_.register_named_term(n, f.term_ptr);
                term_annots_stack_.push_back(std::move(ann));
            } else if (akw.text == ":pattern") {
                expect(lex, TokKind::LParen, "'('");
                term_annots_stack_.push_back(std::move(ann));
                if (lex.peek().kind == TokKind::RParen) {
                    lex.next();
                    std::vector<Term*> empty_pat;
                    term_annots_stack_.back().value = empty_pat;
                    term_patterns_stack_.push_back(std::move(empty_pat));
                    continue;
                }
                f.pos_c = term_cur_pat_stack_.size();
                f.kind = Frame::Kind::AnnotPat;
                return true;
            } else if (lex.peek().kind == TokKind::Keyword || lex.peek().kind == TokKind::RParen) {
                ann.value = std::monostate{};
                term_annots_stack_.push_back(std::move(ann));
            } else {
                SExpr sx = parse_sexpr(lex);
                ann.value = th.intern_string(sx.to_string());
                term_annots_stack_.push_back(std::move(ann));
            }
        }
        expect(lex, TokKind::RParen, "')'");
        if (term_patterns_stack_.size() > f.pos_b) {
            std::vector<std::vector<Term*>> pats(
                term_patterns_stack_.begin() + static_cast<ptrdiff_t>(f.pos_b),
                term_patterns_stack_.end());
            script_.register_pattern(f.term_ptr, pats);
            term_patterns_stack_.resize(f.pos_b);
        }
        std::span<const Annotation> ann_span(term_annots_stack_.data() + f.pos_a,
                                             term_annots_stack_.size() - f.pos_a);
        out_term = th.annotated_term(ann_span, f.term_ptr);
        term_annots_stack_.resize(f.pos_a);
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
        // Allow unary (str.++ s) -> s for compatibility with HornStr/Ostrich CHC benchmarks.
        if (fname == smtlib::STR_CONCAT && idx_sv.empty() && !as_sort && args.size() == 1 &&
            args[0] && args[0]->sort()->real_sort()->is_string_sort()) {
            return args[0];
        }
        return th.term(fname, idx_sv, as_sort, args);
    };

    auto parse_sorted_vars_to_stack = [&](size_t vars_pos) {
        expect(lex, TokKind::LParen, "'('");
        term_vars_stack_.resize(vars_pos);
        while (lex.peek().kind != TokKind::RParen) {
            expect(lex, TokKind::LParen, "'('");
            std::string_view vn = th.intern_string(expect_symbol_view(lex, "variable name"));
            Sort* vs = parse_sort(lex, {});
            expect(lex, TokKind::RParen, "')'");
            term_vars_stack_.push_back(th.create_term_variable(vn, vs));
        }
        expect(lex, TokKind::RParen, "')'");
    };

    auto finish_term = [&](Term* t) -> Term* {
        while (!stack.empty()) {
            Frame& f = stack.back();
            if (f.kind == Frame::Kind::App) {
                term_args_stack_.push_back(t);
                if (lex.peek().kind != TokKind::RParen) return nullptr;
                lex.next(); // consume ')'
                Frame done = f;
                stack.pop_back();
                term_idx_sv_scratch_.clear();
                for (size_t i = done.pos_b; i < term_indices_stack_.size(); ++i) {
                    term_idx_sv_scratch_.push_back(term_indices_stack_[i]);
                }
                std::span<Term* const> args_span(term_args_stack_.data() + done.pos_a,
                                                 term_args_stack_.size() - done.pos_a);
                t = build_parsed_app(done.fname, term_idx_sv_scratch_, done.sort_ptr, args_span);
                term_args_stack_.resize(done.pos_a);
                term_indices_stack_.resize(done.pos_b);
            } else if (f.kind == Frame::Kind::LetVal) {
                expect(lex, TokKind::RParen, "')'");
                term_vars_stack_.push_back(th.create_term_variable(f.fname, t->sort()));
                term_args_stack_.push_back(t);
                if (lex.peek().kind != TokKind::RParen) {
                    expect(lex, TokKind::LParen, "'('");
                    f.fname = th.intern_string(expect_symbol_view(lex, "let variable name"));
                    return nullptr;
                }
                expect(lex, TokKind::RParen, "')'");
                push_var_scope();
                for (size_t i = f.pos_b; i < term_vars_stack_.size(); ++i) {
                    bind_var(term_vars_stack_[i]->name(), term_vars_stack_[i]);
                }
                f.kind = Frame::Kind::LetBody;
                return nullptr;
            } else if (f.kind == Frame::Kind::LetBody) {
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                Frame done = f;
                stack.pop_back();
                std::span<TermVariable* const> vars_span(term_vars_stack_.data() + done.pos_b,
                                                         term_vars_stack_.size() - done.pos_b);
                std::span<Term* const> vals_span(term_args_stack_.data() + done.pos_a,
                                                 term_args_stack_.size() - done.pos_a);
                t = th.let(vars_span, vals_span, t);
                term_vars_stack_.resize(done.pos_b);
                term_args_stack_.resize(done.pos_a);
            } else if (f.kind == Frame::Kind::QuantBody) {
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                Frame done = f;
                stack.pop_back();
                std::span<TermVariable* const> vars_span(term_vars_stack_.data() + done.pos_b,
                                                         term_vars_stack_.size() - done.pos_b);
                if (vars_span.empty()) {
                    term_vars_stack_.resize(done.pos_b);
                    throw SMTLIBException("Quantifier requires at least one bound variable");
                }
                t = th.quantified_formula(done.quant, vars_span, t);
                term_vars_stack_.resize(done.pos_b);
            } else if (f.kind == Frame::Kind::LambdaBody) {
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                Frame done = f;
                stack.pop_back();
                std::span<TermVariable* const> vars_span(term_vars_stack_.data() + done.pos_b,
                                                         term_vars_stack_.size() - done.pos_b);
                t = th.lambda(vars_span, t);
                term_vars_stack_.resize(done.pos_b);
            } else if (f.kind == Frame::Kind::AnnotSub) {
                f.term_ptr = t;
                if (parse_annot_tail(f, t)) return nullptr;
                stack.pop_back();
            } else if (f.kind == Frame::Kind::AnnotPat) {
                term_cur_pat_stack_.push_back(t);
                if (lex.peek().kind != TokKind::RParen) return nullptr;
                lex.next();
                std::vector<Term*> pat(
                    term_cur_pat_stack_.begin() + static_cast<ptrdiff_t>(f.pos_c),
                    term_cur_pat_stack_.end());
                term_cur_pat_stack_.resize(f.pos_c);
                term_annots_stack_.back().value = pat;
                term_patterns_stack_.push_back(std::move(pat));
                if (parse_annot_tail(f, t)) return nullptr;
                stack.pop_back();
            } else if (f.kind == Frame::Kind::MatchScrut) {
                f.term_ptr = t;
                f.sort_ptr = t->sort()->real_sort();
                if (!f.sort_ptr->is_datatype_sort()) {
                    throw SMTLIBException("match scrutinee must be datatype sort");
                }
                f.dsym = f.sort_ptr->symbol();
                expect(lex, TokKind::LParen, "'('");
                if (start_next_match_case(f)) return nullptr;
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                Frame done = f;
                stack.pop_back();
                std::span<const MatchTerm::Case> cases_span(
                    term_match_cases_stack_.data() + done.pos_a,
                    term_match_cases_stack_.size() - done.pos_a);
                t = th.match(done.term_ptr, cases_span);
                term_match_cases_stack_.resize(done.pos_a);
            } else { // Frame::Kind::MatchBody
                term_match_cases_stack_.back().body = t;
                pop_var_scope();
                expect(lex, TokKind::RParen, "')'");
                if (start_next_match_case(f)) return nullptr;
                expect(lex, TokKind::RParen, "')'");
                expect(lex, TokKind::RParen, "')'");
                Frame done = f;
                stack.pop_back();
                std::span<const MatchTerm::Case> cases_span(
                    term_match_cases_stack_.data() + done.pos_a,
                    term_match_cases_stack_.size() - done.pos_a);
                t = th.match(done.term_ptr, cases_span);
                term_match_cases_stack_.resize(done.pos_a);
            }
        }
        return t;
    };

    while (true) {
        const Token& t = lex.peek(0);
        Term* leaf = nullptr;
        if (t.kind == TokKind::Numeral) {
            leaf = th.numeral(lex.next().text);
        } else if (t.kind == TokKind::Decimal) {
            leaf = th.decimal(lex.next().text);
        } else if (t.kind == TokKind::Hex) {
            leaf = th.hexadecimal(lex.next().text);
        } else if (t.kind == TokKind::Binary) {
            leaf = th.binary(lex.next().text);
        } else if (t.kind == TokKind::FiniteField) {
            std::string_view sv = lex.next().text;
            sv.remove_prefix(2); // "#f"
            size_t mpos = sv.find_first_of("mM");
            BigInt val(sv.substr(0, mpos));
            BigInt p(sv.substr(mpos + 1));
            leaf = th.ff_const(val, p);
        } else if (t.kind == TokKind::String) {
            leaf = th.string_lit_from_smtlib(lex.next().text);
        } else if (t.kind == TokKind::Symbol) {
            const Token& sym = lex.next();
            std::string_view sv = sym.text;
            if (Term* local = lookup_local_var(sv)) leaf = local;
            else if (!sym.quoted_symbol && sv == "true") leaf = th.true_term();
            else if (!sym.quoted_symbol && sv == "false") leaf = th.false_term();
            else if (Term* named = script_.lookup_named_term(sv)) leaf = named;
            else if (sygus_mode_ && !sym.quoted_symbol && sv.size() >= 2 && sv[0] == '-' &&
                     is_digit_char(static_cast<unsigned char>(sv[1])) &&
                     th.lookup_declared_fun(sv) == nullptr) {
                std::string_view mag = sv.substr(1);
                size_t dot_pos = mag.find('.');
                bool valid_num = false;
                if (dot_pos == std::string_view::npos) {
                    valid_num = true;
                    for (char ch : mag) {
                        if (!is_digit_char(static_cast<unsigned char>(ch))) {
                            valid_num = false;
                            break;
                        }
                    }
                    if (valid_num) {
                        Term* pos = th.numeral(mag);
                        Term* arg[1] = {pos};
                        leaf = th.term(smtlib::MINUS, {}, nullptr, arg);
                    }
                } else if (dot_pos > 0 && dot_pos + 1 < mag.size()) {
                    valid_num = true;
                    for (size_t idx = 0; idx < mag.size(); ++idx) {
                        if (idx == dot_pos) continue;
                        if (!is_digit_char(static_cast<unsigned char>(mag[idx]))) {
                            valid_num = false;
                            break;
                        }
                    }
                    if (valid_num) {
                        Term* pos = th.decimal(mag);
                        Term* arg[1] = {pos};
                        leaf = th.term(smtlib::MINUS, {}, nullptr, arg);
                    }
                }
                if (!valid_num) leaf = th.term(sv);
            } else leaf = th.term(sv);
        } else if (t.kind == TokKind::LParen) {
            const Token& first = lex.peek(1);
            if (first.kind == TokKind::Symbol && !first.quoted_symbol) {
                std::string_view kw = first.text;
                if (kw == "let") {
                    lex.next(); // '('
                    lex.next(); // 'let'
                    expect(lex, TokKind::LParen, "'('");
                    Frame f;
                    f.kind = Frame::Kind::LetVal;
                    f.pos_a = term_args_stack_.size();
                    f.pos_b = term_vars_stack_.size();
                    if (lex.peek().kind == TokKind::RParen) {
                        lex.next();
                        push_var_scope();
                        f.kind = Frame::Kind::LetBody;
                    } else {
                        expect(lex, TokKind::LParen, "'('");
                        f.fname = th.intern_string(expect_symbol_view(lex, "let variable name"));
                    }
                    stack.push_back(f);
                    continue;
                }
                if (kw == "forall" || kw == "exists") {
                    bool is_forall = (kw == "forall");
                    lex.next(); // '('
                    lex.next(); // kw
                    Frame f;
                    f.kind = Frame::Kind::QuantBody;
                    f.quant = static_cast<int8_t>(is_forall ? QuantifiedFormula::FORALL : QuantifiedFormula::EXISTS);
                    f.pos_b = term_vars_stack_.size();
                    parse_sorted_vars_to_stack(f.pos_b);
                    push_var_scope();
                    for (size_t i = f.pos_b; i < term_vars_stack_.size(); ++i) {
                        bind_var(term_vars_stack_[i]->name(), term_vars_stack_[i]);
                    }
                    stack.push_back(f);
                    continue;
                }
                if (kw == "lambda") {
                    lex.next(); // '('
                    lex.next(); // 'lambda'
                    Frame f;
                    f.kind = Frame::Kind::LambdaBody;
                    f.pos_b = term_vars_stack_.size();
                    parse_sorted_vars_to_stack(f.pos_b);
                    push_var_scope();
                    for (size_t i = f.pos_b; i < term_vars_stack_.size(); ++i) {
                        bind_var(term_vars_stack_[i]->name(), term_vars_stack_[i]);
                    }
                    stack.push_back(f);
                    continue;
                }
                if (kw == "match") {
                    lex.next(); // '('
                    lex.next(); // 'match'
                    Frame f;
                    f.kind = Frame::Kind::MatchScrut;
                    f.pos_a = term_match_cases_stack_.size();
                    stack.push_back(f);
                    continue;
                }
                if (kw == "!") {
                    lex.next(); // '('
                    lex.next(); // '!'
                    Frame f;
                    f.kind = Frame::Kind::AnnotSub;
                    f.pos_a = term_annots_stack_.size();
                    f.pos_b = term_patterns_stack_.size();
                    stack.push_back(f);
                    continue;
                }
                if (kw == "_" || kw == "as") {
                    leaf = parse_standalone_qualified_term(lex, kw == "as");
                } else {
                    lex.next(); // '('
                    Frame f;
                    f.kind = Frame::Kind::App;
                    f.pos_a = term_args_stack_.size();
                    f.pos_b = term_indices_stack_.size();
                    f.fname = th.intern_string(lex.next().text);
                    if (lex.peek().kind == TokKind::RParen) {
                        lex.next();
                        leaf = th.term(f.fname, {}, nullptr, {});
                    } else {
                        stack.push_back(f);
                        continue;
                    }
                }
            } else {
                // Qualified head ((_ ...) ...) or ((as ...) ...)
                lex.next(); // '('
                Frame f;
                f.kind = Frame::Kind::App;
                f.pos_a = term_args_stack_.size();
                f.pos_b = term_indices_stack_.size();
                parse_qual_identifier_to_stack(lex, f.fname, f.pos_b, f.sort_ptr);
                if (lex.peek().kind == TokKind::RParen) {
                    lex.next();
                    term_idx_sv_scratch_.clear();
                    for (size_t i = f.pos_b; i < term_indices_stack_.size(); ++i) {
                        term_idx_sv_scratch_.push_back(term_indices_stack_[i]);
                    }
                    leaf = th.term(f.fname, term_idx_sv_scratch_, f.sort_ptr, {});
                    term_indices_stack_.resize(f.pos_b);
                } else {
                    stack.push_back(f);
                    continue;
                }
            }
        } else {
            throw SMTLIBException("Unexpected token '" + std::string(token_display(t)) +
                                  "' in term at line " + std::to_string(t.line));
        }

        if (Term* done = finish_term(leaf)) {
            return done;
        }
    }
}

SExpr SMTLIB2Parser::parse_sexpr(Lexer& lex) {
    std::vector<size_t> list_pos;
    std::vector<SExpr> items;

    while (true) {
        const Token& t = lex.next();
        if (t.kind == TokKind::LParen) {
            list_pos.push_back(items.size());
            continue;
        }
        if (t.kind == TokKind::RParen) {
            if (list_pos.empty()) {
                throw SMTLIBException("Unexpected ')' at line " + std::to_string(t.line));
            }
            size_t start = list_pos.back();
            list_pos.pop_back();
            SExpr list;
            list.kind = SExpr::Kind::List;
            list.children.reserve(items.size() - start);
            for (size_t i = start; i < items.size(); ++i) {
                list.children.push_back(std::move(items[i]));
            }
            items.resize(start);
            items.push_back(std::move(list));
            if (list_pos.empty()) return std::move(items.back());
            continue;
        }
        if (t.kind == TokKind::Eof) {
            if (!list_pos.empty()) {
                throw SMTLIBException("Expected ')', got '<eof>' at line " + std::to_string(t.line));
            }
            SExpr eof_sx;
            eof_sx.kind = SExpr::Kind::Atom;
            return eof_sx;
        }
        SExpr sx;
        if (t.kind == TokKind::String) {
            sx.kind = SExpr::Kind::String;
            sx.text = t.text;
        } else if (t.kind == TokKind::Keyword) {
            sx.kind = SExpr::Kind::Keyword;
            sx.text = t.text;
        } else {
            sx.kind = SExpr::Kind::Atom;
            sx.text = t.text;
        }
        if (list_pos.empty()) return sx;
        items.push_back(std::move(sx));
    }
}

std::string SMTLIB2Parser::parse_attr_value_string(Lexer& lex) {
    const Token& t = lex.peek();
    if (t.kind == TokKind::String) {
        return lex.next().text;
    }
    return parse_sexpr(lex).to_string();
}

std::string SMTLIB2Parser::capture_balanced_sexpr_as_source(Lexer& lex) {
    expect(lex, TokKind::LParen, "'('");
    std::string out = "(";
    int depth = 1;
    bool need_space = false;
    while (depth > 0) {
        const Token& t = lex.next();
        if (t.kind == TokKind::Eof) {
            throw SMTLIBException("Unexpected EOF inside SyGuS grammar rule list");
        }
        if (t.kind == TokKind::LParen) {
            if (need_space) out.push_back(' ');
            out.push_back('(');
            ++depth;
            need_space = false;
            continue;
        }
        if (t.kind == TokKind::RParen) {
            out.push_back(')');
            --depth;
            need_space = true;
            continue;
        }
        if (need_space) out.push_back(' ');
        if (t.kind == TokKind::String) {
            out.append(print_term::quote_string(t.text));
        } else if (t.kind == TokKind::Symbol && t.quoted_symbol) {
            out.push_back('|');
            out.append(t.text);
            out.push_back('|');
        } else {
            out.append(t.text);
        }
        need_space = true;
    }
    return out;
}

void SMTLIB2Parser::parse_sygus_nt_rules(
    Lexer& lex,
    sygus::SygusGrammar& grammar,
    sygus::NtId nt_id,
    std::span<TermVariable* const> formal_params,
    const std::unordered_map<TermVariable*, sygus::NtId>& placeholder_to_nt,
    bool is_abduct_or_find_synth) {
    Theory& th = script_.theory();
    Sort* nt_sort = grammar.nt(nt_id).sort;

    expect(lex, TokKind::LParen, "'('");
    while (lex.peek().kind != TokKind::RParen) {
        // Check SyGuS grammar meta-rules: (Constant <Sort>), (Variable <Sort>),
        // (InputVariable <Sort>), (LocalVariable <Sort>).
        if (lex.peek(0).kind == TokKind::LParen &&
            lex.peek(1).kind == TokKind::Symbol && !lex.peek(1).quoted_symbol) {
            std::string_view mkw = lex.peek(1).text;
            if (mkw == "Constant" && th.lookup_declared_fun("Constant") == nullptr) {
                lex.next(); // '('
                lex.next(); // 'Constant'
                Sort* cs = parse_sort(lex, {})->real_sort();
                expect(lex, TokKind::RParen, "')'");
                if (!cs->equals_sort(nt_sort)) {
                    throw SMTLIBException("Sort mismatch in (Constant " + cs->to_string() +
                                          ") for nonterminal '" + grammar.nt(nt_id).name +
                                          "' of sort " + nt_sort->to_string());
                }
                grammar.add_rule(nt_id, sygus::GrammarRule::make_any_constant());
                continue;
            }
            if ((mkw == "Variable" || mkw == "InputVariable" || mkw == "LocalVariable") &&
                th.lookup_declared_fun(mkw) == nullptr) {
                std::string mkw_copy(mkw);
                lex.next(); // '('
                lex.next(); // keyword
                Sort* vs = parse_sort(lex, {})->real_sort();
                expect(lex, TokKind::RParen, "')'");
                if (!vs->equals_sort(nt_sort)) {
                    throw SMTLIBException("Sort mismatch in (" + mkw_copy + " " + vs->to_string() +
                                          ") for nonterminal '" + grammar.nt(nt_id).name +
                                          "' of sort " + nt_sort->to_string());
                }
                if (!formal_params.empty()) {
                    for (TermVariable* fp : formal_params) {
                        if (fp->sort()->real_sort()->equals_sort(vs)) {
                            grammar.add_rule(nt_id, sygus::GrammarRule::make_var(fp));
                        }
                    }
                } else if (is_abduct_or_find_synth) {
                    for (FunctionSymbol* fs : th.all_declared_funs_order()) {
                        if (!fs || fs->num_params() != 0 || !fs->is_uninterpreted() ||
                            fs->is_defined() || fs->is_constructor()) {
                            continue;
                        }
                        if (th.lookup_declared_fun(fs->name()) != fs) continue;
                        if (fs->return_sort()->real_sort()->equals_sort(vs)) {
                            grammar.add_rule(nt_id, sygus::GrammarRule::make_var(th.term(fs)));
                        }
                    }
                }
                continue;
            }
        }

        Term* rule_term = parse_term(lex);
        if (!rule_term->sort()->real_sort()->equals_sort(nt_sort)) {
            if (th.is_ira() && nt_sort->is_real_sort() && rule_term->sort()->is_int_sort()) {
                rule_term = th.promote_to_real(rule_term);
            } else {
                throw SMTLIBException("Grammar rule sort mismatch for nonterminal '" +
                                      grammar.nt(nt_id).name + "': expected " +
                                      nt_sort->to_string() + ", got " +
                                      rule_term->sort()->to_string());
            }
        }

        // Case 1: Bare variable (either a nonterminal chain rule A -> B or a formal parameter).
        if (rule_term->is_variable()) {
            auto it = placeholder_to_nt.find(rule_term->as_var());
            if (it != placeholder_to_nt.end()) {
                grammar.add_rule(nt_id, sygus::GrammarRule::make_chain(th, nt_sort, it->second));
            } else {
                grammar.add_rule(nt_id, sygus::GrammarRule::make_var(rule_term));
            }
            continue;
        }

        // Case 2: Direct operator application whose arguments are all nonterminal placeholders.
        if (rule_term->is_application() && rule_term->as_app()->num_params() > 0) {
            const auto* app = rule_term->as_app();
            bool all_nt_args = true;
            std::vector<sygus::NtId> arg_nts;
            arg_nts.reserve(app->num_params());
            for (Term* arg : app->parameters()) {
                if (!arg->is_variable()) {
                    all_nt_args = false;
                    break;
                }
                auto it = placeholder_to_nt.find(arg->as_var());
                if (it == placeholder_to_nt.end()) {
                    all_nt_args = false;
                    break;
                }
                arg_nts.push_back(it->second);
            }
            if (all_nt_args) {
                grammar.add_rule(nt_id,
                                 sygus::GrammarRule::make_op(app->function(), std::move(arg_nts)));
                continue;
            }
        }

        // Case 3: Check whether any nonterminal placeholder occurs inside rule_term.
        bool has_nt_placeholder = false;
        for (TermVariable* fv : rule_term->free_vars()) {
            if (placeholder_to_nt.count(fv)) {
                has_nt_placeholder = true;
                break;
            }
        }

        if (!has_nt_placeholder) {
            // In-scope 0-ary uninterpreted symbol (e.g., declared SMT constant in abduct/find-synth).
            if (rule_term->is_application() && rule_term->as_app()->num_params() == 0 &&
                rule_term->as_app()->function()->is_uninterpreted() &&
                !rule_term->as_app()->function()->is_defined() &&
                !rule_term->as_app()->function()->is_constructor()) {
                grammar.add_rule(nt_id, sygus::GrammarRule::make_var(rule_term));
            } else if (rule_term->free_vars().empty()) {
                grammar.add_rule(nt_id, sygus::GrammarRule::make_constant(rule_term));
            } else {
                grammar.add_rule(nt_id, sygus::GrammarRule::make_template(rule_term, {}, {}));
            }
            continue;
        }

        // Case 4: Compound template rule — allocate a distinct fresh slot per placeholder occurrence
        // so repeated nonterminals such as `(+ (* 2 Start) Start)` instantiate independently.
        std::vector<TermVariable*> slots;
        std::vector<sygus::NtId> arg_nts;
        auto replace_placeholders = [&](auto&& self, Term* t) -> Term* {
            if (!t) return nullptr;
            switch (t->kind()) {
                case TermKind::Constant:
                    return t;
                case TermKind::Variable: {
                    auto it = placeholder_to_nt.find(t->as_var());
                    if (it != placeholder_to_nt.end()) {
                        TermVariable* slot =
                            th.create_fresh_term_variable("__sygus_slot", t->sort()->real_sort());
                        slots.push_back(slot);
                        arg_nts.push_back(it->second);
                        return slot;
                    }
                    return t;
                }
                case TermKind::Application: {
                    auto* app = t->as_app();
                    std::vector<Term*> nargs;
                    nargs.reserve(app->num_params());
                    bool ch = false;
                    for (Term* p : app->parameters()) {
                        Term* np = self(self, p);
                        ch |= (np != p);
                        nargs.push_back(np);
                    }
                    return ch ? th.term(app->function(), nargs) : t;
                }
                case TermKind::Let: {
                    auto* lt = t->as_let();
                    std::vector<Term*> nvals;
                    nvals.reserve(lt->values().size());
                    bool ch = false;
                    for (Term* v : lt->values()) {
                        Term* nv = self(self, v);
                        ch |= (nv != v);
                        nvals.push_back(nv);
                    }
                    Term* nbody = self(self, lt->subterm());
                    ch |= (nbody != lt->subterm());
                    return ch ? th.let(lt->variables(), nvals, nbody) : t;
                }
                case TermKind::Quantified: {
                    auto* q = t->as_quant();
                    Term* nb = self(self, q->subformula());
                    return (nb != q->subformula())
                               ? th.quantified_formula(q->quantifier(), q->variables(), nb)
                               : t;
                }
                case TermKind::Lambda: {
                    auto* lm = t->as_lambda();
                    Term* nb = self(self, lm->subterm());
                    return (nb != lm->subterm()) ? th.lambda(lm->variables(), nb) : t;
                }
                case TermKind::Annotated: {
                    auto* an = t->as_annot();
                    Term* ns = self(self, an->subterm());
                    return (ns != an->subterm()) ? th.annotated_term(an->annotations(), ns) : t;
                }
                case TermKind::Match: {
                    auto* mt = t->as_match();
                    Term* nd = self(self, mt->data_term());
                    bool ch = (nd != mt->data_term());
                    std::vector<MatchTerm::Case> ncases(mt->cases().begin(), mt->cases().end());
                    for (auto& mc : ncases) {
                        Term* nb = self(self, mc.body);
                        ch |= (nb != mc.body);
                        mc.body = nb;
                    }
                    return ch ? th.match(nd, ncases) : t;
                }
            }
            return t;
        };
        Term* tmpl = replace_placeholders(replace_placeholders, rule_term);
        grammar.add_rule(
            nt_id, sygus::GrammarRule::make_template(tmpl, std::move(slots), std::move(arg_nts)));
    }
    expect(lex, TokKind::RParen, "')'");
}

sygus::SygusGrammar SMTLIB2Parser::parse_sygus_grammar(
    Lexer& lex,
    std::span<TermVariable* const> formal_params,
    Sort* expected_start_sort,
    bool is_abduct_or_find_synth) {
    Theory& th = script_.theory();
    sygus::SygusGrammar grammar;
    grammar.formal_params.assign(formal_params.begin(), formal_params.end());
    grammar.start_nt = 0;

    expect(lex, TokKind::LParen, "'('");
    if (lex.peek().kind == TokKind::RParen) {
        throw SMTLIBException("Empty SyGuS grammar");
    }

    // Peek at the first nonterminal entry to distinguish:
    //   SyGuS-IF 2.1 two-list syntax:  ((NT1 Sort1) ...) ((NT1 Sort1 (r1 ...)) ...)
    //   Legacy SyGuS 1.0 single-list:  ((NT1 Sort1 (r1 ...)) ...)
    expect(lex, TokKind::LParen, "'('");
    std::string first_name = expect_symbol(lex, "nonterminal name");
    Sort* first_sort = parse_sort(lex, {})->real_sort();

    bool legacy_single_list = false;
    std::vector<std::pair<sygus::NtId, std::string>> legacy_rule_sources;

    if (lex.peek().kind == TokKind::RParen) {
        // SyGuS-IF 2.1 two-list syntax
        lex.next(); // consume ')'
        grammar.add_nonterminal(std::move(first_name), first_sort);
        while (lex.peek().kind != TokKind::RParen) {
            expect(lex, TokKind::LParen, "'('");
            std::string nt_name = expect_symbol(lex, "nonterminal name");
            Sort* nt_sort = parse_sort(lex, {})->real_sort();
            expect(lex, TokKind::RParen, "')'");
            if (grammar.find_nonterminal(nt_name) != sygus::kInvalidNt) {
                throw SMTLIBException("Duplicate grammar nonterminal: " + nt_name);
            }
            grammar.add_nonterminal(std::move(nt_name), nt_sort);
        }
        expect(lex, TokKind::RParen, "')'");
    } else if (lex.peek().kind == TokKind::LParen) {
        // Legacy SyGuS 1.0 single-list syntax (capture rule lists in pass 1 so forward NT
        // references resolve cleanly in pass 2).
        legacy_single_list = true;
        sygus::NtId first_id = grammar.add_nonterminal(std::move(first_name), first_sort);
        legacy_rule_sources.emplace_back(first_id, capture_balanced_sexpr_as_source(lex));
        expect(lex, TokKind::RParen, "')'");
        while (lex.peek().kind != TokKind::RParen) {
            expect(lex, TokKind::LParen, "'('");
            std::string nt_name = expect_symbol(lex, "nonterminal name");
            Sort* nt_sort = parse_sort(lex, {})->real_sort();
            if (grammar.find_nonterminal(nt_name) != sygus::kInvalidNt) {
                throw SMTLIBException("Duplicate grammar nonterminal: " + nt_name);
            }
            sygus::NtId nid = grammar.add_nonterminal(std::move(nt_name), nt_sort);
            legacy_rule_sources.emplace_back(nid, capture_balanced_sexpr_as_source(lex));
            expect(lex, TokKind::RParen, "')'");
        }
        expect(lex, TokKind::RParen, "')'");
    } else {
        throw SMTLIBException("Expected ')' or '(' after nonterminal sort at line " +
                              std::to_string(lex.peek().line));
    }

    if (expected_start_sort != nullptr &&
        !grammar.start_sort()->equals_sort(expected_start_sort->real_sort())) {
        throw SMTLIBException("SyGuS grammar start sort mismatch: expected " +
                              expected_start_sort->real_sort()->to_string() + ", got " +
                              grammar.start_sort()->to_string());
    }

    // Create globally fresh placeholder TermVariables (one per nonterminal) so nonterminals
    // never collide with formal parameters or declare-var symbols.
    std::vector<TermVariable*> nt_placeholders;
    nt_placeholders.reserve(grammar.num_nonterminals());
    std::unordered_map<TermVariable*, sygus::NtId> placeholder_to_nt;
    placeholder_to_nt.reserve(grammar.num_nonterminals() * 2 + 1);
    for (sygus::NtId id = 0; id < grammar.num_nonterminals(); ++id) {
        TermVariable* ph =
            th.create_fresh_term_variable("__sygus_nt_" + grammar.nt(id).name, grammar.nt(id).sort);
        nt_placeholders.push_back(ph);
        placeholder_to_nt[ph] = id;
    }

    push_var_scope();
    struct VarScopeGuard {
        SMTLIB2Parser& p;
        ~VarScopeGuard() { p.pop_var_scope(); }
    } scope_guard{*this};

    for (TermVariable* fp : formal_params) {
        bind_var(fp->name(), fp);
    }
    for (sygus::NtId id = 0; id < grammar.num_nonterminals(); ++id) {
        bind_var(th.intern_string(grammar.nt(id).name), nt_placeholders[id]);
    }

    if (legacy_single_list) {
        for (const auto& [nid, src] : legacy_rule_sources) {
            Lexer rlex(src);
            parse_sygus_nt_rules(rlex, grammar, nid, formal_params, placeholder_to_nt,
                                 is_abduct_or_find_synth);
        }
    } else {
        expect(lex, TokKind::LParen, "'('");
        while (lex.peek().kind != TokKind::RParen) {
            expect(lex, TokKind::LParen, "'('");
            std::string nt_name = expect_symbol(lex, "nonterminal name");
            Sort* nt_sort = parse_sort(lex, {})->real_sort();
            sygus::NtId nid = grammar.find_nonterminal(nt_name);
            if (nid == sygus::kInvalidNt) {
                throw SMTLIBException("Undeclared grammar nonterminal: " + nt_name);
            }
            if (!nt_sort->equals_sort(grammar.nt(nid).sort)) {
                throw SMTLIBException("Sort mismatch for grammar nonterminal '" + nt_name +
                                      "': expected " + grammar.nt(nid).sort->to_string() +
                                      ", got " + nt_sort->to_string());
            }
            parse_sygus_nt_rules(lex, grammar, nid, formal_params, placeholder_to_nt,
                                 is_abduct_or_find_synth);
            expect(lex, TokKind::RParen, "')'");
        }
        expect(lex, TokKind::RParen, "')'");
    }

    return grammar;
}

} // namespace helix
