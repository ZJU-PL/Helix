#pragma once

#include "logic/script.hpp"
#include "option/option_map.hpp"
#include "smtlib2/sexpr.hpp"

#include <filesystem>
#include <iostream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix {

class SMTLIB2Parser {
public:
    SMTLIB2Parser(Script& script, OptionMap& options, std::ostream& out);

    // Returns exit code (0 on success, non-zero on fatal error when not continue-on-error)
    int parse_stream(std::istream& in, const std::string& filename = "<stdin>");
    int parse_file(const std::string& filename);
    int parse_string(const std::string& content, const std::string& name = "<string>");

    // Helper for standalone term/sexpr parsing (e.g., unit tests, model checking, proofs)
    Term* parse_term_from_string(const std::string& content);

private:
    enum class TokKind : uint8_t {
        Eof, LParen, RParen, Symbol, Keyword, Numeral, Decimal, Hex, Binary, FiniteField, String
    };

    struct Token {
        TokKind kind = TokKind::Eof;
        std::string text;
        bool quoted_symbol = false;
        uint32_t line = 1;
    };

    // Fast lexer over an in-memory buffer
    class Lexer {
    public:
        explicit Lexer(std::string_view src) : src_(src) {}
        Token peek();
        Token next();
        uint32_t line() const noexcept { return line_; }
        void reset_depth() noexcept { paren_depth_ = 0; }
        void skip_to_sync();

    private:
        Token read_token();
        void skip_ws_and_comments();
        std::string_view src_;
        size_t pos_ = 0;
        uint32_t line_ = 1;
        int paren_depth_ = 0;
        bool has_peek_ = false;
        Token peek_tok_;
    };

    void run_lexer(Lexer& lex, const std::string& filename);
    void parse_command(Lexer& lex, const std::string& filename);
    void expect(Lexer& lex, TokKind k, const char* what);
    std::string expect_symbol(Lexer& lex, const char* what);

    // Sort / Term parsing
    Sort* parse_sort(Lexer& lex, const std::unordered_map<std::string, Sort*>& sort_params);
    Sort* resolve_sort_app(const std::string& name, const std::vector<std::string>& indices,
                           const std::vector<Sort*>& args,
                           const std::unordered_map<std::string, Sort*>& sort_params);
    Term* parse_term(Lexer& lex);
    Term* parse_term_list_head(Lexer& lex);
    Term* parse_qual_identifier_app(Lexer& lex, const std::vector<Term*>& args);
    std::vector<TermVariable*> parse_sorted_var_list(Lexer& lex,
        const std::unordered_map<std::string, Sort*>& sort_params = {});
    SExpr parse_sexpr(Lexer& lex);
    std::string parse_attr_value_string(Lexer& lex);
    void parse_identifier(Lexer& lex, std::string& name, std::vector<std::string>& indices);
    void parse_qual_identifier(Lexer& lex, std::string& name, std::vector<std::string>& indices, Sort*& as_sort);

    // Interpolation partition tree parser
    void parse_partition_node(Lexer& lex, std::vector<Term*>& partition,
                              std::vector<int>& start_of_subtree, int current_sub_start);

    // Output helpers
    void print_success();
    void print_error(const std::string& msg);
    void print_unsupported();
    std::ostream& out_stream();

    // Scoped local bindings for let/forall/exists/lambda/match
    void push_var_scope();
    void pop_var_scope();
    void bind_var(const std::string& name, Term* t);
    Term* lookup_local_var(const std::string& name) const;

    Script& script_;
    OptionMap& options_;
    std::ostream& default_out_;
    bool exited_ = false;
    bool had_error_ = false;
    std::string current_dir_;

    std::unordered_map<std::string, std::vector<Term*>> var_bindings_;
    std::vector<std::vector<std::string>> scope_vars_;
    std::vector<std::pair<std::string, Term*>> named_terms_; // for push/pop
    std::vector<size_t> named_marks_;
    std::unordered_map<std::string, Term*> named_map_;
    std::unordered_map<std::string, std::pair<std::vector<Sort*>, Sort*>> dummy_;
    std::unordered_map<std::string, std::string> sort_macros_;
};

} // namespace helix
