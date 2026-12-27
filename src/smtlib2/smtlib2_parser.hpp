#pragma once

#include "logic/script.hpp"
#include "option/option_map.hpp"
#include "smtlib2/sexpr.hpp"
#include "sygus/sygus_grammar.hpp"
#include "util/hash_utils.hpp"

#include <array>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <iostream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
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

    // When true, query/check commands (check-sat, check-sat-assuming, get-model, etc.)
    // are parsed for syntax validity and ignored without invoking solving (Z3 from_string parity).
    void set_ignore_check(bool v) noexcept { ignore_check_ = v; }
    // When true (-horn mode), default to HORN logic and implicitly run check-sat on EOF if omitted.
    void set_horn_mode(bool v) noexcept { horn_mode_ = v; }
    // When true (-sygus / .sl / .sy mode), enables SyGuS-IF 2.1/1.0 compatibility extensions
    // (such as unindexed `(BitVec w)` sorts and signed numeral tokens like `-1`).
    void set_sygus_mode(bool v) noexcept { sygus_mode_ = v; }
    bool sygus_mode() const noexcept { return sygus_mode_; }
    // Optional portfolio hook invoked right before the first top-level (check-sat) when
    // no push/pop has been seen. Receives a callback that executes any trailing commands
    // (such as get-model / get-unsat-core / exit) in the winning worker.
    // Returns true if the portfolio handled solving and trailing commands.
    using PortfolioHook = std::function<bool(const std::function<void()>&)>;
    void set_portfolio_hook(PortfolioHook hook) { portfolio_hook_ = std::move(hook); }
    bool had_error() const noexcept { return had_error_; }

    // Optional set of datatype names pre-seeded from a caller's Theory (e.g. Optimize::from_string).
    // Re-declaring one of these names with an identical definition is accepted once per script.
    void set_preseeded_datatypes(const std::unordered_set<std::string>* names) noexcept {
        preseeded_dts_ = names;
    }

    // Collect top-level function and sort names declared by an SMT-LIB2 / Fixedpoint script
    // using the native Lexer (used by API importers to avoid pre-seeding collisions).
    static void collect_top_level_decl_names(
        std::string_view content,
        std::unordered_set<std::string>& out_funs,
        std::unordered_set<std::string>& out_sorts);

private:
    enum class TokKind : uint8_t {
        Eof, LParen, RParen, Symbol, Keyword, Numeral, Decimal, Hex, Binary, FiniteField, String
    };

    struct Token {
        TokKind kind = TokKind::Eof;
        bool quoted_symbol = false;
        uint32_t line = 1;
        std::string text;
    };

    // Streaming lexer supporting in-memory string_view, buffered file/stream reads,
    // and lazy unbuffered reads for interactive stdin pipes.
    class Lexer {
    public:
        static constexpr size_t kStreamBufSize = 65536;
        static constexpr size_t kLookaheadCap = 4;

        explicit Lexer(std::string_view src);
        Lexer(std::istream& in, bool interactive);

        Lexer(const Lexer&) = delete;
        Lexer& operator=(const Lexer&) = delete;

        // k < kLookaheadCap (typically 0, 1, or 2). Returned reference stays valid
        // until the token is consumed by next() or skip_to_sync().
        const Token& peek(size_t k = 0);
        // Returned reference stays valid until the next call to next() or skip_to_sync().
        const Token& next();
        uint32_t line() const noexcept { return line_; }
        void reset_depth() noexcept { paren_depth_ = 0; }
        void skip_to_sync();

    private:
        int peek_char();
        int consume_char();
        void fill_buffer();
        void read_token_into(Token& tok);
        void skip_ws_and_comments();

        std::istream* stream_ = nullptr;
        bool interactive_ = false;
        bool at_eof_ = false;
        bool have_ch_ = false;
        int cur_ch_ = -1;

        const char* data_ = nullptr;
        size_t bpos_ = 0;
        size_t bend_ = 0;
        std::vector<char> buf_;

        uint32_t line_ = 1;
        int paren_depth_ = 0;

        std::array<Token, kLookaheadCap> slots_{};
        uint8_t head_ = 0;
        uint8_t count_ = 0;
        Token cur_tok_{};
    };

    static std::string_view token_display(const Token& t) noexcept;

    void run_lexer(Lexer& lex, const std::string& filename);
    void expect(Lexer& lex, TokKind k, const char* what);
    std::string expect_symbol(Lexer& lex, const char* what);
    std::string_view expect_symbol_view(Lexer& lex, const char* what);

    // Sort / Term parsing (all iterative over shared stacks)
    Sort* parse_sort(Lexer& lex, const std::unordered_map<std::string, Sort*>& sort_params);
    Sort* resolve_sort_app(std::string_view name,
                           std::span<const std::string> indices,
                           std::span<Sort* const> args,
                           const std::unordered_map<std::string, Sort*>& sort_params);
    Sort* resolve_sort_from_sexpr(const SExpr& sx,
                                  const std::unordered_map<std::string, Sort*>& sort_params);
    Term* parse_term(Lexer& lex);
    Term* parse_standalone_qualified_term(Lexer& lex, bool is_as);
    std::vector<TermVariable*> parse_sorted_var_list(Lexer& lex,
        const std::unordered_map<std::string, Sort*>& sort_params = {});
    SExpr parse_sexpr(Lexer& lex);
    std::string parse_attr_value_string(Lexer& lex);
    void parse_identifier(Lexer& lex, std::string& name, std::vector<std::string>& indices);
    void parse_identifier_to_stack(Lexer& lex, std::string_view& name, size_t indices_pos);
    void parse_qual_identifier_to_stack(Lexer& lex, std::string_view& name, size_t indices_pos, Sort*& as_sort);

    // Interpolation partition tree parser
    void parse_partition_node(Lexer& lex, std::vector<Term*>& partition,
                              std::vector<int>& start_of_subtree, int current_sub_start);

    // SyGuS-IF 2.1 / legacy 1.0 grammar parser (also used for get-abduct and find-synth)
    sygus::SygusGrammar parse_sygus_grammar(Lexer& lex,
                                            std::span<TermVariable* const> formal_params,
                                            Sort* expected_start_sort,
                                            bool is_abduct_or_find_synth);
    void parse_sygus_nt_rules(Lexer& lex,
                              sygus::SygusGrammar& grammar,
                              sygus::NtId nt_id,
                              std::span<TermVariable* const> formal_params,
                              const std::unordered_map<TermVariable*, sygus::NtId>& placeholder_to_nt,
                              bool is_abduct_or_find_synth);
    std::string capture_balanced_sexpr_as_source(Lexer& lex);

    // Output helpers
    void print_success();
    void print_error(const std::string& msg);
    void print_unsupported();
    std::ostream& out_stream();

    // Trail-backed scoped local bindings for let/forall/exists/lambda/match
    struct VarTrailEntry {
        std::string_view name;
        Term* prev = nullptr;
    };
    void push_var_scope();
    void pop_var_scope();
    void bind_var(std::string_view name, Term* t);
    Term* lookup_local_var(std::string_view name) const noexcept;

    // Trail-backed push/pop-scoped Fixedpoint variables (declare-var)
    struct FpVarTrailEntry {
        std::string name;
        TermVariable* prev = nullptr;
    };
    void push_fp_var_scope();
    void pop_fp_var_scope();
    void declare_fp_var(const std::string& name, TermVariable* tv);
    void reset_fp_vars();

    Script& script_;
    OptionMap& options_;
    std::ostream& default_out_;
    bool exited_ = false;
    bool had_error_ = false;
    std::string current_dir_;

    std::unordered_map<std::string_view, Term*, TransparentStringHash, std::equal_to<>> var_bindings_;
    std::vector<VarTrailEntry> var_trail_;
    std::vector<size_t> var_marks_;

    std::unordered_map<std::string, TermVariable*> fp_vars_;
    std::vector<FpVarTrailEntry> fp_var_trail_;
    std::vector<size_t> fp_var_marks_;

    // Reusable flat stacks for iterative parse_term()
    std::vector<Term*> term_args_stack_;
    std::vector<TermVariable*> term_vars_stack_;
    std::vector<std::string> term_indices_stack_;
    std::vector<std::string_view> term_idx_sv_scratch_;
    std::vector<Annotation> term_annots_stack_;
    std::vector<std::vector<Term*>> term_patterns_stack_;
    std::vector<Term*> term_cur_pat_stack_;
    std::vector<MatchTerm::Case> term_match_cases_stack_;

    // Reusable flat stack for iterative parse_sort()
    std::vector<Sort*> sort_args_stack_;
    std::vector<std::string_view> sort_idx_sv_scratch_;
    bool ignore_check_ = false;
    bool horn_mode_ = false;
    bool sygus_mode_ = false;
    bool had_check_sat_ = false;
    bool had_push_pop_ = false;
    PortfolioHook portfolio_hook_;
    int include_depth_ = 0;
    const std::unordered_set<std::string>* preseeded_dts_ = nullptr;
    std::unordered_set<std::string> script_dts_;
};

} // namespace helix
