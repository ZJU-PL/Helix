#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_sampler.hpp"
#include "util/timeout.hpp"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::sygus {

enum class FindSynthTarget : uint8_t {
    ENUM = 0,
    REWRITE = 1,
    REWRITE_UNSOUND = 2,
    REWRITE_INPUT = 3,
    QUERY = 4,
};

bool parse_find_synth_target(std::string_view kw, FindSynthTarget& out) noexcept;
const char* find_synth_target_to_string(FindSynthTarget target) noexcept;

struct FindSynthOptions {
    uint64_t seed = 0x5EED123456789ABCULL;
    size_t num_samples = 64;                  // Initial sample points for LazyTrie
    uint32_t max_size = 0;                    // Max AST size for enumerator (0 = unlimited)
    uint64_t max_candidates = 10000;          // Max enumerated candidates per find_synth/_next call
    int64_t verify_timeout_ms = 500;          // Per-SMT-check timeout in worker HelixSolver
    RewriteLevel rewriter_level = RewriteLevel::EXTENDED;
    bool verify_rewrites_smt = true;          // Verify equivalences/unsoundness via isolated HelixSolver
    bool enable_rewrite_filter = true;        // Canonical var order + congruence closure + subsumption
    bool skip_already_rewritten = false;      // In :rewrite, skip pairs already unified by SygusRewriter
    uint32_t max_input_vars_per_sort = 3;     // Variable cap per sort for :rewrite_input abstraction
    RewriteFn custom_rewriter;                // Optional override rewriter for :rewrite_unsound testing
    const TimeoutHandler* timeout = nullptr;  // Optional external timeout/cancel handler
};

struct FindSynthStats {
    uint64_t candidates_enumerated = 0;
    uint64_t sampler_collisions = 0;
    uint64_t filtered_var_order = 0;
    uint64_t filtered_congruence = 0;
    uint64_t filtered_subsumption = 0;
    uint64_t smt_checks = 0;
    uint64_t smt_confirmed = 0;
    uint64_t smt_refuted = 0;
    uint64_t smt_unknown = 0;
    uint64_t partial_skipped = 0;
    uint64_t results_emitted = 0;
};

// Filters redundant candidate rewrite pairs `(lhs, rhs)` using:
//   1. Canonical variable ordering (first appearance of formal params per sort must be ascending).
//   2. Direct syntactic subsumption (pattern match against already-accepted rules).
//   3. Local congruence closure (e-graph saturation under already-accepted rules).
class CandidateRewriteFilter {
public:
    enum class RejectReason : uint8_t {
        ACCEPTED = 0,
        VAR_ORDER = 1,
        SUBSUMPTION = 2,
        CONGRUENCE = 3,
    };

    CandidateRewriteFilter(Theory& th, std::span<TermVariable* const> formal_params);

    // Check whether `(lhs, rhs)` is non-redundant under canonical ordering and accepted rules.
    RejectReason check(Term* lhs, Term* rhs) const;

    // Record an accepted rewrite rule `(lhs, rhs)` for future subsumption & congruence filtering.
    void add_accepted(Term* lhs, Term* rhs);

    void clear();
    size_t num_accepted() const noexcept { return accepted_.size(); }

private:
    bool passes_var_order(Term* a, Term* b) const;
    bool is_syntactically_subsumed(Term* a, Term* b) const;
    bool is_congruent_under_accepted(Term* a, Term* b) const;
    bool match_pattern(Term* pat, Term* target,
                       std::unordered_map<TermVariable*, Term*>& subst) const;

    Theory& th_;
    std::vector<TermVariable*> formal_params_;
    std::unordered_map<TermVariable*, uint32_t> param_sort_rank_;
    std::vector<std::pair<Term*, Term*>> accepted_;
};

// Syntax-guided term synthesis engine supporting:
//   - `:enum`            — stream canonical grammar terms
//   - `:rewrite`         — discover verified non-redundant rewrite identities (= t1 t2)
//   - `:rewrite_unsound` — test SygusRewriter (or custom rewriter) for unsound rewrites
//   - `:rewrite_input`   — abstract input assertions into per-sort grammars and run `:rewrite`
//   - `:query`           — synthesize distinct non-trivial SAT/UNSAT candidate formulas
class FindSynthSolver {
public:
    FindSynthSolver(Theory& th, FindSynthOptions opts = {});
    ~FindSynthSolver();

    FindSynthSolver(const FindSynthSolver&) = delete;
    FindSynthSolver& operator=(const FindSynthSolver&) = delete;

    // Start a new find-synth session and return the first synthesized Term* (or nullptr).
    Term* find_synth(FindSynthTarget target,
                     const SygusGrammar* opt_grammar = nullptr,
                     std::span<Term* const> assertions = {});

    // Continue the active find-synth session and return the next Term* (or nullptr when done).
    Term* find_synth_next();

    void reset();

    const FindSynthStats& stats() const noexcept { return stats_; }
    const FindSynthOptions& options() const noexcept { return opts_; }
    void set_options(FindSynthOptions opts) { opts_ = std::move(opts); }

private:
    struct SubSession {
        SygusGrammar grammar;
        std::unordered_map<TermVariable*, Term*> param_to_orig_sym;
        std::unique_ptr<SygusEnumerator> enumerator;
        std::unique_ptr<SygusSampler> sampler;
        std::unique_ptr<LazyTrie> trie;
        std::unique_ptr<CandidateRewriteFilter> filter;
        bool exhausted = false;
    };

    bool is_timed_out() const noexcept;
    SygusGrammar prepare_grammar(const SygusGrammar* opt_grammar,
                                 std::span<Term* const> assertions,
                                 FindSynthTarget target,
                                 std::unordered_map<TermVariable*, Term*>& out_param_to_orig);
    std::vector<SygusGrammar> abstract_input_grammars(std::span<Term* const> assertions);
    std::unique_ptr<SubSession> build_sub_session(SygusGrammar grammar,
                                                  std::unordered_map<TermVariable*, Term*> param_to_orig,
                                                  FindSynthTarget mode_kind);
    Term* restore_original_symbols(Term* t,
                                   const std::unordered_map<TermVariable*, Term*>& param_to_orig);

    // Isolated SMT verification via TermTranslator + worker HelixSolver.
    // Returns UNSAT if (t1 == t2) is universally valid, SAT if refuted (writing optional counterexample),
    // or UNKNOWN on timeout/incompleteness.
    LBool verify_equiv_smt(Term* t1, Term* t2,
                           std::span<TermVariable* const> formal_params,
                           SamplePoint* out_ce);
    LBool verify_query_smt(Term* q,
                           std::span<TermVariable* const> formal_params,
                           std::span<Term* const> assertions);

    Term* step_enum(SubSession& sub);
    Term* step_rewrite(SubSession& sub);
    Term* step_rewrite_unsound(SubSession& sub);
    Term* step_query(SubSession& sub);

    Theory& th_;
    FindSynthOptions opts_;
    SygusRewriter rewriter_;
    FindSynthStats stats_;

    bool active_ = false;
    FindSynthTarget target_ = FindSynthTarget::ENUM;
    std::vector<Term*> assertions_;
    std::vector<std::unique_ptr<SubSession>> sessions_;
    size_t cur_session_idx_ = 0;
};

} // namespace helix::sygus
