#pragma once

#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/cegis_core_connective.hpp"
#include "sygus/sygus_enumerator.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace helix::sygus {

// Filters candidate synthesis/abduction solutions by logical strength modulo background axioms:
//   - NONE:   accepts any semantically distinct solution modulo `axioms`.
//   - STRONG: rejects candidates logically stronger than (subsumed by) the disjunction of
//             previously accepted solutions modulo `axioms` (default for abduction).
//   - WEAK:   rejects candidates logically weaker than any previously accepted solution
//             modulo `axioms`.
class SolutionFilterStrength {
public:
    SolutionFilterStrength(Theory& th,
                           SygusFilterSolMode mode,
                           std::span<Term* const> axioms,
                           int64_t verify_timeout_ms = 1000);

    SygusFilterSolMode mode() const noexcept { return mode_; }
    void set_mode(SygusFilterSolMode mode) noexcept { mode_ = mode; }

    // Returns true iff `candidate` passes the configured strength filter against all
    // previously accepted solutions.
    bool should_accept(Term* candidate) const;

    void add_solution(Term* solution);
    const std::vector<Term*>& solutions() const noexcept { return solutions_; }
    void clear() { solutions_.clear(); }

private:
    LBool check_sat_with(std::span<Term* const> extra_assertions) const;

    Theory& th_;
    SygusFilterSolMode mode_;
    std::vector<Term*> axioms_;
    int64_t verify_timeout_ms_;
    std::vector<Term*> solutions_;
};

struct SygusAbductOptions {
    SygusFilterSolMode filter_mode = SygusFilterSolMode::STRONG; // Default STRONG for abduction
    bool check_abducts = false;        // Independent 2-phase verification (:check-abducts)
    bool use_disj = false;             // Default false for abduction grammars (omits or/ite)
    bool add_const_grammar = true;     // :sygus-add-const-grammar
    bool min_grammar = true;           // :sygus-min-grammar
    bool use_mbp_seeds = true;         // Seed priority atoms via mbp::generalize_model on A /\ goal
    RewriteLevel rewriter_level = RewriteLevel::EXTENDED;
    uint32_t max_size = 0;             // :sygus-max-size (0 = unlimited)
    uint64_t max_candidates = 4000;    // Max candidates enumerated per get_abduct/_next call
    int64_t verify_timeout_ms = 1000;  // Per-SMT-check timeout in worker HelixSolvers
    const TimeoutHandler* timeout = nullptr;
};

struct SygusAbductStats {
    uint64_t candidates_checked = 0;
    uint64_t ce_prefilter_rejected = 0;
    uint64_t strength_filtered = 0;
    uint64_t abducts_produced = 0;
    bool used_core_connective = false;
};

// Persistent abduction session supporting `(get-abduct <name> <goal> [<grammar>])`
// and `(get-abduct-next)`.
//
// Given axioms `A = /\ assertions` and goal `G`, finds a formula `C` (in `opt_grammar`
// or an automatically constructed Bool grammar over symbols of `A U {G}`) such that:
//   (1) `A /\ C` is SAT (consistency), and
//   (2) `A /\ C /\ ~G` is UNSAT (entailment of `G`).
//
// Uses `CegisCoreConnective` when the grammar supports conjunction (`and`), and falls back
// cleanly to direct CEGIS predicate enumeration with concrete counterexample pre-filtering
// when a restricted user grammar omits `and`.
class SygusAbductSolver {
public:
    SygusAbductSolver(Theory& th, SygusAbductOptions opts = {});
    ~SygusAbductSolver();

    SygusAbductSolver(const SygusAbductSolver&) = delete;
    SygusAbductSolver& operator=(const SygusAbductSolver&) = delete;

    AbductResult get_abduct(std::string_view name,
                            std::span<Term* const> assertions,
                            Term* goal,
                            const SygusGrammar* opt_grammar = nullptr);

    AbductResult get_abduct_next();

    void reset();

    // Independent 2-phase soundness verifier for `--check-abducts`:
    //   Phase 1: fresh isolated HelixSolver confirms `assertions /\ abduct` is SAT.
    //   Phase 2: fresh isolated HelixSolver confirms `assertions /\ abduct /\ ~goal` is UNSAT.
    static bool check_abduct(Theory& th,
                             std::span<Term* const> assertions,
                             Term* goal,
                             Term* abduct,
                             int64_t timeout_ms = 2000);

    const SygusAbductStats& stats() const noexcept { return stats_; }
    const SygusAbductOptions& options() const noexcept { return opts_; }
    void set_options(SygusAbductOptions opts) { opts_ = std::move(opts); }

private:
    bool is_timed_out() const noexcept;
    AbductResult next_direct_cegis();
    LBool check_isolated(std::span<Term* const> extra,
                         bool extract_ce,
                         SamplePoint* out_ce) const;
    std::vector<Term*> extract_mbp_seed_atoms(std::span<Term* const> assertions, Term* goal);

    Theory& th_;
    SygusAbductOptions opts_;
    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    SygusAbductStats stats_;

    bool active_ = false;
    bool exhausted_ = false;
    bool using_core_connective_ = false;
    bool preserve_syntax_ = false;
    std::string abduct_name_;
    std::vector<Term*> assertions_;
    Term* goal_ = nullptr;

    SygusGrammar grammar_;
    std::unordered_map<TermVariable*, Term*> param_to_orig_;
    std::unique_ptr<SolutionFilterStrength> filter_;
    std::unique_ptr<CegisCoreConnective> core_conn_;

    // Direct single-predicate CEGIS state (when user grammar omits `and`)
    std::unique_ptr<SygusEnumerator> direct_enum_;
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> direct_rw_seen_per_nt_;
    SampleTable direct_ce_points_;
    ExampleEvalCache direct_obs_cache_;
    bool direct_saw_incomplete_ = false;
};

} // namespace helix::sygus
