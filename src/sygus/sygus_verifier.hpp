#pragma once

#include "logic/function_symbol.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/term_translator.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_eval.hpp"
#include "sygus/sygus_grammar.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix {
class HelixSolver;
} // namespace helix

namespace helix::sygus {

struct SynthFunDecl {
    std::string name;
    FunctionSymbol* fn = nullptr;
    std::vector<TermVariable*> params;
    Sort* ret_sort = nullptr;
    bool is_inv = false;
    bool has_user_grammar = false;
    SygusGrammar grammar;
};

struct SynthConjecture {
    std::vector<SynthFunDecl> synth_funs;
    std::vector<TermVariable*> vars;       // Universal conjecture variables (declare-var + free vars)
    std::vector<Term*> assumes;            // (assume ...)
    std::vector<Term*> constraints;        // (constraint ...)
    std::vector<Term*> rec_fun_axioms;     // Background define-fun-rec axioms
};

// Information about every call site `(f_i e_1 ... e_k)` of a target synth-fun in the conjecture.
struct CallSiteInfo {
    std::vector<std::vector<Term*>> arg_tuples; // Deduplicated argument tuples in parent Theory
    bool all_pure = true; // True iff every occurrence of f_i has quantifier-, synth-fun-, UF-free args
};

struct VerifyResult {
    LBool status = LBool::UNKNOWN; // UNSAT = verified valid, SAT = counterexample, UNKNOWN = timeout/incomplete
    SamplePoint cex_point;         // Values for conjecture.vars
    std::vector<Term*> cex_terms;  // Translated parent-Theory value terms for conjecture.vars
    std::vector<std::vector<SamplePoint>> call_site_points; // Per synth-fun concrete call-site inputs
    std::string reason_unknown;
};

// Bottom-up substitution of synth-fun applications `(f_i a_1 ... a_k)` by `body_i[params_i := a]`.
// Handles nested calls such as `f(f(x))` and preserves binder scoping in Quantified/Let/Lambda/Match.
Term* substitute_synth_funs(
    Theory& th,
    Term* root,
    const std::unordered_map<FunctionSymbol*, std::pair<std::vector<TermVariable*>, Term*>>& defs);

// Builds `(=> (and assumes...) (and constraints...))`.
Term* build_conjecture_formula(Theory& th,
                               std::span<Term* const> assumes,
                               std::span<Term* const> constraints);

// Builds `(and assumes... (not (and constraints...)))` (the negated verification condition).
Term* build_negated_conjecture(Theory& th,
                               std::span<Term* const> assumes,
                               std::span<Term* const> constraints);

// Default concrete value / Term* for an unconstrained variable of `sort`.
ConcreteValue default_concrete_value_for_sort(Theory& th, Sort* sort);
Term* default_term_value_for_sort(Theory& th, Sort* sort);

// Isolated worker-solver verifier for SyGuS candidate solutions.
// Uses TermTranslator (zero string round-trips) so candidate verification never
// allocates temporary substitution nodes in the parent Theory's arena.
class SynthVerifier {
public:
    SynthVerifier(Theory& parent_th,
                  const SynthConjecture& conj,
                  const TimeoutHandler* parent_timeout = nullptr,
                  std::string sat_solver = "auto");
    ~SynthVerifier();

    SynthVerifier(const SynthVerifier&) = delete;
    SynthVerifier& operator=(const SynthVerifier&) = delete;

    // Verifies `candidate_bodies` (aligned with `conj.synth_funs`).
    // Returns UNSAT if verified, SAT with counterexample SamplePoint if refuted, UNKNOWN otherwise.
    VerifyResult verify(std::span<Term* const> candidate_bodies, int64_t check_timeout_ms = 0);

    // Checks whether candidate tuples `cand_a` and `cand_b` differ on at least one input.
    // Returns true iff they are semantically distinct (SAT).
    bool are_semantically_distinct(std::span<Term* const> cand_a,
                                   std::span<Term* const> cand_b,
                                   std::vector<SamplePoint>* out_witness_args = nullptr,
                                   int64_t check_timeout_ms = 0);

    // Fully independent strict verification in a brand-new HelixSolver (for :check-synth-sol).
    static bool verify_solution_strict(Theory& parent_th,
                                       const SynthConjecture& conj,
                                       std::span<Term* const> candidate_bodies,
                                       std::string& out_error,
                                       const TimeoutHandler* parent_timeout = nullptr,
                                       const std::string& sat_solver = "auto");

    const std::vector<CallSiteInfo>& call_sites() const noexcept { return call_sites_; }
    bool has_quantifiers() const noexcept { return has_quantifiers_; }
    uint64_t verify_calls() const noexcept { return verify_calls_; }

private:
    void init_worker();
    void analyze_conjecture();
    void apply_timeout(int64_t check_timeout_ms);

    Theory& parent_th_;
    const SynthConjecture& conj_;
    const TimeoutHandler* parent_timeout_ = nullptr;
    std::string sat_solver_;

    std::unique_ptr<NullLogger> logger_;
    std::unique_ptr<OptionMap> worker_opts_;
    std::unique_ptr<HelixSolver> worker_;
    std::unique_ptr<TermTranslator> to_worker_;
    std::unique_ptr<TermTranslator> from_worker_;

    std::vector<Term*> worker_var_skolems_;
    std::vector<FunctionSymbol*> worker_synth_funs_;
    std::vector<std::vector<TermVariable*>> worker_synth_params_;
    std::vector<Term*> worker_assumes_;
    std::vector<Term*> worker_constraints_;
    std::vector<Term*> worker_rec_axioms_;
    std::vector<CallSiteInfo> call_sites_;
    bool has_quantifiers_ = false;
    uint64_t verify_calls_ = 0;
    uint64_t checks_since_reset_ = 0;
};

} // namespace helix::sygus
