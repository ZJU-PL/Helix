#pragma once

#include "logic/function_symbol.hpp"
#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_reconstruct.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace helix::sygus {

struct SingleInvOptions {
    RewriteLevel rewrite_level = RewriteLevel::EXTENDED;
    bool minimize_grammar = true;
    bool check_synth_sol = false;
    bool enable_qe_preproc = true;      // Eliminate extra LRA universal vars via lra_qe
    uint32_t max_branches = 48;         // Max ITE decision-list branches before fallback
    int64_t step_timeout_ms = 3000;     // Per-SMT-query timeout
    ReconstructOptions reconstruct_opts;
    std::string sat_solver = "auto";
    const TimeoutHandler* timeout = nullptr;
};

struct SingleInvStats {
    bool detected_single_inv = false;
    bool used_qe_preproc = false;
    bool used_reconstruct = false;
    uint32_t iterations = 0;
    uint32_t branches_extracted = 0;
};

struct SingleInvAnalysis {
    bool is_single_inv = false;
    FunctionSymbol* fn = nullptr;
    std::vector<TermVariable*> formal_params; // Alpha-normalized to sf.params
    TermVariable* ret_var = nullptr;          // Fresh return variable `y`
    Term* matrix = nullptr;                   // Quantifier-free `F(y, formal_params)`
    bool used_qe = false;
    bool fn_unused = false;
};

// Single-Invocation (SI) Synthesis Solver.
//
// Detects conjectures with a single `synth-fun f(x1..xk)` where every occurrence of `f`
// across `assumes` and `constraints` is applied to the exact same tuple of distinct
// universal variables `(v1..vk)` (with optional `mbp::eliminate_lra_quantifiers`
// preprocessing when extra Real universal variables appear).
//
// Lowers `exists f. forall x. F(f(x), x)` to first-order `forall x. exists y. F(y, x)`
// and iteratively extracts symbolic witness branches `(G_i(x), w_i(x))` using
// counterexample-guided model-based projection (`mbp::collect_implicant_cube` +
// linear/BV/equality witness inversion):
//   - If `F(y, c)` is UNSAT for some uncovered input `c`, immediately proves
//     `SynthStatus::NO_SOLUTION` (sound for both unrestricted and restricted grammars!).
//   - When the guards `G_1(x) \/ ... \/ G_m(x)` cover the entire input domain, builds
//     the closed-form ITE decision list `ite(G_1, w_1, ite(G_2, w_2, ..., w_m))`.
//   - When `sf.has_user_grammar` is true, reconstructs the solution into `sf.grammar`
//     via `SygusReconstruct`; if reconstruction fails within budget, returns
//     `std::nullopt` so the caller safely falls back to PBE/Unif/CEGIS.
class SingleInvSolver {
public:
    explicit SingleInvSolver(Theory& th, SingleInvOptions opts = {});

    // Analyzes whether `conj` is a single-invocation conjecture and produces its lowered
    // quantifier-free matrix `F(y, formal_params)`.
    static SingleInvAnalysis analyze(Theory& th,
                                     const SynthConjecture& conj,
                                     bool enable_qe_preproc = true);

    // Attempts single-invocation synthesis.
    // Returns:
    //   - `SynthResult{SOLUTION, ...}` if a verified solution (conforming to user grammar if any)
    //     is synthesized;
    //   - `SynthResult{NO_SOLUTION, {}}` if `exists x. forall y. ~F(y, x)` is proven SAT;
    //   - `std::nullopt` if not single-invocation, timed out, or grammar reconstruction did not
    //     finish within budget (caller must fall back to general synthesis).
    std::optional<SynthResult> solve(const SynthConjecture& conj,
                                     SynthVerifier* opt_verifier = nullptr);

    const SingleInvStats& stats() const noexcept { return stats_; }
    const SingleInvOptions& options() const noexcept { return opts_; }
    void set_options(SingleInvOptions opts) { opts_ = std::move(opts); }

private:
    bool is_timed_out() const noexcept;
    int64_t effective_step_timeout_ms() const noexcept;
    std::optional<SynthResult> try_solve_multi_fun_si(const SynthConjecture& conj,
                                                      SynthVerifier* opt_verifier);
    std::optional<SynthResult> try_solve_symmetric_2arg_si(const SynthConjecture& conj,
                                                           SynthVerifier* opt_verifier);
    std::optional<Term*> check_guard_at_point(Term* guard_x,
                                              std::span<TermVariable* const> formal_params,
                                              const SamplePoint& pt,
                                              std::span<Term* const> pt_terms,
                                              const std::string& logic_name);

    Theory& th_;
    SingleInvOptions opts_;
    SygusRewriter rewriter_;
    SygusEvaluator evaluator_;
    SingleInvStats stats_;
};

} // namespace helix::sygus
