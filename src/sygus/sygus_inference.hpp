#pragma once

#include "logic/function_symbol.hpp"
#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "option/option_map.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <vector>

namespace helix::sygus {

struct SygusInferenceOptions {
    SygusInferenceMode mode = SygusInferenceMode::TRY;
    int64_t timeout_ms = 2000;          // Bounded synthesis + verification budget
    uint32_t max_synth_funs = 4;        // Max free non-nullary UFs to synthesize
    uint32_t max_nullary_consts = 4;    // Max free 0-ary constants to also synthesize
    bool try_single_inv = true;         // Try SingleInvSolver fast path before general CEGIS
    RewriteLevel rewrite_level = RewriteLevel::EXTENDED;
    std::string sat_solver = "auto";
    const TimeoutHandler* timeout = nullptr;
};

struct SygusInferenceStats {
    bool applicable = false;
    bool used_single_inv = false;
    bool verified = false;
    uint32_t num_ufs = 0;
    uint32_t num_nullary_consts = 0;
};

struct SygusInferenceResult {
    // SAT iff closed-form definitions were synthesized and independently verified to make
    // ALL original assertions valid (UNSAT negation); UNKNOWN otherwise (never unsound!).
    LBool status = LBool::UNKNOWN;
    std::vector<FunctionSymbol*> functions;    // Aligned 1-to-1 with `solutions`
    std::vector<SynthFunSolution> solutions;   // Synthesized closed-form models
};

// Implements `--sygus-inference=try|on` for proving satisfiability of quantified SMT
// formulas containing free uninterpreted function symbols `f_1..f_k`.
//
// Given SMT assertions with at least one quantified formula mentioning a free UF:
//   1. Checks applicability (free non-nullary UF inside a quantifier, no unsupported
//      constructs or overloaded symbol collisions, bounded symbol counts).
//   2. Recasts the problem into a SyGuS conjecture (`synth-fun` with default grammar for
//      each free UF and free 0-ary constant, peeled universal binders as sort-merged
//      `declare-var`s, bounded timeout).
//   3. Runs `SingleInvSolver` (fast path when applicable) or `SygusSolver::check_synth()`.
//   4. Strictly verifies any synthesized solution against the EXACT original assertions via
//      `SynthVerifier::verify_solution_strict()` (UNSAT negation => validity => original
//      formula is guaranteed SAT!). Returns `{LBool::UNKNOWN, {}, {}}` on any failure.
class SygusInferenceSolver {
public:
    explicit SygusInferenceSolver(Theory& th, SygusInferenceOptions opts = {});

    // Fast applicability pre-check without running synthesis.
    bool is_applicable(std::span<Term* const> assertions) const;

    // Attempts to prove SAT by synthesizing and strictly verifying closed-form definitions
    // for all free uninterpreted symbols in `assertions`.
    SygusInferenceResult infer(std::span<Term* const> assertions,
                               std::span<Term* const> rec_fun_axioms = {});

    const SygusInferenceStats& stats() const noexcept { return stats_; }
    const SygusInferenceOptions& options() const noexcept { return opts_; }
    void set_options(SygusInferenceOptions opts) { opts_ = std::move(opts); }

private:
    Theory& th_;
    SygusInferenceOptions opts_;
    SygusInferenceStats stats_;
};

} // namespace helix::sygus
