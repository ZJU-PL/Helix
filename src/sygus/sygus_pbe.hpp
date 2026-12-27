#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_unif.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <optional>
#include <string>
#include <vector>

namespace helix::sygus {

// Result of static Programming-By-Example (PBE) inference over a SyGuS conjecture.
struct ExampleInferResult {
    // True iff all constraints decompose cleanly into pure ground I/O equalities
    // `f_i(c_1, ..., c_k) = v` with no assumptions or cross-function coupling.
    bool is_pure_pbe = false;

    // True iff contradictory ground I/O requirements were detected (`f(c) = v1` and `f(c) = v2`
    // with semantically distinct canonical values `v1 != v2`, or a literal `false` constraint)
    // under empty assumptions, immediately proving SynthStatus::NO_SOLUTION.
    bool has_contradiction = false;
    std::string contradiction_reason;

    // Per synth-fun deduplicated concrete I/O examples (aligned with conj.synth_funs).
    std::vector<std::vector<IoExample>> per_fun_examples;
};

// Static analyzer that extracts concrete I/O examples from SyGuS constraints and detects
// immediate I/O contradictions.
class ExampleInfer {
public:
    static ExampleInferResult analyze(Theory& th, const SynthConjecture& conj);
};

// PBE accelerator driving per-function SygusUnifIo unification with full verification.
class SygusPbeSolver {
public:
    SygusPbeSolver(Theory& th,
                   const SynthConjecture& conj,
                   UnifOptions opts = {},
                   const TimeoutHandler* timeout = nullptr);

    // Attempts to solve via ExampleInfer + per-function SygusUnifIo.
    // Returns:
    //   - SynthResult{NO_SOLUTION, {}} immediately on contradictory I/O examples or
    //     non-well-founded grammars.
    //   - SynthResult{SOLUTION, ...} once synthesized bodies pass SynthVerifier (and
    //     independent verify_solution_strict when check_synth_sol is enabled).
    //   - std::nullopt if the conjecture is not pure PBE or unification budget is exhausted
    //     (caller should fall back to CegisUnif / CegisEngine).
    std::optional<SynthResult> solve();

    const ExampleInferResult& infer_result() const noexcept { return infer_; }
    const UnifStats& stats() const noexcept { return stats_; }

private:
    Theory& th_;
    SynthConjecture conj_;
    UnifOptions opts_;
    const TimeoutHandler* timeout_ = nullptr;
    ExampleInferResult infer_;
    UnifStats stats_;
};

} // namespace helix::sygus
