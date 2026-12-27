#pragma once

#include "logic/script.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_rewriter.hpp"
#include "sygus/sygus_verifier.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace helix::sygus {

struct SmartEnumOptions {
    RewriteLevel rewrite_level = RewriteLevel::EXTENDED;
    bool minimize_grammar = true;
    bool check_synth_sol = false;
    bool enable_symmetry_breaking = true;
    uint32_t max_size = 0;            // Per-function AST slot bound (0 = unlimited)
    uint32_t max_total_size = 0;      // Sum-of-slots bound across all functions (0 = unlimited)
    int64_t time_budget_ms = 0;       // Optional local time budget (0 = inherit parent timeout)
    int64_t verify_timeout_ms = 0;    // Per-verify timeout (0 = inherit effective timeout)
    uint32_t max_cegis_iters_per_partition = 64;
    std::string sat_solver = "auto";
};

struct SmartEnumStats {
    uint64_t partitions_tried = 0;
    uint64_t smt_calls = 0;
    uint64_t candidates_decoded = 0;
    uint64_t verify_calls = 0;
    uint64_t cex_count = 0;
    uint32_t solved_total_size = 0;
};

// Standalone SMT-backed size-bounded AST enumerator (`:sygus-enum smart`).
// Encodes canonical pre-order AST slots, symbolic `AnyConstant` holes, sound
// grammar-aware symmetry breaking, and joint counterexample evaluation semantics
// (including nested calls like `f(g(x))` and multi-call sites) in an isolated
// internal HelixSolver without touching DataTypeTheory.
class SmartAstEnumerator {
public:
    SmartAstEnumerator(Theory& th,
                       SynthConjecture conj,
                       SmartEnumOptions opts = {},
                       const TimeoutHandler* timeout = nullptr);

    static bool is_supported(const SynthConjecture& conj);
    static bool is_coupled_multi_fun(const SynthConjecture& conj);
    static bool has_any_constant_grammar(const SynthConjecture& conj);

    // Returns std::nullopt when unsupported (caller falls back to CegisEngine);
    // otherwise returns SOLUTION, NO_SOLUTION (only on exhaustive finite UNSAT), or UNKNOWN.
    std::optional<SynthResult> solve(
        const std::vector<std::vector<Term*>>& blocked_solutions = {});

    const SmartEnumStats& stats() const noexcept { return stats_; }

private:
    bool is_timed_out() const noexcept;
    int64_t remaining_budget_ms() const noexcept;
    SynthResult finalize_solution(std::span<Term* const> bodies);

    Theory& th_;
    SynthConjecture conj_;
    SmartEnumOptions opts_;
    const TimeoutHandler* parent_timeout_ = nullptr;
    TimeoutHandler local_timeout_;
    bool has_local_timeout_ = false;
    SmartEnumStats stats_;
};

} // namespace helix::sygus
