#pragma once

#include "fo/fo_avatar.hpp"
#include "fo/fo_clause.hpp"
#include "fo/fo_proof.hpp"
#include "fo/fo_term.hpp"
#include "logic/script.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace helix::fo {

struct FoConfig {
    uint64_t max_given_clauses = 60000;
    uint64_t max_generated_clauses = 400000;
    uint32_t max_clause_weight = 140;
    uint32_t max_clause_lits = 28;
    uint32_t age_weight_ratio = 5;    // 1 age pick per 5 weight picks (Discount strategy)
    bool enable_avatar = true;        // CaDiCaL-backed AVATAR propositional splitting (+ modulo-Helix)
    bool enable_sine = false;         // Optional SInE premise filter (with automatic fallback)
    bool smart_selection = true;      // Smart KBO-aware negative selection (false = classic negative selection)
    FoLitSelection lit_selection = FoLitSelection::SmartKBO; // Fine-grained selection override when non-default
    bool enable_ur_resolution = true; // Bounded Unit-Resulting Resolution (2..4-lit clauses)
    bool enable_ground_cc = true;     // Lightweight incremental Ground Congruence Closure
    bool enable_lrs = true;           // Limited Resource Strategy passive weight frontier pruning
    bool goal_symbol_boost = false;   // Conjecture-relative symbol weighting toward seed symbols
    bool otter_passive_units = false; // Otter-like immediate demodulation/subsumption from passive units
    bool enable_gve = true;           // Gaussian Variable Elimination on linear Int/Real disequalities
    bool enable_ine = true;           // Bounded Linear Inequality Elimination (Fourier-Motzkin)
    bool enable_sat_subsumption = true; // Exact CaDiCaL-backed multi-literal subsumption (wide clauses)
    bool enable_subsumption_resolution = true; // Multi-literal forward/backward subsumption resolution
    bool enable_subterm_abstraction = true; // Bounded subterm abstraction on mixed UF + arithmetic
    bool enable_inproc_induct = true; // In-processing induction on derived ground ADT/Int goals
    bool enable_proof_trace = false;  // Lightweight derivation DAG / TSTP proof recording (OFF by default)
    bool allow_sat_on_complete_saturation = false; // Sound pure-FO complete saturation SAT (OFF by default!)
    double sine_tolerance = 1.8;
    uint32_t sine_depth = 5;
    uint64_t soft_retained_clause_watermark = 65536; // Soft passive clause watermark for memory compaction/LRS
    uint64_t soft_memory_watermark_bytes = 256ULL * 1024ULL * 1024ULL; // Soft 256MB memory watermark
};

struct FoStats {
    uint64_t input_clauses = 0;
    uint64_t given_clauses = 0;
    uint64_t generated_clauses = 0;
    uint64_t demodulations = 0;
    uint64_t subsumptions = 0;
    uint64_t sat_subsumptions = 0;
    uint64_t subsumption_resolutions = 0;
    uint64_t duplicates_dropped = 0;
    uint64_t ur_resolutions = 0;
    uint64_t ext_resolutions = 0;
    uint64_t lrs_pruned = 0;
    uint64_t watermark_compactions = 0;
    uint64_t ground_cc_unsat = 0;
    uint64_t avatar_splits = 0;
    uint64_t avatar_conflicts = 0;
    uint64_t avatar_theory_conflicts = 0;
    uint64_t arith_simplifications = 0;
    uint64_t gve_eliminations = 0;
    uint64_t ine_eliminations = 0;
    uint64_t subterm_abstractions = 0;
    uint64_t inproc_induct_triggers = 0;
    uint64_t inproc_induct_lemmas = 0;
    uint64_t inproc_induct_refutations = 0;
    bool unsat_proved = false;
    bool sat_proved = false;
};

// Standalone First-Order Superposition + AVATAR (+ AVATAR-modulo-Helix) Saturation Engine (UNSAT-only).
// Completely decoupled from Helix's CDCL(T) / CClosure / QuantifierTheory core.
class FoSolver {
public:
    FoSolver() = default;
    explicit FoSolver(FoConfig cfg) : cfg_(cfg) {}

    LBool solve(Theory& th,
                std::span<Term* const> assertions,
                bool enable_sine,
                TimeoutHandler* timeout);

    // Sorted, deduplicated 0-based indices into the `assertions` span passed to `solve(...)`.
    // Cleared on each `solve()`, populated iff `solve()` returns `LBool::UNSAT`.
    const std::vector<uint32_t>& used_assertion_indices() const noexcept {
        return used_assertion_indices_;
    }

    const FoStats& stats() const noexcept { return stats_; }
    FoConfig& config() noexcept { return cfg_; }
    const FoConfig& config() const noexcept { return cfg_; }

    // Proof trace API (populated iff `cfg_.enable_proof_trace == true` and last `solve()` proved UNSAT).
    bool has_proof_trace() const noexcept { return !proof_trace_.empty(); }
    std::string format_tstp_proof(std::string_view problem_name = "helix_problem") const {
        return proof_trace_.format_tstp(problem_name);
    }

private:
    FoConfig cfg_;
    FoStats stats_;
    std::vector<uint32_t> used_assertion_indices_;
    FoProofTrace proof_trace_;
};

} // namespace helix::fo
