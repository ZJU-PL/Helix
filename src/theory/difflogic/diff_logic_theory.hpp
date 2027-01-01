#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::dl {

enum class DlResult : uint8_t {
    UNSAT = 0,
    UNKNOWN = 1,
    SAT = 2,
    UNSUPPORTED = 3, // fallback to LinArSolve
};

struct DlConsequence {
    Term* orig_var = nullptr;
    Term* ref_val = nullptr;
    bool is_bool = false;
    std::vector<uint32_t> assump_indices;
};

enum class DlConsequenceStatus : uint8_t {
    Done = 0,
    Aborted = 1,     // timeout / cancel / resource limit
    Unsupported = 2, // fallback to black-box (e.g. overflow or uninitialized state)
};

// Incremental Floyd-Warshall Difference Logic solver for QF_IDL and QF_RDL.
//
// Features:
//   - IDL uses checked 64-bit integer distances (int64_t + __builtin_add_overflow) and
//     cleanly falls back to LinArSolve (DlResult::UNSUPPORTED) on overflow.
//   - RDL uses exact InfinitesimalNumber (Rational + checked int64_t eps) with overflow
//     fallback (never clamps eps) and O(E) epsilon concretization.
//   - Doubly-linked free-atom list with eager theory propagation & lazy path explanations.
//   - Undo-suppression per decision/scope level and zero-allocation hot-path buffers.
//   - Scoped axiom edge fast path (unconditional unit bounds never enter CDCL search).
//   - Full incremental push()/pop(), check-sat-assuming, and unsat assumptions support.
//   - Supports PB/cardinality operators (at-most, at-least, pble, pbge, pbeq).
class DiffLogicSolver {
public:
    static constexpr uint32_t kMaxIdlDim = 4096;
    static constexpr uint32_t kMaxRdlDim = 2048;

    // Adaptive density/size heuristic (modeled on Yices2's create_auto_rdl_solver,
    // calibrated to Helix's LinArSolve crossover): routes large sparse QF_RDL graphs
    // with equalities to LinArSolve while keeping dense/no-equality RDL and IDL in FW.
    static bool should_use_fw(bool is_int, size_t num_vars, size_t num_atoms, size_t num_eqs) noexcept;

    DiffLogicSolver(Theory& th, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~DiffLogicSolver();

    static bool can_handle(const Theory& th);

    void push();
    void pop(uint32_t levels = 1);
    void set_random_seed(uint64_t seed) noexcept { random_seed_ = seed; }
    void set_resource_limit(uint64_t limit) noexcept { resource_limit_ = limit; }
    void set_theory_aware_branching(bool enabled) noexcept { theory_aware_branching_ = enabled; }
    void set_preferred_terms(std::span<Term* const> prefs) {
        preferred_terms_.assign(prefs.begin(), prefs.end());
    }

    DlResult solve(std::span<Term* const> assertions,
                   std::span<const size_t> assertion_marks,
                   std::span<Term* const> assumptions,
                   bool is_int);
    DlResult solve(std::span<Term* const> assertions, bool is_int);

    // White-box Z3-style consequence finding directly on the internal DPLLEngine + FW matrix.
    // Must be called immediately after solve() returned DlResult::SAT (before pop/reset).
    DlConsequenceStatus run_consequences(
        std::span<Term* const> canon_vars,
        std::span<Term* const> orig_vars,
        std::span<Term* const> ref_vals,
        std::vector<DlConsequence>& out_fixed,
        uint32_t chunk_size = 100);

    void reset();

    const std::vector<Term*>& unsat_assumptions() const noexcept { return unsat_assumptions_; }

    // Model value lookup after SAT (returns exact Rational/Bool constant Term*).
    Term* evaluate(Term* t);
    bool check_assertions(std::span<Term* const> assertions, std::string& out_error);
    bool has_value(Term* t) const;
    const std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq>& model_values() const noexcept {
        return model_vals_;
    }

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;

    Theory& th_;
    LogProxy& logger_;
    TerminationRequest* term_req_;
    bool is_int_ = true;
    uint64_t random_seed_ = 0;
    uint64_t resource_limit_ = 0;
    bool theory_aware_branching_ = false;
    std::vector<Term*> preferred_terms_;
    std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> model_vals_;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> bool_vals_;
    std::vector<Term*> unsat_assumptions_;
};

} // namespace helix::dl
