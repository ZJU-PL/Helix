#pragma once

#include <cstdint>
#include <functional>
#include <initializer_list>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace helix {

// Optional lazy IPASIR-UP theory checker invoked on complete assignments during CDCL search.
struct LazyTheoryChecker {
    virtual ~LazyTheoryChecker() = default;
    // Returns true if the candidate model is accepted without injecting external clauses.
    // Returns false with non-empty `out_clauses` to inject strictly falsified conflict clauses
    // over existing SAT variables without restarting.
    virtual bool check_model(const std::function<int32_t(int32_t)>& model_val,
                             std::vector<std::vector<int32_t>>& out_clauses) = 0;
    // Called only when clause `idx` from the most recent check_model() call has actually been
    // delivered (terminated with 0) to the SAT solver.
    virtual void on_clause_sent(size_t idx) { (void)idx; }
};

// Minimal IPASIR-style pluggable SAT solver interface (inspired by Bitwuzla's SatSolver).
// Literals are signed non-zero 32-bit integers (variable v >= 1, negation -v).
// solve() returns:
//   10 = SAT
//   20 = UNSAT
//    0 = UNKNOWN (timeout / terminated)
class SatSolver {
public:
    static constexpr int SAT = 10;
    static constexpr int UNSAT = 20;
    static constexpr int UNKNOWN = 0;

    virtual ~SatSolver() = default;

    // Allocate a fresh positive variable id >= 1.
    virtual int32_t new_var() = 0;

    // IPASIR clause builder: lit == 0 terminates the clause.
    virtual void add(int32_t lit) = 0;

    void add_clause(std::initializer_list<int32_t> lits) {
        for (int32_t l : lits) add(l);
        add(0);
    }
    void add_clause(std::span<const int32_t> lits) {
        for (int32_t l : lits) add(l);
        add(0);
    }
    void add_clause(const std::vector<int32_t>& lits) {
        for (int32_t l : lits) add(l);
        add(0);
    }

    // Add assumption literal for the next solve() call (cleared automatically after solve()).
    virtual void assume(int32_t lit) = 0;

    // Solve under current clauses + assumptions.
    virtual int solve() = 0;

    // Model value of literal after SAT: +1 (true), -1 (false), 0 (unassigned).
    virtual int32_t value(int32_t lit) const = 0;

    // Optional hint before adding clauses for the next incremental round: tells the backend
    // that the previous SAT model will no longer be queried, avoiding full-model snapshots.
    virtual void release_model() {}

    // True if assumption literal participated in the UNSAT core after UNSAT.
    virtual bool failed(int32_t lit) const = 0;

    // Optional inprocessing / backbone queries (implemented by CaDiCaL).
    virtual int simplify() { return 0; }
    virtual int fixed(int32_t lit) const { (void)lit; return 0; }

    // Optional unit propagation under current assumptions (implemented by CaDiCaL 3.x).
    // Returns UNSAT (20) on conflict, SAT (10) if complete model, UNKNOWN (0) otherwise
    // (populating `implied_lits` with unit-propagated literals on UNKNOWN).
    virtual bool supports_propagate() const noexcept { return false; }
    virtual int propagate(std::vector<int32_t>& implied_lits) {
        implied_lits.clear();
        return UNKNOWN;
    }

    // Optional phase-saving hints and per-solve conflict limit (implemented by CaDiCaL).
    virtual void set_phase(int32_t lit) { (void)lit; }
    virtual void unphase(int32_t lit) { (void)lit; }
    virtual void set_conflict_limit(int64_t limit) { (void)limit; }

    // Optional ASCII LRAT proof tracing (implemented by CaDiCaL 3.x backend).
    // Call enable_lrat_tracing() BEFORE adding any clauses or solving.
    virtual bool supports_lrat_tracing() const noexcept { return false; }
    virtual bool enable_lrat_tracing() { return false; }
    virtual bool lrat_tracing_enabled() const noexcept { return false; }
    virtual std::string extract_lrat_proof() { return {}; }
    virtual const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& traced_original_clauses() const {
        static const std::vector<std::pair<uint64_t, std::vector<int32_t>>> kEmpty;
        return kEmpty;
    }

    // Optional termination callback: return non-zero to abort solve().
    virtual void set_terminate(void* state, int (*cb)(void* state)) {
        (void)state;
        (void)cb;
    }

    // Optional IPASIR-UP lazy theory checker hook (implemented by CaDiCaL 3.x backend).
    virtual void set_lazy_checker(LazyTheoryChecker* checker) { (void)checker; }
    virtual bool supports_lazy_checker() const noexcept { return false; }

    // Optional tuning profile ("default", "sat", "unsat").
    virtual void set_profile(std::string_view profile) { (void)profile; }

    // Current number of allocated SAT variables.
    virtual int32_t num_vars() const noexcept { return 0; }

    virtual std::string_view name() const noexcept = 0;
};

} // namespace helix
