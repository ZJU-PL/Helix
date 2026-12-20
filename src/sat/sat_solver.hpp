#pragma once

#include <cstdint>
#include <initializer_list>
#include <span>
#include <string_view>
#include <vector>

namespace smtinterpol {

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

    // True if assumption literal participated in the UNSAT core after UNSAT.
    virtual bool failed(int32_t lit) const = 0;

    // Optional inprocessing / backbone queries (implemented by CaDiCaL).
    virtual int simplify() { return 0; }
    virtual int fixed(int32_t lit) const { (void)lit; return 0; }

    // Optional termination callback: return non-zero to abort solve().
    virtual void set_terminate(void* state, int (*cb)(void* state)) {
        (void)state;
        (void)cb;
    }

    virtual std::string_view name() const noexcept = 0;
};

} // namespace smtinterpol
