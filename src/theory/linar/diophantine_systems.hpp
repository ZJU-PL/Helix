#pragma once

#include "logic/bigint.hpp"

#include <cstdint>
#include <utility>
#include <vector>

namespace helix {

// Sparse solver for linear Diophantine systems A * x + b = 0 over Z
// using Rosser's unimodular column reduction algorithm (Chou & Collins, 1982).
//
// Features:
//   - Pre-eliminates columns appearing in a single row with coefficient ±1.
//   - Processes sparsest remaining row first to minimize fill-in.
//   - Reduces constant column `b` inside the Rosser loop to control coefficient growth.
//   - Bit-length abort guard (returns Status::ABORTED cleanly if entries exceed `max_bits`).
//   - Tracks row indices involved in an unsat proof row for exact theory conflict clauses.
class DiophantineSolver {
public:
    enum class Status : uint8_t {
        SAT,
        UNSAT,
        ABORTED,
    };

    void clear();

    // Add equation: sum_i coeff_i * x_{var_i} + const_term = 0.
    // `ext_row_id` is an opaque caller identifier returned in `unsat_rows()` on UNSAT.
    void add_equation(uint32_t ext_row_id,
                      const std::vector<std::pair<uint32_t, BigInt>>& terms,
                      const BigInt& const_term);

    Status solve(size_t max_bits = 4096, size_t max_steps = 8192);

    // On UNSAT: external row IDs contributing to the contradiction (conservative sound subset).
    const std::vector<uint32_t>& unsat_rows() const noexcept { return unsat_rows_; }

private:
    struct Entry {
        uint32_t row;
        BigInt coeff;
    };
    struct Column {
        uint32_t var_id = 0;
        std::vector<Entry> entries; // sorted strictly by row
    };

    static BigInt get_row_coeff(const Column& col, uint32_t row);
    static bool add_mul_col(Column& dst, const Column& src, const BigInt& factor, size_t max_bits);
    static void negate_col(Column& col);

    std::vector<uint32_t> ext_row_ids_;
    std::vector<std::vector<std::pair<uint32_t, BigInt>>> raw_rows_;
    std::vector<BigInt> raw_consts_;
    std::vector<uint32_t> unsat_rows_;
};

} // namespace helix
