#include "theory/linar/diophantine_systems.hpp"

#include <algorithm>
#include <map>
#include <unordered_map>

namespace helix {

namespace {

size_t bit_len(const BigInt& x) {
    return mpz_sizeinbase(x.raw(), 2);
}

// Euclidean-like nearest integer quotient rounding toward zero/nearest to keep remainders tiny.
BigInt nearest_div(const BigInt& a, const BigInt& b) {
    // Assumes a > 0, b > 0.
    return BigInt::smt_div(a, b);
}

} // namespace

void DiophantineSolver::clear() {
    ext_row_ids_.clear();
    raw_rows_.clear();
    raw_consts_.clear();
    unsat_rows_.clear();
}

void DiophantineSolver::add_equation(uint32_t ext_row_id,
                                     const std::vector<std::pair<uint32_t, BigInt>>& terms,
                                     const BigInt& const_term) {
    ext_row_ids_.push_back(ext_row_id);
    raw_rows_.push_back(terms);
    raw_consts_.push_back(const_term);
}

BigInt DiophantineSolver::get_row_coeff(const Column& col, uint32_t row) {
    auto it = std::lower_bound(col.entries.begin(), col.entries.end(), row,
                               [](const Entry& e, uint32_t r) { return e.row < r; });
    if (it != col.entries.end() && it->row == row) return it->coeff;
    return BigInt(0);
}

void DiophantineSolver::negate_col(Column& col) {
    for (auto& e : col.entries) e.coeff = -e.coeff;
}

bool DiophantineSolver::add_mul_col(Column& dst, const Column& src,
                                    const BigInt& factor, size_t max_bits) {
    if (factor.is_zero()) return true;
    std::vector<Entry> merged;
    merged.reserve(dst.entries.size() + src.entries.size());
    size_t i = 0, j = 0;
    while (i < dst.entries.size() && j < src.entries.size()) {
        if (dst.entries[i].row < src.entries[j].row) {
            merged.push_back(dst.entries[i++]);
        } else if (src.entries[j].row < dst.entries[i].row) {
            BigInt nc = src.entries[j].coeff * factor;
            if (bit_len(nc) > max_bits) return false;
            if (!nc.is_zero()) merged.push_back({src.entries[j].row, std::move(nc)});
            ++j;
        } else {
            BigInt nc = dst.entries[i].coeff + src.entries[j].coeff * factor;
            if (bit_len(nc) > max_bits) return false;
            if (!nc.is_zero()) merged.push_back({dst.entries[i].row, std::move(nc)});
            ++i; ++j;
        }
    }
    while (i < dst.entries.size()) merged.push_back(dst.entries[i++]);
    while (j < src.entries.size()) {
        BigInt nc = src.entries[j].coeff * factor;
        if (bit_len(nc) > max_bits) return false;
        if (!nc.is_zero()) merged.push_back({src.entries[j].row, std::move(nc)});
        ++j;
    }
    dst.entries.swap(merged);
    return true;
}

DiophantineSolver::Status DiophantineSolver::solve(size_t max_bits, size_t max_steps) {
    unsat_rows_.clear();
    const uint32_t nrows = static_cast<uint32_t>(raw_rows_.size());
    if (nrows == 0) return Status::SAT;

    // Build sparse columns and constant column b.
    std::unordered_map<uint32_t, uint32_t> var_to_col;
    std::vector<Column> cols;
    Column bcol;
    bcol.var_id = UINT32_MAX;

    std::vector<bool> row_done(nrows, false);
    for (uint32_t r = 0; r < nrows; ++r) {
        // Quick GCD feasibility check per row first
        BigInt g(0);
        for (const auto& [v, c] : raw_rows_[r]) {
            if (c.is_zero()) continue;
            g = g.is_zero() ? c.abs() : BigInt::gcd(g, c.abs());
            auto [it, ins] = var_to_col.emplace(v, static_cast<uint32_t>(cols.size()));
            if (ins) cols.push_back({v, {}});
            cols[it->second].entries.push_back({r, c});
        }
        if (!raw_consts_[r].is_zero()) {
            bcol.entries.push_back({r, raw_consts_[r]});
        }
        if (g.is_zero()) {
            if (!raw_consts_[r].is_zero()) {
                unsat_rows_.push_back(ext_row_ids_[r]);
                return Status::UNSAT;
            }
            row_done[r] = true;
        } else if (!BigInt::smt_mod(raw_consts_[r], g).is_zero()) {
            unsat_rows_.push_back(ext_row_ids_[r]);
            return Status::UNSAT;
        }
    }

    // Track row provenance conservatively via connected components of original rows.
    // Even better: when a single connected component is unsat, only include rows in that component!
    std::vector<uint32_t> comp_parent(nrows);
    for (uint32_t r = 0; r < nrows; ++r) comp_parent[r] = r;
    auto comp_find = [&](uint32_t x) {
        while (comp_parent[x] != x) {
            comp_parent[x] = comp_parent[comp_parent[x]];
            x = comp_parent[x];
        }
        return x;
    };
    auto comp_unite = [&](uint32_t a, uint32_t b) {
        a = comp_find(a); b = comp_find(b);
        if (a != b) comp_parent[b] = a;
    };
    for (const auto& col : cols) {
        for (size_t i = 1; i < col.entries.size(); ++i) {
            comp_unite(col.entries[0].row, col.entries[i].row);
        }
    }

    // Solve each connected component independently so UNSAT explanations stay minimal!
    std::map<uint32_t, std::vector<uint32_t>> comp_rows;
    for (uint32_t r = 0; r < nrows; ++r) {
        if (!row_done[r]) comp_rows[comp_find(r)].push_back(r);
    }

    size_t steps = 0;
    for (const auto& [root_r, rlist] : comp_rows) {
        std::unordered_map<uint32_t, uint32_t> local_row_map;
        std::vector<uint32_t> local_ext;
        for (uint32_t r : rlist) {
            local_row_map[r] = static_cast<uint32_t>(local_ext.size());
            local_ext.push_back(ext_row_ids_[r]);
        }
        const uint32_t m = static_cast<uint32_t>(local_ext.size());

        std::vector<Column> A;
        for (const auto& col : cols) {
            if (col.entries.empty()) continue;
            if (comp_find(col.entries[0].row) != root_r) continue;
            Column nc;
            nc.var_id = col.var_id;
            for (const auto& e : col.entries) {
                nc.entries.push_back({local_row_map[e.row], e.coeff});
            }
            A.push_back(std::move(nc));
        }
        Column b;
        b.var_id = UINT32_MAX;
        for (const auto& e : bcol.entries) {
            auto it = local_row_map.find(e.row);
            if (it != local_row_map.end()) b.entries.push_back({it->second, e.coeff});
        }

        // Pre-eliminate singleton ±1 columns (x appears only in row r with coeff ±1).
        std::vector<bool> done(m, false);
        bool eliminated = true;
        while (eliminated) {
            eliminated = false;
            for (auto& col : A) {
                if (col.entries.size() == 1 && col.entries[0].coeff.abs().is_one()) {
                    uint32_t r = col.entries[0].row;
                    if (!done[r]) {
                        done[r] = true;
                        col.entries.clear();
                        eliminated = true;
                    }
                }
            }
            // Also drop eliminated row entries from remaining columns & b
            for (auto& col : A) {
                col.entries.erase(std::remove_if(col.entries.begin(), col.entries.end(),
                                                 [&](const Entry& e) { return done[e.row]; }),
                                  col.entries.end());
            }
            b.entries.erase(std::remove_if(b.entries.begin(), b.entries.end(),
                                           [&](const Entry& e) { return done[e.row]; }),
                            b.entries.end());
        }

        // Rosser's column reduction loop
        while (true) {
            // Select sparsest undone row
            uint32_t pivot_row = UINT32_MAX;
            size_t best_nnz = SIZE_MAX;
            for (uint32_t r = 0; r < m; ++r) {
                if (done[r]) continue;
                size_t nnz = 0;
                for (const auto& col : A) {
                    if (!get_row_coeff(col, r).is_zero()) ++nnz;
                }
                if (nnz == 0) {
                    if (!get_row_coeff(b, r).is_zero()) {
                        unsat_rows_ = local_ext;
                        return Status::UNSAT;
                    }
                    done[r] = true;
                    continue;
                }
                if (nnz < best_nnz) {
                    best_nnz = nnz;
                    pivot_row = r;
                }
            }
            if (pivot_row == UINT32_MAX) break; // component solved!

            // Split A into C (columns nonzero in pivot_row) and remaining A
            std::vector<Column> C, next_A;
            C.reserve(best_nnz);
            for (auto& col : A) {
                BigInt c = get_row_coeff(col, pivot_row);
                if (!c.is_zero()) {
                    if (c.is_negative()) negate_col(col);
                    C.push_back(std::move(col));
                } else {
                    next_A.push_back(std::move(col));
                }
            }

            // Rosser reduction: repeatedly subtract floor(c1 / c2) * col2 from col1,
            // also reducing constant vector b against c1!
            while (C.size() >= 2) {
                if (++steps > max_steps) return Status::ABORTED;
                // Find largest (i1) and second largest (i2) coefficient in pivot_row
                size_t i1 = 0, i2 = 1;
                BigInt v1 = get_row_coeff(C[0], pivot_row);
                BigInt v2 = get_row_coeff(C[1], pivot_row);
                if (v2 > v1) { std::swap(i1, i2); std::swap(v1, v2); }
                for (size_t i = 2; i < C.size(); ++i) {
                    BigInt vi = get_row_coeff(C[i], pivot_row);
                    if (vi > v1) { i2 = i1; v2 = v1; i1 = i; v1 = vi; }
                    else if (vi > v2) { i2 = i; v2 = vi; }
                }
                BigInt q = nearest_div(v1, v2);
                if (!add_mul_col(C[i1], C[i2], -q, max_bits)) return Status::ABORTED;

                BigInt br = get_row_coeff(b, pivot_row);
                BigInt rem_v1 = get_row_coeff(C[i1], pivot_row);
                if (!rem_v1.is_zero() && !br.is_zero()) {
                    BigInt qb = BigInt::smt_div(br, rem_v1);
                    if (!qb.is_zero()) {
                        if (!add_mul_col(b, C[i1], -qb, max_bits)) return Status::ABORTED;
                    }
                }
                if (rem_v1.is_zero()) {
                    next_A.push_back(std::move(C[i1]));
                    C[i1] = std::move(C.back());
                    C.pop_back();
                }
            }

            // Now C has exactly 1 column with positive coeff c0 in pivot_row.
            BigInt c0 = get_row_coeff(C[0], pivot_row);
            BigInt br = get_row_coeff(b, pivot_row);
            if (!BigInt::smt_mod(br, c0).is_zero()) {
                unsat_rows_ = local_ext;
                return Status::UNSAT;
            }
            if (!br.is_zero()) {
                BigInt k = br / c0;
                if (!add_mul_col(b, C[0], -k, max_bits)) return Status::ABORTED;
            }
            // C[0] moves to solved matrix S (discarded because we only check feasibility).
            done[pivot_row] = true;
            A.swap(next_A);
        }
    }
    return Status::SAT;
}

} // namespace helix
