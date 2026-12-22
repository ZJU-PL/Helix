#pragma once

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace helix {

// One parsed step from an ASCII LRAT proof (as emitted by CaDiCaL 3.x with lrat=1, binary=0).
struct LratStep {
    uint64_t id = 0;
    bool is_deletion = false;
    std::vector<int32_t> lits;
    // Positive entries are antecedent clause IDs; negative entries begin a RAT witness block
    // for clause ID `-ant` (whose literals include the negation of `lits[0]`).
    std::vector<int64_t> antecedents;
};

struct LratStats {
    size_t original_clauses = 0;
    size_t added_steps = 0;
    size_t deletion_steps = 0;
    size_t rat_steps = 0;
    bool concluded_empty = false;
    bool concluded_assumptions = false;
};

// Parse standard ASCII LRAT proof text into a sequence of steps.
bool parse_lrat_text(std::string_view text, std::vector<LratStep>& out_steps, std::string& out_error);

// Strictly verify an LRAT proof against 1-indexed `original_clauses` (and optional `assumptions`).
// Returns true iff every derived step passes exact RUP/RAT verification and either the empty clause
// or a clause consisting solely of negated assumptions is derived.
bool verify_lrat(const std::vector<std::vector<int32_t>>& original_clauses,
                 const std::vector<LratStep>& steps,
                 std::span<const int32_t> assumptions,
                 std::string& out_error,
                 LratStats* out_stats = nullptr);

// Convenience wrapper: parse + verify ASCII LRAT proof text against 1-indexed `original_clauses`.
bool verify_lrat_text(const std::vector<std::vector<int32_t>>& original_clauses,
                      std::string_view lrat_text,
                      std::span<const int32_t> assumptions,
                      std::string& out_error,
                      LratStats* out_stats = nullptr);

// Verify ASCII LRAT proof text when original clauses carry explicit clause IDs
// (required for incremental SAT solving where derived clauses interleave with new original clauses).
bool verify_lrat_indexed(const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& original_clauses,
                         std::string_view lrat_text,
                         std::span<const int32_t> assumptions,
                         std::string& out_error,
                         LratStats* out_stats = nullptr);

} // namespace helix
