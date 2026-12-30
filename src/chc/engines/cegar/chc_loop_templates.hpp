#pragma once

#include "chc/analysis/chc_karr.hpp"
#include "chc/chc_clause.hpp"
#include "logic/rational.hpp"

#include <array>
#include <cstdint>
#include <utility>
#include <vector>

namespace helix::chc {

enum class ArgRole : uint8_t {
    NonNumeric = 0,
    Unchanged = 1,
    Modified = 2,
};

struct RelLoopInfo {
    uint32_t rel_id = 0;
    uint32_t scc_id = 0;
    bool is_cyclic = false;
    std::vector<ArgRole> arg_roles;
    std::vector<std::pair<uint32_t, uint32_t>> coupled_pairs;
    // Coupled numeric triples (i < j < k) occurring together in constraints or updates.
    std::vector<std::array<uint32_t, 3>> coupled_triples;
    // Constant per-cycle step deltas observed across self-loops and elementary SCC cycles
    // (each vector maps arg_idx -> non-zero rational delta along one cycle).
    std::vector<std::vector<std::pair<uint32_t, Rational>>> cycle_deltas;
};

class LoopDetector {
public:
    static std::vector<RelLoopInfo> analyze(const ChcProblem& prob);
};

struct NumericTemplate {
    Term* expr = nullptr;    // Int or Real term over rel.canonical_params
    uint32_t cost = 1;       // Lower cost = preferred template
    bool want_upper = true;
    bool want_lower = true;
};

struct BoolTemplate {
    Term* pred = nullptr;    // Bool formula over rel.canonical_params
    uint32_t cost = 1;
};

struct RelTemplates {
    std::vector<NumericTemplate> numeric;
    std::vector<BoolTemplate> boolean;
};

class AbstractionBuilder {
public:
    static std::vector<RelTemplates> build(const ChcProblem& prob,
                                           const std::vector<RelLoopInfo>& loop_info);

    static std::vector<RelTemplates> build(const ChcProblem& prob,
                                           const std::vector<RelLoopInfo>& loop_info,
                                           const std::vector<RelAffineInvariant>& karr_invs);
};

} // namespace helix::chc
