#pragma once

#include "chc/chc_clause.hpp"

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
};

} // namespace helix::chc
