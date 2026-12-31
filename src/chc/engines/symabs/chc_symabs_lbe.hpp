#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <memory>
#include <unordered_set>

namespace helix::chc {

struct SymAbsLbeConfig {
    uint32_t max_lbe_dag_nodes = 256;
    uint32_t max_lbe_clauses = 256;
    uint32_t max_inline_product = 8;
    uint32_t max_rounds = 32;
};

struct SymAbsLbeResult {
    std::unique_ptr<ChcProblem> problem;
    BackTranslatorStack back_translators;
    std::unordered_set<uint32_t> eliminated_rels;
    bool modified = false;
};

// Controlled cutpoint-preserving Large-Block Encoding (LBE) for symbolic abstraction.
// Identifies Bourdoncle WTO loop headers and self-loops as cutpoints, then greedily
// inlines non-cutpoint intermediate predicates while strictly bounding resulting clause
// constraint DAG size and total clause count, recording exact QF BackTranslators.
class ChcSymAbsLbe {
public:
    static SymAbsLbeResult run(const ChcProblem& input,
                               const SymAbsLbeConfig& cfg = {},
                               const TimeoutHandler* timeout = nullptr);
};

} // namespace helix::chc
