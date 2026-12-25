#pragma once

#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/na_plugin.hpp"
#include "mcsat/trail.hpp"
#include "mcsat/variable_db.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

enum class L2OResult : uint8_t {
    SKIPPED = 0,
    HINTS_WRITTEN = 1,
    SOLUTION_FOUND = 2,
};

// Logic-to-Optimization (L2O) local-search hint generator for MCSAT.
//
// Translates asserted Boolean + Nonlinear Arithmetic formulas into a non-negative
// violation cost function, runs feasible-set-aware coordinate hill-climbing on
// unassigned variables with incremental delta-cost evaluation, and writes
// capped-denominator rational/Boolean hints into Trail's value cache.
//
// Hints are strictly advisory (verified against feasibility sets by NaPlugin::decide),
// so soundness is never affected.
class L2O {
public:
    L2O(const McsatTermTable& terms, const VariableDB& var_db)
        : terms_(terms), var_db_(var_db) {}

    void add_assertion(TermId f);
    void push();
    void pop();
    void clear();

    bool empty() const noexcept { return assertions_.empty(); }

    // Runs coordinate hill-climbing on `assertions_` (plus any `extra_assertions`)
    // and populates advisory hints in `trail`'s value cache.
    L2OResult run(Trail& trail,
                  const NaPlugin& na,
                  bool use_cached_values,
                  const std::vector<TermId>& extra_assertions = {});

    uint64_t num_runs() const noexcept { return stat_runs_; }
    uint64_t num_solutions() const noexcept { return stat_solutions_; }

private:
    const McsatTermTable& terms_;
    const VariableDB& var_db_;

    std::vector<TermId> assertions_;
    std::vector<size_t> scopes_;

    uint64_t stat_runs_ = 0;
    uint64_t stat_solutions_ = 0;
};

} // namespace helix::mcsat
