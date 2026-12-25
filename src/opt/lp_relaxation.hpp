#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "opt/maxsmt.hpp"

#include <cstdint>
#include <span>
#include <utility>
#include <vector>

namespace helix::opt {

struct LpRelaxationResult {
    bool valid = false;
    Rational lower = Rational::zero();
    // Integral soft literal assignments from the LP optimal solution (index into softs, value).
    std::vector<std::pair<size_t, bool>> rounding;
    size_t num_dropped = 0;
};

// Computes a sound continuous LP-relaxation lower bound for a MaxSMT problem over
// hard clauses, PB atoms (at-most/at-least/pble/pbge/pbeq), linear arithmetic
// inequalities/equalities, and paired indicator constraints, bounded by `rlimit`
// (0 = no resource limit) and optional `timeout_ms` (0 = no timeout).
LpRelaxationResult compute_lp_relaxation(std::span<Term* const> hard_constraints,
                                         const std::vector<SoftConstraint>& softs,
                                         uint64_t rlimit = 1000000,
                                         int64_t timeout_ms = 0);

} // namespace helix::opt
