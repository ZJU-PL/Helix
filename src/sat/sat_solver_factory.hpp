#pragma once

#include "logic/theory.hpp"
#include "sat/sat_solver.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <memory>
#include <string_view>

namespace smtinterpol {

// Create a pluggable SAT solver backend:
//   "builtin" - built-in DPLLEngine CDCL solver (zero external deps)
//   "cadical" - CaDiCaL backend (requires SMTINTERPOL_HAS_CADICAL)
//   "auto"    - CaDiCaL if compiled in, else "builtin"
std::unique_ptr<SatSolver> make_sat_solver(std::string_view kind,
                                           Theory& smt_theory,
                                           LogProxy& logger,
                                           TerminationRequest* term_req = nullptr);

bool has_cadical_backend() noexcept;

} // namespace smtinterpol
