#pragma once

#include "logic/theory.hpp"
#include "sat/sat_solver.hpp"
#include "util/logger.hpp"
#include "util/timeout.hpp"

#include <memory>
#include <string_view>

namespace helix {

// Create a pluggable SAT solver backend:
//   "builtin"       - built-in DPLLEngine CDCL solver (zero external deps)
//   "cadical"       - CaDiCaL 3.x backend (requires HELIX_HAS_CADICAL)
//   "kissat"        - Kissat backend (requires HELIX_HAS_KISSAT)
//   "cms" / "cryptominisat" - CryptoMiniSat backend (requires HELIX_HAS_CMS)
//   "auto"          - CaDiCaL -> Kissat -> CMS -> "builtin"
std::unique_ptr<SatSolver> make_sat_solver(std::string_view kind,
                                           Theory& smt_theory,
                                           LogProxy& logger,
                                           TerminationRequest* term_req = nullptr);

bool has_cadical_backend() noexcept;
bool has_kissat_backend() noexcept;
bool has_cms_backend() noexcept;

} // namespace helix
