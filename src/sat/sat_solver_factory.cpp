#include "sat/sat_solver_factory.hpp"
#include "logic/exceptions.hpp"
#include "sat/cadical_solver.hpp"
#include "sat/dpll_sat_solver.hpp"

#include <algorithm>
#include <cctype>
#include <string>

namespace smtinterpol {

bool has_cadical_backend() noexcept {
#ifdef SMTINTERPOL_HAS_CADICAL
    return true;
#else
    return false;
#endif
}

std::unique_ptr<SatSolver> make_sat_solver(std::string_view kind,
                                           Theory& smt_theory,
                                           LogProxy& logger,
                                           TerminationRequest* term_req) {
    std::string k(kind);
    for (char& c : k) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));

    if (k == "auto") {
#ifdef SMTINTERPOL_HAS_CADICAL
        k = "cadical";
#else
        k = "builtin";
#endif
    }
    if (k == "cadical") {
#ifdef SMTINTERPOL_HAS_CADICAL
        return std::make_unique<CadicalSolver>();
#else
        throw SMTLIBException("SAT backend 'cadical' is not enabled in this build");
#endif
    }
    if (k == "builtin" || k == "dpll" || k.empty()) {
        return std::make_unique<DpllSatSolver>(smt_theory, logger, term_req);
    }
    throw SMTLIBException("Unknown SAT solver backend: " + std::string(kind));
}

} // namespace smtinterpol
