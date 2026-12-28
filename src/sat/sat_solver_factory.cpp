#include "sat/sat_solver_factory.hpp"
#include "logic/exceptions.hpp"
#include "sat/cadical_solver.hpp"
#include "sat/cms_solver.hpp"
#include "sat/kissat_solver.hpp"

#include <algorithm>
#include <cctype>
#include <string>

namespace helix {

bool has_cadical_backend() noexcept {
    return true;
}

bool has_kissat_backend() noexcept {
#ifdef HELIX_HAS_KISSAT
    return true;
#else
    return false;
#endif
}

bool has_cms_backend() noexcept {
#ifdef HELIX_HAS_CMS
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

    if (k == "auto" || k.empty() || k == "cadical") {
        return std::make_unique<CadicalSolver>();
    }
    if (k == "kissat") {
#ifdef HELIX_HAS_KISSAT
        return std::make_unique<KissatSolver>();
#else
        throw SMTLIBException("SAT backend 'kissat' is not enabled in this build");
#endif
    }
    if (k == "cms" || k == "cryptominisat") {
#ifdef HELIX_HAS_CMS
        return std::make_unique<CmsSolver>();
#else
        throw SMTLIBException("SAT backend 'cms' is not enabled in this build");
#endif
    }
    throw SMTLIBException("Unknown SAT solver backend: " + std::string(kind));
}

} // namespace helix
