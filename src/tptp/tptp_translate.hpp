#pragma once

#include "tptp/tptp_internal.hpp"

namespace helix::tptp::detail {

struct TptpTranslateOutput {
    TptpSymbolRegistry registry;
    bool has_unmodeled_approx = false;
};

TptpTranslateOutput translate_and_assert_tptp(HelixSolver& solver,
                                              const ProblemProfile& prof,
                                              const TptpProblem& problem);

} // namespace helix::tptp::detail
