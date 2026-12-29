#pragma once

#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "tptp/tptp_internal.hpp"
#include "tptp/tptp_parser.hpp"

#include <ostream>
#include <string>
#include <string_view>

namespace helix::tptp::detail {

std::string format_szs_source_name(std::string_view raw);

void emit_szs_finite_model(std::ostream& out,
                           std::string_view source_label,
                           HelixSolver& solver,
                           const OptionMap& options,
                           const TptpSymbolRegistry& reg,
                           bool is_pure_fo);

void emit_szs_proof(std::ostream& out,
                    std::string_view source_label,
                    const HelixSolver& solver,
                    const TptpProblem& orig_problem);

} // namespace helix::tptp::detail
