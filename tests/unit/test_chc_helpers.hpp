#pragma once

#include "test_helpers.hpp"

#include "chc/analysis/chc_karr.hpp"
#include "chc/engines/cegar/chc_loop_templates.hpp"
#include "chc/analysis/chc_accel.hpp"
#include "chc/engines/bit_ic3/chc_bit_ic3.hpp"
#include "chc/encoding/chc_bv_encoding.hpp"
#include "chc/encoding/chc_bv_signed.hpp"
#include "chc/engines/cegar/chc_cegar.hpp"
#include "chc/chc_clause.hpp"
#include "chc/chc_engine_contract.hpp"
#include "chc/engines/spacer/chc_convex_closure.hpp"
#include "chc/engines/spacer/chc_global_guide.hpp"
#include "chc/engines/ice/chc_ice.hpp"
#include "chc/chc_parser.hpp"
#include "chc/analysis/chc_pred_store.hpp"
#include "chc/chc_preprocessor.hpp"
#include "chc/engines/spacer/chc_prop_solver.hpp"
#include "chc/engines/quic3/chc_quant_array.hpp"
#include "chc/chc_solver.hpp"
#include "chc/engines/spacer/chc_spacer.hpp"
#include "chc/engines/spacer/chc_spacer_iuc.hpp"
#include "chc/engines/symabs/chc_symabs.hpp"
#include "chc/engines/symex/chc_symex.hpp"
#include "chc/engines/cegar/chc_template_interp.hpp"
#include "chc/engines/kind/chc_kind.hpp"
#include "chc/engines/tpa/chc_tpa.hpp"
#include "chc/analysis/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "model/mbp/mbi.hpp"
#include "logic/smtlib_constants.hpp"
#include "smtlib2/helix_solver.hpp"
#include "smtlib2/smtlib2_parser.hpp"

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace helix;
using namespace helix::chc;
using helix_test::run_smt2;
using helix_test::trim;

#define CHECK_MSG(cond, msg) ::helix_test::check((cond), std::string(msg).c_str(), __LINE__)

namespace helix_chc_test {
extern int g_passed;



inline ChcProblem parse_horn_script(Theory& th, const std::string& smt2, bool& ok, std::string& err) {
    HelixSolver hs;
    hs.set_option(":print-success", false);
    hs.set_option(":produce-assertions", true);
    std::istringstream iss(smt2);
    std::ostringstream oss;
    SMTLIB2Parser parser(hs, hs.options(), oss);
    parser.parse_stream(iss);

    ChcTermTranslator tr(hs.theory(), th);
    tr.clone_declarations();
    std::vector<Term*> assertions;
    for (Term* a : hs.get_assertions()) {
        assertions.push_back(tr.translate_term(a));
    }
    ChcParseResult pr = ChcParser::parse_assertions(th, assertions);
    ok = pr.ok;
    err = pr.error;
    if (pr.ok && pr.problem) return std::move(*pr.problem);
    ChcProblem empty(th);
    return empty;
}

} // namespace helix_chc_test
