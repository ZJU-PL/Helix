#pragma once

#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"
#include "tptp/tptp_parser.hpp"

#include <cstdint>
#include <istream>
#include <ostream>
#include <string>
#include <string_view>

namespace helix::tptp {

enum class SzsStatus : uint8_t {
    Theorem = 0,
    CounterSatisfiable,
    Unsatisfiable,
    Satisfiable,
    GaveUp,
    Error,
};

const char* szs_status_to_string(SzsStatus status) noexcept;
SzsStatus lbool_to_szs(LBool res, bool has_conjecture) noexcept;

struct TptpDriverConfig {
    bool respect_user_side_engines = false;
    bool print_szs = true;
    bool print_model = false;
    bool print_proof = false;
    TptpParserOptions parser_opts;
};

struct TptpSolveResult {
    LBool solver_result = LBool::UNKNOWN;
    SzsStatus szs = SzsStatus::GaveUp;
    bool has_conjecture = false;
    bool ok = true;
    std::string error;
    size_t num_formulas = 0;
    size_t num_type_decls = 0;
};

// Standalone TPTP (CNF / FOF / TFF) frontend driver for HelixSolver.
class TptpDriver {
public:
    TptpDriver(HelixSolver& solver,
               OptionMap& options,
               std::ostream& out,
               TptpDriverConfig cfg = {});

    TptpSolveResult solve_file(const std::string& filename);
    TptpSolveResult solve_stream(std::istream& in,
                                 const std::string& source_name = "<stdin>",
                                 const std::string& base_dir = "");
    TptpSolveResult solve_string(std::string_view input,
                                 const std::string& source_name = "<stdin>",
                                 const std::string& base_dir = "");
    TptpSolveResult solve_problem(const TptpProblem& problem);

    // CLI helpers returning process exit code (0 on valid solve, 1 on parse/type/IO error).
    int run_file(const std::string& filename);
    int run_stream(std::istream& in, const std::string& source_name = "<stdin>");

private:
    LBool run_pure_fo_strategy(size_t num_formulas, bool unsat_only);
    LBool run_arith_quant_strategy(size_t num_formulas);

    HelixSolver& solver_;
    OptionMap& options_;
    std::ostream& out_;
    TptpDriverConfig cfg_;
};

} // namespace helix::tptp
