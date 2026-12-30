#pragma once

#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "opt/maxsmt.hpp"
#include "opt/optsmt.hpp"
#include "smtlib2/helix_solver.hpp"

#include <string_view>
#include <vector>

namespace helix::opt {

// Extracts a weighted 0-1 LIA objective sum (`pb_sum`) into equivalent MaxSAT soft constraints.
bool try_extract_pb_sum(Theory& th,
                        Term* obj,
                        bool is_max,
                        const std::vector<Term*>& hard_asserts,
                        std::vector<SoftConstraint>& out_softs,
                        Rational& out_offset,
                        bool& out_negate);

// Rewrites `min x` s.t. `x >= S_j` (or `max x` s.t. `x <= S_j`), where each `S_j`
// is a 0-1 cardinality sum and `x` occurs nowhere else, into a PB/MaxSAT problem.
bool try_solve_minmax_of_sums(HelixSolver& w,
                              Term* wobj,
                              bool is_max,
                              std::string_view maxsat_engine,
                              const MaxSmtConfig& ms_cfg,
                              bool commit_optimal,
                              OptSmtResult& out_res);

// Unified `elim_01` objective rewriter shared by `execute_lex` and `execute_box`:
// attempts `try_extract_pb_sum` and then `try_solve_minmax_of_sums`.
bool try_solve_elim01_objective(HelixSolver& w,
                                Term* wobj,
                                bool is_max,
                                std::string_view maxsat_engine,
                                const MaxSmtConfig& ms_cfg,
                                bool commit_optimal,
                                OptSmtResult& out_res);

} // namespace helix::opt
