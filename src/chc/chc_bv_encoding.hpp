#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct BvOpSite {
    uint32_t clause_id = 0;
    std::string op_name;
    uint32_t width = 0;
    Term* arg0_int = nullptr;
    Term* arg1_int = nullptr;
    Term* uf_app = nullptr;
    Term* orig_bv_term = nullptr;
    uint32_t refine_count = 0;
};

struct BvEncodeResult {
    std::unique_ptr<ChcProblem> int_problem;
    std::unique_ptr<BackTranslator> back_translator;
    std::vector<BvOpSite> uf_sites;
    bool has_uf_abstractions = false;
    bool supported = true;
    std::string error;
};

// Word-level BitVector-to-Int CHC encoder with lazy modulo reduction, lazy UF/axiom refinement
// for bitwise & non-linear BV operators, pure-BV BackTranslator, and native BvTheory (CaDiCaL)
// counterexample verification.
class ChcBvEncoding {
public:
    using IntSolverFn = std::function<std::tuple<LBool, ChcSolution, ChcCounterexample>(
        const ChcProblem& int_prob)>;

    // Encode a BV CHC problem into an Int CHC problem with exact linear reductions and lazy UFs.
    static BvEncodeResult encode(const ChcProblem& orig);

    // Solve a BV CHC problem via word-level encoding + lazy bitwise/nonlinear UF refinement
    // backed by native BvTheory (CaDiCaL) counterexample verification.
    static std::tuple<LBool, ChcSolution, ChcCounterexample> solve_with_refinement(
        const ChcProblem& orig,
        const IntSolverFn& int_solver,
        const TimeoutHandler* timeout = nullptr,
        const std::string& sat_solver = "auto",
        uint32_t max_uf_refinements = 24);

    // Evaluate a binary BV operator concretely on unsigned BigInt values modulo 2^width.
    static bool eval_concrete_bv_op(std::string_view op, uint32_t width,
                                    const BigInt& a, const BigInt& b, BigInt& out);

    // Convert an Int-domain formula over lifted BV variables back into a valid pure BitVec formula.
    static Term* translate_int_formula_to_bv(
        Theory& th,
        Term* int_formula,
        const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& int_to_bv_var);
};

} // namespace helix::chc
