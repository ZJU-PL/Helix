#pragma once

#include "chc/chc_clause.hpp"
#include "util/timeout.hpp"

#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace helix::chc {

struct PreprocConfig {
    bool enable_reachability = true;
    bool enable_equality_prop = true;
    bool enable_constant_prop = true;
    bool enable_simplify = true;
    bool enable_partial_eval = true;
    bool enable_inlining = true;
    bool enable_slicing = true;
    bool enable_clause_shortener = true;
    bool enable_equation_inliner = true;
    // Extended Phase 4 passes
    bool enable_unique_ctor_expand = true;
    bool enable_ctor_arg_expand = true;
    bool enable_size_extend = true;
    bool enable_ctor_type_extend = false; // Enabled selectively when multi-ctor ADTs benefit
    bool enable_array_split = true;
    bool enable_clause_split = true;
    bool enable_finite_domain_preds = true;
    uint32_t max_fixpoint_rounds = 6;
    uint32_t max_inline_product = 16;
    uint32_t max_clauses_after_inline = 512;
    std::string sat_solver = "auto";
};

struct PreprocResult {
    std::unique_ptr<ChcProblem> problem;
    BackTranslatorStack back_translators;
    // Optional initial seed predicates per transformed rel_id (e.g., finite-domain / Bool predicates)
    std::unordered_map<uint32_t, std::vector<Term*>> seed_preds;
    bool solved_trivially_sat = false;
    bool solved_trivially_unsat = false;
    ChcSolution trivial_solution;
    ChcCounterexample trivial_cex;
};

class ChcPreprocessor {
public:
    static PreprocResult run(const ChcProblem& input,
                             const PreprocConfig& cfg = {},
                             const TimeoutHandler* timeout = nullptr);

private:
    static bool pass_simplify_and_shorten(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_equality_prop(ChcProblem& prob);
    static bool pass_reachability(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_constant_and_eq_arg_prop(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_slicer(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_equation_inliner(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_clause_inliner(ChcProblem& prob, BackTranslatorStack& bts,
                                    uint32_t max_prod, uint32_t max_clauses,
                                    const TimeoutHandler* timeout = nullptr);
    static bool pass_partial_constraint_eval(ChcProblem& prob, BackTranslatorStack& bts,
                                             const TimeoutHandler* timeout,
                                             const std::string& sat_solver);
    // Extended ADT / Array / Clause / Finite-domain passes
    static bool pass_unique_ctor_expander(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_ctor_arg_expander(ChcProblem& prob, BackTranslatorStack& bts, bool allow_recursive);
    static bool pass_size_argument_extender(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_ctor_type_extender(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_array_splitter(ChcProblem& prob, BackTranslatorStack& bts);
    static bool pass_clause_splitter(ChcProblem& prob, BackTranslatorStack& bts);
    static void pass_finite_domain_predicates(const ChcProblem& prob,
                                              std::unordered_map<uint32_t, std::vector<Term*>>& seed_preds);
};

} // namespace helix::chc
