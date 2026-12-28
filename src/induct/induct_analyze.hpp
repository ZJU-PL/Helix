#pragma once

#include "induct/induct_types.hpp"
#include "smtlib2/helix_solver.hpp"

#include <span>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::induct {

// Tracks active recursive parameter positions for functions defined via
// `define-fun-rec` or quantified constructor/arithmetic recursion axioms
// (inspired by Vampire's FunctionDefinitionHandler / ActiveOccurrenceIterator).
class ActivePositionAnalyzer {
public:
    void analyze(std::span<const RecFunDef> rec_defs, std::span<Term* const> axioms);

    bool is_active(const FunctionSymbol* fn, size_t arg_idx) const noexcept;
    bool is_recursive_fun(const FunctionSymbol* fn) const noexcept;

    // Rank candidate induction variables, ground Skolem constants, and active compound subterms.
    std::vector<InductionTarget> rank_targets(const GoalProblem& problem,
                                              bool allow_adt,
                                              bool allow_int,
                                              bool allow_subterms = true) const;

private:
    void analyze_quant_axiom(const Term* ax);
    void mark_active(const FunctionSymbol* fn, size_t idx);

    std::unordered_map<const FunctionSymbol*, uint64_t> active_mask_;
    std::unordered_set<const FunctionSymbol*> rec_funs_;
};

// Extracts candidate inductive GoalProblems from raw SMT-LIB assertions.
class GoalExtractor {
public:
    static std::vector<GoalProblem> extract(Theory& th,
                                            std::span<Term* const> assertions,
                                            std::span<Term* const> rec_fun_axioms);

    static bool is_inductive_adt_sort(const Sort* s);

    // Extract integer lower/upper bound hints (constant AND symbolic bounds) from hypotheses.
    static void extract_int_bounds(Theory& th,
                                   std::span<Term* const> hyps,
                                   std::vector<IntBoundHint>& out);

    // Extract integer bound hints from disjunctive guards like `(or (< x b) P)` or `(or (not (>= x b)) P)`.
    static void extract_int_bounds_from_disj(Theory& th,
                                             Term* body,
                                             std::vector<IntBoundHint>& out);
};

} // namespace helix::induct
