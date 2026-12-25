#pragma once

#include "chc/chc_clause.hpp"

#include <span>
#include <string>
#include <unordered_set>
#include <vector>

namespace helix::chc {

struct ChcParseResult {
    bool ok = false;
    std::string error;
    std::unique_ptr<ChcProblem> problem;
};

struct RecFunLowerResult {
    bool ok = false;
    std::string error;
    std::vector<FunctionSymbol*> internal_rels;
    std::vector<Term*> def_clauses;
    std::vector<Term*> rules;
    std::vector<std::string> rule_names;
    std::vector<Term*> axioms;
    std::vector<Term*> queries;
};

class ChcParser {
public:
    // Extract a ChcProblem from SMT-LIB2 assertions in `th`.
    // If `explicit_rels` is non-empty, only those FunctionSymbols are treated as Horn predicates;
    // otherwise all user-declared Bool-returning uninterpreted functions in `th` (excluding
    // `rec_funs`) are Horn predicates. Any `rec_funs` are lowered via sound graph relationalization
    // into internal Horn relations with a base-case SCC soundness check.
    static ChcParseResult parse_assertions(
        Theory& th,
        std::span<Term* const> assertions,
        const std::unordered_set<FunctionSymbol*>& explicit_rels = {},
        std::span<const RecFunDef> rec_funs = {});

    // Extract Horn clauses from a single assertion into an existing ChcProblem.
    // Returns false with `out_error` on non-Horn formulas.
    static bool parse_assertion_into(
        ChcProblem& prob,
        Term* assertion,
        const std::unordered_set<FunctionSymbol*>& rel_funs,
        std::string& out_error,
        std::string_view rule_name = "");

    // Expand MatchTerm nodes to nested ite over datatype testers/selectors.
    static Term* lower_match_terms(Theory& th, Term* root);

    // Relationalize recursive functions and rewrite fixedpoint rules, axioms, and queries
    // into pure Horn formulas over internal graph relations (for Fixedpoint API import).
    static RecFunLowerResult lower_rec_funs_for_fixedpoint(
        Theory& th,
        const std::unordered_set<FunctionSymbol*>& explicit_rels,
        std::span<const RecFunDef> rec_funs,
        std::span<const HelixSolver::FpRuleEntry> rules,
        std::span<Term* const> axioms,
        std::span<Term* const> queries);
};

} // namespace helix::chc
