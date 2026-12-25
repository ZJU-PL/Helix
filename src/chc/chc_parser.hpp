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

class ChcParser {
public:
    // Extract a ChcProblem from SMT-LIB2 assertions in `th`.
    // If `explicit_rels` is non-empty, only those FunctionSymbols are treated as Horn predicates;
    // otherwise all user-declared Bool-returning uninterpreted functions in `th` are Horn predicates.
    static ChcParseResult parse_assertions(
        Theory& th,
        std::span<Term* const> assertions,
        const std::unordered_set<FunctionSymbol*>& explicit_rels = {});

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
};

} // namespace helix::chc
