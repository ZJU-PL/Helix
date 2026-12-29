#pragma once

#include "fmb/fmb_types.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <span>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix::fmb {

struct FmbProblem {
    bool eligible = false;
    bool trivially_unsat = false;
    bool timed_out = false;

    std::vector<FmbSortInfo> sorts;
    std::vector<FmbFunInfo> funs;
    std::vector<FmbPredInfo> preds;
    std::vector<FmbFlatClause> clauses;

    // Non-recursive eliminated function/constant definitions (in elimination order;
    // model extraction reconstructs them in reverse order so dependencies are decoded first).
    std::vector<FmbElimFunDef> elim_fun_defs;

    // Pairwise constant disequalities `(c1, c2)` extracted from unit `c1 != c2` clauses
    // for clique lower-bound inference & clique-first symmetry breaking.
    std::vector<std::pair<FunId, FunId>> const_diseqs;

    std::unordered_map<const Sort*, SortId> sort_map;
    std::unordered_map<const FunctionSymbol*, FunId> fun_map;
    std::unordered_map<const FunctionSymbol*, PredId> pred_map;

    // Lazy fixed-cardinality-2 Bool proxy sort (used only if Bool-arg UF symbols occur).
    SortId bool_proxy_sort = kInvalidSort;
    FunId bool_false_fun = kInvalidFun;
    FunId bool_true_fun = kInvalidFun;
};

// Clausify & flatten SMT-LIB UF / Enum-DT / small-UFBV assertions (with Enum-DT tester &
// match desugaring, function definition elimination, term-ITE lifting, Bool-arg proxy,
// minimal-arity Skolemization/Tseitin, and DefinitionIntroduction clause splitting).
FmbProblem build_fmb_problem(Theory& th, std::span<Term* const> assertions,
                             TimeoutHandler* timeout = nullptr);

} // namespace helix::fmb
