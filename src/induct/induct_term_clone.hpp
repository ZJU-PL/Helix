#pragma once

#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <unordered_map>

namespace helix::induct {

// Fast memoized AST cloner from one Helix Theory instance to another.
// Assumes declarations (sorts, datatypes, user functions) were already cloned
// via HelixSolver::clone_declarations_to(), and lazily declares any fresh aux
// constants or defined functions encountered during traversal.
class TermCloner {
public:
    explicit TermCloner(Theory& dst) : dst_(dst) {}

    Sort* clone_sort(Sort* s);
    FunctionSymbol* clone_fun(FunctionSymbol* fn);
    Term* clone_term(Term* t);

private:
    Term* clone_term_rec(Term* t, std::unordered_map<TermVariable*, TermVariable*>& bound_map);

    Theory& dst_;
    std::unordered_map<Sort*, Sort*> sort_cache_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_cache_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> closed_term_cache_;
};

} // namespace helix::induct
