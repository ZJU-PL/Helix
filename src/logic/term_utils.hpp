#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

// Computes and caches free variables on Terms (non-recursive).
void compute_free_vars(const Term* term);

// Checks if term has no free variables.
inline bool is_closed(const Term* term) {
    return term->free_vars().empty();
}

// Removes all LetTerms by substitution (preserving sharing via memoization).
Term* formula_unlet(Term* term);

// Removes Annotations (optionally keeping :pattern / :named info via callback).
Term* strip_annotations(Term* term);

// Generic non-recursive bottom-up term transformer with substitution scoping & memoization.
Term* substitute_term(Theory& theory, Term* root,
                      const std::unordered_map<TermVariable*, Term*>& subst);

Term* transform_term(Theory& theory, Term* root,
                     const std::function<Term*(Term*)>& rewrite_post,
                     const std::function<bool()>& should_cancel = {});

// Collects all subterms matching predicate (or collects symbols).
void collect_uninterpreted_funs(const Term* root, std::unordered_set<FunctionSymbol*>& out);

// Returns DAG node count (non-recursive).
size_t dag_size(const Term* root);

// Expands user defined functions (define-fun). Returns nullptr if cancelled via should_cancel.
Term* expand_definitions(Theory& theory, Term* root,
                         const std::function<bool()>& should_cancel = {});

// Checks syntactic equivalence modulo alpha-renaming of bound variables? (simple pointer equality + hash-consing)
bool term_contains_quantifier(const Term* root);
bool term_contains_array(const Term* root);
bool term_contains_datatype(const Term* root);

// Simplifies ground/obvious boolean combinations matching Util.java
Term* util_not(Theory& theory, Term* t);
Term* util_and(Theory& theory, std::span<Term* const> args);
Term* util_or(Theory& theory, std::span<Term* const> args);
Term* util_implies(Theory& theory, Term* a, Term* b);

} // namespace smtinterpol
