#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <vector>

namespace helix {

// Returns true if `t` contains a LambdaTerm anywhere (including quantifier/match bodies).
bool term_contains_lambda(const Term* t);

// If `t` (modulo annotations) is a lambda, or a chain of `select`s whose head beta-reduces to a
// lambda, returns the resulting (unprocessed) lambda term; otherwise returns nullptr.
Term* lambda_head(Theory& th, Term* t);

// Beta-reduces every `(select (lambda (x) body) i)` redex into `body[x := i]` (capture-avoiding).
// Remaining lambdas are kept untouched. Used by model evaluation.
Term* beta_reduce_selects(Theory& th, Term* t);

// Eliminates all lambda terms from `t`:
//   * `(select (lambda (x) b) i)` is beta-reduced to `b[x := i]`;
//   * every other lambda `L = (lambda (x) b)` with free variables `y1..yn` is replaced by a fresh
//     internal array-valued function application `@lambda.k(y1..yn)`, and the defining axiom
//     `(forall (y1..yn x) (= (select (@lambda.k y1..yn) x) b))` is appended to `axioms`.
// The result is equisatisfiable with `t` conjoined with the produced axioms (the fresh symbols are
// definitional extensions), and contains no LambdaTerm.
Term* lift_lambdas(Theory& th, Term* t, std::vector<Term*>& axioms);

} // namespace helix
