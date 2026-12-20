#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol::bv {

// Bitwuzla-inspired BV/Core/Array algebraic rewriter + scoped variable substitution.
// All rewrites are strictly semantics-preserving under SMT-LIB 2 (including div/rem/mod by 0
// and shift >= width edge cases).
class BvRewriter {
public:
    explicit BvRewriter(Theory& th);

    // Rewrite a term bottom-up using current substitution map + algebraic identities.
    // Assumes definitions (define-fun) are expanded by caller or expands lazily.
    Term* rewrite(Term* t,
                  const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst = {},
                  TerminationRequest* term_req = nullptr);

    // Try to extract a cycle-free substitution (x -> rhs) from a top-level assertion.
    // Returns true if `out_var` and `out_rhs` form a valid substitution (with occurs check).
    bool extract_substitution(Term* assertion,
                              const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
                              Term*& out_var, Term*& out_rhs) const;

    // Check if `var` occurs freely anywhere inside `t`.
    static bool occurs_in(Term* var, Term* t);

    void clear_cache() { cache_.clear(); }

private:
    Term* rewrite_rec(Term* t,
                      const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst,
                      const std::unordered_map<TermVariable*, Term*>& let_env);
    Term* rewrite_app(ApplicationTerm* app,
                      std::vector<Term*>& ps,
                      const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst);
    Term* rewrite_extract(FunctionSymbol* fn, Term* arg, uint32_t hi, uint32_t lo);

    Theory& th_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache_;
};

} // namespace smtinterpol::bv
