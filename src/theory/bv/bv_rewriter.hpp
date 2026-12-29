#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "util/timeout.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::bv {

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

    // Extract a substitution candidate (x -> rhs) without occurs check (for O(V+E) batch cycle filtering).
    bool extract_substitution_candidate(
        Term* assertion,
        const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
        Term*& out_var, Term*& out_rhs) const;

    // Extract a linear BV equality substitution from `(= lhs rhs)` where one side
    // decomposes as `factor * var + rest` (mod 2^w) with odd `factor` and unsubstituted
    // 0-arity BV constant `var` (using modular inverse mod 2^w).
    bool extract_linear_bv_substitution(
        Term* assertion,
        const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
        Term*& out_var, Term*& out_rhs) const;

    // Extract a leading-zero / leading-one domain tightening substitution from a top-level
    // BV inequality against a constant (returns `var -> (concat const_prefix fresh)`).
    // Caller MUST keep the original inequality asserted (only narrows `var`'s bit-width).
    bool extract_bv_ineq_tightening(
        Term* assertion,
        const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst,
        Term*& out_var, Term*& out_rhs) const;

    // Check if `var` occurs freely anywhere inside `t`.
    static bool occurs_in(Term* var, Term* t);

    // Check if `var` is reachable from `t` through term structure and `cur_subst` edges.
    static bool occurs_in_with_subst(
        Term* var, Term* t,
        const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& cur_subst);

    // Sound syntactic disequality check (handles constants, bvnot, base+const offsets, and ITE leaves).
    static bool are_bv_provably_distinct(Term* a, Term* b);

    void clear_cache() {
        cache_.clear();
        extract_cache_.clear();
    }

private:
    struct ExtractKey {
        Term* arg;
        uint64_t hi_lo;
        bool operator==(const ExtractKey& o) const noexcept {
            return arg == o.arg && hi_lo == o.hi_lo;
        }
    };
    struct ExtractKeyHash {
        size_t operator()(const ExtractKey& k) const noexcept {
            size_t h1 = std::hash<Term*>{}(k.arg);
            size_t h2 = std::hash<uint64_t>{}(k.hi_lo);
            return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
        }
    };
    struct ExtractFnKey {
        Sort* sort;
        uint64_t hi_lo;
        bool operator==(const ExtractFnKey& o) const noexcept {
            return sort == o.sort && hi_lo == o.hi_lo;
        }
    };
    struct ExtractFnKeyHash {
        size_t operator()(const ExtractFnKey& k) const noexcept {
            size_t h1 = std::hash<Sort*>{}(k.sort);
            size_t h2 = std::hash<uint64_t>{}(k.hi_lo);
            return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
        }
    };

    FunctionSymbol* get_extract_fn(Sort* arg_sort, uint32_t hi, uint32_t lo);
    Term* rewrite_rec(Term* t,
                      const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst,
                      const std::unordered_map<TermVariable*, Term*>& let_env);
    Term* rewrite_app(ApplicationTerm* app,
                      std::vector<Term*>& ps,
                      const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst);
    Term* rewrite_app_core_array(ApplicationTerm* app,
                                 std::vector<Term*>& ps,
                                 const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst);
    Term* rewrite_app_bv_bitops(ApplicationTerm* app,
                                std::vector<Term*>& ps,
                                const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst);
    Term* rewrite_app_bv_arith(ApplicationTerm* app,
                               std::vector<Term*>& ps,
                               const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& subst);
    Term* rewrite_app_bv_cmp(ApplicationTerm* app,
                             std::vector<Term*>& ps);
    Term* rewrite_extract(FunctionSymbol* fn, Term* arg, uint32_t hi, uint32_t lo, uint32_t depth = 0);

    Theory& th_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache_;
    std::unordered_map<ExtractKey, Term*, ExtractKeyHash> extract_cache_;
    std::unordered_map<ExtractFnKey, FunctionSymbol*, ExtractFnKeyHash> extract_fn_cache_;
    TerminationRequest* cur_term_req_ = nullptr;
    uint64_t extract_steps_ = 0;
    uint32_t beta_depth_ = 0;
};

} // namespace helix::bv
