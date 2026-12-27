#pragma once

#include "logic/function_symbol.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <unordered_map>

namespace helix {

class HelixSolver;

struct TermTranslatorOptions {
    // If false, `define-fun` symbols are cloned into the destination Theory.
    // If true, `define-fun` applications are beta-expanded directly during term translation.
    bool expand_defined_funs = false;

    // If true, AnnotatedTerm nodes and their annotation payloads are translated and preserved.
    // If false, AnnotatedTerm wrappers are stripped.
    bool preserve_annotations = true;

    // If true, user-defined sort aliases (`define-sort`) are cloned into the destination Theory.
    // If false, defined sorts are translated directly to their underlying real_sort().
    bool preserve_defined_sorts = true;
};

// Memoized cross-Theory AST translator (zero string round-trips).
// Translates Sorts, FunctionSymbols, Terms, and Declarations from `src` to `dst`.
class TermTranslator {
public:
    TermTranslator(const Theory& src, Theory& dst, TermTranslatorOptions opts = {});

    Sort* translate_sort(Sort* s);
    FunctionSymbol* translate_fun(FunctionSymbol* f);
    Term* translate_term(Term* t);

    // Clone all user-declared sorts (uninterpreted, datatypes, defined sorts) and
    // functions (declared and, unless expand_defined_funs is set, defined) from src to dst.
    void clone_declarations();

    void bind_sort(Sort* src, Sort* dst) {
        if (src && dst) sort_map_[src] = dst;
    }
    void bind_fun(FunctionSymbol* src, FunctionSymbol* dst) {
        if (src && dst) fun_map_[src] = dst;
    }
    void bind_var(TermVariable* src, Term* dst) {
        if (src && dst) {
            var_term_map_[src] = dst;
            term_map_.clear();
        }
    }
    void bind_term(Term* src, Term* dst) {
        if (src && dst) {
            pinned_terms_[src] = dst;
            term_map_.clear();
        }
    }
    void clear_term_cache() { term_map_.clear(); }

    const TermTranslatorOptions& options() const noexcept { return opts_; }
    const Theory& src_theory() const noexcept { return src_; }
    Theory& dst_theory() noexcept { return dst_; }

private:
    void ensure_datatype_cloned(SortSymbol* ss);
    void register_datatype_body(SortSymbol* src_sym, SortSymbol* dst_sym);
    void ensure_defined_sort_cloned(SortSymbol* ss);
    bool term_mentions_active_bound_var(const Term* t) const;

    const Theory& src_;
    Theory& dst_;
    TermTranslatorOptions opts_;

    std::unordered_map<Sort*, Sort*> sort_map_;
    std::unordered_map<SortSymbol*, SortSymbol*> sort_sym_map_;
    std::unordered_map<SortSymbol*, Sort*> sort_var_map_;
    std::unordered_map<FunctionSymbol*, FunctionSymbol*> fun_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> pinned_terms_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> term_map_;
    std::unordered_map<TermVariable*, TermVariable*> var_map_;
    std::unordered_map<TermVariable*, Term*> var_term_map_;
    // Active lexical binder mappings (Quantified, Let, Lambda, Match, define-fun body).
    std::unordered_map<TermVariable*, Term*> bound_var_map_;
    uint32_t binder_depth_ = 0;
    uint32_t sort_var_depth_ = 0;
};

// Clone logic (if unset on dst_solver) and all user declarations from `src` into `dst_solver`.
void clone_declarations(const Theory& src, HelixSolver& dst_solver, TermTranslatorOptions opts = {});

} // namespace helix
