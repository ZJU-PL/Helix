#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/strings/string_rewriter.hpp"

#include <cstddef>
#include <cstdint>
#include <unordered_map>

namespace helix::sygus {

enum class RewriteLevel : uint8_t {
    NONE = 0,
    BASIC = 1,
    EXTENDED = 2,
};

// Unified multi-theory memoized term simplifier for SyGuS enumeration,
// grammar normalization, and abduction.
//
// Composes:
//   - Bool / Core / ITE / Eq / Distinct normalization
//   - Arithmetic linear normalization via SMTAffineTerm (+ constant folding, canonical
//     linear equalities and inequalities, partiality-preserving div/mod/real-div)
//   - BitVector & Array simplification via bv::BvRewriter
//   - FloatingPoint simplification via fp::rewrite_fp_app / fp::rewrite_fp_eq
//   - String & RegLan simplification via strings::StringRewriter
//   - FiniteField constant folding and algebraic identities
//   - Datatype constructor/selector/tester/equality folding
class SygusRewriter {
public:
    explicit SygusRewriter(Theory& th, RewriteLevel level = RewriteLevel::EXTENDED);

    RewriteLevel level() const noexcept { return level_; }
    void set_level(RewriteLevel level) {
        if (level_ != level) {
            level_ = level;
            clear_cache();
        }
    }

    // Bottom-up memoized rewrite to canonical normal form for the configured RewriteLevel.
    Term* rewrite(Term* t);

    // Single-node head rewrite assuming immediate children are already simplified.
    Term* rewrite_head(Term* t);

    void clear_cache() {
        cache_.clear();
        bv_rewriter_.clear_cache();
    }

    size_t cache_size() const noexcept { return cache_.size(); }

    Theory& theory() noexcept { return th_; }
    const Theory& theory() const noexcept { return th_; }
    bv::BvRewriter& bv_rewriter() noexcept { return bv_rewriter_; }
    strings::StringRewriter& string_rewriter() noexcept { return str_rewriter_; }

private:
    Term* rewrite_rec(Term* t, uint32_t depth);
    Term* rewrite_app_head(ApplicationTerm* app);
    Term* rewrite_const(ConstantTerm* ct);

    Term* rewrite_bool_app(ApplicationTerm* app);
    Term* rewrite_eq(Term* a, Term* b);
    Term* rewrite_distinct(std::span<Term* const> ps);
    Term* rewrite_ite(Term* c, Term* t, Term* e);
    Term* rewrite_arith_app(ApplicationTerm* app);
    Term* rewrite_arith_cmp(std::string_view op, Term* a, Term* b);
    Term* rewrite_arith_eq(Term* a, Term* b);
    Term* rewrite_bv_basic(ApplicationTerm* app);
    Term* rewrite_array_basic(ApplicationTerm* app);
    Term* rewrite_string_basic(ApplicationTerm* app);
    Term* rewrite_ff_app(ApplicationTerm* app);
    Term* rewrite_dt_app(ApplicationTerm* app);

    Term* mk_canonical_numeric(const Rational& r, Sort* sort) const;

    Theory& th_;
    RewriteLevel level_;
    bv::BvRewriter bv_rewriter_;
    strings::StringRewriter str_rewriter_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache_;
    uint32_t binder_depth_ = 0;
};

} // namespace helix::sygus
