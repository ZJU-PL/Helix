#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "proof/resolute_rules.hpp"

#include <span>
#include <string_view>
#include <utility>
#include <vector>

namespace helix {

// Lightweight frontend Resolute proof builder modeled on SMTInterpol's ProofTracker.java.
// When `enabled` is false, all methods immediately return nullptr with zero allocation.
class ProofTracker {
public:
    explicit ProofTracker(Theory& th, bool enabled) noexcept;

    bool enabled() const noexcept { return enabled_; }

    // Anchor a raw asserted formula (strips only outer annotations).
    Term* asserted(Term* raw_formula);

    // Structural Resolute builders.
    Term* axiom(ResoluteRule rule, std::span<Term* const> lits, std::string_view param = {});
    Term* resolve(Term* pivot, Term* p1, Term* p2);

    // Equational proof combinators.
    Term* reflexivity(Term* t);
    Term* symmetry(Term* a, Term* b, Term* eq_pf_ab);
    Term* transitivity(Term* a, Term* b, Term* c, Term* eq_pf_ab, Term* eq_pf_bc);
    Term* congruence(Term* orig, Term* simp,
                     std::span<Term* const> orig_args,
                     std::span<Term* const> simp_args,
                     std::span<Term* const> child_eq_pfs);
    // Congruence under a quantifier binder (`(quant orig simp body_eq_pf)`),
    // matching Java SMTInterpol's ProofTracker.quantCong / ProofConstants.FN_QUANT.
    Term* quant_cong(QuantifiedFormula* orig, QuantifiedFormula* simp, Term* body_eq_pf);

    // Derive `b` from proof of `a` and proof of `(= a b)` via `:= -1` + `:res`.
    Term* modus_ponens(Term* pf_a, Term* a, Term* b, Term* eq_pf_ab);

    // Single-step equality rewrite axiom `(= from to)`.
    Term* rewrite_rule(ResoluteRule rule, Term* from, Term* to, std::string_view param = {});

    // Proof-producing preprocessing passes returning `{rewritten_term, eq_proof}`
    // (where `eq_proof` certifies `(= input rewritten_term)`, or nullptr if unchanged / disabled).
    std::pair<Term*, Term*> expand_defs_with_proof(Term* t);
    std::pair<Term*, Term*> unlet_with_proof(Term* t);
    std::pair<Term*, Term*> strip_annotations_with_proof(Term* t);
    std::pair<Term*, Term*> lower_match_with_proof(Term* t);

private:
    Term* unwrap_top(Term* t) const noexcept;
    Term* mk_raw_not(Term* t);
    Term* mk_raw_eq(Term* a, Term* b);
    Term* mk_or_raw(std::span<Term* const> lits);
    void ensure_fns();

    Theory& th_;
    bool enabled_ = false;
    FunctionSymbol* assume_fn_ = nullptr;
    FunctionSymbol* axiom_fn_ = nullptr;
    FunctionSymbol* oracle_fn_ = nullptr;
    FunctionSymbol* res_fn_ = nullptr;
    FunctionSymbol* quant_fn_ = nullptr;
};

} // namespace helix
