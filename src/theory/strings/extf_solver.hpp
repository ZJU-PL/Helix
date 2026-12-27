#pragma once

#include "theory/strings/string_reductions.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/string_state.hpp"

#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::strings {

// Extended Function Solver for the theory of strings (cvc5 CAV'17).
//
// Combines two complementary phases in StringTheory::final_check():
//   1. Context-dependent simplification (`check_extf_eval(effort)`):
//      - effort == 0: substitute known EQC constants (String, Int, Bool, RegLan)
//        and EQC representatives into active extended functions & Boolean predicates,
//        rewrite via StringRewriter, detect immediate conflicts or propagate
//        simplified equalities/predicates, and infer same-rewrite congruences.
//      - effort == 1: substitute CoreSolver NormalForms, rewrite, and propagate
//        positive/negative containment decompositions & transitivity
//        (~contains(x ++ y, s) => ~contains(x, s) /\ ~contains(y, s),
//         contains(s, t) /\ ~contains(s, r) => ~contains(t, r),
//         prefixof/suffixof => contains, equal-length ~contains => x != y).
//   2. Stratified lazy reduction (`check_extf_reduction()`):
//      - Tier 1: prefixof, suffixof, positive/const-needle contains, is_digit,
//                from_code, str.<, str.<= (to_code is handled by CoreSolver::check_codes)
//      - Tier 2: at, substr, indexof, replace, then symbolic negative contains
//      - Tier 3: replace_all, replace_re, replace_re_all, to_int, from_int
//      Invokes StringReductions only for active, unsimplified, unreduced terms,
//      tracking reduced status in push/pop- and backtrack-safe StringState sets
//      and respecting :strings-exp and :strings-split-limit.
class ExtfSolver {
public:
    explicit ExtfSolver(StringState& state);

    // Incremental push/pop scoping for branch_guards_.
    void push();
    void pop();

    // Optional hook to plug SymbolicDerive::matches into the internal StringRewriter
    // (for ground str.replace_re / str.replace_re_all evaluation).
    void set_regex_matcher(RegexMatchFn fn);

    // Fast ground-constant-only folding for extended functions whose arguments are all
    // already known constants (runs at level 0 before BaseSolver emits x = "" split atoms).
    Clause* check_ground_const_fold();

    // Context-dependent evaluation & entailment inference.
    // effort == 0: EQC constants & representatives.
    // effort == 1: CoreSolver normal forms + containment entailments.
    Clause* check_extf_eval(int effort);

    // Stratified lazy reduction of active, unsimplified, unreduced extended functions.
    Clause* check_extf_reduction();

    StringRewriter& rewriter() noexcept { return rewriter_; }
    StringReductions& reductions() noexcept { return reductions_; }

private:
    struct OrigEntry {
        Term* orig = nullptr;
        bool is_bool = false;
        Literal active_lit;
        bool polarity = true;
        std::vector<Literal> init_exp;
    };

    struct CtnEntry {
        CCTerm* haystack_cc = nullptr;
        Term* needle = nullptr;
        std::vector<Literal> exp;
    };

    struct CtnBucket {
        std::vector<CtnEntry> pos;
        std::vector<CtnEntry> neg;
    };

    using ActivePredMap = std::unordered_map<Term*, ActivePred, TermPtrHash, TermPtrEq>;
    using OrigMap = std::unordered_map<Term*, OrigEntry, TermPtrHash, TermPtrEq>;
    using CtnMap = std::unordered_map<CCTerm*, CtnBucket>;

    void ensure_int_ops_declared();

    static void dedup_lits(std::vector<Literal>& lits);
    static void append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src);
    static bool is_const_term(const Term* t, const Theory& th);
    static bool same_const_value(const Term* a, const Term* b, const Theory& th);
    static bool contains_extf_op(const Term* t, uint32_t depth = 0);
    static bool contains_internal_skolem(const Term* t, uint32_t depth = 0);
    static bool is_guardable_recursive_subterm(const Term* t);

    // Context-dependent argument substitution with exact true Literal explanations.
    Term* substitute_arg(int effort, Term* arg, CCTerm* cc_arg,
                         std::vector<Literal>& exp, uint32_t depth = 0);
    Term* substitute_string_arg(int effort, Term* arg, CCTerm* cc_arg,
                                std::vector<Literal>& exp, uint32_t depth);
    Term* substitute_int_arg(int effort, Term* arg, CCTerm* cc_arg,
                             std::vector<Literal>& exp, uint32_t depth);
    Term* substitute_regex_arg(int effort, Term* arg,
                               std::vector<Literal>& exp, uint32_t depth);

    // Constant & LinAr helpers for non-Boolean extended functions.
    Term* explain_term_const(Term* t, CCTerm* ct, std::vector<Literal>& out_exp) const;
    bool explain_int_eq_const(Term* t, CCTerm* ct, BigInt& out_k,
                              std::vector<Literal>& out_exp) const;
    bool is_int_entailed_equal(Term* n, CCTerm* cc_n, const BigInt& k) const;
    Clause* check_int_const_conflict(Term* n, CCTerm* cc_n, const BigInt& k,
                                     std::vector<Literal>& exp);
    bool is_len_lt_entailed_linar(CCTerm* short_cc, CCTerm* long_cc,
                                  Term* short_t, Term* long_t) const;
    std::optional<bool> eval_int_lt_const_linar(Term* t, CCTerm* ct, const BigInt& k,
                                                std::vector<Literal>* out_reasons = nullptr) const;
    Clause* check_extf_const_inversion(ApplicationTerm* n, CCAppTerm* cc_app);

    // Evaluate a single active Boolean predicate or non-Boolean extended function.
    Clause* eval_predicate(int effort, const ActivePred& ap,
                           const ActivePredMap& pred_map,
                           OrigMap& orig_map, CtnMap& ctn_map);
    Clause* eval_term(int effort, CCAppTerm* cc_app,
                      OrigMap& orig_map);

    // Containment decomposition, transitivity, and length shortcuts.
    Clause* check_containment_entailments(Term* nr, bool polarity,
                                          CCTerm* orig_haystack_cc,
                                          const std::vector<Literal>& full_exp,
                                          const ActivePredMap& pred_map,
                                          CtnMap& ctn_map);
    Clause* record_and_propagate_ctn(CCTerm* haystack_cc, Term* needle, bool polarity,
                                     const std::vector<Literal>& exp,
                                     const ActivePredMap& pred_map,
                                     CtnMap& ctn_map);
    Clause* check_neg_pred_length_shortcuts(const ActivePred& ap);

    // Guarded branch tracking for internally generated Skolem-derived extf subterms
    // (prevents infinite unfolding of dead ITE branches in reduce_from_int / to_int /
    // replace_all / replace_re / replace_re_all). Stores only arena-owned Term* pointers
    // so it is 100% immune to push/pop atom reclamation.
    struct BranchGuard {
        Term* parent = nullptr;
        uint32_t stack_level = 0;
        std::vector<std::pair<Term*, bool>> conds; // (cond_term, required_truth_value)
    };

    std::optional<bool> eval_cond_term(Term* cond, uint32_t depth = 0) const;
    bool is_guarded_term_dead(Term* t) const;
    bool is_guarded_term_dead_rec(Term* t,
                                  std::unordered_set<Term*, TermPtrHash, TermPtrEq>& visiting) const;
    void collect_leaf_guards(Term* parent, Term* expr,
                             const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& new_extfs,
                             const std::vector<std::pair<Term*, bool>>& cond_path);
    void record_ite_branch_guards(Term* parent, Term* axiom,
                                  const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& new_extfs,
                                  std::vector<std::pair<Term*, bool>>& cond_path,
                                  uint32_t depth);

    // Reduction helpers.
    struct RedCandidate {
        ApplicationTerm* app = nullptr;
        std::optional<bool> polarity; // set for Boolean predicates
        Term* red_key = nullptr;      // key in StringState::reduced_global_
        int tier = 0;                 // lower tier reduces first
        uint32_t depth = 0;           // shallowest extf nesting depth reduces first within a tier
        bool is_recursive = false;
    };

    Term* try_collapse_leftmost_replace(Term* nr, std::vector<Literal>& out_exp) const;
    bool explain_not_contains_const(Term* haystack, Term* needle, std::vector<Literal>& out_exp) const;
    void prefer_guard_false(Term* guard, uint32_t depth = 0);
    static uint32_t extf_nesting_depth(const Term* t, uint32_t depth = 0);

    Clause* emit_reduction(const RedCandidate& cand);

    StringState& state_;
    StringRewriter rewriter_;
    StringReductions reductions_;
    std::unordered_map<Term*, std::vector<BranchGuard>, TermPtrHash, TermPtrEq> branch_guards_;
    std::vector<Term*> branch_guards_undo_;
    std::vector<size_t> branch_guards_marks_;
    // Pure mathematical rewrite cache for ground-constant-arg extf terms (avoids O(N^2)
    // re-evaluation of large 1MB str.replace / str.indexof chains across final_check calls).
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ground_rewrite_cache_;
};

} // namespace helix::strings
