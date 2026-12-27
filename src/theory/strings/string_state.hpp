#pragma once

#include "convert/clausifier.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::strings {

// Configuration parameters mirroring OptionMap string options.
struct StringConfig {
    bool strings_exp = true;
    bool strings_parikh = true;
    bool strings_periodic = true;
    bool strings_len_abs = true;
    int64_t split_limit = 5000;
    bool strings_fmf = false;
    bool strings_sat_bmc = false;
};

// Active Boolean string predicate asserted on the current DPLL trail
// (str.in_re, str.contains, str.prefixof, str.suffixof, str.<, str.<=, str.is_digit).
struct ActivePred {
    Literal lit;                     // Exact trail literal (true in current DPLLEngine assignment)
    bool polarity = true;            // true: predicate holds; false: predicate is negated
    CCAppTerm* cc_app = nullptr;     // CCAppTerm for the predicate application
    ApplicationTerm* term = nullptr; // SMT-LIB ApplicationTerm*
};

// Active regular expression membership asserted on the current DPLL trail
// (str.in_re str_term re_term) or its negation.
struct ActiveMembership {
    Literal lit;                     // Exact trail literal (true in current DPLLEngine assignment)
    bool polarity = true;            // true: str_term in re_term; false: ~(str_term in re_term)
    CCTerm* str_term = nullptr;      // CCTerm* of the String argument
    Term* re_term = nullptr;         // SMT-LIB RegLan Term* of the regex argument
    CCAppTerm* cc_app = nullptr;     // CCAppTerm* of (str.in_re x R)
    ApplicationTerm* term = nullptr; // SMT-LIB ApplicationTerm* of (str.in_re x R)
};

// Tightest provable length bounds [lb, ub] for a String term from LinArSolve + CClosure.
// Every literal in lb_reasons / ub_reasons is currently TRUE in DPLLEngine:
//   - lb_reasons proves (str.len queried_term) >= lb  (empty when lb == 0 implicitly)
//   - ub_reasons proves (str.len queried_term) <= ub
struct LenBounds {
    bool has_lb = false;
    bool has_ub = false;
    BigInt lb = BigInt(0);
    BigInt ub = BigInt(0);
    std::vector<Literal> lb_reasons;
    std::vector<Literal> ub_reasons;
    CCTerm* len_term = nullptr; // Representative (str.len len_arg) CCTerm in EQC (if any)
    CCTerm* len_arg = nullptr;  // Member of EQC inside len_term (if any)
};

// Per-equivalence-class metadata rebuilt at the beginning of each final_check()
// (during BaseSolver::check_init / StringState::rebuild_eqc_info).
struct EqcInfo {
    CCTerm* rep = nullptr;
    CCTerm* const_term = nullptr;           // Explicit ConstantTerm string member in EQC (if any)
    CCTerm* length_term = nullptr;          // A (str.len m) CCTerm with m->rep() == rep
    CCTerm* length_arg = nullptr;           // Member m inside length_term
    CCTerm* code_term = nullptr;            // A (str.to_code m) CCTerm with m->rep() == rep
    CCTerm* code_arg = nullptr;             // Member m inside code_term
    std::vector<CCAppTerm*> concat_terms;   // str.++ CCAppTerms belonging to this EQC
    std::vector<ActiveMembership> memberships; // Active str.in_re constraints on members of this EQC

    // Best constant entailed equal to this EQC (from explicit const_term or BaseSolver concat folding)
    Term* inferred_const = nullptr;          // ConstantTerm* of sort String (nullptr if unknown)
    CCTerm* inferred_const_base = nullptr;   // Member of this EQC entailed equal to inferred_const
    std::vector<Literal> inferred_const_exp; // True literals explaining inferred_const_base == inferred_const
};

// Normal form of a String equivalence class (cvc5 CAV'14).
// Represents: exp => base == str.++(components[0], ..., components[k-1]),
// where every component is non-empty and is either a String ConstantTerm*
// or a representative's flat_term().
struct NormalForm {
    CCTerm* base = nullptr;
    std::vector<Term*> components;
    bool is_rev = false;
    std::vector<Literal> exp;
    // Per-literal dependency indices (forward_idx, backward_idx) for minimal explanations.
    std::unordered_map<Literal, std::pair<uint32_t, uint32_t>, LiteralHash> exp_dep;

    void init(CCTerm* base_term, Term* empty_str);
    void reverse();
    void split_constant(size_t index, Term* c1, Term* c2);
    void add_exp(Literal lit, uint32_t fwd_idx, uint32_t bwd_idx);
    void add_exp_all(const std::vector<Literal>& lits, uint32_t fwd_idx, uint32_t bwd_idx);
    // Appends relevant true explanation literals up to `index` (-1 appends all).
    void get_explanation(int index, std::vector<Literal>& out) const;
    bool is_empty() const noexcept { return components.empty(); }
};

// Hard / looping word equation recorded by CoreSolver for ParikhRefuter.
struct WordEquation {
    std::vector<Term*> lhs;
    std::vector<Term*> rhs;
    std::vector<Literal> exp;
    uint32_t split_count = 0;
    bool is_looping = false;
};

// Shared, push/pop- and backtrack-scoped solver state for the String theory.
// Bridges DPLLEngine, CClosure, LinArSolve, and Clausifier, and provides the
// common contract used by BaseSolver, CoreSolver, ExtfSolver, PeriodicRewriter,
// RegExpSolver, RegexLengthAbs, ParikhRefuter, and StringModelBuilder.
class StringState {
public:
    StringState(DPLLEngine& engine, CClosure& cc, LinArSolve& linar, Clausifier& clausifier);

    // ---- Core Helix engine accessors ----
    DPLLEngine& engine() noexcept { return engine_; }
    const DPLLEngine& engine() const noexcept { return engine_; }
    Theory& th() noexcept { return th_; }
    const Theory& th() const noexcept { return th_; }
    CClosure& cc() noexcept { return cc_; }
    const CClosure& cc() const noexcept { return cc_; }
    LinArSolve& linar() noexcept { return linar_; }
    const LinArSolve& linar() const noexcept { return linar_; }
    Clausifier& clausifier() noexcept { return clausifier_; }
    const Clausifier& clausifier() const noexcept { return clausifier_; }

    const StringConfig& config() const noexcept { return config_; }
    StringConfig& config() noexcept { return config_; }
    void set_config(const StringConfig& cfg) noexcept { config_ = cfg; }

    // ---- Incremental lifecycle hooks (driven by StringTheory) ----
    void push();
    void pop();
    void backtrack_all();
    void on_set_literal(Literal lit);
    void on_backtrack_literal(Literal lit);
    void reset_check_state();
    void reset_check_sat_counters();

    // ---- Term & predicate registration (driven by Clausifier via StringTheory) ----
    void register_term(Term* t, CCTerm* cc_term);
    void register_predicate(Literal pos_lit, CCAppTerm* cc_app, ApplicationTerm* term);

    const std::vector<CCTerm*>& string_terms() const noexcept { return string_terms_; }
    const std::vector<CCTerm*>& const_string_terms() const noexcept { return const_string_terms_; }
    const std::vector<CCTerm*>& reglan_terms() const noexcept { return reglan_terms_; }
    const std::vector<CCAppTerm*>& concat_terms() const noexcept { return concat_terms_; }
    const std::vector<CCAppTerm*>& len_terms() const noexcept { return len_terms_; }
    const std::vector<CCAppTerm*>& code_terms() const noexcept { return code_terms_; }
    const std::vector<CCAppTerm*>& extf_terms() const noexcept { return extf_terms_; }
    const std::vector<ActivePred>& active_preds() const noexcept { return active_preds_; }
    const std::vector<ActiveMembership>& active_memberships() const noexcept { return active_memberships_; }

    // Pending length-axiom introduction queue (flushed safely by BaseSolver::check_init)
    std::vector<CCTerm*>& pending_len_intro() noexcept { return pending_len_intro_; }
    bool is_len_intro_done(Term* t) const;
    void mark_len_intro_done(Term* t);

    // ---- Per-check EQC & NormalForm tables ----
    // Rebuilds string_eqcs_ and eqc_info_ from CClosure + registered terms + active memberships.
    void rebuild_eqc_info();

    const std::vector<CCTerm*>& string_eqcs() const noexcept { return string_eqcs_; }
    EqcInfo* get_eqc_info(CCTerm* term_or_rep);
    const EqcInfo* get_eqc_info(CCTerm* term_or_rep) const;

    CCTerm* rep_of(CCTerm* t) const noexcept { return t ? t->rep() : nullptr; }
    CCTerm* rep_of(Term* t) const;

    // Constant EQC queries (accounts for both explicit constants and BaseSolver inferred constants)
    Term* get_const_eqc(CCTerm* t) const;
    Term* explain_const_eqc(CCTerm* t, std::vector<Literal>& out_exp) const;
    bool is_equal_empty(CCTerm* t) const;
    bool explain_empty(CCTerm* t, std::vector<Literal>& out_exp) const;

    // NormalForm registry (populated by CoreSolver, queried by ExtfSolver, RegExpSolver, ModelBuilder)
    void set_normal_form(CCTerm* rep, NormalForm nf);
    bool has_normal_form(CCTerm* term_or_rep) const;
    const NormalForm* get_normal_form(CCTerm* term_or_rep) const;
    NormalForm* get_normal_form_mut(CCTerm* term_or_rep);
    // Returns concat(nf.components) (or "" if empty), appending explain_eq(t, nf.base) + nf.exp.
    Term* get_normal_string(CCTerm* t, std::vector<Literal>& out_exp);

    // ---- CClosure equality / disequality / explanation helpers ----
    bool are_equal(CCTerm* a, CCTerm* b) const noexcept;
    bool are_equal(Term* a, Term* b) const;
    bool are_disequal(CCTerm* a, CCTerm* b) const;
    bool are_disequal(Term* a, Term* b) const;
    void explain_eq(CCTerm* a, CCTerm* b, std::vector<Literal>& out) const;
    bool explain_eq(Term* a, Term* b, std::vector<Literal>& out) const;
    bool explain_diseq(CCTerm* a, CCTerm* b, std::vector<Literal>& out) const;
    bool explain_diseq(Term* a, Term* b, std::vector<Literal>& out) const;
    std::vector<CClosure::DiseqEntry> active_string_diseqs() const;

    // ---- LinArSolve length & integer queries ----
    LenBounds get_len_bounds(CCTerm* str_term) const;
    bool get_int_model_value(Term* int_term, BigInt& out) const;
    bool get_len_model_value(CCTerm* str_term, BigInt& out) const;
    // Returns true if len(a) == len(b) is provably entailed in the current state
    // (appending exact true explanation literals to out_exp when non-null).
    bool are_len_equal(CCTerm* a, CCTerm* b, std::vector<Literal>* out_exp = nullptr) const;
    // Returns true if len(a) != len(b) is provably entailed in the current state.
    bool are_len_disequal(CCTerm* a, CCTerm* b, std::vector<Literal>* out_exp = nullptr) const;
    CCTerm* get_len_term(CCTerm* str_term) const;

    // ---- Conflict & Lemma Emission ----
    // Creates a theory conflict Clause* from literals that are ALL currently TRUE in DPLLEngine.
    // Records it as pending_conflict_ and returns it.
    Clause* emit_conflict(const std::vector<Literal>& true_reasons);

    // Emits theory lemma `(/\ exp) => concl` via Clausifier (deduplicated & push/pop-scoped).
    // When `is_split` is true, enforces config_.split_limit (marking incomplete if exceeded).
    // Returns true and sets sent_lemma_ iff observable DPLL progress occurred
    // (new atoms, trail propagation, or conflict).
    bool emit_lemma(const std::vector<Literal>& exp, Term* concl, bool is_split = false);

    // Convenience for unconditional theory axioms / splitting tautologies (`exp` empty).
    bool emit_global_lemma(Term* formula, bool is_split = false) {
        return emit_lemma({}, formula, is_split);
    }

    // Suggest a newly created (or existing) Boolean term for immediate DPLL branching
    // via StringTheory::get_suggestion(). Stores arena-owned Term* so pop()/backtrack_all()
    // cannot dangle on reclaimed DPLLAtom*.
    void suggest_decision_term(Term* bool_term);
    Literal pop_suggestion();

    bool has_conflict() const noexcept {
        return pending_conflict_ != nullptr || engine_.has_conflict() || engine_.is_unsat();
    }
    Clause* pending_conflict() const noexcept { return pending_conflict_; }
    Clause* take_conflict() noexcept {
        Clause* c = pending_conflict_;
        pending_conflict_ = nullptr;
        return c;
    }
    bool sent_lemma() const noexcept { return sent_lemma_; }
    bool is_incomplete() const noexcept { return incomplete_; }
    void set_incomplete() noexcept { incomplete_ = true; }
    int64_t splits_used() const noexcept { return splits_used_; }

    // ---- Skolem Cache & Derivation Ancestor Tracking (push/pop scoped) ----
    // Deterministic cached Skolem keyed by (tag, key_args, sort).
    Term* get_or_create_skolem(std::string_view tag,
                               std::span<Term* const> key_args,
                               Sort* sort);
    // Uncached fresh Skolem constant of `sort`.
    Term* make_fresh_skolem(std::string_view prefix, Sort* sort);

    // Loop detection for word-equation splitting: records sk derived from parent_rep.
    void register_skolem_parent(Term* sk, CCTerm* parent_rep);
    bool is_skolem_ancestor(CCTerm* anc, CCTerm* desc) const;
    uint32_t skolem_depth(CCTerm* t) const;

    // Reduction key helper (polarity-aware for str.in_re, str.contains, and
    // const-pattern str.prefixof / str.suffixof; term itself for all other predicates).
    Term* pred_red_key(const ActivePred& ap);
    Term* mem_red_key(const ActiveMembership& m);

    // ---- Reduction / Simplification Tracking ----
    // Global (push/pop scoped): survives DPLL backtracking; use for unconditional reduction axioms.
    bool is_reduced_global(Term* t) const;
    void mark_reduced_global(Term* t);

    // SAT-branch (trail scoped): undone on backtrack_literal / backtrack_all / pop.
    bool is_reduced_sat(Term* t) const;
    void mark_reduced_sat(Term* t);

    // Per-final_check (cleared in reset_check_state): avoids redundant work in one check pass.
    bool is_simplified_this_check(Term* t) const;
    void mark_simplified_this_check(Term* t);

    // ---- Hard Word Equations (CoreSolver -> ParikhRefuter) ----
    void record_hard_equation(WordEquation eq);
    const std::vector<WordEquation>& hard_equations() const noexcept { return hard_equations_; }

    // ---- SMT-LIB Term Construction Helpers ----
    Sort* string_sort() const;
    Sort* reglan_sort() const;
    Sort* int_sort() const;

    Term* mk_empty_string();
    Term* mk_string_const_utf8(std::string_view utf8);
    Term* mk_int(int64_t v);
    Term* mk_int(const BigInt& v);
    Term* mk_len(Term* s);
    Term* mk_concat(std::span<Term* const> parts);
    Term* mk_concat(Term* a, Term* b);
    Term* mk_to_code(Term* s);
    Term* mk_in_re(Term* s, Term* r);
    Term* mk_contains(Term* s, Term* t);
    Term* mk_prefixof(Term* p, Term* s);
    Term* mk_suffixof(Term* p, Term* s);
    Term* mk_int_add(std::span<Term* const> args);
    Term* mk_int_add(Term* a, Term* b);
    Term* mk_int_sub(Term* a, Term* b);
    Term* mk_int_mul(Term* a, Term* b);
    Term* mk_int_le(Term* a, Term* b);
    Term* mk_int_lt(Term* a, Term* b);
    Term* mk_int_ge(Term* a, Term* b);
    Term* mk_int_gt(Term* a, Term* b);

    // Fast predicates on Term* / FunctionSymbol*
    static bool is_string_const(const Term* t) noexcept;
    static bool is_empty_string_const(const Term* t) noexcept;
    static size_t utf8_codepoint_len(std::string_view utf8) noexcept;
    static bool is_string_predicate_name(std::string_view fn_name) noexcept;
    static bool is_string_extf_name(std::string_view fn_name) noexcept;
    static bool is_string_or_regex_op_name(std::string_view fn_name) noexcept;

private:
    struct SkolemKey {
        std::string tag;
        std::vector<Term*> args;
        Sort* sort = nullptr;
        bool operator==(const SkolemKey& o) const noexcept {
            return sort == o.sort && tag == o.tag && args == o.args;
        }
    };
    struct SkolemKeyHash {
        size_t operator()(const SkolemKey& k) const noexcept {
            size_t h = std::hash<std::string>{}(k.tag);
            h ^= std::hash<const void*>{}(k.sort) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            for (Term* a : k.args) {
                h ^= static_cast<size_t>(a ? a->hash_code() : 0u) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };

    struct LemmaKey {
        Term* concl = nullptr;
        std::vector<uintptr_t> sorted_exp;
        bool operator==(const LemmaKey& o) const noexcept {
            return concl == o.concl && sorted_exp == o.sorted_exp;
        }
    };
    struct LemmaKeyHash {
        size_t operator()(const LemmaKey& k) const noexcept {
            size_t h = static_cast<size_t>(k.concl ? k.concl->hash_code() : 0u);
            for (uintptr_t r : k.sorted_exp) {
                h ^= static_cast<size_t>(r) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };

    struct RegisteredPred {
        Literal pos_lit;
        CCAppTerm* cc_app = nullptr;
        ApplicationTerm* term = nullptr;
        bool is_in_re = false;
    };

    void emit_guarded_concl(const std::vector<Literal>& neg_exp, Term* concl);
    FunctionSymbol* get_or_declare_int_op(std::string_view name, size_t arity, Sort* ret_sort);

    DPLLEngine& engine_;
    Theory& th_;
    CClosure& cc_;
    LinArSolve& linar_;
    Clausifier& clausifier_;
    StringConfig config_;

    // Push/pop-scoped registered terms
    std::vector<CCTerm*> string_terms_;
    std::vector<CCTerm*> const_string_terms_;
    std::vector<CCTerm*> reglan_terms_;
    std::vector<CCAppTerm*> concat_terms_;
    std::vector<CCAppTerm*> len_terms_;
    std::vector<CCAppTerm*> code_terms_;
    std::vector<CCAppTerm*> extf_terms_;
    std::unordered_set<uint32_t> registered_cc_ids_;
    std::vector<uint32_t> registered_cc_order_;

    std::vector<CCTerm*> pending_len_intro_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> len_intro_seen_;
    std::vector<Term*> len_intro_order_;

    // Registered Boolean predicates (push/pop scoped)
    std::unordered_map<DPLLAtom*, RegisteredPred> atom_to_pred_;
    std::vector<DPLLAtom*> atom_to_pred_order_;

    // Active trail predicates & memberships (SAT-trail scoped)
    std::vector<ActivePred> active_preds_;
    std::vector<size_t> lit_pred_marks_;
    std::vector<ActiveMembership> active_memberships_;
    std::vector<size_t> lit_mem_marks_;

    // SAT-branch reduction tracking (SAT-trail scoped)
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> reduced_sat_;
    std::vector<Term*> reduced_sat_order_;
    std::vector<size_t> lit_reduced_sat_marks_;

    // Global reduction tracking (push/pop scoped)
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> reduced_global_;
    std::vector<Term*> reduced_global_order_;

    // Lemma dedup & Skolem caches (push/pop scoped)
    std::unordered_set<LemmaKey, LemmaKeyHash> lemma_seen_;
    std::vector<LemmaKey> lemma_seen_order_;

    std::unordered_map<SkolemKey, Term*, SkolemKeyHash> skolem_cache_;
    std::vector<SkolemKey> skolem_cache_order_;
    uint64_t skolem_counter_ = 0;

    // Skolem ancestor graph (push/pop scoped): skolem_term -> parent_term
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> skolem_parent_;
    std::vector<Term*> skolem_parent_order_;

    // Push/pop marks
    std::vector<size_t> string_term_marks_;
    std::vector<size_t> const_string_term_marks_;
    std::vector<size_t> reglan_term_marks_;
    std::vector<size_t> concat_term_marks_;
    std::vector<size_t> len_term_marks_;
    std::vector<size_t> code_term_marks_;
    std::vector<size_t> extf_term_marks_;
    std::vector<size_t> reg_cc_marks_;
    std::vector<size_t> len_intro_marks_;
    std::vector<size_t> pred_reg_marks_;
    std::vector<size_t> reduced_global_marks_;
    std::vector<size_t> lemma_seen_marks_;
    std::vector<size_t> skolem_cache_marks_;
    std::vector<size_t> skolem_parent_marks_;

    // Per-final_check transient tables
    std::vector<CCTerm*> string_eqcs_;
    std::unordered_map<CCTerm*, EqcInfo> eqc_info_;
    std::unordered_map<CCTerm*, NormalForm> normal_forms_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> simplified_this_check_;
    std::vector<WordEquation> hard_equations_;
    std::vector<Term*> suggested_terms_;

    Clause* pending_conflict_ = nullptr;
    bool sent_lemma_ = false;
    bool incomplete_ = false;
    int64_t splits_used_ = 0;
};

} // namespace helix::strings
