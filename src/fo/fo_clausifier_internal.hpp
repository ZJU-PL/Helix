#pragma once

#include "fo/fo_clausifier.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <cstdint>
#include <span>
#include <unordered_map>
#include <vector>

namespace helix::fo::detail {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

inline bool is_theory_sort(const Sort* s) noexcept {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    return rs->is_numeric_sort() || rs->is_bitvec_sort() || rs->is_array_sort();
}

bool is_fo_sort_supported(const Sort* s, int depth = 0);
bool sort_mentions_theory(const Sort* s, int depth = 0);
bool is_inductive_adt_sort(const Sort* s) noexcept;
bool sort_mentions_inductive(const Sort* s, int depth = 0) noexcept;
bool term_size_le(const Term* root, uint32_t limit) noexcept;
bool is_large_top_distinct(const Term* t) noexcept;
bool is_compound_formula(const Term* t) noexcept;
bool is_strong_conjecture_assertion(Theory& th, const Term* t);
bool is_negated_conjecture_assertion(Theory& th, const Term* t);

class FoClausifier {
public:
    FoClausifier(Theory& th, FoTermArena& arena, FoClausifyResult& res,
                 TimeoutHandler* timeout, FoClausifyOptions opts, FoProofRecorder* proof)
        : th_(th), arena_(arena), res_(res), timeout_(timeout), opts_(opts), proof_(proof) {}

    bool run(std::span<Term* const> assertions);

private:
    static constexpr uint32_t kNoOrigin = 0xFFFFFFFFu;
    static constexpr size_t kMaxClausifyClauses = 24000;

    struct NumConstKey {
        FoSortId sort_id = 0;
        Rational val;
        bool operator==(const NumConstKey& o) const noexcept {
            return sort_id == o.sort_id && val == o.val;
        }
    };
    struct NumConstKeyHash {
        size_t operator()(const NumConstKey& k) const noexcept {
            return static_cast<size_t>(k.val.hash_code()) ^
                   (static_cast<size_t>(k.sort_id) * 0x9e3779b9u);
        }
    };

    struct GroundAtomKey {
        bool is_eq = false;
        FoTermId lhs = kNullTerm;
        FoTermId rhs = kNullTerm;
        bool operator==(const GroundAtomKey& o) const noexcept {
            return is_eq == o.is_eq && lhs == o.lhs && rhs == o.rhs;
        }
    };
    struct GroundAtomHash {
        size_t operator()(const GroundAtomKey& k) const noexcept {
            uint64_t h = (static_cast<uint64_t>(k.lhs) << 32) ^ static_cast<uint64_t>(k.rhs);
            if (k.is_eq) h ^= 0xAAAAAAAAAAAAAAAAULL;
            return static_cast<size_t>(h ^ (h >> 33));
        }
    };

    bool is_expired() const noexcept {
        return timeout_ && timeout_->is_termination_requested();
    }

    bool should_expand_bool_quant(const QuantifiedFormula* q) const noexcept;
    void mark_trivial_unsat();
    void sync_theory_ctx_sort(FoSortId id, Sort* rs);
    void sync_theory_ctx_sym(FoSymId id, FunctionSymbol* fn, Term* cterm);
    FoSortId get_bool_proxy_sort();
    void emit_bool_proxy_axioms();
    FoSortId get_or_add_sort(Sort* s, bool as_arg_sort = false);
    FoSymId get_or_add_sym(FunctionSymbol* fn, bool is_pred);
    FoSymId get_or_add_const_sym(Term* ct);
    std::vector<FoTermId> collect_dep_vars(
        const Term* root,
        const std::vector<FoTermId>& univ_vars,
        const std::unordered_map<TermVariable*, FoTermId>& env) const;
    FoSymId make_skolem(const std::vector<FoTermId>& dep_vars, FoSortId ret_sort);
    FoSymId make_aux_pred(const std::vector<FoTermId>& dep_vars);
    Term* miniscope(Term* f, bool pol, uint32_t depth);
    Term* desugar_matches(Term* root);
    bool check_eligible(const Term* root);
    bool normalize_order_atom(const ApplicationTerm* app, bool pol, Term*& out_term, bool& out_pol);
    static bool is_commutative_theory_op(const FunctionSymbol* fn) noexcept;
    FoTermId mk_comm_pair(FoSymId sid, FoTermId a, FoTermId b);
    Term* binarize_chainable(const ApplicationTerm* app);
    Term* binarize_implies(const ApplicationTerm* app);
    Term* binarize_eq_chain(const ApplicationTerm* app);
    Term* binarize_xor(const ApplicationTerm* app);
    bool translate_term(Term* t,
                        std::vector<FoTermId>& univ_vars,
                        uint16_t& next_var_idx,
                        std::unordered_map<TermVariable*, FoTermId>& env,
                        FoTermId& out);
    bool term_mentions_known_sym(const Term* root) const;
    bool emit_distinct_linear_int(std::span<const FoTermId> items,
                                  const std::vector<FoTermId>& dep_vars);
    bool clausify_large_top_distinct(const ApplicationTerm* app);
    void emit_clause(std::vector<FoLit> lits);
    bool extract_top_conjuncts(Term* t, bool pol, std::vector<Term*>& out);

    // Implemented in fo_clausifier_cnf.cpp
    bool clausify_top(Term* f, bool pol,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      uint32_t split_depth);
    bool introduce_tseitin(Term* f, bool pol,
                           std::vector<FoLit>& out_lits,
                           std::vector<FoTermId>& univ_vars,
                           uint16_t& next_var_idx,
                           std::unordered_map<TermVariable*, FoTermId>& env);
    bool clausify_guarded(const FoLit& guard, Term* f, bool pol,
                          std::vector<FoTermId>& univ_vars,
                          uint16_t& next_var_idx,
                          std::unordered_map<TermVariable*, FoTermId>& env,
                          uint32_t split_depth);
    bool collect_disj(Term* f, bool pol,
                      std::vector<FoLit>& lits,
                      std::vector<FoTermId>& univ_vars,
                      uint16_t& next_var_idx,
                      std::unordered_map<TermVariable*, FoTermId>& env,
                      bool& taut);

    // Implemented in fo_clausifier_preproc.cpp
    void emit_dt_axioms();
    FoTermId rewrite_consts(FoTermId t,
                            const std::unordered_map<FoTermId, FoTermId>& rep_map,
                            const std::unordered_map<FoTermId, std::vector<uint32_t>>& rep_orig,
                            std::vector<uint32_t>& out_orig);
    bool term_contains_sym(FoTermId t, FoSymId target) const noexcept;
    bool has_distinct_var_args(FoTermId atom, std::vector<FoTermId>& out_vars) const;
    bool vars_subset_of(FoTermId t, const std::vector<FoTermId>& allowed) const noexcept;
    FoTermId rewrite_func_def(FoTermId t,
                              FoSymId def_sym,
                              const std::vector<FoTermId>& def_vars,
                              FoTermId def_rhs,
                              bool& changed,
                              bool& hit_cap);
    void mark_term_syms_impure(FoTermId t, std::vector<uint8_t>& impure) const;
    static bool is_direct_tautology(const std::vector<FoLit>& lits) noexcept;
    void preprocess_clauses();

    Theory& th_;
    FoTermArena& arena_;
    FoClausifyResult& res_;
    TimeoutHandler* timeout_ = nullptr;
    FoClausifyOptions opts_;
    FoProofRecorder* proof_ = nullptr;
    std::unordered_map<const Sort*, FoSortId> sort_map_;
    std::unordered_map<const FunctionSymbol*, FoSymId> sym_map_;
    std::unordered_map<const Term*, FoSymId> const_sym_map_;
    std::unordered_map<NumConstKey, FoSymId, NumConstKeyHash> num_const_map_;
    std::vector<Sort*> seen_dt_sorts_;
    bool has_theory_ = false;
    bool has_inductive_sort_ = false;
    bool has_bool_proxy_ = false;
    bool clause_limit_hit_ = false;
    bool sat_incomplete_ = false;
    uint32_t bool_expand_budget_ = 32;
    FoSortId bool_proxy_sort_ = 0;
    FoSymId bool_true_sym_ = 0;
    FoSymId bool_false_sym_ = 0;
    uint32_t current_origin_ = kNoOrigin;
    uint64_t sk_ctr_ = 0;
    uint64_t def_ctr_ = 0;
    uint64_t const_ctr_ = 0;
};

} // namespace helix::fo::detail
