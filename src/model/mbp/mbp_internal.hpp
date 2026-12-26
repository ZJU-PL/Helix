#pragma once

#include "model/mbp/mbp.hpp"

#include <cstdint>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::mbp::detail {

using TermMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;
using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;

Term* strip_ann(Term* t);
bool is_bool_op(const Term* t, std::string_view op) noexcept;
bool extract_rational(const Term* raw, Rational& out);
bool eval_bool(Theory& th, const EvalFn& eval_fn, Term* f);
Rational eval_rat(const EvalFn& eval_fn, Term* t);
Term* mk_and_list(Theory& th, const std::vector<Term*>& lits);
Term* mk_or_list(Theory& th, const std::vector<Term*>& lits);
Term* subst_ground_terms(Theory& th, Term* root, const TermMap& map);
bool contains_any(Term* root, const TermSet& targets);

bool is_bare_bool_sym(Theory& th, Term* t);
Term* mk_bv_un(Theory& th, std::string_view op, Term* a);
Term* mk_bv_bin(Theory& th, std::string_view op, Term* a, Term* b);
Term* mk_bv_extract(Theory& th, Term* a, uint32_t hi, uint32_t lo);
Term* mk_bv_concat(Theory& th, Term* hi, Term* lo);

bool is_concrete_value_term(Theory& th, const Term* raw);
Term* lookup_array_model(Theory& th, Term* arr, Term* idx, bool& found_exact);
void decompose_array_model(Term* arr,
                           std::vector<std::pair<Term*, Term*>>& entries,
                           Term*& base);
bool values_equal(Theory& th, Term* raw_a, Term* raw_b);

// Hybrid structural + callback model evaluator supporting fresh intermediate variables.
class MbpEval {
public:
    MbpEval(Theory& th, const EvalFn& base_eval, const TermMap* initial_fresh = nullptr)
        : th_(th), base_eval_(base_eval) {
        if (initial_fresh) {
            for (const auto& [k, v] : *initial_fresh) {
                set_fresh(k, v);
            }
        }
    }

    void set_fresh(Term* var, Term* val) {
        fresh_vals_[var] = val;
        fresh_set_.insert(var);
    }

    const TermMap& fresh_vals() const noexcept { return fresh_vals_; }
    bool has_fresh() const noexcept { return !fresh_set_.empty(); }

    EvalFn as_fn() const {
        return [this](Term* t) -> Term* { return eval(t); };
    }

    bool eval_bool(Term* f) const { return eval(f) == th_.true_term(); }

    Term* eval(Term* raw) const;

private:
    Theory& th_;
    EvalFn base_eval_;
    TermMap fresh_vals_;
    TermSet fresh_set_;
};

// Cube simplification, extraction, normalization, and exact equality substitution.
Term* simplify_mbp_term(Theory& th, Term* root);
void dedup_and_clean_lits(Theory& th, std::vector<Term*>& lits);
void collect_cube_rec_impl(Theory& th,
                           const EvalFn& eval_fn,
                           Term* raw,
                           bool polarity,
                           TermSet& seen,
                           std::vector<Term*>& out);
void normalize_cube_for_elim(Theory& th,
                             const MbpEval& meval,
                             std::vector<Term*>& lits,
                             const TermSet& elim_set);
bool parse_eq_lit(Term* lit, bool& is_neg, Term*& lhs, Term*& rhs);
uint32_t count_occurrences(Term* root, Term* target);
bool contains_term(Term* root, Term* target);
void apply_exact_eq_substitutions(Theory& th,
                                  std::vector<Term*>& lits,
                                  TermSet& elim_set);

// Staged multi-theory elimination pipeline (defined in mbp.cpp).
void eliminate_all_vars(Theory& th,
                        MbpEval& meval,
                        std::vector<Term*>& cur,
                        std::vector<Term*> elim_vars);

// Arithmetic helper (defined in mbp_arith.cpp).
bool var_is_linear_in_cube(Term* v,
                           const std::vector<Term*>& lits,
                           const EvalFn& eval_fn,
                           bool is_int);

// Datatype helpers (defined in mbp_dt.cpp).
bool decompose_dt_eqs(Theory& th,
                      const MbpEval& meval,
                      std::vector<Term*>& lits,
                      const TermSet& elim_set);
std::vector<Term*> enumerate_dt_ground_values(Theory& th, Sort* raw_ds, size_t budget);

// Array helpers (defined in mbp_array.cpp).
Term* peel_store_chain(Term* t, std::vector<std::pair<Term*, Term*>>& writes);
void normalize_array_row(Theory& th,
                         const MbpEval& meval,
                         std::vector<Term*>& lits,
                         const TermSet& elim_set,
                         bool normalize_all_stores = false);
void normalize_kept_array_stores(Theory& th,
                                 const MbpEval& meval,
                                 std::vector<Term*>& lits,
                                 const TermSet& elim_set);

} // namespace helix::mbp::detail
