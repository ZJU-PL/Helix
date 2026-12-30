#pragma once

#include "chc/engines/quic3/chc_quant_array.hpp"
#include "chc/chc_verifier.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::quant_detail {

inline constexpr uint32_t INF_LEVEL = UINT32_MAX;

using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;
using TermMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;

struct IndexPool {
    std::vector<Term*> all;
    TermSet seen_all;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> by_arr;
    std::vector<std::pair<Term*, Term*>> arr_aliases;

    void add_global(Term* idx) {
        if (!idx) return;
        if (seen_all.insert(idx).second) all.push_back(idx);
    }

    void add_for_arr(Term* arr, Term* idx) {
        if (!idx) return;
        if (seen_all.insert(idx).second) all.push_back(idx);
        if (arr) {
            auto& vec = by_arr[arr];
            if (std::find(vec.begin(), vec.end(), idx) == vec.end()) vec.push_back(idx);
        }
    }

    void add_alias(Term* a, Term* b) {
        if (a && b && a != b) arr_aliases.emplace_back(a, b);
    }

    // Propagate indices across array equalities/store-chains (`(= a1 a2)`, `(= a1 (store a2 ...))`).
    void propagate_aliases() {
        if (arr_aliases.empty()) return;
        bool changed = true;
        for (int pass = 0; pass < 8 && changed; ++pass) {
            changed = false;
            for (const auto& [a, b] : arr_aliases) {
                auto sync_dir = [&](Term* src, Term* dst) {
                    auto it = by_arr.find(src);
                    if (it == by_arr.end() || it->second.empty()) return;
                    auto src_copy = it->second;
                    auto& dst_vec = by_arr[dst];
                    for (Term* idx : src_copy) {
                        if (std::find(dst_vec.begin(), dst_vec.end(), idx) == dst_vec.end()) {
                            dst_vec.push_back(idx);
                            changed = true;
                        }
                    }
                };
                sync_dir(a, b);
                sync_dir(b, a);
            }
        }
    }
};

struct RangeGuard {
    // Represents a candidate universal guard over a quantified Int variable `q`,
    // built using a placeholder variable `q_var` (substituted per candidate).
    TermVariable* q_var = nullptr;
    Term* guard = nullptr; // Bool formula over canonical_params + q_var
    Term* base = nullptr;  // Optional base pointer term (nullptr if 0)
    Term* upper = nullptr; // Optional upper counter/bound term
    int64_t stride = 1;
};

struct PairedArrayRelation {
    TermVariable* arr1 = nullptr;
    TermVariable* arr2 = nullptr;
    bool is_reverse = false;
    Term* offset_or_sum = nullptr; // shift: idx2 = idx1 + offset_or_sum; reverse: idx2 = offset_or_sum - idx1
};

struct RelArrayMeta {
    std::vector<uint32_t> arr_params;
    std::vector<uint32_t> int_params;
    std::vector<TermVariable*> written_arrs;                      // Array params modified via `store` in a self-loop
    std::vector<TermVariable*> counters;                          // Loop counters changing in self-loops
    std::vector<std::pair<TermVariable*, int64_t>> counter_steps; // (counter, step) when |step| >= 2
    std::vector<TermVariable*> base_ptrs;                         // Base pointers used in `(+ base counter)`
    std::vector<Term*> bounds;                                    // Upper/lower bound terms (param, const, or (div param 2))
    std::vector<int64_t> strides;                                 // Strides from `(* s ctr)` or `ctr' = ctr + s`
    std::vector<RangeGuard> range_guards;                         // Candidate range guards for quantified generalization
    std::vector<PairedArrayRelation> paired_arrays;
    // Incoming inter-relation parameter mapping: from predecessor relation clause ->
    // map of (head_param -> body_param_expr), loop-exit bound pairs, and scalar exit conditions.
    struct IncomingMap {
        uint32_t clause_id = 0;
        uint32_t body_rel = 0;
        std::unordered_map<TermVariable*, Term*> head_to_body_arg;
        std::vector<std::pair<TermVariable*, Term*>> exit_bound_pairs; // (body_counter, body_bound_term)
        std::vector<Term*> exit_conds;                                 // Scalar exit conditions over body_rel params
    };
    std::vector<IncomingMap> incoming_maps;
};

// Term, index-pool, and clause simplification helpers.
bool is_clean_ground_val(const Term* t);
Term* unwrap_store_base(Term* arr);
void collect_index_pool(Term* root, IndexPool& pool);
void sync_clause_array_aliases(const HornClause& c, IndexPool& pool);
void collect_quant_select_idx_pats(Term* body,
                                   TermVariable* qv,
                                   std::vector<std::pair<Term*, Term*>>& out);
void collect_store_keys_from_val(Term* val, std::vector<Term*>& out_keys);
void collect_select_terms(Term* root, std::vector<ApplicationTerm*>& out);
void negate_lemma_to_cube(Theory& th, Term* lemma, std::vector<Term*>& out_lits);
Term* negate_cube_to_lemma(Theory& th, std::span<Term* const> cube_lits);
Term* subst_rel_params(Theory& th,
                       const std::vector<TermVariable*>& params,
                       std::span<Term* const> args,
                       Term* formula);
size_t bounded_ast_size(Term* root, size_t limit);
Term* simplify_clause_constraint(Theory& th, const HornClause& c);

// Relation/loop/store/range-guard pre-analysis.
void extract_guarded_eqs(Term* constraint,
                         std::unordered_map<TermVariable*, std::vector<Term*>>& out_defs);
Term* resolve_local_def(Theory& th,
                        Term* t,
                        const std::unordered_map<TermVariable*, std::vector<Term*>>& defs,
                        const std::unordered_set<TermVariable*>& stop_vars);
std::vector<RelArrayMeta> analyze_relations(Theory& th,
                                            const ChcProblem& prob,
                                            const std::vector<Term*>& simp_constraints);

// 1-var / 2-var quantifier instantiation & MBQI model refinement helpers.
void collect_affine_q_cands(Theory& th,
                            QuantifiedFormula* q,
                            TermVariable* qv,
                            TermVariable* other_qv,
                            const std::vector<Term*>& ground_indices,
                            size_t max_cands,
                            std::vector<Term*>& out_cands,
                            const IndexPool* pool = nullptr);
void instantiate_quant_into(Theory& th,
                            uint32_t max_inst_per_quant,
                            QuantifiedFormula* q,
                            const std::vector<Term*>& ground_indices,
                            std::vector<Term*>& out_insts,
                            TermSet& seen_inst,
                            const IndexPool* pool = nullptr);
bool is_inst_violated_in_model(Theory& th, ChcWorkerSolver& worker, Term* inst);
LBool refine_quant_sat_model(Theory& th,
                             const TimeoutHandler* timeout,
                             ChcWorkerSolver& worker,
                             const std::vector<QuantifiedFormula*>& active_quants,
                             const std::vector<Term*>& extra_ref_terms,
                             const std::vector<Term*>& worker_assumps,
                             TermSet& seen_inst);

} // namespace helix::chc::quant_detail
