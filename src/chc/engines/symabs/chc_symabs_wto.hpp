#pragma once

#include "chc/analysis/chc_karr.hpp"
#include "chc/chc_clause.hpp"
#include "logic/rational.hpp"

#include <cstdint>
#include <vector>

namespace helix::chc {

// =========================================================================
// Bourdoncle Weak Topological Ordering (WTO) over CHC Predicate Hypergraph
// =========================================================================

struct WtoElement {
    bool is_component = false;
    uint32_t head = 0;               // Relation ID (single vertex or component widening head)
    std::vector<WtoElement> body;    // Nested elements inside a component (excluding `head`)
};

struct SymAbsWto {
    std::vector<WtoElement> elements;
    std::vector<bool> is_wto_head;                  // True iff rel_id is a WTO component head
    std::vector<bool> has_self_loop;                // True iff some clause has rel_id in both body & head
    std::vector<int> scc_id;                        // Tarjan SCC index per rel_id (-1 if inactive)
    std::vector<std::vector<uint32_t>> incoming;    // Non-query clauses with head == rel_id
    std::vector<std::vector<uint32_t>> outgoing;    // Clauses where rel_id appears in body
    std::vector<uint32_t> fact_clauses;             // Clauses with empty body and non-empty head
    std::vector<uint32_t> query_clauses;            // Clauses with head == nullopt

    static SymAbsWto build(const ChcProblem& prob);
};

// =========================================================================
// Threshold Mining (Clauses, Query Safety Guards & Karr Invariants)
// =========================================================================

struct SymAbsThresholds {
    // [rel_id][param_idx] -> sorted unique finite Rational thresholds for unary bounds (+x and -x)
    std::vector<std::vector<std::vector<Rational>>> unary;
    // [rel_id] -> sorted unique finite Rational thresholds for relational/template bounds
    std::vector<std::vector<Rational>> relational;
    // Problem-wide fallback thresholds
    std::vector<Rational> global;

    static SymAbsThresholds mine(const ChcProblem& prob,
                                 const std::vector<RelAffineInvariant>* karr_invs = nullptr,
                                 uint32_t max_per_slot = 64);

    // Return the smallest threshold >= val in `primary` (falling back to `secondary` if needed),
    // or std::nullopt if no finite threshold is >= val.
    static std::optional<Rational> next_threshold_geq(const std::vector<Rational>& primary,
                                                      const std::vector<Rational>& secondary,
                                                      const Rational& val);

    // Inject a runtime landmark (e.g., from Halbwachs-Henry narrowing restart).
    // Returns true if `val` was newly inserted.
    bool add_landmark(uint32_t rel_id,
                      uint32_t param_idx,
                      const Rational& val,
                      uint32_t max_per_slot = 64);
};

// =========================================================================
// Variable Packing (Co-occurrence Clustering) & Dynamic Template Mining
// =========================================================================

struct ExtraTemplateSpec {
    // Encodes sum_k coeffs[k] * canonical_params[var_idxs[k]] <= bound
    std::vector<uint32_t> var_idxs;
    std::vector<Rational> coeffs;
    bool is_int_only = true;
};

struct RelVarPacking {
    std::vector<uint32_t> num_params;               // Param indices of Int/Real sort
    std::vector<uint32_t> bool_params;              // Param indices of Bool sort
    std::vector<std::vector<uint32_t>> clusters;    // Partition of num_params, each size <= max_oct_cluster
    std::vector<ExtraTemplateSpec> extra_templates; // Mined non-octagonal / Karr linear templates
};

struct SymAbsPacking {
    std::vector<RelVarPacking> rels;

    static SymAbsPacking build(const ChcProblem& prob,
                               uint32_t max_oct_cluster = 8,
                               uint32_t max_extra_templates = 16,
                               const std::vector<RelAffineInvariant>* karr_invs = nullptr);

    // Mine additional linear templates from a violated query or concrete terms over a relation.
    static void add_extra_templates_from_term(const ChcProblem& prob,
                                              uint32_t rel_id,
                                              Term* expr,
                                              const std::unordered_map<TermVariable*, uint32_t>& var_to_param,
                                              std::vector<ExtraTemplateSpec>& out,
                                              uint32_t max_extra_templates);
};

} // namespace helix::chc
