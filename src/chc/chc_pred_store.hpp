#pragma once

#include "chc/chc_clause.hpp"
#include "logic/rational.hpp"

#include <cstdint>
#include <optional>
#include <span>
#include <unordered_set>
#include <vector>

namespace helix::chc {

// Per-relation predicate store with normalization, splitting, and deduplication.
class PredStore {
public:
    explicit PredStore(const ChcProblem& prob);

    uint32_t num_rels() const noexcept { return static_cast<uint32_t>(preds_.size()); }
    const std::vector<Term*>& preds(uint32_t rel_id) const { return preds_[rel_id]; }
    size_t num_preds(uint32_t rel_id) const noexcept { return preds_[rel_id].size(); }
    size_t total_preds() const noexcept;

    // Normalize and add a single predicate over prob.rels[rel_id].canonical_params.
    // Returns true if newly inserted.
    bool add_predicate(uint32_t rel_id, Term* pred);

    // Split an interpolant formula into top-level conjuncts (preserving disjunctive clauses),
    // normalize each, and add to `rel_id`. Returns count of newly added predicates.
    uint32_t add_interpolant(uint32_t rel_id, Term* itp);

    // Instantiate predicate `pred_idx` of `rel_id` at `args`.
    Term* instantiate_pred(uint32_t rel_id, uint32_t pred_idx, std::span<Term* const> args) const;

    // Build conjunction of `pred_ids` over `canonical_params` of `rel_id`.
    Term* state_formula(uint32_t rel_id, std::span<const uint32_t> pred_ids) const;

    // Instantiate conjunction of `pred_ids` at `args`.
    Term* instantiate_state(uint32_t rel_id, std::span<const uint32_t> pred_ids,
                            std::span<Term* const> args) const;

    // Canonicalize a Bool predicate term (simplifying negations, strict Int inequalities, etc.).
    Term* normalize_pred(Term* p) const;

private:
    const ChcProblem& prob_;
    Theory& th_;
    std::vector<std::vector<Term*>> preds_;
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> pred_sets_;
    std::vector<std::unordered_set<TermVariable*>> rel_param_sets_;
};

// Numerical interval domain abstract interpreter for initial bound/predicate mining.
class IntervalPropagator {
public:
    struct Interval {
        bool is_bottom = true;
        std::optional<Rational> lo; // std::nullopt => -infinity
        std::optional<Rational> hi; // std::nullopt => +infinity

        static Interval bottom() { return Interval{true, std::nullopt, std::nullopt}; }
        static Interval top() { return Interval{false, std::nullopt, std::nullopt}; }
        static Interval point(const Rational& v) { return Interval{false, v, v}; }

        bool operator==(const Interval& o) const {
            if (is_bottom && o.is_bottom) return true;
            return is_bottom == o.is_bottom && lo == o.lo && hi == o.hi;
        }
    };

    // Run interval propagation on `prob` and populate initial bound/guard predicates into `store`.
    // Set `run_karr = false` if caller already seeded Karr affine predicates into `store`.
    // Returns number of predicates mined.
    static uint32_t mine_predicates(const ChcProblem& prob, PredStore& store, bool run_karr = true);
};

} // namespace helix::chc
