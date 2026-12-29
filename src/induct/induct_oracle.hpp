#pragma once

#include "induct/induct_types.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/timeout.hpp"

#include <span>
#include <unordered_set>
#include <vector>

namespace helix::induct {

// Black-box subgoal oracle backed by a fresh, isolated HelixSolver instance.
// Clones declarations and terms directly across Theory instances (no string round-trip),
// enforces tight per-subgoal timeout + parent cancellation, and derives sound
// constructor-specialized & Int-boundary-specialized equations + 1-step ground unfoldings
// for `define-fun-rec` AND quantified tester/ite/Int-guarded definitions.
class InductOracle {
public:
    struct TrackedHint {
        Term* term = nullptr;
        uint32_t source_idx = SubgoalRecord::kSyntheticIdx;
        int32_t source_lemma_id = -1;
    };

    InductOracle(HelixSolver& parent_solver,
                 std::span<const RecFunDef> rec_defs,
                 TimeoutHandler* parent_timeout,
                 const InductConfig& cfg,
                 InductStats& stats,
                 std::span<const uint32_t> rec_def_assert_indices = {},
                 std::span<Term* const> rec_axioms = {})
        : parent_(parent_solver),
          rec_defs_(rec_defs),
          rec_def_assert_indices_(rec_def_assert_indices),
          rec_axioms_(rec_axioms),
          parent_timeout_(parent_timeout),
          cfg_(cfg),
          stats_(stats) {}

    // Check satisfiability of `axioms ∧ extra_asserts` using a fresh black-box HelixSolver.
    // Returns LBool::UNSAT iff the black-box solver strictly proved unsatisfiability.
    LBool check_unsat(std::span<Term* const> axioms,
                      std::span<Term* const> extra_asserts,
                      int64_t timeout_ms,
                      bool emit_unfold_hints = true);

    // Extract a sound subset of originating input assertion indices and Stage 2.5 lemma IDs
    // needed to discharge a previously proved SubgoalRecord. Falls back conservatively to
    // all indices referenced in `rec` if the core worker cannot re-prove UNSAT within timeout.
    bool extract_subgoal_core(const SubgoalRecord& rec,
                              std::unordered_set<uint32_t>& out_input_indices,
                              std::unordered_set<uint32_t>& out_lemma_ids,
                              int64_t timeout_ms = 180) const;

    bool is_parent_expired() const noexcept {
        return parent_timeout_ && parent_timeout_->is_termination_requested();
    }

    int64_t parent_remaining_ms() const noexcept {
        return (parent_timeout_ && parent_timeout_->has_timeout())
                   ? parent_timeout_->remaining_ms()
                   : 10000;
    }

    bool budget_exhausted() const noexcept {
        return is_parent_expired() || stats_.subgoal_calls >= cfg_.max_subgoal_calls;
    }

private:
    uint32_t rec_def_source_idx(size_t r) const noexcept {
        return (r < rec_def_assert_indices_.size())
                   ? rec_def_assert_indices_[r]
                   : SubgoalRecord::kSyntheticIdx;
    }

    void collect_rec_unfold_hints(Theory& th,
                                  std::span<Term* const> roots,
                                  std::vector<TrackedHint>& out_hints) const;

    void collect_rec_ctor_axioms(Theory& th,
                                 std::vector<TrackedHint>& out_axioms,
                                 std::unordered_set<const Term*>* out_replaced_rec_axioms = nullptr) const;

    // Sound universal instantiation of quantified axioms containing:
    //   - DT testers/equalities: `(ite ((_ is C) v) ...)`, `(ite (= v ctor0) ...)`, `(and ((_ is C) v) ...)`
    //   - Int boundary guards: `(ite (<= n b) ...)`, `(ite (< n b) ...)`, `(ite (= n b) ...)`,
    //     `(ite (>= n b) ...)`, `(ite (> n b) ...)` on boundary `b` and step `k + 1` (or `k - 1`)
    //   - Mixed Int + ADT: recursively specializes DT testers exposed after Int specialization!
    void collect_quant_ctor_axioms(Theory& th,
                                   std::span<Term* const> axioms,
                                   std::span<const uint32_t> axiom_indices,
                                   std::span<const int32_t> axiom_lemma_ids,
                                   std::vector<TrackedHint>& out_axioms,
                                   std::unordered_set<const Term*>* out_replaced_axioms = nullptr) const;

    HelixSolver& parent_;
    std::span<const RecFunDef> rec_defs_;
    std::span<const uint32_t> rec_def_assert_indices_;
    std::span<Term* const> rec_axioms_;
    TimeoutHandler* parent_timeout_;
    const InductConfig& cfg_;
    InductStats& stats_;
};

} // namespace helix::induct
