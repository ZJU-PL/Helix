#pragma once

#include "induct/induct_types.hpp"
#include "smtlib2/helix_solver.hpp"
#include "util/timeout.hpp"

#include <span>
#include <vector>

namespace helix::induct {

// Black-box subgoal oracle backed by a fresh, isolated HelixSolver instance.
// Clones declarations and terms directly across Theory instances (no string round-trip),
// enforces tight per-subgoal timeout + parent cancellation, and derives sound
// constructor-specialized equations & 1-step ground unfoldings for `define-fun-rec`
// AND quantified tester/ite definitions.
class InductOracle {
public:
    InductOracle(HelixSolver& parent_solver,
                 std::span<const RecFunDef> rec_defs,
                 TimeoutHandler* parent_timeout,
                 const InductConfig& cfg,
                 InductStats& stats)
        : parent_(parent_solver),
          rec_defs_(rec_defs),
          parent_timeout_(parent_timeout),
          cfg_(cfg),
          stats_(stats) {}

    // Check satisfiability of `axioms ∧ extra_asserts` using a fresh black-box HelixSolver.
    // Returns LBool::UNSAT iff the black-box solver strictly proved unsatisfiability.
    LBool check_unsat(std::span<Term* const> axioms,
                      std::span<Term* const> extra_asserts,
                      int64_t timeout_ms,
                      bool emit_unfold_hints = true);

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
    void collect_rec_unfold_hints(Theory& th,
                                  std::span<Term* const> roots,
                                  std::vector<Term*>& out_hints) const;

    void collect_rec_ctor_axioms(Theory& th, std::vector<Term*>& out_axioms) const;

    // Sound universal instantiation of quantified axioms containing `(ite ((_ is C) v) ...)`
    // or `(ite (= v ctor0) ...)` on inductive ADT variables, eliminating `ite`/tester overhead!
    void collect_quant_ctor_axioms(Theory& th,
                                   std::span<Term* const> axioms,
                                   std::vector<Term*>& out_axioms) const;

    HelixSolver& parent_;
    std::span<const RecFunDef> rec_defs_;
    TimeoutHandler* parent_timeout_;
    const InductConfig& cfg_;
    InductStats& stats_;
};

} // namespace helix::induct
