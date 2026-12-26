#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/strings/core_solver.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/string_state.hpp"
#include "theory/strings/unicode_string.hpp"

#include <functional>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::strings {

// Callback signature for synthesizing a concrete UString satisfying a list of
// active regex memberships, optional exact length, and forbidden strings
// (wired to SymbolicDerive::find_witness when RegExpSolver is active).
using RegexWitnessFn = std::function<std::optional<UString>(
    const std::vector<ActiveMembership>& memberships,
    std::optional<size_t> exact_len,
    const std::unordered_set<UString, UStringHash>& forbidden)>;

// Constructs concrete String models from CClosure + LinArSolve + NormalForms + RegExp witnesses.
class StringModelBuilder {
public:
    // Maximum concrete string length (in code points) to materialize in RAM.
    // Longer lengths (e.g. 10^24, 10^50) are recorded in `unmaterialized_reps_` so
    // model verification skips assertions referencing them instead of false-failing.
    static constexpr size_t kMaxMaterializedLen = 1000000;

    StringModelBuilder(StringState& state, CoreSolver& core);

    void set_regex_witness_fn(RegexWitnessFn fn) { regex_witness_fn_ = std::move(fn); }

    // Populates `class_vals[rep]` for every String-sorted CClosure representative.
    // Must be called AFTER numeric (Int/Real) equivalence classes have been assigned in `class_vals`.
    void build_model(std::unordered_map<CCTerm*, Term*>& class_vals);

    // EQCs whose required string length exceeded kMaxMaterializedLen during build_model().
    const std::unordered_set<CCTerm*>& unmaterialized_reps() const noexcept { return unmaterialized_reps_; }
    bool is_unmaterialized_rep(CCTerm* rep) const noexcept {
        return rep && unmaterialized_reps_.count(rep->rep()) > 0;
    }

    // Synthesize a concrete UString of optional exact length avoiding `forbidden`
    // (and preferring strings not in `soft_avoid`).
    static UString synthesize_string(std::optional<size_t> exact_len,
                                     const std::unordered_set<UString, UStringHash>& forbidden,
                                     const std::unordered_set<UString, UStringHash>& soft_avoid,
                                     bool avoid_len_one = false);

private:
    struct TargetLength {
        bool has_value = false;
        bool unmaterializable = false;
        size_t len = 0;
    };

    Term* resolve_rep(CCTerm* rep,
                      std::unordered_map<CCTerm*, Term*>& class_vals,
                      std::unordered_set<CCTerm*>& visiting,
                      std::unordered_set<UString, UStringHash>& used_strings);
    TargetLength get_target_length(CCTerm* rep,
                                   const std::unordered_map<CCTerm*, Term*>& class_vals) const;
    std::optional<int64_t> get_target_code(CCTerm* rep,
                                           const std::unordered_map<CCTerm*, Term*>& class_vals) const;

    StringState& state_;
    CoreSolver& core_;
    RegexWitnessFn regex_witness_fn_;
    std::unordered_set<CCTerm*> unmaterialized_reps_;
};

} // namespace helix::strings
