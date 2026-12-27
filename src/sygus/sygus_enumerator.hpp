#pragma once

#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "sygus/sygus_grammar.hpp"

#include <cstdint>
#include <functional>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::sygus {

// External filter callback (e.g., observational equivalence cache).
// Returning false prunes the candidate term from the nonterminal cache.
using FilterFn = std::function<bool(NtId, Term*)>;

struct EnumOptions {
    RewriteFn rewriter;
    FilterFn filter;
    bool enable_symmetry_breaking = true;
    bool enum_any_const_holes = true;          // true: fresh holes c_0, c_1, ...; false: concrete constants
    uint32_t any_const_per_size_budget = 8;    // Concrete constants per size step when enum_any_const_holes == false
    bool enum_shapes = false;                  // Linear shape mode: emits distinct fresh holes z_0, z_1, ... per occurrence
    uint32_t max_size = 0;                     // 0 = unlimited
    std::vector<size_t> excluded_top_rules;    // Rule indices on start_nt excluded at top level
    std::unordered_set<std::string> excluded_top_ops; // Operator names excluded at top level (e.g., "ite")
    std::string any_const_hole_prefix = "c";
    std::string shape_hole_prefix = "z";
};

struct EnumStats {
    uint64_t candidates_generated = 0;
    uint64_t pruned_symmetry = 0;
    uint64_t pruned_rewriter_dedup = 0;
    uint64_t pruned_filter = 0;
    uint64_t terms_emitted = 0;
};

class SygusEnumerator {
public:
    SygusEnumerator(Theory& th, const SygusGrammar& grammar, EnumOptions opts = {});
    ~SygusEnumerator();

    SygusEnumerator(const SygusEnumerator&) = delete;
    SygusEnumerator& operator=(const SygusEnumerator&) = delete;

    // Returns the next surviving canonical term from start_nt in non-decreasing size order,
    // or nullptr when the grammar or max_size budget is exhausted.
    Term* next();

    // Exact size of the most recently returned term from next().
    uint32_t current_size() const noexcept { return last_emitted_size_; }

    // True once next() has returned nullptr (grammar or budget exhausted).
    bool is_exhausted() const noexcept { return exhausted_; }

    // Resets all enumeration state and caches to the beginning.
    void reset();

    // Replaces the external filter callback. Call reset() to re-enumerate from scratch.
    void set_filter(FilterFn filter) {
        opts_.filter = std::move(filter);
        start_filter_memo_.clear();
    }

    // Hole inspection helpers (for constant repair and grammar reconstruction).
    bool is_any_const_hole(const TermVariable* v) const noexcept;
    bool is_shape_hole(const TermVariable* v) const noexcept;
    NtId shape_hole_nt(const TermVariable* v) const noexcept;
    std::vector<TermVariable*> collect_any_const_holes(const Term* t) const;
    std::vector<TermVariable*> collect_shape_holes(const Term* t) const;

    const EnumStats& stats() const noexcept { return stats_; }
    const SygusGrammar& grammar() const noexcept { return grammar_; }
    const EnumOptions& options() const noexcept { return opts_; }

    std::span<Term* const> cached_terms(NtId nt) const noexcept;

private:
    struct TermCache;
    struct RuleProps;
    struct ConstructorClass;
    struct TermEnumSlave;
    struct TermEnumMaster;
    struct ConcreteConstState;

    void init_state();
    void collect_reserved_names();
    void build_classes_for_master(TermEnumMaster& master, NtId nt, bool apply_top_exclusions);
    RuleProps analyze_rule(NtId lhs_nt, size_t rule_idx, const GrammarRule& rule) const;

    // Advances `master` by producing at most one new surviving term into its cache.
    // Returns the new term (and its size via out_size), or nullptr if the master is exhausted
    // (or blocked by re-entrancy / max_size).
    Term* master_step_one(TermEnumMaster& master, uint32_t& out_size);

    // Advances child `nt` until all terms of size <= target_size have been generated
    // (or `nt` exhausts / re-entrancy guard triggers).
    void ensure_nt_size(NtId nt, uint32_t target_size);

    // Returns the contiguous [begin, end) index range in caches_[nt].terms for exact size `sz`.
    std::pair<size_t, size_t> slice_for_size(NtId nt, uint32_t sz) const noexcept;

    // Returns true if `master` (or any reachable NT feeding it) can still fire at >= next_size.
    bool can_master_produce_at_or_above(TermEnumMaster& master, uint32_t next_size);

    // Static symmetry breaking check prior to Term materialization.
    bool should_prune_symmetry(const TermEnumMaster& master,
                               const ConstructorClass& cls,
                               const RuleProps& rp,
                               std::span<Term* const> children,
                               std::span<const size_t> child_indices,
                               std::span<const uint8_t> child_has_ach) const noexcept;
    bool passes_filter(NtId nt, Term* canon, Term* dedup_key);

    // Hole creation, freshening, and canonicalization for deduplication.
    TermVariable* mk_fresh_any_const_hole(Sort* sort);
    TermVariable* mk_fresh_shape_hole(NtId nt);
    Term* freshen_child_any_const_holes(Term* child,
                                        std::unordered_set<TermVariable*>& used_holes);
    Term* freshen_child_shape_holes(Term* child);
    Term* canonicalize_for_dedup(Term* t);
    Term* next_concrete_const(NtId nt, Sort* sort, ConcreteConstState& state);

    Theory& th_;
    SygusGrammar grammar_;
    EnumOptions opts_;
    EnumStats stats_;

    std::vector<bool> reachable_nts_;
    std::vector<std::unique_ptr<TermCache>> caches_;
    std::vector<std::unique_ptr<TermEnumMaster>> masters_;
    std::unique_ptr<TermCache> top_cache_;
    std::unique_ptr<TermEnumMaster> top_master_;
    bool use_separate_top_master_ = false;

    std::unordered_set<std::string> reserved_var_names_;
    std::unordered_set<const TermVariable*> any_const_holes_;
    std::unordered_map<const TermVariable*, NtId> shape_hole_nt_;
    std::unordered_map<uint64_t, TermVariable*> canonical_dedup_vars_;
    // Memoizes FilterFn results on start_nt when top_master_ and masters_[start_nt] are both active,
    // ensuring stateful filters (e.g., observational equivalence caches) are never queried twice
    // for the same canonical term.
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> start_filter_memo_;

    size_t top_cursor_ = 0;
    uint32_t last_emitted_size_ = 0;
    bool exhausted_ = false;
};

} // namespace helix::sygus
