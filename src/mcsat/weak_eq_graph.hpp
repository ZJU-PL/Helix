#pragma once

#include "mcsat/eq_graph.hpp"
#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/plugin.hpp"

#include <cstdint>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

// Extensional Theory-of-Arrays (weak equivalence) decision module for MCSAT.
//
// Implements:
//   - ROW2 (read-over-write-different) via lazy per-index weak-equivalence components
//     and shortest-path BFS proof extraction
//   - ROW_CONST (read-over-const-array)
//   - EXT (extensionality within weak components and across const-array components)
//   - EXT_BOOL (complete finite-domain extensionality for Bool-indexed arrays)
// (ROW1 is emitted eagerly by UfPlugin::new_term_notify on every STORE term.)
class WeakEqGraph {
public:
    WeakEqGraph(McsatTermTable& terms, EqGraph& eq_graph);

    // Register array-theory terms (idempotent, persistent across push/pop).
    void add_array_term(TermId pos_arr);
    void add_store_term(TermId pos_store);
    void add_select_term(TermId pos_select);
    void add_const_array_term(TermId pos_const_arr);

    bool has_arrays() const noexcept { return !array_terms_.empty(); }

    // True iff every registered array, store, select, const-array and their subterms
    // currently have assigned values in EqGraph.
    bool is_all_assigned() const noexcept;

    // Checks all array axioms (ROW2, ROW_CONST, EXT, EXT_CONST, EXT_BOOL) on the current
    // full array assignment.
    //   - Returns true and fills `out_conflict` (literals all TRUE on trail whose conjunction
    //     is array-UNSAT) if an array conflict is found.
    //   - Otherwise returns false (and may emit a Bool-indexed extensionality lemma via `prop`).
    bool check_array_conflict(std::vector<TermId>& out_conflict,
                              TrailToken& prop,
                              PluginContext* ctx = nullptr);

    uint64_t num_ext_skipped() const noexcept { return stat_ext_skipped_; }

    template <typename Fn>
    void for_each_registered_term(Fn&& fn) const {
        for (TermId t : array_terms_) fn(t);
        for (TermId t : store_terms_) fn(t);
        for (TermId t : select_terms_) fn(t);
        for (TermId t : const_array_terms_) fn(t);
    }

    void invalidate_cache() noexcept { last_clean_state_.clear(); }
    void clear();

private:
    McsatTermTable& terms_;
    EqGraph& eq_graph_;

    std::vector<TermId> array_terms_;
    std::vector<TermId> store_terms_;
    std::vector<TermId> select_terms_;
    std::vector<TermId> const_array_terms_;
    std::unordered_set<TermId> seen_arrays_;
    std::unordered_set<TermId> seen_stores_;
    std::unordered_set<TermId> seen_selects_;
    std::unordered_set<TermId> seen_consts_;

    // Pairs (min(a,b) << 32 | max(a,b)) for which Bool-index extensionality lemma was emitted.
    std::unordered_set<uint64_t> bool_ext_emitted_;

    // Cache of last verified clean full array state to avoid redundant re-checks.
    std::vector<EqNodeId> last_clean_state_;
    size_t last_clean_counts_[4] = {0, 0, 0, 0};
    uint64_t stat_ext_skipped_ = 0;
};

} // namespace helix::mcsat
