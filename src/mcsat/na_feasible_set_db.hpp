#pragma once

#include "mcsat/mcsat_types.hpp"

#include <poly/feasibility_set.h>
#include <poly/interval.h>

#include <cstdint>
#include <functional>
#include <unordered_map>
#include <vector>

namespace helix::mcsat {

// Exact integer feasibility helpers over LibPoly's lp_feasibility_set_t
// (compatible with LibPoly 0.1.11+).
bool feasibility_set_contains_int(const lp_feasibility_set_t* s);
bool feasibility_set_is_point_int(const lp_feasibility_set_t* s);
// Picks an exact integer in `s` (closest to 0); precondition: feasibility_set_contains_int(s).
void feasibility_set_pick_int_value(const lp_feasibility_set_t* s, lp_value_t* out);

// Returns true iff EVERY value in interval `I` satisfies `sgn`.
bool interval_entails_sign_cond(lp_sign_condition_t sgn, const lp_interval_t* I);

// Scoped database of feasibility sets per arithmetic variable with QuickXplain
// conflict core minimization.
//
// Reason IDs:
//   >= 0 : real constraint VariableId
//   <  0 : temporary speculated bound index `-(spec_idx + 1)` (used in QF_NIA splitting)
class NaFeasibleSetDB {
public:
    struct Priority {
        uint32_t max_degree = 0;
        uint32_t max_level = 0;
        bool is_root = false;
    };
    using PriorityFn = std::function<Priority(const std::vector<int32_t>& reasons)>;

    NaFeasibleSetDB();
    ~NaFeasibleSetDB();

    NaFeasibleSetDB(const NaFeasibleSetDB&) = delete;
    NaFeasibleSetDB& operator=(const NaFeasibleSetDB&) = delete;

    // Returns current feasibility set of `x`, or nullptr if unconstrained (-inf, +inf).
    const lp_feasibility_set_t* get(VariableId x) const noexcept;

    // Takes ownership of `new_set`. Returns true if the intersected set is still non-empty.
    bool update(VariableId x, lp_feasibility_set_t* new_set, std::vector<int32_t> reasons);

    // Over-approximates feasible set of `x` as a single interval.
    void approximate_value(VariableId x, lp_interval_t* out) const;

    // Minimizes the conflicting updates for `x` (either empty set when `x_value == nullptr`,
    // or excluding `x_value` when `x_value != nullptr`) via QuickXplain.
    // Single-reason entries are appended to `out_core`; multi-reason (unit lemma) entries
    // are appended to `out_lemma_reasons`.
    void get_conflict_reasons(VariableId x,
                              const lp_value_t* x_value,
                              const PriorityFn& priority_fn,
                              std::vector<int32_t>& out_core,
                              std::vector<int32_t>& out_lemma_reasons) const;

    void push();
    void pop();
    void clear();

private:
    struct Entry {
        uint32_t prev = 0;
        std::vector<int32_t> reasons;
        lp_feasibility_set_t* feasible_set = nullptr;
        lp_feasibility_set_t* reason_feasible_set = nullptr;
    };

    static void destroy_entry(Entry& e) noexcept;
    uint32_t get_index(VariableId x) const noexcept;
    void quickxplain(const lp_feasibility_set_t* current,
                     const lp_value_t* x_value,
                     const std::vector<uint32_t>& indices,
                     size_t begin, size_t end,
                     std::vector<uint32_t>& out) const;

    std::vector<Entry> memory_; // index 0 is null sentinel
    std::unordered_map<VariableId, uint32_t> var_to_index_;
    std::vector<VariableId> updates_;
    std::vector<size_t> scopes_;
};

} // namespace helix::mcsat
