#pragma once

#include "logic/bigint.hpp"
#include "mcsat/function_ref.hpp"
#include "mcsat/mcsat_types.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

// Exact finite-field feasible subset of F_p:
//   - is_full == true  : F_p \ values  (cofinite, sorted ascending in [0, p-1])
//   - is_full == false : values        (finite,   sorted ascending in [0, p-1])
struct FfFeasibleSet {
    bool is_full = true;
    std::vector<BigInt> values;

    static FfFeasibleSet full() { return FfFeasibleSet{true, {}}; }
    static FfFeasibleSet empty() { return FfFeasibleSet{false, {}}; }
    static FfFeasibleSet from_roots(std::vector<BigInt> sorted_roots, bool is_eq);

    bool is_full_set() const noexcept { return is_full && values.empty(); }
    bool is_empty(const BigInt& p) const;
    bool is_point(const BigInt& p, BigInt& out_val) const;
    bool contains(const BigInt& val) const;
    bool pick_value(const BigInt& p, BigInt& out_val, const BigInt* preferred = nullptr) const;

    // Exact intersection in F_p. Sets `changed_a = true` iff result is strictly smaller than `a`.
    static FfFeasibleSet intersect(const FfFeasibleSet& a, const FfFeasibleSet& b,
                                   const BigInt& p, bool& changed_a);
};

// Scoped database of finite-field feasibility sets per FF variable with QuickXplain
// conflict/propagation core minimization and GC marking.
class FfFeasibleSetDB {
public:
    struct Priority {
        uint32_t max_degree = 0;
        uint32_t max_level = 0;
    };
    using PriorityFn = FunctionRef<Priority(VariableId reason_var)>;

    FfFeasibleSetDB();
    ~FfFeasibleSetDB() = default;

    FfFeasibleSetDB(const FfFeasibleSetDB&) = delete;
    FfFeasibleSetDB& operator=(const FfFeasibleSetDB&) = delete;

    const FfFeasibleSet* get(VariableId x) const noexcept;

    // Updates feasible set of `x` (over prime `p`) with constraint `reason_var`.
    // Returns false iff the intersected feasible set became empty!
    bool update(VariableId x, const BigInt& p, FfFeasibleSet new_set, VariableId reason_var);

    // Minimizes conflicting reasons for `x` (empty set when `excluded_val == nullptr`,
    // or excluding all values except `*excluded_val` when non-null) via QuickXplain.
    void get_conflict_reasons(VariableId x,
                              const BigInt& p,
                              const BigInt* excluded_val,
                              PriorityFn priority_fn,
                              std::vector<VariableId>& out_core) const;

    void push();
    void pop();
    void clear();

    void for_each_active_reason(FunctionRef<void(VariableId, VariableId)> fn) const;

private:
    struct Entry {
        uint32_t prev = 0;
        VariableId reason = kNullVar;
        FfFeasibleSet reason_set;
        FfFeasibleSet intersected_set;
        bool has_intersected = false;

        const FfFeasibleSet& feasible_set() const noexcept {
            return has_intersected ? intersected_set : reason_set;
        }
    };

    uint32_t get_index(VariableId x) const noexcept;
    void quickxplain(const FfFeasibleSet& current,
                     const BigInt& p,
                     const BigInt* excluded_val,
                     const std::vector<uint32_t>& indices,
                     size_t begin, size_t end,
                     std::vector<uint32_t>& out) const;

    std::vector<Entry> memory_; // index 0 is null sentinel
    std::vector<uint32_t> var_to_index_;
    std::vector<VariableId> updates_;
    std::vector<size_t> scopes_;
};

} // namespace helix::mcsat
