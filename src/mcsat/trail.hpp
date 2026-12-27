#pragma once

#include "mcsat/mcsat_types.hpp"
#include "mcsat/variable_db.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

// Unified Boolean + Theory assignment trail with scoped base levels,
// out-of-order level propagation preservation (to_repropagate),
// value timestamps for plugin caching, and two-tier model/target value caching.
class Trail {
public:
    explicit Trail(const VariableDB& var_db) : var_db_(var_db) {}

    void on_new_variable(VariableId v);
    void reset_dead_var(VariableId v);
    void clear();

    uint32_t size() const noexcept { return static_cast<uint32_t>(elements_.size()); }
    bool empty() const noexcept { return elements_.empty(); }
    VariableId at(uint32_t i) const noexcept { return elements_[i]; }
    VariableId back() const noexcept { return elements_.back(); }
    const std::vector<VariableId>& elements() const noexcept { return elements_; }

    uint32_t decision_level() const noexcept { return decision_level_; }
    uint32_t decision_level_base() const noexcept { return decision_level_base_; }
    bool is_at_base_level() const noexcept { return decision_level_ == decision_level_base_; }

    bool is_consistent() const noexcept { return !inconsistent_; }
    void set_inconsistent() noexcept { inconsistent_ = true; }
    void clear_inconsistent() noexcept { inconsistent_ = false; }

    bool has_value(VariableId v) const noexcept {
        return v >= 0 && static_cast<size_t>(v) < level_.size() && level_[static_cast<size_t>(v)] >= 0;
    }
    bool has_value_at_base(VariableId v) const noexcept {
        return has_value(v) && static_cast<uint32_t>(level_[static_cast<size_t>(v)]) <= decision_level_base_;
    }

    uint32_t get_level(VariableId v) const noexcept {
        return static_cast<uint32_t>(level_[static_cast<size_t>(v)]);
    }
    uint32_t get_index(VariableId v) const noexcept {
        return static_cast<uint32_t>(index_[static_cast<size_t>(v)]);
    }
    AssignmentType get_assignment_type(VariableId v) const noexcept {
        return type_[static_cast<size_t>(v)];
    }
    uint32_t get_source_id(VariableId v) const noexcept {
        return source_id_[static_cast<size_t>(v)];
    }
    uint32_t get_value_timestamp(VariableId v) const noexcept {
        return value_timestamp_[static_cast<size_t>(v)];
    }
    const McsatValue& get_value(VariableId v) const noexcept {
        return model_[static_cast<size_t>(v)];
    }
    bool get_bool_value(VariableId v) const noexcept {
        return model_[static_cast<size_t>(v)].bool_value();
    }

    // Value caching (tier-1 target cache, tier-2 last model value).
    bool has_cached_value(VariableId v) const noexcept;
    const McsatValue& get_cached_value(VariableId v) const noexcept;
    uint32_t get_cached_candidates(VariableId v, const McsatValue* out[2]) const noexcept;
    void set_cached_value(VariableId v, const McsatValue& val);

    void update_extra_cache();
    void clear_extra_cache(bool keep_best);
    void clear_all_caches();
    void recache(uint32_t round);

    // Decisions & propagations
    void add_decision(VariableId x, const McsatValue& value, uint32_t source_id);
    void add_propagation(VariableId x, const McsatValue& value, uint32_t source_id, uint32_t level);

    void pop_propagation();
    void pop_decision();
    void pop_level();

    // User push/pop base levels
    void new_base_level();
    uint32_t pop_base_level();

    // Unassigned variable log (for VarQueue reinsertion)
    std::vector<VariableId>& unassigned_log() noexcept { return unassigned_; }

    // Compare two variables: unassigned first, then assigned by decreasing trail index.
    bool compare_vars_for_watch(VariableId a, VariableId b) const noexcept;

private:
    void ensure_var(VariableId v);
    void set_value_internal(VariableId x, const McsatValue& value, uint32_t source_id,
                            AssignmentType atype, uint32_t lvl);
    void undo_value_internal(VariableId x);
    void set_model_value(VariableId x, const McsatValue& value);

    [[maybe_unused]] const VariableDB& var_db_;

    std::vector<VariableId> elements_;
    std::vector<VariableId> to_repropagate_;
    std::vector<uint32_t> level_sizes_;

    uint32_t decision_level_ = 0;
    uint32_t decision_level_base_ = 0;

    std::vector<McsatValue> model_;
    std::vector<uint32_t> value_timestamp_;
    uint32_t timestamp_counter_ = 0;

    std::vector<McsatValue> target_cache_;
    uint32_t target_depth_ = 0;
    std::vector<McsatValue> best_cache_;
    uint32_t best_depth_ = 0;

    std::vector<AssignmentType> type_;
    std::vector<int32_t> level_;
    std::vector<int32_t> index_;
    std::vector<uint32_t> source_id_;

    std::vector<VariableId> unassigned_;
    bool inconsistent_ = false;
};

} // namespace helix::mcsat
