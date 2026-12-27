#pragma once

#include "mcsat/mcsat_types.hpp"

#include <cstdint>
#include <deque>
#include <vector>

namespace helix::mcsat {

enum class ConstraintUnitState : uint8_t {
    UNKNOWN = 0,
    UNIT = 1,
    FULLY_ASSIGNED = 2,
};

// Tracks whether a theory constraint is UNKNOWN (>1 unassigned var),
// UNIT (1 unassigned var, stored in unit_var), or FULLY_ASSIGNED (0 unassigned vars).
class ConstraintUnitInfo {
public:
    void set(VariableId cstr_var, VariableId unit_var, ConstraintUnitState state);
    bool has(VariableId cstr_var) const noexcept;
    ConstraintUnitState get_state(VariableId cstr_var) const noexcept;
    VariableId get_unit_var(VariableId cstr_var) const noexcept;

    // Called when arithmetic variable `x` is unassigned during pop:
    //   FULLY_ASSIGNED -> UNIT(x)
    //   UNIT(y != x)   -> UNKNOWN
    void demote(VariableId cstr_var, VariableId x);
    void erase(VariableId cstr_var) noexcept;
    void clear();

private:
    struct Entry {
        ConstraintUnitState state = ConstraintUnitState::UNKNOWN;
        bool present = false;
        VariableId unit_var = kNullVar;
    };
    std::vector<Entry> entries_; // indexed by VariableId
};

// 2-watched-variable manager for nonlinear arithmetic constraints.
// Each constraint stores a list of its arithmetic variables; indices [0] and [1]
// are watched so the plugin is notified whenever a constraint becomes UNIT or FULLY_ASSIGNED.
class WatchListManager {
public:
    static constexpr uint32_t kNullListRef = 0xFFFFFFFFu;

    struct VarList {
        VariableId constraint = kNullVar;
        std::vector<VariableId> vars; // non-empty
    };

    uint32_t new_list(VariableId constraint, std::vector<VariableId> vars);
    bool has_constraint(VariableId constraint) const noexcept {
        if (constraint < 0) return false;
        const size_t idx = static_cast<size_t>(constraint);
        return idx < constraint_to_list_.size() && constraint_to_list_[idx] != kNullListRef;
    }
    uint32_t get_list_ref(VariableId constraint) const noexcept {
        return constraint_to_list_[static_cast<size_t>(constraint)];
    }
    VarList& get_list(uint32_t ref) noexcept { return lists_[ref]; }
    const VarList& get_list(uint32_t ref) const noexcept { return lists_[ref]; }

    void add_watch(VariableId var, uint32_t list_ref);
    std::vector<uint32_t>& watch_list(VariableId var);

    void remove_constraint(VariableId constraint);
    void scrub_deleted_watches();
    void clear();

private:
    std::vector<VarList> lists_;
    std::vector<uint32_t> free_list_refs_;
    std::vector<uint32_t> constraint_to_list_; // indexed by VariableId, kNullListRef if absent
    std::deque<std::vector<uint32_t>> watches_;
};

} // namespace helix::mcsat
