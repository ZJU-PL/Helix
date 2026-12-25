#pragma once

#include "mcsat/mcsat_types.hpp"

#include <cstdint>
#include <deque>
#include <unordered_map>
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

    void clear();

private:
    struct Entry {
        ConstraintUnitState state = ConstraintUnitState::UNKNOWN;
        VariableId unit_var = kNullVar;
    };
    std::unordered_map<VariableId, Entry> map_;
};

// 2-watched-variable manager for nonlinear arithmetic constraints.
// Each constraint stores a list of its arithmetic variables; indices [0] and [1]
// are watched so the plugin is notified whenever a constraint becomes UNIT or FULLY_ASSIGNED.
class WatchListManager {
public:
    struct VarList {
        VariableId constraint = kNullVar;
        std::vector<VariableId> vars; // non-empty
    };

    uint32_t new_list(VariableId constraint, std::vector<VariableId> vars);
    bool has_constraint(VariableId constraint) const noexcept {
        return constraint_to_list_.find(constraint) != constraint_to_list_.end();
    }
    uint32_t get_list_ref(VariableId constraint) const noexcept {
        return constraint_to_list_.at(constraint);
    }
    VarList& get_list(uint32_t ref) noexcept { return lists_[ref]; }
    const VarList& get_list(uint32_t ref) const noexcept { return lists_[ref]; }

    void add_watch(VariableId var, uint32_t list_ref);
    std::vector<uint32_t>& watch_list(VariableId var);

    void clear();

private:
    std::vector<VarList> lists_;
    std::unordered_map<VariableId, uint32_t> constraint_to_list_;
    std::deque<std::vector<uint32_t>> watches_;
};

} // namespace helix::mcsat
