#include "mcsat/watch_list_manager.hpp"

#include <cassert>

namespace helix::mcsat {

void ConstraintUnitInfo::set(VariableId cstr_var, VariableId unit_var, ConstraintUnitState state) {
    map_[cstr_var] = Entry{state, unit_var};
}

bool ConstraintUnitInfo::has(VariableId cstr_var) const noexcept {
    return map_.find(cstr_var) != map_.end();
}

ConstraintUnitState ConstraintUnitInfo::get_state(VariableId cstr_var) const noexcept {
    auto it = map_.find(cstr_var);
    return it == map_.end() ? ConstraintUnitState::UNKNOWN : it->second.state;
}

VariableId ConstraintUnitInfo::get_unit_var(VariableId cstr_var) const noexcept {
    auto it = map_.find(cstr_var);
    return it == map_.end() ? kNullVar : it->second.unit_var;
}

void ConstraintUnitInfo::demote(VariableId cstr_var, VariableId x) {
    auto it = map_.find(cstr_var);
    if (it == map_.end()) return;
    if (it->second.state == ConstraintUnitState::FULLY_ASSIGNED) {
        it->second.state = ConstraintUnitState::UNIT;
        it->second.unit_var = x;
    } else if (it->second.state == ConstraintUnitState::UNIT) {
        if (it->second.unit_var != x) {
            it->second.state = ConstraintUnitState::UNKNOWN;
            it->second.unit_var = kNullVar;
        }
    }
}

void ConstraintUnitInfo::clear() {
    map_.clear();
}

uint32_t WatchListManager::new_list(VariableId constraint, std::vector<VariableId> vars) {
    assert(!vars.empty());
    uint32_t ref = static_cast<uint32_t>(lists_.size());
    lists_.push_back(VarList{constraint, std::move(vars)});
    constraint_to_list_[constraint] = ref;
    return ref;
}

void WatchListManager::add_watch(VariableId var, uint32_t list_ref) {
    assert(var >= 0);
    const size_t idx = static_cast<size_t>(var);
    if (watches_.size() <= idx) watches_.resize(idx + 1);
    watches_[idx].push_back(list_ref);
}

std::vector<uint32_t>& WatchListManager::watch_list(VariableId var) {
    assert(var >= 0);
    const size_t idx = static_cast<size_t>(var);
    if (watches_.size() <= idx) watches_.resize(idx + 1);
    return watches_[idx];
}

void WatchListManager::clear() {
    lists_.clear();
    constraint_to_list_.clear();
    watches_.clear();
}

} // namespace helix::mcsat
