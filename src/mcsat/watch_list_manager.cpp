#include "mcsat/watch_list_manager.hpp"

#include <cassert>

namespace helix::mcsat {

void ConstraintUnitInfo::set(VariableId cstr_var, VariableId unit_var, ConstraintUnitState state) {
    assert(cstr_var >= 0);
    const size_t idx = static_cast<size_t>(cstr_var);
    if (idx >= entries_.size()) {
        entries_.resize(idx + 1);
    }
    entries_[idx] = Entry{state, true, unit_var};
}

bool ConstraintUnitInfo::has(VariableId cstr_var) const noexcept {
    if (cstr_var < 0) return false;
    const size_t idx = static_cast<size_t>(cstr_var);
    return idx < entries_.size() && entries_[idx].present;
}

ConstraintUnitState ConstraintUnitInfo::get_state(VariableId cstr_var) const noexcept {
    if (cstr_var < 0) return ConstraintUnitState::UNKNOWN;
    const size_t idx = static_cast<size_t>(cstr_var);
    return (idx < entries_.size() && entries_[idx].present) ? entries_[idx].state
                                                            : ConstraintUnitState::UNKNOWN;
}

VariableId ConstraintUnitInfo::get_unit_var(VariableId cstr_var) const noexcept {
    if (cstr_var < 0) return kNullVar;
    const size_t idx = static_cast<size_t>(cstr_var);
    return (idx < entries_.size() && entries_[idx].present) ? entries_[idx].unit_var : kNullVar;
}

void ConstraintUnitInfo::demote(VariableId cstr_var, VariableId x) {
    if (cstr_var < 0) return;
    const size_t idx = static_cast<size_t>(cstr_var);
    if (idx >= entries_.size() || !entries_[idx].present) return;
    Entry& e = entries_[idx];
    if (e.state == ConstraintUnitState::FULLY_ASSIGNED) {
        e.state = ConstraintUnitState::UNIT;
        e.unit_var = x;
    } else if (e.state == ConstraintUnitState::UNIT) {
        if (e.unit_var != x) {
            e.state = ConstraintUnitState::UNKNOWN;
            e.unit_var = kNullVar;
        }
    }
}

void ConstraintUnitInfo::erase(VariableId cstr_var) noexcept {
    if (cstr_var < 0) return;
    const size_t idx = static_cast<size_t>(cstr_var);
    if (idx < entries_.size()) {
        entries_[idx] = Entry{};
    }
}

void ConstraintUnitInfo::clear() {
    entries_.clear();
}

uint32_t WatchListManager::new_list(VariableId constraint, std::vector<VariableId> vars) {
    assert(constraint >= 0 && !vars.empty());
    uint32_t ref = kNullListRef;
    if (!free_list_refs_.empty()) {
        ref = free_list_refs_.back();
        free_list_refs_.pop_back();
        lists_[ref] = VarList{constraint, std::move(vars)};
    } else {
        ref = static_cast<uint32_t>(lists_.size());
        lists_.push_back(VarList{constraint, std::move(vars)});
    }
    const size_t idx = static_cast<size_t>(constraint);
    if (idx >= constraint_to_list_.size()) {
        constraint_to_list_.resize(idx + 1, kNullListRef);
    }
    constraint_to_list_[idx] = ref;
    return ref;
}

void WatchListManager::remove_constraint(VariableId constraint) {
    if (constraint < 0) return;
    const size_t idx = static_cast<size_t>(constraint);
    if (idx >= constraint_to_list_.size() || constraint_to_list_[idx] == kNullListRef) return;
    const uint32_t ref = constraint_to_list_[idx];
    constraint_to_list_[idx] = kNullListRef;
    lists_[ref].constraint = kNullVar;
    lists_[ref].vars.clear();
    free_list_refs_.push_back(ref);
}

void WatchListManager::scrub_deleted_watches() {
    for (auto& wlist : watches_) {
        size_t out = 0;
        for (size_t i = 0; i < wlist.size(); ++i) {
            const uint32_t ref = wlist[i];
            if (ref < lists_.size() && lists_[ref].constraint != kNullVar) {
                wlist[out++] = ref;
            }
        }
        wlist.resize(out);
    }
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
    free_list_refs_.clear();
    constraint_to_list_.clear();
    watches_.clear();
}

} // namespace helix::mcsat
