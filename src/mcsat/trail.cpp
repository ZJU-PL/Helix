#include "mcsat/trail.hpp"

#include <cassert>

namespace helix::mcsat {

void Trail::ensure_var(VariableId v) {
    if (v < 0) return;
    const size_t need = static_cast<size_t>(v) + 1;
    if (level_.size() < need) {
        model_.resize(need);
        value_timestamp_.resize(need, 0);
        target_cache_.resize(need);
        best_cache_.resize(need);
        type_.resize(need, AssignmentType::UNASSIGNED);
        level_.resize(need, -1);
        index_.resize(need, -1);
        source_id_.resize(need, kAssertionSourceId);
    }
}

void Trail::on_new_variable(VariableId v) {
    ensure_var(v);
}

void Trail::reset_dead_var(VariableId v) {
    if (v < 0 || static_cast<size_t>(v) >= level_.size()) return;
    const size_t idx = static_cast<size_t>(v);
    assert(level_[idx] < 0 && "cannot sweep variable currently assigned on trail");
    model_[idx] = McsatValue{};
    value_timestamp_[idx] = 0;
    target_cache_[idx] = McsatValue{};
    best_cache_[idx] = McsatValue{};
    type_[idx] = AssignmentType::UNASSIGNED;
    level_[idx] = -1;
    index_[idx] = -1;
    source_id_[idx] = kAssertionSourceId;
}

void Trail::clear() {
    elements_.clear();
    to_repropagate_.clear();
    level_sizes_.clear();
    decision_level_ = 0;
    decision_level_base_ = 0;
    model_.clear();
    value_timestamp_.clear();
    timestamp_counter_ = 0;
    target_cache_.clear();
    target_depth_ = 0;
    best_cache_.clear();
    best_depth_ = 0;
    type_.clear();
    level_.clear();
    index_.clear();
    source_id_.clear();
    unassigned_.clear();
    inconsistent_ = false;
}

void Trail::set_model_value(VariableId x, const McsatValue& value) {
    ensure_var(x);
    const size_t idx = static_cast<size_t>(x);
    if (model_[idx].is_none() || model_[idx] != value) {
        model_[idx] = value;
        value_timestamp_[idx] = ++timestamp_counter_;
    } else if (value_timestamp_[idx] == 0) {
        value_timestamp_[idx] = ++timestamp_counter_;
    }
}

bool Trail::has_cached_value(VariableId v) const noexcept {
    if (v < 0 || static_cast<size_t>(v) >= model_.size()) return false;
    const size_t idx = static_cast<size_t>(v);
    return !target_cache_[idx].is_none() || !model_[idx].is_none();
}

const McsatValue& Trail::get_cached_value(VariableId v) const noexcept {
    const size_t idx = static_cast<size_t>(v);
    if (!target_cache_[idx].is_none()) return target_cache_[idx];
    return model_[idx];
}

uint32_t Trail::get_cached_candidates(VariableId v, const McsatValue* out[2]) const noexcept {
    if (v < 0 || static_cast<size_t>(v) >= model_.size()) return 0;
    const size_t idx = static_cast<size_t>(v);
    uint32_t n = 0;
    if (!target_cache_[idx].is_none()) {
        out[n++] = &target_cache_[idx];
    }
    if (!model_[idx].is_none() && (n == 0 || model_[idx] != *out[0])) {
        out[n++] = &model_[idx];
    }
    return n;
}

void Trail::set_cached_value(VariableId v, const McsatValue& val) {
    ensure_var(v);
    if (!has_value(v)) {
        set_model_value(v, val);
    }
}

void Trail::update_extra_cache() {
    const uint32_t depth = size();
    if (depth > target_depth_) {
        target_depth_ = depth;
        for (VariableId v : elements_) {
            target_cache_[static_cast<size_t>(v)] = model_[static_cast<size_t>(v)];
        }
    }
    if (depth > best_depth_) {
        best_depth_ = depth;
        for (VariableId v : elements_) {
            best_cache_[static_cast<size_t>(v)] = model_[static_cast<size_t>(v)];
        }
    }
}

void Trail::clear_extra_cache(bool keep_best) {
    for (auto& v : target_cache_) v.clear();
    target_depth_ = 0;
    if (!keep_best) {
        for (auto& v : best_cache_) v.clear();
        best_depth_ = 0;
    }
}

void Trail::clear_all_caches() {
    for (size_t i = 0; i < model_.size(); ++i) {
        if (level_[i] < 0) model_[i].clear();
    }
    clear_extra_cache(false);
}

void Trail::recache(uint32_t round) {
    // Alternate between restoring best cache and clearing target cache to escape local traps.
    if (round % 3 == 0) {
        for (size_t i = 0; i < target_cache_.size(); ++i) {
            if (!best_cache_[i].is_none()) {
                target_cache_[i] = best_cache_[i];
            }
        }
        target_depth_ = best_depth_;
    } else {
        clear_extra_cache(true);
    }
}

void Trail::set_value_internal(VariableId x, const McsatValue& value, uint32_t source_id,
                               AssignmentType atype, uint32_t lvl) {
    ensure_var(x);
    const size_t idx = static_cast<size_t>(x);
    assert(level_[idx] == -1);
    assert(index_[idx] == -1);
    assert(type_[idx] == AssignmentType::UNASSIGNED);
    assert((atype == AssignmentType::DECISION && lvl == decision_level_) ||
           (atype == AssignmentType::PROPAGATION && lvl <= decision_level_));

    index_[idx] = static_cast<int32_t>(elements_.size());
    type_[idx] = atype;
    level_[idx] = static_cast<int32_t>(lvl);
    source_id_[idx] = source_id;
    set_model_value(x, value);
}

void Trail::undo_value_internal(VariableId x) {
    const size_t idx = static_cast<size_t>(x);
    type_[idx] = AssignmentType::UNASSIGNED;
    index_[idx] = -1;
    level_[idx] = -1;
    source_id_[idx] = kAssertionSourceId;
    // Keep model_[idx] intact as tier-2 value cache.
    unassigned_.push_back(x);
}

void Trail::add_decision(VariableId x, const McsatValue& value, uint32_t source_id) {
    assert(is_consistent());
    assert(!has_value(x));
    ++decision_level_;
    level_sizes_.push_back(static_cast<uint32_t>(elements_.size()));
    set_value_internal(x, value, source_id, AssignmentType::DECISION, decision_level_);
    elements_.push_back(x);
}

void Trail::add_propagation(VariableId x, const McsatValue& value, uint32_t source_id, uint32_t lvl) {
    assert(!has_value(x));
    if (lvl < decision_level_base_) lvl = decision_level_base_;
    assert(lvl <= decision_level_);
    set_value_internal(x, value, source_id, AssignmentType::PROPAGATION, lvl);
    elements_.push_back(x);
}

void Trail::pop_propagation() {
    assert(!elements_.empty());
    const VariableId x = elements_.back();
    const uint32_t x_lvl = get_level(x);
    assert(x_lvl <= decision_level_);
    elements_.pop_back();
    if (x_lvl == decision_level_) {
        undo_value_internal(x);
    } else {
        to_repropagate_.push_back(x);
    }
}

void Trail::pop_decision() {
    assert(!elements_.empty());
    const VariableId x = elements_.back();
    assert(type_[static_cast<size_t>(x)] == AssignmentType::DECISION);
    elements_.pop_back();
    undo_value_internal(x);
    --decision_level_;
    level_sizes_.pop_back();
    inconsistent_ = false;

    while (!to_repropagate_.empty()) {
        VariableId r = to_repropagate_.back();
        to_repropagate_.pop_back();
        index_[static_cast<size_t>(r)] = static_cast<int32_t>(elements_.size());
        elements_.push_back(r);
    }
}

void Trail::pop_level() {
    assert(decision_level_ >= decision_level_base_);
    assert(!level_sizes_.empty());
    const uint32_t target_size = level_sizes_.back();
    while (elements_.size() > target_size &&
           type_[static_cast<size_t>(elements_.back())] != AssignmentType::DECISION) {
        pop_propagation();
    }
    if (elements_.size() > target_size) {
        pop_decision();
    } else {
        --decision_level_;
        level_sizes_.pop_back();
        inconsistent_ = false;
        while (!to_repropagate_.empty()) {
            VariableId r = to_repropagate_.back();
            to_repropagate_.pop_back();
            index_[static_cast<size_t>(r)] = static_cast<int32_t>(elements_.size());
            elements_.push_back(r);
        }
    }
}

void Trail::new_base_level() {
    assert(decision_level_ == decision_level_base_);
    assert(is_consistent());
    ++decision_level_;
    level_sizes_.push_back(static_cast<uint32_t>(elements_.size()));
    decision_level_base_ = decision_level_;
}

uint32_t Trail::pop_base_level() {
    assert(decision_level_ == decision_level_base_);
    assert(decision_level_base_ > 0);
    clear_extra_cache(false);
    --decision_level_base_;
    return decision_level_base_;
}

bool Trail::compare_vars_for_watch(VariableId a, VariableId b) const noexcept {
    const bool a_val = has_value(a);
    const bool b_val = has_value(b);
    if (!a_val && !b_val) return a < b;
    if (!a_val) return true;
    if (!b_val) return false;
    const uint32_t ai = get_index(a);
    const uint32_t bi = get_index(b);
    if (ai != bi) return ai > bi;
    return a < b;
}

} // namespace helix::mcsat
