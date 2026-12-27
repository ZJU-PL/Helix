#pragma once

#include "mcsat/mcsat_types.hpp"

#include <cstdint>
#include <vector>

namespace helix::mcsat {

// Max-heap VSIDS priority queue over MCSAT VariableIds.
class VarQueue {
public:
    VarQueue() { heap_.push_back(kNullVar); } // 1-indexed binary heap

    void on_new_variable(VariableId v);
    void clear();

    bool empty() const noexcept { return heap_.size() <= 1; }
    uint32_t size() const noexcept { return static_cast<uint32_t>(heap_.size() - 1); }
    bool contains(VariableId v) const noexcept {
        return v >= 0 && static_cast<size_t>(v) < pos_.size() && pos_[static_cast<size_t>(v)] > 0;
    }

    VariableId top() const noexcept { return heap_[1]; }
    VariableId pop();
    void insert(VariableId v);
    void remove(VariableId v);
    void reset_var(VariableId v);
    VariableId pick_random(uint64_t& rng_state) const noexcept;

    void bump(VariableId v, uint32_t times = 1);
    void decay_activities() noexcept;
    double activity(VariableId v) const noexcept {
        return (v >= 0 && static_cast<size_t>(v) < activity_.size()) ? activity_[static_cast<size_t>(v)] : 0.0;
    }
    void set_activity(VariableId v, double act);
    int cmp_activity(VariableId a, VariableId b) const noexcept;

private:
    void ensure_var(VariableId v);
    void sift_up(uint32_t idx);
    void sift_down(uint32_t idx);
    void rescale();

    std::vector<VariableId> heap_; // 1-based
    std::vector<uint32_t> pos_;    // 0 = not in heap
    std::vector<double> activity_;
    double var_inc_ = 1.0;
    double var_decay_ = 0.95;
};

} // namespace helix::mcsat
