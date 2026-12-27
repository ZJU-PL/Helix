#include "mcsat/var_queue.hpp"

#include <cassert>

namespace helix::mcsat {

void VarQueue::ensure_var(VariableId v) {
    if (v < 0) return;
    const size_t need = static_cast<size_t>(v) + 1;
    if (pos_.size() < need) {
        pos_.resize(need, 0);
        activity_.resize(need, 0.0);
    }
}

void VarQueue::on_new_variable(VariableId v) {
    ensure_var(v);
    insert(v);
}

void VarQueue::clear() {
    heap_.clear();
    heap_.push_back(kNullVar);
    pos_.clear();
    activity_.clear();
    var_inc_ = 1.0;
}

void VarQueue::sift_up(uint32_t idx) {
    const VariableId v = heap_[idx];
    const double act = activity_[static_cast<size_t>(v)];
    while (idx > 1) {
        const uint32_t parent = idx >> 1;
        const VariableId pv = heap_[parent];
        if (activity_[static_cast<size_t>(pv)] >= act) break;
        heap_[idx] = pv;
        pos_[static_cast<size_t>(pv)] = idx;
        idx = parent;
    }
    heap_[idx] = v;
    pos_[static_cast<size_t>(v)] = idx;
}

void VarQueue::sift_down(uint32_t idx) {
    const uint32_t n = static_cast<uint32_t>(heap_.size() - 1);
    const VariableId v = heap_[idx];
    const double act = activity_[static_cast<size_t>(v)];
    while (true) {
        uint32_t left = idx << 1;
        if (left > n) break;
        uint32_t best = left;
        uint32_t right = left + 1;
        if (right <= n &&
            activity_[static_cast<size_t>(heap_[right])] >
                activity_[static_cast<size_t>(heap_[left])]) {
            best = right;
        }
        if (act >= activity_[static_cast<size_t>(heap_[best])]) break;
        heap_[idx] = heap_[best];
        pos_[static_cast<size_t>(heap_[idx])] = idx;
        idx = best;
    }
    heap_[idx] = v;
    pos_[static_cast<size_t>(v)] = idx;
}

void VarQueue::insert(VariableId v) {
    ensure_var(v);
    if (pos_[static_cast<size_t>(v)] != 0) return;
    const uint32_t idx = static_cast<uint32_t>(heap_.size());
    heap_.push_back(v);
    pos_[static_cast<size_t>(v)] = idx;
    sift_up(idx);
}

VariableId VarQueue::pop() {
    assert(heap_.size() > 1);
    const VariableId top_v = heap_[1];
    pos_[static_cast<size_t>(top_v)] = 0;
    const VariableId last_v = heap_.back();
    heap_.pop_back();
    if (heap_.size() > 1) {
        heap_[1] = last_v;
        pos_[static_cast<size_t>(last_v)] = 1;
        sift_down(1);
    }
    return top_v;
}

void VarQueue::remove(VariableId v) {
    if (v < 0 || static_cast<size_t>(v) >= pos_.size()) return;
    const uint32_t idx = pos_[static_cast<size_t>(v)];
    if (idx == 0) return;
    pos_[static_cast<size_t>(v)] = 0;
    const VariableId last_v = heap_.back();
    heap_.pop_back();
    if (idx < heap_.size()) {
        heap_[idx] = last_v;
        pos_[static_cast<size_t>(last_v)] = idx;
        sift_up(idx);
        sift_down(pos_[static_cast<size_t>(last_v)]);
    }
}

void VarQueue::reset_var(VariableId v) {
    remove(v);
    if (v >= 0 && static_cast<size_t>(v) < activity_.size()) {
        activity_[static_cast<size_t>(v)] = 0.0;
    }
}

VariableId VarQueue::pick_random(uint64_t& rng_state) const noexcept {
    if (heap_.size() <= 1) return kNullVar;
    // xorshift64*
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    uint64_t r = rng_state * 0x2545F4914F6CDD1DULL;
    uint32_t idx = 1u + static_cast<uint32_t>(r % (heap_.size() - 1));
    return heap_[idx];
}

void VarQueue::rescale() {
    for (double& a : activity_) a *= 1e-100;
    var_inc_ *= 1e-100;
}

void VarQueue::bump(VariableId v, uint32_t times) {
    if (v < 0 || times == 0) return;
    ensure_var(v);
    const size_t idx = static_cast<size_t>(v);
    activity_[idx] += var_inc_ * static_cast<double>(times);
    if (activity_[idx] > 1e100) {
        rescale();
    }
    if (pos_[idx] > 0) {
        sift_up(pos_[idx]);
    }
}

void VarQueue::decay_activities() noexcept {
    var_inc_ /= var_decay_;
    if (var_inc_ > 1e100) {
        rescale();
    }
}

void VarQueue::set_activity(VariableId v, double act) {
    ensure_var(v);
    const size_t idx = static_cast<size_t>(v);
    const double old_act = activity_[idx];
    activity_[idx] = act;
    if (pos_[idx] > 0) {
        if (act > old_act) sift_up(pos_[idx]);
        else if (act < old_act) sift_down(pos_[idx]);
    }
}

int VarQueue::cmp_activity(VariableId a, VariableId b) const noexcept {
    const double aa = activity(a);
    const double ab = activity(b);
    if (aa < ab) return -1;
    if (aa > ab) return 1;
    return 0;
}

} // namespace helix::mcsat
