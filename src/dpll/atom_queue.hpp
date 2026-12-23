#pragma once

#include <cstdint>
#include <vector>

namespace helix {

// Cache-friendly 4-ary max-heap ordered by atom activity, storing {activity, index}
// directly so sift operations never chase DPLLAtom* pointers.
class AtomQueue {
public:
    void add(int32_t idx, double activity) {
        if (idx < 0) return;
        ensure_pos_size(static_cast<size_t>(idx) + 1);
        if (heap_pos_[idx] >= 0) return;
        const int32_t pos = static_cast<int32_t>(heap_.size());
        heap_pos_[idx] = pos;
        heap_.push_back({activity, idx});
        if (!dirty_) {
            sift_up(pos);
        }
    }

    bool empty() const noexcept { return heap_.empty(); }
    size_t size() const noexcept { return heap_.size(); }

    int32_t peek() noexcept {
        if (heap_.empty()) return -1;
        if (dirty_) [[unlikely]] heapify();
        return heap_[0].index;
    }

    int32_t pop() noexcept {
        if (heap_.empty()) return -1;
        if (dirty_) [[unlikely]] heapify();
        const int32_t top_idx = heap_[0].index;
        heap_pos_[top_idx] = -1;
        const Entry last = heap_.back();
        heap_.pop_back();
        if (!heap_.empty()) {
            heap_[0] = last;
            heap_pos_[last.index] = 0;
            sift_down(0);
        }
        return top_idx;
    }

    void increased_activity(int32_t idx, double activity) noexcept {
        if (idx < 0 || static_cast<size_t>(idx) >= heap_pos_.size()) return;
        const int32_t pos = heap_pos_[idx];
        if (pos < 0) return;
        heap_[pos].activity = activity;
        if (!dirty_) {
            sift_up(pos);
        }
    }

    void increased_activity_lazy(int32_t idx, double activity) noexcept {
        if (idx < 0 || static_cast<size_t>(idx) >= heap_pos_.size()) return;
        const int32_t pos = heap_pos_[idx];
        if (pos < 0) return;
        heap_[pos].activity = activity;
        dirty_ = true;
    }

    void rescale(double inv) noexcept {
        for (Entry& e : heap_) e.activity *= inv;
    }

    void clear() noexcept {
        for (const Entry& e : heap_) {
            heap_pos_[e.index] = -1;
        }
        heap_.clear();
        dirty_ = false;
    }

    void remove(int32_t idx) noexcept {
        if (idx < 0 || static_cast<size_t>(idx) >= heap_pos_.size()) return;
        const int32_t pos = heap_pos_[idx];
        if (pos < 0) return;
        heap_pos_[idx] = -1;
        const Entry last = heap_.back();
        heap_.pop_back();
        if (pos < static_cast<int32_t>(heap_.size())) {
            heap_[pos] = last;
            heap_pos_[last.index] = pos;
            if (!dirty_) {
                sift_up(pos);
                sift_down(pos);
            }
        }
    }

    bool contains(int32_t idx) const noexcept {
        return idx >= 0 && static_cast<size_t>(idx) < heap_pos_.size() && heap_pos_[idx] >= 0;
    }

private:
    struct Entry {
        double activity;
        int32_t index;
    };

    static bool higher_priority(const Entry& a, const Entry& b) noexcept {
        return a.activity != b.activity ? a.activity > b.activity : a.index < b.index;
    }

    void ensure_pos_size(size_t needed) {
        if (needed > heap_pos_.size()) {
            size_t cap = heap_pos_.capacity();
            if (needed > cap) {
                heap_pos_.reserve(needed > cap * 2 ? needed : cap * 2);
            }
            heap_pos_.resize(needed, -1);
        }
    }

    void heapify() noexcept {
        const int32_t n = static_cast<int32_t>(heap_.size());
        if (n >= 2) {
            for (int32_t i = (n - 2) >> 2; i >= 0; --i) {
                sift_down(i);
            }
        }
        dirty_ = false;
    }

    void sift_up(int32_t i) noexcept {
        const Entry entry = heap_[i];
        while (i > 0) {
            const int32_t p = (i - 1) >> 2;
            if (!higher_priority(entry, heap_[p])) break;
            heap_[i] = heap_[p];
            heap_pos_[heap_[i].index] = i;
            i = p;
        }
        heap_[i] = entry;
        heap_pos_[entry.index] = i;
    }

    void sift_down(int32_t i) noexcept {
        const int32_t n = static_cast<int32_t>(heap_.size());
        const Entry entry = heap_[i];
        while (true) {
            const int32_t c0 = (i << 2) + 1;
            if (c0 >= n) break;
            int32_t best = c0;
            if (c0 + 3 < n) {
                const int32_t b01 = higher_priority(heap_[c0 + 1], heap_[c0]) ? (c0 + 1) : c0;
                const int32_t b23 = higher_priority(heap_[c0 + 3], heap_[c0 + 2]) ? (c0 + 3) : (c0 + 2);
                best = higher_priority(heap_[b23], heap_[b01]) ? b23 : b01;
            } else {
                const int32_t end = c0 + 4 < n ? c0 + 4 : n;
                for (int32_t c = c0 + 1; c < end; ++c) {
                    if (higher_priority(heap_[c], heap_[best])) best = c;
                }
            }
            if (!higher_priority(heap_[best], entry)) break;
            heap_[i] = heap_[best];
            heap_pos_[heap_[i].index] = i;
            i = best;
        }
        heap_[i] = entry;
        heap_pos_[entry.index] = i;
    }

    std::vector<Entry> heap_;
    std::vector<int32_t> heap_pos_;
    bool dirty_ = false;
};

} // namespace helix
