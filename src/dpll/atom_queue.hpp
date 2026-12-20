#pragma once

#include "dpll/dpll_atom.hpp"
#include <cassert>
#include <vector>

namespace helix {

// Max-heap ordered by DPLLAtom::activity (matching SMTInterpol's AtomQueue).
class AtomQueue {
public:
    void add(DPLLAtom* atom) {
        if (atom->in_queue) return;
        atom->in_queue = true;
        atom->heap_index = static_cast<int32_t>(heap_.size());
        heap_.push_back(atom);
        sift_up(atom->heap_index);
    }

    bool empty() const noexcept { return heap_.empty(); }
    size_t size() const noexcept { return heap_.size(); }
    DPLLAtom* peek() const noexcept { return heap_.empty() ? nullptr : heap_[0]; }

    DPLLAtom* pop() {
        if (heap_.empty()) return nullptr;
        DPLLAtom* top = heap_[0];
        top->in_queue = false;
        top->heap_index = -1;
        DPLLAtom* last = heap_.back();
        heap_.pop_back();
        if (!heap_.empty()) {
            heap_[0] = last;
            last->heap_index = 0;
            sift_down(0);
        }
        return top;
    }

    void increased_activity(DPLLAtom* atom) {
        if (atom->in_queue) {
            sift_up(atom->heap_index);
        }
    }

    void clear() {
        for (DPLLAtom* a : heap_) {
            a->in_queue = false;
            a->heap_index = -1;
        }
        heap_.clear();
    }

    void remove(DPLLAtom* atom) {
        if (!atom->in_queue) return;
        int32_t idx = atom->heap_index;
        atom->in_queue = false;
        atom->heap_index = -1;
        DPLLAtom* last = heap_.back();
        heap_.pop_back();
        if (idx < static_cast<int32_t>(heap_.size())) {
            heap_[idx] = last;
            last->heap_index = idx;
            sift_up(idx);
            sift_down(idx);
        }
    }

private:
    static bool higher_priority(const DPLLAtom* a, const DPLLAtom* b) noexcept {
        if (a->activity != b->activity) return a->activity > b->activity;
        return a->index_in_engine < b->index_in_engine;
    }

    void sift_up(int32_t i) {
        DPLLAtom* atom = heap_[i];
        while (i > 0) {
            int32_t p = (i - 1) >> 1;
            if (!higher_priority(atom, heap_[p])) break;
            heap_[i] = heap_[p];
            heap_[i]->heap_index = i;
            i = p;
        }
        heap_[i] = atom;
        atom->heap_index = i;
    }

    void sift_down(int32_t i) {
        int32_t n = static_cast<int32_t>(heap_.size());
        DPLLAtom* atom = heap_[i];
        while (true) {
            int32_t left = (i << 1) + 1;
            if (left >= n) break;
            int32_t best = left;
            int32_t right = left + 1;
            if (right < n && higher_priority(heap_[right], heap_[left])) {
                best = right;
            }
            if (!higher_priority(heap_[best], atom)) break;
            heap_[i] = heap_[best];
            heap_[i]->heap_index = i;
            i = best;
        }
        heap_[i] = atom;
        atom->heap_index = i;
    }

    std::vector<DPLLAtom*> heap_;
};

} // namespace helix
