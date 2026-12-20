#pragma once

#include "logic/term.hpp"

#include <cstddef>
#include <unordered_map>
#include <vector>

namespace helix::bv {

// Backtrackable union-find over Term* for sharing AIG bit vectors across
// top-level equalities without duplicating bit-blasted wires.
// Avoids destructive path compression so push()/pop() restores exact state in O(merges).
class MergeTable {
public:
    Term* find(Term* t) const noexcept {
        if (!t) return nullptr;
        while (true) {
            auto it = parent_.find(t);
            if (it == parent_.end() || it->second == t) return t;
            t = it->second;
        }
    }

    // Merge equivalence classes of a and b. If `prefer_root_a` is true, root(a) is kept as root;
    // otherwise the representative with smaller Term::id() wins deterministically.
    bool merge(Term* a, Term* b, bool prefer_root_a = false) {
        Term* ra = find(a);
        Term* rb = find(b);
        if (!ra || !rb || ra == rb) return false;
        Term* root = ra;
        Term* child = rb;
        if (!prefer_root_a && rb->id() < ra->id()) {
            root = rb;
            child = ra;
        }
        parent_[child] = root;
        undo_.push_back(child);
        return true;
    }

    bool are_merged(Term* a, Term* b) const noexcept {
        return find(a) == find(b);
    }

    void push() {
        marks_.push_back(undo_.size());
    }

    void pop() {
        if (marks_.empty()) return;
        size_t mark = marks_.back();
        marks_.pop_back();
        while (undo_.size() > mark) {
            parent_.erase(undo_.back());
            undo_.pop_back();
        }
    }

    void clear() {
        parent_.clear();
        undo_.clear();
        marks_.clear();
    }

    bool empty() const noexcept { return parent_.empty(); }
    size_t merge_count() const noexcept { return undo_.size(); }

private:
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> parent_;
    std::vector<Term*> undo_;
    std::vector<size_t> marks_;
};

} // namespace helix::bv
