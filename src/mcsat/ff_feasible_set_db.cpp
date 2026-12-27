#include "mcsat/ff_feasible_set_db.hpp"

#include <algorithm>
#include <cassert>
#include <unordered_set>

namespace helix::mcsat {

// === FfFeasibleSet ===

FfFeasibleSet FfFeasibleSet::from_roots(std::vector<BigInt> sorted_roots, bool is_eq) {
    // Ensure sorted & unique.
    std::sort(sorted_roots.begin(), sorted_roots.end());
    sorted_roots.erase(std::unique(sorted_roots.begin(), sorted_roots.end()), sorted_roots.end());
    return FfFeasibleSet{!is_eq, std::move(sorted_roots)};
}

bool FfFeasibleSet::is_empty(const BigInt& p) const {
    if (!is_full) return values.empty();
    return BigInt(static_cast<uint64_t>(values.size())) >= p;
}

bool FfFeasibleSet::is_point(const BigInt& p, BigInt& out_val) const {
    if (!is_full) {
        if (values.size() != 1) return false;
        out_val = values[0];
        return true;
    }
    if (BigInt(static_cast<uint64_t>(values.size()) + uint64_t{1}) != p) {
        return false;
    }
    // Exactly one value in [0, p-1] is not in `values` (which is sorted ascending).
    BigInt cand = BigInt::zero();
    for (const BigInt& ex : values) {
        if (cand < ex) {
            out_val = std::move(cand);
            return true;
        }
        cand += BigInt::one();
    }
    out_val = std::move(cand);
    return true;
}

bool FfFeasibleSet::contains(const BigInt& val) const {
    const bool found = std::binary_search(values.begin(), values.end(), val);
    return is_full ? !found : found;
}

bool FfFeasibleSet::pick_value(const BigInt& p, BigInt& out_val, const BigInt* preferred) const {
    if (is_empty(p)) return false;
    if (preferred != nullptr && contains(*preferred)) {
        out_val = *preferred;
        return true;
    }
    if (!is_full) {
        out_val = values.front();
        return true;
    }
    // Pick smallest value in [0, p-1] not in sorted `values`.
    BigInt cand = BigInt::zero();
    for (const BigInt& ex : values) {
        if (cand < ex) {
            out_val = std::move(cand);
            return true;
        }
        cand += BigInt::one();
    }
    if (cand < p) {
        out_val = std::move(cand);
        return true;
    }
    return false;
}

FfFeasibleSet FfFeasibleSet::intersect(const FfFeasibleSet& a, const FfFeasibleSet& b,
                                       const BigInt& p, bool& changed_a) {
    (void)p;
    FfFeasibleSet res;
    if (!a.is_full && !b.is_full) {
        // Finite ∩ Finite
        res.is_full = false;
        std::set_intersection(a.values.begin(), a.values.end(),
                              b.values.begin(), b.values.end(),
                              std::back_inserter(res.values));
        changed_a = (res.values.size() < a.values.size());
        return res;
    }
    if (!a.is_full && b.is_full) {
        // Finite \ Excluded(b)
        res.is_full = false;
        std::set_difference(a.values.begin(), a.values.end(),
                            b.values.begin(), b.values.end(),
                            std::back_inserter(res.values));
        changed_a = (res.values.size() < a.values.size());
        return res;
    }
    if (a.is_full && !b.is_full) {
        // Finite(b) \ Excluded(a)
        res.is_full = false;
        std::set_difference(b.values.begin(), b.values.end(),
                            a.values.begin(), a.values.end(),
                            std::back_inserter(res.values));
        changed_a = true; // narrowed from cofinite to finite (unless p == res.size + a.excluded)
        if (BigInt(static_cast<uint64_t>(a.values.size() + res.values.size())) == p) {
            changed_a = false;
        }
        return res;
    }
    // Cofinite ∩ Cofinite = F_p \ (Excluded(a) ∪ Excluded(b))
    res.is_full = true;
    std::set_union(a.values.begin(), a.values.end(),
                   b.values.begin(), b.values.end(),
                   std::back_inserter(res.values));
    changed_a = (res.values.size() > a.values.size());
    return res;
}

// === FfFeasibleSetDB ===

FfFeasibleSetDB::FfFeasibleSetDB() {
    memory_.emplace_back(); // sentinel at index 0
}

void FfFeasibleSetDB::clear() {
    memory_.resize(1);
    var_to_index_.clear();
    updates_.clear();
    scopes_.clear();
}

uint32_t FfFeasibleSetDB::get_index(VariableId x) const noexcept {
    if (x < 0) return 0u;
    const size_t idx = static_cast<size_t>(x);
    return (idx < var_to_index_.size()) ? var_to_index_[idx] : 0u;
}

const FfFeasibleSet* FfFeasibleSetDB::get(VariableId x) const noexcept {
    const uint32_t idx = get_index(x);
    return idx == 0 ? nullptr : &memory_[idx].feasible_set();
}

bool FfFeasibleSetDB::update(VariableId x, const BigInt& p, FfFeasibleSet new_set, VariableId reason_var) {
    const FfFeasibleSet* old_set = get(x);
    bool feasible = true;
    bool has_inter = false;
    FfFeasibleSet inter;

    if (old_set != nullptr) {
        assert(!old_set->is_empty(p));
        bool changed = false;
        inter = FfFeasibleSet::intersect(*old_set, new_set, p, changed);
        if (!changed) return true;
        feasible = !inter.is_empty(p);
        has_inter = true;
    } else {
        if (new_set.is_full_set()) return true;
        feasible = !new_set.is_empty(p);
    }

    const uint32_t prev = get_index(x);
    const uint32_t new_idx = static_cast<uint32_t>(memory_.size());
    Entry e;
    e.prev = prev;
    e.reason = reason_var;
    e.reason_set = std::move(new_set);
    e.intersected_set = std::move(inter);
    e.has_intersected = has_inter;
    memory_.push_back(std::move(e));

    assert(x >= 0);
    const size_t x_idx = static_cast<size_t>(x);
    if (x_idx >= var_to_index_.size()) {
        var_to_index_.resize(x_idx + 1, 0u);
    }
    var_to_index_[x_idx] = new_idx;
    updates_.push_back(x);
    return feasible;
}

void FfFeasibleSetDB::push() {
    scopes_.push_back(updates_.size());
}

void FfFeasibleSetDB::pop() {
    assert(!scopes_.empty());
    const size_t target = scopes_.back();
    scopes_.pop_back();
    while (updates_.size() > target) {
        const VariableId x = updates_.back();
        updates_.pop_back();
        const uint32_t cur_idx = static_cast<uint32_t>(memory_.size() - 1);
        const uint32_t prev = memory_[cur_idx].prev;
        memory_.pop_back();
        assert(x >= 0 && static_cast<size_t>(x) < var_to_index_.size() &&
               var_to_index_[static_cast<size_t>(x)] == cur_idx);
        var_to_index_[static_cast<size_t>(x)] = prev;
    }
}

void FfFeasibleSetDB::for_each_active_reason(FunctionRef<void(VariableId, VariableId)> fn) const {
    for (size_t i = 0; i < var_to_index_.size(); ++i) {
        uint32_t idx = var_to_index_[i];
        if (idx == 0) continue;
        const VariableId x = static_cast<VariableId>(i);
        while (idx != 0) {
            if (memory_[idx].reason != kNullVar) {
                fn(x, memory_[idx].reason);
            }
            idx = memory_[idx].prev;
        }
    }
}

void FfFeasibleSetDB::quickxplain(const FfFeasibleSet& current,
                                  const BigInt& p,
                                  const BigInt* excluded_val,
                                  const std::vector<uint32_t>& indices,
                                  size_t begin, size_t end,
                                  std::vector<uint32_t>& out) const {
    if (current.is_empty(p)) return;
    if (excluded_val != nullptr) {
        BigInt pt;
        if (current.is_point(p, pt) && pt == *excluded_val) return;
    }
    assert(begin < end);
    if (begin + 1 == end) {
        out.push_back(indices[begin]);
        return;
    }

    const size_t mid = begin + (end - begin) / 2;
    bool dummy = false;

    FfFeasibleSet fa = current;
    for (size_t i = begin; i < mid; ++i) {
        fa = FfFeasibleSet::intersect(fa, memory_[indices[i]].reason_set, p, dummy);
    }
    const size_t old_out = out.size();
    quickxplain(fa, p, excluded_val, indices, mid, end, out);

    FfFeasibleSet fb = current;
    for (size_t i = old_out; i < out.size(); ++i) {
        fb = FfFeasibleSet::intersect(fb, memory_[out[i]].reason_set, p, dummy);
    }
    quickxplain(fb, p, excluded_val, indices, begin, mid, out);
}

void FfFeasibleSetDB::get_conflict_reasons(VariableId x,
                                           const BigInt& p,
                                           const BigInt* excluded_val,
                                           PriorityFn priority_fn,
                                           std::vector<VariableId>& out_core) const {
    std::vector<uint32_t> reason_indices;
    uint32_t idx = get_index(x);
    while (idx != 0) {
        reason_indices.push_back(idx);
        idx = memory_[idx].prev;
    }
    if (reason_indices.empty()) return;

    std::sort(reason_indices.begin(), reason_indices.end(), [&](uint32_t a, uint32_t b) {
        Priority pa = priority_fn(memory_[a].reason);
        Priority pb = priority_fn(memory_[b].reason);
        if (pa.max_degree != pb.max_degree) return pa.max_degree < pb.max_degree;
        return pa.max_level < pb.max_level;
    });

    std::vector<uint32_t> minimal;
    quickxplain(FfFeasibleSet::full(), p, excluded_val, reason_indices, 0, reason_indices.size(), minimal);

    std::unordered_set<VariableId> seen;
    for (uint32_t ri : minimal) {
        const VariableId rv = memory_[ri].reason;
        if (rv != kNullVar && seen.insert(rv).second) {
            out_core.push_back(rv);
        }
    }
}

} // namespace helix::mcsat
