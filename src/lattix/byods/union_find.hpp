#pragma once

#include "lattix/byods/ds_concepts.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::byods {

// ---------------------------------------------------------------------------
// UnionFind<T>: Path-compressed Union-Find with union-by-rank and circular
// per-class element links (faithfully porting Rust Ascent's uf.rs).
// ---------------------------------------------------------------------------
template <typename T>
class UnionFind {
public:
    struct Elem {
        std::size_t next;
        std::size_t parent;
        std::size_t rank;
        T value;
    };

    UnionFind() = default;

    std::pair<bool, std::size_t> add(const T& item) {
        auto it = items_.find(item);
        if (it != items_.end()) {
            std::size_t root = find(it->second);
            it->second = root;
            return {false, root};
        }
        std::size_t id = elems_.size();
        elems_.push_back(Elem{id, id, 0, item});
        items_.emplace(item, id);
        return {true, id};
    }

    std::pair<bool, std::size_t> add(T&& item) {
        auto it = items_.find(item);
        if (it != items_.end()) {
            std::size_t root = find(it->second);
            it->second = root;
            return {false, root};
        }
        std::size_t id = elems_.size();
        T copy = item;
        elems_.push_back(Elem{id, id, 0, std::move(copy)});
        items_.emplace(std::move(item), id);
        return {true, id};
    }

    // Mutable path-halving find.
    [[nodiscard]] std::size_t find(std::size_t id) noexcept {
        while (elems_[id].parent != id) {
            std::size_t p = elems_[id].parent;
            std::size_t gp = elems_[p].parent;
            elems_[id].parent = gp;
            id = gp;
        }
        return id;
    }

    // Pure const read-only find (100% thread-safe for concurrent readers).
    [[nodiscard]] std::size_t find_const(std::size_t id) const noexcept {
        while (elems_[id].parent != id) {
            id = elems_[id].parent;
        }
        return id;
    }

    [[nodiscard]] std::optional<std::size_t> find_item(const T& item) const {
        auto it = items_.find(item);
        if (it == items_.end()) return std::nullopt;
        return find_const(it->second);
    }

    [[nodiscard]] std::optional<std::size_t> find_item_mut(const T& item) {
        auto it = items_.find(item);
        if (it == items_.end()) return std::nullopt;
        std::size_t root = find(it->second);
        it->second = root;
        return root;
    }

    std::pair<bool, std::size_t> union_ids(std::size_t x, std::size_t y) noexcept {
        std::size_t rx = find(x);
        std::size_t ry = find(y);
        if (rx == ry) return {false, rx};
        if (elems_[rx].rank < elems_[ry].rank) {
            std::swap(rx, ry);
        }
        std::swap(elems_[rx].next, elems_[ry].next);
        elems_[ry].parent = rx;
        if (elems_[rx].rank == elems_[ry].rank) {
            ++elems_[rx].rank;
        }
        return {true, rx};
    }

    std::pair<bool, std::size_t> union_add(const T& x, const T& y) {
        auto [x_new, x_id] = add(x);
        auto [y_new, y_id] = add(y);
        auto [merged, root] = union_ids(x_id, y_id);
        return {x_new || y_new || merged, root};
    }

    [[nodiscard]] bool same_set(const T& x, const T& y) const {
        auto rx = find_item(x);
        if (!rx.has_value()) return false;
        auto ry = find_item(y);
        return ry.has_value() && *rx == *ry;
    }

    [[nodiscard]] const T& value_of(std::size_t id) const noexcept { return elems_[id].value; }

    template <typename Fn>
    void for_each_in_class(std::size_t id, Fn&& fn) const {
        std::size_t cur = id;
        do {
            fn(elems_[cur].value);
            cur = elems_[cur].next;
        } while (cur != id);
    }

    [[nodiscard]] std::size_t len() const noexcept { return elems_.size(); }
    [[nodiscard]] bool empty() const noexcept { return elems_.empty(); }

    void clear() {
        elems_.clear();
        items_.clear();
    }

private:
    std::vector<Elem> elems_;
    detail::ByodsMap<T, std::size_t> items_;
};

// ---------------------------------------------------------------------------
// EqRel<T>: Equivalence relation backing store (faithfully porting union_find.rs).
// Maintains disjoint equivalence class sets with small-to-large merging and
// path-compressed set subsumption pointers.
// All `const` query methods are strictly read-only (thread-safe for parallel reads).
// ---------------------------------------------------------------------------
template <typename T>
class EqRel {
public:
    using SetType = detail::ByodsSet<T>;

    EqRel() = default;

    EqRel(const EqRel& other)
        : sets_(other.sets_), parent_(other.parent_), elem_ids_(other.elem_ids_) {}

    EqRel& operator=(const EqRel& other) {
        if (this != &other) {
            sets_ = other.sets_;
            parent_ = other.parent_;
            elem_ids_ = other.elem_ids_;
            use_dense_ = false;
            dense_dom_.clear();
        }
        return *this;
    }

    EqRel(EqRel&&) noexcept = default;
    EqRel& operator=(EqRel&&) noexcept = default;

    // Compresses all element->class mappings and builds an L2-resident flat array
    // `dense_dom_[elem - min]` for O(1) 1-load `contains`/`set_of` on frozen snapshots.
    void freeze_dense_index() {
        for (auto& [k, id] : elem_ids_) {
            (void)k;
            id = get_dominant_id_update(id);
        }
        use_dense_ = false;
        dense_dom_.clear();
        if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>) {
            if (elem_ids_.empty()) return;
            T lo = std::numeric_limits<T>::max();
            T hi = std::numeric_limits<T>::min();
            for (const auto& [k, id] : elem_ids_) {
                (void)id;
                if (k < lo) lo = k;
                if (k > hi) hi = k;
            }
            uint64_t span = 0;
            if constexpr (std::is_signed_v<T>) {
                using U = std::make_unsigned_t<T>;
                span = static_cast<uint64_t>(static_cast<U>(hi) - static_cast<U>(lo));
            } else {
                span = static_cast<uint64_t>(hi - lo);
            }
            const uint64_t limit = std::max<uint64_t>(131072ULL, elem_ids_.size() * 4ULL);
            if (span <= limit && sets_.size() < static_cast<std::size_t>(UINT32_MAX)) {
                dense_min_ = lo;
                dense_dom_.assign(static_cast<std::size_t>(span + 1), UINT32_MAX);
                for (const auto& [k, id] : elem_ids_) {
                    std::size_t idx = dense_offset(k);
                    dense_dom_[idx] = static_cast<uint32_t>(id);
                }
                use_dense_ = true;
            }
        }
    }

    [[nodiscard]] std::size_t get_dominant_id(std::size_t id) const noexcept {
        while (parent_[id] != id) {
            id = parent_[id];
        }
        return id;
    }

    [[nodiscard]] std::size_t get_dominant_id_update(std::size_t id) noexcept {
        while (parent_[id] != id) {
            parent_[id] = parent_[parent_[id]];
            id = parent_[id];
        }
        return id;
    }

    [[nodiscard]] std::optional<std::size_t> elem_set(const T& elem) const {
        if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>) {
            if (use_dense_) {
                if (elem < dense_min_) return std::nullopt;
                const uint64_t off = dense_offset_u64(elem);
                if (off >= dense_dom_.size()) return std::nullopt;
                const uint32_t dom = dense_dom_[static_cast<std::size_t>(off)];
                if (dom == UINT32_MAX) return std::nullopt;
                return static_cast<std::size_t>(dom);
            }
        }
        const auto* id = elem_ids_.get_ptr(elem);
        if (!id) return std::nullopt;
        return get_dominant_id(*id);
    }

    [[nodiscard]] std::optional<std::size_t> elem_set_update(const T& elem) {
        auto it = elem_ids_.find(elem);
        if (it == elem_ids_.end()) return std::nullopt;
        std::size_t dom = get_dominant_id_update(it->second);
        it->second = dom;
        return dom;
    }

    bool add(const T& x, const T& y) {
        use_dense_ = false;
        auto x_set = elem_set_update(x);
        auto y_set = elem_set_update(y);

        if (!x_set.has_value() && !y_set.has_value()) {
            std::size_t id = sets_.size();
            sets_.emplace_back();
            parent_.push_back(id);
            sets_[id].insert(x);
            elem_ids_.emplace(x, id);
            if (!(x == y)) {
                sets_[id].insert(y);
                elem_ids_.emplace(y, id);
            }
            return true;
        }
        if (!x_set.has_value() && y_set.has_value()) {
            sets_[*y_set].insert(x);
            elem_ids_.emplace(x, *y_set);
            return true;
        }
        if (x_set.has_value() && !y_set.has_value()) {
            sets_[*x_set].insert(y);
            elem_ids_.emplace(y, *x_set);
            return true;
        }
        if (*x_set != *y_set) {
            std::size_t xs = *x_set;
            std::size_t ys = *y_set;
            if (sets_[xs].size() < sets_[ys].size()) {
                std::swap(sets_[xs], sets_[ys]);
            }
            sets_[xs].reserve(sets_[xs].size() + sets_[ys].size());
            for (const auto& elem : sets_[ys]) {
                sets_[xs].insert_unique_unchecked(elem);
            }
            SetType{}.swap(sets_[ys]);
            parent_[ys] = xs;
            return true;
        }
        return false;
    }

    [[nodiscard]] const SetType* set_of(const T& x) const {
        auto s = elem_set(x);
        if (!s.has_value()) return nullptr;
        return &sets_[*s];
    }

    [[nodiscard]] bool contains(const T& x, const T& y) const {
        if constexpr (std::is_integral_v<T> && !std::is_same_v<T, bool>) {
            if (use_dense_) {
                if (x < dense_min_) return false;
                const uint64_t dx = dense_offset_u64(x);
                if (dx >= dense_dom_.size()) return false;
                const uint32_t sx = dense_dom_[static_cast<std::size_t>(dx)];
                if (sx == UINT32_MAX) return false;
                if (x == y) return true;
                if (y < dense_min_) return false;
                const uint64_t dy = dense_offset_u64(y);
                if (dy >= dense_dom_.size()) return false;
                return sx == dense_dom_[static_cast<std::size_t>(dy)];
            }
        }
        auto sx = elem_set(x);
        if (!sx.has_value()) return false;
        if (x == y) return true;
        auto sy = elem_set(y);
        return sy.has_value() && *sx == *sy;
    }

    [[nodiscard]] const T* representative(const T& x) const {
        const SetType* s = set_of(x);
        if (!s || s->empty()) return nullptr;
        return &(*s->begin());
    }

    bool combine(const EqRel<T>& other) {
        bool changed = false;
        for (const auto& s : other.sets_) {
            if (s.empty()) continue;
            auto it = s.begin();
            const T& repr = *it;
            ++it;
            if (it == s.end()) {
                changed |= add(repr, repr);
            } else {
                for (; it != s.end(); ++it) {
                    changed |= add(repr, *it);
                }
            }
        }
        return changed;
    }

    bool combine(EqRel<T>&& other) {
        if (empty()) {
            *this = std::move(other);
            return !empty();
        }
        bool changed = combine(static_cast<const EqRel<T>&>(other));
        other.clear();
        return changed;
    }

    [[nodiscard]] bool has_any_new_from(const EqRel<T>& other) const {
        for (const auto& s : other.sets_) {
            if (s.empty()) continue;
            auto it = s.begin();
            const T& repr = *it;
            auto r_set = elem_set(repr);
            if (!r_set.has_value()) return true;
            for (++it; it != s.end(); ++it) {
                auto e_set = elem_set(*it);
                if (!e_set.has_value() || *e_set != *r_set) return true;
            }
        }
        return false;
    }

    template <typename Fn>
    void for_each_pair(Fn&& fn) const {
        for (const auto& s : sets_) {
            if (s.empty()) continue;
            for (const auto& x : s) {
                for (const auto& y : s) {
                    fn(x, y);
                }
            }
        }
    }

    [[nodiscard]] std::size_t count_exact() const noexcept {
        std::size_t total = 0;
        for (const auto& s : sets_) {
            std::size_t n = s.size();
            total += n * n;
        }
        return total;
    }

    [[nodiscard]] std::size_t num_elements() const noexcept { return elem_ids_.size(); }

    [[nodiscard]] std::size_t num_classes() const noexcept {
        std::size_t c = 0;
        for (const auto& s : sets_) {
            if (!s.empty()) ++c;
        }
        return c;
    }

    [[nodiscard]] bool empty() const noexcept { return elem_ids_.empty(); }

    void clear() {
        sets_.clear();
        parent_.clear();
        elem_ids_.clear();
        dense_dom_.clear();
        use_dense_ = false;
    }

    [[nodiscard]] const std::vector<SetType>& sets() const noexcept { return sets_; }
    [[nodiscard]] const detail::ByodsMap<T, std::size_t>& elem_ids() const noexcept {
        return elem_ids_;
    }

private:
    [[nodiscard]] uint64_t dense_offset_u64(const T& k) const noexcept {
        if constexpr (std::is_signed_v<T>) {
            using U = std::make_unsigned_t<T>;
            return static_cast<uint64_t>(static_cast<U>(k) - static_cast<U>(dense_min_));
        } else {
            return static_cast<uint64_t>(k - dense_min_);
        }
    }

    [[nodiscard]] std::size_t dense_offset(const T& k) const noexcept {
        return static_cast<std::size_t>(dense_offset_u64(k));
    }

    std::vector<SetType> sets_;
    std::vector<std::size_t> parent_;
    detail::ByodsMap<T, std::size_t> elem_ids_;
    std::vector<uint32_t> dense_dom_;
    T dense_min_{};
    bool use_dense_ = false;
};

// ---------------------------------------------------------------------------
// EqRelSnapshot<T>: Immutable (old, combined) snapshot representing exact
// set difference `combined \ old` (faithfully porting eqrel_ind.rs).
// Invariant: old <= combined (every class in old is a subset of a class in combined).
// ---------------------------------------------------------------------------
template <typename T>
struct EqRelSnapshot {
    const EqRel<T>* old_rel = nullptr;
    const EqRel<T>* combined_rel = nullptr;

    [[nodiscard]] bool is_trivially_empty() const noexcept {
        if (!combined_rel || combined_rel->empty()) return true;
        if (old_rel == combined_rel) return true;
        return false;
    }

    [[nodiscard]] bool contains_added(const T& x, const T& y) const {
        if (is_trivially_empty()) return false;
        if (!combined_rel->contains(x, y)) return false;
        if (old_rel && old_rel->contains(x, y)) return false;
        return true;
    }

    template <typename Fn>
    void for_each_added_for(const T& x, Fn&& fn) const {
        if (is_trivially_empty()) return;
        const auto* cset = combined_rel->set_of(x);
        if (!cset) return;
        const auto* oset = old_rel ? old_rel->set_of(x) : nullptr;
        // O(1) subset-cardinality skip: old <= combined => |oset| == |cset| iff oset == cset.
        if (oset && oset->size() == cset->size()) return;
        if (!oset) {
            for (const auto& y : *cset) {
                fn(y);
            }
        } else {
            for (const auto& y : *cset) {
                if (!oset->contains(y)) {
                    fn(y);
                }
            }
        }
    }

    [[nodiscard]] bool has_added_for(const T& x) const {
        if (is_trivially_empty()) return false;
        const auto* cset = combined_rel->set_of(x);
        if (!cset || cset->empty()) return false;
        const auto* oset = old_rel ? old_rel->set_of(x) : nullptr;
        return !oset || oset->size() < cset->size();
    }

    template <typename Fn>
    void for_each_all_added(Fn&& fn) const {
        if (is_trivially_empty()) return;
        for (const auto& cset : combined_rel->sets()) {
            if (cset.empty()) continue;
            if (old_rel && !old_rel->empty()) {
                const auto* probe_old = old_rel->set_of(*cset.begin());
                if (probe_old && probe_old->size() == cset.size()) continue;
            }
            for (const auto& x : cset) {
                const auto* oset = old_rel ? old_rel->set_of(x) : nullptr;
                if (!oset) {
                    for (const auto& y : cset) {
                        fn(x, y);
                    }
                } else {
                    if (oset->size() == cset.size()) continue;
                    for (const auto& y : cset) {
                        if (!oset->contains(y)) {
                            fn(x, y);
                        }
                    }
                }
            }
        }
    }

    [[nodiscard]] std::size_t count_exact() const noexcept {
        if (is_trivially_empty()) return 0;
        std::size_t c = combined_rel->count_exact();
        std::size_t o = old_rel ? old_rel->count_exact() : 0;
        return c - o;
    }

    [[nodiscard]] bool empty() const noexcept {
        return count_exact() == 0;
    }
};

// ---------------------------------------------------------------------------
// EqRelDeltaState<T>: Incremental (total, delta, new) equivalence relation
// manager using CoW shared_ptr snapshots.
// ---------------------------------------------------------------------------
template <typename T>
class EqRelDeltaState {
public:
    EqRelDeltaState()
        : total_(std::make_shared<EqRel<T>>()),
          combined_(total_) {}

    bool insert(const T& x, const T& y) {
        if (combined_->contains(x, y)) return false;
        return new_.add(x, y);
    }

    void prepare_scc() {
        if (!new_.empty()) {
            apply_new_into_combined();
        }
        total_ = std::make_shared<EqRel<T>>();
    }

    bool merge_delta() {
        total_ = combined_;
        if (new_.empty()) {
            return false;
        }
        if (!total_->has_any_new_from(new_)) {
            new_.clear();
            return false;
        }
        auto next_combined = std::make_shared<EqRel<T>>(*total_);
        next_combined->combine(std::move(new_));
        next_combined->freeze_dense_index();
        new_.clear();
        combined_ = std::move(next_combined);
        return combined_->count_exact() > total_->count_exact();
    }

    bool merge_delta_with_batch(EqRel<T>&& batch) {
        total_ = combined_;
        if (!new_.empty()) {
            batch.combine(std::move(new_));
            new_.clear();
        }
        if (batch.empty() || !total_->has_any_new_from(batch)) {
            return false;
        }
        auto next_combined = std::make_shared<EqRel<T>>(*total_);
        next_combined->combine(std::move(batch));
        next_combined->freeze_dense_index();
        combined_ = std::move(next_combined);
        return combined_->count_exact() > total_->count_exact();
    }

    void update_indices() {
        if (!new_.empty()) {
            apply_new_into_combined();
        }
        total_ = combined_;
    }

    [[nodiscard]] EqRelSnapshot<T> total_snapshot() const noexcept {
        return EqRelSnapshot<T>{nullptr, total_.get()};
    }

    [[nodiscard]] EqRelSnapshot<T> delta_snapshot() const noexcept {
        return EqRelSnapshot<T>{total_.get(), combined_.get()};
    }

    [[nodiscard]] EqRelSnapshot<T> combined_snapshot() const noexcept {
        return EqRelSnapshot<T>{nullptr, combined_.get()};
    }

    [[nodiscard]] bool contains(const T& x, const T& y) const {
        return combined_->contains(x, y);
    }

    [[nodiscard]] std::size_t len() const noexcept { return combined_->count_exact(); }
    [[nodiscard]] bool empty() const noexcept { return combined_->empty(); }
    [[nodiscard]] bool delta_empty() const noexcept { return delta_snapshot().empty(); }
    [[nodiscard]] bool new_empty() const noexcept { return new_.empty(); }

    [[nodiscard]] const EqRel<T>& combined_eqrel() const noexcept { return *combined_; }
    [[nodiscard]] const EqRel<T>& total_eqrel() const noexcept { return *total_; }
    [[nodiscard]] const EqRel<T>& new_eqrel() const noexcept { return new_; }

    void clear() {
        total_ = std::make_shared<EqRel<T>>();
        combined_ = total_;
        new_.clear();
    }

private:
    void apply_new_into_combined() {
        if (!combined_->has_any_new_from(new_)) {
            new_.clear();
            return;
        }
        if (combined_.use_count() == 1) {
            combined_->combine(std::move(new_));
            combined_->freeze_dense_index();
        } else {
            auto next = std::make_shared<EqRel<T>>(*combined_);
            next->combine(std::move(new_));
            next->freeze_dense_index();
            combined_ = std::move(next);
        }
        new_.clear();
    }

    std::shared_ptr<EqRel<T>> total_;
    std::shared_ptr<EqRel<T>> combined_;
    EqRel<T> new_;
};

} // namespace lattix::byods
