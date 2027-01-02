#pragma once

#include "lattix/core/extract.hpp"
#include "lattix/core/flat_hash.hpp"
#include "lattix/core/hash.hpp"
#include "lattix/core/thread_pool.hpp"
#include "lattix/lattice/lattice.hpp"

#include <array>
#include <concepts>
#include <cstddef>
#include <iterator>
#include <mutex>
#include <span>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix {

// ============================================================================
// C++20 Relation Index Concepts (port of Rust Ascent's RelIndex* traits)
// ============================================================================
template <typename T>
concept RelIndexRead = requires(const T& idx, const typename T::key_type& k) {
    typename T::key_type;
    typename T::value_type;
    { idx.index_get(k) };
    { idx.len_estimate() } -> std::convertible_to<size_t>;
    { idx.is_empty() } -> std::convertible_to<bool>;
};

template <typename T>
concept RelIndexReadAll = requires(const T& idx) {
    typename T::key_type;
    typename T::value_type;
    { idx.iter_all() };
};

template <typename T>
concept RelFullIndexRead = requires(const T& idx, const typename T::key_type& k) {
    typename T::key_type;
    { idx.contains_key(k) } -> std::convertible_to<bool>;
};

template <typename T>
concept RelIndexWrite = requires(T& idx, typename T::key_type k, typename T::value_type v) {
    typename T::key_type;
    typename T::value_type;
    { idx.index_insert(std::move(k), std::move(v)) };
};

template <typename T>
concept RelFullIndexWrite = requires(T& idx, const typename T::key_type& k, typename T::value_type v) {
    typename T::key_type;
    typename T::value_type;
    { idx.insert_if_not_present(k, std::move(v)) } -> std::convertible_to<bool>;
};

template <typename T>
concept RelIndexMerge = requires(T& a, T& b, T& c) {
    { T::move_index_contents(a, b) } -> std::same_as<void>;
    { T::merge_delta_to_total_new_to_delta(a, b, c) } -> std::same_as<void>;
};

template <typename T, typename Rel>
concept ToRelIndex = requires(const T& ct, T& mt, const Rel& crel, Rel& mrel) {
    { ct.to_rel_index(crel) };
    { mt.to_rel_index_write(mrel) };
};

template <typename T>
concept Freezable = requires(T& x) {
    { x.freeze() };
    { x.unfreeze() };
};

// ============================================================================
// Lightweight Zero-Allocation Ranges for Index Lookups
// ============================================================================
template <typename V>
class SingleValueRange {
public:
    using value_type = V;
    using iterator = const V*;
    using const_iterator = const V*;

    constexpr SingleValueRange() noexcept = default;
    constexpr explicit SingleValueRange(const V* ptr) noexcept : ptr_(ptr) {}

    [[nodiscard]] constexpr const_iterator begin() const noexcept { return ptr_; }
    [[nodiscard]] constexpr const_iterator end() const noexcept { return ptr_ ? ptr_ + 1 : nullptr; }
    [[nodiscard]] constexpr bool empty() const noexcept { return ptr_ == nullptr; }
    [[nodiscard]] constexpr size_t size() const noexcept { return ptr_ ? 1 : 0; }
    [[nodiscard]] constexpr explicit operator bool() const noexcept { return ptr_ != nullptr; }

private:
    const V* ptr_ = nullptr;
};

template <typename V>
class SpanRange {
public:
    using value_type = V;
    using iterator = const V*;
    using const_iterator = const V*;

    constexpr SpanRange() noexcept = default;
    constexpr SpanRange(const V* data, size_t n) noexcept : data_(data), size_(n) {}
    constexpr explicit SpanRange(std::span<const V> s) noexcept : data_(s.data()), size_(s.size()) {}

    [[nodiscard]] constexpr const_iterator begin() const noexcept { return data_; }
    [[nodiscard]] constexpr const_iterator end() const noexcept { return data_ + size_; }
    [[nodiscard]] constexpr bool empty() const noexcept { return size_ == 0; }
    [[nodiscard]] constexpr size_t size() const noexcept { return size_; }
    [[nodiscard]] constexpr explicit operator bool() const noexcept { return size_ != 0; }

private:
    const V* data_ = nullptr;
    size_t size_ = 0;
};

// Chains two arbitrary forward ranges R1 and R2 into a single lazy view.
template <typename R1, typename R2>
class CombinedRange {
public:
    using It1 = decltype(std::declval<const R1&>().begin());
    using End1 = decltype(std::declval<const R1&>().end());
    using It2 = decltype(std::declval<const R2&>().begin());
    using End2 = decltype(std::declval<const R2&>().end());
    using Reference = decltype(*std::declval<It1&>());
    using ValueT = std::remove_cvref_t<Reference>;

    class Iterator {
    public:
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = ValueT;
        using reference = Reference;

        Iterator() = default;
        Iterator(It1 it1, End1 end1, It2 it2, End2 end2, bool in_second)
            : it1_(it1), end1_(end1), it2_(it2), end2_(end2), in_second_(in_second) {
            if (!in_second_ && it1_ == end1_) {
                in_second_ = true;
            }
        }

        [[nodiscard]] reference operator*() const {
            return in_second_ ? *it2_ : *it1_;
        }

        Iterator& operator++() {
            if (!in_second_) {
                ++it1_;
                if (it1_ == end1_) {
                    in_second_ = true;
                }
            } else {
                ++it2_;
            }
            return *this;
        }

        Iterator operator++(int) {
            Iterator tmp = *this;
            ++(*this);
            return tmp;
        }

        [[nodiscard]] bool operator==(const Iterator& other) const {
            if (in_second_ != other.in_second_) return false;
            return in_second_ ? (it2_ == other.it2_) : (it1_ == other.it1_);
        }

    private:
        It1 it1_{};
        End1 end1_{};
        It2 it2_{};
        End2 end2_{};
        bool in_second_ = true;
    };

    using iterator = Iterator;
    using const_iterator = Iterator;

    CombinedRange(R1 r1, R2 r2) : r1_(std::move(r1)), r2_(std::move(r2)) {}

    [[nodiscard]] Iterator begin() const {
        return Iterator(r1_.begin(), r1_.end(), r2_.begin(), r2_.end(), false);
    }

    [[nodiscard]] Iterator end() const {
        return Iterator(r1_.end(), r1_.end(), r2_.end(), r2_.end(), true);
    }

    [[nodiscard]] bool empty() const { return r1_.empty() && r2_.empty(); }
    [[nodiscard]] explicit operator bool() const { return !empty(); }

private:
    R1 r1_;
    R2 r2_;
};

// ============================================================================
// RelIndex<K, V>: Multi-map index K -> chunked list of V
// ============================================================================
template <typename K, typename V = size_t, typename Hasher = TupleHash, typename KeyEq = TransparentEqual>
class RelIndex {
public:
    using key_type = K;
    using value_type = V;
    using map_type = ChunkedMultiMap<K, V, Hasher, KeyEq>;
    using range_type = typename map_type::ValueRange;
    using all_range_type = typename map_type::AllRange;

    RelIndex() = default;

    template <typename KeyLike>
    [[nodiscard]] range_type index_get(const KeyLike& key) const noexcept {
        return map_.get(key);
    }

    [[nodiscard]] all_range_type iter_all() const noexcept { return map_.iter_all(); }
    [[nodiscard]] size_t len_estimate() const noexcept { return map_.key_count(); }
    [[nodiscard]] size_t key_count() const noexcept { return map_.key_count(); }
    [[nodiscard]] size_t size() const noexcept { return map_.size(); }
    [[nodiscard]] bool is_empty() const noexcept { return map_.empty(); }
    [[nodiscard]] bool empty() const noexcept { return map_.empty(); }

    void clear() noexcept { map_.clear(); }
    void reserve(size_t n) { map_.reserve_keys(n); }
    void swap(RelIndex& other) noexcept { map_.swap(other.map_); }

    void index_insert(const K& key, const V& value) { map_.insert(key, value); }
    void index_insert(K&& key, V&& value) { map_.insert(std::move(key), std::move(value)); }
    void index_insert(const K& key, V&& value) { map_.insert(key, std::move(value)); }
    void index_insert(K&& key, const V& value) { map_.insert(std::move(key), value); }

    template <typename KeyArg, typename... VArgs>
    void emplace(KeyArg&& key, VArgs&&... args) {
        map_.emplace(std::forward<KeyArg>(key), std::forward<VArgs>(args)...);
    }

    void freeze() noexcept {}
    void unfreeze() noexcept {}

    static void move_index_contents(RelIndex& from, RelIndex& to) {
        to.map_.merge_from(from.map_);
    }

    static void merge_delta_to_total_new_to_delta(
        RelIndex& new_idx, RelIndex& delta_idx, RelIndex& total_idx) {
        move_index_contents(delta_idx, total_idx);
        delta_idx.swap(new_idx);
        new_idx.clear();
    }

private:
    map_type map_;
};

// ============================================================================
// RelFullIndex<K, V>: Full-tuple unique key index K -> V (default V = size_t)
// ============================================================================
template <typename K, typename V = size_t, typename Hasher = TupleHash, typename KeyEq = TransparentEqual>
class RelFullIndex {
public:
    using key_type = K;
    using value_type = V;
    using map_type = FlatHashMap<K, V, Hasher, KeyEq>;

    class AllIterator {
    public:
        using MapIter = typename map_type::const_iterator;
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = std::pair<const K&, SingleValueRange<V>>;

        AllIterator() = default;
        explicit AllIterator(MapIter it) : it_(it) {}

        [[nodiscard]] value_type operator*() const noexcept {
            return {it_->first, SingleValueRange<V>(std::addressof(it_->second))};
        }

        AllIterator& operator++() noexcept {
            ++it_;
            return *this;
        }
        AllIterator operator++(int) noexcept {
            AllIterator tmp = *this;
            ++(*this);
            return tmp;
        }
        [[nodiscard]] bool operator==(const AllIterator& other) const noexcept {
            return it_ == other.it_;
        }

    private:
        MapIter it_{};
    };

    class AllRange {
    public:
        using iterator = AllIterator;
        using const_iterator = AllIterator;

        explicit AllRange(const map_type* map) noexcept : map_(map) {}
        [[nodiscard]] AllIterator begin() const noexcept { return AllIterator(map_->begin()); }
        [[nodiscard]] AllIterator end() const noexcept { return AllIterator(map_->end()); }
        [[nodiscard]] bool empty() const noexcept { return map_->empty(); }
        [[nodiscard]] size_t size() const noexcept { return map_->size(); }

    private:
        const map_type* map_;
    };

    RelFullIndex() = default;

    template <typename KeyLike>
    [[nodiscard]] bool contains_key(const KeyLike& key) const noexcept {
        return map_.contains(key);
    }

    template <typename KeyLike>
    [[nodiscard]] const V* get(const KeyLike& key) const noexcept {
        return map_.get_ptr(key);
    }

    template <typename KeyLike>
    [[nodiscard]] V* get_mut(const KeyLike& key) noexcept {
        return map_.get_ptr(key);
    }

    template <typename KeyLike>
    [[nodiscard]] SingleValueRange<V> index_get(const KeyLike& key) const noexcept {
        return SingleValueRange<V>(map_.get_ptr(key));
    }

    [[nodiscard]] AllRange iter_all() const noexcept { return AllRange(&map_); }
    [[nodiscard]] size_t len_estimate() const noexcept { return map_.size(); }
    [[nodiscard]] size_t size() const noexcept { return map_.size(); }
    [[nodiscard]] bool is_empty() const noexcept { return map_.empty(); }
    [[nodiscard]] bool empty() const noexcept { return map_.empty(); }

    void clear() noexcept { map_.clear(); }
    void reserve(size_t n) { map_.reserve(n); }
    void swap(RelFullIndex& other) noexcept { map_.swap(other.map_); }

    bool insert_if_not_present(const K& key, V value = V{}) {
        auto [it, inserted] = map_.try_emplace(key, std::move(value));
        (void)it;
        return inserted;
    }

    bool insert_if_not_present(K&& key, V value = V{}) {
        auto [it, inserted] = map_.try_emplace(std::move(key), std::move(value));
        (void)it;
        return inserted;
    }

    void index_insert(const K& key, V value = V{}) {
        map_.insert_or_assign(key, std::move(value));
    }

    void index_insert(K&& key, V value = V{}) {
        map_.insert_or_assign(std::move(key), std::move(value));
    }

    void freeze() noexcept {}
    void unfreeze() noexcept {}

    [[nodiscard]] auto begin() const noexcept { return map_.begin(); }
    [[nodiscard]] auto end() const noexcept { return map_.end(); }

    static void move_index_contents(RelFullIndex& from, RelFullIndex& to) {
        if (from.empty()) return;
        if (to.empty()) {
            to.swap(from);
            return;
        }
        if (from.size() > to.size()) {
            to.swap(from);
        }
        to.map_.reserve(to.size() + from.size());
        for (auto& [k, v] : from.map_) {
            to.map_.try_emplace(std::move(k), std::move(v));
        }
        from.clear();
    }

    static void merge_delta_to_total_new_to_delta(
        RelFullIndex& new_idx, RelFullIndex& delta_idx, RelFullIndex& total_idx) {
        move_index_contents(delta_idx, total_idx);
        delta_idx.swap(new_idx);
        new_idx.clear();
    }

private:
    map_type map_;
};

// ============================================================================
// RelNoIndex<V>: Flat unindexed scan list (key = std::tuple<>)
// ============================================================================
template <typename V = size_t>
class RelNoIndex {
public:
    using key_type = std::tuple<>;
    using value_type = V;

    class AllIterator {
    public:
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = std::pair<std::tuple<>, SpanRange<V>>;

        AllIterator() noexcept = default;
        AllIterator(const std::vector<V>* vec, bool at_end) noexcept
            : vec_(vec), at_end_(at_end) {}

        [[nodiscard]] value_type operator*() const noexcept {
            return {std::tuple<>{}, SpanRange<V>(vec_->data(), vec_->size())};
        }

        AllIterator& operator++() noexcept {
            at_end_ = true;
            return *this;
        }
        AllIterator operator++(int) noexcept {
            AllIterator tmp = *this;
            at_end_ = true;
            return tmp;
        }
        [[nodiscard]] bool operator==(const AllIterator& other) const noexcept {
            return at_end_ == other.at_end_;
        }

    private:
        const std::vector<V>* vec_ = nullptr;
        bool at_end_ = true;
    };

    class AllRange {
    public:
        using iterator = AllIterator;
        using const_iterator = AllIterator;

        explicit AllRange(const std::vector<V>* vec) noexcept : vec_(vec) {}
        [[nodiscard]] AllIterator begin() const noexcept {
            return AllIterator(vec_, vec_->empty());
        }
        [[nodiscard]] AllIterator end() const noexcept {
            return AllIterator(vec_, true);
        }
        [[nodiscard]] bool empty() const noexcept { return vec_->empty(); }

    private:
        const std::vector<V>* vec_;
    };

    RelNoIndex() = default;

    [[nodiscard]] SpanRange<V> index_get(const std::tuple<>& = {}) const noexcept {
        return SpanRange<V>(vec_.data(), vec_.size());
    }

    [[nodiscard]] AllRange iter_all() const noexcept { return AllRange(&vec_); }
    [[nodiscard]] size_t len_estimate() const noexcept { return vec_.empty() ? 0 : 1; }
    [[nodiscard]] size_t size() const noexcept { return vec_.size(); }
    [[nodiscard]] bool is_empty() const noexcept { return vec_.empty(); }
    [[nodiscard]] bool empty() const noexcept { return vec_.empty(); }

    void clear() noexcept { vec_.clear(); }
    void reserve(size_t n) { vec_.reserve(n); }
    void swap(RelNoIndex& other) noexcept { vec_.swap(other.vec_); }

    void index_insert(std::tuple<>, const V& v) { vec_.push_back(v); }
    void index_insert(std::tuple<>, V&& v) { vec_.push_back(std::move(v)); }
    void index_insert(const V& v) { vec_.push_back(v); }
    void index_insert(V&& v) { vec_.push_back(std::move(v)); }
    void push_back(const V& v) { vec_.push_back(v); }
    void push_back(V&& v) { vec_.push_back(std::move(v)); }

    [[nodiscard]] const V* data() const noexcept { return vec_.data(); }
    [[nodiscard]] const std::vector<V>& values() const noexcept { return vec_; }
    [[nodiscard]] auto begin() const noexcept { return vec_.begin(); }
    [[nodiscard]] auto end() const noexcept { return vec_.end(); }
    [[nodiscard]] const V& operator[](size_t i) const noexcept { return vec_[i]; }

    void freeze() noexcept {}
    void unfreeze() noexcept {}

    static void move_index_contents(RelNoIndex& from, RelNoIndex& to) {
        if (from.empty()) return;
        if (to.empty()) {
            to.swap(from);
            return;
        }
        to.vec_.reserve(to.vec_.size() + from.vec_.size());
        for (auto& elem : from.vec_) {
            to.vec_.push_back(std::move(elem));
        }
        from.clear();
    }

    static void merge_delta_to_total_new_to_delta(
        RelNoIndex& new_idx, RelNoIndex& delta_idx, RelNoIndex& total_idx) {
        move_index_contents(delta_idx, total_idx);
        delta_idx.swap(new_idx);
        new_idx.clear();
    }

private:
    std::vector<V> vec_;
};

// ============================================================================
// RelIndexCombined<Ind1, Ind2>: Chained view over (Total + Delta) indices
// ============================================================================
template <typename Ind1, typename Ind2>
class RelIndexCombined {
public:
    using key_type = typename Ind1::key_type;
    using value_type = typename Ind1::value_type;

    RelIndexCombined(const Ind1& a, const Ind2& b) noexcept : ind1_(&a), ind2_(&b) {}

    template <typename KeyLike>
    [[nodiscard]] auto index_get(const KeyLike& key) const {
        auto r1 = ind1_->index_get(key);
        auto r2 = ind2_->index_get(key);
        return CombinedRange<decltype(r1), decltype(r2)>(std::move(r1), std::move(r2));
    }

    [[nodiscard]] auto iter_all() const {
        auto r1 = ind1_->iter_all();
        auto r2 = ind2_->iter_all();
        return CombinedRange<decltype(r1), decltype(r2)>(std::move(r1), std::move(r2));
    }

    template <typename KeyLike>
    [[nodiscard]] bool contains_key(const KeyLike& key) const
        requires (RelFullIndexRead<Ind1> && RelFullIndexRead<Ind2>) {
        return ind1_->contains_key(key) || ind2_->contains_key(key);
    }

    [[nodiscard]] size_t len_estimate() const noexcept {
        return ind1_->len_estimate() + ind2_->len_estimate();
    }

    [[nodiscard]] bool is_empty() const noexcept {
        return ind1_->is_empty() && ind2_->is_empty();
    }

    [[nodiscard]] bool empty() const noexcept { return is_empty(); }

private:
    const Ind1* ind1_;
    const Ind2* ind2_;
};

template <typename Ind1, typename Ind2>
[[nodiscard]] inline RelIndexCombined<Ind1, Ind2> make_combined(const Ind1& a, const Ind2& b) noexcept {
    return RelIndexCombined<Ind1, Ind2>(a, b);
}

// ============================================================================
// LatticeIndex<K, V>: Direct in-place K -> Lattice V map using join_mut
// Updates existing lattice values in-place without copying K or tuples.
// ============================================================================
template <typename K, Lattice V, typename Hasher = TupleHash, typename KeyEq = TransparentEqual>
class LatticeIndex {
public:
    using key_type = K;
    using value_type = V;
    using map_type = FlatHashMap<K, V, Hasher, KeyEq>;

    class AllIterator {
    public:
        using MapIter = typename map_type::const_iterator;
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = std::pair<const K&, SingleValueRange<V>>;

        AllIterator() = default;
        explicit AllIterator(MapIter it) : it_(it) {}

        [[nodiscard]] value_type operator*() const noexcept {
            return {it_->first, SingleValueRange<V>(std::addressof(it_->second))};
        }

        AllIterator& operator++() noexcept {
            ++it_;
            return *this;
        }
        AllIterator operator++(int) noexcept {
            AllIterator tmp = *this;
            ++(*this);
            return tmp;
        }
        [[nodiscard]] bool operator==(const AllIterator& other) const noexcept {
            return it_ == other.it_;
        }

    private:
        MapIter it_{};
    };

    class AllRange {
    public:
        using iterator = AllIterator;
        using const_iterator = AllIterator;

        explicit AllRange(const map_type* map) noexcept : map_(map) {}
        [[nodiscard]] AllIterator begin() const noexcept { return AllIterator(map_->begin()); }
        [[nodiscard]] AllIterator end() const noexcept { return AllIterator(map_->end()); }
        [[nodiscard]] bool empty() const noexcept { return map_->empty(); }
        [[nodiscard]] size_t size() const noexcept { return map_->size(); }

    private:
        const map_type* map_;
    };

    LatticeIndex() = default;

    // In-place lattice join: returns true if key was newly inserted OR existing value grew.
    bool join_insert(const K& key, V val) {
        auto [it, inserted] = map_.try_emplace(key, std::move(val));
        if (inserted) return true;
        return LatticeTraits<V>::join_mut(it->second, std::move(val));
    }

    bool join_insert(K&& key, V val) {
        auto [it, inserted] = map_.try_emplace(std::move(key), std::move(val));
        if (inserted) return true;
        return LatticeTraits<V>::join_mut(it->second, std::move(val));
    }

    void index_insert(const K& key, V val) { (void)join_insert(key, std::move(val)); }
    void index_insert(K&& key, V val) { (void)join_insert(std::move(key), std::move(val)); }

    bool insert_if_not_present(const K& key, V val) {
        return join_insert(key, std::move(val));
    }

    template <typename KeyLike>
    [[nodiscard]] bool contains_key(const KeyLike& key) const noexcept {
        return map_.contains(key);
    }

    template <typename KeyLike>
    [[nodiscard]] const V* get(const KeyLike& key) const noexcept {
        return map_.get_ptr(key);
    }

    template <typename KeyLike>
    [[nodiscard]] V* get_mut(const KeyLike& key) noexcept {
        return map_.get_ptr(key);
    }

    template <typename KeyLike>
    [[nodiscard]] SingleValueRange<V> index_get(const KeyLike& key) const noexcept {
        return SingleValueRange<V>(map_.get_ptr(key));
    }

    [[nodiscard]] AllRange iter_all() const noexcept { return AllRange(&map_); }
    [[nodiscard]] size_t len_estimate() const noexcept { return map_.size(); }
    [[nodiscard]] size_t size() const noexcept { return map_.size(); }
    [[nodiscard]] bool is_empty() const noexcept { return map_.empty(); }
    [[nodiscard]] bool empty() const noexcept { return map_.empty(); }

    void clear() noexcept { map_.clear(); }
    void reserve(size_t n) { map_.reserve(n); }
    void swap(LatticeIndex& other) noexcept { map_.swap(other.map_); }

    void freeze() noexcept {}
    void unfreeze() noexcept {}

    [[nodiscard]] auto begin() const noexcept { return map_.begin(); }
    [[nodiscard]] auto end() const noexcept { return map_.end(); }
    [[nodiscard]] auto begin() noexcept { return map_.begin(); }
    [[nodiscard]] auto end() noexcept { return map_.end(); }

    // Merges `from` into `to` joining lattice values in-place for matching keys.
    static void move_index_contents(LatticeIndex& from, LatticeIndex& to) {
        if (from.empty()) return;
        if (to.empty()) {
            to.swap(from);
            return;
        }
        to.map_.reserve(to.size() + from.size());
        for (auto& [k, v] : from.map_) {
            (void)to.join_insert(std::move(k), std::move(v));
        }
        from.clear();
    }

    static void merge_delta_to_total_new_to_delta(
        LatticeIndex& new_idx, LatticeIndex& delta_idx, LatticeIndex& total_idx) {
        move_index_contents(delta_idx, total_idx);
        delta_idx.swap(new_idx);
        new_idx.clear();
    }

private:
    map_type map_;
};

// ============================================================================
// LatticeKeyIndex<K, V>: Secondary deduplicated index K -> FlatHashSet<V>
// Mirrors Rust Ascent's LatticeIndexType<K, V> for non-full lattice indices.
// ============================================================================
template <typename K, typename V = size_t, typename Hasher = TupleHash, typename KeyEq = TransparentEqual>
class LatticeKeyIndex {
public:
    using key_type = K;
    using value_type = V;
    using set_type = FlatHashSet<V, Hasher, KeyEq>;
    using map_type = FlatHashMap<K, set_type, Hasher, KeyEq>;

    class ValueRange {
    public:
        using iterator = typename set_type::const_iterator;
        using const_iterator = iterator;

        constexpr ValueRange() noexcept = default;
        explicit ValueRange(const set_type* s) noexcept : set_(s) {}

        [[nodiscard]] const_iterator begin() const noexcept {
            return set_ ? set_->begin() : const_iterator{};
        }
        [[nodiscard]] const_iterator end() const noexcept {
            return set_ ? set_->end() : const_iterator{};
        }
        [[nodiscard]] bool empty() const noexcept { return !set_ || set_->empty(); }
        [[nodiscard]] size_t size() const noexcept { return set_ ? set_->size() : 0; }
        [[nodiscard]] explicit operator bool() const noexcept { return !empty(); }

    private:
        const set_type* set_ = nullptr;
    };

    class AllIterator {
    public:
        using MapIter = typename map_type::const_iterator;
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = std::pair<const K&, ValueRange>;

        AllIterator() = default;
        explicit AllIterator(MapIter it) : it_(it) {}

        [[nodiscard]] value_type operator*() const noexcept {
            return {it_->first, ValueRange(std::addressof(it_->second))};
        }
        AllIterator& operator++() noexcept { ++it_; return *this; }
        AllIterator operator++(int) noexcept { AllIterator tmp = *this; ++(*this); return tmp; }
        [[nodiscard]] bool operator==(const AllIterator& other) const noexcept { return it_ == other.it_; }

    private:
        MapIter it_{};
    };

    class AllRange {
    public:
        explicit AllRange(const map_type* map) noexcept : map_(map) {}
        [[nodiscard]] AllIterator begin() const noexcept { return AllIterator(map_->begin()); }
        [[nodiscard]] AllIterator end() const noexcept { return AllIterator(map_->end()); }
        [[nodiscard]] bool empty() const noexcept { return map_->empty(); }

    private:
        const map_type* map_;
    };

    LatticeKeyIndex() = default;

    void index_insert(const K& key, const V& value) {
        map_[key].insert(value);
    }

    void index_insert(K&& key, V&& value) {
        map_[std::move(key)].insert(std::move(value));
    }

    template <typename KeyLike>
    [[nodiscard]] ValueRange index_get(const KeyLike& key) const noexcept {
        return ValueRange(map_.get_ptr(key));
    }

    [[nodiscard]] AllRange iter_all() const noexcept { return AllRange(&map_); }
    [[nodiscard]] size_t len_estimate() const noexcept { return map_.size(); }
    [[nodiscard]] bool is_empty() const noexcept { return map_.empty(); }
    [[nodiscard]] bool empty() const noexcept { return map_.empty(); }

    void clear() noexcept { map_.clear(); }
    void swap(LatticeKeyIndex& other) noexcept { map_.swap(other.map_); }

    static void move_index_contents(LatticeKeyIndex& from, LatticeKeyIndex& to) {
        if (from.empty()) return;
        if (to.empty()) {
            to.swap(from);
            return;
        }
        for (auto& [k, s] : from.map_) {
            auto& dst = to.map_[k];
            for (const auto& v : s) {
                dst.insert(v);
            }
        }
        from.clear();
    }

    static void merge_delta_to_total_new_to_delta(
        LatticeKeyIndex& new_idx, LatticeKeyIndex& delta_idx, LatticeKeyIndex& total_idx) {
        move_index_contents(delta_idx, total_idx);
        delta_idx.swap(new_idx);
        new_idx.clear();
    }

private:
    map_type map_;
};

// ============================================================================
// Sharded Parallel-Safe Index Wrappers: CRelIndex, CRelFullIndex, CLatticeIndex
// Lock-free reads when frozen; sharded per-bucket locks for concurrent writes;
// parallel shard merges via ThreadPool.
// ============================================================================
template <
    typename K,
    typename V = size_t,
    size_t NumShards = 64,
    typename Hasher = TupleHash,
    typename KeyEq = TransparentEqual>
class CRelIndex {
    static_assert((NumShards & (NumShards - 1)) == 0 && NumShards > 0);

    struct alignas(64) Shard {
        mutable std::mutex mu;
        RelIndex<K, V, Hasher, KeyEq> idx;
    };

    std::array<Shard, NumShards> shards_{};
    [[no_unique_address]] Hasher hasher_{};
    bool frozen_ = false;

    template <typename KeyLike>
    [[nodiscard]] size_t shard_of(const KeyLike& k) const noexcept {
        return hasher_(k) & (NumShards - 1);
    }

public:
    using key_type = K;
    using value_type = V;
    using range_type = typename RelIndex<K, V, Hasher, KeyEq>::range_type;

    CRelIndex() = default;

    void freeze() noexcept { frozen_ = true; }
    void unfreeze() noexcept { frozen_ = false; }
    [[nodiscard]] bool is_frozen() const noexcept { return frozen_; }

    // Concurrent thread-safe insert.
    void c_index_insert(const K& key, const V& value) {
        Shard& s = shards_[shard_of(key)];
        std::lock_guard<std::mutex> lk(s.mu);
        s.idx.index_insert(key, value);
    }

    void c_index_insert(K&& key, V&& value) {
        const size_t sid = shard_of(key);
        Shard& s = shards_[sid];
        std::lock_guard<std::mutex> lk(s.mu);
        s.idx.index_insert(std::move(key), std::move(value));
    }

    void index_insert(const K& key, const V& value) {
        shards_[shard_of(key)].idx.index_insert(key, value);
    }

    void index_insert(K&& key, V&& value) {
        const size_t sid = shard_of(key);
        shards_[sid].idx.index_insert(std::move(key), std::move(value));
    }

    // Lock-free read (call while frozen / between barriers).
    template <typename KeyLike>
    [[nodiscard]] range_type index_get(const KeyLike& key) const noexcept {
        return shards_[shard_of(key)].idx.index_get(key);
    }

    [[nodiscard]] size_t len_estimate() const noexcept {
        size_t total = 0;
        for (const auto& s : shards_) total += s.idx.len_estimate();
        return total;
    }

    [[nodiscard]] bool is_empty() const noexcept {
        for (const auto& s : shards_) {
            if (!s.idx.is_empty()) return false;
        }
        return true;
    }

    void clear() noexcept {
        for (auto& s : shards_) s.idx.clear();
    }

    [[nodiscard]] static constexpr size_t num_shards() noexcept { return NumShards; }
    [[nodiscard]] const RelIndex<K, V, Hasher, KeyEq>& shard(size_t i) const noexcept {
        return shards_[i].idx;
    }
    [[nodiscard]] RelIndex<K, V, Hasher, KeyEq>& shard(size_t i) noexcept {
        return shards_[i].idx;
    }

    static void move_index_contents(CRelIndex& from, CRelIndex& to, ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumShards, [&](size_t i) {
            RelIndex<K, V, Hasher, KeyEq>::move_index_contents(from.shards_[i].idx, to.shards_[i].idx);
        });
    }

    static void merge_delta_to_total_new_to_delta(
        CRelIndex& new_idx, CRelIndex& delta_idx, CRelIndex& total_idx,
        ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumShards, [&](size_t i) {
            RelIndex<K, V, Hasher, KeyEq>::merge_delta_to_total_new_to_delta(
                new_idx.shards_[i].idx, delta_idx.shards_[i].idx, total_idx.shards_[i].idx);
        });
    }
};

template <
    typename K,
    Lattice V,
    size_t NumShards = 64,
    typename Hasher = TupleHash,
    typename KeyEq = TransparentEqual>
class CLatticeIndex {
    static_assert((NumShards & (NumShards - 1)) == 0 && NumShards > 0);

    struct alignas(64) Shard {
        mutable std::mutex mu;
        LatticeIndex<K, V, Hasher, KeyEq> idx;
    };

    std::array<Shard, NumShards> shards_{};
    [[no_unique_address]] Hasher hasher_{};
    bool frozen_ = false;

    template <typename KeyLike>
    [[nodiscard]] size_t shard_of(const KeyLike& k) const noexcept {
        return hasher_(k) & (NumShards - 1);
    }

public:
    using key_type = K;
    using value_type = V;

    CLatticeIndex() = default;

    void freeze() noexcept { frozen_ = true; }
    void unfreeze() noexcept { frozen_ = false; }
    [[nodiscard]] bool is_frozen() const noexcept { return frozen_; }

    bool c_join_insert(const K& key, V val) {
        Shard& s = shards_[shard_of(key)];
        std::lock_guard<std::mutex> lk(s.mu);
        return s.idx.join_insert(key, std::move(val));
    }

    bool c_join_insert(K&& key, V val) {
        const size_t sid = shard_of(key);
        Shard& s = shards_[sid];
        std::lock_guard<std::mutex> lk(s.mu);
        return s.idx.join_insert(std::move(key), std::move(val));
    }

    bool join_insert(const K& key, V val) {
        return shards_[shard_of(key)].idx.join_insert(key, std::move(val));
    }

    void index_insert(const K& key, V val) {
        (void)join_insert(key, std::move(val));
    }

    template <typename KeyLike>
    [[nodiscard]] bool contains_key(const KeyLike& key) const noexcept {
        return shards_[shard_of(key)].idx.contains_key(key);
    }

    template <typename KeyLike>
    [[nodiscard]] const V* get(const KeyLike& key) const noexcept {
        return shards_[shard_of(key)].idx.get(key);
    }

    template <typename KeyLike>
    [[nodiscard]] SingleValueRange<V> index_get(const KeyLike& key) const noexcept {
        return shards_[shard_of(key)].idx.index_get(key);
    }

    [[nodiscard]] size_t len_estimate() const noexcept {
        size_t total = 0;
        for (const auto& s : shards_) total += s.idx.len_estimate();
        return total;
    }

    [[nodiscard]] bool is_empty() const noexcept {
        for (const auto& s : shards_) {
            if (!s.idx.is_empty()) return false;
        }
        return true;
    }

    void clear() noexcept {
        for (auto& s : shards_) s.idx.clear();
    }

    [[nodiscard]] static constexpr size_t num_shards() noexcept { return NumShards; }
    [[nodiscard]] const LatticeIndex<K, V, Hasher, KeyEq>& shard(size_t i) const noexcept {
        return shards_[i].idx;
    }
    [[nodiscard]] LatticeIndex<K, V, Hasher, KeyEq>& shard(size_t i) noexcept {
        return shards_[i].idx;
    }

    static void move_index_contents(CLatticeIndex& from, CLatticeIndex& to, ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumShards, [&](size_t i) {
            LatticeIndex<K, V, Hasher, KeyEq>::move_index_contents(from.shards_[i].idx, to.shards_[i].idx);
        });
    }

    static void merge_delta_to_total_new_to_delta(
        CLatticeIndex& new_idx, CLatticeIndex& delta_idx, CLatticeIndex& total_idx,
        ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumShards, [&](size_t i) {
            LatticeIndex<K, V, Hasher, KeyEq>::merge_delta_to_total_new_to_delta(
                new_idx.shards_[i].idx, delta_idx.shards_[i].idx, total_idx.shards_[i].idx);
        });
    }
};

// Default identity adapter satisfying `ToRelIndex<IdentityToRelIndex<Idx>, Rel>`.
template <typename Idx>
struct IdentityToRelIndex {
    Idx index;

    template <typename Rel>
    [[nodiscard]] const Idx& to_rel_index(const Rel&) const noexcept { return index; }

    template <typename Rel>
    [[nodiscard]] Idx& to_rel_index_write(Rel&) noexcept { return index; }
};

} // namespace lattix
