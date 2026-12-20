#pragma once

#include <cassert>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <utility>
#include <vector>

namespace smtinterpol {

// Insertion-order-preserving hash map with O(1) lookup, insert, erase, and dense
// iteration (cache-friendly alternative to Java's LinkedHashMap).
// Iteration order matches insertion order; erasing an entry uses a tombstone
// slot in the dense vector (compacted on rehash/clear) so insertion order of
// remaining elements is strictly preserved!
template <typename K, typename V, typename Hash = std::hash<K>, typename Eq = std::equal_to<K>>
class LinkedHashMap {
public:
    struct Entry {
        K key;
        V value;
        bool alive = true;
    };

    using key_type = K;
    using mapped_type = V;
    using size_type = size_t;

    class iterator {
    public:
        using value_type = Entry;
        using difference_type = ptrdiff_t;
        using pointer = Entry*;
        using reference = Entry&;
        using iterator_category = std::forward_iterator_tag;

        iterator(Entry* ptr, Entry* end) : ptr_(ptr), end_(end) { skip_dead(); }
        reference operator*() const { return *ptr_; }
        pointer operator->() const { return ptr_; }
        iterator& operator++() { ++ptr_; skip_dead(); return *this; }
        iterator operator++(int) { auto tmp = *this; ++(*this); return tmp; }
        bool operator==(const iterator& o) const { return ptr_ == o.ptr_; }
        bool operator!=(const iterator& o) const { return ptr_ != o.ptr_; }
    private:
        void skip_dead() {
            while (ptr_ != end_ && !ptr_->alive) ++ptr_;
        }
        Entry* ptr_;
        Entry* end_;
    };

    class const_iterator {
    public:
        using value_type = const Entry;
        using difference_type = ptrdiff_t;
        using pointer = const Entry*;
        using reference = const Entry&;
        using iterator_category = std::forward_iterator_tag;

        const_iterator(const Entry* ptr, const Entry* end) : ptr_(ptr), end_(end) { skip_dead(); }
        reference operator*() const { return *ptr_; }
        pointer operator->() const { return ptr_; }
        const_iterator& operator++() { ++ptr_; skip_dead(); return *this; }
        const_iterator operator++(int) { auto tmp = *this; ++(*this); return tmp; }
        bool operator==(const const_iterator& o) const { return ptr_ == o.ptr_; }
        bool operator!=(const const_iterator& o) const { return ptr_ != o.ptr_; }
    private:
        void skip_dead() {
            while (ptr_ != end_ && !ptr_->alive) ++ptr_;
        }
        const Entry* ptr_;
        const Entry* end_;
    };

    LinkedHashMap() = default;
    explicit LinkedHashMap(size_t initial_cap) { reserve(initial_cap); }

    bool empty() const noexcept { return size_ == 0; }
    size_t size() const noexcept { return size_; }

    void clear() {
        entries_.clear();
        buckets_.clear();
        size_ = 0;
        tombstones_ = 0;
    }

    void reserve(size_t n) {
        size_t target = 16;
        while (target < n * 2) target <<= 1;
        if (target > buckets_.size()) {
            rehash(target);
        }
    }

    iterator begin() { return iterator(entries_.data(), entries_.data() + entries_.size()); }
    iterator end() { return iterator(entries_.data() + entries_.size(), entries_.data() + entries_.size()); }
    const_iterator begin() const { return const_iterator(entries_.data(), entries_.data() + entries_.size()); }
    const_iterator end() const { return const_iterator(entries_.data() + entries_.size(), entries_.data() + entries_.size()); }

    bool contains(const K& key) const {
        return find_index(key) != kInvalid;
    }

    V* find_ptr(const K& key) {
        uint32_t idx = find_index(key);
        return idx == kInvalid ? nullptr : &entries_[idx].value;
    }

    const V* find_ptr(const K& key) const {
        uint32_t idx = find_index(key);
        return idx == kInvalid ? nullptr : &entries_[idx].value;
    }

    iterator find(const K& key) {
        uint32_t idx = find_index(key);
        if (idx == kInvalid) return end();
        return iterator(entries_.data() + idx, entries_.data() + entries_.size());
    }

    const_iterator find(const K& key) const {
        uint32_t idx = find_index(key);
        if (idx == kInvalid) return end();
        return const_iterator(entries_.data() + idx, entries_.data() + entries_.size());
    }

    // Returns {iterator, inserted}
    std::pair<iterator, bool> insert_or_assign(const K& key, V val) {
        ensure_capacity();
        size_t mask = buckets_.size() - 1;
        size_t pos = hash_(key) & mask;
        uint32_t first_tomb = kInvalid;
        while (true) {
            uint32_t slot = buckets_[pos];
            if (slot == kEmpty) {
                uint32_t idx = static_cast<uint32_t>(entries_.size());
                entries_.push_back(Entry{key, std::move(val), true});
                if (first_tomb != kInvalid) {
                    buckets_[first_tomb] = idx;
                    --tombstones_;
                } else {
                    buckets_[pos] = idx;
                }
                ++size_;
                return {iterator(entries_.data() + idx, entries_.data() + entries_.size()), true};
            }
            if (slot == kTombstone) {
                if (first_tomb == kInvalid) first_tomb = static_cast<uint32_t>(pos);
            } else if (eq_(entries_[slot].key, key)) {
                entries_[slot].value = std::move(val);
                return {iterator(entries_.data() + slot, entries_.data() + entries_.size()), false};
            }
            pos = (pos + 1) & mask;
        }
    }

    // Java Map.put semantics: returns previous value if present
    std::optional<V> put(const K& key, V val) {
        ensure_capacity();
        size_t mask = buckets_.size() - 1;
        size_t pos = hash_(key) & mask;
        uint32_t first_tomb = kInvalid;
        while (true) {
            uint32_t slot = buckets_[pos];
            if (slot == kEmpty) {
                uint32_t idx = static_cast<uint32_t>(entries_.size());
                entries_.push_back(Entry{key, std::move(val), true});
                if (first_tomb != kInvalid) {
                    buckets_[first_tomb] = idx;
                    --tombstones_;
                } else {
                    buckets_[pos] = idx;
                }
                ++size_;
                return std::nullopt;
            }
            if (slot == kTombstone) {
                if (first_tomb == kInvalid) first_tomb = static_cast<uint32_t>(pos);
            } else if (eq_(entries_[slot].key, key)) {
                V old = std::move(entries_[slot].value);
                entries_[slot].value = std::move(val);
                return old;
            }
            pos = (pos + 1) & mask;
        }
    }

    V& operator[](const K& key) {
        ensure_capacity();
        size_t mask = buckets_.size() - 1;
        size_t pos = hash_(key) & mask;
        uint32_t first_tomb = kInvalid;
        while (true) {
            uint32_t slot = buckets_[pos];
            if (slot == kEmpty) {
                uint32_t idx = static_cast<uint32_t>(entries_.size());
                entries_.push_back(Entry{key, V{}, true});
                if (first_tomb != kInvalid) {
                    buckets_[first_tomb] = idx;
                    --tombstones_;
                } else {
                    buckets_[pos] = idx;
                }
                ++size_;
                return entries_[idx].value;
            }
            if (slot == kTombstone) {
                if (first_tomb == kInvalid) first_tomb = static_cast<uint32_t>(pos);
            } else if (eq_(entries_[slot].key, key)) {
                return entries_[slot].value;
            }
            pos = (pos + 1) & mask;
        }
    }

    bool erase(const K& key) {
        if (buckets_.empty()) return false;
        size_t mask = buckets_.size() - 1;
        size_t pos = hash_(key) & mask;
        while (true) {
            uint32_t slot = buckets_[pos];
            if (slot == kEmpty) return false;
            if (slot != kTombstone && eq_(entries_[slot].key, key)) {
                entries_[slot].alive = false;
                buckets_[pos] = kTombstone;
                --size_;
                ++tombstones_;
                if (tombstones_ * 2 > entries_.size() + 16) {
                    rehash(buckets_.size());
                }
                return true;
            }
            pos = (pos + 1) & mask;
        }
    }

    std::optional<V> remove(const K& key) {
        if (buckets_.empty()) return std::nullopt;
        size_t mask = buckets_.size() - 1;
        size_t pos = hash_(key) & mask;
        while (true) {
            uint32_t slot = buckets_[pos];
            if (slot == kEmpty) return std::nullopt;
            if (slot != kTombstone && eq_(entries_[slot].key, key)) {
                V old = std::move(entries_[slot].value);
                entries_[slot].alive = false;
                buckets_[pos] = kTombstone;
                --size_;
                ++tombstones_;
                if (tombstones_ * 2 > entries_.size() + 16) {
                    rehash(buckets_.size());
                }
                return old;
            }
            pos = (pos + 1) & mask;
        }
    }

private:
    static constexpr uint32_t kEmpty = UINT32_MAX;
    static constexpr uint32_t kTombstone = UINT32_MAX - 1;
    static constexpr uint32_t kInvalid = UINT32_MAX;

    void ensure_capacity() {
        if (buckets_.empty()) {
            rehash(16);
        } else if ((entries_.size() + 1) * 4 >= buckets_.size() * 3) {
            size_t next = (size_ * 3 >= buckets_.size()) ? buckets_.size() * 2 : buckets_.size();
            rehash(next);
        }
    }

    void rehash(size_t new_cap) {
        std::vector<Entry> new_entries;
        new_entries.reserve(size_);
        for (auto& e : entries_) {
            if (e.alive) new_entries.push_back(std::move(e));
        }
        entries_ = std::move(new_entries);
        buckets_.assign(new_cap, kEmpty);
        tombstones_ = 0;
        size_t mask = new_cap - 1;
        for (uint32_t i = 0; i < entries_.size(); ++i) {
            size_t pos = hash_(entries_[i].key) & mask;
            while (buckets_[pos] != kEmpty) pos = (pos + 1) & mask;
            buckets_[pos] = i;
        }
    }

    uint32_t find_index(const K& key) const {
        if (buckets_.empty()) return kInvalid;
        size_t mask = buckets_.size() - 1;
        size_t pos = hash_(key) & mask;
        while (true) {
            uint32_t slot = buckets_[pos];
            if (slot == kEmpty) return kInvalid;
            if (slot != kTombstone && eq_(entries_[slot].key, key)) return slot;
            pos = (pos + 1) & mask;
        }
    }

    std::vector<Entry> entries_;
    std::vector<uint32_t> buckets_;
    size_t size_ = 0;
    size_t tombstones_ = 0;
    Hash hash_{};
    Eq eq_{};
};

// Insertion-order-preserving hash set (alternative to Java's LinkedHashSet).
template <typename K, typename Hash = std::hash<K>, typename Eq = std::equal_to<K>>
class LinkedHashSet {
public:
    class iterator {
    public:
        using value_type = const K;
        using difference_type = ptrdiff_t;
        using pointer = const K*;
        using reference = const K&;
        using iterator_category = std::forward_iterator_tag;

        explicit iterator(typename LinkedHashMap<K, char, Hash, Eq>::const_iterator it) : it_(it) {}
        reference operator*() const { return it_->key; }
        pointer operator->() const { return &it_->key; }
        iterator& operator++() { ++it_; return *this; }
        iterator operator++(int) { auto tmp = *this; ++it_; return tmp; }
        bool operator==(const iterator& o) const { return it_ == o.it_; }
        bool operator!=(const iterator& o) const { return it_ != o.it_; }
    private:
        typename LinkedHashMap<K, char, Hash, Eq>::const_iterator it_;
    };

    bool empty() const noexcept { return map_.empty(); }
    size_t size() const noexcept { return map_.size(); }
    void clear() { map_.clear(); }
    void reserve(size_t n) { map_.reserve(n); }
    bool contains(const K& k) const { return map_.contains(k); }
    bool insert(const K& k) { return map_.put(k, 0) == std::nullopt; }
    bool erase(const K& k) { return map_.erase(k); }

    iterator begin() const { return iterator(map_.begin()); }
    iterator end() const { return iterator(map_.end()); }

private:
    LinkedHashMap<K, char, Hash, Eq> map_;
};

// Scoped undo-trail hash map (supports push/pop in O(changes)).
template <typename K, typename V, typename Hash = std::hash<K>, typename Eq = std::equal_to<K>>
class ScopedLinkedHashMap {
public:
    ScopedLinkedHashMap() = default;

    void begin_scope() { marks_.push_back(trail_.size()); }
    void end_scope() {
        assert(!marks_.empty());
        size_t mark = marks_.back();
        marks_.pop_back();
        while (trail_.size() > mark) {
            auto rec = std::move(trail_.back());
            trail_.pop_back();
            if (rec.had_old) {
                map_.put(rec.key, std::move(rec.old_val));
            } else {
                map_.erase(rec.key);
            }
        }
    }

    size_t scope_depth() const noexcept { return marks_.size(); }
    bool empty() const noexcept { return map_.empty(); }
    size_t size() const noexcept { return map_.size(); }

    void clear() {
        map_.clear();
        trail_.clear();
        marks_.clear();
    }

    bool contains(const K& k) const { return map_.contains(k); }
    V* find_ptr(const K& k) { return map_.find_ptr(k); }
    const V* find_ptr(const K& k) const { return map_.find_ptr(k); }

    std::optional<V> put(const K& k, V v) {
        auto old = map_.put(k, std::move(v));
        if (!marks_.empty()) {
            if (old.has_value()) {
                trail_.push_back(UndoRec{k, true, *old});
            } else {
                trail_.push_back(UndoRec{k, false, V{}});
            }
        }
        return old;
    }

    std::optional<V> remove(const K& k) {
        auto old = map_.remove(k);
        if (old.has_value() && !marks_.empty()) {
            trail_.push_back(UndoRec{k, true, *old});
        }
        return old;
    }

    auto begin() { return map_.begin(); }
    auto end() { return map_.end(); }
    auto begin() const { return map_.begin(); }
    auto end() const { return map_.end(); }

private:
    struct UndoRec {
        K key;
        bool had_old;
        V old_val;
    };
    LinkedHashMap<K, V, Hash, Eq> map_;
    std::vector<UndoRec> trail_;
    std::vector<size_t> marks_;
};

// Scoped undo-trail array list (supports push/pop in O(1)).
template <typename T>
class ScopedArrayList {
public:
    void begin_scope() { marks_.push_back(items_.size()); }
    void end_scope() {
        assert(!marks_.empty());
        size_t mark = marks_.back();
        marks_.pop_back();
        items_.resize(mark);
    }
    void push_back(T v) { items_.push_back(std::move(v)); }
    T& operator[](size_t i) { return items_[i]; }
    const T& operator[](size_t i) const { return items_[i]; }
    size_t size() const noexcept { return items_.size(); }
    bool empty() const noexcept { return items_.empty(); }
    void clear() { items_.clear(); marks_.clear(); }
    T* data() noexcept { return items_.data(); }
    const T* data() const noexcept { return items_.data(); }
    auto begin() { return items_.begin(); }
    auto end() { return items_.end(); }
    auto begin() const { return items_.begin(); }
    auto end() const { return items_.end(); }
    T& back() { return items_.back(); }
    const T& back() const { return items_.back(); }
    void pop_back() { items_.pop_back(); }

private:
    std::vector<T> items_;
    std::vector<size_t> marks_;
};

} // namespace smtinterpol
