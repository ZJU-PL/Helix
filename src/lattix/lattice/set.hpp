#pragma once

#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"

#include <algorithm>
#include <compare>
#include <cstddef>
#include <functional>
#include <initializer_list>
#include <set>
#include <utility>

namespace lattix {

// Ordered set lattice (join = union, meet = intersection, partial_cmp = subset).
template <typename T>
struct Set {
    using value_type = T;
    std::set<T> elements;

    Set() = default;
    explicit Set(std::set<T> s) : elements(std::move(s)) {}
    Set(std::initializer_list<T> init) : elements(init) {}

    [[nodiscard]] static Set singleton(T item) {
        Set s;
        s.elements.insert(std::move(item));
        return s;
    }

    [[nodiscard]] size_t size() const noexcept { return elements.size(); }
    [[nodiscard]] bool empty() const noexcept { return elements.empty(); }
    [[nodiscard]] bool contains(const T& item) const { return elements.contains(item); }

    auto insert(const T& item) { return elements.insert(item); }
    auto insert(T&& item) { return elements.insert(std::move(item)); }

    [[nodiscard]] auto begin() const noexcept { return elements.begin(); }
    [[nodiscard]] auto end() const noexcept { return elements.end(); }

    [[nodiscard]] const std::set<T>& operator*() const noexcept { return elements; }
    [[nodiscard]] std::set<T>& operator*() noexcept { return elements; }
    [[nodiscard]] const std::set<T>* operator->() const noexcept { return &elements; }
    [[nodiscard]] std::set<T>* operator->() noexcept { return &elements; }

    [[nodiscard]] bool operator==(const Set& other) const {
        return elements == other.elements;
    }

    [[nodiscard]] std::partial_ordering operator<=>(const Set& other) const {
        if (elements.size() == other.elements.size()) {
            return (elements == other.elements) ? std::partial_ordering::equivalent
                                                : std::partial_ordering::unordered;
        }
        if (elements.size() < other.elements.size()) {
            if (std::includes(other.elements.begin(), other.elements.end(),
                              elements.begin(), elements.end())) {
                return std::partial_ordering::less;
            }
            return std::partial_ordering::unordered;
        }
        if (std::includes(elements.begin(), elements.end(),
                          other.elements.begin(), other.elements.end())) {
            return std::partial_ordering::greater;
        }
        return std::partial_ordering::unordered;
    }

    bool join_mut(const Set& other) {
        const size_t old_len = elements.size();
        elements.insert(other.elements.begin(), other.elements.end());
        return elements.size() != old_len;
    }

    bool join_mut(Set&& other) {
        const size_t old_len = elements.size();
        if (old_len < other.elements.size()) {
            elements.swap(other.elements);
        }
        elements.merge(other.elements);
        return elements.size() != old_len;
    }

    bool meet_mut(const Set& other) {
        const size_t old_len = elements.size();
        auto it1 = elements.begin();
        auto it2 = other.elements.begin();
        while (it1 != elements.end() && it2 != other.elements.end()) {
            if (*it1 < *it2) {
                it1 = elements.erase(it1);
            } else if (*it2 < *it1) {
                ++it2;
            } else {
                ++it1;
                ++it2;
            }
        }
        elements.erase(it1, elements.end());
        return elements.size() != old_len;
    }

    bool meet_mut(Set&& other) {
        return meet_mut(static_cast<const Set&>(other));
    }

    [[nodiscard]] Set join(Set other) const {
        Set res = *this;
        res.join_mut(std::move(other));
        return res;
    }

    [[nodiscard]] Set meet(Set other) const {
        Set res = *this;
        res.meet_mut(std::move(other));
        return res;
    }
};

template <typename T>
struct Hash<Set<T>> {
    [[nodiscard]] size_t operator()(const Set<T>& s) const noexcept {
        FxHasher hasher(s.elements.size());
        for (const auto& elem : s.elements) {
            hasher.write_u64(static_cast<uint64_t>(hash_value(elem)));
        }
        return static_cast<size_t>(hasher.finish());
    }
};

} // namespace lattix

template <typename T>
struct std::hash<lattix::Set<T>> {
    [[nodiscard]] size_t operator()(const lattix::Set<T>& s) const noexcept {
        return lattix::hash_value(s);
    }
};
