#pragma once

#include "lattix/core/extract.hpp"
#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"

#include <compare>
#include <functional>
#include <ostream>
#include <utility>

namespace lattix {

// Wrapper reversing partial order (<= <-> >=), meet <-> join, and top <-> bottom.
// Example: Dual(2) < Dual(1), join(Dual(5), Dual(3)) == Dual(3).
template <typename T>
struct Dual {
    using value_type = T;
    T value{};

    constexpr Dual() = default;
    constexpr explicit Dual(const T& v) : value(v) {}
    constexpr explicit Dual(T&& v) noexcept(std::is_nothrow_move_constructible_v<T>)
        : value(std::move(v)) {}

    [[nodiscard]] constexpr const T& operator*() const noexcept { return value; }
    [[nodiscard]] constexpr T& operator*() noexcept { return value; }
    [[nodiscard]] constexpr const T* operator->() const noexcept { return std::addressof(value); }
    [[nodiscard]] constexpr T* operator->() noexcept { return std::addressof(value); }

    [[nodiscard]] constexpr bool operator==(const Dual& other) const {
        return value == other.value;
    }

    [[nodiscard]] constexpr std::partial_ordering operator<=>(const Dual& other) const {
        if constexpr (Lattice<T>) {
            return LatticeTraits<T>::partial_cmp(other.value, value);
        } else {
            return other.value <=> value;
        }
    }

    bool join_mut(const Dual& other) requires Lattice<T> {
        return LatticeTraits<T>::meet_mut(value, other.value);
    }

    bool join_mut(Dual&& other) requires Lattice<T> {
        return LatticeTraits<T>::meet_mut(value, std::move(other.value));
    }

    bool meet_mut(const Dual& other) requires Lattice<T> {
        return LatticeTraits<T>::join_mut(value, other.value);
    }

    bool meet_mut(Dual&& other) requires Lattice<T> {
        return LatticeTraits<T>::join_mut(value, std::move(other.value));
    }

    [[nodiscard]] Dual join(Dual other) const requires Lattice<T> {
        Dual res = *this;
        res.join_mut(std::move(other));
        return res;
    }

    [[nodiscard]] Dual meet(Dual other) const requires Lattice<T> {
        Dual res = *this;
        res.meet_mut(std::move(other));
        return res;
    }

    [[nodiscard]] static Dual bottom() requires BoundedLattice<T> {
        return Dual(LatticeTraits<T>::top());
    }

    [[nodiscard]] static Dual top() requires BoundedLattice<T> {
        return Dual(LatticeTraits<T>::bottom());
    }
};

template <typename T>
Dual(T) -> Dual<T>;

template <typename T>
inline std::ostream& operator<<(std::ostream& os, const Dual<T>& d) {
    return os << d.value;
}

template <typename T>
struct Hash<Dual<T>> {
    [[nodiscard]] size_t operator()(const Dual<T>& d) const noexcept {
        return hash_value(d.value);
    }
};

template <typename T>
struct Extractor<DualTag, Dual<T>> {
    [[nodiscard]] static const T* apply(const Dual<T>& d) noexcept {
        return std::addressof(d.value);
    }
    [[nodiscard]] static T* apply(Dual<T>& d) noexcept {
        return std::addressof(d.value);
    }
};

} // namespace lattix

template <typename T>
struct std::hash<lattix::Dual<T>> {
    [[nodiscard]] size_t operator()(const lattix::Dual<T>& d) const noexcept {
        return lattix::hash_value(d.value);
    }
};
