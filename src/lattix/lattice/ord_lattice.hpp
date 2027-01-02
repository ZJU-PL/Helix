#pragma once

#include "lattix/core/extract.hpp"
#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"

#include <compare>
#include <functional>
#include <ostream>
#include <utility>

namespace lattix {

// Turns any totally-ordered type T into a Lattice (join = max, meet = min).
template <typename T>
struct OrdLattice {
    using value_type = T;
    T value{};

    constexpr OrdLattice() = default;
    constexpr explicit OrdLattice(const T& v) : value(v) {}
    constexpr explicit OrdLattice(T&& v) noexcept(std::is_nothrow_move_constructible_v<T>)
        : value(std::move(v)) {}

    [[nodiscard]] constexpr const T& operator*() const noexcept { return value; }
    [[nodiscard]] constexpr T& operator*() noexcept { return value; }
    [[nodiscard]] constexpr const T* operator->() const noexcept { return std::addressof(value); }
    [[nodiscard]] constexpr T* operator->() noexcept { return std::addressof(value); }

    [[nodiscard]] constexpr bool operator==(const OrdLattice& other) const {
        return value == other.value;
    }

    [[nodiscard]] constexpr std::partial_ordering operator<=>(const OrdLattice& other) const {
        if (value < other.value) return std::partial_ordering::less;
        if (other.value < value) return std::partial_ordering::greater;
        return std::partial_ordering::equivalent;
    }

    bool join_mut(const OrdLattice& other) {
        if (value < other.value) {
            value = other.value;
            return true;
        }
        return false;
    }

    bool join_mut(OrdLattice&& other) {
        if (value < other.value) {
            value = std::move(other.value);
            return true;
        }
        return false;
    }

    bool meet_mut(const OrdLattice& other) {
        if (other.value < value) {
            value = other.value;
            return true;
        }
        return false;
    }

    bool meet_mut(OrdLattice&& other) {
        if (other.value < value) {
            value = std::move(other.value);
            return true;
        }
        return false;
    }

    [[nodiscard]] OrdLattice join(OrdLattice other) const {
        return (value < other.value) ? std::move(other) : *this;
    }

    [[nodiscard]] OrdLattice meet(OrdLattice other) const {
        return (other.value < value) ? std::move(other) : *this;
    }
};

template <typename T>
OrdLattice(T) -> OrdLattice<T>;

template <typename T>
inline std::ostream& operator<<(std::ostream& os, const OrdLattice<T>& x) {
    return os << x.value;
}

template <typename T>
struct Hash<OrdLattice<T>> {
    [[nodiscard]] size_t operator()(const OrdLattice<T>& x) const noexcept {
        return hash_value(x.value);
    }
};

template <typename T>
struct Extractor<OrdLatticeTag, OrdLattice<T>> {
    [[nodiscard]] static const T* apply(const OrdLattice<T>& x) noexcept {
        return std::addressof(x.value);
    }
    [[nodiscard]] static T* apply(OrdLattice<T>& x) noexcept {
        return std::addressof(x.value);
    }
};

} // namespace lattix

template <typename T>
struct std::hash<lattix::OrdLattice<T>> {
    [[nodiscard]] size_t operator()(const lattix::OrdLattice<T>& x) const noexcept {
        return lattix::hash_value(x.value);
    }
};
