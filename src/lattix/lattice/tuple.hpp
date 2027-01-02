#pragma once

#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"

#include <compare>
#include <cstddef>
#include <functional>
#include <tuple>
#include <utility>

namespace lattix {

// Lexicographical total-order lattice over std::tuple<Ts...> (matches Rust ascent_base::lattice::tuple).
template <typename... Ts>
struct TupleLattice {
    std::tuple<Ts...> values{};

    constexpr TupleLattice() = default;

    template <typename... Args>
    requires (sizeof...(Args) == sizeof...(Ts) &&
              !(sizeof...(Args) == 1 &&
                (std::is_same_v<std::remove_cvref_t<Args>, TupleLattice> && ...)))
    constexpr explicit TupleLattice(Args&&... args) : values(std::forward<Args>(args)...) {}

    constexpr explicit TupleLattice(std::tuple<Ts...> t) : values(std::move(t)) {}

    template <size_t I>
    [[nodiscard]] constexpr decltype(auto) get() & noexcept { return std::get<I>(values); }
    template <size_t I>
    [[nodiscard]] constexpr decltype(auto) get() const& noexcept { return std::get<I>(values); }
    template <size_t I>
    [[nodiscard]] constexpr decltype(auto) get() && noexcept { return std::get<I>(std::move(values)); }

    [[nodiscard]] constexpr bool operator==(const TupleLattice& other) const {
        return values == other.values;
    }

    [[nodiscard]] constexpr std::partial_ordering operator<=>(const TupleLattice& other) const {
        if (values < other.values) return std::partial_ordering::less;
        if (other.values < values) return std::partial_ordering::greater;
        return std::partial_ordering::equivalent;
    }

    bool join_mut(const TupleLattice& other) {
        if (values < other.values) {
            values = other.values;
            return true;
        }
        return false;
    }

    bool join_mut(TupleLattice&& other) {
        if (values < other.values) {
            values = std::move(other.values);
            return true;
        }
        return false;
    }

    bool meet_mut(const TupleLattice& other) {
        if (other.values < values) {
            values = other.values;
            return true;
        }
        return false;
    }

    bool meet_mut(TupleLattice&& other) {
        if (other.values < values) {
            values = std::move(other.values);
            return true;
        }
        return false;
    }

    [[nodiscard]] TupleLattice join(TupleLattice other) const {
        return (values < other.values) ? std::move(other) : *this;
    }

    [[nodiscard]] TupleLattice meet(TupleLattice other) const {
        return (other.values < values) ? std::move(other) : *this;
    }

    [[nodiscard]] static TupleLattice bottom() requires (BoundedLattice<Ts> && ...) {
        return TupleLattice(std::tuple<Ts...>{LatticeTraits<Ts>::bottom()...});
    }

    [[nodiscard]] static TupleLattice top() requires (BoundedLattice<Ts> && ...) {
        return TupleLattice(std::tuple<Ts...>{LatticeTraits<Ts>::top()...});
    }
};

template <typename... Ts>
TupleLattice(Ts...) -> TupleLattice<Ts...>;

template <typename... Ts>
struct Hash<TupleLattice<Ts...>> {
    [[nodiscard]] size_t operator()(const TupleLattice<Ts...>& t) const noexcept {
        return hash_value(t.values);
    }
};

// Direct LatticeTraits specialization for raw std::tuple<Ts...> (lexicographical order,
// matching Rust Ascent's `impl Lattice for (T0, T1, ...)` and `impl Lattice for ()`).
template <typename... Ts>
requires (std::totally_ordered<Ts> && ...)
struct LatticeTraits<std::tuple<Ts...>> {
    static bool join_mut(std::tuple<Ts...>& self, const std::tuple<Ts...>& other) {
        if constexpr (sizeof...(Ts) == 0) {
            (void)self;
            (void)other;
            return false;
        } else {
            if (self < other) {
                self = other;
                return true;
            }
            return false;
        }
    }

    static bool join_mut(std::tuple<Ts...>& self, std::tuple<Ts...>&& other) {
        if constexpr (sizeof...(Ts) == 0) {
            (void)self;
            (void)other;
            return false;
        } else {
            if (self < other) {
                self = std::move(other);
                return true;
            }
            return false;
        }
    }

    static bool meet_mut(std::tuple<Ts...>& self, const std::tuple<Ts...>& other) {
        if constexpr (sizeof...(Ts) == 0) {
            (void)self;
            (void)other;
            return false;
        } else {
            if (other < self) {
                self = other;
                return true;
            }
            return false;
        }
    }

    static bool meet_mut(std::tuple<Ts...>& self, std::tuple<Ts...>&& other) {
        if constexpr (sizeof...(Ts) == 0) {
            (void)self;
            (void)other;
            return false;
        } else {
            if (other < self) {
                self = std::move(other);
                return true;
            }
            return false;
        }
    }

    [[nodiscard]] static std::partial_ordering partial_cmp(
        const std::tuple<Ts...>& a, const std::tuple<Ts...>& b) {
        if constexpr (sizeof...(Ts) == 0) {
            (void)a;
            (void)b;
            return std::partial_ordering::equivalent;
        } else {
            if (a < b) return std::partial_ordering::less;
            if (b < a) return std::partial_ordering::greater;
            return std::partial_ordering::equivalent;
        }
    }

    [[nodiscard]] static std::tuple<Ts...> bottom() requires (BoundedLattice<Ts> && ...) {
        return std::tuple<Ts...>{LatticeTraits<Ts>::bottom()...};
    }

    [[nodiscard]] static std::tuple<Ts...> top() requires (BoundedLattice<Ts> && ...) {
        return std::tuple<Ts...>{LatticeTraits<Ts>::top()...};
    }
};

} // namespace lattix

namespace std {

template <typename... Ts>
struct tuple_size<lattix::TupleLattice<Ts...>> : std::integral_constant<size_t, sizeof...(Ts)> {};

template <size_t I, typename... Ts>
struct tuple_element<I, lattix::TupleLattice<Ts...>> {
    using type = std::tuple_element_t<I, std::tuple<Ts...>>;
};

template <typename... Ts>
struct hash<lattix::TupleLattice<Ts...>> {
    [[nodiscard]] size_t operator()(const lattix::TupleLattice<Ts...>& t) const noexcept {
        return lattix::hash_value(t);
    }
};

} // namespace std
