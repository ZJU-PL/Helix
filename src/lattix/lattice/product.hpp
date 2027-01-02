#pragma once

#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"

#include <array>
#include <compare>
#include <cstddef>
#include <functional>
#include <tuple>
#include <utility>

namespace lattix {

namespace detail {

[[nodiscard]] inline constexpr std::partial_ordering combine_product_orderings(
    std::partial_ordering a, std::partial_ordering b) noexcept {
    if (a == std::partial_ordering::unordered || b == std::partial_ordering::unordered) {
        return std::partial_ordering::unordered;
    }
    if (a == std::partial_ordering::equivalent) return b;
    if (b == std::partial_ordering::equivalent) return a;
    if (a == b) return a;
    return std::partial_ordering::unordered;
}

} // namespace detail

// Product-order lattice over Ts... (e.g., Product<A, B> or Product<A, B, C>).
// Unlike lexicographical tuple ordering, Product(1, 4) and Product(2, 3) are unordered,
// and join/meet operate component-wise.
template <typename... Ts>
struct Product {
    std::tuple<Ts...> values{};

    constexpr Product() = default;

    template <typename... Args>
    requires (sizeof...(Args) == sizeof...(Ts) &&
              !(sizeof...(Args) == 1 &&
                (std::is_same_v<std::remove_cvref_t<Args>, Product> && ...)))
    constexpr explicit Product(Args&&... args) : values(std::forward<Args>(args)...) {}

    constexpr explicit Product(std::tuple<Ts...> t) : values(std::move(t)) {}

    template <size_t I>
    [[nodiscard]] constexpr decltype(auto) get() & noexcept { return std::get<I>(values); }
    template <size_t I>
    [[nodiscard]] constexpr decltype(auto) get() const& noexcept { return std::get<I>(values); }
    template <size_t I>
    [[nodiscard]] constexpr decltype(auto) get() && noexcept { return std::get<I>(std::move(values)); }

    [[nodiscard]] constexpr bool operator==(const Product& other) const {
        return values == other.values;
    }

    [[nodiscard]] constexpr std::partial_ordering operator<=>(const Product& other) const {
        std::partial_ordering res = std::partial_ordering::equivalent;
        [&]<size_t... Is>(std::index_sequence<Is...>) {
            ((res = detail::combine_product_orderings(
                  res,
                  LatticeTraits<std::tuple_element_t<Is, std::tuple<Ts...>>>::partial_cmp(
                      std::get<Is>(values), std::get<Is>(other.values)))),
             ...);
        }(std::index_sequence_for<Ts...>{});
        return res;
    }

    bool join_mut(const Product& other) requires (Lattice<Ts> && ...) {
        bool changed = false;
        [&]<size_t... Is>(std::index_sequence<Is...>) {
            ((changed = LatticeTraits<Ts>::join_mut(std::get<Is>(values), std::get<Is>(other.values)) || changed), ...);
        }(std::index_sequence_for<Ts...>{});
        return changed;
    }

    bool join_mut(Product&& other) requires (Lattice<Ts> && ...) {
        bool changed = false;
        [&]<size_t... Is>(std::index_sequence<Is...>) {
            ((changed = LatticeTraits<Ts>::join_mut(
                  std::get<Is>(values), std::move(std::get<Is>(other.values))) || changed), ...);
        }(std::index_sequence_for<Ts...>{});
        return changed;
    }

    bool meet_mut(const Product& other) requires (Lattice<Ts> && ...) {
        bool changed = false;
        [&]<size_t... Is>(std::index_sequence<Is...>) {
            ((changed = LatticeTraits<Ts>::meet_mut(std::get<Is>(values), std::get<Is>(other.values)) || changed), ...);
        }(std::index_sequence_for<Ts...>{});
        return changed;
    }

    bool meet_mut(Product&& other) requires (Lattice<Ts> && ...) {
        bool changed = false;
        [&]<size_t... Is>(std::index_sequence<Is...>) {
            ((changed = LatticeTraits<Ts>::meet_mut(
                  std::get<Is>(values), std::move(std::get<Is>(other.values))) || changed), ...);
        }(std::index_sequence_for<Ts...>{});
        return changed;
    }

    [[nodiscard]] Product join(Product other) const requires (Lattice<Ts> && ...) {
        Product res = *this;
        res.join_mut(std::move(other));
        return res;
    }

    [[nodiscard]] Product meet(Product other) const requires (Lattice<Ts> && ...) {
        Product res = *this;
        res.meet_mut(std::move(other));
        return res;
    }

    [[nodiscard]] static Product bottom() requires (BoundedLattice<Ts> && ...) {
        return Product(std::tuple<Ts...>{LatticeTraits<Ts>::bottom()...});
    }

    [[nodiscard]] static Product top() requires (BoundedLattice<Ts> && ...) {
        return Product(std::tuple<Ts...>{LatticeTraits<Ts>::top()...});
    }
};

// Specialization for std::array<T, N>: Product<std::array<T, N>>
template <typename T, size_t N>
struct Product<std::array<T, N>> {
    std::array<T, N> values{};

    constexpr Product() = default;
    constexpr explicit Product(std::array<T, N> arr) : values(std::move(arr)) {}

    [[nodiscard]] constexpr bool operator==(const Product& other) const {
        return values == other.values;
    }

    [[nodiscard]] constexpr std::partial_ordering operator<=>(const Product& other) const {
        std::partial_ordering res = std::partial_ordering::equivalent;
        for (size_t i = 0; i < N; ++i) {
            res = detail::combine_product_orderings(
                res, LatticeTraits<T>::partial_cmp(values[i], other.values[i]));
            if (res == std::partial_ordering::unordered) return res;
        }
        return res;
    }

    bool join_mut(const Product& other) requires Lattice<T> {
        bool changed = false;
        for (size_t i = 0; i < N; ++i) {
            changed = LatticeTraits<T>::join_mut(values[i], other.values[i]) || changed;
        }
        return changed;
    }

    bool join_mut(Product&& other) requires Lattice<T> {
        bool changed = false;
        for (size_t i = 0; i < N; ++i) {
            changed = LatticeTraits<T>::join_mut(values[i], std::move(other.values[i])) || changed;
        }
        return changed;
    }

    bool meet_mut(const Product& other) requires Lattice<T> {
        bool changed = false;
        for (size_t i = 0; i < N; ++i) {
            changed = LatticeTraits<T>::meet_mut(values[i], other.values[i]) || changed;
        }
        return changed;
    }

    bool meet_mut(Product&& other) requires Lattice<T> {
        bool changed = false;
        for (size_t i = 0; i < N; ++i) {
            changed = LatticeTraits<T>::meet_mut(values[i], std::move(other.values[i])) || changed;
        }
        return changed;
    }

    [[nodiscard]] Product join(Product other) const requires Lattice<T> {
        Product res = *this;
        res.join_mut(std::move(other));
        return res;
    }

    [[nodiscard]] Product meet(Product other) const requires Lattice<T> {
        Product res = *this;
        res.meet_mut(std::move(other));
        return res;
    }

    [[nodiscard]] static Product bottom() requires BoundedLattice<T> {
        std::array<T, N> arr{};
        for (size_t i = 0; i < N; ++i) arr[i] = LatticeTraits<T>::bottom();
        return Product(std::move(arr));
    }

    [[nodiscard]] static Product top() requires BoundedLattice<T> {
        std::array<T, N> arr{};
        for (size_t i = 0; i < N; ++i) arr[i] = LatticeTraits<T>::top();
        return Product(std::move(arr));
    }
};

template <typename... Ts>
Product(Ts...) -> Product<Ts...>;

template <typename T, size_t N>
Product(std::array<T, N>) -> Product<std::array<T, N>>;

template <typename... Ts>
struct Hash<Product<Ts...>> {
    [[nodiscard]] size_t operator()(const Product<Ts...>& p) const noexcept {
        return hash_value(p.values);
    }
};

} // namespace lattix

namespace std {

template <typename... Ts>
struct tuple_size<lattix::Product<Ts...>> : std::integral_constant<size_t, sizeof...(Ts)> {};

template <size_t I, typename... Ts>
struct tuple_element<I, lattix::Product<Ts...>> {
    using type = std::tuple_element_t<I, std::tuple<Ts...>>;
};

template <typename... Ts>
struct hash<lattix::Product<Ts...>> {
    [[nodiscard]] size_t operator()(const lattix::Product<Ts...>& p) const noexcept {
        return lattix::hash_value(p);
    }
};

} // namespace std
