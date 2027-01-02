#pragma once

#include <compare>
#include <concepts>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>

namespace lattix {

namespace detail {

template <typename T>
concept HasMemberLattice = requires(T& a, T b, const T& ca, const T& cb) {
    { a.join_mut(std::move(b)) } -> std::same_as<bool>;
    { a.meet_mut(std::move(b)) } -> std::same_as<bool>;
    { ca <=> cb } -> std::convertible_to<std::partial_ordering>;
};

template <typename T>
concept HasMemberBounds = requires {
    { T::bottom() } -> std::same_as<T>;
    { T::top() } -> std::same_as<T>;
};

template <typename T>
inline constexpr bool kIsLatticeIntegral =
    (std::is_integral_v<T> && !std::is_same_v<std::remove_cv_t<T>, bool>)
#if defined(__SIZEOF_INT128__)
    || std::is_same_v<std::remove_cv_t<T>, __int128>
    || std::is_same_v<std::remove_cv_t<T>, unsigned __int128>
#endif
    ;

} // namespace detail

// Primary LatticeTraits customization point.
// Automatically adapts any user type providing `join_mut`, `meet_mut`, `operator<=>`,
// and optionally static `bottom()` / `top()`.
template <typename T, typename Enable = void>
struct LatticeTraits;

template <detail::HasMemberLattice T>
struct LatticeTraits<T> {
    static bool join_mut(T& self, const T& other) {
        T copy = other;
        return self.join_mut(std::move(copy));
    }

    static bool join_mut(T& self, T&& other) {
        return self.join_mut(std::move(other));
    }

    static bool meet_mut(T& self, const T& other) {
        T copy = other;
        return self.meet_mut(std::move(copy));
    }

    static bool meet_mut(T& self, T&& other) {
        return self.meet_mut(std::move(other));
    }

    [[nodiscard]] static std::partial_ordering partial_cmp(const T& a, const T& b) {
        return a <=> b;
    }

    [[nodiscard]] static T bottom() requires detail::HasMemberBounds<T> {
        return T::bottom();
    }

    [[nodiscard]] static T top() requires detail::HasMemberBounds<T> {
        return T::top();
    }
};

// C++20 Lattice and BoundedLattice concepts.
template <typename T>
concept Lattice = requires(T& a, T b, const T& ca, const T& cb) {
    { LatticeTraits<std::remove_cvref_t<T>>::join_mut(a, std::move(b)) } -> std::same_as<bool>;
    { LatticeTraits<std::remove_cvref_t<T>>::meet_mut(a, std::move(b)) } -> std::same_as<bool>;
    { LatticeTraits<std::remove_cvref_t<T>>::partial_cmp(ca, cb) }
        -> std::convertible_to<std::partial_ordering>;
};

template <typename T>
concept BoundedLattice = Lattice<T> && requires {
    { LatticeTraits<std::remove_cvref_t<T>>::bottom() } -> std::same_as<std::remove_cvref_t<T>>;
    { LatticeTraits<std::remove_cvref_t<T>>::top() } -> std::same_as<std::remove_cvref_t<T>>;
};

// Unified free-function operations dispatching to LatticeTraits<T>.
template <Lattice T>
inline bool lattice_join_mut(T& self, const T& other) {
    return LatticeTraits<T>::join_mut(self, other);
}

template <Lattice T>
inline bool lattice_join_mut(T& self, T&& other) {
    return LatticeTraits<T>::join_mut(self, std::move(other));
}

template <Lattice T>
inline bool lattice_meet_mut(T& self, const T& other) {
    return LatticeTraits<T>::meet_mut(self, other);
}

template <Lattice T>
inline bool lattice_meet_mut(T& self, T&& other) {
    return LatticeTraits<T>::meet_mut(self, std::move(other));
}

template <Lattice T>
[[nodiscard]] inline T lattice_join(T a, T b) {
    LatticeTraits<T>::join_mut(a, std::move(b));
    return a;
}

template <Lattice T>
[[nodiscard]] inline T lattice_meet(T a, T b) {
    LatticeTraits<T>::meet_mut(a, std::move(b));
    return a;
}

template <Lattice T>
[[nodiscard]] inline std::partial_ordering lattice_partial_cmp(const T& a, const T& b) {
    return LatticeTraits<T>::partial_cmp(a, b);
}

template <BoundedLattice T>
[[nodiscard]] inline T lattice_bottom() {
    return LatticeTraits<T>::bottom();
}

template <BoundedLattice T>
[[nodiscard]] inline T lattice_top() {
    return LatticeTraits<T>::top();
}

// Concise aliases in namespace lattix.
template <Lattice T>
inline bool join_mut(T& self, const T& other) {
    return lattice_join_mut(self, other);
}

template <Lattice T>
inline bool join_mut(T& self, T&& other) {
    return lattice_join_mut(self, std::move(other));
}

template <Lattice T>
inline bool meet_mut(T& self, const T& other) {
    return lattice_meet_mut(self, other);
}

template <Lattice T>
inline bool meet_mut(T& self, T&& other) {
    return lattice_meet_mut(self, std::move(other));
}

template <Lattice T>
[[nodiscard]] inline T join(T a, T b) {
    return lattice_join(std::move(a), std::move(b));
}

template <Lattice T>
[[nodiscard]] inline T meet(T a, T b) {
    return lattice_meet(std::move(a), std::move(b));
}

// ============================================================================
// Standard Type Specializations
// ============================================================================

// bool
template <>
struct LatticeTraits<bool> {
    static constexpr bool join_mut(bool& self, bool other) noexcept {
        if (!self && other) {
            self = true;
            return true;
        }
        return false;
    }

    static constexpr bool meet_mut(bool& self, bool other) noexcept {
        if (self && !other) {
            self = false;
            return true;
        }
        return false;
    }

    [[nodiscard]] static constexpr std::partial_ordering partial_cmp(bool a, bool b) noexcept {
        return a <=> b;
    }

    [[nodiscard]] static constexpr bool bottom() noexcept { return false; }
    [[nodiscard]] static constexpr bool top() noexcept { return true; }
};

// All signed & unsigned integer types (including 128-bit when supported)
template <typename T>
struct LatticeTraits<T, std::enable_if_t<detail::kIsLatticeIntegral<T>>> {
    static constexpr bool join_mut(T& self, T other) noexcept {
        if (self < other) {
            self = other;
            return true;
        }
        return false;
    }

    static constexpr bool meet_mut(T& self, T other) noexcept {
        if (self > other) {
            self = other;
            return true;
        }
        return false;
    }

    [[nodiscard]] static constexpr std::partial_ordering partial_cmp(T a, T b) noexcept {
        if (a < b) return std::partial_ordering::less;
        if (a > b) return std::partial_ordering::greater;
        return std::partial_ordering::equivalent;
    }

    [[nodiscard]] static constexpr T bottom() noexcept {
#if defined(__SIZEOF_INT128__)
        if constexpr (std::is_same_v<T, unsigned __int128>) {
            return static_cast<unsigned __int128>(0);
        } else if constexpr (std::is_same_v<T, __int128>) {
            return static_cast<__int128>(static_cast<unsigned __int128>(1) << 127);
        } else
#endif
        {
            return std::numeric_limits<T>::min();
        }
    }

    [[nodiscard]] static constexpr T top() noexcept {
#if defined(__SIZEOF_INT128__)
        if constexpr (std::is_same_v<T, unsigned __int128>) {
            return ~static_cast<unsigned __int128>(0);
        } else if constexpr (std::is_same_v<T, __int128>) {
            return static_cast<__int128>((~static_cast<unsigned __int128>(0)) >> 1);
        } else
#endif
        {
            return std::numeric_limits<T>::max();
        }
    }
};

// std::optional<T>: std::nullopt < Some(x)
template <Lattice T>
struct LatticeTraits<std::optional<T>> {
    static bool join_mut(std::optional<T>& self, const std::optional<T>& other) {
        if (!other.has_value()) return false;
        if (!self.has_value()) {
            self = other;
            return true;
        }
        return LatticeTraits<T>::join_mut(*self, *other);
    }

    static bool join_mut(std::optional<T>& self, std::optional<T>&& other) {
        if (!other.has_value()) return false;
        if (!self.has_value()) {
            self = std::move(other);
            return true;
        }
        return LatticeTraits<T>::join_mut(*self, std::move(*other));
    }

    static bool meet_mut(std::optional<T>& self, const std::optional<T>& other) {
        if (!self.has_value()) return false;
        if (!other.has_value()) {
            self.reset();
            return true;
        }
        return LatticeTraits<T>::meet_mut(*self, *other);
    }

    static bool meet_mut(std::optional<T>& self, std::optional<T>&& other) {
        if (!self.has_value()) return false;
        if (!other.has_value()) {
            self.reset();
            return true;
        }
        return LatticeTraits<T>::meet_mut(*self, std::move(*other));
    }

    [[nodiscard]] static std::partial_ordering partial_cmp(
        const std::optional<T>& a, const std::optional<T>& b) {
        if (!a.has_value() && !b.has_value()) return std::partial_ordering::equivalent;
        if (!a.has_value()) return std::partial_ordering::less;
        if (!b.has_value()) return std::partial_ordering::greater;
        return LatticeTraits<T>::partial_cmp(*a, *b);
    }

    [[nodiscard]] static std::optional<T> bottom() requires BoundedLattice<T> {
        return std::nullopt;
    }

    [[nodiscard]] static std::optional<T> top() requires BoundedLattice<T> {
        return std::optional<T>(LatticeTraits<T>::top());
    }
};

// std::shared_ptr<T> with Copy-on-Write via use_count() == 1 (matches Rust Arc<T>)
template <Lattice T>
requires std::copy_constructible<T>
struct LatticeTraits<std::shared_ptr<T>> {
    static bool join_mut(std::shared_ptr<T>& self, const std::shared_ptr<T>& other) {
        if (self == other || !other) return false;
        if (!self) {
            self = other;
            return true;
        }
        const auto ord = LatticeTraits<T>::partial_cmp(*self, *other);
        if (ord == std::partial_ordering::greater || ord == std::partial_ordering::equivalent) {
            return false;
        }
        if (ord == std::partial_ordering::less) {
            self = other;
            return true;
        }
        // Incomparable: Copy-on-Write if shared.
        if (self.use_count() != 1) {
            self = std::make_shared<T>(*self);
        }
        return LatticeTraits<T>::join_mut(*self, *other);
    }

    static bool join_mut(std::shared_ptr<T>& self, std::shared_ptr<T>&& other) {
        if (self == other || !other) return false;
        if (!self) {
            self = std::move(other);
            return true;
        }
        const auto ord = LatticeTraits<T>::partial_cmp(*self, *other);
        if (ord == std::partial_ordering::greater || ord == std::partial_ordering::equivalent) {
            return false;
        }
        if (ord == std::partial_ordering::less) {
            self = std::move(other);
            return true;
        }
        if (self.use_count() != 1) {
            self = std::make_shared<T>(*self);
        }
        if (other.use_count() == 1) {
            return LatticeTraits<T>::join_mut(*self, std::move(*other));
        }
        return LatticeTraits<T>::join_mut(*self, *other);
    }

    static bool meet_mut(std::shared_ptr<T>& self, const std::shared_ptr<T>& other) {
        if (self == other || !self) return false;
        if (!other) {
            self.reset();
            return true;
        }
        const auto ord = LatticeTraits<T>::partial_cmp(*self, *other);
        if (ord == std::partial_ordering::less || ord == std::partial_ordering::equivalent) {
            return false;
        }
        if (ord == std::partial_ordering::greater) {
            self = other;
            return true;
        }
        if (self.use_count() != 1) {
            self = std::make_shared<T>(*self);
        }
        return LatticeTraits<T>::meet_mut(*self, *other);
    }

    static bool meet_mut(std::shared_ptr<T>& self, std::shared_ptr<T>&& other) {
        if (self == other || !self) return false;
        if (!other) {
            self.reset();
            return true;
        }
        const auto ord = LatticeTraits<T>::partial_cmp(*self, *other);
        if (ord == std::partial_ordering::less || ord == std::partial_ordering::equivalent) {
            return false;
        }
        if (ord == std::partial_ordering::greater) {
            self = std::move(other);
            return true;
        }
        if (self.use_count() != 1) {
            self = std::make_shared<T>(*self);
        }
        if (other.use_count() == 1) {
            return LatticeTraits<T>::meet_mut(*self, std::move(*other));
        }
        return LatticeTraits<T>::meet_mut(*self, *other);
    }

    [[nodiscard]] static std::partial_ordering partial_cmp(
        const std::shared_ptr<T>& a, const std::shared_ptr<T>& b) {
        if (a == b) return std::partial_ordering::equivalent;
        if (!a) return std::partial_ordering::less;
        if (!b) return std::partial_ordering::greater;
        return LatticeTraits<T>::partial_cmp(*a, *b);
    }

    [[nodiscard]] static std::shared_ptr<T> bottom() requires BoundedLattice<T> {
        return std::make_shared<T>(LatticeTraits<T>::bottom());
    }

    [[nodiscard]] static std::shared_ptr<T> top() requires BoundedLattice<T> {
        return std::make_shared<T>(LatticeTraits<T>::top());
    }
};

// std::unique_ptr<T> (matches Rust Box<T>)
template <Lattice T>
struct LatticeTraits<std::unique_ptr<T>> {
    static bool join_mut(std::unique_ptr<T>& self, std::unique_ptr<T>&& other) {
        if (self.get() == other.get() || !other) return false;
        if (!self) {
            self = std::move(other);
            return true;
        }
        return LatticeTraits<T>::join_mut(*self, std::move(*other));
    }

    static bool join_mut(std::unique_ptr<T>& self, const std::unique_ptr<T>& other)
        requires std::copy_constructible<T> {
        if (self.get() == other.get() || !other) return false;
        if (!self) {
            self = std::make_unique<T>(*other);
            return true;
        }
        return LatticeTraits<T>::join_mut(*self, *other);
    }

    static bool meet_mut(std::unique_ptr<T>& self, std::unique_ptr<T>&& other) {
        if (self.get() == other.get() || !self) return false;
        if (!other) {
            self.reset();
            return true;
        }
        return LatticeTraits<T>::meet_mut(*self, std::move(*other));
    }

    static bool meet_mut(std::unique_ptr<T>& self, const std::unique_ptr<T>& other)
        requires std::copy_constructible<T> {
        if (self.get() == other.get() || !self) return false;
        if (!other) {
            self.reset();
            return true;
        }
        return LatticeTraits<T>::meet_mut(*self, *other);
    }

    [[nodiscard]] static std::partial_ordering partial_cmp(
        const std::unique_ptr<T>& a, const std::unique_ptr<T>& b) {
        if (a.get() == b.get()) return std::partial_ordering::equivalent;
        if (!a) return std::partial_ordering::less;
        if (!b) return std::partial_ordering::greater;
        return LatticeTraits<T>::partial_cmp(*a, *b);
    }

    [[nodiscard]] static std::unique_ptr<T> bottom() requires BoundedLattice<T> {
        return std::make_unique<T>(LatticeTraits<T>::bottom());
    }

    [[nodiscard]] static std::unique_ptr<T> top() requires BoundedLattice<T> {
        return std::make_unique<T>(LatticeTraits<T>::top());
    }
};

} // namespace lattix
