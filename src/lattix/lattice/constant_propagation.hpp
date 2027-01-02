#pragma once

#include "lattix/core/extract.hpp"
#include "lattix/core/hash.hpp"
#include "lattix/lattice/lattice.hpp"

#include <cassert>
#include <compare>
#include <cstdint>
#include <functional>
#include <optional>
#include <utility>

namespace lattix {

// Flat constant-propagation lattice:
//   Bottom < Constant(x) < Top
//   Constant(x) == Constant(y) iff x == y; distinct constants are incomparable.
template <typename T>
class ConstProp {
public:
    using value_type = T;

    enum class Kind : uint8_t {
        Bottom = 0,
        Constant = 1,
        Top = 2,
    };

    constexpr ConstProp() noexcept : kind_(Kind::Bottom), val_(std::nullopt) {}

    [[nodiscard]] static constexpr ConstProp bottom() noexcept {
        return ConstProp(Kind::Bottom);
    }

    [[nodiscard]] static constexpr ConstProp top() noexcept {
        return ConstProp(Kind::Top);
    }

    [[nodiscard]] static ConstProp constant(const T& v) {
        return ConstProp(Kind::Constant, v);
    }

    [[nodiscard]] static ConstProp constant(T&& v) {
        return ConstProp(Kind::Constant, std::move(v));
    }

    [[nodiscard]] constexpr Kind kind() const noexcept { return kind_; }
    [[nodiscard]] constexpr bool is_bottom() const noexcept { return kind_ == Kind::Bottom; }
    [[nodiscard]] constexpr bool is_constant() const noexcept { return kind_ == Kind::Constant; }
    [[nodiscard]] constexpr bool is_top() const noexcept { return kind_ == Kind::Top; }

    [[nodiscard]] const T& value() const {
        assert(kind_ == Kind::Constant && val_.has_value());
        return *val_;
    }

    [[nodiscard]] const T* get_constant() const noexcept {
        return (kind_ == Kind::Constant && val_.has_value()) ? std::addressof(*val_) : nullptr;
    }

    [[nodiscard]] T* get_constant() noexcept {
        return (kind_ == Kind::Constant && val_.has_value()) ? std::addressof(*val_) : nullptr;
    }

    [[nodiscard]] bool operator==(const ConstProp& other) const {
        if (kind_ != other.kind_) return false;
        if (kind_ == Kind::Constant) return *val_ == *other.val_;
        return true;
    }

    [[nodiscard]] std::partial_ordering operator<=>(const ConstProp& other) const {
        if (kind_ == Kind::Bottom) {
            return other.kind_ == Kind::Bottom ? std::partial_ordering::equivalent
                                               : std::partial_ordering::less;
        }
        if (kind_ == Kind::Top) {
            return other.kind_ == Kind::Top ? std::partial_ordering::equivalent
                                            : std::partial_ordering::greater;
        }
        // kind_ == Kind::Constant
        if (other.kind_ == Kind::Bottom) return std::partial_ordering::greater;
        if (other.kind_ == Kind::Top) return std::partial_ordering::less;
        return (*val_ == *other.val_) ? std::partial_ordering::equivalent
                                      : std::partial_ordering::unordered;
    }

    bool join_mut(const ConstProp& other) {
        if (other.kind_ == Kind::Bottom || kind_ == Kind::Top) return false;
        if (kind_ == Kind::Bottom) {
            kind_ = other.kind_;
            val_ = other.val_;
            return true;
        }
        // kind_ == Constant
        if (other.kind_ == Kind::Constant && *val_ == *other.val_) {
            return false;
        }
        kind_ = Kind::Top;
        val_.reset();
        return true;
    }

    bool join_mut(ConstProp&& other) {
        if (other.kind_ == Kind::Bottom || kind_ == Kind::Top) return false;
        if (kind_ == Kind::Bottom) {
            kind_ = other.kind_;
            val_ = std::move(other.val_);
            return true;
        }
        if (other.kind_ == Kind::Constant && *val_ == *other.val_) {
            return false;
        }
        kind_ = Kind::Top;
        val_.reset();
        return true;
    }

    bool meet_mut(const ConstProp& other) {
        if (kind_ == Kind::Bottom || other.kind_ == Kind::Top) return false;
        if (kind_ == Kind::Top) {
            kind_ = other.kind_;
            val_ = other.val_;
            return true;
        }
        // kind_ == Constant
        if (other.kind_ == Kind::Constant && *val_ == *other.val_) {
            return false;
        }
        kind_ = Kind::Bottom;
        val_.reset();
        return true;
    }

    bool meet_mut(ConstProp&& other) {
        if (kind_ == Kind::Bottom || other.kind_ == Kind::Top) return false;
        if (kind_ == Kind::Top) {
            kind_ = other.kind_;
            val_ = std::move(other.val_);
            return true;
        }
        if (other.kind_ == Kind::Constant && *val_ == *other.val_) {
            return false;
        }
        kind_ = Kind::Bottom;
        val_.reset();
        return true;
    }

    [[nodiscard]] ConstProp join(ConstProp other) const {
        ConstProp res = *this;
        res.join_mut(std::move(other));
        return res;
    }

    [[nodiscard]] ConstProp meet(ConstProp other) const {
        ConstProp res = *this;
        res.meet_mut(std::move(other));
        return res;
    }

private:
    explicit constexpr ConstProp(Kind k) noexcept : kind_(k), val_(std::nullopt) {}
    ConstProp(Kind k, const T& v) : kind_(k), val_(v) {}
    ConstProp(Kind k, T&& v) : kind_(k), val_(std::move(v)) {}

    Kind kind_;
    std::optional<T> val_;
};

// Rust Ascent name alias.
template <typename T>
using ConstPropagation = ConstProp<T>;

template <typename T>
struct Hash<ConstProp<T>> {
    [[nodiscard]] size_t operator()(const ConstProp<T>& cp) const noexcept {
        if (cp.is_bottom()) return static_cast<size_t>(kWySecret0);
        if (cp.is_top()) return static_cast<size_t>(kWySecret1);
        return static_cast<size_t>(
            wyhash_mix(kWySecret2, static_cast<uint64_t>(hash_value(cp.value()))));
    }
};

template <typename T>
struct Extractor<ConstantTag, ConstProp<T>> {
    [[nodiscard]] static const T* apply(const ConstProp<T>& cp) noexcept {
        return cp.get_constant();
    }
    [[nodiscard]] static T* apply(ConstProp<T>& cp) noexcept {
        return cp.get_constant();
    }
};

template <typename T>
struct Matcher<TopTag, ConstProp<T>> {
    [[nodiscard]] static bool apply(const ConstProp<T>& cp) noexcept { return cp.is_top(); }
};

template <typename T>
struct Matcher<BottomTag, ConstProp<T>> {
    [[nodiscard]] static bool apply(const ConstProp<T>& cp) noexcept { return cp.is_bottom(); }
};

} // namespace lattix

template <typename T>
struct std::hash<lattix::ConstProp<T>> {
    [[nodiscard]] size_t operator()(const lattix::ConstProp<T>& cp) const noexcept {
        return lattix::hash_value(cp);
    }
};
