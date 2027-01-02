#pragma once

#include <memory>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>
#include <variant>

namespace lattix {

// Standard pattern tags used by Lattix's `?pat` lowering.
struct SomeTag {};
struct NoneTag {};
struct DualTag {};
struct OrdLatticeTag {};
struct ConstantTag {};
struct TopTag {};
struct BottomTag {};
struct TupleTag {};

template <typename Alt>
struct VariantAltTag {};

// Primary customization point for `?Tag(x)` value extraction.
// Specializations provide:
//   static const Extracted* apply(const T& v) noexcept;
// (returning nullptr on pattern mismatch, or pointer to extracted value/subobject).
template <typename Tag, typename T, typename Enable = void>
struct Extractor;

// Primary customization point for nullary `?Tag` pattern matching (e.g. ?None, ?Top, ?Bottom).
template <typename Tag, typename T, typename Enable = void>
struct Matcher;

// std::optional<T>: ?Some(x) and ?None
template <typename T>
struct Extractor<SomeTag, std::optional<T>> {
    [[nodiscard]] static const T* apply(const std::optional<T>& opt) noexcept {
        return opt.has_value() ? std::addressof(*opt) : nullptr;
    }
    [[nodiscard]] static T* apply(std::optional<T>& opt) noexcept {
        return opt.has_value() ? std::addressof(*opt) : nullptr;
    }
};

template <typename T>
struct Matcher<NoneTag, std::optional<T>> {
    [[nodiscard]] static bool apply(const std::optional<T>& opt) noexcept {
        return !opt.has_value();
    }
};

// Raw and smart pointers: ?Some(x) and ?None
template <typename T>
struct Extractor<SomeTag, T*> {
    [[nodiscard]] static T* apply(T* p) noexcept { return p; }
};

template <typename T>
struct Matcher<NoneTag, T*> {
    [[nodiscard]] static bool apply(T* p) noexcept { return p == nullptr; }
};

template <typename T>
struct Extractor<SomeTag, std::shared_ptr<T>> {
    [[nodiscard]] static const T* apply(const std::shared_ptr<T>& p) noexcept { return p.get(); }
    [[nodiscard]] static T* apply(std::shared_ptr<T>& p) noexcept { return p.get(); }
};

template <typename T>
struct Matcher<NoneTag, std::shared_ptr<T>> {
    [[nodiscard]] static bool apply(const std::shared_ptr<T>& p) noexcept { return p == nullptr; }
};

template <typename T>
struct Extractor<SomeTag, std::unique_ptr<T>> {
    [[nodiscard]] static const T* apply(const std::unique_ptr<T>& p) noexcept { return p.get(); }
    [[nodiscard]] static T* apply(std::unique_ptr<T>& p) noexcept { return p.get(); }
};

template <typename T>
struct Matcher<NoneTag, std::unique_ptr<T>> {
    [[nodiscard]] static bool apply(const std::unique_ptr<T>& p) noexcept { return p == nullptr; }
};

// std::variant<Ts...>: ?AltType(x)
template <typename Alt, typename... Ts>
struct Extractor<VariantAltTag<Alt>, std::variant<Ts...>> {
    [[nodiscard]] static const Alt* apply(const std::variant<Ts...>& v) noexcept {
        return std::get_if<Alt>(&v);
    }
    [[nodiscard]] static Alt* apply(std::variant<Ts...>& v) noexcept {
        return std::get_if<Alt>(&v);
    }
};

// Tuples & pairs: ?(a, b, ...)
template <typename... Ts>
struct Extractor<TupleTag, std::tuple<Ts...>> {
    [[nodiscard]] static const std::tuple<Ts...>* apply(const std::tuple<Ts...>& t) noexcept {
        return std::addressof(t);
    }
    [[nodiscard]] static std::tuple<Ts...>* apply(std::tuple<Ts...>& t) noexcept {
        return std::addressof(t);
    }
};

template <typename A, typename B>
struct Extractor<TupleTag, std::pair<A, B>> {
    [[nodiscard]] static const std::pair<A, B>* apply(const std::pair<A, B>& p) noexcept {
        return std::addressof(p);
    }
    [[nodiscard]] static std::pair<A, B>* apply(std::pair<A, B>& p) noexcept {
        return std::addressof(p);
    }
};

// Unified dispatch entry points for codegen & user code.
template <typename Tag, typename T>
[[nodiscard]] inline auto extract(T&& val) noexcept {
    return Extractor<Tag, std::remove_cvref_t<T>>::apply(std::forward<T>(val));
}

template <typename Tag, typename T>
[[nodiscard]] inline bool match_tag(const T& val) noexcept {
    return Matcher<Tag, std::remove_cvref_t<T>>::apply(val);
}

// Convenience helpers for common Lattix patterns.
template <typename T>
[[nodiscard]] inline auto extract_some(T&& val) noexcept {
    return extract<SomeTag>(std::forward<T>(val));
}

template <typename T>
[[nodiscard]] inline bool match_none(const T& val) noexcept {
    return match_tag<NoneTag>(val);
}

template <typename Alt, typename T>
[[nodiscard]] inline auto extract_variant(T&& val) noexcept {
    return extract<VariantAltTag<Alt>>(std::forward<T>(val));
}

template <typename T>
[[nodiscard]] inline auto extract_dual(T&& val) noexcept {
    return extract<DualTag>(std::forward<T>(val));
}

template <typename T>
[[nodiscard]] inline auto extract_ord_lattice(T&& val) noexcept {
    return extract<OrdLatticeTag>(std::forward<T>(val));
}

template <typename T>
[[nodiscard]] inline auto extract_constant(T&& val) noexcept {
    return extract<ConstantTag>(std::forward<T>(val));
}

template <typename T>
[[nodiscard]] inline bool match_top(const T& val) noexcept {
    return match_tag<TopTag>(val);
}

template <typename T>
[[nodiscard]] inline bool match_bottom(const T& val) noexcept {
    return match_tag<BottomTag>(val);
}

} // namespace lattix
