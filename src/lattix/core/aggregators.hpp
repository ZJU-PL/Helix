#pragma once

#include <algorithm>
#include <concepts>
#include <cstddef>
#include <iterator>
#include <optional>
#include <ranges>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::agg {

// Zero-allocation range containing either 0 or 1 aggregated result.
template <typename T>
class AggResult {
public:
    using value_type = T;
    using iterator = T*;
    using const_iterator = const T*;

    constexpr AggResult() noexcept = default;
    constexpr explicit AggResult(T val) noexcept(std::is_nothrow_move_constructible_v<T>)
        : opt_(std::move(val)) {}

    [[nodiscard]] constexpr bool has_value() const noexcept { return opt_.has_value(); }
    [[nodiscard]] constexpr bool empty() const noexcept { return !opt_.has_value(); }
    [[nodiscard]] constexpr size_t size() const noexcept { return opt_.has_value() ? 1 : 0; }
    [[nodiscard]] constexpr explicit operator bool() const noexcept { return opt_.has_value(); }

    [[nodiscard]] constexpr const T& value() const& { return *opt_; }
    [[nodiscard]] constexpr T& value() & { return *opt_; }
    [[nodiscard]] constexpr T&& value() && { return std::move(*opt_); }

    [[nodiscard]] constexpr const T& operator*() const& noexcept { return *opt_; }
    [[nodiscard]] constexpr T& operator*() & noexcept { return *opt_; }

    [[nodiscard]] constexpr iterator begin() noexcept {
        return opt_.has_value() ? std::addressof(*opt_) : nullptr;
    }
    [[nodiscard]] constexpr iterator end() noexcept {
        return opt_.has_value() ? std::addressof(*opt_) + 1 : nullptr;
    }
    [[nodiscard]] constexpr const_iterator begin() const noexcept {
        return opt_.has_value() ? std::addressof(*opt_) : nullptr;
    }
    [[nodiscard]] constexpr const_iterator end() const noexcept {
        return opt_.has_value() ? std::addressof(*opt_) + 1 : nullptr;
    }

private:
    std::optional<T> opt_;
};

namespace detail {

template <typename T>
struct IsSingleTuple : std::false_type {};

template <typename T>
struct IsSingleTuple<std::tuple<T>> : std::true_type {};

template <typename Elem>
[[nodiscard]] constexpr decltype(auto) unwrap_col(Elem&& elem) noexcept {
    if constexpr (IsSingleTuple<std::remove_cvref_t<Elem>>::value) {
        return std::get<0>(std::forward<Elem>(elem));
    } else {
        return std::forward<Elem>(elem);
    }
}

template <typename Range>
using UnwrappedValueT = std::remove_cvref_t<
    decltype(unwrap_col(*std::ranges::begin(std::declval<Range&>())))>;

} // namespace detail

struct MinFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] auto operator()(Range&& range) const -> AggResult<detail::UnwrappedValueT<Range>> {
        using T = detail::UnwrappedValueT<Range>;
        auto it = std::ranges::begin(range);
        auto end = std::ranges::end(range);
        if (it == end) {
            return AggResult<T>{};
        }
        T best = detail::unwrap_col(*it);
        ++it;
        for (; it != end; ++it) {
            const auto& v = detail::unwrap_col(*it);
            if (v < best) {
                best = v;
            }
        }
        return AggResult<T>(std::move(best));
    }
};

struct MaxFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] auto operator()(Range&& range) const -> AggResult<detail::UnwrappedValueT<Range>> {
        using T = detail::UnwrappedValueT<Range>;
        auto it = std::ranges::begin(range);
        auto end = std::ranges::end(range);
        if (it == end) {
            return AggResult<T>{};
        }
        T best = detail::unwrap_col(*it);
        ++it;
        for (; it != end; ++it) {
            const auto& v = detail::unwrap_col(*it);
            if (best < v) {
                best = v;
            }
        }
        return AggResult<T>(std::move(best));
    }
};

struct SumFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] auto operator()(Range&& range) const -> AggResult<detail::UnwrappedValueT<Range>> {
        using T = detail::UnwrappedValueT<Range>;
        T acc{};
        for (auto&& elem : range) {
            acc = acc + detail::unwrap_col(elem);
        }
        return AggResult<T>(std::move(acc));
    }
};

struct CountFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] AggResult<size_t> operator()(Range&& range) const {
        if constexpr (std::ranges::sized_range<Range>) {
            return AggResult<size_t>(static_cast<size_t>(std::ranges::size(range)));
        } else {
            size_t n = 0;
            for (auto it = std::ranges::begin(range), end = std::ranges::end(range); it != end; ++it) {
                ++n;
            }
            return AggResult<size_t>(n);
        }
    }
};

struct MeanFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] AggResult<double> operator()(Range&& range) const {
        double sum = 0.0;
        size_t n = 0;
        for (auto&& elem : range) {
            sum += static_cast<double>(detail::unwrap_col(elem));
            ++n;
        }
        if (n == 0) {
            return AggResult<double>{};
        }
        return AggResult<double>(sum / static_cast<double>(n));
    }
};

struct PercentileFn {
    double p = 50.0;

    template <std::ranges::input_range Range>
    [[nodiscard]] auto operator()(Range&& range) const -> AggResult<detail::UnwrappedValueT<Range>> {
        using T = detail::UnwrappedValueT<Range>;
        std::vector<T> sorted;
        if constexpr (std::ranges::sized_range<Range>) {
            sorted.reserve(static_cast<size_t>(std::ranges::size(range)));
        }
        for (auto&& elem : range) {
            sorted.push_back(detail::unwrap_col(elem));
        }
        if (sorted.empty()) {
            return AggResult<T>{};
        }
        std::sort(sorted.begin(), sorted.end());
        double clamped = p < 0.0 ? 0.0 : (p > 100.0 ? 100.0 : p);
        size_t idx = static_cast<size_t>(static_cast<double>(sorted.size()) * clamped / 100.0);
        if (idx >= sorted.size()) {
            idx = sorted.size() - 1;
        }
        return AggResult<T>(std::move(sorted[idx]));
    }
};

struct NotAggFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] AggResult<std::tuple<>> operator()(Range&& range) const {
        if (std::ranges::begin(range) == std::ranges::end(range)) {
            return AggResult<std::tuple<>>(std::tuple<>{});
        }
        return AggResult<std::tuple<>>{};
    }
};

inline constexpr MinFn min{};
inline constexpr MaxFn max{};
inline constexpr SumFn sum{};
inline constexpr CountFn count{};
inline constexpr MeanFn mean{};
inline constexpr NotAggFn not_agg{};
inline constexpr NotAggFn not_{};

[[nodiscard]] inline constexpr PercentileFn percentile(double p) noexcept {
    return PercentileFn{p};
}

// Adapter allowing user-defined custom aggregators returning either a range or std::optional<T>.
template <typename Fn, std::ranges::input_range Range>
[[nodiscard]] inline auto invoke_aggregator(Fn&& fn, Range&& range) {
    using Ret = std::remove_cvref_t<decltype(std::forward<Fn>(fn)(std::forward<Range>(range)))>;
    if constexpr (std::ranges::input_range<Ret>) {
        return std::forward<Fn>(fn)(std::forward<Range>(range));
    } else {
        // Expect std::optional<T>
        auto opt = std::forward<Fn>(fn)(std::forward<Range>(range));
        using Inner = typename Ret::value_type;
        if (opt.has_value()) {
            return AggResult<Inner>(std::move(*opt));
        }
        return AggResult<Inner>{};
    }
}

} // namespace lattix::agg
