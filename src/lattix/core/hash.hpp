#pragma once

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace lattix {

inline constexpr uint64_t kFxHashSeed = 0x517cc1b727220a95ULL;
inline constexpr uint64_t kFx2Mult = 0xf1357aea2e62a9c5ULL;
inline constexpr uint64_t kWySecret0 = 0xa0761d6478bd642fULL;
inline constexpr uint64_t kWySecret1 = 0xe7037ed1a0b428dbULL;
inline constexpr uint64_t kWySecret2 = 0x8ebc6af09c88c6e3ULL;
inline constexpr uint64_t kWySecret3 = 0x589965cc75374cc3ULL;

[[nodiscard]] inline constexpr uint64_t fx2_finish(uint64_t state) noexcept {
    return std::rotl(state, 26);
}

[[nodiscard]] inline constexpr uint64_t wyhash_mix(uint64_t a, uint64_t b) noexcept {
#if defined(__SIZEOF_INT128__)
    __uint128_t r = static_cast<__uint128_t>(a) * static_cast<__uint128_t>(b);
    return static_cast<uint64_t>(r) ^ static_cast<uint64_t>(r >> 64);
#else
    uint64_t ha = a >> 32;
    uint64_t hb = b >> 32;
    uint64_t la = static_cast<uint32_t>(a);
    uint64_t lb = static_cast<uint32_t>(b);
    uint64_t rh = ha * hb;
    uint64_t rm0 = ha * lb;
    uint64_t rm1 = hb * la;
    uint64_t rl = la * lb;
    uint64_t t = rl + (rm0 << 32);
    uint64_t c = t < rl ? 1ULL : 0ULL;
    uint64_t lo = t + (rm1 << 32);
    c += lo < t ? 1ULL : 0ULL;
    uint64_t hi = rh + (rm0 >> 32) + (rm1 >> 32) + c;
    return lo ^ hi;
#endif
}

[[nodiscard]] inline constexpr uint64_t fx_hash_mix64(uint64_t x) noexcept {
    return wyhash_mix(x ^ kWySecret0, kWySecret1);
}

[[nodiscard]] inline uint64_t wyhash_read4(const uint8_t* p) noexcept {
    uint32_t v = 0;
    std::memcpy(&v, p, sizeof(v));
    return static_cast<uint64_t>(v);
}

[[nodiscard]] inline uint64_t wyhash_read8(const uint8_t* p) noexcept {
    uint64_t v = 0;
    std::memcpy(&v, p, sizeof(v));
    return v;
}

[[nodiscard]] inline uint64_t wyhash_bytes(const void* data, size_t len, uint64_t seed = 0) noexcept {
    const auto* p = static_cast<const uint8_t*>(data);
    seed ^= wyhash_mix(seed ^ kWySecret0, kWySecret1);
    uint64_t a = 0;
    uint64_t b = 0;
    if (len <= 16) {
        if (len >= 4) {
            a = (wyhash_read4(p) << 32) | wyhash_read4(p + ((len >> 3) << 2));
            b = (wyhash_read4(p + len - 4) << 32) | wyhash_read4(p + len - 4 - ((len >> 3) << 2));
        } else if (len > 0) {
            a = (static_cast<uint64_t>(p[0]) << 16) |
                (static_cast<uint64_t>(p[len >> 1]) << 8) |
                static_cast<uint64_t>(p[len - 1]);
            b = 0;
        }
    } else {
        size_t i = len;
        if (i > 48) {
            uint64_t see1 = seed;
            uint64_t see2 = seed;
            do {
                seed = wyhash_mix(wyhash_read8(p) ^ kWySecret1, wyhash_read8(p + 8) ^ seed);
                see1 = wyhash_mix(wyhash_read8(p + 16) ^ kWySecret2, wyhash_read8(p + 24) ^ see1);
                see2 = wyhash_mix(wyhash_read8(p + 32) ^ kWySecret3, wyhash_read8(p + 40) ^ see2);
                p += 48;
                i -= 48;
            } while (i > 48);
            seed ^= see1 ^ see2;
        }
        while (i > 16) {
            seed = wyhash_mix(wyhash_read8(p) ^ kWySecret1, wyhash_read8(p + 8) ^ seed);
            i -= 16;
            p += 16;
        }
        a = wyhash_read8(p + i - 16);
        b = wyhash_read8(p + i - 8);
    }
    return wyhash_mix(kWySecret1 ^ static_cast<uint64_t>(len), wyhash_mix(a ^ kWySecret1, b ^ seed));
}

class FxHasher {
public:
    constexpr FxHasher() noexcept = default;
    explicit constexpr FxHasher(uint64_t seed) noexcept : state_(seed) {}

    constexpr void write_u64(uint64_t word) noexcept {
        state_ = (std::rotl(state_, 5) ^ word) * kFxHashSeed;
    }

    void write_bytes(const void* data, size_t len) noexcept {
        write_u64(wyhash_bytes(data, len, state_));
    }

    [[nodiscard]] constexpr uint64_t finish() const noexcept {
        return fx_hash_mix64(state_);
    }

private:
    uint64_t state_ = 0;
};

inline constexpr void hash_combine(size_t& seed, size_t value) noexcept {
    seed = static_cast<size_t>(
        (std::rotl(static_cast<uint64_t>(seed), 5) ^ static_cast<uint64_t>(value)) * kFxHashSeed);
}

// Primary customization point for Lattix hashing.
template <typename T, typename Enable = void>
struct Hash {
    [[nodiscard]] size_t operator()(const T& v) const noexcept {
        return static_cast<size_t>(fx_hash_mix64(static_cast<uint64_t>(std::hash<T>{}(v))));
    }
};

template <typename T>
[[nodiscard]] inline size_t hash_value(const T& v) noexcept {
    return Hash<std::remove_cvref_t<T>>{}(v);
}

// Integral & enum specializations (fast low-discrepancy Fibonacci/Fx2 mixer).
template <typename T>
struct Hash<T, std::enable_if_t<std::is_integral_v<T> || std::is_enum_v<T>>> {
    [[nodiscard]] constexpr size_t operator()(T v) const noexcept {
        if constexpr (sizeof(T) > sizeof(uint64_t)) {
            uint64_t lo = static_cast<uint64_t>(v);
            uint64_t hi = static_cast<uint64_t>(v >> 64);
            return static_cast<size_t>(fx2_finish((lo * kFx2Mult + hi) * kFx2Mult));
        } else {
            return static_cast<size_t>(fx2_finish(static_cast<uint64_t>(v) * kFx2Mult));
        }
    }
};

template <typename T>
struct Hash<T*> {
    [[nodiscard]] size_t operator()(T* p) const noexcept {
        return static_cast<size_t>(
            fx2_finish(static_cast<uint64_t>(reinterpret_cast<uintptr_t>(p)) * kFx2Mult));
    }
};

// Transparent string / string_view / const char* hashing.
template <>
struct Hash<std::string_view> {
    using is_transparent = void;

    [[nodiscard]] size_t operator()(std::string_view sv) const noexcept {
        return static_cast<size_t>(wyhash_bytes(sv.data(), sv.size()));
    }
};

template <>
struct Hash<std::string> {
    using is_transparent = void;

    [[nodiscard]] size_t operator()(std::string_view sv) const noexcept {
        return static_cast<size_t>(wyhash_bytes(sv.data(), sv.size()));
    }

    [[nodiscard]] size_t operator()(const std::string& s) const noexcept {
        return static_cast<size_t>(wyhash_bytes(s.data(), s.size()));
    }

    [[nodiscard]] size_t operator()(const char* s) const noexcept {
        return (*this)(std::string_view(s));
    }
};

namespace detail {

template <typename T>
inline constexpr bool kIsFastInt32 =
    (std::is_integral_v<std::remove_cvref_t<T>> || std::is_enum_v<std::remove_cvref_t<T>>) &&
    sizeof(std::remove_cvref_t<T>) <= 4;

template <typename T>
inline constexpr bool kIsFastInt64 =
    ((std::is_integral_v<std::remove_cvref_t<T>> || std::is_enum_v<std::remove_cvref_t<T>>) &&
     sizeof(std::remove_cvref_t<T>) <= 8) ||
    std::is_pointer_v<std::remove_cvref_t<T>>;

template <typename T>
[[nodiscard]] inline constexpr uint32_t to_u32_bits(T v) noexcept {
    if constexpr (std::is_enum_v<T>) {
        return static_cast<uint32_t>(static_cast<std::underlying_type_t<T>>(v));
    } else {
        return static_cast<uint32_t>(v);
    }
}

template <typename T>
[[nodiscard]] inline uint64_t to_u64_bits(T v) noexcept {
    if constexpr (std::is_pointer_v<T>) {
        return static_cast<uint64_t>(reinterpret_cast<uintptr_t>(v));
    } else if constexpr (std::is_enum_v<T>) {
        return static_cast<uint64_t>(static_cast<std::underlying_type_t<T>>(v));
    } else if constexpr (sizeof(T) <= 4) {
        return static_cast<uint64_t>(static_cast<uint32_t>(v));
    } else {
        return static_cast<uint64_t>(v);
    }
}

} // namespace detail

template <typename A, typename B>
struct Hash<std::pair<A, B>> {
    [[nodiscard]] size_t operator()(const std::pair<A, B>& p) const noexcept {
        if constexpr (detail::kIsFastInt64<A> && detail::kIsFastInt64<B>) {
            const uint64_t h =
                (detail::to_u64_bits(p.first) * kFx2Mult + detail::to_u64_bits(p.second)) *
                kFx2Mult;
            return static_cast<size_t>(fx2_finish(h));
        } else {
            uint64_t h0 = static_cast<uint64_t>(hash_value(p.first));
            uint64_t h1 = static_cast<uint64_t>(hash_value(p.second));
            return static_cast<size_t>(fx2_finish((h0 * kFx2Mult + h1) * kFx2Mult));
        }
    }
};

template <typename... Ts>
struct Hash<std::tuple<Ts...>> {
    [[nodiscard]] size_t operator()(const std::tuple<Ts...>& t) const noexcept {
        if constexpr (sizeof...(Ts) == 0) {
            return static_cast<size_t>(kWySecret0);
        } else if constexpr (sizeof...(Ts) == 1) {
            return hash_value(std::get<0>(t));
        } else if constexpr (sizeof...(Ts) == 2) {
            using T0 = std::tuple_element_t<0, std::tuple<Ts...>>;
            using T1 = std::tuple_element_t<1, std::tuple<Ts...>>;
            if constexpr (detail::kIsFastInt64<T0> && detail::kIsFastInt64<T1>) {
                const uint64_t h =
                    (detail::to_u64_bits(std::get<0>(t)) * kFx2Mult +
                     detail::to_u64_bits(std::get<1>(t))) *
                    kFx2Mult;
                return static_cast<size_t>(fx2_finish(h));
            } else {
                uint64_t h0 = static_cast<uint64_t>(hash_value(std::get<0>(t)));
                uint64_t h1 = static_cast<uint64_t>(hash_value(std::get<1>(t)));
                return static_cast<size_t>(fx2_finish((h0 * kFx2Mult + h1) * kFx2Mult));
            }
        } else if constexpr (sizeof...(Ts) == 3) {
            using T0 = std::tuple_element_t<0, std::tuple<Ts...>>;
            using T1 = std::tuple_element_t<1, std::tuple<Ts...>>;
            using T2 = std::tuple_element_t<2, std::tuple<Ts...>>;
            if constexpr (detail::kIsFastInt64<T0> && detail::kIsFastInt64<T1> &&
                          detail::kIsFastInt64<T2>) {
                uint64_t h = detail::to_u64_bits(std::get<0>(t)) * kFx2Mult;
                h = (h + detail::to_u64_bits(std::get<1>(t))) * kFx2Mult;
                h = (h + detail::to_u64_bits(std::get<2>(t))) * kFx2Mult;
                return static_cast<size_t>(fx2_finish(h));
            } else {
                FxHasher hasher;
                std::apply([&](const auto&... elems) {
                    (hasher.write_u64(static_cast<uint64_t>(hash_value(elems))), ...);
                }, t);
                return static_cast<size_t>(hasher.finish());
            }
        } else if constexpr (sizeof...(Ts) == 4) {
            using T0 = std::tuple_element_t<0, std::tuple<Ts...>>;
            using T1 = std::tuple_element_t<1, std::tuple<Ts...>>;
            using T2 = std::tuple_element_t<2, std::tuple<Ts...>>;
            using T3 = std::tuple_element_t<3, std::tuple<Ts...>>;
            if constexpr (detail::kIsFastInt64<T0> && detail::kIsFastInt64<T1> &&
                          detail::kIsFastInt64<T2> && detail::kIsFastInt64<T3>) {
                uint64_t h = detail::to_u64_bits(std::get<0>(t)) * kFx2Mult;
                h = (h + detail::to_u64_bits(std::get<1>(t))) * kFx2Mult;
                h = (h + detail::to_u64_bits(std::get<2>(t))) * kFx2Mult;
                h = (h + detail::to_u64_bits(std::get<3>(t))) * kFx2Mult;
                return static_cast<size_t>(fx2_finish(h));
            } else {
                FxHasher hasher;
                std::apply([&](const auto&... elems) {
                    (hasher.write_u64(static_cast<uint64_t>(hash_value(elems))), ...);
                }, t);
                return static_cast<size_t>(hasher.finish());
            }
        } else {
            FxHasher hasher;
            std::apply([&](const auto&... elems) {
                (hasher.write_u64(static_cast<uint64_t>(hash_value(elems))), ...);
            }, t);
            return static_cast<size_t>(hasher.finish());
        }
    }
};

template <typename T, size_t N>
struct Hash<std::array<T, N>> {
    [[nodiscard]] size_t operator()(const std::array<T, N>& arr) const noexcept {
        FxHasher hasher;
        for (const auto& elem : arr) {
            hasher.write_u64(static_cast<uint64_t>(hash_value(elem)));
        }
        return static_cast<size_t>(hasher.finish());
    }
};

template <typename T>
struct Hash<std::vector<T>> {
    [[nodiscard]] size_t operator()(const std::vector<T>& vec) const noexcept {
        FxHasher hasher(vec.size());
        for (const auto& elem : vec) {
            hasher.write_u64(static_cast<uint64_t>(hash_value(elem)));
        }
        return static_cast<size_t>(hasher.finish());
    }
};

template <typename T>
struct Hash<std::optional<T>> {
    [[nodiscard]] size_t operator()(const std::optional<T>& opt) const noexcept {
        if (!opt.has_value()) {
            return static_cast<size_t>(kWySecret2);
        }
        return static_cast<size_t>(wyhash_mix(kWySecret3, static_cast<uint64_t>(hash_value(*opt))));
    }
};

template <typename... Ts>
struct Hash<std::variant<Ts...>> {
    [[nodiscard]] size_t operator()(const std::variant<Ts...>& v) const noexcept {
        uint64_t idx = static_cast<uint64_t>(v.index());
        uint64_t val_hash = std::visit([](const auto& elem) -> uint64_t {
            return static_cast<uint64_t>(hash_value(elem));
        }, v);
        return static_cast<size_t>(wyhash_mix(idx ^ kWySecret0, val_hash ^ kWySecret1));
    }
};

template <typename T>
struct Hash<std::shared_ptr<T>> {
    [[nodiscard]] size_t operator()(const std::shared_ptr<T>& p) const noexcept {
        if (!p) return static_cast<size_t>(kWySecret2);
        return hash_value(*p);
    }
};

template <typename T>
struct Hash<std::unique_ptr<T>> {
    [[nodiscard]] size_t operator()(const std::unique_ptr<T>& p) const noexcept {
        if (!p) return static_cast<size_t>(kWySecret2);
        return hash_value(*p);
    }
};

// Universal transparent functor for hash tables (FlatHashMap, FlatHashSet, etc.).
struct TupleHash {
    using is_transparent = void;

    [[nodiscard]] size_t operator()(std::string_view sv) const noexcept {
        return static_cast<size_t>(wyhash_bytes(sv.data(), sv.size()));
    }

    [[nodiscard]] size_t operator()(const std::string& s) const noexcept {
        return static_cast<size_t>(wyhash_bytes(s.data(), s.size()));
    }

    [[nodiscard]] size_t operator()(const char* s) const noexcept {
        return (*this)(std::string_view(s));
    }

    template <typename T>
    [[nodiscard]] size_t operator()(const T& v) const noexcept {
        return hash_value(v);
    }
};

struct TransparentEqual {
    using is_transparent = void;

    template <typename A, typename B>
    [[nodiscard]] constexpr bool operator()(const A& a, const B& b) const
        noexcept(noexcept(a == b)) {
        return a == b;
    }
};

} // namespace lattix
