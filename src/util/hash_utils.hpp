#pragma once

#include <cstddef>
#include <cstdint>
#include <string_view>

namespace smtinterpol {

// Exact port of HashUtils (Jenkins lookup3 & Hsieh SuperFastHash)
// plus fast 32/64-bit hash helpers for C++ containers.
namespace hash_utils {

inline constexpr uint32_t kJenkinsBase = 0xdeadbeefu;

inline constexpr uint32_t rotl32(uint32_t x, int k) noexcept {
    return (x << k) | (x >> (32 - k));
}

inline void jenkins_mix(uint32_t& a, uint32_t& b, uint32_t& c) noexcept {
    a -= c; a ^= rotl32(c, 4);  c += b;
    b -= a; b ^= rotl32(a, 6);  a += c;
    c -= b; c ^= rotl32(b, 8);  b += a;
    a -= c; a ^= rotl32(c, 16); c += b;
    b -= a; b ^= rotl32(a, 19); a += c;
    c -= b; c ^= rotl32(b, 4);  b += a;
}

inline uint32_t jenkins_final(uint32_t a, uint32_t b, uint32_t c) noexcept {
    c ^= b; c -= rotl32(b, 14);
    a ^= c; a -= rotl32(c, 11);
    b ^= a; b -= rotl32(a, 25);
    c ^= b; c -= rotl32(b, 16);
    a ^= c; a -= rotl32(c, 4);
    b ^= a; b -= rotl32(a, 14);
    c ^= b; c -= rotl32(b, 24);
    return c;
}

inline uint32_t hash_jenkins(uint32_t init, uint32_t val) noexcept {
    uint32_t a = kJenkinsBase + 4u + init + val;
    uint32_t b = kJenkinsBase + 4u + init;
    uint32_t c = b;
    return jenkins_final(a, b, c);
}

inline uint32_t hash_jenkins_pair(uint32_t v1, uint32_t v2) noexcept {
    uint32_t a = kJenkinsBase + 8u + v1;
    uint32_t b = kJenkinsBase + 8u + v2;
    uint32_t c = kJenkinsBase + 8u;
    return jenkins_final(a, b, c);
}

inline uint32_t hash_jenkins_u32s(uint32_t init, const uint32_t* vals, size_t len) noexcept {
    if (len == 0) return init;
    uint32_t a, b, c;
    a = b = c = kJenkinsBase + (static_cast<uint32_t>(len) << 2) + init;
    size_t pos = 0;
    while (len - pos > 3) {
        a += vals[pos];
        b += vals[pos + 1];
        c += vals[pos + 2];
        jenkins_mix(a, b, c);
        pos += 3;
    }
    switch (len - pos) {
        case 3: c += vals[pos + 2]; [[fallthrough]];
        case 2: b += vals[pos + 1]; [[fallthrough]];
        case 1: a += vals[pos]; return jenkins_final(a, b, c);
        default: return c;
    }
}

inline uint32_t hash_jenkins_bytes(uint32_t init, const uint8_t* data, size_t len) noexcept {
    if (len == 0) return init;
    uint32_t a, b, c;
    a = b = c = kJenkinsBase + static_cast<uint32_t>(len) + init;
    size_t pos = 0;
    while (len - pos > 12) {
        a += static_cast<uint32_t>(data[pos]) | (static_cast<uint32_t>(data[pos + 1]) << 8) |
             (static_cast<uint32_t>(data[pos + 2]) << 16) | (static_cast<uint32_t>(data[pos + 3]) << 24);
        b += static_cast<uint32_t>(data[pos + 4]) | (static_cast<uint32_t>(data[pos + 5]) << 8) |
             (static_cast<uint32_t>(data[pos + 6]) << 16) | (static_cast<uint32_t>(data[pos + 7]) << 24);
        c += static_cast<uint32_t>(data[pos + 8]) | (static_cast<uint32_t>(data[pos + 9]) << 8) |
             (static_cast<uint32_t>(data[pos + 10]) << 16) | (static_cast<uint32_t>(data[pos + 11]) << 24);
        jenkins_mix(a, b, c);
        pos += 12;
    }
    switch (len - pos) {
        case 12: c += static_cast<uint32_t>(data[pos + 11]) << 24; [[fallthrough]];
        case 11: c += static_cast<uint32_t>(data[pos + 10]) << 16; [[fallthrough]];
        case 10: c += static_cast<uint32_t>(data[pos + 9]) << 8; [[fallthrough]];
        case 9:  c += static_cast<uint32_t>(data[pos + 8]); [[fallthrough]];
        case 8:  b += static_cast<uint32_t>(data[pos + 7]) << 24; [[fallthrough]];
        case 7:  b += static_cast<uint32_t>(data[pos + 6]) << 16; [[fallthrough]];
        case 6:  b += static_cast<uint32_t>(data[pos + 5]) << 8; [[fallthrough]];
        case 5:  b += static_cast<uint32_t>(data[pos + 4]); [[fallthrough]];
        case 4:  a += static_cast<uint32_t>(data[pos + 3]) << 24; [[fallthrough]];
        case 3:  a += static_cast<uint32_t>(data[pos + 2]) << 16; [[fallthrough]];
        case 2:  a += static_cast<uint32_t>(data[pos + 1]) << 8; [[fallthrough]];
        case 1:  a += static_cast<uint32_t>(data[pos]); return jenkins_final(a, b, c);
        default: return c;
    }
}

inline uint32_t hash_hsieh(uint32_t init, uint32_t val) noexcept {
    uint32_t h = init;
    h += (val >> 16);
    uint32_t tmp = ((val & 0xffffu) << 11) ^ h;
    h = (h << 16) ^ tmp;
    h += (h >> 11);
    h ^= h << 3;
    h += h >> 5;
    h ^= h << 4;
    h += h >> 17;
    h ^= h << 25;
    h += h >> 6;
    return h;
}

inline uint32_t hash_string(std::string_view s) noexcept {
    return hash_jenkins_bytes(0, reinterpret_cast<const uint8_t*>(s.data()), s.size());
}

inline uint64_t splitmix64(uint64_t x) noexcept {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline size_t hash_ptr(const void* p) noexcept {
    return static_cast<size_t>(splitmix64(reinterpret_cast<uintptr_t>(p)));
}

inline uint32_t combine(uint32_t h, uint32_t v) noexcept {
    return h ^ (v + 0x9e3779b9u + (h << 6) + (h >> 2));
}

} // namespace hash_utils

struct PtrHash {
    size_t operator()(const void* p) const noexcept {
        return hash_utils::hash_ptr(p);
    }
};

struct TransparentStringHash {
    using is_transparent = void;
    size_t operator()(std::string_view sv) const noexcept {
        return hash_utils::hash_string(sv);
    }
};

} // namespace smtinterpol
