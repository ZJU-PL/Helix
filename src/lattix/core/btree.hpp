#pragma once

#include <algorithm>
#include <array>
#include <cassert>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <iterator>
#include <memory>
#include <new>
#include <span>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

#if defined(__ARM_NEON) || defined(__aarch64__)
#define LATTIX_SIMD_NEON 1
#include <arm_neon.h>
#elif defined(__AVX2__)
#define LATTIX_SIMD_AVX2 1
#include <immintrin.h>
#endif

namespace lattix {

// ============================================================================
// SIMD Sorted Block Intersection (ARM64 NEON, x86-64 AVX2, Scalar Fallback)
// Assumes strictly increasing (sorted, deduplicated) input slices.
// ============================================================================
namespace simd {

template <typename T>
[[nodiscard]] inline size_t intersect_sorted_scalar(
    const T* a, size_t na, const T* b, size_t nb, T* out) noexcept {
    size_t i = 0;
    size_t j = 0;
    size_t cnt = 0;
    while (i < na && j < nb) {
        if (a[i] < b[j]) {
            ++i;
        } else if (b[j] < a[i]) {
            ++j;
        } else {
            out[cnt++] = a[i];
            ++i;
            ++j;
        }
    }
    return cnt;
}

[[nodiscard]] inline size_t intersect_sorted_u32_scalar(
    const uint32_t* a, size_t na, const uint32_t* b, size_t nb, uint32_t* out) noexcept {
    return intersect_sorted_scalar(a, na, b, nb, out);
}

[[nodiscard]] inline size_t intersect_sorted_i32_scalar(
    const int32_t* a, size_t na, const int32_t* b, size_t nb, int32_t* out) noexcept {
    return intersect_sorted_scalar(a, na, b, nb, out);
}

// Galloping search for highly skewed sizes (e.g., na << nb).
template <typename T>
[[nodiscard]] inline size_t intersect_sorted_gallop(
    const T* small_arr, size_t n_small, const T* large_arr, size_t n_large, T* out) noexcept {
    size_t cnt = 0;
    size_t pos = 0;
    for (size_t i = 0; i < n_small && pos < n_large; ++i) {
        const T target = small_arr[i];
        if (large_arr[pos] < target) {
            size_t step = 1;
            size_t lo = pos;
            size_t hi = pos + step;
            while (hi < n_large && large_arr[hi] < target) {
                lo = hi;
                step <<= 1;
                hi = lo + step;
            }
            if (hi > n_large) hi = n_large;
            // Binary search in [lo, hi)
            while (lo < hi) {
                size_t mid = lo + ((hi - lo) >> 1);
                if (large_arr[mid] < target) {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            pos = lo;
        }
        if (pos < n_large && large_arr[pos] == target) {
            out[cnt++] = target;
            ++pos;
        }
    }
    return cnt;
}

[[nodiscard]] inline size_t intersect_sorted_u32(
    const uint32_t* a, size_t na, const uint32_t* b, size_t nb, uint32_t* out) noexcept {
    if (na == 0 || nb == 0) return 0;
    if (na * 16 < nb) return intersect_sorted_gallop(a, na, b, nb, out);
    if (nb * 16 < na) return intersect_sorted_gallop(b, nb, a, na, out);

    size_t i = 0;
    size_t j = 0;
    size_t cnt = 0;

#if defined(LATTIX_SIMD_NEON)
    static constexpr uint32_t kLaneBits[4] = {1u, 2u, 4u, 8u};
    const uint32x4_t bits_vec = vld1q_u32(kLaneBits);

    while (i + 4 <= na && j + 4 <= nb) {
        const uint32_t a_max = a[i + 3];
        const uint32_t b_max = b[j + 3];
        if (a_max < b[j]) {
            i += 4;
            continue;
        }
        if (b_max < a[i]) {
            j += 4;
            continue;
        }

        const uint32x4_t va = vld1q_u32(a + i);
        const uint32x4_t vb = vld1q_u32(b + j);
        const uint32x4_t eq0 = vceqq_u32(va, vb);
        const uint32x4_t eq1 = vceqq_u32(va, vextq_u32(vb, vb, 1));
        const uint32x4_t eq2 = vceqq_u32(va, vextq_u32(vb, vb, 2));
        const uint32x4_t eq3 = vceqq_u32(va, vextq_u32(vb, vb, 3));
        const uint32x4_t eq = vorrq_u32(vorrq_u32(eq0, eq1), vorrq_u32(eq2, eq3));
        const uint32_t mask = vaddvq_u32(vandq_u32(eq, bits_vec));

        if (mask != 0) {
            if (mask & 1u) out[cnt++] = a[i];
            if (mask & 2u) out[cnt++] = a[i + 1];
            if (mask & 4u) out[cnt++] = a[i + 2];
            if (mask & 8u) out[cnt++] = a[i + 3];
        }

        if (a_max <= b_max) i += 4;
        if (b_max <= a_max) j += 4;
    }
#elif defined(LATTIX_SIMD_AVX2)
    while (i + 8 <= na && j + 8 <= nb) {
        const uint32_t a_max = a[i + 7];
        const uint32_t b_max = b[j + 7];
        if (a_max < b[j]) {
            i += 8;
            continue;
        }
        if (b_max < a[i]) {
            j += 8;
            continue;
        }

        const __m256i va = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(a + i));
        const __m256i vb = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(b + j));
        const __m256i vb_swapped = _mm256_permute2x128_si256(vb, vb, 0x01);

        __m256i eq = _mm256_cmpeq_epi32(va, vb);
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(0, 3, 2, 1))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(1, 0, 3, 2))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(2, 1, 0, 3))));

        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, vb_swapped));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(0, 3, 2, 1))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(1, 0, 3, 2))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(2, 1, 0, 3))));

        uint32_t mask = static_cast<uint32_t>(_mm256_movemask_ps(_mm256_castsi256_ps(eq)));
        while (mask != 0) {
            unsigned lane = static_cast<unsigned>(__builtin_ctz(mask));
            out[cnt++] = a[i + lane];
            mask &= (mask - 1);
        }

        if (a_max <= b_max) i += 8;
        if (b_max <= a_max) j += 8;
    }
#endif

    cnt += intersect_sorted_u32_scalar(a + i, na - i, b + j, nb - j, out + cnt);
    return cnt;
}

[[nodiscard]] inline size_t intersect_sorted_i32(
    const int32_t* a, size_t na, const int32_t* b, size_t nb, int32_t* out) noexcept {
    if (na == 0 || nb == 0) return 0;
    if (na * 16 < nb) return intersect_sorted_gallop(a, na, b, nb, out);
    if (nb * 16 < na) return intersect_sorted_gallop(b, nb, a, na, out);

    size_t i = 0;
    size_t j = 0;
    size_t cnt = 0;

#if defined(LATTIX_SIMD_NEON)
    static constexpr uint32_t kLaneBits[4] = {1u, 2u, 4u, 8u};
    const uint32x4_t bits_vec = vld1q_u32(kLaneBits);

    while (i + 4 <= na && j + 4 <= nb) {
        const int32_t a_max = a[i + 3];
        const int32_t b_max = b[j + 3];
        if (a_max < b[j]) {
            i += 4;
            continue;
        }
        if (b_max < a[i]) {
            j += 4;
            continue;
        }

        const int32x4_t va = vld1q_s32(a + i);
        const int32x4_t vb = vld1q_s32(b + j);
        const uint32x4_t eq0 = vceqq_s32(va, vb);
        const uint32x4_t eq1 = vceqq_s32(va, vextq_s32(vb, vb, 1));
        const uint32x4_t eq2 = vceqq_s32(va, vextq_s32(vb, vb, 2));
        const uint32x4_t eq3 = vceqq_s32(va, vextq_s32(vb, vb, 3));
        const uint32x4_t eq = vorrq_u32(vorrq_u32(eq0, eq1), vorrq_u32(eq2, eq3));
        const uint32_t mask = vaddvq_u32(vandq_u32(eq, bits_vec));

        if (mask != 0) {
            if (mask & 1u) out[cnt++] = a[i];
            if (mask & 2u) out[cnt++] = a[i + 1];
            if (mask & 4u) out[cnt++] = a[i + 2];
            if (mask & 8u) out[cnt++] = a[i + 3];
        }

        if (a_max <= b_max) i += 4;
        if (b_max <= a_max) j += 4;
    }
#elif defined(LATTIX_SIMD_AVX2)
    while (i + 8 <= na && j + 8 <= nb) {
        const int32_t a_max = a[i + 7];
        const int32_t b_max = b[j + 7];
        if (a_max < b[j]) {
            i += 8;
            continue;
        }
        if (b_max < a[i]) {
            j += 8;
            continue;
        }

        const __m256i va = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(a + i));
        const __m256i vb = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(b + j));
        const __m256i vb_swapped = _mm256_permute2x128_si256(vb, vb, 0x01);

        __m256i eq = _mm256_cmpeq_epi32(va, vb);
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(0, 3, 2, 1))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(1, 0, 3, 2))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(2, 1, 0, 3))));

        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, vb_swapped));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(0, 3, 2, 1))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(1, 0, 3, 2))));
        eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(2, 1, 0, 3))));

        uint32_t mask = static_cast<uint32_t>(_mm256_movemask_ps(_mm256_castsi256_ps(eq)));
        while (mask != 0) {
            unsigned lane = static_cast<unsigned>(__builtin_ctz(mask));
            out[cnt++] = a[i + lane];
            mask &= (mask - 1);
        }

        if (a_max <= b_max) i += 8;
        if (b_max <= a_max) j += 8;
    }
#endif

    cnt += intersect_sorted_i32_scalar(a + i, na - i, b + j, nb - j, out + cnt);
    return cnt;
}

// Galloping search emitting directly via `emit` (returns false if emit requested early stop).
template <typename T, typename EmitFn>
inline bool intersect_sorted_gallop_emit(
    const T* small_arr, size_t n_small, const T* large_arr, size_t n_large, EmitFn&& emit) {
    size_t pos = 0;
    for (size_t i = 0; i < n_small && pos < n_large; ++i) {
        const T target = small_arr[i];
        if (large_arr[pos] < target) {
            size_t step = 1;
            size_t lo = pos;
            size_t hi = pos + step;
            while (hi < n_large && large_arr[hi] < target) {
                lo = hi;
                step <<= 1;
                hi = lo + step;
            }
            if (hi > n_large) hi = n_large;
            while (lo < hi) {
                size_t mid = lo + ((hi - lo) >> 1);
                if (large_arr[mid] < target) {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            pos = lo;
        }
        if (pos < n_large && large_arr[pos] == target) {
            if constexpr (std::is_same_v<std::invoke_result_t<EmitFn&, const T&>, bool>) {
                if (!emit(target)) return false;
            } else {
                emit(target);
            }
            ++pos;
        }
    }
    return true;
}

template <typename T, typename EmitFn>
inline bool intersect_sorted_scalar_emit(
    const T* a, size_t na, const T* b, size_t nb, EmitFn&& emit) {
    size_t i = 0;
    size_t j = 0;
    while (i < na && j < nb) {
        if (a[i] < b[j]) {
            ++i;
        } else if (b[j] < a[i]) {
            ++j;
        } else {
            if constexpr (std::is_same_v<std::invoke_result_t<EmitFn&, const T&>, bool>) {
                if (!emit(a[i])) return false;
            } else {
                emit(a[i]);
            }
            ++i;
            ++j;
        }
    }
    return true;
}

// Direct-emitting NEON/AVX2/galloping sorted intersection (ZERO temp buffer).
template <typename T, typename EmitFn>
inline bool intersect_sorted_emit(
    const T* a, size_t na, const T* b, size_t nb, EmitFn&& emit) {
    if (na == 0 || nb == 0) return true;
    if (a[na - 1] < b[0] || b[nb - 1] < a[0]) return true;
    auto do_emit = [&](const T& val) -> bool {
        if constexpr (std::is_same_v<std::invoke_result_t<EmitFn&, const T&>, bool>) {
            return emit(val);
        } else {
            emit(val);
            return true;
        }
    };

    // O(1) contiguous integer domain fast path: if one strictly-sorted array covers every
    // integer in [lo, hi] (hi - lo == len - 1), emit the other array clamped to [lo, hi]
    // with ZERO binary searches and ZERO memory reads of the dense domain!
    if constexpr (std::is_same_v<T, uint32_t> || std::is_same_v<T, int32_t>) {
        using U = uint32_t;
        if (static_cast<uint64_t>(static_cast<U>(b[nb - 1]) - static_cast<U>(b[0])) ==
            static_cast<uint64_t>(nb - 1)) {
            const T lo = b[0];
            const T hi = b[nb - 1];
            size_t start = (a[0] < lo) ? static_cast<size_t>(std::lower_bound(a, a + na, lo) - a) : 0;
            for (size_t k = start; k < na && a[k] <= hi; ++k) {
                if (!do_emit(a[k])) return false;
            }
            return true;
        }
        if (static_cast<uint64_t>(static_cast<U>(a[na - 1]) - static_cast<U>(a[0])) ==
            static_cast<uint64_t>(na - 1)) {
            const T lo = a[0];
            const T hi = a[na - 1];
            size_t start = (b[0] < lo) ? static_cast<size_t>(std::lower_bound(b, b + nb, lo) - b) : 0;
            for (size_t k = start; k < nb && b[k] <= hi; ++k) {
                if (!do_emit(b[k])) return false;
            }
            return true;
        }
    }

    if (na * 16 < nb) return intersect_sorted_gallop_emit(a, na, b, nb, emit);
    if (nb * 16 < na) return intersect_sorted_gallop_emit(b, nb, a, na, emit);

    size_t i = 0;
    size_t j = 0;

#if defined(LATTIX_SIMD_NEON)
    if constexpr (std::is_same_v<T, uint32_t> || std::is_same_v<T, int32_t>) {
        static constexpr uint32_t kLaneBits[4] = {1u, 2u, 4u, 8u};
        const uint32x4_t bits_vec = vld1q_u32(kLaneBits);

        while (i + 4 <= na && j + 4 <= nb) {
            const T a_max = a[i + 3];
            const T b_max = b[j + 3];
            if (a_max < b[j]) {
                i += 4;
                continue;
            }
            if (b_max < a[i]) {
                j += 4;
                continue;
            }

            uint32x4_t eq;
            if constexpr (std::is_same_v<T, uint32_t>) {
                const uint32x4_t va = vld1q_u32(a + i);
                const uint32x4_t vb = vld1q_u32(b + j);
                const uint32x4_t eq0 = vceqq_u32(va, vb);
                const uint32x4_t eq1 = vceqq_u32(va, vextq_u32(vb, vb, 1));
                const uint32x4_t eq2 = vceqq_u32(va, vextq_u32(vb, vb, 2));
                const uint32x4_t eq3 = vceqq_u32(va, vextq_u32(vb, vb, 3));
                eq = vorrq_u32(vorrq_u32(eq0, eq1), vorrq_u32(eq2, eq3));
            } else {
                const int32x4_t va = vld1q_s32(a + i);
                const int32x4_t vb = vld1q_s32(b + j);
                const uint32x4_t eq0 = vceqq_s32(va, vb);
                const uint32x4_t eq1 = vceqq_s32(va, vextq_s32(vb, vb, 1));
                const uint32x4_t eq2 = vceqq_s32(va, vextq_s32(vb, vb, 2));
                const uint32x4_t eq3 = vceqq_s32(va, vextq_s32(vb, vb, 3));
                eq = vorrq_u32(vorrq_u32(eq0, eq1), vorrq_u32(eq2, eq3));
            }
            const uint32_t mask = vaddvq_u32(vandq_u32(eq, bits_vec));
            if (mask != 0) {
                if ((mask & 1u) && !do_emit(a[i])) return false;
                if ((mask & 2u) && !do_emit(a[i + 1])) return false;
                if ((mask & 4u) && !do_emit(a[i + 2])) return false;
                if ((mask & 8u) && !do_emit(a[i + 3])) return false;
            }

            if (a_max <= b_max) i += 4;
            if (b_max <= a_max) j += 4;
        }
    }
#elif defined(LATTIX_SIMD_AVX2)
    if constexpr (std::is_same_v<T, uint32_t> || std::is_same_v<T, int32_t>) {
        while (i + 8 <= na && j + 8 <= nb) {
            const T a_max = a[i + 7];
            const T b_max = b[j + 7];
            if (a_max < b[j]) {
                i += 8;
                continue;
            }
            if (b_max < a[i]) {
                j += 8;
                continue;
            }

            const __m256i va = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(a + i));
            const __m256i vb = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(b + j));
            const __m256i vb_swapped = _mm256_permute2x128_si256(vb, vb, 0x01);

            __m256i eq = _mm256_cmpeq_epi32(va, vb);
            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(0, 3, 2, 1))));
            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(1, 0, 3, 2))));
            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb, _MM_SHUFFLE(2, 1, 0, 3))));

            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, vb_swapped));
            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(0, 3, 2, 1))));
            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(1, 0, 3, 2))));
            eq = _mm256_or_si256(eq, _mm256_cmpeq_epi32(va, _mm256_shuffle_epi32(vb_swapped, _MM_SHUFFLE(2, 1, 0, 3))));

            uint32_t mask = static_cast<uint32_t>(_mm256_movemask_ps(_mm256_castsi256_ps(eq)));
            while (mask != 0) {
                unsigned lane = static_cast<unsigned>(__builtin_ctz(mask));
                if (!do_emit(a[i + lane])) return false;
                mask &= (mask - 1);
            }

            if (a_max <= b_max) i += 8;
            if (b_max <= a_max) j += 8;
        }
    }
#endif

    return intersect_sorted_scalar_emit(a + i, na - i, b + j, nb - j, emit);
}

template <typename T>
[[nodiscard]] inline size_t gallop_lower_bound(const T* arr, size_t n, size_t pos, const T& target) noexcept {
    if (pos >= n || !(arr[pos] < target)) return pos;
    size_t lo = pos;
    size_t step = 1;
    size_t hi = lo + step;
    while (hi < n && arr[hi] < target) {
        lo = hi;
        step <<= 1;
        hi = lo + step;
    }
    if (hi > n) hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (arr[mid] < target) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

template <typename T>
[[nodiscard]] inline size_t intersect_sorted_pair(
    const T* a, size_t na, const T* b, size_t nb, T* out) noexcept {
    if (na == 0 || nb == 0) return 0;
    if (a[na - 1] < b[0] || b[nb - 1] < a[0]) return 0;
    if constexpr (std::is_same_v<T, uint32_t> || std::is_same_v<T, int32_t>) {
        using U = uint32_t;
        if (static_cast<uint64_t>(static_cast<U>(b[nb - 1]) - static_cast<U>(b[0])) ==
            static_cast<uint64_t>(nb - 1)) {
            const T lo = b[0];
            const T hi = b[nb - 1];
            size_t start = (a[0] < lo) ? static_cast<size_t>(std::lower_bound(a, a + na, lo) - a) : 0;
            size_t cnt = 0;
            for (size_t k = start; k < na && a[k] <= hi; ++k) out[cnt++] = a[k];
            return cnt;
        }
        if (static_cast<uint64_t>(static_cast<U>(a[na - 1]) - static_cast<U>(a[0])) ==
            static_cast<uint64_t>(na - 1)) {
            const T lo = a[0];
            const T hi = a[na - 1];
            size_t start = (b[0] < lo) ? static_cast<size_t>(std::lower_bound(b, b + nb, lo) - b) : 0;
            size_t cnt = 0;
            for (size_t k = start; k < nb && b[k] <= hi; ++k) out[cnt++] = b[k];
            return cnt;
        }
    }
    if constexpr (std::is_same_v<T, uint32_t>) {
        return intersect_sorted_u32(a, na, b, nb, out);
    } else if constexpr (std::is_same_v<T, int32_t>) {
        return intersect_sorted_i32(a, na, b, nb, out);
    } else {
        if (na * 16 < nb) return intersect_sorted_gallop(a, na, b, nb, out);
        if (nb * 16 < na) return intersect_sorted_gallop(b, nb, a, na, out);
        return intersect_sorted_scalar(a, na, b, nb, out);
    }
}

// Zero-allocation chunked k-way sorted slice intersection using NEON/AVX2 SIMD + galloping.
template <typename T, size_t K, typename EmitFn>
inline void intersect_sorted_slices_emit(
    std::array<std::span<const T>, K> spans, EmitFn&& emit) {
    static_assert(K >= 2);
    for (size_t r = 0; r < K; ++r) {
        if (spans[r].empty()) return;
    }

    // O(K) bounding-box disjointness check.
    T max_first = spans[0].front();
    T min_last = spans[0].back();
    for (size_t r = 1; r < K; ++r) {
        if (max_first < spans[r].front()) max_first = spans[r].front();
        if (spans[r].back() < min_last) min_last = spans[r].back();
    }
    if (min_last < max_first) return;

    if constexpr (K == 2) {
        (void)intersect_sorted_emit(
            spans[0].data(), spans[0].size(),
            spans[1].data(), spans[1].size(),
            std::forward<EmitFn>(emit));
        return;
    }

    // Sort spans ascending by size so the smallest span drives chunked intersection.
    for (size_t i = 1; i < K; ++i) {
        auto cur = spans[i];
        size_t j = i;
        while (j > 0 && cur.size() < spans[j - 1].size()) {
            spans[j] = spans[j - 1];
            --j;
        }
        spans[j] = cur;
    }

    // Clamp driving span spans[0] to [max_first, min_last].
    const T* s0_ptr = spans[0].data();
    size_t s0_lo = 0;
    size_t s0_hi = spans[0].size();
    if (s0_ptr[0] < max_first) {
        s0_lo = static_cast<size_t>(std::lower_bound(s0_ptr, s0_ptr + s0_hi, max_first) - s0_ptr);
    }
    if (s0_lo < s0_hi && min_last < s0_ptr[s0_hi - 1]) {
        s0_hi = static_cast<size_t>(std::upper_bound(s0_ptr + s0_lo, s0_ptr + s0_hi, min_last) - s0_ptr);
    }
    if (s0_lo >= s0_hi) return;

    std::array<size_t, K> pos{};
    for (size_t r = 1; r < K; ++r) {
        pos[r] = 0;
    }

    constexpr size_t kChunk = 512;
    T buf0[kChunk];
    T buf1[kChunk];

    for (size_t off = s0_lo; off < s0_hi; off += kChunk) {
        const T* cur = s0_ptr + off;
        size_t cur_n = std::min(kChunk, s0_hi - off);
        T* dst = buf0;
        T* alt = buf1;

        for (size_t r = 1; r + 1 < K; ++r) {
            const T* sr = spans[r].data();
            const size_t nr = spans[r].size();
            pos[r] = gallop_lower_bound(sr, nr, pos[r], cur[0]);
            if (pos[r] >= nr) return;
            if (cur[cur_n - 1] < sr[pos[r]]) {
                cur_n = 0;
                break;
            }
            cur_n = intersect_sorted_pair(cur, cur_n, sr + pos[r], nr - pos[r], dst);
            if (cur_n == 0) break;
            cur = dst;
            std::swap(dst, alt);
        }

        if (cur_n == 0) continue;

        const T* slast = spans[K - 1].data();
        const size_t nlast = spans[K - 1].size();
        pos[K - 1] = gallop_lower_bound(slast, nlast, pos[K - 1], cur[0]);
        if (pos[K - 1] >= nlast) return;
        if (cur[cur_n - 1] < slast[pos[K - 1]]) continue;

        if (!intersect_sorted_emit(cur, cur_n, slast + pos[K - 1], nlast - pos[K - 1], emit)) {
            return;
        }
    }
}

[[nodiscard]] inline constexpr const char* active_simd_backend() noexcept {
#if defined(LATTIX_SIMD_NEON)
    return "NEON";
#elif defined(LATTIX_SIMD_AVX2)
    return "AVX2";
#else
    return "Scalar";
#endif
}

} // namespace simd

// ============================================================================
// Leapfrog Triejoin Cursor Concept & Helpers
// ============================================================================
template <typename C>
concept LeapfrogCursor = requires(C& c, const C& cc, const typename C::key_type& k) {
    typename C::key_type;
    { cc.at_end() } -> std::convertible_to<bool>;
    { cc.key() } -> std::convertible_to<const typename C::key_type&>;
    { c.next() } -> std::same_as<void>;
    { c.seek(k) } -> std::same_as<void>;
};

// Lightweight cursor over a contiguous sorted std::span<const T>.
template <typename T, typename Compare = std::less<T>>
class SliceCursor {
public:
    using key_type = T;

    SliceCursor() noexcept = default;
    explicit SliceCursor(std::span<const T> data, Compare comp = {}) noexcept
        : data_(data), idx_(0), comp_(std::move(comp)) {}

    [[nodiscard]] bool at_end() const noexcept { return idx_ >= data_.size(); }
    [[nodiscard]] const T& key() const noexcept { return data_[idx_]; }

    void next() noexcept {
        if (idx_ < data_.size()) ++idx_;
    }

    void seek(const T& target) noexcept {
        if (at_end() || !comp_(data_[idx_], target)) return;
        // Galloping forward from idx_
        size_t lo = idx_;
        size_t step = 1;
        size_t hi = lo + step;
        while (hi < data_.size() && comp_(data_[hi], target)) {
            lo = hi;
            step <<= 1;
            hi = lo + step;
        }
        if (hi > data_.size()) hi = data_.size();
        while (lo < hi) {
            size_t mid = lo + ((hi - lo) >> 1);
            if (comp_(data_[mid], target)) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        idx_ = lo;
    }

    void reset() noexcept { idx_ = 0; }
    [[nodiscard]] std::span<const T> remaining() const noexcept {
        return idx_ < data_.size() ? data_.subspan(idx_) : std::span<const T>{};
    }

private:
    std::span<const T> data_{};
    size_t idx_ = 0;
    [[no_unique_address]] Compare comp_{};
};

// ============================================================================
// Cache-Line Aligned B+Tree Set (`BTreeSet<Key, Compare, LeafCap, InnerCap>`)
// All keys live in sorted contiguous leaf blocks linked with sibling pointers
// for zero-allocation sequential scans, SIMD block intersection, and WCOJ
// Leapfrog Triejoin cursors.
// ============================================================================
namespace detail {

template <typename Key>
[[nodiscard]] consteval size_t default_btree_leaf_cap() {
    constexpr size_t target = 512 / (sizeof(Key) > 0 ? sizeof(Key) : 1);
    if constexpr (target < 8) return 8;
    else if constexpr (target > 64) return 64;
    else return target;
}

template <typename Key>
[[nodiscard]] consteval size_t default_btree_inner_cap() {
    constexpr size_t target = 512 / (sizeof(Key) + sizeof(void*));
    if constexpr (target < 8) return 8;
    else if constexpr (target > 32) return 32;
    else return target;
}

} // namespace detail

template <
    typename Key,
    typename Compare = std::less<Key>,
    size_t LeafCap = detail::default_btree_leaf_cap<Key>(),
    size_t InnerCap = detail::default_btree_inner_cap<Key>()>
class BTreeSet;

template <typename Key, typename Compare, size_t LeafCap, size_t InnerCap>
class BTreeCursor;

template <
    typename Key,
    typename Compare,
    size_t LeafCap,
    size_t InnerCap>
class BTreeSet {
public:
    static_assert(LeafCap >= 4, "BTreeSet LeafCap must be >= 4");
    static_assert(InnerCap >= 4, "BTreeSet InnerCap must be >= 4");

    using key_type = Key;
    using value_type = Key;
    using key_compare = Compare;
    using size_type = size_t;

    struct NodeBase {
        bool is_leaf;
        uint16_t count = 0;

        explicit NodeBase(bool leaf) noexcept : is_leaf(leaf) {}
    };

    struct alignas(64) LeafNode : NodeBase {
        LeafNode* next = nullptr;
        LeafNode* prev = nullptr;
        alignas(Key) std::byte storage[LeafCap * sizeof(Key)];

        LeafNode() noexcept : NodeBase(true) {}

        ~LeafNode() noexcept {
            if constexpr (!std::is_trivially_destructible_v<Key>) {
                Key* k = keys();
                for (uint16_t i = 0; i < this->count; ++i) {
                    std::destroy_at(k + i);
                }
            }
        }

        [[nodiscard]] Key* keys() noexcept {
            return std::launder(reinterpret_cast<Key*>(storage));
        }
        [[nodiscard]] const Key* keys() const noexcept {
            return std::launder(reinterpret_cast<const Key*>(storage));
        }
        [[nodiscard]] std::span<const Key> span() const noexcept {
            return {keys(), this->count};
        }
    };

    struct alignas(64) InnerNode : NodeBase {
        NodeBase* children[InnerCap + 1]{};
        alignas(Key) std::byte storage[InnerCap * sizeof(Key)];

        InnerNode() noexcept : NodeBase(false) {}

        ~InnerNode() noexcept {
            if constexpr (!std::is_trivially_destructible_v<Key>) {
                Key* k = keys();
                for (uint16_t i = 0; i < this->count; ++i) {
                    std::destroy_at(k + i);
                }
            }
        }

        [[nodiscard]] Key* keys() noexcept {
            return std::launder(reinterpret_cast<Key*>(storage));
        }
        [[nodiscard]] const Key* keys() const noexcept {
            return std::launder(reinterpret_cast<const Key*>(storage));
        }
    };

private:
    NodeBase* root_ = nullptr;
    LeafNode* first_leaf_ = nullptr;
    LeafNode* last_leaf_ = nullptr;
    size_t size_ = 0;
    [[no_unique_address]] Compare comp_{};

    static void destroy_subtree(NodeBase* node) noexcept {
        if (!node) return;
        if (node->is_leaf) {
            delete static_cast<LeafNode*>(node);
        } else {
            auto* inner = static_cast<InnerNode*>(node);
            for (uint16_t i = 0; i <= inner->count; ++i) {
                destroy_subtree(inner->children[i]);
            }
            delete inner;
        }
    }

    template <typename Pred>
    [[nodiscard]] static uint16_t find_first_not_pred(const Key* arr, uint16_t n, Pred&& pred) {
        uint16_t lo = 0;
        uint16_t hi = n;
        while (lo < hi) {
            uint16_t mid = static_cast<uint16_t>(lo + ((hi - lo) >> 1));
            if (pred(arr[mid])) {
                lo = static_cast<uint16_t>(mid + 1);
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    [[nodiscard]] uint16_t lower_bound_in(const Key* arr, uint16_t n, const Key& target) const {
        return find_first_not_pred(arr, n, [&](const Key& k) { return comp_(k, target); });
    }

    [[nodiscard]] uint16_t upper_bound_in(const Key* arr, uint16_t n, const Key& target) const {
        return find_first_not_pred(arr, n, [&](const Key& k) { return !comp_(target, k); });
    }

    [[nodiscard]] LeafNode* find_leaf_exact(const Key& target) const noexcept {
        NodeBase* cur = root_;
        while (cur && !cur->is_leaf) {
            auto* inner = static_cast<InnerNode*>(cur);
            uint16_t idx = upper_bound_in(inner->keys(), inner->count, target);
            cur = inner->children[idx];
        }
        return static_cast<LeafNode*>(cur);
    }

    struct SplitResult {
        bool split = false;
        Key sep{};
        NodeBase* right = nullptr;
    };

    template <typename KeyArg>
    std::pair<std::pair<LeafNode*, uint16_t>, SplitResult> insert_into_leaf(
        LeafNode* leaf, KeyArg&& key, bool& inserted) {
        Key* ks = leaf->keys();
        uint16_t pos = lower_bound_in(ks, leaf->count, key);
        if (pos < leaf->count && !comp_(key, ks[pos]) && !comp_(ks[pos], key)) {
            inserted = false;
            return {{leaf, pos}, SplitResult{}};
        }

        inserted = true;
        ++size_;

        if (leaf->count < LeafCap) {
            if (pos < leaf->count) {
                std::construct_at(ks + leaf->count, std::move(ks[leaf->count - 1]));
                for (uint16_t i = leaf->count - 1; i > pos; --i) {
                    ks[i] = std::move(ks[i - 1]);
                }
                ks[pos] = std::forward<KeyArg>(key);
            } else {
                std::construct_at(ks + pos, std::forward<KeyArg>(key));
            }
            ++leaf->count;
            return {{leaf, pos}, SplitResult{}};
        }

        // Leaf is full: split into leaf (left) and right_leaf.
        auto* right = new LeafNode();
        right->next = leaf->next;
        right->prev = leaf;
        if (leaf->next) {
            leaf->next->prev = right;
        } else {
            last_leaf_ = right;
        }
        leaf->next = right;

        // Gather LeafCap + 1 elements cleanly: left keeps mid, right gets LeafCap + 1 - mid.
        constexpr uint16_t kTotal = static_cast<uint16_t>(LeafCap + 1);
        constexpr uint16_t kLeftCount = kTotal / 2;
        constexpr uint16_t kRightCount = kTotal - kLeftCount;

        Key* rks = right->keys();
        LeafNode* ret_leaf = nullptr;
        uint16_t ret_pos = 0;

        if (pos < kLeftCount) {
            // Move [kLeftCount - 1 .. LeafCap - 1] to right[0 .. kRightCount - 1]
            for (uint16_t i = 0; i < kRightCount; ++i) {
                std::construct_at(rks + i, std::move(ks[kLeftCount - 1 + i]));
                std::destroy_at(ks + kLeftCount - 1 + i);
            }
            // Shift [pos .. kLeftCount - 2] right by 1 inside left
            if (pos < kLeftCount - 1) {
                std::construct_at(ks + kLeftCount - 1, std::move(ks[kLeftCount - 2]));
                for (uint16_t i = kLeftCount - 2; i > pos; --i) {
                    ks[i] = std::move(ks[i - 1]);
                }
                ks[pos] = std::forward<KeyArg>(key);
            } else {
                std::construct_at(ks + pos, std::forward<KeyArg>(key));
            }
            ret_leaf = leaf;
            ret_pos = pos;
        } else {
            uint16_t rpos = static_cast<uint16_t>(pos - kLeftCount);
            for (uint16_t i = 0; i < rpos; ++i) {
                std::construct_at(rks + i, std::move(ks[kLeftCount + i]));
                std::destroy_at(ks + kLeftCount + i);
            }
            std::construct_at(rks + rpos, std::forward<KeyArg>(key));
            for (uint16_t i = rpos; i < LeafCap - kLeftCount; ++i) {
                std::construct_at(rks + i + 1, std::move(ks[kLeftCount + i]));
                std::destroy_at(ks + kLeftCount + i);
            }
            ret_leaf = right;
            ret_pos = rpos;
        }

        leaf->count = kLeftCount;
        right->count = kRightCount;

        SplitResult sr;
        sr.split = true;
        sr.sep = rks[0];
        sr.right = right;
        return {{ret_leaf, ret_pos}, std::move(sr)};
    }

    template <typename KeyArg>
    std::pair<std::pair<LeafNode*, uint16_t>, SplitResult> insert_recursive(
        NodeBase* node, KeyArg&& key, bool& inserted) {
        if (node->is_leaf) {
            return insert_into_leaf(static_cast<LeafNode*>(node), std::forward<KeyArg>(key), inserted);
        }

        auto* inner = static_cast<InnerNode*>(node);
        uint16_t child_idx = upper_bound_in(inner->keys(), inner->count, key);
        auto [loc, child_split] = insert_recursive(
            inner->children[child_idx], std::forward<KeyArg>(key), inserted);

        if (!child_split.split) {
            return {loc, SplitResult{}};
        }

        Key* iks = inner->keys();
        if (inner->count < InnerCap) {
            // Insert child_split.sep at child_idx and child_split.right at child_idx + 1
            if (child_idx < inner->count) {
                std::construct_at(iks + inner->count, std::move(iks[inner->count - 1]));
                for (uint16_t i = inner->count - 1; i > child_idx; --i) {
                    iks[i] = std::move(iks[i - 1]);
                }
                iks[child_idx] = std::move(child_split.sep);
            } else {
                std::construct_at(iks + child_idx, std::move(child_split.sep));
            }
            for (uint16_t i = inner->count + 1; i > child_idx + 1; --i) {
                inner->children[i] = inner->children[i - 1];
            }
            inner->children[child_idx + 1] = child_split.right;
            ++inner->count;
            return {loc, SplitResult{}};
        }

        // Inner node is full: split inner node.
        // Temporarily build InnerCap + 1 keys and InnerCap + 2 children.
        std::vector<Key> all_keys;
        all_keys.reserve(InnerCap + 1);
        for (uint16_t i = 0; i < child_idx; ++i) {
            all_keys.push_back(std::move(iks[i]));
        }
        all_keys.push_back(std::move(child_split.sep));
        for (uint16_t i = child_idx; i < inner->count; ++i) {
            all_keys.push_back(std::move(iks[i]));
        }
        for (uint16_t i = 0; i < inner->count; ++i) {
            std::destroy_at(iks + i);
        }

        NodeBase* all_children[InnerCap + 2];
        for (uint16_t i = 0; i <= child_idx; ++i) {
            all_children[i] = inner->children[i];
        }
        all_children[child_idx + 1] = child_split.right;
        for (uint16_t i = child_idx + 1; i <= inner->count; ++i) {
            all_children[i + 1] = inner->children[i];
        }

        constexpr uint16_t kMid = static_cast<uint16_t>((InnerCap + 1) / 2);
        auto* right_inner = new InnerNode();
        Key* rks = right_inner->keys();

        for (uint16_t i = 0; i < kMid; ++i) {
            std::construct_at(iks + i, std::move(all_keys[i]));
        }
        for (uint16_t i = 0; i <= kMid; ++i) {
            inner->children[i] = all_children[i];
        }
        inner->count = kMid;

        Key promoted = std::move(all_keys[kMid]);

        uint16_t rcount = static_cast<uint16_t>((InnerCap + 1) - kMid - 1);
        for (uint16_t i = 0; i < rcount; ++i) {
            std::construct_at(rks + i, std::move(all_keys[kMid + 1 + i]));
        }
        for (uint16_t i = 0; i <= rcount; ++i) {
            right_inner->children[i] = all_children[kMid + 1 + i];
        }
        right_inner->count = rcount;

        SplitResult sr;
        sr.split = true;
        sr.sep = std::move(promoted);
        sr.right = right_inner;
        return {loc, std::move(sr)};
    }

public:
    class const_iterator {
    public:
        using iterator_category = std::bidirectional_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = Key;
        using pointer = const Key*;
        using reference = const Key&;

        const_iterator() noexcept = default;
        const_iterator(const LeafNode* leaf, uint16_t idx, const LeafNode* last_leaf = nullptr) noexcept
            : leaf_(leaf), idx_(idx), last_leaf_(last_leaf) {}

        [[nodiscard]] reference operator*() const noexcept { return leaf_->keys()[idx_]; }
        [[nodiscard]] pointer operator->() const noexcept { return leaf_->keys() + idx_; }

        const_iterator& operator++() noexcept {
            ++idx_;
            if (idx_ >= leaf_->count) {
                leaf_ = leaf_->next;
                idx_ = 0;
            }
            return *this;
        }

        const_iterator operator++(int) noexcept {
            const_iterator tmp = *this;
            ++(*this);
            return tmp;
        }

        const_iterator& operator--() noexcept {
            if (!leaf_) {
                leaf_ = last_leaf_;
                idx_ = leaf_ ? static_cast<uint16_t>(leaf_->count - 1) : 0;
            } else if (idx_ > 0) {
                --idx_;
            } else {
                leaf_ = leaf_->prev;
                idx_ = leaf_ ? static_cast<uint16_t>(leaf_->count - 1) : 0;
            }
            return *this;
        }

        const_iterator operator--(int) noexcept {
            const_iterator tmp = *this;
            --(*this);
            return tmp;
        }

        [[nodiscard]] bool operator==(const const_iterator& other) const noexcept {
            return leaf_ == other.leaf_ && idx_ == other.idx_;
        }

        [[nodiscard]] const LeafNode* leaf() const noexcept { return leaf_; }
        [[nodiscard]] uint16_t index() const noexcept { return idx_; }

    private:
        const LeafNode* leaf_ = nullptr;
        uint16_t idx_ = 0;
        const LeafNode* last_leaf_ = nullptr;
    };

    using iterator = const_iterator;
    using cursor_type = BTreeCursor<Key, Compare, LeafCap, InnerCap>;

    BTreeSet() = default;
    explicit BTreeSet(Compare comp) : comp_(std::move(comp)) {}

    ~BTreeSet() noexcept { destroy_subtree(root_); }

    BTreeSet(const BTreeSet& other) : comp_(other.comp_) {
        for (const auto& k : other) {
            insert(k);
        }
    }

    BTreeSet& operator=(const BTreeSet& other) {
        if (this != &other) {
            BTreeSet tmp(other);
            swap(tmp);
        }
        return *this;
    }

    BTreeSet(BTreeSet&& other) noexcept
        : root_(std::exchange(other.root_, nullptr)),
          first_leaf_(std::exchange(other.first_leaf_, nullptr)),
          last_leaf_(std::exchange(other.last_leaf_, nullptr)),
          size_(std::exchange(other.size_, 0)),
          comp_(std::move(other.comp_)) {}

    BTreeSet& operator=(BTreeSet&& other) noexcept {
        if (this != &other) {
            destroy_subtree(root_);
            root_ = std::exchange(other.root_, nullptr);
            first_leaf_ = std::exchange(other.first_leaf_, nullptr);
            last_leaf_ = std::exchange(other.last_leaf_, nullptr);
            size_ = std::exchange(other.size_, 0);
            comp_ = std::move(other.comp_);
        }
        return *this;
    }

    void swap(BTreeSet& other) noexcept {
        std::swap(root_, other.root_);
        std::swap(first_leaf_, other.first_leaf_);
        std::swap(last_leaf_, other.last_leaf_);
        std::swap(size_, other.size_);
        std::swap(comp_, other.comp_);
    }

    void clear() noexcept {
        destroy_subtree(root_);
        root_ = nullptr;
        first_leaf_ = nullptr;
        last_leaf_ = nullptr;
        size_ = 0;
    }

    // O(N) bottom-up B+Tree bulk builder from strictly sorted, strictly unique keys.
    // Packs leaves to 100% capacity with ZERO splits and ZERO root descents.
    void assign_sorted_unique(const Key* data, size_t n) {
        clear();
        if (n == 0) return;

        const size_t num_leaves = (n + LeafCap - 1) / LeafCap;
        std::vector<NodeBase*> cur_nodes;
        cur_nodes.reserve(num_leaves);
        std::vector<Key> cur_first_keys;
        cur_first_keys.reserve(num_leaves);

        LeafNode* prev_leaf = nullptr;
        size_t pos = 0;
        for (size_t li = 0; li < num_leaves; ++li) {
            const size_t cnt = std::min(LeafCap, n - pos);
            auto* leaf = new LeafNode();
            Key* ks = leaf->keys();
            for (size_t j = 0; j < cnt; ++j) {
                std::construct_at(ks + j, data[pos + j]);
            }
            leaf->count = static_cast<uint16_t>(cnt);
            leaf->prev = prev_leaf;
            if (prev_leaf) {
                prev_leaf->next = leaf;
            } else {
                first_leaf_ = leaf;
            }
            prev_leaf = leaf;
            cur_nodes.push_back(leaf);
            cur_first_keys.push_back(ks[0]);
            pos += cnt;
        }
        last_leaf_ = prev_leaf;
        size_ = n;

        // Build inner levels bottom-up.
        constexpr size_t kMaxChildren = InnerCap + 1;
        while (cur_nodes.size() > 1) {
            const size_t num_parents = (cur_nodes.size() + kMaxChildren - 1) / kMaxChildren;
            std::vector<NodeBase*> next_nodes;
            next_nodes.reserve(num_parents);
            std::vector<Key> next_first_keys;
            next_first_keys.reserve(num_parents);

            size_t cpos = 0;
            for (size_t pi = 0; pi < num_parents; ++pi) {
                size_t rem_nodes = cur_nodes.size() - cpos;
                size_t rem_parents = num_parents - pi;
                // Ensure every inner node gets >= 2 children when possible.
                size_t take = std::min(kMaxChildren, rem_nodes);
                if (rem_parents > 1 && rem_nodes - take < rem_parents - 1) {
                    take = rem_nodes - (rem_parents - 1);
                }
                auto* inner = new InnerNode();
                Key* iks = inner->keys();
                inner->children[0] = cur_nodes[cpos];
                for (size_t j = 1; j < take; ++j) {
                    std::construct_at(iks + (j - 1), cur_first_keys[cpos + j]);
                    inner->children[j] = cur_nodes[cpos + j];
                }
                inner->count = static_cast<uint16_t>(take - 1);
                next_nodes.push_back(inner);
                next_first_keys.push_back(std::move(cur_first_keys[cpos]));
                cpos += take;
            }
            cur_nodes = std::move(next_nodes);
            cur_first_keys = std::move(next_first_keys);
        }
        root_ = cur_nodes[0];
    }

    // Move variant of bottom-up O(N) bulk builder.
    void assign_sorted_unique_move(Key* data, size_t n) {
        clear();
        if (n == 0) return;

        const size_t num_leaves = (n + LeafCap - 1) / LeafCap;
        std::vector<NodeBase*> cur_nodes;
        cur_nodes.reserve(num_leaves);
        std::vector<Key> cur_first_keys;
        cur_first_keys.reserve(num_leaves);

        LeafNode* prev_leaf = nullptr;
        size_t pos = 0;
        for (size_t li = 0; li < num_leaves; ++li) {
            const size_t cnt = std::min(LeafCap, n - pos);
            auto* leaf = new LeafNode();
            Key* ks = leaf->keys();
            for (size_t j = 0; j < cnt; ++j) {
                std::construct_at(ks + j, std::move(data[pos + j]));
            }
            leaf->count = static_cast<uint16_t>(cnt);
            leaf->prev = prev_leaf;
            if (prev_leaf) {
                prev_leaf->next = leaf;
            } else {
                first_leaf_ = leaf;
            }
            prev_leaf = leaf;
            cur_nodes.push_back(leaf);
            cur_first_keys.push_back(ks[0]);
            pos += cnt;
        }
        last_leaf_ = prev_leaf;
        size_ = n;

        constexpr size_t kMaxChildren = InnerCap + 1;
        while (cur_nodes.size() > 1) {
            const size_t num_parents = (cur_nodes.size() + kMaxChildren - 1) / kMaxChildren;
            std::vector<NodeBase*> next_nodes;
            next_nodes.reserve(num_parents);
            std::vector<Key> next_first_keys;
            next_first_keys.reserve(num_parents);

            size_t cpos = 0;
            for (size_t pi = 0; pi < num_parents; ++pi) {
                size_t rem_nodes = cur_nodes.size() - cpos;
                size_t rem_parents = num_parents - pi;
                size_t take = std::min(kMaxChildren, rem_nodes);
                if (rem_parents > 1 && rem_nodes - take < rem_parents - 1) {
                    take = rem_nodes - (rem_parents - 1);
                }
                auto* inner = new InnerNode();
                Key* iks = inner->keys();
                inner->children[0] = cur_nodes[cpos];
                for (size_t j = 1; j < take; ++j) {
                    std::construct_at(iks + (j - 1), cur_first_keys[cpos + j]);
                    inner->children[j] = cur_nodes[cpos + j];
                }
                inner->count = static_cast<uint16_t>(take - 1);
                next_nodes.push_back(inner);
                next_first_keys.push_back(std::move(cur_first_keys[cpos]));
                cpos += take;
            }
            cur_nodes = std::move(next_nodes);
            cur_first_keys = std::move(next_first_keys);
        }
        root_ = cur_nodes[0];
    }

    [[nodiscard]] size_t size() const noexcept { return size_; }
    [[nodiscard]] bool empty() const noexcept { return size_ == 0; }
    [[nodiscard]] const Compare& key_comp() const noexcept { return comp_; }
    [[nodiscard]] const LeafNode* first_leaf() const noexcept { return first_leaf_; }
    [[nodiscard]] const LeafNode* last_leaf() const noexcept { return last_leaf_; }

    template <typename KeyArg>
    std::pair<iterator, bool> insert_impl(KeyArg&& key) {
        if (!root_) {
            auto* leaf = new LeafNode();
            std::construct_at(leaf->keys(), std::forward<KeyArg>(key));
            leaf->count = 1;
            root_ = leaf;
            first_leaf_ = leaf;
            last_leaf_ = leaf;
            size_ = 1;
            return {iterator(leaf, 0, last_leaf_), true};
        }

        bool inserted = false;
        auto [loc, root_split] = insert_recursive(root_, std::forward<KeyArg>(key), inserted);
        if (root_split.split) {
            auto* new_root = new InnerNode();
            std::construct_at(new_root->keys(), std::move(root_split.sep));
            new_root->children[0] = root_;
            new_root->children[1] = root_split.right;
            new_root->count = 1;
            root_ = new_root;
        }
        return {iterator(loc.first, loc.second, last_leaf_), inserted};
    }

    std::pair<iterator, bool> insert(const Key& key) { return insert_impl(key); }
    std::pair<iterator, bool> insert(Key&& key) { return insert_impl(std::move(key)); }

    template <typename... Args>
    std::pair<iterator, bool> emplace(Args&&... args) {
        Key tmp(std::forward<Args>(args)...);
        return insert_impl(std::move(tmp));
    }

    // Simple, leak-free erase (removes from leaf; compacts empty leaf cleanly).
    size_t erase(const Key& key) {
        if (!root_) return 0;
        LeafNode* leaf = find_leaf_exact(key);
        Key* ks = leaf->keys();
        uint16_t pos = lower_bound_in(ks, leaf->count, key);
        if (pos >= leaf->count || comp_(key, ks[pos]) || comp_(ks[pos], key)) {
            return 0;
        }
        for (uint16_t i = pos; i + 1 < leaf->count; ++i) {
            ks[i] = std::move(ks[i + 1]);
        }
        std::destroy_at(ks + leaf->count - 1);
        --leaf->count;
        --size_;
        if (size_ == 0) {
            clear();
        }
        return 1;
    }

    [[nodiscard]] const_iterator find(const Key& key) const noexcept {
        if (!root_) return end();
        const LeafNode* leaf = find_leaf_exact(key);
        while (leaf && leaf->count == 0) leaf = leaf->next;
        if (!leaf) return end();
        uint16_t pos = lower_bound_in(leaf->keys(), leaf->count, key);
        if (pos < leaf->count && !comp_(key, leaf->keys()[pos]) && !comp_(leaf->keys()[pos], key)) {
            return const_iterator(leaf, pos, last_leaf_);
        }
        return end();
    }

    [[nodiscard]] bool contains(const Key& key) const noexcept {
        return find(key) != end();
    }

    // Monotone predicate lower_bound: returns first iterator where `!less_pred(*it)`.
    // Works for both exact keys and tuple prefix queries across leaf boundaries.
    template <typename LessPred>
    [[nodiscard]] const_iterator lower_bound_pred(LessPred&& less_pred) const {
        if (!root_) return end();
        const NodeBase* cur = root_;
        while (!cur->is_leaf) {
            const auto* inner = static_cast<const InnerNode*>(cur);
            uint16_t idx = find_first_not_pred(inner->keys(), inner->count, less_pred);
            cur = inner->children[idx];
        }
        const auto* leaf = static_cast<const LeafNode*>(cur);
        while (leaf) {
            uint16_t pos = find_first_not_pred(leaf->keys(), leaf->count, less_pred);
            if (pos < leaf->count) {
                return const_iterator(leaf, pos, last_leaf_);
            }
            leaf = leaf->next;
        }
        return end();
    }

    [[nodiscard]] const_iterator lower_bound(const Key& key) const {
        return lower_bound_pred([&](const Key& k) { return comp_(k, key); });
    }

    [[nodiscard]] const_iterator upper_bound(const Key& key) const {
        return lower_bound_pred([&](const Key& k) { return !comp_(key, k); });
    }

    [[nodiscard]] const_iterator begin() const noexcept {
        const LeafNode* l = first_leaf_;
        while (l && l->count == 0) l = l->next;
        return const_iterator(l, 0, last_leaf_);
    }

    [[nodiscard]] const_iterator end() const noexcept {
        return const_iterator(nullptr, 0, last_leaf_);
    }

    [[nodiscard]] const_iterator cbegin() const noexcept { return begin(); }
    [[nodiscard]] const_iterator cend() const noexcept { return end(); }

    [[nodiscard]] cursor_type cursor() const noexcept;
    [[nodiscard]] cursor_type cursor_from(const Key& lower) const;
};

// ============================================================================
// BTreeCursor: Leapfrog Triejoin cursor over BTreeSet<Key, ...>
// ============================================================================
template <typename Key, typename Compare, size_t LeafCap, size_t InnerCap>
class BTreeCursor {
public:
    using tree_type = BTreeSet<Key, Compare, LeafCap, InnerCap>;
    using leaf_type = typename tree_type::LeafNode;
    using key_type = Key;

    BTreeCursor() noexcept = default;

    explicit BTreeCursor(const tree_type* tree) noexcept
        : tree_(tree), leaf_(tree ? tree->first_leaf() : nullptr), idx_(0) {
        skip_empty_leaves();
    }

    BTreeCursor(const tree_type* tree, const leaf_type* leaf, uint16_t idx) noexcept
        : tree_(tree), leaf_(leaf), idx_(idx) {
        skip_empty_leaves();
    }

    [[nodiscard]] bool at_end() const noexcept { return leaf_ == nullptr; }

    [[nodiscard]] const Key& key() const noexcept {
        assert(leaf_ != nullptr && idx_ < leaf_->count);
        return leaf_->keys()[idx_];
    }

    void next() noexcept {
        if (!leaf_) return;
        ++idx_;
        if (idx_ >= leaf_->count) {
            leaf_ = leaf_->next;
            idx_ = 0;
            skip_empty_leaves();
        }
    }

    void seek(const Key& target) {
        if (!leaf_) return;
        const auto& comp = tree_->key_comp();
        if (!comp(leaf_->keys()[idx_], target)) {
            return;
        }
        // Fast path 1: target lies inside current leaf.
        if (!comp(leaf_->keys()[leaf_->count - 1], target)) {
            idx_ = binary_search_leaf(leaf_, idx_, target, comp);
            return;
        }
        // Fast path 2: check immediate next leaf before full B+Tree descent.
        const leaf_type* nxt = leaf_->next;
        while (nxt && nxt->count == 0) nxt = nxt->next;
        if (!nxt) {
            leaf_ = nullptr;
            idx_ = 0;
            return;
        }
        if (!comp(nxt->keys()[nxt->count - 1], target)) {
            leaf_ = nxt;
            idx_ = binary_search_leaf(nxt, 0, target, comp);
            return;
        }
        // Full O(log N) B+Tree lower_bound descent.
        auto it = tree_->lower_bound(target);
        leaf_ = it.leaf();
        idx_ = it.index();
    }

    void reset() noexcept {
        leaf_ = tree_ ? tree_->first_leaf() : nullptr;
        idx_ = 0;
        skip_empty_leaves();
    }

private:
    void skip_empty_leaves() noexcept {
        while (leaf_ && leaf_->count == 0) {
            leaf_ = leaf_->next;
            idx_ = 0;
        }
    }

    static uint16_t binary_search_leaf(
        const leaf_type* leaf, uint16_t lo, const Key& target, const Compare& comp) noexcept {
        uint16_t hi = leaf->count;
        const Key* ks = leaf->keys();
        while (lo < hi) {
            uint16_t mid = static_cast<uint16_t>(lo + ((hi - lo) >> 1));
            if (comp(ks[mid], target)) {
                lo = static_cast<uint16_t>(mid + 1);
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    const tree_type* tree_ = nullptr;
    const leaf_type* leaf_ = nullptr;
    uint16_t idx_ = 0;
};

template <typename Key, typename Compare, size_t LeafCap, size_t InnerCap>
inline auto BTreeSet<Key, Compare, LeafCap, InnerCap>::cursor() const noexcept -> cursor_type {
    return cursor_type(this);
}

template <typename Key, typename Compare, size_t LeafCap, size_t InnerCap>
inline auto BTreeSet<Key, Compare, LeafCap, InnerCap>::cursor_from(const Key& lower) const -> cursor_type {
    auto it = lower_bound(lower);
    return cursor_type(this, it.leaf(), it.index());
}

// ============================================================================
// BTreePrefixCursor<Tuple, PrefixLen>:
// Trie-level Leapfrog cursor over column `PrefixLen` of a `BTreeSet<Tuple>`
// restricted to tuples matching a fixed `std::tuple<PrefixCols...>` prefix!
// Automatically skips duplicates at column `PrefixLen` so Leapfrog Triejoin
// iterates distinct values at every trie level cleanly.
// ============================================================================
namespace detail {

template <size_t N, typename TupleA, typename TupleB>
[[nodiscard]] inline bool prefix_less(const TupleA& a, const TupleB& b) noexcept {
    if constexpr (N == 0) {
        return false;
    } else {
        bool decided = false;
        bool result = false;
        [&]<size_t... Is>(std::index_sequence<Is...>) {
            (void)((!decided && (std::get<Is>(a) != std::get<Is>(b)
                                     ? (decided = true, result = (std::get<Is>(a) < std::get<Is>(b)), true)
                                     : false)) || ...);
        }(std::make_index_sequence<N>{});
        return result;
    }
}

template <size_t N, typename TupleA, typename TupleB>
[[nodiscard]] inline bool prefix_equal(const TupleA& a, const TupleB& b) noexcept {
    if constexpr (N == 0) {
        return true;
    } else {
        return [&]<size_t... Is>(std::index_sequence<Is...>) {
            return ((std::get<Is>(a) == std::get<Is>(b)) && ...);
        }(std::make_index_sequence<N>{});
    }
}

template <size_t PrefixLen, typename Tuple, typename PrefixTuple, typename ColType>
[[nodiscard]] inline bool tuple_before_prefix_and_col(
    const Tuple& t, const PrefixTuple& prefix, const ColType& col_val) noexcept {
    if constexpr (PrefixLen > 0) {
        if (prefix_less<PrefixLen>(t, prefix)) return true;
        if (!prefix_equal<PrefixLen>(t, prefix)) return false;
    }
    return std::get<PrefixLen>(t) < col_val;
}

template <size_t PrefixLen, typename Tuple, typename PrefixTuple, typename ColType>
[[nodiscard]] inline bool tuple_leq_prefix_and_col(
    const Tuple& t, const PrefixTuple& prefix, const ColType& col_val) noexcept {
    if constexpr (PrefixLen > 0) {
        if (prefix_less<PrefixLen>(t, prefix)) return true;
        if (!prefix_equal<PrefixLen>(t, prefix)) return false;
    }
    return !(col_val < std::get<PrefixLen>(t));
}

} // namespace detail

template <
    typename Tuple,
    size_t Level,
    typename PrefixTuple = std::tuple<>,
    typename Compare = std::less<Tuple>,
    size_t LeafCap = detail::default_btree_leaf_cap<Tuple>(),
    size_t InnerCap = detail::default_btree_inner_cap<Tuple>()>
class BTreeTrieCursor {
public:
    static_assert(Level < std::tuple_size_v<Tuple>, "BTreeTrieCursor Level out of range");
    static_assert(std::tuple_size_v<PrefixTuple> == Level, "PrefixTuple size must equal Level");

    using tree_type = BTreeSet<Tuple, Compare, LeafCap, InnerCap>;
    using leaf_type = typename tree_type::LeafNode;
    using key_type = std::tuple_element_t<Level, Tuple>;

    BTreeTrieCursor() noexcept = default;

    BTreeTrieCursor(const tree_type* tree, PrefixTuple prefix = {})
        : tree_(tree), prefix_(std::move(prefix)) {
        open(prefix_);
    }

    void open(PrefixTuple prefix) {
        prefix_ = std::move(prefix);
        if (!tree_ || tree_->empty()) {
            leaf_ = nullptr;
            idx_ = 0;
            return;
        }
        if constexpr (Level == 0) {
            auto it = tree_->begin();
            leaf_ = it.leaf();
            idx_ = it.index();
        } else {
            auto it = tree_->lower_bound_pred([&](const Tuple& t) {
                return detail::prefix_less<Level>(t, prefix_);
            });
            leaf_ = it.leaf();
            idx_ = it.index();
            validate_prefix();
        }
    }

    [[nodiscard]] bool at_end() const noexcept { return leaf_ == nullptr; }

    [[nodiscard]] const key_type& key() const noexcept {
        assert(leaf_ != nullptr && idx_ < leaf_->count);
        return std::get<Level>(leaf_->keys()[idx_]);
    }

    [[nodiscard]] const Tuple& tuple() const noexcept {
        assert(leaf_ != nullptr && idx_ < leaf_->count);
        return leaf_->keys()[idx_];
    }

    // Advances to the next DISTINCT value at `Level` within `prefix_`.
    void next() {
        if (!leaf_) return;
        if constexpr (Level + 1 == std::tuple_size_v<Tuple>) {
            // Last column of a BTreeSet<Tuple>: values within a fixed prefix are strictly unique!
            ++idx_;
            if (idx_ >= leaf_->count) {
                leaf_ = leaf_->next;
                idx_ = 0;
                skip_empty_leaves();
            }
            validate_prefix();
        } else {
            const Tuple* ks = leaf_->keys();
            const key_type cur_val = std::get<Level>(ks[idx_]);
            // Fast 1-step check for distinct immediate neighbor in current leaf.
            if (idx_ + 1 < leaf_->count) {
                if (std::get<Level>(ks[idx_ + 1]) != cur_val) {
                    ++idx_;
                    validate_prefix();
                    return;
                }
            }
            // Fast scan within current leaf first.
            while (leaf_) {
                ks = leaf_->keys();
                if (detail::tuple_leq_prefix_and_col<Level>(ks[leaf_->count - 1], prefix_, cur_val)) {
                    // Check if entire leaf belongs to cur_val; if next leaf also starts with cur_val, jump via tree!
                    const leaf_type* nxt = leaf_->next;
                    while (nxt && nxt->count == 0) nxt = nxt->next;
                    if (!nxt) {
                        leaf_ = nullptr;
                        idx_ = 0;
                        return;
                    }
                    if (!detail::prefix_equal<Level>(nxt->keys()[0], prefix_)) {
                        leaf_ = nullptr;
                        idx_ = 0;
                        return;
                    }
                    if (std::get<Level>(nxt->keys()[0]) != cur_val) {
                        leaf_ = nxt;
                        idx_ = 0;
                        return;
                    }
                    // Many duplicates spanning leaves: O(log N) upper_bound jump!
                    auto it = tree_->lower_bound_pred([&](const Tuple& t) {
                        return detail::tuple_leq_prefix_and_col<Level>(t, prefix_, cur_val);
                    });
                    leaf_ = it.leaf();
                    idx_ = it.index();
                    validate_prefix();
                    return;
                }
                // Next distinct value is within current leaf: binary search.
                uint16_t lo = static_cast<uint16_t>(idx_ + 1);
                uint16_t hi = leaf_->count;
                while (lo < hi) {
                    uint16_t mid = static_cast<uint16_t>(lo + ((hi - lo) >> 1));
                    if (detail::tuple_leq_prefix_and_col<Level>(ks[mid], prefix_, cur_val)) {
                        lo = static_cast<uint16_t>(mid + 1);
                    } else {
                        hi = mid;
                    }
                }
                idx_ = lo;
                validate_prefix();
                return;
            }
        }
    }

    void seek(const key_type& target) {
        if (!leaf_) return;
        const Tuple* ks = leaf_->keys();
        if (!(std::get<Level>(ks[idx_]) < target)) {
            return;
        }
        // Fast path 1: inside current leaf.
        if (!detail::tuple_before_prefix_and_col<Level>(
                ks[leaf_->count - 1], prefix_, target)) {
            uint16_t lo = idx_;
            uint16_t hi = leaf_->count;
            while (lo < hi) {
                uint16_t mid = static_cast<uint16_t>(lo + ((hi - lo) >> 1));
                if (detail::tuple_before_prefix_and_col<Level>(ks[mid], prefix_, target)) {
                    lo = static_cast<uint16_t>(mid + 1);
                } else {
                    hi = mid;
                }
            }
            idx_ = lo;
            validate_prefix();
            return;
        }
        // Fast path 2: immediate next leaf (also short-circuits end-of-prefix without root descent!).
        const leaf_type* nxt = leaf_->next;
        while (nxt && nxt->count == 0) nxt = nxt->next;
        if (!nxt) {
            leaf_ = nullptr;
            idx_ = 0;
            return;
        }
        if constexpr (Level > 0) {
            if (!detail::prefix_equal<Level>(nxt->keys()[0], prefix_)) {
                leaf_ = nullptr;
                idx_ = 0;
                return;
            }
        }
        if (!detail::tuple_before_prefix_and_col<Level>(
                nxt->keys()[nxt->count - 1], prefix_, target)) {
            leaf_ = nxt;
            const Tuple* nks = nxt->keys();
            uint16_t lo = 0;
            uint16_t hi = nxt->count;
            while (lo < hi) {
                uint16_t mid = static_cast<uint16_t>(lo + ((hi - lo) >> 1));
                if (detail::tuple_before_prefix_and_col<Level>(nks[mid], prefix_, target)) {
                    lo = static_cast<uint16_t>(mid + 1);
                } else {
                    hi = mid;
                }
            }
            idx_ = lo;
            validate_prefix();
            return;
        }
        // Full B+Tree descent.
        auto it = tree_->lower_bound_pred([&](const Tuple& t) {
            return detail::tuple_before_prefix_and_col<Level>(t, prefix_, target);
        });
        leaf_ = it.leaf();
        idx_ = it.index();
        validate_prefix();
    }

private:
    void skip_empty_leaves() noexcept {
        while (leaf_ && leaf_->count == 0) {
            leaf_ = leaf_->next;
            idx_ = 0;
        }
    }

    void validate_prefix() noexcept {
        skip_empty_leaves();
        if constexpr (Level > 0) {
            if (leaf_ && !detail::prefix_equal<Level>(leaf_->keys()[idx_], prefix_)) {
                leaf_ = nullptr;
                idx_ = 0;
            }
        }
    }

    const tree_type* tree_ = nullptr;
    PrefixTuple prefix_{};
    const leaf_type* leaf_ = nullptr;
    uint16_t idx_ = 0;
};

template <size_t Level, typename Tuple, typename Compare, size_t LeafCap, size_t InnerCap, typename PrefixTuple = std::tuple<>>
[[nodiscard]] inline auto make_trie_cursor(
    const BTreeSet<Tuple, Compare, LeafCap, InnerCap>& tree,
    PrefixTuple prefix = {}) {
    return BTreeTrieCursor<Tuple, Level, PrefixTuple, Compare, LeafCap, InnerCap>(&tree, std::move(prefix));
}

// ============================================================================
// Leapfrog Triejoin Multi-Way Intersection
// ============================================================================
namespace detail {

template <typename EmitFn, typename Key>
inline bool invoke_emit(EmitFn&& emit, const Key& k) {
    if constexpr (std::is_same_v<std::invoke_result_t<EmitFn&, const Key&>, bool>) {
        return emit(k);
    } else {
        emit(k);
        return true;
    }
}

} // namespace detail

// Homogeneous span/vector of cursor pointers: `leapfrog_intersect(cursors, emit_fn)`
template <LeapfrogCursor Cursor, typename EmitFn>
inline void leapfrog_intersect(std::span<Cursor*> cursors, EmitFn&& emit) {
    const size_t k = cursors.size();
    if (k == 0) return;

    for (size_t i = 0; i < k; ++i) {
        if (cursors[i]->at_end()) return;
    }

    if (k == 1) {
        Cursor* c = cursors[0];
        while (!c->at_end()) {
            if (!detail::invoke_emit(emit, c->key())) return;
            c->next();
        }
        return;
    }

    // Sort cursors ascending by current key (insertion sort; k is typically 2..8).
    for (size_t i = 1; i < k; ++i) {
        Cursor* cur = cursors[i];
        size_t j = i;
        while (j > 0 && cur->key() < cursors[j - 1]->key()) {
            cursors[j] = cursors[j - 1];
            --j;
        }
        cursors[j] = cur;
    }

    size_t p = 0;
    using KeyT = typename Cursor::key_type;
    KeyT max_key = cursors[k - 1]->key();

    while (true) {
        Cursor* cp = cursors[p];
        const KeyT& min_key = cp->key();
        if (!(min_key < max_key) && !(max_key < min_key)) {
            if (!detail::invoke_emit(emit, min_key)) return;
            cp->next();
            if (cp->at_end()) return;
            max_key = cp->key();
            p = (p + 1 == k) ? 0 : (p + 1);
        } else {
            cp->seek(max_key);
            if (cp->at_end()) return;
            max_key = cp->key();
            p = (p + 1 == k) ? 0 : (p + 1);
        }
    }
}

template <LeapfrogCursor Cursor, typename EmitFn>
inline void leapfrog_intersect(std::vector<Cursor>& cursors, EmitFn&& emit) {
    std::vector<Cursor*> ptrs;
    ptrs.reserve(cursors.size());
    for (auto& c : cursors) {
        ptrs.push_back(&c);
    }
    leapfrog_intersect(std::span<Cursor*>(ptrs), std::forward<EmitFn>(emit));
}

// Heterogeneous variadic Leapfrog intersection!
// Allows intersecting e.g. a BTreeTrieCursor<Tuple, 0>, a BTreeTrieCursor<Tuple, 1>,
// and a SliceCursor<uint32_t> simultaneously with ZERO virtual dispatch!
namespace detail {

template <typename KeyT>
struct ErasedCursorRef {
    void* obj = nullptr;
    bool (*at_end_fn)(const void*) = nullptr;
    const KeyT& (*key_fn)(const void*) = nullptr;
    void (*next_fn)(void*) = nullptr;
    void (*seek_fn)(void*, const KeyT&) = nullptr;

    template <LeapfrogCursor C>
    static ErasedCursorRef from(C& c) noexcept {
        static_assert(std::is_same_v<typename C::key_type, KeyT>,
                      "All cursors in leapfrog_intersect must share the same key_type");
        return ErasedCursorRef{
            std::addressof(c),
            [](const void* p) -> bool { return static_cast<const C*>(p)->at_end(); },
            [](const void* p) -> const KeyT& { return static_cast<const C*>(p)->key(); },
            [](void* p) { static_cast<C*>(p)->next(); },
            [](void* p, const KeyT& target) { static_cast<C*>(p)->seek(target); },
        };
    }

    using key_type = KeyT;
    [[nodiscard]] bool at_end() const { return at_end_fn(obj); }
    [[nodiscard]] const KeyT& key() const { return key_fn(obj); }
    void next() { next_fn(obj); }
    void seek(const KeyT& target) { seek_fn(obj, target); }
};

template <typename C>
struct is_slice_cursor_default_less : std::false_type {};
template <typename T>
struct is_slice_cursor_default_less<SliceCursor<T, std::less<T>>> : std::true_type {};

template <typename EmitFn, LeapfrogCursor C0, LeapfrogCursor C1>
inline void leapfrog_intersect_two(EmitFn&& emit, C0& c0, C1& c1) {
    if (c0.at_end() || c1.at_end()) return;
    while (true) {
        const auto& k0 = c0.key();
        const auto& k1 = c1.key();
        if (k0 < k1) {
            c0.seek(k1);
            if (c0.at_end()) return;
        } else if (k1 < k0) {
            c1.seek(k0);
            if (c1.at_end()) return;
        } else {
            if (!invoke_emit(emit, k0)) return;
            c0.next();
            if (c0.at_end()) return;
            c1.next();
            if (c1.at_end()) return;
        }
    }
}

template <size_t Idx, typename TuplePtrs, typename Fn>
inline decltype(auto) visit_cursor_at(size_t target, TuplePtrs& tup, Fn&& fn) {
    if constexpr (Idx + 1 == std::tuple_size_v<TuplePtrs>) {
        return fn(*std::get<Idx>(tup));
    } else {
        if (target == Idx) {
            return fn(*std::get<Idx>(tup));
        }
        return visit_cursor_at<Idx + 1>(target, tup, std::forward<Fn>(fn));
    }
}

// Zero-indirection inline Leapfrog over K >= 3 heterogeneous cursors (NO function pointers!).
template <typename EmitFn, LeapfrogCursor... Cs>
inline void leapfrog_intersect_tuple(EmitFn&& emit, Cs&... cs) {
    constexpr size_t K = sizeof...(Cs);
    if ((cs.at_end() || ...)) return;

    using KeyT = typename std::tuple_element_t<0, std::tuple<Cs...>>::key_type;
    std::tuple<Cs*...> tup(&cs...);
    std::array<size_t, K> order{};
    for (size_t i = 0; i < K; ++i) order[i] = i;

    auto key_of = [&](size_t idx) -> const KeyT& {
        return visit_cursor_at<0>(idx, tup, [](const auto& c) -> const KeyT& { return c.key(); });
    };

    // Sort `order` ascending by current key (insertion sort, K is tiny).
    for (size_t i = 1; i < K; ++i) {
        size_t cur_id = order[i];
        const KeyT& cur_k = key_of(cur_id);
        size_t j = i;
        while (j > 0 && cur_k < key_of(order[j - 1])) {
            order[j] = order[j - 1];
            --j;
        }
        order[j] = cur_id;
    }

    size_t p = 0;
    KeyT max_key = key_of(order[K - 1]);

    while (true) {
        const size_t cid = order[p];
        bool done = false;
        visit_cursor_at<0>(cid, tup, [&](auto& cp) {
            const KeyT& min_key = cp.key();
            if (!(min_key < max_key) && !(max_key < min_key)) {
                if (!invoke_emit(emit, min_key)) {
                    done = true;
                    return;
                }
                cp.next();
                if (cp.at_end()) {
                    done = true;
                    return;
                }
                max_key = cp.key();
            } else {
                cp.seek(max_key);
                if (cp.at_end()) {
                    done = true;
                    return;
                }
                max_key = cp.key();
            }
        });
        if (done) return;
        p = (p + 1 == K) ? 0 : (p + 1);
    }
}

} // namespace detail

// Variadic overload: `leapfrog_intersect(emit_fn, cursor1, cursor2, ...)`
template <typename EmitFn, LeapfrogCursor First, LeapfrogCursor... Rest>
inline void leapfrog_intersect(EmitFn&& emit, First& first, Rest&... rest) {
    if constexpr (sizeof...(Rest) == 0) {
        while (!first.at_end()) {
            if (!detail::invoke_emit(emit, first.key())) return;
            first.next();
        }
    } else if constexpr (detail::is_slice_cursor_default_less<First>::value &&
                         (detail::is_slice_cursor_default_less<Rest>::value && ...)) {
        using KeyT = typename First::key_type;
        std::array<std::span<const KeyT>, 1 + sizeof...(Rest)> spans{
            first.remaining(), rest.remaining()...};
        simd::intersect_sorted_slices_emit(spans, std::forward<EmitFn>(emit));
    } else if constexpr (sizeof...(Rest) == 1) {
        detail::leapfrog_intersect_two(std::forward<EmitFn>(emit), first, rest...);
    } else if constexpr ((std::is_same_v<First, Rest> && ...)) {
        std::array<First*, 1 + sizeof...(Rest)> ptrs{&first, &rest...};
        leapfrog_intersect(std::span<First*>(ptrs), std::forward<EmitFn>(emit));
    } else {
        detail::leapfrog_intersect_tuple(std::forward<EmitFn>(emit), first, rest...);
    }
}

// SIMD-accelerated 2-way BTreeSet<uint32_t / int32_t> leaf intersection!
template <typename IntT, typename Compare, size_t LeafCap, size_t InnerCap, typename EmitFn>
requires (std::is_same_v<IntT, uint32_t> || std::is_same_v<IntT, int32_t>)
inline void btree_intersect_simd(
    const BTreeSet<IntT, Compare, LeafCap, InnerCap>& a,
    const BTreeSet<IntT, Compare, LeafCap, InnerCap>& b,
    EmitFn&& emit) {
    const auto* la = a.first_leaf();
    const auto* lb = b.first_leaf();
    IntT buf[LeafCap];

    while (la && lb) {
        if (la->count == 0) { la = la->next; continue; }
        if (lb->count == 0) { lb = lb->next; continue; }

        const IntT* ka = la->keys();
        const IntT* kb = lb->keys();
        const IntT a_max = ka[la->count - 1];
        const IntT b_max = kb[lb->count - 1];

        if (a_max < kb[0]) {
            la = la->next;
            continue;
        }
        if (b_max < ka[0]) {
            lb = lb->next;
            continue;
        }

        size_t n = 0;
        if constexpr (std::is_same_v<IntT, uint32_t>) {
            n = simd::intersect_sorted_u32(ka, la->count, kb, lb->count, buf);
        } else {
            n = simd::intersect_sorted_i32(ka, la->count, kb, lb->count, buf);
        }
        for (size_t i = 0; i < n; ++i) {
            if (!detail::invoke_emit(emit, buf[i])) return;
        }

        if (a_max <= b_max) la = la->next;
        if (b_max <= a_max) lb = lb->next;
    }
}

// ============================================================================
// Cache-Line B+Tree Map (`BTreeMap<K, V, Compare>`)
// ============================================================================
template <typename K, typename V, typename Compare = std::less<K>>
class BTreeMap {
public:
    using key_type = K;
    using mapped_type = V;
    using value_type = std::pair<K, V>;

private:
    struct PairCompare {
        [[no_unique_address]] Compare comp{};

        [[nodiscard]] bool operator()(const value_type& a, const value_type& b) const {
            return comp(a.first, b.first);
        }
    };

    BTreeSet<value_type, PairCompare> set_;
    [[no_unique_address]] Compare comp_{};

public:
    using const_iterator = typename BTreeSet<value_type, PairCompare>::const_iterator;
    using iterator = const_iterator;

    BTreeMap() = default;
    explicit BTreeMap(Compare comp) : set_(PairCompare{comp}), comp_(std::move(comp)) {}

    [[nodiscard]] size_t size() const noexcept { return set_.size(); }
    [[nodiscard]] bool empty() const noexcept { return set_.empty(); }
    void clear() noexcept { set_.clear(); }
    void swap(BTreeMap& other) noexcept {
        set_.swap(other.set_);
        std::swap(comp_, other.comp_);
    }

    std::pair<iterator, bool> insert(const value_type& kv) { return set_.insert(kv); }
    std::pair<iterator, bool> insert(value_type&& kv) { return set_.insert(std::move(kv)); }

    template <typename KeyArg, typename ValArg>
    std::pair<iterator, bool> emplace(KeyArg&& k, ValArg&& v) {
        return set_.emplace(std::forward<KeyArg>(k), std::forward<ValArg>(v));
    }

    template <typename KeyArg, typename ValArg>
    std::pair<iterator, bool> insert_or_assign(KeyArg&& k, ValArg&& v) {
        auto it = find(k);
        if (it != end()) {
            // Safe mutable value update: key is not modified, so B+Tree ordering is invariant.
            const_cast<V&>(it->second) = std::forward<ValArg>(v);
            return {it, false};
        }
        return set_.emplace(std::forward<KeyArg>(k), std::forward<ValArg>(v));
    }

    [[nodiscard]] const_iterator lower_bound(const K& key) const {
        return set_.lower_bound_pred([&](const value_type& kv) { return comp_(kv.first, key); });
    }

    [[nodiscard]] const_iterator upper_bound(const K& key) const {
        return set_.lower_bound_pred([&](const value_type& kv) { return !comp_(key, kv.first); });
    }

    [[nodiscard]] const_iterator find(const K& key) const {
        auto it = lower_bound(key);
        if (it != end() && !comp_(key, it->first) && !comp_(it->first, key)) {
            return it;
        }
        return end();
    }

    [[nodiscard]] bool contains(const K& key) const { return find(key) != end(); }

    [[nodiscard]] const V* get_ptr(const K& key) const {
        auto it = find(key);
        return it == end() ? nullptr : std::addressof(it->second);
    }

    [[nodiscard]] V* get_ptr(const K& key) {
        auto it = find(key);
        return it == end() ? nullptr : const_cast<V*>(std::addressof(it->second));
    }

    size_t erase(const K& key) {
        auto it = find(key);
        if (it == end()) return 0;
        value_type copy_key = *it;
        return set_.erase(copy_key);
    }

    [[nodiscard]] const_iterator begin() const noexcept { return set_.begin(); }
    [[nodiscard]] const_iterator end() const noexcept { return set_.end(); }
    [[nodiscard]] const_iterator cbegin() const noexcept { return set_.cbegin(); }
    [[nodiscard]] const_iterator cend() const noexcept { return set_.cend(); }
};

} // namespace lattix
