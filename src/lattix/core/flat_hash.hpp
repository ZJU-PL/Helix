#pragma once

#include "lattix/core/hash.hpp"
#include "lattix/core/thread_pool.hpp"

#include <algorithm>
#include <bit>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iterator>
#include <memory>
#include <new>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>

#if (defined(__ARM_NEON) || defined(__aarch64__)) && \
    (!defined(__BYTE_ORDER__) || __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
#define LATTIX_FLATHASH_NEON 1
#include <arm_neon.h>
#elif defined(__SSE2__)
#define LATTIX_FLATHASH_SSE2 1
#include <emmintrin.h>
#endif

#if defined(__clang__) || defined(__GNUC__)
#define LATTIX_FORCE_INLINE __attribute__((always_inline)) inline
#define LATTIX_LAMBDA_INLINE __attribute__((always_inline))
#define LATTIX_NOINLINE __attribute__((noinline))
#else
#define LATTIX_FORCE_INLINE inline
#define LATTIX_LAMBDA_INLINE
#define LATTIX_NOINLINE
#endif

namespace lattix {

namespace detail {

inline constexpr uint8_t kCtrlEmpty = 0x80;
inline constexpr uint8_t kCtrlDeleted = 0xFE;
#if defined(LATTIX_FLATHASH_NEON)
inline constexpr size_t kGroupWidth = 8;
#else
inline constexpr size_t kGroupWidth = 16;
#endif

[[nodiscard]] LATTIX_FORCE_INLINE constexpr uint8_t h2_tag(size_t hash) noexcept {
    if constexpr (sizeof(size_t) >= 8) {
        return static_cast<uint8_t>(hash >> 57);
    } else {
        return static_cast<uint8_t>(hash >> 25);
    }
}

[[nodiscard]] LATTIX_FORCE_INLINE constexpr size_t h1_index(size_t hash) noexcept {
    return hash;
}

[[nodiscard]] inline constexpr size_t next_pow2_min16(size_t n) noexcept {
    if (n <= 16) return 16;
    return std::bit_ceil(n);
}

[[nodiscard]] inline constexpr size_t max_load_for_cap(size_t cap) noexcept {
    // 7/8 max load factor (always leaves >= 2 empty slots for cap >= 16).
    return cap - (cap >> 3);
}

template <typename Slot>
[[nodiscard]] inline constexpr size_t table_alloc_align() noexcept {
    return alignof(Slot) > 16 ? alignof(Slot) : 16;
}

template <typename Slot>
[[nodiscard]] inline constexpr size_t table_slots_offset(size_t cap) noexcept {
    constexpr size_t a = table_alloc_align<Slot>();
    return (cap + kGroupWidth + a - 1) & ~(a - 1);
}

// Group of control tags:
//   - ARM64 NEON: 8-byte `uint8x8_t` (Abseil/hashbrown AArch64 design: direct 64-bit bitmask
//     via `vceq_u8` + `fmov` with ZERO `vshrn`, half the h2 false-positive rate, and half the
//     unaligned cache-line splits).
//   - x86-64 SSE2: 16-byte `__m128i` via `_mm_movemask_epi8`.
struct CtrlGroup {
#if defined(LATTIX_FLATHASH_NEON)
    uint8x8_t ctrl;

    explicit CtrlGroup(const uint8_t* ptr) noexcept : ctrl(vld1_u8(ptr)) {}

    struct BitMask {
        uint64_t mask; // bit 8*i + 7 is set iff lane i matched

        [[nodiscard]] explicit operator bool() const noexcept { return mask != 0; }
        [[nodiscard]] size_t lowest_set() const noexcept {
            return static_cast<size_t>(std::countr_zero(mask) >> 3);
        }
        void clear_lowest() noexcept { mask &= (mask - 1); }
    };

    [[nodiscard]] static LATTIX_FORCE_INLINE BitMask to_mask(uint8x8_t cmp) noexcept {
        uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(cmp), 0);
        return BitMask{bits & 0x8080808080808080ULL};
    }

    [[nodiscard]] LATTIX_FORCE_INLINE BitMask match_h2(uint8_t h2) const noexcept {
        return to_mask(vceq_u8(ctrl, vdup_n_u8(h2)));
    }

    [[nodiscard]] LATTIX_FORCE_INLINE BitMask match_empty() const noexcept {
        return to_mask(vceq_u8(ctrl, vdup_n_u8(kCtrlEmpty)));
    }

    [[nodiscard]] LATTIX_FORCE_INLINE BitMask match_empty_or_deleted() const noexcept {
        uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(ctrl), 0);
        return BitMask{bits & 0x8080808080808080ULL};
    }

    [[nodiscard]] LATTIX_FORCE_INLINE BitMask match_full() const noexcept {
        uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(ctrl), 0);
        return BitMask{(~bits) & 0x8080808080808080ULL};
    }

    [[nodiscard]] LATTIX_FORCE_INLINE bool has_empty() const noexcept {
        return vget_lane_u64(vreinterpret_u64_u8(vceq_u8(ctrl, vdup_n_u8(kCtrlEmpty))), 0) != 0;
    }

    [[nodiscard]] LATTIX_FORCE_INLINE bool has_empty_or_deleted() const noexcept {
        return (vget_lane_u64(vreinterpret_u64_u8(ctrl), 0) & 0x8080808080808080ULL) != 0;
    }
#elif defined(LATTIX_FLATHASH_SSE2)
    __m128i ctrl;

    explicit CtrlGroup(const uint8_t* ptr) noexcept
        : ctrl(_mm_loadu_si128(reinterpret_cast<const __m128i*>(ptr))) {}

    struct BitMask {
        uint32_t mask;

        [[nodiscard]] explicit operator bool() const noexcept { return mask != 0; }
        [[nodiscard]] size_t lowest_set() const noexcept {
            return static_cast<size_t>(std::countr_zero(mask));
        }
        void clear_lowest() noexcept { mask &= (mask - 1); }
    };

    [[nodiscard]] BitMask match_h2(uint8_t h2) const noexcept {
        auto m = _mm_cmpeq_epi8(ctrl, _mm_set1_epi8(static_cast<char>(h2)));
        return BitMask{static_cast<uint32_t>(_mm_movemask_epi8(m))};
    }

    [[nodiscard]] BitMask match_empty() const noexcept {
        auto m = _mm_cmpeq_epi8(ctrl, _mm_set1_epi8(static_cast<char>(kCtrlEmpty)));
        return BitMask{static_cast<uint32_t>(_mm_movemask_epi8(m))};
    }

    [[nodiscard]] BitMask match_empty_or_deleted() const noexcept {
        return BitMask{static_cast<uint32_t>(_mm_movemask_epi8(ctrl))};
    }

    [[nodiscard]] BitMask match_full() const noexcept {
        return BitMask{static_cast<uint32_t>(~_mm_movemask_epi8(ctrl)) & 0xFFFFu};
    }

    [[nodiscard]] bool has_empty() const noexcept { return static_cast<bool>(match_empty()); }
    [[nodiscard]] bool has_empty_or_deleted() const noexcept {
        return static_cast<bool>(match_empty_or_deleted());
    }
#else
    const uint8_t* ctrl;

    explicit CtrlGroup(const uint8_t* ptr) noexcept : ctrl(ptr) {}

    struct BitMask {
        uint32_t mask;

        [[nodiscard]] explicit operator bool() const noexcept { return mask != 0; }
        [[nodiscard]] size_t lowest_set() const noexcept {
            return static_cast<size_t>(std::countr_zero(mask));
        }
        void clear_lowest() noexcept { mask &= (mask - 1); }
    };

    [[nodiscard]] BitMask match_h2(uint8_t h2) const noexcept {
        uint32_t m = 0;
        for (size_t i = 0; i < kGroupWidth; ++i) {
            if (ctrl[i] == h2) m |= (1u << i);
        }
        return BitMask{m};
    }

    [[nodiscard]] BitMask match_empty() const noexcept {
        uint32_t m = 0;
        for (size_t i = 0; i < kGroupWidth; ++i) {
            if (ctrl[i] == kCtrlEmpty) m |= (1u << i);
        }
        return BitMask{m};
    }

    [[nodiscard]] BitMask match_empty_or_deleted() const noexcept {
        uint32_t m = 0;
        for (size_t i = 0; i < kGroupWidth; ++i) {
            if ((ctrl[i] & 0x80u) != 0) m |= (1u << i);
        }
        return BitMask{m};
    }

    [[nodiscard]] BitMask match_full() const noexcept {
        uint32_t m = 0;
        for (size_t i = 0; i < kGroupWidth; ++i) {
            if ((ctrl[i] & 0x80u) == 0) m |= (1u << i);
        }
        return BitMask{m};
    }

    [[nodiscard]] bool has_empty() const noexcept { return static_cast<bool>(match_empty()); }
    [[nodiscard]] bool has_empty_or_deleted() const noexcept {
        return static_cast<bool>(match_empty_or_deleted());
    }
#endif
};

[[nodiscard]] inline constexpr bool is_ctrl_full(uint8_t tag) noexcept {
    return (tag & 0x80u) == 0;
}

[[nodiscard]] inline size_t skip_empty_ctrl(const uint8_t* ctrl, size_t idx, size_t cap) noexcept {
    while (idx < cap) {
        if (is_ctrl_full(ctrl[idx])) return idx;
        if (idx + kGroupWidth <= cap) {
            CtrlGroup grp(ctrl + idx);
            auto full = grp.match_full();
            if (full) {
                return idx + full.lowest_set();
            }
            idx += kGroupWidth;
        } else {
            ++idx;
        }
    }
    return cap;
}

} // namespace detail

// ============================================================================
// FlatHashMap<K, V, Hasher, KeyEq>
// Open-addressing SwissTable-style map with single-allocation (ctrl + slots),
// mirrored trailing group, tombstone-free fast path, and O(cap) slot-preserving
// copy without rehashing.
// ============================================================================
template <typename K, typename V, typename Hasher = TupleHash, typename KeyEq = TransparentEqual>
class FlatHashMap {
public:
    using key_type = K;
    using mapped_type = V;
    using value_type = std::pair<K, V>;
    using size_type = size_t;
    using hasher = Hasher;
    using key_equal = KeyEq;

private:
    using Slot = value_type;

    uint8_t* ctrl_ = nullptr;
    Slot* slots_ = nullptr;
    size_t cap_ = 0;
    size_t size_ = 0;
    size_t growth_left_ = 0;
    bool has_tombstones_ = false;
    [[no_unique_address]] Hasher hasher_{};
    [[no_unique_address]] KeyEq eq_{};

    LATTIX_FORCE_INLINE void set_ctrl(size_t idx, uint8_t tag) noexcept {
        ctrl_[idx] = tag;
        if (idx < detail::kGroupWidth) [[unlikely]] {
            ctrl_[cap_ + idx] = tag;
        }
    }

    void alloc_table(size_t new_cap) {
        assert(new_cap >= 16 && (new_cap & (new_cap - 1)) == 0);
        constexpr size_t kAlign = detail::table_alloc_align<Slot>();
        const size_t slots_off = detail::table_slots_offset<Slot>(new_cap);
        const size_t total_bytes = slots_off + new_cap * sizeof(Slot);
        uint8_t* raw = static_cast<uint8_t*>(::operator new(total_bytes, std::align_val_t{kAlign}));
        std::memset(raw, detail::kCtrlEmpty, new_cap + detail::kGroupWidth);
        ctrl_ = raw;
        slots_ = reinterpret_cast<Slot*>(raw + slots_off);
        cap_ = new_cap;
        size_ = 0;
        growth_left_ = detail::max_load_for_cap(new_cap);
        has_tombstones_ = false;
    }

    static void free_table_mem(uint8_t* raw_ctrl) noexcept {
        if (raw_ctrl) {
            constexpr size_t kAlign = detail::table_alloc_align<Slot>();
            ::operator delete(raw_ctrl, std::align_val_t{kAlign});
        }
    }

    void destroy_all() noexcept {
        if (!ctrl_) return;
        if constexpr (!std::is_trivially_destructible_v<Slot>) {
            for (size_t i = detail::skip_empty_ctrl(ctrl_, 0, cap_);
                 i < cap_;
                 i = detail::skip_empty_ctrl(ctrl_, i + 1, cap_)) {
                std::destroy_at(slots_ + i);
            }
        }
        free_table_mem(ctrl_);
        ctrl_ = nullptr;
        slots_ = nullptr;
        cap_ = 0;
        size_ = 0;
        growth_left_ = 0;
        has_tombstones_ = false;
    }

    [[nodiscard]] size_t find_empty_slot_no_tombstones(size_t hash) const noexcept {
        const size_t mask = cap_ - 1;
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto em = grp.match_empty_or_deleted();
            if (em) {
                return (pos + em.lowest_set()) & mask;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    void rehash_impl(size_t new_cap) {
        uint8_t* old_ctrl = ctrl_;
        Slot* old_slots = slots_;
        size_t old_cap = cap_;

        ctrl_ = nullptr;
        slots_ = nullptr;
        cap_ = 0;
        size_ = 0;
        growth_left_ = 0;
        has_tombstones_ = false;

        alloc_table(new_cap);

        if (old_ctrl) {
            for (size_t i = detail::skip_empty_ctrl(old_ctrl, 0, old_cap);
                 i < old_cap;
                 i = detail::skip_empty_ctrl(old_ctrl, i + 1, old_cap)) {
                const size_t h = hasher_(old_slots[i].first);
                const size_t idx = find_empty_slot_no_tombstones(h);
                set_ctrl(idx, detail::h2_tag(h));
                std::construct_at(slots_ + idx, std::move(old_slots[i]));
                ++size_;
                --growth_left_;
                if constexpr (!std::is_trivially_destructible_v<Slot>) {
                    std::destroy_at(old_slots + i);
                }
            }
            free_table_mem(old_ctrl);
        }
    }

    void prepare_insert() {
        if (cap_ == 0) {
            alloc_table(16);
        } else if (growth_left_ == 0) {
            size_t new_cap = (size_ * 2 < cap_) ? cap_ : (cap_ * 2);
            rehash_impl(new_cap);
        }
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_NOINLINE size_t find_slot_with_tombstones(
        const KeyLike& key, size_t hash) const noexcept {
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx].first, key)) {
                    return idx;
                }
                m.clear_lowest();
            }
            if (grp.has_empty()) {
                return cap_;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE size_t find_slot(const KeyLike& key, size_t hash) const noexcept {
        if (size_ == 0) [[unlikely]] return cap_;
        if (has_tombstones_) [[unlikely]] return find_slot_with_tombstones(key, hash);
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx].first, key)) {
                    return idx;
                }
                m.clear_lowest();
            }
            if (grp.has_empty_or_deleted()) [[likely]] {
                return cap_;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_NOINLINE std::pair<size_t, bool> find_or_prepare_insert_with_tombstones(
        const KeyLike& key, size_t hash) {
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        size_t first_deleted = cap_;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx].first, key)) {
                    return {idx, false};
                }
                m.clear_lowest();
            }
            if (first_deleted == cap_) {
                auto ed = grp.match_empty_or_deleted();
                if (ed) {
                    size_t cand = (pos + ed.lowest_set()) & mask;
                    if (ctrl_[cand] == detail::kCtrlDeleted) {
                        first_deleted = cand;
                    }
                }
            }
            auto em = grp.match_empty();
            if (em) {
                size_t target = (first_deleted != cap_)
                                    ? first_deleted
                                    : ((pos + em.lowest_set()) & mask);
                return {target, true};
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    template <typename KeyLike>
    [[nodiscard]] std::pair<size_t, bool> find_or_prepare_insert(const KeyLike& key, size_t hash) {
        prepare_insert();
        if (has_tombstones_) [[unlikely]] return find_or_prepare_insert_with_tombstones(key, hash);
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx].first, key)) {
                    return {idx, false};
                }
                m.clear_lowest();
            }
            auto em = grp.match_empty_or_deleted();
            if (em) [[likely]] {
                return {(pos + em.lowest_set()) & mask, true};
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

public:
    template <bool IsConst>
    class Iter {
    public:
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = std::pair<K, V>;
        using pointer = std::conditional_t<IsConst, const value_type*, value_type*>;
        using reference = std::conditional_t<IsConst, const value_type&, value_type&>;

        Iter() noexcept = default;
        Iter(const uint8_t* ctrl, Slot* slots, size_t idx, size_t cap) noexcept
            : ctrl_(ctrl), slots_(slots), idx_(idx), cap_(cap) {
            idx_ = detail::skip_empty_ctrl(ctrl_, idx_, cap_);
        }

        template <bool OtherConst, typename = std::enable_if_t<IsConst && !OtherConst>>
        Iter(const Iter<OtherConst>& other) noexcept
            : ctrl_(other.ctrl_), slots_(other.slots_), idx_(other.idx_), cap_(other.cap_) {}

        [[nodiscard]] reference operator*() const noexcept { return slots_[idx_]; }
        [[nodiscard]] pointer operator->() const noexcept { return slots_ + idx_; }

        Iter& operator++() noexcept {
            idx_ = detail::skip_empty_ctrl(ctrl_, idx_ + 1, cap_);
            return *this;
        }

        Iter operator++(int) noexcept {
            Iter tmp = *this;
            ++(*this);
            return tmp;
        }

        [[nodiscard]] bool operator==(const Iter& other) const noexcept {
            return idx_ == other.idx_ && slots_ == other.slots_;
        }

        [[nodiscard]] size_t slot_index() const noexcept { return idx_; }

    private:
        friend class FlatHashMap;
        template <bool> friend class Iter;

        const uint8_t* ctrl_ = nullptr;
        Slot* slots_ = nullptr;
        size_t idx_ = 0;
        size_t cap_ = 0;
    };

    using iterator = Iter<false>;
    using const_iterator = Iter<true>;

    FlatHashMap() = default;

    explicit FlatHashMap(size_t initial_reserve) {
        if (initial_reserve > 0) reserve(initial_reserve);
    }

    ~FlatHashMap() noexcept { destroy_all(); }

    FlatHashMap(const FlatHashMap& other)
        : hasher_(other.hasher_), eq_(other.eq_) {
        if (other.size_ == 0) return;
        alloc_table(other.cap_);
        std::memcpy(ctrl_, other.ctrl_, cap_ + detail::kGroupWidth);
        size_t constructed_end = 0;
        try {
            for (size_t i = detail::skip_empty_ctrl(ctrl_, 0, cap_);
                 i < cap_;
                 i = detail::skip_empty_ctrl(ctrl_, i + 1, cap_)) {
                std::construct_at(slots_ + i, other.slots_[i]);
                constructed_end = i + 1;
            }
        } catch (...) {
            if constexpr (!std::is_trivially_destructible_v<Slot>) {
                for (size_t j = detail::skip_empty_ctrl(ctrl_, 0, constructed_end);
                     j < constructed_end;
                     j = detail::skip_empty_ctrl(ctrl_, j + 1, constructed_end)) {
                    std::destroy_at(slots_ + j);
                }
            }
            free_table_mem(ctrl_);
            ctrl_ = nullptr;
            slots_ = nullptr;
            cap_ = 0;
            throw;
        }
        size_ = other.size_;
        growth_left_ = other.growth_left_;
        has_tombstones_ = other.has_tombstones_;
    }

    FlatHashMap& operator=(const FlatHashMap& other) {
        if (this != &other) {
            FlatHashMap tmp(other);
            swap(tmp);
        }
        return *this;
    }

    FlatHashMap(FlatHashMap&& other) noexcept
        : ctrl_(std::exchange(other.ctrl_, nullptr)),
          slots_(std::exchange(other.slots_, nullptr)),
          cap_(std::exchange(other.cap_, 0)),
          size_(std::exchange(other.size_, 0)),
          growth_left_(std::exchange(other.growth_left_, 0)),
          has_tombstones_(std::exchange(other.has_tombstones_, false)),
          hasher_(std::move(other.hasher_)),
          eq_(std::move(other.eq_)) {}

    FlatHashMap& operator=(FlatHashMap&& other) noexcept {
        if (this != &other) {
            destroy_all();
            ctrl_ = std::exchange(other.ctrl_, nullptr);
            slots_ = std::exchange(other.slots_, nullptr);
            cap_ = std::exchange(other.cap_, 0);
            size_ = std::exchange(other.size_, 0);
            growth_left_ = std::exchange(other.growth_left_, 0);
            has_tombstones_ = std::exchange(other.has_tombstones_, false);
            hasher_ = std::move(other.hasher_);
            eq_ = std::move(other.eq_);
        }
        return *this;
    }

    void swap(FlatHashMap& other) noexcept {
        std::swap(ctrl_, other.ctrl_);
        std::swap(slots_, other.slots_);
        std::swap(cap_, other.cap_);
        std::swap(size_, other.size_);
        std::swap(growth_left_, other.growth_left_);
        std::swap(has_tombstones_, other.has_tombstones_);
        std::swap(hasher_, other.hasher_);
        std::swap(eq_, other.eq_);
    }

    [[nodiscard]] size_t size() const noexcept { return size_; }
    [[nodiscard]] bool empty() const noexcept { return size_ == 0; }
    [[nodiscard]] size_t capacity() const noexcept { return cap_; }

    template <typename KeyLike>
    [[nodiscard]] size_t hash_key(const KeyLike& key) const noexcept {
        return hasher_(key);
    }

    void reserve(size_t count) {
        if (count == 0) return;
        size_t min_cap = detail::next_pow2_min16((count * 8 + 6) / 7);
        if (min_cap > cap_) {
            rehash_impl(min_cap);
        }
    }

    void clear() noexcept {
        if (!ctrl_) return;
        if constexpr (!std::is_trivially_destructible_v<Slot>) {
            for (size_t i = detail::skip_empty_ctrl(ctrl_, 0, cap_);
                 i < cap_;
                 i = detail::skip_empty_ctrl(ctrl_, i + 1, cap_)) {
                std::destroy_at(slots_ + i);
            }
        }
        std::memset(ctrl_, detail::kCtrlEmpty, cap_ + detail::kGroupWidth);
        size_ = 0;
        growth_left_ = detail::max_load_for_cap(cap_);
        has_tombstones_ = false;
    }

    template <typename KeyLike>
    [[nodiscard]] iterator find_with_hash(const KeyLike& key, size_t hash) noexcept {
        size_t idx = find_slot(key, hash);
        return iterator(ctrl_, slots_, idx, cap_);
    }

    template <typename KeyLike>
    [[nodiscard]] const_iterator find_with_hash(const KeyLike& key, size_t hash) const noexcept {
        size_t idx = find_slot(key, hash);
        return const_iterator(ctrl_, slots_, idx, cap_);
    }

    template <typename KeyLike>
    [[nodiscard]] iterator find(const KeyLike& key) noexcept {
        return find_with_hash(key, hasher_(key));
    }

    template <typename KeyLike>
    [[nodiscard]] const_iterator find(const KeyLike& key) const noexcept {
        return find_with_hash(key, hasher_(key));
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE bool contains_with_hash(const KeyLike& key, size_t hash) const noexcept {
        return find_slot(key, hash) != cap_;
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE bool contains(const KeyLike& key) const noexcept {
        return find_slot(key, hasher_(key)) != cap_;
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE V* get_ptr_with_hash(const KeyLike& key, size_t hash) noexcept {
        size_t idx = find_slot(key, hash);
        return idx == cap_ ? nullptr : std::addressof(slots_[idx].second);
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE const V* get_ptr_with_hash(const KeyLike& key, size_t hash) const noexcept {
        size_t idx = find_slot(key, hash);
        return idx == cap_ ? nullptr : std::addressof(slots_[idx].second);
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE V* get_ptr(const KeyLike& key) noexcept {
        return get_ptr_with_hash(key, hasher_(key));
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE const V* get_ptr(const KeyLike& key) const noexcept {
        return get_ptr_with_hash(key, hasher_(key));
    }

    template <typename KeyArg, typename... VArgs>
    std::pair<iterator, bool> try_emplace_with_hash(size_t h, KeyArg&& key, VArgs&&... args) {
        auto [idx, is_new] = find_or_prepare_insert(key, h);
        if (is_new) {
            bool was_empty = (ctrl_[idx] == detail::kCtrlEmpty);
            std::construct_at(
                slots_ + idx,
                std::piecewise_construct,
                std::forward_as_tuple(std::forward<KeyArg>(key)),
                std::forward_as_tuple(std::forward<VArgs>(args)...));
            set_ctrl(idx, detail::h2_tag(h));
            ++size_;
            if (was_empty) --growth_left_;
        }
        return {iterator(ctrl_, slots_, idx, cap_), is_new};
    }

    template <typename KeyArg, typename... VArgs>
    std::pair<iterator, bool> try_emplace(KeyArg&& key, VArgs&&... args) {
        const size_t h = hasher_(key);
        return try_emplace_with_hash(h, std::forward<KeyArg>(key), std::forward<VArgs>(args)...);
    }

    template <typename KeyArg, typename ValArg>
    std::pair<iterator, bool> insert_or_assign(KeyArg&& key, ValArg&& val) {
        auto [it, inserted] = try_emplace(std::forward<KeyArg>(key), std::forward<ValArg>(val));
        if (!inserted) {
            it->second = std::forward<ValArg>(val);
        }
        return {it, inserted};
    }

    std::pair<iterator, bool> insert(const value_type& kv) {
        return try_emplace(kv.first, kv.second);
    }

    std::pair<iterator, bool> insert(value_type&& kv) {
        return try_emplace(std::move(kv.first), std::move(kv.second));
    }

    template <typename KeyArg, typename ValArg>
    std::pair<iterator, bool> emplace(KeyArg&& k, ValArg&& v) {
        return try_emplace(std::forward<KeyArg>(k), std::forward<ValArg>(v));
    }

    V& operator[](const K& key) {
        return try_emplace(key).first->second;
    }

    V& operator[](K&& key) {
        return try_emplace(std::move(key)).first->second;
    }

    iterator erase(const_iterator pos) noexcept {
        size_t idx = pos.idx_;
        assert(idx < cap_ && detail::is_ctrl_full(ctrl_[idx]));
        std::destroy_at(slots_ + idx);
        set_ctrl(idx, detail::kCtrlDeleted);
        has_tombstones_ = true;
        --size_;
        return iterator(ctrl_, slots_, idx + 1, cap_);
    }

    template <typename KeyLike>
    size_t erase(const KeyLike& key) noexcept {
        size_t idx = find_slot(key, hasher_(key));
        if (idx == cap_) return 0;
        std::destroy_at(slots_ + idx);
        set_ctrl(idx, detail::kCtrlDeleted);
        has_tombstones_ = true;
        --size_;
        return 1;
    }

    [[nodiscard]] iterator begin() noexcept { return iterator(ctrl_, slots_, 0, cap_); }
    [[nodiscard]] iterator end() noexcept { return iterator(ctrl_, slots_, cap_, cap_); }
    [[nodiscard]] const_iterator begin() const noexcept { return const_iterator(ctrl_, slots_, 0, cap_); }
    [[nodiscard]] const_iterator end() const noexcept { return const_iterator(ctrl_, slots_, cap_, cap_); }
    [[nodiscard]] const_iterator cbegin() const noexcept { return begin(); }
    [[nodiscard]] const_iterator cend() const noexcept { return end(); }
};

// ============================================================================
// FlatHashSet<K, Hasher, KeyEq>
// Open-addressing SwissTable-style set storing keys directly with single
// allocation (ctrl + slots), tombstone-free fast path, and O(cap) copy.
// ============================================================================
template <typename K, typename Hasher = TupleHash, typename KeyEq = TransparentEqual>
class FlatHashSet {
public:
    using key_type = K;
    using value_type = K;
    using size_type = size_t;
    using hasher = Hasher;
    using key_equal = KeyEq;

private:
    uint8_t* ctrl_ = nullptr;
    K* slots_ = nullptr;
    size_t cap_ = 0;
    size_t size_ = 0;
    size_t growth_left_ = 0;
    bool has_tombstones_ = false;
    [[no_unique_address]] Hasher hasher_{};
    [[no_unique_address]] KeyEq eq_{};

    LATTIX_FORCE_INLINE void set_ctrl(size_t idx, uint8_t tag) noexcept {
        ctrl_[idx] = tag;
        if (idx < detail::kGroupWidth) [[unlikely]] {
            ctrl_[cap_ + idx] = tag;
        }
    }

    void alloc_table(size_t new_cap) {
        assert(new_cap >= 16 && (new_cap & (new_cap - 1)) == 0);
        constexpr size_t kAlign = detail::table_alloc_align<K>();
        const size_t slots_off = detail::table_slots_offset<K>(new_cap);
        const size_t total_bytes = slots_off + new_cap * sizeof(K);
        uint8_t* raw = static_cast<uint8_t*>(::operator new(total_bytes, std::align_val_t{kAlign}));
        std::memset(raw, detail::kCtrlEmpty, new_cap + detail::kGroupWidth);
        ctrl_ = raw;
        slots_ = reinterpret_cast<K*>(raw + slots_off);
        cap_ = new_cap;
        size_ = 0;
        growth_left_ = detail::max_load_for_cap(new_cap);
        has_tombstones_ = false;
    }

    static void free_table_mem(uint8_t* raw_ctrl) noexcept {
        if (raw_ctrl) {
            constexpr size_t kAlign = detail::table_alloc_align<K>();
            ::operator delete(raw_ctrl, std::align_val_t{kAlign});
        }
    }

    void destroy_all() noexcept {
        if (!ctrl_) return;
        if constexpr (!std::is_trivially_destructible_v<K>) {
            for (size_t i = detail::skip_empty_ctrl(ctrl_, 0, cap_);
                 i < cap_;
                 i = detail::skip_empty_ctrl(ctrl_, i + 1, cap_)) {
                std::destroy_at(slots_ + i);
            }
        }
        free_table_mem(ctrl_);
        ctrl_ = nullptr;
        slots_ = nullptr;
        cap_ = 0;
        size_ = 0;
        growth_left_ = 0;
        has_tombstones_ = false;
    }

    [[nodiscard]] size_t find_empty_slot_no_tombstones(size_t hash) const noexcept {
        const size_t mask = cap_ - 1;
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto em = grp.match_empty_or_deleted();
            if (em) {
                return (pos + em.lowest_set()) & mask;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    void rehash_impl(size_t new_cap) {
        uint8_t* old_ctrl = ctrl_;
        K* old_slots = slots_;
        size_t old_cap = cap_;

        ctrl_ = nullptr;
        slots_ = nullptr;
        cap_ = 0;
        size_ = 0;
        growth_left_ = 0;
        has_tombstones_ = false;

        alloc_table(new_cap);

        if (old_ctrl) {
            for (size_t i = detail::skip_empty_ctrl(old_ctrl, 0, old_cap);
                 i < old_cap;
                 i = detail::skip_empty_ctrl(old_ctrl, i + 1, old_cap)) {
                const size_t h = hasher_(old_slots[i]);
                const size_t idx = find_empty_slot_no_tombstones(h);
                set_ctrl(idx, detail::h2_tag(h));
                std::construct_at(slots_ + idx, std::move(old_slots[i]));
                ++size_;
                --growth_left_;
                if constexpr (!std::is_trivially_destructible_v<K>) {
                    std::destroy_at(old_slots + i);
                }
            }
            free_table_mem(old_ctrl);
        }
    }

    void prepare_insert() {
        if (cap_ == 0) {
            alloc_table(16);
        } else if (growth_left_ == 0) {
            size_t new_cap = (size_ * 2 < cap_) ? cap_ : (cap_ * 2);
            rehash_impl(new_cap);
        }
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_NOINLINE size_t find_slot_with_tombstones(
        const KeyLike& key, size_t hash) const noexcept {
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx], key)) {
                    return idx;
                }
                m.clear_lowest();
            }
            if (grp.has_empty()) {
                return cap_;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE size_t find_slot(const KeyLike& key, size_t hash) const noexcept {
        if (size_ == 0) [[unlikely]] return cap_;
        if (has_tombstones_) [[unlikely]] return find_slot_with_tombstones(key, hash);
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx], key)) {
                    return idx;
                }
                m.clear_lowest();
            }
            if (grp.has_empty_or_deleted()) [[likely]] {
                return cap_;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_NOINLINE std::pair<size_t, bool> find_or_prepare_insert_with_tombstones(
        const KeyLike& key, size_t hash) {
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        size_t first_deleted = cap_;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx], key)) {
                    return {idx, false};
                }
                m.clear_lowest();
            }
            if (first_deleted == cap_) {
                auto ed = grp.match_empty_or_deleted();
                if (ed) {
                    size_t cand = (pos + ed.lowest_set()) & mask;
                    if (ctrl_[cand] == detail::kCtrlDeleted) {
                        first_deleted = cand;
                    }
                }
            }
            auto em = grp.match_empty();
            if (em) {
                size_t target = (first_deleted != cap_)
                                    ? first_deleted
                                    : ((pos + em.lowest_set()) & mask);
                return {target, true};
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    template <typename KeyLike>
    [[nodiscard]] std::pair<size_t, bool> find_or_prepare_insert(const KeyLike& key, size_t hash) {
        prepare_insert();
        if (has_tombstones_) [[unlikely]] return find_or_prepare_insert_with_tombstones(key, hash);
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(hash);
        size_t pos = detail::h1_index(hash) & mask;
        size_t step = 0;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx], key)) {
                    return {idx, false};
                }
                m.clear_lowest();
            }
            auto em = grp.match_empty_or_deleted();
            if (em) [[likely]] {
                return {(pos + em.lowest_set()) & mask, true};
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

public:
    class const_iterator {
    public:
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = K;
        using pointer = const K*;
        using reference = const K&;

        const_iterator() noexcept = default;
        const_iterator(const uint8_t* ctrl, const K* slots, size_t idx, size_t cap) noexcept
            : ctrl_(ctrl), slots_(slots), idx_(idx), cap_(cap) {
            idx_ = detail::skip_empty_ctrl(ctrl_, idx_, cap_);
        }

        [[nodiscard]] reference operator*() const noexcept { return slots_[idx_]; }
        [[nodiscard]] pointer operator->() const noexcept { return slots_ + idx_; }

        const_iterator& operator++() noexcept {
            idx_ = detail::skip_empty_ctrl(ctrl_, idx_ + 1, cap_);
            return *this;
        }

        const_iterator operator++(int) noexcept {
            const_iterator tmp = *this;
            ++(*this);
            return tmp;
        }

        [[nodiscard]] bool operator==(const const_iterator& other) const noexcept {
            return idx_ == other.idx_ && slots_ == other.slots_;
        }

    private:
        friend class FlatHashSet;

        const uint8_t* ctrl_ = nullptr;
        const K* slots_ = nullptr;
        size_t idx_ = 0;
        size_t cap_ = 0;
    };

    using iterator = const_iterator;

    FlatHashSet() = default;

    explicit FlatHashSet(size_t initial_reserve) {
        if (initial_reserve > 0) reserve(initial_reserve);
    }

    ~FlatHashSet() noexcept { destroy_all(); }

    FlatHashSet(const FlatHashSet& other)
        : hasher_(other.hasher_), eq_(other.eq_) {
        if (other.size_ == 0) return;
        alloc_table(other.cap_);
        std::memcpy(ctrl_, other.ctrl_, cap_ + detail::kGroupWidth);
        size_t constructed_end = 0;
        try {
            for (size_t i = detail::skip_empty_ctrl(ctrl_, 0, cap_);
                 i < cap_;
                 i = detail::skip_empty_ctrl(ctrl_, i + 1, cap_)) {
                std::construct_at(slots_ + i, other.slots_[i]);
                constructed_end = i + 1;
            }
        } catch (...) {
            if constexpr (!std::is_trivially_destructible_v<K>) {
                for (size_t j = detail::skip_empty_ctrl(ctrl_, 0, constructed_end);
                     j < constructed_end;
                     j = detail::skip_empty_ctrl(ctrl_, j + 1, constructed_end)) {
                    std::destroy_at(slots_ + j);
                }
            }
            free_table_mem(ctrl_);
            ctrl_ = nullptr;
            slots_ = nullptr;
            cap_ = 0;
            throw;
        }
        size_ = other.size_;
        growth_left_ = other.growth_left_;
        has_tombstones_ = other.has_tombstones_;
    }

    FlatHashSet& operator=(const FlatHashSet& other) {
        if (this != &other) {
            FlatHashSet tmp(other);
            swap(tmp);
        }
        return *this;
    }

    FlatHashSet(FlatHashSet&& other) noexcept
        : ctrl_(std::exchange(other.ctrl_, nullptr)),
          slots_(std::exchange(other.slots_, nullptr)),
          cap_(std::exchange(other.cap_, 0)),
          size_(std::exchange(other.size_, 0)),
          growth_left_(std::exchange(other.growth_left_, 0)),
          has_tombstones_(std::exchange(other.has_tombstones_, false)),
          hasher_(std::move(other.hasher_)),
          eq_(std::move(other.eq_)) {}

    FlatHashSet& operator=(FlatHashSet&& other) noexcept {
        if (this != &other) {
            destroy_all();
            ctrl_ = std::exchange(other.ctrl_, nullptr);
            slots_ = std::exchange(other.slots_, nullptr);
            cap_ = std::exchange(other.cap_, 0);
            size_ = std::exchange(other.size_, 0);
            growth_left_ = std::exchange(other.growth_left_, 0);
            has_tombstones_ = std::exchange(other.has_tombstones_, false);
            hasher_ = std::move(other.hasher_);
            eq_ = std::move(other.eq_);
        }
        return *this;
    }

    void swap(FlatHashSet& other) noexcept {
        std::swap(ctrl_, other.ctrl_);
        std::swap(slots_, other.slots_);
        std::swap(cap_, other.cap_);
        std::swap(size_, other.size_);
        std::swap(growth_left_, other.growth_left_);
        std::swap(has_tombstones_, other.has_tombstones_);
        std::swap(hasher_, other.hasher_);
        std::swap(eq_, other.eq_);
    }

    [[nodiscard]] size_t size() const noexcept { return size_; }
    [[nodiscard]] bool empty() const noexcept { return size_ == 0; }
    [[nodiscard]] size_t capacity() const noexcept { return cap_; }

    template <typename KeyLike>
    [[nodiscard]] size_t hash_key(const KeyLike& key) const noexcept {
        return hasher_(key);
    }

    void reserve(size_t count) {
        if (count == 0) return;
        size_t min_cap = detail::next_pow2_min16((count * 8 + 6) / 7);
        if (min_cap > cap_) {
            rehash_impl(min_cap);
        }
    }

    void clear() noexcept {
        if (!ctrl_) return;
        if constexpr (!std::is_trivially_destructible_v<K>) {
            for (size_t i = detail::skip_empty_ctrl(ctrl_, 0, cap_);
                 i < cap_;
                 i = detail::skip_empty_ctrl(ctrl_, i + 1, cap_)) {
                std::destroy_at(slots_ + i);
            }
        }
        std::memset(ctrl_, detail::kCtrlEmpty, cap_ + detail::kGroupWidth);
        size_ = 0;
        growth_left_ = detail::max_load_for_cap(cap_);
        has_tombstones_ = false;
    }

    template <typename KeyLike>
    [[nodiscard]] const_iterator find_with_hash(const KeyLike& key, size_t hash) const noexcept {
        size_t idx = find_slot(key, hash);
        return const_iterator(ctrl_, slots_, idx, cap_);
    }

    template <typename KeyLike>
    [[nodiscard]] const_iterator find(const KeyLike& key) const noexcept {
        return find_with_hash(key, hasher_(key));
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_NOINLINE bool contains_cold(KeyLike key) const noexcept {
        return find_slot(key, hasher_(key)) != cap_;
    }

    // Lightweight value-captured read handle for immutable/read-only hot probe loops
    // (allows the compiler to pin ctrl/slots/mask in registers across side-effecting head inserts).
    struct FastProbe {
        const uint8_t* ctrl = nullptr;
        const K* slots = nullptr;
        size_t mask = 0;
        const FlatHashSet* owner = nullptr;
        bool has_tombstones = false;

        template <typename KeyLike>
        [[nodiscard]] static LATTIX_NOINLINE bool contains_overflow_val(
            const uint8_t* c, const K* s, size_t msk, KeyLike key, uint8_t h2, size_t pos) noexcept {
            size_t step = detail::kGroupWidth;
            pos = (pos + step) & msk;
            while (true) {
                detail::CtrlGroup grp(c + pos);
                auto m = grp.match_h2(h2);
                while (m) {
                    const size_t idx = (pos + m.lowest_set()) & msk;
                    if (KeyEq{}(s[idx], key)) return true;
                    m.clear_lowest();
                }
                if (grp.has_empty_or_deleted()) return false;
                step += detail::kGroupWidth;
                pos = (pos + step) & msk;
            }
        }

        template <typename KeyLike>
        [[nodiscard]] static LATTIX_NOINLINE bool contains_overflow_ref(
            const uint8_t* c, const K* s, size_t msk, const KeyLike& key, uint8_t h2, size_t pos) noexcept {
            size_t step = detail::kGroupWidth;
            pos = (pos + step) & msk;
            while (true) {
                detail::CtrlGroup grp(c + pos);
                auto m = grp.match_h2(h2);
                while (m) {
                    const size_t idx = (pos + m.lowest_set()) & msk;
                    if (KeyEq{}(s[idx], key)) return true;
                    m.clear_lowest();
                }
                if (grp.has_empty_or_deleted()) return false;
                step += detail::kGroupWidth;
                pos = (pos + step) & msk;
            }
        }

        template <typename KeyLike>
        [[nodiscard]] LATTIX_FORCE_INLINE bool contains(const KeyLike& key) const noexcept {
            if (!ctrl) [[unlikely]] return false;
            constexpr bool kPassByVal =
                sizeof(KeyLike) <= 16 && std::is_trivially_destructible_v<KeyLike> &&
                std::is_nothrow_copy_constructible_v<KeyLike>;
            if (has_tombstones) [[unlikely]] {
                if constexpr (kPassByVal) {
                    return owner->contains_cold(key);
                } else {
                    return owner->contains_cold_ref(key);
                }
            }
            const size_t h = Hasher{}(key);
            const uint8_t h2 = detail::h2_tag(h);
            const size_t pos = detail::h1_index(h) & mask;
            const detail::CtrlGroup grp(ctrl + pos);
            auto m = grp.match_h2(h2);
            if (m) [[unlikely]] {
                do {
                    const size_t idx = (pos + m.lowest_set()) & mask;
                    if (KeyEq{}(slots[idx], key)) return true;
                    m.clear_lowest();
                } while (m);
            }
            if (grp.has_empty_or_deleted()) [[likely]] return false;
            if constexpr (kPassByVal) {
                return contains_overflow_val(ctrl, slots, mask, key, h2, pos);
            } else {
                return contains_overflow_ref(ctrl, slots, mask, key, h2, pos);
            }
        }
    };

    template <typename KeyLike>
    [[nodiscard]] LATTIX_NOINLINE bool contains_cold_ref(const KeyLike& key) const noexcept {
        return find_slot(key, hasher_(key)) != cap_;
    }

    [[nodiscard]] FastProbe make_fast_probe() const noexcept {
        if (size_ == 0 || cap_ == 0) return FastProbe{};
        return FastProbe{ctrl_, slots_, cap_ - 1, this, has_tombstones_};
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE bool contains_with_hash(const KeyLike& key, size_t hash) const noexcept {
        return find_slot(key, hash) != cap_;
    }

    template <typename KeyLike>
    [[nodiscard]] LATTIX_FORCE_INLINE bool contains(const KeyLike& key) const noexcept {
        return find_slot(key, hasher_(key)) != cap_;
    }

    std::pair<iterator, bool> insert_with_hash(const K& key, size_t h) {
        auto [idx, is_new] = find_or_prepare_insert(key, h);
        if (is_new) {
            bool was_empty = (ctrl_[idx] == detail::kCtrlEmpty);
            std::construct_at(slots_ + idx, key);
            set_ctrl(idx, detail::h2_tag(h));
            ++size_;
            if (was_empty) --growth_left_;
        }
        return {iterator(ctrl_, slots_, idx, cap_), is_new};
    }

    std::pair<iterator, bool> insert_with_hash(K&& key, size_t h) {
        auto [idx, is_new] = find_or_prepare_insert(key, h);
        if (is_new) {
            bool was_empty = (ctrl_[idx] == detail::kCtrlEmpty);
            std::construct_at(slots_ + idx, std::move(key));
            set_ctrl(idx, detail::h2_tag(h));
            ++size_;
            if (was_empty) --growth_left_;
        }
        return {iterator(ctrl_, slots_, idx, cap_), is_new};
    }

    std::pair<iterator, bool> insert(const K& key) {
        return insert_with_hash(key, hasher_(key));
    }

    std::pair<iterator, bool> insert(K&& key) {
        const size_t h = hasher_(key);
        return insert_with_hash(std::move(key), h);
    }

    template <typename KeyArg>
    [[nodiscard]] LATTIX_NOINLINE bool insert_bool_slow(KeyArg&& key, size_t h) {
        auto [idx, is_new] = find_or_prepare_insert(key, h);
        if (!is_new) return false;
        const bool was_empty = (ctrl_[idx] == detail::kCtrlEmpty);
        std::construct_at(slots_ + idx, std::forward<KeyArg>(key));
        set_ctrl(idx, detail::h2_tag(h));
        ++size_;
        if (was_empty) --growth_left_;
        return true;
    }

    template <typename KeyArg>
    [[nodiscard]] LATTIX_NOINLINE bool insert_bool_overflow(
        KeyArg&& key, size_t h, uint8_t h2, size_t pos) {
        (void)h;
        const size_t mask = cap_ - 1;
        size_t step = detail::kGroupWidth;
        pos = (pos + step) & mask;
        while (true) {
            detail::CtrlGroup grp(ctrl_ + pos);
            auto m = grp.match_h2(h2);
            while (m) {
                const size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx], key)) {
                    return false;
                }
                m.clear_lowest();
            }
            auto em = grp.match_empty_or_deleted();
            if (em) [[likely]] {
                const size_t idx = (pos + em.lowest_set()) & mask;
                std::construct_at(slots_ + idx, std::forward<KeyArg>(key));
                set_ctrl(idx, h2);
                ++size_;
                --growth_left_;
                return true;
            }
            step += detail::kGroupWidth;
            pos = (pos + step) & mask;
        }
    }

    // Ultra-tight inline fast-path insert returning bool only (zero iterator construction,
    // zero stack spills on duplicate hits or group-0 fresh inserts; cold rehash/overflow
    // strictly out-of-line).
    template <typename KeyArg>
    [[nodiscard]] LATTIX_FORCE_INLINE bool insert_bool_with_hash(KeyArg&& key, size_t h) {
        if (growth_left_ == 0 || has_tombstones_) [[unlikely]] {
            return insert_bool_slow(std::forward<KeyArg>(key), h);
        }
        const size_t mask = cap_ - 1;
        const uint8_t h2 = detail::h2_tag(h);
        const size_t pos = detail::h1_index(h) & mask;
        const detail::CtrlGroup grp(ctrl_ + pos);
        auto m = grp.match_h2(h2);
        if (m) {
            do {
                const size_t idx = (pos + m.lowest_set()) & mask;
                if (eq_(slots_[idx], key)) [[likely]] {
                    return false;
                }
                m.clear_lowest();
            } while (m);
        }
        auto em = grp.match_empty_or_deleted();
        if (em) [[likely]] {
            const size_t idx = (pos + em.lowest_set()) & mask;
            std::construct_at(slots_ + idx, std::forward<KeyArg>(key));
            set_ctrl(idx, h2);
            ++size_;
            --growth_left_;
            return true;
        }
        return insert_bool_overflow(std::forward<KeyArg>(key), h, h2, pos);
    }

    template <typename KeyArg>
    [[nodiscard]] LATTIX_FORCE_INLINE bool insert_bool(KeyArg&& key) {
        const size_t h = hasher_(key);
        return insert_bool_with_hash(std::forward<KeyArg>(key), h);
    }

    // Aligned SIMD group-stride full scan (8x fewer ctrl loads than iterator++).
    template <typename Fn>
    LATTIX_FORCE_INLINE void for_each_fast(Fn&& fn) const {
        if (size_ == 0) return;
        const uint8_t* c = ctrl_;
        const K* s = slots_;
        const size_t cap = cap_;
        for (size_t base = 0; base < cap; base += detail::kGroupWidth) {
            detail::CtrlGroup grp(c + base);
            auto full = grp.match_full();
            while (full) {
                fn(s[base + full.lowest_set()]);
                full.clear_lowest();
            }
        }
    }

    // Early-exit aligned SIMD group-stride scan (stops immediately when `fn` returns true).
    template <typename Fn>
    LATTIX_FORCE_INLINE bool for_each_fast_until(Fn&& fn) const {
        if (size_ == 0) return false;
        const uint8_t* c = ctrl_;
        const K* s = slots_;
        const size_t cap = cap_;
        for (size_t base = 0; base < cap; base += detail::kGroupWidth) {
            detail::CtrlGroup grp(c + base);
            auto full = grp.match_full();
            while (full) {
                if (fn(s[base + full.lowest_set()])) return true;
                full.clear_lowest();
            }
        }
        return false;
    }

    // Zero-copy parallel group-stride full scan over all populated slots.
    template <typename Fn>
    void parallel_for_each(ThreadPool& pool, Fn&& fn, size_t min_par_size = 128) const {
        if (size_ == 0) return;
        if (size_ < min_par_size || pool.num_threads() <= 1) {
            const size_t wid = ThreadPool::is_parallel_context() ? ThreadPool::current_worker_id()
                                                                 : kSerialWorkerId;
            for_each_fast([&](const K& k) { fn(wid, k); });
            return;
        }
        const uint8_t* c = ctrl_;
        const K* s = slots_;
        const size_t num_groups = cap_ / detail::kGroupWidth;
        const size_t grain = std::max<size_t>(8, num_groups / (pool.num_threads() * 8));
        pool.parallel_for_chunks(
            0, num_groups,
            [&](size_t wid, size_t gb, size_t ge) {
                for (size_t g = gb; g < ge; ++g) {
                    const size_t base = g * detail::kGroupWidth;
                    detail::CtrlGroup grp(c + base);
                    auto full = grp.match_full();
                    while (full) {
                        fn(wid, s[base + full.lowest_set()]);
                        full.clear_lowest();
                    }
                }
            },
            grain);
    }

    // Fast insert when caller guarantees `key` is NOT already present in the set.
    template <typename KeyArg>
    void insert_unique_unchecked_with_hash(KeyArg&& key, size_t h) {
        prepare_insert();
        const size_t idx = find_empty_slot_no_tombstones(h);
        const bool was_empty = (ctrl_[idx] == detail::kCtrlEmpty);
        std::construct_at(slots_ + idx, std::forward<KeyArg>(key));
        set_ctrl(idx, detail::h2_tag(h));
        ++size_;
        if (was_empty) --growth_left_;
    }

    template <typename KeyArg>
    void insert_unique_unchecked(KeyArg&& key) {
        const size_t h = hasher_(key);
        insert_unique_unchecked_with_hash(std::forward<KeyArg>(key), h);
    }

    template <typename... Args>
    std::pair<iterator, bool> emplace(Args&&... args) {
        K tmp(std::forward<Args>(args)...);
        return insert(std::move(tmp));
    }

    template <typename KeyLike>
    size_t erase(const KeyLike& key) noexcept {
        size_t idx = find_slot(key, hasher_(key));
        if (idx == cap_) return 0;
        std::destroy_at(slots_ + idx);
        set_ctrl(idx, detail::kCtrlDeleted);
        has_tombstones_ = true;
        --size_;
        return 1;
    }

    [[nodiscard]] const_iterator begin() const noexcept { return const_iterator(ctrl_, slots_, 0, cap_); }
    [[nodiscard]] const_iterator end() const noexcept { return const_iterator(ctrl_, slots_, cap_, cap_); }
    [[nodiscard]] const_iterator cbegin() const noexcept { return begin(); }
    [[nodiscard]] const_iterator cend() const noexcept { return end(); }
};

// ============================================================================
// ChunkedMultiMap<K, V, Hasher, KeyEq, ChunkCap>
// FlatHashMap<K, BucketMeta> backed by EITHER a zero-indirection contiguous
// flat CSR buffer (when bulk-built from a tuple vector) OR contiguous slab
// chunks for incremental inserts — eliminating per-key heap allocations.
// ============================================================================
namespace detail {

template <typename V>
[[nodiscard]] consteval size_t default_chunk_cap() noexcept {
    constexpr size_t sz = sizeof(V) > 0 ? sizeof(V) : 1;
    constexpr size_t target = 32 / sz;
    if constexpr (target < 4) return 4;
    else if constexpr (target > 8) return 8;
    else return target;
}

template <typename V, size_t SmallCap>
[[nodiscard]] consteval size_t default_big_chunk_cap() noexcept {
    constexpr size_t sz = sizeof(V) > 0 ? sizeof(V) : 1;
    constexpr size_t target = 256 / sz;
    constexpr size_t clamped = (target < 16) ? 16 : ((target > 64) ? 64 : target);
    return clamped > SmallCap ? clamped : (SmallCap * 4);
}

} // namespace detail

template <
    typename K,
    typename V,
    typename Hasher = TupleHash,
    typename KeyEq = TransparentEqual,
    size_t ChunkCap = detail::default_chunk_cap<V>()>
class ChunkedMultiMap {
public:
    static constexpr uint32_t kNullChunk = UINT32_MAX;
    static constexpr uint32_t kBigChunkFlag = 0x80000000u;
    static constexpr size_t kSmallCap = ChunkCap;
    static constexpr size_t kBigCap = detail::default_big_chunk_cap<V, ChunkCap>();
    static constexpr size_t kChunksPerSlab = 256;

    using key_type = K;
    using value_type = V;

private:
    template <size_t Cap>
    struct TypedChunk {
        uint32_t next = kNullChunk;
        uint32_t count = 0;
        alignas(V) std::byte storage[Cap * sizeof(V)];

        [[nodiscard]] V* elems() noexcept {
            return std::launder(reinterpret_cast<V*>(storage));
        }
        [[nodiscard]] const V* elems() const noexcept {
            return std::launder(reinterpret_cast<const V*>(storage));
        }
    };

    using SmallChunk = TypedChunk<kSmallCap>;
    using BigChunk = TypedChunk<kBigCap>;

    struct ChunkSlice {
        const V* elems;
        uint32_t count;
        uint32_t next;
    };

    struct MutableChunkSlice {
        V* elems;
        uint32_t* count;
        uint32_t* next;
        uint32_t cap;
    };

    // Compact 20-byte, 4-byte-aligned BucketMeta (keeps FlatHashMap slots tiny for
    // multi-index workloads like po1, tak, and Doop field_pts).
    struct BucketMeta {
        uint32_t flat_off = 0;
        uint32_t flat_cnt = 0;
        uint32_t head = kNullChunk;
        uint32_t tail = kNullChunk;
        uint32_t total_count = 0;
    };

    // Two-tier slab arena: tiny keys start in compact SmallChunks (minimal RSS on
    // millions of 1..4-element keys) while growing buckets promote to cache-line-wide
    // BigChunks (4x fewer linked-list pointer chases on hot multi-value buckets).
    struct ChunkArena {
        std::vector<std::unique_ptr<SmallChunk[]>> small_slabs;
        std::vector<std::unique_ptr<BigChunk[]>> big_slabs;
        uint32_t small_alloc = 0;
        uint32_t big_alloc = 0;

        ChunkArena() = default;
        ~ChunkArena() noexcept { destroy_elements(); }

        ChunkArena(const ChunkArena&) = delete;
        ChunkArena& operator=(const ChunkArena&) = delete;

        ChunkArena(ChunkArena&& other) noexcept
            : small_slabs(std::move(other.small_slabs)),
              big_slabs(std::move(other.big_slabs)),
              small_alloc(std::exchange(other.small_alloc, 0)),
              big_alloc(std::exchange(other.big_alloc, 0)) {}

        ChunkArena& operator=(ChunkArena&& other) noexcept {
            if (this != &other) {
                destroy_elements();
                small_slabs = std::move(other.small_slabs);
                big_slabs = std::move(other.big_slabs);
                small_alloc = std::exchange(other.small_alloc, 0);
                big_alloc = std::exchange(other.big_alloc, 0);
            }
            return *this;
        }

        [[nodiscard]] bool empty() const noexcept { return small_alloc == 0 && big_alloc == 0; }

        void destroy_elements() noexcept {
            if constexpr (!std::is_trivially_destructible_v<V>) {
                for (uint32_t id = 0; id < small_alloc; ++id) {
                    SmallChunk& c = small_slabs[id / kChunksPerSlab][id % kChunksPerSlab];
                    V* ptr = c.elems();
                    for (uint32_t j = 0; j < c.count; ++j) {
                        std::destroy_at(ptr + j);
                    }
                    c.count = 0;
                }
                for (uint32_t id = 0; id < big_alloc; ++id) {
                    BigChunk& c = big_slabs[id / kChunksPerSlab][id % kChunksPerSlab];
                    V* ptr = c.elems();
                    for (uint32_t j = 0; j < c.count; ++j) {
                        std::destroy_at(ptr + j);
                    }
                    c.count = 0;
                }
            }
            small_alloc = 0;
            big_alloc = 0;
        }

        void clear() noexcept {
            destroy_elements();
            small_slabs.clear();
            big_slabs.clear();
        }

        void clear_keep_one_slab() noexcept {
            destroy_elements();
            if (small_slabs.size() > 1) small_slabs.resize(1);
            if (big_slabs.size() > 1) big_slabs.resize(1);
        }

        [[nodiscard]] uint32_t alloc_small() {
            const uint32_t id = small_alloc;
            const size_t slab_idx = id / kChunksPerSlab;
            if (slab_idx >= small_slabs.size()) {
                small_slabs.push_back(std::make_unique<SmallChunk[]>(kChunksPerSlab));
            }
            ++small_alloc;
            SmallChunk& c = small_slabs[slab_idx][id % kChunksPerSlab];
            c.next = kNullChunk;
            c.count = 0;
            return id;
        }

        [[nodiscard]] uint32_t alloc_big() {
            const uint32_t id = big_alloc;
            const size_t slab_idx = id / kChunksPerSlab;
            if (slab_idx >= big_slabs.size()) {
                big_slabs.push_back(std::make_unique<BigChunk[]>(kChunksPerSlab));
            }
            ++big_alloc;
            BigChunk& c = big_slabs[slab_idx][id % kChunksPerSlab];
            c.next = kNullChunk;
            c.count = 0;
            return id | kBigChunkFlag;
        }

        [[nodiscard]] LATTIX_FORCE_INLINE ChunkSlice get_slice(uint32_t cid) const noexcept {
            if ((cid & kBigChunkFlag) != 0) {
                const uint32_t id = cid & ~kBigChunkFlag;
                const BigChunk& c = big_slabs[id / kChunksPerSlab][id % kChunksPerSlab];
                return {c.elems(), c.count, c.next};
            }
            const SmallChunk& c = small_slabs[cid / kChunksPerSlab][cid % kChunksPerSlab];
            return {c.elems(), c.count, c.next};
        }

        [[nodiscard]] LATTIX_FORCE_INLINE MutableChunkSlice get_mut(uint32_t cid) noexcept {
            if ((cid & kBigChunkFlag) != 0) {
                const uint32_t id = cid & ~kBigChunkFlag;
                BigChunk& c = big_slabs[id / kChunksPerSlab][id % kChunksPerSlab];
                return {c.elems(), &c.count, &c.next, static_cast<uint32_t>(kBigCap)};
            }
            SmallChunk& c = small_slabs[cid / kChunksPerSlab][cid % kChunksPerSlab];
            return {c.elems(), &c.count, &c.next, static_cast<uint32_t>(kSmallCap)};
        }
    };

    FlatHashMap<K, BucketMeta, Hasher, KeyEq> map_;
    std::vector<V> flat_vals_;
    ChunkArena arena_;
    size_t total_values_ = 0;

public:
    class ValueIterator {
    public:
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = V;
        using pointer = const V*;
        using reference = const V&;

        ValueIterator() noexcept = default;
        ValueIterator(const V* flat_ptr, uint32_t flat_rem,
                      const ChunkArena* arena, uint32_t chunk_id) noexcept
            : flat_ptr_(flat_ptr),
              flat_rem_(flat_rem),
              arena_(arena),
              chunk_id_(chunk_id) {
            if (flat_rem_ == 0 && chunk_id_ != kNullChunk) {
                load_chunk();
            }
        }

        [[nodiscard]] reference operator*() const noexcept {
            if (flat_rem_ > 0) return *flat_ptr_;
            return cur_elems_[idx_];
        }
        [[nodiscard]] pointer operator->() const noexcept {
            if (flat_rem_ > 0) return flat_ptr_;
            return cur_elems_ + idx_;
        }

        ValueIterator& operator++() noexcept {
            if (flat_rem_ > 0) {
                ++flat_ptr_;
                --flat_rem_;
                if (flat_rem_ == 0 && chunk_id_ != kNullChunk) {
                    load_chunk();
                }
                return *this;
            }
            ++idx_;
            if (idx_ >= cur_cnt_) {
                chunk_id_ = cur_next_;
                idx_ = 0;
                if (chunk_id_ != kNullChunk) {
                    load_chunk();
                } else {
                    cur_elems_ = nullptr;
                    cur_cnt_ = 0;
                    cur_next_ = kNullChunk;
                }
            }
            return *this;
        }

        ValueIterator operator++(int) noexcept {
            ValueIterator tmp = *this;
            ++(*this);
            return tmp;
        }

        [[nodiscard]] bool operator==(const ValueIterator& other) const noexcept {
            if (flat_rem_ != other.flat_rem_) return false;
            if (flat_rem_ > 0) return flat_ptr_ == other.flat_ptr_;
            return chunk_id_ == other.chunk_id_ && idx_ == other.idx_;
        }

    private:
        void load_chunk() noexcept {
            const ChunkSlice sl = arena_->get_slice(chunk_id_);
            cur_elems_ = sl.elems;
            cur_cnt_ = sl.count;
            cur_next_ = sl.next;
        }

        const V* flat_ptr_ = nullptr;
        uint32_t flat_rem_ = 0;
        const ChunkArena* arena_ = nullptr;
        uint32_t chunk_id_ = kNullChunk;
        const V* cur_elems_ = nullptr;
        uint32_t cur_cnt_ = 0;
        uint32_t cur_next_ = kNullChunk;
        uint32_t idx_ = 0;
    };

    class ValueRange {
    public:
        using value_type = V;
        using iterator = ValueIterator;
        using const_iterator = ValueIterator;

        ValueRange() noexcept = default;
        ValueRange(const V* flat_ptr, uint32_t flat_cnt,
                   const ChunkArena* arena, uint32_t head, uint32_t count) noexcept
            : flat_ptr_(flat_ptr), flat_cnt_(flat_cnt), arena_(arena), head_(head), count_(count) {}

        [[nodiscard]] ValueIterator begin() const noexcept {
            return ValueIterator(flat_ptr_, flat_cnt_, arena_, head_);
        }
        [[nodiscard]] ValueIterator end() const noexcept {
            return ValueIterator(nullptr, 0, arena_, kNullChunk);
        }
        [[nodiscard]] size_t size() const noexcept { return count_; }
        [[nodiscard]] bool empty() const noexcept { return count_ == 0; }
        [[nodiscard]] explicit operator bool() const noexcept { return count_ != 0; }

    private:
        const V* flat_ptr_ = nullptr;
        uint32_t flat_cnt_ = 0;
        const ChunkArena* arena_ = nullptr;
        uint32_t head_ = kNullChunk;
        uint32_t count_ = 0;
    };

    class AllIterator {
    public:
        using MapIter = typename FlatHashMap<K, BucketMeta, Hasher, KeyEq>::const_iterator;
        using iterator_category = std::forward_iterator_tag;
        using difference_type = std::ptrdiff_t;
        using value_type = std::pair<const K&, ValueRange>;

        AllIterator() noexcept = default;
        AllIterator(const std::vector<V>* flat_vals, const ChunkArena* arena, MapIter it) noexcept
            : flat_vals_(flat_vals), arena_(arena), it_(it) {}

        [[nodiscard]] value_type operator*() const noexcept {
            const auto& [k, meta] = *it_;
            const V* fp = meta.flat_cnt > 0 ? (flat_vals_->data() + meta.flat_off) : nullptr;
            return {k, ValueRange(fp, meta.flat_cnt, arena_, meta.head, meta.total_count)};
        }

        AllIterator& operator++() noexcept {
            ++it_;
            return *this;
        }

        AllIterator operator++(int) noexcept {
            AllIterator tmp = *this;
            ++(*this);
            return tmp;
        }

        [[nodiscard]] bool operator==(const AllIterator& other) const noexcept {
            return it_ == other.it_;
        }

    private:
        const std::vector<V>* flat_vals_ = nullptr;
        const ChunkArena* arena_ = nullptr;
        MapIter it_{};
    };

    class AllRange {
    public:
        using iterator = AllIterator;
        using const_iterator = AllIterator;

        AllRange(const std::vector<V>* flat_vals,
                 const ChunkArena* arena,
                 const FlatHashMap<K, BucketMeta, Hasher, KeyEq>* map) noexcept
            : flat_vals_(flat_vals), arena_(arena), map_(map) {}

        [[nodiscard]] AllIterator begin() const noexcept {
            return AllIterator(flat_vals_, arena_, map_->begin());
        }
        [[nodiscard]] AllIterator end() const noexcept {
            return AllIterator(flat_vals_, arena_, map_->end());
        }
        [[nodiscard]] bool empty() const noexcept { return map_->empty(); }
        [[nodiscard]] size_t size() const noexcept { return map_->size(); }

    private:
        const std::vector<V>* flat_vals_;
        const ChunkArena* arena_;
        const FlatHashMap<K, BucketMeta, Hasher, KeyEq>* map_;
    };

    ChunkedMultiMap() = default;
    ~ChunkedMultiMap() = default;

    ChunkedMultiMap(const ChunkedMultiMap& other) {
        if (other.empty()) return;
        if (other.arena_.empty()) {
            map_ = other.map_;
            flat_vals_ = other.flat_vals_;
            total_values_ = other.total_values_;
            return;
        }
        map_.reserve(other.map_.size());
        for (const auto& [k, meta] : other.map_) {
            if (meta.flat_cnt > 0) {
                const V* fp = other.flat_vals_.data() + meta.flat_off;
                for (uint32_t j = 0; j < meta.flat_cnt; ++j) {
                    insert(k, fp[j]);
                }
            }
            uint32_t cid = meta.head;
            while (cid != kNullChunk) {
                const ChunkSlice sl = other.arena_.get_slice(cid);
                for (uint32_t j = 0; j < sl.count; ++j) {
                    insert(k, sl.elems[j]);
                }
                cid = sl.next;
            }
        }
    }

    ChunkedMultiMap& operator=(const ChunkedMultiMap& other) {
        if (this != &other) {
            ChunkedMultiMap tmp(other);
            swap(tmp);
        }
        return *this;
    }

    ChunkedMultiMap(ChunkedMultiMap&&) noexcept = default;
    ChunkedMultiMap& operator=(ChunkedMultiMap&&) noexcept = default;

    void swap(ChunkedMultiMap& other) noexcept {
        map_.swap(other.map_);
        flat_vals_.swap(other.flat_vals_);
        std::swap(arena_, other.arena_);
        std::swap(total_values_, other.total_values_);
    }

    [[nodiscard]] size_t key_count() const noexcept { return map_.size(); }
    [[nodiscard]] size_t size() const noexcept { return total_values_; }
    [[nodiscard]] bool empty() const noexcept { return total_values_ == 0; }

    void reserve_keys(size_t n) { map_.reserve(n); }

    void clear() noexcept {
        map_.clear();
        flat_vals_.clear();
        arena_.clear();
        total_values_ = 0;
    }

    void clear_keep_capacity() noexcept {
        if (map_.capacity() > 4096) {
            FlatHashMap<K, BucketMeta, Hasher, KeyEq>{}.swap(map_);
        } else {
            map_.clear();
        }
        if (flat_vals_.capacity() > 4096) {
            std::vector<V>{}.swap(flat_vals_);
        } else {
            flat_vals_.clear();
        }
        arena_.clear_keep_one_slab();
        total_values_ = 0;
    }

    // Two-pass CSR bulk builder: ONE hash lookup per element, ZERO chunk allocations,
    // and 100% contiguous flat value slices per key! Fast stack-allocated paths for
    // tiny waves (n == 1 and n <= 64) avoid all heap allocations on high-iteration loops.
    template <typename KeyFn, typename ValFn>
    void build_bulk(size_t n, KeyFn&& key_fn, ValFn&& val_fn) {
        clear_keep_capacity();
        if (n == 0) return;

        if constexpr (std::is_default_constructible_v<V>) {
            if (n == 1) {
                flat_vals_.resize(1);
                flat_vals_[0] = val_fn(0);
                auto [it, is_new] = map_.try_emplace(key_fn(0));
                (void)is_new;
                it->second = BucketMeta{0, 1, kNullChunk, kNullChunk, 1};
                total_values_ = 1;
                return;
            }
            if (n <= 64) {
                uint32_t elem_key_id[64];
                uint32_t counts[64];
                uint32_t offsets[64];
                uint32_t num_keys = 0;

                for (size_t i = 0; i < n; ++i) {
                    auto [it, is_new] = map_.try_emplace(key_fn(i));
                    BucketMeta& meta = it->second;
                    if (is_new) {
                        const uint32_t kid = num_keys++;
                        meta.flat_off = kid;
                        counts[kid] = 1;
                        elem_key_id[i] = kid;
                    } else {
                        const uint32_t kid = meta.flat_off;
                        ++counts[kid];
                        elem_key_id[i] = kid;
                    }
                }

                uint32_t running = 0;
                for (uint32_t k = 0; k < num_keys; ++k) {
                    offsets[k] = running;
                    running += counts[k];
                }

                for (auto& [k, meta] : map_) {
                    (void)k;
                    const uint32_t kid = meta.flat_off;
                    meta.flat_off = offsets[kid];
                    meta.flat_cnt = counts[kid];
                    meta.total_count = counts[kid];
                    meta.head = kNullChunk;
                    meta.tail = kNullChunk;
                }

                flat_vals_.resize(n);
                for (size_t i = 0; i < n; ++i) {
                    const uint32_t pos = offsets[elem_key_id[i]]++;
                    flat_vals_[pos] = val_fn(i);
                }
                total_values_ = n;
                return;
            }

            std::vector<uint32_t> elem_key_id;
            elem_key_id.resize(n);
            std::vector<uint32_t> counts;
            counts.reserve(std::min<size_t>(n, 1024));

            // Pass 1: assign dense key IDs and count per-key multiplicities (1 hash lookup/elem).
            for (size_t i = 0; i < n; ++i) {
                auto [it, is_new] = map_.try_emplace(key_fn(i));
                BucketMeta& meta = it->second;
                if (is_new) {
                    const uint32_t kid = static_cast<uint32_t>(counts.size());
                    meta.flat_off = kid;
                    counts.push_back(1);
                    elem_key_id[i] = kid;
                } else {
                    const uint32_t kid = meta.flat_off;
                    ++counts[kid];
                    elem_key_id[i] = kid;
                }
            }

            // Prefix sum to compute contiguous CSR offsets.
            const size_t num_keys = counts.size();
            std::vector<uint32_t> offsets(num_keys);
            uint32_t running = 0;
            for (size_t k = 0; k < num_keys; ++k) {
                offsets[k] = running;
                running += counts[k];
            }

            for (auto& [k, meta] : map_) {
                (void)k;
                const uint32_t kid = meta.flat_off;
                meta.flat_off = offsets[kid];
                meta.flat_cnt = counts[kid];
                meta.total_count = counts[kid];
                meta.head = kNullChunk;
                meta.tail = kNullChunk;
            }

            // Pass 2: scatter values into contiguous flat buffer (ZERO hash lookups!).
            flat_vals_.resize(n);
            for (size_t i = 0; i < n; ++i) {
                const uint32_t pos = offsets[elem_key_id[i]]++;
                flat_vals_[pos] = val_fn(i);
            }
            total_values_ = n;
        } else {
            for (size_t i = 0; i < n; ++i) {
                emplace(key_fn(i), val_fn(i));
            }
        }
    }

    // Bulk-appends `count` values from `src` into `meta` (contiguous memcpy chunks for trivial V).
    void append_slice_to_bucket(BucketMeta& meta, V* src, uint32_t count) {
        if (count == 0) return;
        if constexpr (std::is_trivially_copyable_v<V>) {
            uint32_t off = 0;
            while (off < count) {
                if (meta.tail == kNullChunk) {
                    const uint32_t cid = (count > kSmallCap) ? arena_.alloc_big() : arena_.alloc_small();
                    meta.head = cid;
                    meta.tail = cid;
                }
                MutableChunkSlice tail = arena_.get_mut(meta.tail);
                if (*tail.count == tail.cap) {
                    const uint32_t new_cid = arena_.alloc_big();
                    *tail.next = new_cid;
                    meta.tail = new_cid;
                    tail = arena_.get_mut(new_cid);
                }
                const uint32_t space = tail.cap - *tail.count;
                const uint32_t take = std::min(space, count - off);
                std::memcpy(tail.elems + *tail.count, src + off, take * sizeof(V));
                *tail.count += take;
                off += take;
            }
            meta.total_count += count;
            total_values_ += count;
        } else {
            for (uint32_t j = 0; j < count; ++j) {
                append_to_bucket(meta, std::move(src[j]));
            }
        }
    }

    template <typename... VArgs>
    void append_to_bucket(BucketMeta& meta, VArgs&&... args) {
        if (meta.tail == kNullChunk) {
            const uint32_t cid = arena_.alloc_small();
            meta.head = cid;
            meta.tail = cid;
        }
        MutableChunkSlice tail = arena_.get_mut(meta.tail);
        if (*tail.count == tail.cap) {
            const uint32_t new_cid = arena_.alloc_big();
            *tail.next = new_cid;
            meta.tail = new_cid;
            tail = arena_.get_mut(new_cid);
        }
        std::construct_at(tail.elems + *tail.count, std::forward<VArgs>(args)...);
        ++(*tail.count);
        ++meta.total_count;
        ++total_values_;
    }

    template <typename KeyArg, typename... VArgs>
    void emplace(KeyArg&& key, VArgs&&... args) {
        auto [it, is_new] = map_.try_emplace(std::forward<KeyArg>(key));
        (void)is_new;
        append_to_bucket(it->second, std::forward<VArgs>(args)...);
    }

    template <typename KeyArg, typename ValArg>
    void insert(KeyArg&& key, ValArg&& value) {
        emplace(std::forward<KeyArg>(key), std::forward<ValArg>(value));
    }

    template <typename KeyLike, typename Fn>
    LATTIX_FORCE_INLINE void for_each(const KeyLike& key, Fn&& fn) const {
        const BucketMeta* meta = map_.get_ptr(key);
        if (!meta) return;
        const V* ptr = flat_vals_.data() + meta->flat_off;
        uint32_t cnt = meta->flat_cnt;
        uint32_t cid = meta->head;
        while (true) {
            for (uint32_t i = 0; i < cnt; ++i) {
                fn(ptr[i]);
            }
            if (cid == kNullChunk) [[likely]] break;
            const ChunkSlice sl = arena_.get_slice(cid);
            ptr = sl.elems;
            cnt = sl.count;
            cid = sl.next;
        }
    }

    template <typename KeyLike, typename Fn>
    LATTIX_FORCE_INLINE bool for_each_until(const KeyLike& key, Fn&& fn) const {
        const BucketMeta* meta = map_.get_ptr(key);
        if (!meta) return false;
        const V* ptr = flat_vals_.data() + meta->flat_off;
        uint32_t cnt = meta->flat_cnt;
        uint32_t cid = meta->head;
        while (true) {
            for (uint32_t i = 0; i < cnt; ++i) {
                if (fn(ptr[i])) return true;
            }
            if (cid == kNullChunk) [[likely]] break;
            const ChunkSlice sl = arena_.get_slice(cid);
            ptr = sl.elems;
            cnt = sl.count;
            cid = sl.next;
        }
        return false;
    }

    // Parallel hot-bucket sub-slicing for single-key lookups (e.g. view_employee(4, ...),
    // fs_member_at(_, _, 1)): zero-overhead serial fast path below `min_par_size`, flat CSR
    // contiguous range slicing and chunk-pointer array parallel split above `min_par_size`.
    template <typename KeyLike, typename Fn>
    void parallel_for_key(
        const KeyLike& key,
        ThreadPool& pool,
        Fn&& fn,
        size_t min_par_size = 256) const {
        const BucketMeta* meta = map_.get_ptr(key);
        if (!meta || meta->total_count == 0) return;
        const size_t serial_wid = ThreadPool::is_parallel_context()
                                      ? ThreadPool::current_worker_id()
                                      : kSerialWorkerId;
        if (meta->total_count < min_par_size || pool.num_threads() <= 1) {
            const V* ptr = flat_vals_.data() + meta->flat_off;
            uint32_t cnt = meta->flat_cnt;
            uint32_t cid = meta->head;
            while (true) {
                for (uint32_t i = 0; i < cnt; ++i) {
                    fn(serial_wid, ptr[i]);
                }
                if (cid == kNullChunk) [[likely]] break;
                const ChunkSlice sl = arena_.get_slice(cid);
                ptr = sl.elems;
                cnt = sl.count;
                cid = sl.next;
            }
            return;
        }

        if (meta->flat_cnt > 0) {
            const V* base = flat_vals_.data() + meta->flat_off;
            if (meta->flat_cnt >= min_par_size || meta->head == kNullChunk) {
                const size_t grain =
                    std::max<size_t>(1, static_cast<size_t>(meta->flat_cnt) / (pool.num_threads() * 8));
                pool.parallel_for_chunks(
                    0, static_cast<size_t>(meta->flat_cnt),
                    [&](size_t wid, size_t c_begin, size_t c_end) {
                        for (size_t i = c_begin; i < c_end; ++i) {
                            fn(wid, base[i]);
                        }
                    },
                    grain);
            } else {
                for (uint32_t i = 0; i < meta->flat_cnt; ++i) {
                    fn(serial_wid, base[i]);
                }
            }
        }

        if (meta->head != kNullChunk) {
            const uint32_t chunk_elems = meta->total_count - meta->flat_cnt;
            std::vector<std::pair<const V*, uint32_t>> chunks;
            chunks.reserve((chunk_elems + kBigCap - 1) / kBigCap + 1);
            uint32_t cid = meta->head;
            while (cid != kNullChunk) {
                const ChunkSlice sl = arena_.get_slice(cid);
                chunks.emplace_back(sl.elems, sl.count);
                cid = sl.next;
            }
            if (chunk_elems < min_par_size && meta->flat_cnt >= min_par_size) {
                for (const auto& [ptr, cnt] : chunks) {
                    for (uint32_t j = 0; j < cnt; ++j) {
                        fn(serial_wid, ptr[j]);
                    }
                }
            } else if (chunks.size() == 1) {
                const V* ptr = chunks[0].first;
                const size_t cnt = chunks[0].second;
                const size_t grain = std::max<size_t>(1, cnt / (pool.num_threads() * 8));
                pool.parallel_for_chunks(
                    0, cnt,
                    [&](size_t wid, size_t b, size_t e) {
                        for (size_t j = b; j < e; ++j) fn(wid, ptr[j]);
                    },
                    grain);
            } else {
                const size_t cgrain = std::max<size_t>(1, chunks.size() / (pool.num_threads() * 8));
                pool.parallel_for_chunks(
                    0, chunks.size(),
                    [&](size_t wid, size_t cb, size_t ce) {
                        for (size_t ci = cb; ci < ce; ++ci) {
                            const V* ptr = chunks[ci].first;
                            const uint32_t cnt = chunks[ci].second;
                            for (uint32_t j = 0; j < cnt; ++j) {
                                fn(wid, ptr[j]);
                            }
                        }
                    },
                    cgrain);
            }
        }
    }

    template <typename KeyLike>
    [[nodiscard]] ValueRange get(const KeyLike& key) const noexcept {
        const BucketMeta* meta = map_.get_ptr(key);
        if (!meta) return ValueRange{};
        const V* fp = meta->flat_cnt > 0 ? (flat_vals_.data() + meta->flat_off) : nullptr;
        return ValueRange(fp, meta->flat_cnt, &arena_, meta->head, meta->total_count);
    }

    template <typename KeyLike>
    [[nodiscard]] bool contains_key(const KeyLike& key) const noexcept {
        return map_.contains(key);
    }

    [[nodiscard]] AllRange iter_all() const noexcept {
        return AllRange(&flat_vals_, &arena_, &map_);
    }

    [[nodiscard]] AllIterator begin() const noexcept {
        return AllIterator(&flat_vals_, &arena_, map_.begin());
    }
    [[nodiscard]] AllIterator end() const noexcept {
        return AllIterator(&flat_vals_, &arena_, map_.end());
    }

    // Moves all contents of `from` into `*this` and empties `from`.
    void merge_from(ChunkedMultiMap& from) {
        if (from.empty()) return;
        if (empty()) {
            swap(from);
            return;
        }
        if (from.size() > size()) {
            swap(from);
        }
        map_.reserve(map_.size() + from.map_.size());
        for (auto& [k, meta] : from.map_) {
            auto [it, is_new] = map_.try_emplace(k);
            (void)is_new;
            BucketMeta& dst_meta = it->second;
            if (meta.flat_cnt > 0) {
                V* fp = from.flat_vals_.data() + meta.flat_off;
                append_slice_to_bucket(dst_meta, fp, meta.flat_cnt);
            }
            uint32_t cid = meta.head;
            while (cid != kNullChunk) {
                MutableChunkSlice sl = from.arena_.get_mut(cid);
                append_slice_to_bucket(dst_meta, sl.elems, *sl.count);
                cid = *sl.next;
            }
        }
        from.clear_keep_capacity();
    }

    // Moves only buckets whose key satisfies `pred(k)` from `from` into `*this`,
    // then empties `from`. Never swaps unfiltered keys into `*this`.
    template <typename KeyPred>
    void merge_from_filtered(ChunkedMultiMap& from, KeyPred&& pred) {
        if (from.empty()) return;
        for (auto& [k, meta] : from.map_) {
            if (!pred(k)) continue;
            auto [it, is_new] = map_.try_emplace(k);
            (void)is_new;
            BucketMeta& dst_meta = it->second;
            if (meta.flat_cnt > 0) {
                V* fp = from.flat_vals_.data() + meta.flat_off;
                append_slice_to_bucket(dst_meta, fp, meta.flat_cnt);
            }
            uint32_t cid = meta.head;
            while (cid != kNullChunk) {
                MutableChunkSlice sl = from.arena_.get_mut(cid);
                append_slice_to_bucket(dst_meta, sl.elems, *sl.count);
                cid = *sl.next;
            }
        }
        from.clear_keep_capacity();
    }
};

} // namespace lattix
