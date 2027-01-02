#pragma once

#include "lattix/byods/ds_concepts.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <mutex>
#include <thread>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace lattix::byods {

// ---------------------------------------------------------------------------
// RoaringBitset:
// 2-level segmented 64-bit Roaring container over dense uint32_t vertex IDs.
// Each 16-bit high-key chunk covers 65,536 IDs:
//   - Sparse chunks (card <= kArrayThreshold): INLINE sorted uint16_t array
//     (ZERO heap allocations for sparse rows!).
//   - Dense chunks  (card >  kArrayThreshold): contiguous 64-bit word bitmap
//     grown on demand up to 1024 words, supporting fast 64-bit word bitwise-OR
//     and AND-NOT propagation + std::popcount / std::countr_zero extraction.
// ---------------------------------------------------------------------------
class RoaringBitset {
public:
    static constexpr std::size_t kInlineCap = 16;
    static constexpr std::size_t kArrayThreshold = 512;
    static constexpr std::size_t kMaxChunkWords = 1024;  // 1024 * 64 = 65536 bits

    struct Chunk {
        uint16_t hi = 0;
        bool is_bitmap = false;
        bool using_vec = false;
        uint32_t card = 0;
        std::array<uint16_t, kInlineCap> inline_arr{};
        std::vector<uint16_t> vec_arr;
        std::vector<uint64_t> words;

        [[nodiscard]] const uint16_t* arr_data() const noexcept {
            return using_vec ? vec_arr.data() : inline_arr.data();
        }

        [[nodiscard]] uint16_t* arr_data() noexcept {
            return using_vec ? vec_arr.data() : inline_arr.data();
        }

        [[nodiscard]] bool contains_lo(uint16_t lo) const noexcept {
            if (!is_bitmap) {
                const uint16_t* beg = arr_data();
                const uint16_t* end = beg + card;
                auto it = std::lower_bound(beg, end, lo);
                return it != end && *it == lo;
            }
            std::size_t w = lo >> 6;
            if (w >= words.size()) return false;
            return ((words[w] >> (lo & 63)) & 1ULL) != 0;
        }

        void promote_to_bitmap() {
            if (is_bitmap) return;
            const uint16_t* data = arr_data();
            uint16_t max_lo = (card == 0) ? 0 : data[card - 1];
            words.assign((max_lo >> 6) + 1, 0ULL);
            for (uint32_t i = 0; i < card; ++i) {
                uint16_t v = data[i];
                words[v >> 6] |= (uint64_t{1} << (v & 63));
            }
            if (using_vec) {
                std::vector<uint16_t>{}.swap(vec_arr);
                using_vec = false;
            }
            is_bitmap = true;
        }

        bool insert_lo(uint16_t lo) {
            if (!is_bitmap) {
                uint16_t* beg = arr_data();
                uint16_t* end = beg + card;
                auto it = std::lower_bound(beg, end, lo);
                if (it != end && *it == lo) return false;
                if (card + 1 > kArrayThreshold) {
                    promote_to_bitmap();
                    return insert_lo_bitmap(lo);
                }
                std::size_t pos = static_cast<std::size_t>(it - beg);
                if (!using_vec) {
                    if (card < kInlineCap) {
                        for (std::size_t i = card; i > pos; --i) {
                            inline_arr[i] = inline_arr[i - 1];
                        }
                        inline_arr[pos] = lo;
                        ++card;
                        return true;
                    }
                    // Promote inline_arr -> vec_arr
                    vec_arr.reserve(32);
                    vec_arr.assign(inline_arr.data(), inline_arr.data() + card);
                    using_vec = true;
                }
                vec_arr.insert(vec_arr.begin() + static_cast<std::ptrdiff_t>(pos), lo);
                ++card;
                return true;
            }
            return insert_lo_bitmap(lo);
        }

        bool insert_lo_bitmap(uint16_t lo) {
            std::size_t w = lo >> 6;
            if (w >= words.size()) words.resize(w + 1, 0ULL);
            uint64_t bit = uint64_t{1} << (lo & 63);
            if ((words[w] & bit) != 0) return false;
            words[w] |= bit;
            ++card;
            return true;
        }

        bool erase_lo(uint16_t lo) {
            if (!is_bitmap) {
                uint16_t* beg = arr_data();
                uint16_t* end = beg + card;
                auto it = std::lower_bound(beg, end, lo);
                if (it == end || *it != lo) return false;
                std::size_t pos = static_cast<std::size_t>(it - beg);
                if (!using_vec) {
                    for (std::size_t i = pos; i + 1 < card; ++i) {
                        inline_arr[i] = inline_arr[i + 1];
                    }
                } else {
                    vec_arr.erase(vec_arr.begin() + static_cast<std::ptrdiff_t>(pos));
                }
                --card;
                return true;
            }
            std::size_t w = lo >> 6;
            if (w >= words.size()) return false;
            uint64_t bit = uint64_t{1} << (lo & 63);
            if ((words[w] & bit) == 0) return false;
            words[w] &= ~bit;
            --card;
            return true;
        }

        // Bitwise OR `other` into *this. Returns count of newly added bits.
        uint32_t or_with(const Chunk& other) {
            if (other.card == 0) return 0;
            if (!is_bitmap && !other.is_bitmap) {
                const uint16_t* a = arr_data();
                const uint16_t* b = other.arr_data();
                uint16_t merged[kArrayThreshold * 2];
                uint32_t i = 0, j = 0, k = 0;
                while (i < card && j < other.card) {
                    if (a[i] < b[j]) {
                        merged[k++] = a[i++];
                    } else if (b[j] < a[i]) {
                        merged[k++] = b[j++];
                    } else {
                        merged[k++] = a[i];
                        ++i;
                        ++j;
                    }
                }
                while (i < card) merged[k++] = a[i++];
                while (j < other.card) merged[k++] = b[j++];
                const uint32_t added = k - card;
                if (added == 0) return 0;
                if (k <= kInlineCap) {
                    for (uint32_t t = 0; t < k; ++t) inline_arr[t] = merged[t];
                    if (using_vec) {
                        std::vector<uint16_t>{}.swap(vec_arr);
                        using_vec = false;
                    }
                    card = k;
                    return added;
                }
                if (k <= kArrayThreshold) {
                    vec_arr.assign(merged, merged + k);
                    using_vec = true;
                    card = k;
                    return added;
                }
                // Exceeds kArrayThreshold -> promote directly to dense bitmap!
                const uint16_t max_lo = merged[k - 1];
                words.assign((max_lo >> 6) + 1, 0ULL);
                for (uint32_t t = 0; t < k; ++t) {
                    words[merged[t] >> 6] |= (uint64_t{1} << (merged[t] & 63));
                }
                if (using_vec) {
                    std::vector<uint16_t>{}.swap(vec_arr);
                    using_vec = false;
                }
                is_bitmap = true;
                card = k;
                return added;
            }
            if (!is_bitmap) {
                promote_to_bitmap();
            }

            if (!other.is_bitmap) {
                const uint16_t* b = other.arr_data();
                uint32_t added = 0;
                for (uint32_t j = 0; j < other.card; ++j) {
                    if (insert_lo_bitmap(b[j])) ++added;
                }
                return added;
            }

            if (other.words.size() > words.size()) {
                words.resize(other.words.size(), 0ULL);
            }
            uint32_t added = 0;
            for (std::size_t w = 0; w < other.words.size(); ++w) {
                uint64_t diff = other.words[w] & ~words[w];
                if (diff != 0) {
                    words[w] |= diff;
                    added += static_cast<uint32_t>(std::popcount(diff));
                }
            }
            card += added;
            return added;
        }

        // Subtract `mask` from *this in place. Returns count of bits removed.
        uint32_t and_not_with(const Chunk& mask) {
            if (card == 0 || mask.card == 0) return 0;
            if (!is_bitmap) {
                uint16_t* data = arr_data();
                uint32_t out = 0;
                for (uint32_t i = 0; i < card; ++i) {
                    if (!mask.contains_lo(data[i])) {
                        data[out++] = data[i];
                    }
                }
                uint32_t removed = card - out;
                card = out;
                if (using_vec) vec_arr.resize(out);
                return removed;
            }
            if (!mask.is_bitmap) {
                const uint16_t* mb = mask.arr_data();
                uint32_t removed = 0;
                for (uint32_t j = 0; j < mask.card; ++j) {
                    if (erase_lo(mb[j])) ++removed;
                }
                return removed;
            }
            const std::size_t n = std::min(words.size(), mask.words.size());
            uint32_t removed = 0;
            for (std::size_t w = 0; w < n; ++w) {
                uint64_t cleared = words[w] & mask.words[w];
                if (cleared != 0) {
                    words[w] &= ~cleared;
                    removed += static_cast<uint32_t>(std::popcount(cleared));
                }
            }
            card -= removed;
            return removed;
        }

        template <typename Fn>
        void for_each_bit(Fn&& fn) const {
            uint32_t base = static_cast<uint32_t>(hi) << 16;
            if (!is_bitmap) {
                const uint16_t* data = arr_data();
                for (uint32_t i = 0; i < card; ++i) {
                    fn(base | static_cast<uint32_t>(data[i]));
                }
            } else {
                for (std::size_t w = 0; w < words.size(); ++w) {
                    uint64_t word = words[w];
                    if (word == 0) continue;
                    uint32_t wbase = base | static_cast<uint32_t>(w << 6);
                    while (word != 0) {
                        unsigned bit = static_cast<unsigned>(std::countr_zero(word));
                        fn(wbase | bit);
                        word &= (word - 1);
                    }
                }
            }
        }
    };

    RoaringBitset() = default;

    [[nodiscard]] bool contains(uint32_t id) const noexcept {
        uint16_t hi = static_cast<uint16_t>(id >> 16);
        uint16_t lo = static_cast<uint16_t>(id & 0xFFFFu);
        const Chunk* c = find_chunk(hi);
        return c != nullptr && c->contains_lo(lo);
    }

    bool insert(uint32_t id) {
        uint16_t hi = static_cast<uint16_t>(id >> 16);
        uint16_t lo = static_cast<uint16_t>(id & 0xFFFFu);
        Chunk& c = get_or_create_chunk(hi);
        if (c.insert_lo(lo)) {
            ++total_card_;
            return true;
        }
        return false;
    }

    bool erase(uint32_t id) {
        uint16_t hi = static_cast<uint16_t>(id >> 16);
        uint16_t lo = static_cast<uint16_t>(id & 0xFFFFu);
        auto it = find_chunk_mut(hi);
        if (it == chunks_.end()) return false;
        if (!it->erase_lo(lo)) return false;
        --total_card_;
        if (it->card == 0) chunks_.erase(it);
        return true;
    }

    // Bitwise OR `other` into *this. Returns true iff at least one new bit was set.
    bool or_with(const RoaringBitset& other) {
        if (other.empty()) return false;
        if (empty()) {
            *this = other;
            return true;
        }
        uint32_t added = 0;
        std::size_t i = 0;
        std::size_t j = 0;
        while (j < other.chunks_.size()) {
            if (i == chunks_.size() || other.chunks_[j].hi < chunks_[i].hi) {
                chunks_.insert(chunks_.begin() + static_cast<std::ptrdiff_t>(i), other.chunks_[j]);
                added += other.chunks_[j].card;
                ++i;
                ++j;
            } else if (chunks_[i].hi < other.chunks_[j].hi) {
                ++i;
            } else {
                added += chunks_[i].or_with(other.chunks_[j]);
                ++i;
                ++j;
            }
        }
        total_card_ += added;
        return added > 0;
    }

    // Subtract `mask` from *this in place.
    void and_not_with(const RoaringBitset& mask) {
        if (empty() || mask.empty()) return;
        std::size_t i = 0;
        std::size_t j = 0;
        std::size_t out = 0;
        while (i < chunks_.size() && j < mask.chunks_.size()) {
            if (chunks_[i].hi < mask.chunks_[j].hi) {
                if (out != i) chunks_[out] = std::move(chunks_[i]);
                ++out;
                ++i;
            } else if (mask.chunks_[j].hi < chunks_[i].hi) {
                ++j;
            } else {
                total_card_ -= chunks_[i].and_not_with(mask.chunks_[j]);
                if (chunks_[i].card > 0) {
                    if (out != i) chunks_[out] = std::move(chunks_[i]);
                    ++out;
                }
                ++i;
                ++j;
            }
        }
        while (i < chunks_.size()) {
            if (out != i) chunks_[out] = std::move(chunks_[i]);
            ++out;
            ++i;
        }
        chunks_.resize(out);
    }

    // Pure 64-bit word bitwise-OR diff count (ZERO bit extraction!):
    // Computes `diff = src \ (exclude | *this)` (excluding `skip_id` if `has_skip_id`),
    // ORs `diff` into `*this`, and returns the exact count of newly set bits.
    uint32_t or_diff_count(const RoaringBitset& src,
                           const RoaringBitset& exclude,
                           bool has_skip_id,
                           uint32_t skip_id) {
        if (src.empty()) return 0;
        const uint16_t skip_hi = static_cast<uint16_t>(skip_id >> 16);
        const uint16_t skip_lo = static_cast<uint16_t>(skip_id & 0xFFFFu);
        uint32_t total_added = 0;

        for (const Chunk& sc : src.chunks_) {
            if (sc.card == 0) continue;
            const Chunk* ec = exclude.empty() ? nullptr : exclude.find_chunk(sc.hi);
            const bool chunk_has_skip = has_skip_id && (sc.hi == skip_hi);

            if (!sc.is_bitmap) {
                // Fast sparse-to-sparse / sparse-to-bitmap path (zero allocations!).
                if (!ec && !chunk_has_skip) {
                    Chunk& dc = get_or_create_chunk(sc.hi);
                    uint32_t added = dc.or_with(sc);
                    total_card_ += added;
                    total_added += added;
                    continue;
                }
                Chunk* dc = find_chunk_ptr_mut(sc.hi);
                const uint16_t* sc_arr = sc.arr_data();
                for (uint32_t i = 0; i < sc.card; ++i) {
                    uint16_t lo = sc_arr[i];
                    if (chunk_has_skip && lo == skip_lo) continue;
                    if (ec && ec->contains_lo(lo)) continue;
                    if (dc && dc->contains_lo(lo)) continue;
                    if (!dc) dc = &get_or_create_chunk(sc.hi);
                    if (dc->insert_lo(lo)) {
                        ++total_card_;
                        ++total_added;
                    }
                }
                continue;
            }

            // Dense 64-bit word fast path: word-level `s_w & ~(e_w | d_w)` + std::popcount!
            Chunk& dc = get_or_create_chunk(sc.hi);
            if (!dc.is_bitmap) dc.promote_to_bitmap();
            if (sc.words.size() > dc.words.size()) {
                dc.words.resize(sc.words.size(), 0ULL);
            }
            const std::size_t nwords = sc.words.size();
            uint32_t chunk_added = 0;

            if (!ec) {
                for (std::size_t w = 0; w < nwords; ++w) {
                    uint64_t diff = sc.words[w] & ~dc.words[w];
                    if (chunk_has_skip && w == static_cast<std::size_t>(skip_lo >> 6)) {
                        diff &= ~(uint64_t{1} << (skip_lo & 63));
                    }
                    if (diff != 0) {
                        dc.words[w] |= diff;
                        chunk_added += static_cast<uint32_t>(std::popcount(diff));
                    }
                }
            } else if (ec->is_bitmap) {
                const std::size_t ewords = ec->words.size();
                for (std::size_t w = 0; w < nwords; ++w) {
                    uint64_t ew = (w < ewords) ? ec->words[w] : 0ULL;
                    uint64_t diff = sc.words[w] & ~(ew | dc.words[w]);
                    if (chunk_has_skip && w == static_cast<std::size_t>(skip_lo >> 6)) {
                        diff &= ~(uint64_t{1} << (skip_lo & 63));
                    }
                    if (diff != 0) {
                        dc.words[w] |= diff;
                        chunk_added += static_cast<uint32_t>(std::popcount(diff));
                    }
                }
            } else {
                const uint16_t* ec_arr = ec->arr_data();
                uint32_t ei = 0;
                for (std::size_t w = 0; w < nwords; ++w) {
                    uint64_t ew = 0ULL;
                    while (ei < ec->card && (ec_arr[ei] >> 6) == w) {
                        ew |= (uint64_t{1} << (ec_arr[ei] & 63));
                        ++ei;
                    }
                    uint64_t diff = sc.words[w] & ~(ew | dc.words[w]);
                    if (chunk_has_skip && w == static_cast<std::size_t>(skip_lo >> 6)) {
                        diff &= ~(uint64_t{1} << (skip_lo & 63));
                    }
                    if (diff != 0) {
                        dc.words[w] |= diff;
                        chunk_added += static_cast<uint32_t>(std::popcount(diff));
                    }
                }
            }

            dc.card += chunk_added;
            total_card_ += chunk_added;
            total_added += chunk_added;
            if (dc.card == 0) {
                auto it = find_chunk_mut(sc.hi);
                if (it != chunks_.end()) chunks_.erase(it);
            }
        }
        return total_added;
    }

    // Legacy bit-extracting variant (used by unit tests & callers wanting exact diff IDs).
    void or_diff_from(const RoaringBitset& src,
                      const RoaringBitset& exclude,
                      bool has_skip_id,
                      uint32_t skip_id,
                      std::vector<uint32_t>& out_new_ids) {
        if (src.empty()) return;
        const uint16_t skip_hi = static_cast<uint16_t>(skip_id >> 16);
        const uint16_t skip_lo = static_cast<uint16_t>(skip_id & 0xFFFFu);

        for (const Chunk& sc : src.chunks_) {
            if (sc.card == 0) continue;
            const Chunk* ec = exclude.find_chunk(sc.hi);
            const uint32_t base = static_cast<uint32_t>(sc.hi) << 16;
            const bool chunk_has_skip = has_skip_id && (sc.hi == skip_hi);

            if (!sc.is_bitmap) {
                Chunk* dc = find_chunk_ptr_mut(sc.hi);
                const uint16_t* sc_arr = sc.arr_data();
                for (uint32_t i = 0; i < sc.card; ++i) {
                    uint16_t lo = sc_arr[i];
                    if (chunk_has_skip && lo == skip_lo) continue;
                    if (ec && ec->contains_lo(lo)) continue;
                    if (dc && dc->contains_lo(lo)) continue;
                    if (!dc) dc = &get_or_create_chunk(sc.hi);
                    if (dc->insert_lo(lo)) {
                        ++total_card_;
                        out_new_ids.push_back(base | static_cast<uint32_t>(lo));
                    }
                }
                continue;
            }

            Chunk& dc = get_or_create_chunk(sc.hi);
            if (!dc.is_bitmap) dc.promote_to_bitmap();
            if (sc.words.size() > dc.words.size()) {
                dc.words.resize(sc.words.size(), 0ULL);
            }
            const std::size_t nwords = sc.words.size();
            const uint16_t* ec_arr = (ec && !ec->is_bitmap) ? ec->arr_data() : nullptr;
            uint32_t ei = 0;
            for (std::size_t w = 0; w < nwords; ++w) {
                uint64_t ew = 0ULL;
                if (ec) {
                    if (ec->is_bitmap) {
                        ew = (w < ec->words.size()) ? ec->words[w] : 0ULL;
                    } else {
                        while (ei < ec->card && (ec_arr[ei] >> 6) == w) {
                            ew |= (uint64_t{1} << (ec_arr[ei] & 63));
                            ++ei;
                        }
                    }
                }
                uint64_t diff = sc.words[w] & ~(ew | dc.words[w]);
                if (chunk_has_skip && w == static_cast<std::size_t>(skip_lo >> 6)) {
                    diff &= ~(uint64_t{1} << (skip_lo & 63));
                }
                if (diff == 0) continue;
                dc.words[w] |= diff;
                uint32_t pop = static_cast<uint32_t>(std::popcount(diff));
                dc.card += pop;
                total_card_ += pop;
                uint32_t wbase = base | static_cast<uint32_t>(w << 6);
                while (diff != 0) {
                    unsigned bit = static_cast<unsigned>(std::countr_zero(diff));
                    out_new_ids.push_back(wbase | bit);
                    diff &= (diff - 1);
                }
            }
            if (dc.card == 0) {
                auto it = find_chunk_mut(sc.hi);
                if (it != chunks_.end()) chunks_.erase(it);
            }
        }
    }

    template <typename Fn>
    void for_each_bit(Fn&& fn) const {
        for (const Chunk& c : chunks_) {
            if (c.card != 0) c.for_each_bit(fn);
        }
    }

    [[nodiscard]] std::size_t count() const noexcept { return total_card_; }
    [[nodiscard]] bool empty() const noexcept { return total_card_ == 0; }

    void clear() noexcept {
        chunks_.clear();
        total_card_ = 0;
    }

    [[nodiscard]] const std::vector<Chunk>& chunks() const noexcept { return chunks_; }

private:
    [[nodiscard]] const Chunk* find_chunk(uint16_t hi) const noexcept {
        if (chunks_.size() == 1) {
            return (chunks_[0].hi == hi) ? &chunks_[0] : nullptr;
        }
        auto it = std::lower_bound(chunks_.begin(), chunks_.end(), hi,
                                   [](const Chunk& c, uint16_t h) { return c.hi < h; });
        if (it != chunks_.end() && it->hi == hi) return &(*it);
        return nullptr;
    }

    [[nodiscard]] Chunk* find_chunk_ptr_mut(uint16_t hi) noexcept {
        if (chunks_.size() == 1) {
            return (chunks_[0].hi == hi) ? &chunks_[0] : nullptr;
        }
        auto it = std::lower_bound(chunks_.begin(), chunks_.end(), hi,
                                   [](const Chunk& c, uint16_t h) { return c.hi < h; });
        if (it != chunks_.end() && it->hi == hi) return &(*it);
        return nullptr;
    }

    [[nodiscard]] std::vector<Chunk>::iterator find_chunk_mut(uint16_t hi) noexcept {
        auto it = std::lower_bound(chunks_.begin(), chunks_.end(), hi,
                                   [](const Chunk& c, uint16_t h) { return c.hi < h; });
        if (it != chunks_.end() && it->hi == hi) return it;
        return chunks_.end();
    }

    Chunk& get_or_create_chunk(uint16_t hi) {
        if (chunks_.size() == 1 && chunks_[0].hi == hi) {
            return chunks_[0];
        }
        auto it = std::lower_bound(chunks_.begin(), chunks_.end(), hi,
                                   [](const Chunk& c, uint16_t h) { return c.hi < h; });
        if (it != chunks_.end() && it->hi == hi) return *it;
        Chunk c;
        c.hi = hi;
        return *chunks_.insert(it, std::move(c));
    }

    std::vector<Chunk> chunks_;
    std::size_t total_card_ = 0;
};

// ---------------------------------------------------------------------------
// trrel_roaring<std::tuple<T, T>, Parallel, Params...>:
// Phase 2 segmented 64-bit bitset / Roaring compressed transitive closure.
// Uses symmetric 64-bit word bitwise-OR row AND column propagation with exact
// difference pruning (x_pre_new x y_reach_new).
// ---------------------------------------------------------------------------
template <typename Tuple, bool Parallel = false, typename... Params>
struct trrel_roaring;

template <typename T, bool Parallel, typename... Params>
struct trrel_roaring<std::tuple<T, T>, Parallel, Params...>
    : ProviderBase<trrel_roaring<std::tuple<T, T>, Parallel, Params...>,
                   std::tuple<T, T>, Parallel> {
    using tuple_type = std::tuple<T, T>;
    static constexpr TcMode mode = detail::tc_mode_v<Params...>;
    static constexpr std::size_t num_shards = detail::shards_v<64, Params...>;

    struct SliceRef {
        const detail::ByodsMap<T, uint32_t>* val_to_id = nullptr;
        const std::vector<T>* id_to_val = nullptr;
        const std::vector<RoaringBitset>* fwd = nullptr;
        const std::vector<RoaringBitset>* rev = nullptr;
        const std::vector<uint32_t>* active_rows = nullptr;
        std::size_t count = 0;
    };

    template <std::size_t... Cols>
    class IndexView {
        static_assert(detail::is_valid_col_subset<2, Cols...>(),
                      "Invalid column subset for trrel_roaring");
        static constexpr uint64_t mask = detail::col_mask<Cols...>();

    public:
        using tuple_type = std::tuple<T, T>;
        using key_type = detail::key_tuple_t<tuple_type, Cols...>;
        using value_type = detail::val_tuple_t<tuple_type, Cols...>;

        explicit IndexView(SliceRef slice) noexcept : s_(slice) {}

        class BitTupleRange {
        public:
            using value_type = std::tuple<T>;

            BitTupleRange() = default;
            BitTupleRange(const RoaringBitset* bs, const std::vector<T>* id_to_val) noexcept
                : bs_(bs), id_to_val_(id_to_val) {}

            class iterator {
            public:
                using iterator_category = std::forward_iterator_tag;
                using value_type = std::tuple<T>;
                using difference_type = std::ptrdiff_t;

                iterator() = default;
                iterator(const RoaringBitset* bs, const std::vector<T>* id_to_val, bool is_end)
                    : bs_(bs), id_to_val_(id_to_val) {
                    if (!bs_ || is_end) {
                        chunk_idx_ = bs_ ? bs_->chunks().size() : 0;
                        return;
                    }
                    chunk_idx_ = 0;
                    enter_chunk();
                }

                [[nodiscard]] value_type operator*() const {
                    return std::tuple<T>{(*id_to_val_)[cur_id_]};
                }

                iterator& operator++() {
                    advance();
                    return *this;
                }

                iterator operator++(int) {
                    auto tmp = *this;
                    ++(*this);
                    return tmp;
                }

                [[nodiscard]] bool operator==(const iterator& o) const noexcept {
                    if (at_end() && o.at_end()) return true;
                    if (at_end() != o.at_end()) return false;
                    return chunk_idx_ == o.chunk_idx_ && cur_id_ == o.cur_id_;
                }

            private:
                [[nodiscard]] bool at_end() const noexcept {
                    return !bs_ || chunk_idx_ >= bs_->chunks().size();
                }

                void enter_chunk() {
                    while (chunk_idx_ < bs_->chunks().size()) {
                        const auto& c = bs_->chunks()[chunk_idx_];
                        if (c.card == 0) {
                            ++chunk_idx_;
                            continue;
                        }
                        if (!c.is_bitmap) {
                            elem_idx_ = 0;
                            cur_id_ = (static_cast<uint32_t>(c.hi) << 16) | c.arr_data()[0];
                            return;
                        }
                        word_idx_ = 0;
                        while (word_idx_ < c.words.size() && c.words[word_idx_] == 0) {
                            ++word_idx_;
                        }
                        if (word_idx_ < c.words.size()) {
                            cur_word_ = c.words[word_idx_];
                            unsigned bit = static_cast<unsigned>(std::countr_zero(cur_word_));
                            cur_id_ = (static_cast<uint32_t>(c.hi) << 16) |
                                      static_cast<uint32_t>(word_idx_ << 6) | bit;
                            return;
                        }
                        ++chunk_idx_;
                    }
                }

                void advance() {
                    const auto& c = bs_->chunks()[chunk_idx_];
                    if (!c.is_bitmap) {
                        ++elem_idx_;
                        if (elem_idx_ < c.card) {
                            cur_id_ = (static_cast<uint32_t>(c.hi) << 16) | c.arr_data()[elem_idx_];
                            return;
                        }
                        ++chunk_idx_;
                        enter_chunk();
                        return;
                    }
                    cur_word_ &= (cur_word_ - 1);
                    if (cur_word_ != 0) {
                        unsigned bit = static_cast<unsigned>(std::countr_zero(cur_word_));
                        cur_id_ = (static_cast<uint32_t>(c.hi) << 16) |
                                  static_cast<uint32_t>(word_idx_ << 6) | bit;
                        return;
                    }
                    ++word_idx_;
                    while (word_idx_ < c.words.size() && c.words[word_idx_] == 0) {
                        ++word_idx_;
                    }
                    if (word_idx_ < c.words.size()) {
                        cur_word_ = c.words[word_idx_];
                        unsigned bit = static_cast<unsigned>(std::countr_zero(cur_word_));
                        cur_id_ = (static_cast<uint32_t>(c.hi) << 16) |
                                  static_cast<uint32_t>(word_idx_ << 6) | bit;
                        return;
                    }
                    ++chunk_idx_;
                    enter_chunk();
                }

                const RoaringBitset* bs_ = nullptr;
                const std::vector<T>* id_to_val_ = nullptr;
                std::size_t chunk_idx_ = 0;
                std::size_t elem_idx_ = 0;
                std::size_t word_idx_ = 0;
                uint64_t cur_word_ = 0;
                uint32_t cur_id_ = 0;
            };

            [[nodiscard]] iterator begin() const { return iterator(bs_, id_to_val_, false); }
            [[nodiscard]] iterator end() const { return iterator(bs_, id_to_val_, true); }
            [[nodiscard]] bool empty() const noexcept { return !bs_ || bs_->empty(); }

        private:
            const RoaringBitset* bs_ = nullptr;
            const std::vector<T>* id_to_val_ = nullptr;
        };

        template <typename Fn>
        void for_each(const key_type& key, Fn&& fn) const {
            if (s_.count == 0 || !s_.fwd) return;
            if constexpr (mask == 0) {
                for_each_pair_impl([&](const T& x, const T& y) {
                    fn(std::tuple<T, T>{x, y});
                });
            } else if constexpr (mask == 1) {
                const uint32_t* xid = s_.val_to_id->get_ptr(std::get<0>(key));
                if (!xid || *xid >= s_.fwd->size()) return;
                (*s_.fwd)[*xid].for_each_bit([&](uint32_t yid) {
                    fn(std::tuple<T>{(*s_.id_to_val)[yid]});
                });
            } else if constexpr (mask == 2) {
                const uint32_t* yid = s_.val_to_id->get_ptr(std::get<0>(key));
                if (!yid || *yid >= s_.rev->size()) return;
                (*s_.rev)[*yid].for_each_bit([&](uint32_t xid) {
                    fn(std::tuple<T>{(*s_.id_to_val)[xid]});
                });
            } else {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                const uint32_t* xid = s_.val_to_id->get_ptr(std::get<p0>(key));
                if (!xid || *xid >= s_.fwd->size()) return;
                const uint32_t* yid = s_.val_to_id->get_ptr(std::get<p1>(key));
                if (!yid) return;
                if ((*s_.fwd)[*xid].contains(*yid)) {
                    fn(std::tuple<>{});
                }
            }
        }

        template <typename Fn>
        void for_each_all(Fn&& fn) const {
            if (s_.count == 0 || !s_.fwd) return;
            for_each_pair_impl([&](const T& x, const T& y) {
                tuple_type tup{x, y};
                fn(detail::project_key<Cols...>(tup), detail::project_val<Cols...>(tup));
            });
        }

        template <typename Fn>
        void for_each_tuple(Fn&& fn) const {
            if (s_.count == 0 || !s_.fwd) return;
            for_each_pair_impl([&](const T& x, const T& y) {
                fn(tuple_type{x, y});
            });
        }

        [[nodiscard]] auto get(const key_type& key) const {
            if constexpr (mask == 1) {
                if (s_.count == 0 || !s_.fwd) return BitTupleRange{};
                const uint32_t* xid = s_.val_to_id->get_ptr(std::get<0>(key));
                if (!xid || *xid >= s_.fwd->size()) return BitTupleRange{};
                return BitTupleRange{&(*s_.fwd)[*xid], s_.id_to_val};
            } else if constexpr (mask == 2) {
                if (s_.count == 0 || !s_.rev) return BitTupleRange{};
                const uint32_t* yid = s_.val_to_id->get_ptr(std::get<0>(key));
                if (!yid || *yid >= s_.rev->size()) return BitTupleRange{};
                return BitTupleRange{&(*s_.rev)[*yid], s_.id_to_val};
            } else if constexpr (mask == 3) {
                detail::SingleOrEmptyRange<std::tuple<>> r;
                if (contains(key)) r.item.emplace();
                return r;
            } else {
                return detail::collect_get<value_type>(*this, key);
            }
        }

        [[nodiscard]] auto iter_all() const {
            return detail::collect_iter_all<key_type, value_type>(*this);
        }

        [[nodiscard]] bool contains(const key_type& key) const {
            if (s_.count == 0 || !s_.fwd) return false;
            if constexpr (mask == 0) {
                return s_.count > 0;
            } else if constexpr (mask == 1) {
                const uint32_t* xid = s_.val_to_id->get_ptr(std::get<0>(key));
                return xid && *xid < s_.fwd->size() && !(*s_.fwd)[*xid].empty();
            } else if constexpr (mask == 2) {
                const uint32_t* yid = s_.val_to_id->get_ptr(std::get<0>(key));
                return yid && *yid < s_.rev->size() && !(*s_.rev)[*yid].empty();
            } else {
                constexpr std::size_t p0 = detail::col_pos_in_pack<0, Cols...>();
                constexpr std::size_t p1 = detail::col_pos_in_pack<1, Cols...>();
                const uint32_t* xid = s_.val_to_id->get_ptr(std::get<p0>(key));
                if (!xid || *xid >= s_.fwd->size()) return false;
                const uint32_t* yid = s_.val_to_id->get_ptr(std::get<p1>(key));
                return yid && (*s_.fwd)[*xid].contains(*yid);
            }
        }

        [[nodiscard]] std::size_t len_estimate() const noexcept {
            if (s_.count == 0) return 0;
            if constexpr (mask == 0) return 1;
            if constexpr (mask == 1 || mask == 2) {
                return s_.active_rows ? s_.active_rows->size() : s_.id_to_val->size();
            }
            return s_.count;
        }

        [[nodiscard]] bool empty() const noexcept { return s_.count == 0; }

    private:
        template <typename Fn>
        void for_each_pair_impl(Fn&& fn) const {
            if (s_.active_rows) {
                for (uint32_t u : *s_.active_rows) {
                    const T& x = (*s_.id_to_val)[u];
                    (*s_.fwd)[u].for_each_bit([&](uint32_t v) {
                        fn(x, (*s_.id_to_val)[v]);
                    });
                }
            } else {
                for (uint32_t u = 0; u < s_.fwd->size(); ++u) {
                    if ((*s_.fwd)[u].empty()) continue;
                    const T& x = (*s_.id_to_val)[u];
                    (*s_.fwd)[u].for_each_bit([&](uint32_t v) {
                        fn(x, (*s_.id_to_val)[v]);
                    });
                }
            }
        }

        SliceRef s_;
    };

    template <std::size_t... Cols>
    using CombinedView = CombinedIndexView<IndexView<Cols...>, IndexView<Cols...>>;

    class RelType {
    public:
        using tuple_type = std::tuple<T, T>;
        using provider_type = trrel_roaring<tuple_type, Parallel, Params...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = 2;

        RelType() = default;

        bool insert(const tuple_type& t) {
            const auto& [x, y] = t;
            if constexpr (mode == TcMode::AntiReflexive) {
                if (x == y) return false;
            }
            if ((total_count_ > 0 || delta_count_ > 0) && contains(t)) return false;
            uint32_t xid = intern(x);
            uint32_t yid = intern(y);
            new_edges_.emplace_back(xid, yid);
            return true;
        }

        bool insert(tuple_type&& t) { return insert(static_cast<const tuple_type&>(t)); }

        template <typename A, typename B>
            requires std::constructible_from<T, A> && std::constructible_from<T, B>
        bool emplace(A&& a, B&& b) {
            return insert(tuple_type(std::forward<A>(a), std::forward<B>(b)));
        }

        void push_back(const tuple_type& t) { (void)insert(t); }
        void push_back(tuple_type&& t) { (void)insert(std::move(t)); }

        bool insert_parallel(std::size_t worker_id, const tuple_type& t) {
            if constexpr (Parallel) {
                if constexpr (mode == TcMode::AntiReflexive) {
                    if (std::get<0>(t) == std::get<1>(t)) return false;
                }
                if ((total_count_ > 0 || delta_count_ > 0) && contains(t)) return false;
                auto& sh = shards_[worker_id & (num_shards - 1)];
                std::lock_guard<std::mutex> lk(sh.mtx);
                sh.buf.push_back(t);
                return true;
            } else {
                (void)worker_id;
                return insert(t);
            }
        }

        bool insert_concurrent(const tuple_type& t) {
            if constexpr (Parallel) {
                std::size_t tid = std::hash<std::thread::id>{}(std::this_thread::get_id());
                return insert_parallel(tid, t);
            } else {
                return insert(t);
            }
        }

        void prepare_scc() {
            drain_shards();
            if (!new_edges_.empty() || delta_count_ > 0) {
                update_indices();
            }
            active_delta_rows_.clear();
            active_delta_cols_.clear();
            std::fill(in_delta_row_.begin(), in_delta_row_.end(), 0);
            std::fill(in_delta_col_.begin(), in_delta_col_.end(), 0);

            delta_fwd_ = std::move(total_fwd_);
            delta_rev_ = std::move(total_rev_);
            total_fwd_.assign(id_to_val_.size(), RoaringBitset{});
            total_rev_.assign(id_to_val_.size(), RoaringBitset{});

            for (uint32_t u = 0; u < delta_fwd_.size(); ++u) {
                if (!delta_fwd_[u].empty()) {
                    in_delta_row_[u] = 1;
                    active_delta_rows_.push_back(u);
                }
                if (!delta_rev_[u].empty()) {
                    in_delta_col_[u] = 1;
                    active_delta_cols_.push_back(u);
                }
            }
            delta_count_ = total_count_;
            total_count_ = 0;
        }

        bool merge_delta() {
            drain_shards();
            fold_delta_into_total();
            if (new_edges_.empty()) {
                return false;
            }

            std::vector<std::pair<uint32_t, uint32_t>> edges = std::move(new_edges_);
            new_edges_.clear();

            // Fast batch path when total is empty: O(V + E) iterative Tarjan SCC
            // + reverse/forward topological 64-bit word bitwise-OR DP!
            if (total_count_ == 0) {
                compute_batch_scc_tc(edges);
                return delta_count_ > 0;
            }

            // Incremental symmetric 64-bit word bitwise-OR TC with exact difference pruning:
            //   x_pre_new   = ({x} | M^{-1}(x)) \ M^{-1}(y)
            //   y_reach_new = ({y} | M(y))      \ M(x)
            constexpr bool anti_refl = (mode == TcMode::AntiReflexive);
            RoaringBitset y_reach_new;
            RoaringBitset x_pre_new;

            auto propagate_edge = [&](uint32_t x, uint32_t y) {
                if constexpr (anti_refl) {
                    if (x == y) return;
                }
                if (delta_fwd_[x].contains(y) || total_fwd_[x].contains(y)) return;

                y_reach_new = delta_fwd_[y];
                y_reach_new.or_with(total_fwd_[y]);
                y_reach_new.insert(y);
                y_reach_new.and_not_with(delta_fwd_[x]);
                y_reach_new.and_not_with(total_fwd_[x]);
                if (y_reach_new.empty()) return;

                x_pre_new = delta_rev_[x];
                x_pre_new.or_with(total_rev_[x]);
                x_pre_new.insert(x);
                x_pre_new.and_not_with(delta_rev_[y]);
                x_pre_new.and_not_with(total_rev_[y]);
                if (x_pre_new.empty()) return;

                x_pre_new.for_each_bit([&](uint32_t u) {
                    uint32_t added =
                        delta_fwd_[u].or_diff_count(y_reach_new, total_fwd_[u], anti_refl, u);
                    if (added != 0) {
                        delta_count_ += added;
                        if (!in_delta_row_[u]) {
                            in_delta_row_[u] = 1;
                            active_delta_rows_.push_back(u);
                        }
                    }
                });

                y_reach_new.for_each_bit([&](uint32_t v) {
                    uint32_t added =
                        delta_rev_[v].or_diff_count(x_pre_new, total_rev_[v], anti_refl, v);
                    if (added != 0) {
                        if (!in_delta_col_[v]) {
                            in_delta_col_[v] = 1;
                            active_delta_cols_.push_back(v);
                        }
                    }
                });
            };

            for (const auto& [x, y] : edges) {
                if constexpr (mode == TcMode::Reflexive) {
                    propagate_edge(x, x);
                    if (x != y) {
                        propagate_edge(y, y);
                        propagate_edge(x, y);
                    }
                } else {
                    propagate_edge(x, y);
                }
            }

            return delta_count_ > 0;
        }

        void update_indices() {
            drain_shards();
            if (!new_edges_.empty()) {
                (void)merge_delta();
            }
            fold_delta_into_total();
        }

        template <std::size_t... Cols>
        void ensure_index() {}

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> total_view() const {
            return IndexView<Cols...>(SliceRef{
                &val_to_id_, &id_to_val_, &total_fwd_, &total_rev_, nullptr, total_count_});
        }

        template <std::size_t... Cols>
        [[nodiscard]] IndexView<Cols...> delta_view() const {
            return IndexView<Cols...>(SliceRef{
                &val_to_id_, &id_to_val_, &delta_fwd_, &delta_rev_, &active_delta_rows_,
                delta_count_});
        }

        template <std::size_t... Cols>
        [[nodiscard]] CombinedView<Cols...> combined_view() const {
            return CombinedView<Cols...>(total_view<Cols...>(), delta_view<Cols...>());
        }

        template <RelVersion Ver, std::size_t... Cols>
        [[nodiscard]] auto view() const {
            if constexpr (Ver == RelVersion::Total) return total_view<Cols...>();
            else if constexpr (Ver == RelVersion::Delta) return delta_view<Cols...>();
            else return combined_view<Cols...>();
        }

        [[nodiscard]] bool contains(const tuple_type& t) const noexcept {
            const uint32_t* xid = val_to_id_.get_ptr(std::get<0>(t));
            if (!xid) return false;
            const uint32_t* yid = val_to_id_.get_ptr(std::get<1>(t));
            if (!yid) return false;
            return total_fwd_[*xid].contains(*yid) || delta_fwd_[*xid].contains(*yid);
        }

        [[nodiscard]] std::size_t len() const noexcept { return total_count_ + delta_count_; }
        [[nodiscard]] std::size_t size() const noexcept { return len(); }
        [[nodiscard]] bool empty() const noexcept { return len() == 0; }
        [[nodiscard]] bool delta_empty() const noexcept { return delta_count_ == 0; }
        [[nodiscard]] bool new_empty() const noexcept { return new_edges_.empty(); }

        void clear() {
            val_to_id_.clear();
            id_to_val_.clear();
            total_fwd_.clear();
            total_rev_.clear();
            delta_fwd_.clear();
            delta_rev_.clear();
            active_delta_rows_.clear();
            active_delta_cols_.clear();
            in_delta_row_.clear();
            in_delta_col_.clear();
            new_edges_.clear();
            total_count_ = 0;
            delta_count_ = 0;
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    sh.buf.clear();
                }
            }
        }

        [[nodiscard]] std::vector<tuple_type> to_vec() const {
            std::vector<tuple_type> out;
            out.reserve(len());
            for (uint32_t u = 0; u < total_fwd_.size(); ++u) {
                const T& x = id_to_val_[u];
                total_fwd_[u].for_each_bit([&](uint32_t v) { out.emplace_back(x, id_to_val_[v]); });
                delta_fwd_[u].for_each_bit([&](uint32_t v) { out.emplace_back(x, id_to_val_[v]); });
            }
            return out;
        }

        [[nodiscard]] std::size_t num_vertices() const noexcept { return id_to_val_.size(); }

    private:
        struct alignas(64) Shard {
            mutable std::mutex mtx;
            std::vector<tuple_type> buf;
        };

        void compute_batch_scc_tc(const std::vector<std::pair<uint32_t, uint32_t>>& edges) {
            const uint32_t n = static_cast<uint32_t>(id_to_val_.size());
            if (n == 0) return;

            std::vector<uint8_t> active(n, 0);
            std::vector<uint8_t> self_loop(n, 0);
            std::vector<uint32_t> deg(n, 0);

            for (const auto& [u, v] : edges) {
                if constexpr (mode == TcMode::AntiReflexive) {
                    if (u == v) continue;
                }
                active[u] = 1;
                active[v] = 1;
                if (u == v) {
                    self_loop[u] = 1;
                } else {
                    ++deg[u];
                }
            }

            std::vector<uint32_t> head(n + 1, 0);
            for (uint32_t u = 0; u < n; ++u) head[u + 1] = head[u] + deg[u];
            std::vector<uint32_t> adj(head[n]);
            std::vector<uint32_t> cursor = head;
            for (const auto& [u, v] : edges) {
                if (u != v) {
                    adj[cursor[u]++] = v;
                }
            }

            // Iterative Tarjan SCC (outputs SCCs 0..num_sccs-1 in reverse topological order).
            static constexpr uint32_t kUnvisited = ~uint32_t{0};
            std::vector<uint32_t> disc(n, kUnvisited);
            std::vector<uint32_t> low(n, 0);
            std::vector<uint8_t> on_stack(n, 0);
            std::vector<uint32_t> comp(n, kUnvisited);
            std::vector<uint32_t> tarjan_stack;
            tarjan_stack.reserve(n);
            std::vector<std::pair<uint32_t, uint32_t>> call_stack;
            call_stack.reserve(n);

            std::vector<std::vector<uint32_t>> scc_members;
            std::vector<uint8_t> scc_cyclic;
            uint32_t timer = 0;

            for (uint32_t root = 0; root < n; ++root) {
                if (!active[root] || disc[root] != kUnvisited) continue;
                disc[root] = low[root] = timer++;
                tarjan_stack.push_back(root);
                on_stack[root] = 1;
                call_stack.emplace_back(root, head[root]);

                while (!call_stack.empty()) {
                    auto& [u, ei] = call_stack.back();
                    if (ei < head[u + 1]) {
                        uint32_t v = adj[ei++];
                        if (disc[v] == kUnvisited) {
                            disc[v] = low[v] = timer++;
                            tarjan_stack.push_back(v);
                            on_stack[v] = 1;
                            call_stack.emplace_back(v, head[v]);
                        } else if (on_stack[v]) {
                            if (disc[v] < low[u]) low[u] = disc[v];
                        }
                    } else {
                        uint32_t finished_u = u;
                        uint32_t finished_low = low[finished_u];
                        call_stack.pop_back();
                        if (!call_stack.empty()) {
                            uint32_t p = call_stack.back().first;
                            if (finished_low < low[p]) low[p] = finished_low;
                        }
                        if (finished_low == disc[finished_u]) {
                            uint32_t cid = static_cast<uint32_t>(scc_members.size());
                            scc_members.emplace_back();
                            auto& mem = scc_members.back();
                            uint8_t has_loop = 0;
                            while (true) {
                                uint32_t w = tarjan_stack.back();
                                tarjan_stack.pop_back();
                                on_stack[w] = 0;
                                comp[w] = cid;
                                mem.push_back(w);
                                has_loop |= self_loop[w];
                                if (w == finished_u) break;
                            }
                            if (mem.size() > 1) has_loop = 1;
                            scc_cyclic.push_back(has_loop);
                        }
                    }
                }
            }

            const uint32_t num_sccs = static_cast<uint32_t>(scc_members.size());
            if (num_sccs == 0) return;

            // Build deduplicated condensed DAG forward & reverse edge lists.
            std::vector<std::vector<uint32_t>> dag_fwd(num_sccs);
            std::vector<std::vector<uint32_t>> dag_rev(num_sccs);
            for (uint32_t c = 0; c < num_sccs; ++c) {
                auto& out = dag_fwd[c];
                for (uint32_t u : scc_members[c]) {
                    for (uint32_t ei = head[u]; ei < head[u + 1]; ++ei) {
                        uint32_t c2 = comp[adj[ei]];
                        if (c2 != c) out.push_back(c2);
                    }
                }
                if (out.size() > 1) {
                    std::sort(out.begin(), out.end());
                    out.erase(std::unique(out.begin(), out.end()), out.end());
                }
                for (uint32_t c2 : out) {
                    dag_rev[c2].push_back(c);
                }
            }

            // Reverse-topological 64-bit word bitwise-OR DP for forward reachability.
            std::vector<RoaringBitset> scc_fwd(num_sccs);
            for (uint32_t c = 0; c < num_sccs; ++c) {
                auto& bs = scc_fwd[c];
                const auto& mem = scc_members[c];
                bool include_self = false;
                if constexpr (mode == TcMode::Reflexive) {
                    include_self = true;
                } else if constexpr (mode == TcMode::Standard) {
                    include_self = (scc_cyclic[c] != 0);
                } else {
                    include_self = (mem.size() > 1);
                }
                if (include_self) {
                    for (uint32_t w : mem) bs.insert(w);
                }
                for (uint32_t c2 : dag_fwd[c]) {
                    bs.or_with(scc_fwd[c2]);
                    if constexpr (mode != TcMode::Reflexive) {
                        if (scc_members[c2].size() == 1 && !scc_cyclic[c2]) {
                            bs.insert(scc_members[c2][0]);
                        }
                    }
                }
            }
            for (uint32_t c = 0; c < num_sccs; ++c) {
                const auto& mem = scc_members[c];
                for (std::size_t i = 0; i < mem.size(); ++i) {
                    uint32_t u = mem[i];
                    if (i + 1 == mem.size()) {
                        delta_fwd_[u] = std::move(scc_fwd[c]);
                    } else {
                        delta_fwd_[u] = scc_fwd[c];
                    }
                    if constexpr (mode == TcMode::AntiReflexive) {
                        delta_fwd_[u].erase(u);
                    }
                    std::size_t cnt = delta_fwd_[u].count();
                    if (cnt != 0) {
                        delta_count_ += cnt;
                        in_delta_row_[u] = 1;
                        active_delta_rows_.push_back(u);
                    }
                }
            }

            // Forward-topological 64-bit word bitwise-OR DP for reverse reachability.
            std::vector<RoaringBitset> scc_rev(num_sccs);
            for (uint32_t ci = num_sccs; ci > 0; --ci) {
                uint32_t c = ci - 1;
                auto& bs = scc_rev[c];
                const auto& mem = scc_members[c];
                bool include_self = false;
                if constexpr (mode == TcMode::Reflexive) {
                    include_self = true;
                } else if constexpr (mode == TcMode::Standard) {
                    include_self = (scc_cyclic[c] != 0);
                } else {
                    include_self = (mem.size() > 1);
                }
                if (include_self) {
                    for (uint32_t w : mem) bs.insert(w);
                }
                for (uint32_t c1 : dag_rev[c]) {
                    bs.or_with(scc_rev[c1]);
                    if constexpr (mode != TcMode::Reflexive) {
                        if (scc_members[c1].size() == 1 && !scc_cyclic[c1]) {
                            bs.insert(scc_members[c1][0]);
                        }
                    }
                }
            }
            for (uint32_t c = 0; c < num_sccs; ++c) {
                const auto& mem = scc_members[c];
                for (std::size_t i = 0; i < mem.size(); ++i) {
                    uint32_t v = mem[i];
                    if (i + 1 == mem.size()) {
                        delta_rev_[v] = std::move(scc_rev[c]);
                    } else {
                        delta_rev_[v] = scc_rev[c];
                    }
                    if constexpr (mode == TcMode::AntiReflexive) {
                        delta_rev_[v].erase(v);
                    }
                    if (!delta_rev_[v].empty()) {
                        in_delta_col_[v] = 1;
                        active_delta_cols_.push_back(v);
                    }
                }
            }
        }

        uint32_t intern(const T& v) {
            if (const uint32_t* existing = val_to_id_.get_ptr(v)) {
                return *existing;
            }
            uint32_t id = static_cast<uint32_t>(id_to_val_.size());
            id_to_val_.push_back(v);
            val_to_id_.emplace(v, id);
            total_fwd_.emplace_back();
            total_rev_.emplace_back();
            delta_fwd_.emplace_back();
            delta_rev_.emplace_back();
            in_delta_row_.push_back(0);
            in_delta_col_.push_back(0);
            return id;
        }

        void fold_delta_into_total() {
            if (delta_count_ == 0) return;
            if (total_count_ == 0) {
                // O(1) swap when total is empty!
                std::swap(total_fwd_, delta_fwd_);
                std::swap(total_rev_, delta_rev_);
                for (uint32_t u : active_delta_rows_) in_delta_row_[u] = 0;
                for (uint32_t v : active_delta_cols_) in_delta_col_[v] = 0;
                active_delta_rows_.clear();
                active_delta_cols_.clear();
                total_count_ = delta_count_;
                delta_count_ = 0;
                return;
            }
            for (uint32_t u : active_delta_rows_) {
                total_fwd_[u].or_with(delta_fwd_[u]);
                delta_fwd_[u].clear();
                in_delta_row_[u] = 0;
            }
            for (uint32_t v : active_delta_cols_) {
                total_rev_[v].or_with(delta_rev_[v]);
                delta_rev_[v].clear();
                in_delta_col_[v] = 0;
            }
            active_delta_rows_.clear();
            active_delta_cols_.clear();
            total_count_ += delta_count_;
            delta_count_ = 0;
        }

        void drain_shards() {
            if constexpr (Parallel) {
                for (auto& sh : shards_) {
                    std::lock_guard<std::mutex> lk(sh.mtx);
                    for (const auto& t : sh.buf) {
                        (void)insert(t);
                    }
                    sh.buf.clear();
                }
            }
        }

        detail::ByodsMap<T, uint32_t> val_to_id_;
        std::vector<T> id_to_val_;
        std::vector<RoaringBitset> total_fwd_;
        std::vector<RoaringBitset> total_rev_;
        std::vector<RoaringBitset> delta_fwd_;
        std::vector<RoaringBitset> delta_rev_;
        std::vector<uint32_t> active_delta_rows_;
        std::vector<uint32_t> active_delta_cols_;
        std::vector<uint8_t> in_delta_row_;
        std::vector<uint8_t> in_delta_col_;
        std::vector<std::pair<uint32_t, uint32_t>> new_edges_;
        std::size_t total_count_ = 0;
        std::size_t delta_count_ = 0;
        std::conditional_t<Parallel, std::array<Shard, num_shards>, std::tuple<>> shards_{};
    };
};

} // namespace lattix::byods
