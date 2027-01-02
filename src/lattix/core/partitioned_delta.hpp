#pragma once

#include "lattix/core/flat_hash.hpp"
#include "lattix/core/hash.hpp"
#include "lattix/core/rel_index.hpp"
#include "lattix/core/thread_pool.hpp"
#include "lattix/lattice/lattice.hpp"

#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <cstddef>
#include <utility>
#include <vector>

namespace lattix {

// ============================================================================
// PartitionedDelta<Tuple, NumPartitions, Hasher>
// Lock-free thread-local radix-partitioned buffer for parallel Datalog/Lattice
// evaluation:
//   - During rule evaluation, worker `w` appends tuples to `buckets_[w][part]`
//     with ZERO locks and ZERO atomics (cache-line padded per worker).
//   - At iteration barrier, partition `p` is merged exclusively by ONE worker
//     across all `w in [0, num_workers)` into `shard[p]`.
// ============================================================================
template <typename Tuple, size_t NumPartitions = 64, typename Hasher = TupleHash>
class PartitionedDelta {
public:
    static_assert((NumPartitions & (NumPartitions - 1)) == 0 && NumPartitions > 0,
                  "NumPartitions must be a power of two");

    using value_type = Tuple;
    static constexpr size_t kNumPartitions = NumPartitions;
    // SwissTable h2_tag occupies the top 7 bits [57..63] on 64-bit platforms, and h1_index
    // uses the low bits [0..k). Placing partition bits right below h2_tag ([57-log2(P)..56])
    // keeps partition selection 100% disjoint from both h1_index and h2_tag!
    static constexpr unsigned kPartShift =
        (NumPartitions == 1)
            ? 0u
            : static_cast<unsigned>(
                  (sizeof(size_t) >= 8 ? 57u : 25u) - std::countr_zero(NumPartitions));

    [[nodiscard]] static constexpr size_t partition_of_hash(size_t hash) noexcept {
        if constexpr (NumPartitions == 1) {
            return 0;
        } else {
            return (hash >> kPartShift) & (NumPartitions - 1);
        }
    }

    explicit PartitionedDelta(size_t num_workers = ThreadPool::global().num_threads())
        : workers_(std::max<size_t>(1, num_workers)) {}

    void reset_workers(size_t num_workers) {
        workers_.assign(std::max<size_t>(1, num_workers), WorkerBuckets{});
        has_any_.store(false, std::memory_order_relaxed);
    }

    [[nodiscard]] size_t num_workers() const noexcept { return workers_.size(); }
    [[nodiscard]] static constexpr size_t num_partitions() noexcept { return NumPartitions; }

    [[nodiscard]] bool has_any() const noexcept {
        return has_any_.load(std::memory_order_acquire);
    }

    void mark_drained() noexcept {
        has_any_.store(false, std::memory_order_relaxed);
    }

    // Lock-free worker-local push partitioned by Hasher{}(t).
    void push(size_t worker_id, const Tuple& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        const size_t part = partition_of_hash(hasher_(t));
        workers_[wid].buckets[part].push_back(t);
        note_push();
    }

    void push(size_t worker_id, Tuple&& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        const size_t part = partition_of_hash(hasher_(t));
        workers_[wid].buckets[part].push_back(std::move(t));
        note_push();
    }

    template <typename... Args>
    void emplace(size_t worker_id, Args&&... args) {
        Tuple t(std::forward<Args>(args)...);
        push(worker_id, std::move(t));
    }

    // Lock-free push with caller-provided partition hash (e.g., key columns only).
    void push_with_hash(size_t worker_id, size_t key_hash, const Tuple& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        const size_t part = partition_of_hash(key_hash);
        workers_[wid].buckets[part].push_back(t);
        note_push();
    }

    void push_with_hash(size_t worker_id, size_t key_hash, Tuple&& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        const size_t part = partition_of_hash(key_hash);
        workers_[wid].buckets[part].push_back(std::move(t));
        note_push();
    }

    // Lock-free push directly to an already-computed partition index.
    void push_to_part(size_t worker_id, size_t part, const Tuple& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        workers_[wid].buckets[part].push_back(t);
        note_push();
    }

    void push_to_part(size_t worker_id, size_t part, Tuple&& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        workers_[wid].buckets[part].push_back(std::move(t));
        note_push();
    }

    // Lock-free push returning the resulting worker-local bucket size (for bounded batch spills).
    [[nodiscard]] size_t push_to_part_counted(size_t worker_id, size_t part, const Tuple& t) {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        auto& vec = workers_[wid].buckets[part];
        vec.push_back(t);
        note_push();
        return vec.size();
    }

    [[nodiscard]] std::vector<Tuple>& worker_bucket(size_t worker_id, size_t part) noexcept {
        const size_t wid = worker_id < workers_.size() ? worker_id : (worker_id % workers_.size());
        return workers_[wid].buckets[part];
    }

    // Visits every bucket belonging to partition `part` across all workers (mutable for moves)
    // and clears those buckets afterward.
    template <typename Fn>
    void drain_partition(size_t part, Fn&& fn) {
        assert(part < NumPartitions);
        for (auto& wb : workers_) {
            auto& vec = wb.buckets[part];
            if (!vec.empty()) {
                for (auto& elem : vec) {
                    fn(elem);
                }
                if (vec.capacity() > 8192) {
                    std::vector<Tuple>{}.swap(vec);
                } else {
                    vec.clear();
                }
            }
        }
    }

    // Parallel partition sweep: executes `fn(size_t part)` exclusively for each p in [0, P).
    template <typename Fn>
    void parallel_for_each_partition(ThreadPool& pool, Fn&& fn) {
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            fn(part);
        }, 1);
    }

    void clear() noexcept {
        if (!has_any_.load(std::memory_order_acquire)) return;
        for (auto& wb : workers_) {
            for (auto& b : wb.buckets) {
                b.clear();
            }
        }
        has_any_.store(false, std::memory_order_relaxed);
    }

    [[nodiscard]] size_t total_size() const noexcept {
        if (!has_any_.load(std::memory_order_acquire)) return 0;
        size_t n = 0;
        for (const auto& wb : workers_) {
            for (const auto& b : wb.buckets) {
                n += b.size();
            }
        }
        if (n == 0) {
            has_any_.store(false, std::memory_order_relaxed);
        }
        return n;
    }

    [[nodiscard]] bool empty() const noexcept {
        if (!has_any_.load(std::memory_order_acquire)) return true;
        for (const auto& wb : workers_) {
            for (const auto& b : wb.buckets) {
                if (!b.empty()) return false;
            }
        }
        has_any_.store(false, std::memory_order_relaxed);
        return true;
    }

private:
    void note_push() noexcept {
        if (!has_any_.load(std::memory_order_relaxed)) {
            has_any_.store(true, std::memory_order_relaxed);
        }
    }

    struct alignas(64) WorkerBuckets {
        std::array<std::vector<Tuple>, NumPartitions> buckets{};
    };

    std::vector<WorkerBuckets> workers_;
    alignas(64) mutable std::atomic<bool> has_any_{false};
    [[no_unique_address]] Hasher hasher_{};
};

// ============================================================================
// PartitionedRelation<Tuple, NumPartitions, Hasher>
// Lock-free partitioned semi-naive relation container (normal relations).
// ============================================================================
template <typename Tuple, size_t NumPartitions = 64, typename Hasher = TupleHash>
class PartitionedRelation {
public:
    static_assert((NumPartitions & (NumPartitions - 1)) == 0 && NumPartitions > 0);

    using value_type = Tuple;
    static constexpr size_t kNumPartitions = NumPartitions;

    explicit PartitionedRelation(size_t num_workers = ThreadPool::global().num_threads())
        : pending_(num_workers) {}

    // Lock-free parallel insertion during rule evaluation.
    void insert_new(size_t worker_id, const Tuple& t) {
        pending_.push(worker_id, t);
    }

    void insert_new(size_t worker_id, Tuple&& t) {
        pending_.push(worker_id, std::move(t));
    }

    void insert_serial(const Tuple& t) {
        pending_.push(0, t);
    }

    void insert_serial(Tuple&& t) {
        pending_.push(0, std::move(t));
    }

    // Parallel shard merge at SCC iteration barrier:
    //   1. Folds current `delta` into `total` (already inserted into `total` upon promotion).
    //   2. Drains `pending_` partition `p` exclusively into `shards_[p].total` and `shards_[p].delta`.
    // Returns true iff at least one genuinely new tuple was promoted to `delta`.
    [[nodiscard]] bool merge_new_into_delta(ThreadPool& pool = ThreadPool::global()) {
        std::atomic<bool> any_new{false};
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            Shard& sh = shards_[part];
            sh.delta.clear();
            pending_.drain_partition(part, [&](Tuple& t) {
                if (sh.total.insert(t).second) {
                    sh.delta.push_back(std::move(t));
                }
            });
            if (!sh.delta.empty()) {
                any_new.store(true, std::memory_order_relaxed);
            }
        }, 1);
        return any_new.load(std::memory_order_acquire);
    }

    // Seeds `delta` with all tuples currently in `total` (plus any `pending_`) at SCC entry.
    void prepare_scc(ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            Shard& sh = shards_[part];
            sh.delta.clear();
            pending_.drain_partition(part, [&](Tuple& t) {
                sh.total.insert(std::move(t));
            });
            sh.delta.reserve(sh.total.size());
            for (const auto& t : sh.total) {
                sh.delta.push_back(t);
            }
        }, 1);
    }

    // Finalizes pending tuples into `total` without maintaining `delta` (acyclic SCC / external load).
    void finalize_pending(ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            Shard& sh = shards_[part];
            sh.delta.clear();
            pending_.drain_partition(part, [&](Tuple& t) {
                sh.total.insert(std::move(t));
            });
        }, 1);
    }

    [[nodiscard]] bool contains(const Tuple& t) const noexcept {
        const size_t part = PartitionedDelta<Tuple, NumPartitions, Hasher>::partition_of_hash(hasher_(t));
        return shards_[part].total.contains(t);
    }

    [[nodiscard]] size_t total_size() const noexcept {
        size_t n = 0;
        for (const auto& sh : shards_) n += sh.total.size();
        return n;
    }

    [[nodiscard]] size_t delta_size() const noexcept {
        size_t n = 0;
        for (const auto& sh : shards_) n += sh.delta.size();
        return n;
    }

    [[nodiscard]] bool delta_empty() const noexcept {
        for (const auto& sh : shards_) {
            if (!sh.delta.empty()) return false;
        }
        return true;
    }

    template <typename Fn>
    void parallel_for_each_delta(ThreadPool& pool, Fn&& fn) const {
        pool.parallel_for(0, NumPartitions, [&](size_t wid, size_t part) {
            for (const auto& t : shards_[part].delta) {
                if constexpr (std::invocable<Fn&, size_t, const Tuple&>) {
                    fn(wid, t);
                } else {
                    fn(t);
                }
            }
        }, 1);
    }

    template <typename Fn>
    void parallel_for_each_total(ThreadPool& pool, Fn&& fn) const {
        pool.parallel_for(0, NumPartitions, [&](size_t wid, size_t part) {
            for (const auto& t : shards_[part].total) {
                if constexpr (std::invocable<Fn&, size_t, const Tuple&>) {
                    fn(wid, t);
                } else {
                    fn(t);
                }
            }
        }, 1);
    }

    template <typename Fn>
    void for_each_total(Fn&& fn) const {
        for (const auto& sh : shards_) {
            for (const auto& t : sh.total) {
                fn(t);
            }
        }
    }

    [[nodiscard]] std::vector<Tuple> to_vector() const {
        std::vector<Tuple> out;
        out.reserve(total_size());
        for_each_total([&](const Tuple& t) { out.push_back(t); });
        return out;
    }

    void clear() noexcept {
        pending_.clear();
        for (auto& sh : shards_) {
            sh.total.clear();
            sh.delta.clear();
        }
    }

private:
    struct alignas(64) Shard {
        FlatHashSet<Tuple, Hasher> total;
        std::vector<Tuple> delta;
    };

    std::array<Shard, NumPartitions> shards_{};
    PartitionedDelta<Tuple, NumPartitions, Hasher> pending_;
    [[no_unique_address]] Hasher hasher_{};
};

// ============================================================================
// PartitionedLatticeRelation<Key, LatVal, NumPartitions, KeyHasher>
// Lock-free partitioned semi-naive lattice relation:
//   - Radix-partitioned strictly by `Key` so every update to the same key lands
//     in the exact same shard `p`.
//   - Parallel barrier merge applies in-place `LatticeTraits<LatVal>::join_mut`
//     per shard with ZERO locks and emits each updated key ONCE into `delta`.
// ============================================================================
template <typename Key, Lattice LatVal, size_t NumPartitions = 64, typename KeyHasher = TupleHash>
class PartitionedLatticeRelation {
public:
    static_assert((NumPartitions & (NumPartitions - 1)) == 0 && NumPartitions > 0);

    using key_type = Key;
    using lattice_type = LatVal;
    using entry_type = std::pair<Key, LatVal>;
    static constexpr size_t kNumPartitions = NumPartitions;

private:
    struct PairKeyHasher {
        [[no_unique_address]] KeyHasher key_hasher{};
        [[nodiscard]] size_t operator()(const entry_type& e) const noexcept {
            return key_hasher(e.first);
        }
    };

    struct alignas(64) Shard {
        LatticeIndex<Key, LatVal, KeyHasher> total;
        FlatHashSet<Key, KeyHasher> dirty_keys;
        std::vector<entry_type> delta;
    };

    std::array<Shard, NumPartitions> shards_{};
    PartitionedDelta<entry_type, NumPartitions, PairKeyHasher> pending_;
    [[no_unique_address]] KeyHasher key_hasher_{};

public:
    explicit PartitionedLatticeRelation(size_t num_workers = ThreadPool::global().num_threads())
        : pending_(num_workers) {}

    // Lock-free parallel lattice insertion partitioned strictly by `key`.
    void insert_new(size_t worker_id, Key key, LatVal val) {
        const size_t h = key_hasher_(key);
        pending_.push_with_hash(worker_id, h, entry_type(std::move(key), std::move(val)));
    }

    void insert_serial(Key key, LatVal val) {
        insert_new(0, std::move(key), std::move(val));
    }

    // Parallel barrier merge: joins all pending updates for shard `p` into `total`
    // in-place and emits deduplicated `(key, final_joined_val)` pairs into `delta`.
    [[nodiscard]] bool merge_new_into_delta(ThreadPool& pool = ThreadPool::global()) {
        std::atomic<bool> any_changed{false};
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            Shard& sh = shards_[part];
            sh.delta.clear();
            sh.dirty_keys.clear();
            pending_.drain_partition(part, [&](entry_type& e) {
                if (sh.total.join_insert(e.first, std::move(e.second))) {
                    sh.dirty_keys.insert(e.first);
                }
            });
            if (!sh.dirty_keys.empty()) {
                sh.delta.reserve(sh.dirty_keys.size());
                for (const auto& k : sh.dirty_keys) {
                    const LatVal* v = sh.total.get(k);
                    assert(v != nullptr);
                    sh.delta.emplace_back(k, *v);
                }
                sh.dirty_keys.clear();
                any_changed.store(true, std::memory_order_relaxed);
            }
        }, 1);
        return any_changed.load(std::memory_order_acquire);
    }

    void prepare_scc(ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            Shard& sh = shards_[part];
            sh.delta.clear();
            pending_.drain_partition(part, [&](entry_type& e) {
                (void)sh.total.join_insert(std::move(e.first), std::move(e.second));
            });
            sh.delta.reserve(sh.total.size());
            for (const auto& [k, v] : sh.total) {
                sh.delta.emplace_back(k, v);
            }
        }, 1);
    }

    void finalize_pending(ThreadPool& pool = ThreadPool::global()) {
        pool.parallel_for(0, NumPartitions, [&](size_t part) {
            Shard& sh = shards_[part];
            sh.delta.clear();
            pending_.drain_partition(part, [&](entry_type& e) {
                (void)sh.total.join_insert(std::move(e.first), std::move(e.second));
            });
        }, 1);
    }

    [[nodiscard]] const LatVal* get(const Key& k) const noexcept {
        const size_t part = PartitionedDelta<entry_type, NumPartitions, PairKeyHasher>::partition_of_hash(
            key_hasher_(k));
        return shards_[part].total.get(k);
    }

    [[nodiscard]] bool contains(const Key& k) const noexcept {
        return get(k) != nullptr;
    }

    [[nodiscard]] size_t total_size() const noexcept {
        size_t n = 0;
        for (const auto& sh : shards_) n += sh.total.size();
        return n;
    }

    [[nodiscard]] size_t delta_size() const noexcept {
        size_t n = 0;
        for (const auto& sh : shards_) n += sh.delta.size();
        return n;
    }

    [[nodiscard]] bool delta_empty() const noexcept {
        for (const auto& sh : shards_) {
            if (!sh.delta.empty()) return false;
        }
        return true;
    }

    template <typename Fn>
    void parallel_for_each_delta(ThreadPool& pool, Fn&& fn) const {
        pool.parallel_for(0, NumPartitions, [&](size_t wid, size_t part) {
            for (const auto& [k, v] : shards_[part].delta) {
                if constexpr (std::invocable<Fn&, size_t, const Key&, const LatVal&>) {
                    fn(wid, k, v);
                } else {
                    fn(k, v);
                }
            }
        }, 1);
    }

    template <typename Fn>
    void parallel_for_each_total(ThreadPool& pool, Fn&& fn) const {
        pool.parallel_for(0, NumPartitions, [&](size_t wid, size_t part) {
            for (const auto& [k, v] : shards_[part].total) {
                if constexpr (std::invocable<Fn&, size_t, const Key&, const LatVal&>) {
                    fn(wid, k, v);
                } else {
                    fn(k, v);
                }
            }
        }, 1);
    }

    template <typename Fn>
    void for_each_total(Fn&& fn) const {
        for (const auto& sh : shards_) {
            for (const auto& [k, v] : sh.total) {
                fn(k, v);
            }
        }
    }

    [[nodiscard]] std::vector<entry_type> to_vector() const {
        std::vector<entry_type> out;
        out.reserve(total_size());
        for_each_total([&](const Key& k, const LatVal& v) { out.emplace_back(k, v); });
        return out;
    }

    void clear() noexcept {
        pending_.clear();
        for (auto& sh : shards_) {
            sh.total.clear();
            sh.dirty_keys.clear();
            sh.delta.clear();
        }
    }
};

} // namespace lattix
