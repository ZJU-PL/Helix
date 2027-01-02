#pragma once

#include <algorithm>
#include <array>
#include <atomic>
#include <concepts>
#include <condition_variable>
#include <cstddef>
#include <cstdlib>
#include <deque>
#include <exception>
#include <functional>
#include <memory>
#include <mutex>
#include <thread>
#include <utility>
#include <vector>

namespace lattix {

// Sentinel worker ID indicating guaranteed single-threaded execution (serial fast path).
inline constexpr size_t kSerialWorkerId = static_cast<size_t>(-1);

namespace detail {

[[nodiscard]] inline size_t resolve_default_num_threads() noexcept {
    if (const char* env = std::getenv("LATTIX_NUM_THREADS")) {
        char* end = nullptr;
        long val = std::strtol(env, &end, 10);
        if (end != env && val > 0 && val <= 1024) {
            return static_cast<size_t>(val);
        }
    }
    unsigned hw = std::thread::hardware_concurrency();
    return hw > 0 ? static_cast<size_t>(hw) : 1;
}

inline void cpu_pause() noexcept {
#if defined(__aarch64__) || defined(__ARM_ARCH)
    asm volatile("yield" ::: "memory");
#elif defined(__x86_64__) || defined(_M_X64) || defined(__i386__)
    __builtin_ia32_pause();
#else
    std::this_thread::yield();
#endif
}

} // namespace detail

// Lightweight work-stealing thread pool with:
//   1. Lock-free, zero-allocation generation-dispatched fast path for top-level
//      `parallel_for` / `parallel_for_chunks` (sub-microsecond barrier latency).
//   2. Work-stealing caller-helping fallback queue so nested `parallel_for`
//      calls never deadlock.
class ThreadPool {
public:
    using Task = std::function<void(size_t worker_id)>;

    explicit ThreadPool(size_t num_threads = detail::resolve_default_num_threads())
        : num_threads_(std::max<size_t>(1, num_threads)),
          queues_(num_threads_) {
        // Worker 0 is the caller-participation slot; spawn num_threads_ - 1 background workers
        // (ids 1 .. num_threads_ - 1).
        workers_.reserve(num_threads_ > 1 ? num_threads_ - 1 : 0);
        for (size_t id = 1; id < num_threads_; ++id) {
            workers_.emplace_back([this, id]() { worker_loop(id); });
        }
    }

    ~ThreadPool() noexcept {
        {
            std::lock_guard<std::mutex> lk(wake_mu_);
            stop_.store(true, std::memory_order_seq_cst);
        }
        wake_cv_.notify_all();
        for (auto& t : workers_) {
            if (t.joinable()) {
                t.join();
            }
        }
    }

    ThreadPool(const ThreadPool&) = delete;
    ThreadPool& operator=(const ThreadPool&) = delete;

    [[nodiscard]] static ThreadPool& global() {
        static ThreadPool instance(detail::resolve_default_num_threads());
        return instance;
    }

    [[nodiscard]] size_t num_threads() const noexcept { return num_threads_; }

    [[nodiscard]] static size_t current_worker_id() noexcept {
        return tls_worker_id_;
    }

    [[nodiscard]] static bool is_parallel_context() noexcept {
        return tls_in_flat_job_ || tls_worker_id_ != 0;
    }

    // Parallel chunked loop: invokes `fn(worker_id, chunk_begin, chunk_end)`
    // or `fn(chunk_begin, chunk_end)`.
    template <typename Fn>
    void parallel_for_chunks(size_t begin, size_t end, Fn&& fn, size_t min_grain = 1) {
        if (begin >= end) return;
        const size_t total = end - begin;
        if (num_threads_ <= 1 || total <= min_grain) {
            invoke_chunk(fn, resolve_caller_worker_id(), begin, end);
            return;
        }

        // Oversubscribe chunks moderately (4x workers) for dynamic load balancing.
        const size_t desired_chunks = std::min(total / std::max<size_t>(1, min_grain),
                                               num_threads_ * 4);
        const size_t num_chunks = std::max<size_t>(1, desired_chunks);
        if (num_chunks <= 1) {
            invoke_chunk(fn, resolve_caller_worker_id(), begin, end);
            return;
        }

        const size_t base_chunk = total / num_chunks;
        const size_t rem = total % num_chunks;

        // Fast path: zero heap allocations & zero per-chunk mutex locks for top-level calls.
        if (!tls_in_flat_job_ && !flat_job_busy_.exchange(true, std::memory_order_acquire)) {
            using FnRef = std::remove_reference_t<Fn>;
            auto thunk = [](void* ctx, size_t wid, size_t cb, size_t ce) {
                invoke_chunk(*static_cast<FnRef*>(ctx), wid, cb, ce);
            };

            flat_job_.run_chunk = thunk;
            flat_job_.ctx = const_cast<void*>(static_cast<const void*>(std::addressof(fn)));
            flat_job_.begin = begin;
            flat_job_.num_chunks = num_chunks;
            flat_job_.base_chunk = base_chunk;
            flat_job_.rem = rem;
            flat_job_.first_error = nullptr;
            flat_job_.next_chunk.store(0, std::memory_order_relaxed);
            flat_job_.open.store(true, std::memory_order_seq_cst);

            if (sleeping_workers_.load(std::memory_order_seq_cst) > 0) {
                std::lock_guard<std::mutex> lk(wake_mu_);
                wake_cv_.notify_all();
            }

            const size_t caller_id = resolve_caller_worker_id();
            {
                FlatJobGuard guard;
                execute_flat_chunks(caller_id);
            }

            // Close the job and wait until every participating worker exits safely.
            flat_job_.open.store(false, std::memory_order_seq_cst);
            while (flat_job_.in_flight.load(std::memory_order_seq_cst) > 0) {
                if (!run_one_task(caller_id)) {
                    detail::cpu_pause();
                }
            }

            std::exception_ptr err = flat_job_.first_error;
            flat_job_.first_error = nullptr;
            flat_job_busy_.store(false, std::memory_order_release);

            if (err) {
                std::rethrow_exception(err);
            }
            return;
        }

        // Nested / concurrent fallback path using work-stealing deques (deadlock-free).
        std::atomic<size_t> remaining{num_chunks};
        std::mutex err_mu;
        std::exception_ptr first_error = nullptr;

        size_t cur = begin;
        for (size_t c = 0; c < num_chunks; ++c) {
            const size_t len = base_chunk + (c < rem ? 1 : 0);
            const size_t c_begin = cur;
            const size_t c_end = cur + len;
            cur = c_end;

            const size_t target_q = c % num_threads_;
            push_task(target_q, [&, c_begin, c_end](size_t wid) {
                try {
                    invoke_chunk(fn, wid, c_begin, c_end);
                } catch (...) {
                    std::lock_guard<std::mutex> lk(err_mu);
                    if (!first_error) {
                        first_error = std::current_exception();
                    }
                }
                remaining.fetch_sub(1, std::memory_order_release);
            });
        }

        if (sleeping_workers_.load(std::memory_order_seq_cst) > 0) {
            std::lock_guard<std::mutex> lk(wake_mu_);
            wake_cv_.notify_all();
        }

        const size_t caller_id = resolve_caller_worker_id();
        while (remaining.load(std::memory_order_acquire) > 0) {
            if (!run_one_task(caller_id)) {
                detail::cpu_pause();
            }
        }

        if (first_error) {
            std::rethrow_exception(first_error);
        }
    }

    // Parallel element loop: invokes `fn(worker_id, i)` or `fn(i)` for i in [begin, end).
    template <typename Fn>
    void parallel_for(size_t begin, size_t end, Fn&& fn, size_t grain_size = 1) {
        parallel_for_chunks(
            begin,
            end,
            [&fn](size_t wid, size_t c_begin, size_t c_end) {
                for (size_t i = c_begin; i < c_end; ++i) {
                    if constexpr (std::invocable<Fn&, size_t, size_t>) {
                        fn(wid, i);
                    } else {
                        fn(i);
                    }
                }
            },
            grain_size);
    }

    // Inter-rule parallelism: runs an arbitrary set of independent callables concurrently.
    template <typename... Fns>
    void parallel_invoke(Fns&&... fns) {
        constexpr size_t N = sizeof...(Fns);
        if constexpr (N == 0) {
            return;
        } else if constexpr (N == 1) {
            (fns(), ...);
        } else {
            if (num_threads_ <= 1) {
                (fns(), ...);
                return;
            }
            std::array<std::function<void()>, N> tasks{std::forward<Fns>(fns)...};
            parallel_for(0, N, [&](size_t i) { tasks[i](); }, 1);
        }
    }

private:
    struct alignas(64) WorkQueue {
        std::mutex mu;
        std::deque<Task> deque;
    };

    struct alignas(64) FlatJob {
        void (*run_chunk)(void*, size_t, size_t, size_t) = nullptr;
        void* ctx = nullptr;
        size_t begin = 0;
        size_t num_chunks = 0;
        size_t base_chunk = 0;
        size_t rem = 0;
        alignas(64) std::atomic<size_t> next_chunk{0};
        alignas(64) std::atomic<bool> open{false};
        alignas(64) std::atomic<size_t> in_flight{0};
        std::mutex err_mu;
        std::exception_ptr first_error = nullptr;
    };

    struct FlatJobGuard {
        bool prev;
        FlatJobGuard() noexcept : prev(tls_in_flat_job_) { tls_in_flat_job_ = true; }
        ~FlatJobGuard() noexcept { tls_in_flat_job_ = prev; }
    };

    template <typename Fn>
    static void invoke_chunk(Fn& fn, size_t wid, size_t c_begin, size_t c_end) {
        if constexpr (std::invocable<Fn&, size_t, size_t, size_t>) {
            fn(wid, c_begin, c_end);
        } else {
            fn(c_begin, c_end);
        }
    }

    [[nodiscard]] size_t resolve_caller_worker_id() const noexcept {
        size_t id = tls_worker_id_;
        return (id < num_threads_) ? id : 0;
    }

    bool execute_flat_chunks(size_t wid) noexcept {
        bool did_work = false;
        const size_t nchunks = flat_job_.num_chunks;
        const size_t base = flat_job_.base_chunk;
        const size_t rem = flat_job_.rem;
        const size_t start = flat_job_.begin;
        auto* fn = flat_job_.run_chunk;
        void* ctx = flat_job_.ctx;

        while (true) {
            const size_t c = flat_job_.next_chunk.fetch_add(1, std::memory_order_relaxed);
            if (c >= nchunks) break;
            did_work = true;
            const size_t c_begin = start + c * base + (c < rem ? c : rem);
            const size_t c_end = c_begin + base + (c < rem ? 1 : 0);
            try {
                fn(ctx, wid, c_begin, c_end);
            } catch (...) {
                std::lock_guard<std::mutex> lk(flat_job_.err_mu);
                if (!flat_job_.first_error) {
                    flat_job_.first_error = std::current_exception();
                }
            }
        }
        return did_work;
    }

    bool try_run_flat_job(size_t worker_id) noexcept {
        if (!flat_job_.open.load(std::memory_order_acquire)) return false;
        flat_job_.in_flight.fetch_add(1, std::memory_order_seq_cst);
        if (!flat_job_.open.load(std::memory_order_seq_cst)) {
            flat_job_.in_flight.fetch_sub(1, std::memory_order_release);
            return false;
        }
        bool did_work = false;
        {
            FlatJobGuard guard;
            did_work = execute_flat_chunks(worker_id);
        }
        flat_job_.in_flight.fetch_sub(1, std::memory_order_release);
        return did_work;
    }

    void push_task(size_t queue_idx, Task task) {
        {
            std::lock_guard<std::mutex> lk(queues_[queue_idx].mu);
            queues_[queue_idx].deque.push_back(std::move(task));
        }
        pending_tasks_.fetch_add(1, std::memory_order_seq_cst);
    }

    bool pop_local(size_t id, Task& out) {
        std::lock_guard<std::mutex> lk(queues_[id].mu);
        if (queues_[id].deque.empty()) return false;
        out = std::move(queues_[id].deque.back());
        queues_[id].deque.pop_back();
        pending_tasks_.fetch_sub(1, std::memory_order_relaxed);
        return true;
    }

    bool steal_other(size_t self_id, Task& out) {
        for (size_t offset = 1; offset < num_threads_; ++offset) {
            size_t victim = (self_id + offset) % num_threads_;
            std::unique_lock<std::mutex> lk(queues_[victim].mu, std::try_to_lock);
            if (!lk.owns_lock() || queues_[victim].deque.empty()) continue;
            out = std::move(queues_[victim].deque.front());
            queues_[victim].deque.pop_front();
            pending_tasks_.fetch_sub(1, std::memory_order_relaxed);
            return true;
        }
        return false;
    }

    bool run_one_task(size_t worker_id) {
        Task task;
        if (pop_local(worker_id, task) || steal_other(worker_id, task)) {
            const size_t prev_id = tls_worker_id_;
            tls_worker_id_ = worker_id;
            try {
                task(worker_id);
            } catch (...) {
                tls_worker_id_ = prev_id;
                throw;
            }
            tls_worker_id_ = prev_id;
            return true;
        }
        return false;
    }

    void worker_loop(size_t worker_id) {
        tls_worker_id_ = worker_id;
        constexpr uint32_t kSpinLimit = 1500;
        uint32_t idle_spins = 0;

        while (true) {
            if (try_run_flat_job(worker_id) || run_one_task(worker_id)) {
                idle_spins = 0;
                continue;
            }
            if (stop_.load(std::memory_order_acquire)) {
                return;
            }
            if (idle_spins < kSpinLimit) {
                ++idle_spins;
                detail::cpu_pause();
                continue;
            }

            sleeping_workers_.fetch_add(1, std::memory_order_seq_cst);
            if (!stop_.load(std::memory_order_seq_cst) &&
                !flat_job_.open.load(std::memory_order_seq_cst) &&
                pending_tasks_.load(std::memory_order_seq_cst) == 0) {
                std::unique_lock<std::mutex> lk(wake_mu_);
                wake_cv_.wait(lk, [this]() {
                    return stop_.load(std::memory_order_acquire) ||
                           flat_job_.open.load(std::memory_order_acquire) ||
                           pending_tasks_.load(std::memory_order_acquire) > 0;
                });
            }
            sleeping_workers_.fetch_sub(1, std::memory_order_relaxed);
            idle_spins = 0;

            if (stop_.load(std::memory_order_acquire) &&
                pending_tasks_.load(std::memory_order_acquire) == 0) {
                return;
            }
        }
    }

    size_t num_threads_;
    std::vector<WorkQueue> queues_;
    std::vector<std::thread> workers_;
    alignas(64) std::atomic<bool> flat_job_busy_{false};
    FlatJob flat_job_;
    alignas(64) std::atomic<size_t> pending_tasks_{0};
    alignas(64) std::atomic<size_t> sleeping_workers_{0};
    alignas(64) std::atomic<bool> stop_{false};
    std::mutex wake_mu_;
    std::condition_variable wake_cv_;

    inline static thread_local size_t tls_worker_id_ = 0;
    inline static thread_local bool tls_in_flat_job_ = false;
};

} // namespace lattix
