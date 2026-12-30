#pragma once

#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdint>

namespace helix {

class TerminationRequest {
public:
    virtual ~TerminationRequest() = default;
    virtual bool is_termination_requested() const = 0;
    virtual bool is_cancelled() const noexcept { return false; }
};

class TimeoutHandler : public TerminationRequest {
public:
    TimeoutHandler() = default;

    void set_timeout_ms(int64_t ms) noexcept {
        if (ms <= 0) {
            has_timeout_ = false;
        } else {
            has_timeout_ = true;
            deadline_ = std::chrono::steady_clock::now() + std::chrono::milliseconds(ms);
        }
    }

    void clear_timeout() noexcept { has_timeout_ = false; }
    void request_cancel() noexcept { cancelled_.store(true, std::memory_order_relaxed); }
    void reset_cancel() noexcept { cancelled_.store(false, std::memory_order_relaxed); }

    void set_external_flags(const volatile std::sig_atomic_t* cancel_flag,
                            const volatile std::sig_atomic_t* timeout_flag) noexcept {
        external_cancel_ = cancel_flag;
        external_timeout_ = timeout_flag;
    }

    bool is_cancelled() const noexcept override {
        if (cancelled_.load(std::memory_order_relaxed)) return true;
        return external_cancel_ && *external_cancel_ != 0;
    }

    bool is_external_timeout() const noexcept {
        return external_timeout_ && *external_timeout_ != 0;
    }

    bool is_termination_requested() const override {
        if (is_cancelled() || is_external_timeout()) return true;
        if (has_timeout_ && std::chrono::steady_clock::now() >= deadline_) {
            return true;
        }
        return false;
    }

    int64_t remaining_ms() const noexcept {
        if (!has_timeout_) return 0;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline_) return 1;
        auto diff = std::chrono::duration_cast<std::chrono::milliseconds>(deadline_ - now).count();
        return diff > 0 ? diff : 1;
    }

    bool has_timeout() const noexcept { return has_timeout_; }

    // Optional deterministic resource budget hooks (used by CHC slice/global budgets).
    virtual bool has_resource_limit() const noexcept { return false; }
    virtual uint64_t remaining_resource() const noexcept { return 0; }
    virtual void charge_resource(uint64_t /*amount*/) const noexcept {}

private:
    bool has_timeout_ = false;
    std::atomic<bool> cancelled_{false};
    const volatile std::sig_atomic_t* external_cancel_ = nullptr;
    const volatile std::sig_atomic_t* external_timeout_ = nullptr;
    std::chrono::steady_clock::time_point deadline_{};
};

class ResourceLimit : public TerminationRequest {
public:
    void set_limit(int64_t limit) noexcept {
        limit_ = limit;
        count_ = 0;
    }

    void reset() noexcept { count_ = 0; }
    void tick(int64_t amount = 1) noexcept { count_ += amount; }
    int64_t count() const noexcept { return count_; }
    int64_t limit() const noexcept { return limit_; }

    bool is_termination_requested() const override {
        return limit_ > 0 && count_ >= limit_;
    }

private:
    int64_t limit_ = 0;
    int64_t count_ = 0;
};

} // namespace helix
