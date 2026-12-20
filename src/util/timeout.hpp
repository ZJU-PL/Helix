#pragma once

#include <chrono>
#include <cstdint>

namespace smtinterpol {

class TerminationRequest {
public:
    virtual ~TerminationRequest() = default;
    virtual bool is_termination_requested() const = 0;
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
    void request_cancel() noexcept { cancelled_ = true; }
    void reset_cancel() noexcept { cancelled_ = false; }

    bool is_termination_requested() const override {
        if (cancelled_) return true;
        if (has_timeout_ && std::chrono::steady_clock::now() >= deadline_) {
            return true;
        }
        return false;
    }

private:
    bool has_timeout_ = false;
    bool cancelled_ = false;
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

} // namespace smtinterpol
