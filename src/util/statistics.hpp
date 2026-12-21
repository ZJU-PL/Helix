#pragma once

#include <chrono>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace helix {

enum class TimerMode : uint8_t {
    WALL,     // std::chrono::steady_clock (high-resolution wall time)
    CPU_SELF, // getrusage(RUSAGE_SELF) user+sys time (fallback: steady_clock)
    CPU_ALL,  // getrusage(RUSAGE_SELF + RUSAGE_CHILDREN) user+sys time (fallback: steady_clock)
};

// Unified per-solver statistics registry inspired by veriT's statistics module.
// Holds counters, re-entrant timers (wall/CPU), and a phase state tracker without global state.
class StatsRegistry {
public:
    static constexpr uint32_t INVALID_ID = UINT32_MAX;

    StatsRegistry();

    void reset_values() noexcept;

    // Counters (64-bit signed, supports inc/add/set/max).
    uint32_t new_counter(std::string name, std::string desc = "");
    void inc(uint32_t id, int64_t delta = 1) noexcept;
    void set(uint32_t id, int64_t value) noexcept;
    void max_update(uint32_t id, int64_t value) noexcept;
    int64_t get_counter(uint32_t id) const noexcept;
    size_t num_counters() const noexcept { return counters_.size(); }

    // Timers (re-entrant: nested start/stop on the same timer id only measures the outermost span).
    uint32_t new_timer(std::string name, std::string desc = "", TimerMode mode = TimerMode::WALL);
    void start_timer(uint32_t id) noexcept;
    void stop_timer(uint32_t id) noexcept;
    double get_timer_seconds(uint32_t id) const noexcept;
    size_t num_timers() const noexcept { return timers_.size(); }

    // Phase state tracker: records transitions and accumulates elapsed wall time per state.
    struct StateTransition {
        uint32_t state_id = INVALID_ID;
        double timestamp_s = 0.0;
    };

    uint32_t new_state(std::string name);
    void enter_state(uint32_t state_id);
    uint32_t current_state() const noexcept { return current_state_; }
    double get_state_seconds(uint32_t state_id) const noexcept;
    uint64_t get_state_visits(uint32_t state_id) const noexcept;
    const std::vector<StateTransition>& state_transitions() const noexcept { return transitions_; }
    size_t num_states() const noexcept { return states_.size(); }

    // RAII timer guard.
    class ScopedTimer {
    public:
        ScopedTimer(StatsRegistry* reg, uint32_t id) noexcept : reg_(reg), id_(id) {
            if (reg_ && id_ != INVALID_ID) reg_->start_timer(id_);
        }
        ~ScopedTimer() {
            if (reg_ && id_ != INVALID_ID) reg_->stop_timer(id_);
        }
        ScopedTimer(const ScopedTimer&) = delete;
        ScopedTimer& operator=(const ScopedTimer&) = delete;
        ScopedTimer(ScopedTimer&& other) noexcept : reg_(other.reg_), id_(other.id_) {
            other.reg_ = nullptr;
            other.id_ = INVALID_ID;
        }
        ScopedTimer& operator=(ScopedTimer&&) = delete;

    private:
        StatsRegistry* reg_;
        uint32_t id_;
    };

    ScopedTimer scope_timer(uint32_t id) noexcept { return ScopedTimer(this, id); }

    // RAII state guard (enters `next` on construction and restores previous state on destruction).
    class ScopedState {
    public:
        ScopedState(StatsRegistry* reg, uint32_t state_id)
            : reg_(reg), prev_(reg ? reg->current_state() : INVALID_ID) {
            if (reg_ && state_id != INVALID_ID) reg_->enter_state(state_id);
        }
        ~ScopedState() {
            if (reg_ && prev_ != INVALID_ID) reg_->enter_state(prev_);
        }
        ScopedState(const ScopedState&) = delete;
        ScopedState& operator=(const ScopedState&) = delete;

    private:
        StatsRegistry* reg_;
        uint32_t prev_;
    };

    ScopedState scope_state(uint32_t state_id) { return ScopedState(this, state_id); }

    // Formatting helpers.
    std::string format_smtlib_fields() const;
    std::string format_report(std::string_view header = "Helix Statistics") const;
    std::string format_short() const;

private:
    struct CounterEntry {
        std::string name;
        std::string desc;
        int64_t value = 0;
    };

    struct TimerEntry {
        std::string name;
        std::string desc;
        TimerMode mode = TimerMode::WALL;
        int64_t total_ns = 0;
        int64_t start_ns = 0;
        uint32_t depth = 0;
    };

    struct StateEntry {
        std::string name;
        int64_t total_ns = 0;
        uint64_t visits = 0;
    };

    static int64_t sample_clock_ns(TimerMode mode) noexcept;
    int64_t now_wall_ns() const noexcept;

    static constexpr size_t kMaxRecordedTransitions = 1024;

    std::chrono::steady_clock::time_point origin_;
    std::vector<CounterEntry> counters_;
    std::vector<TimerEntry> timers_;
    std::vector<StateEntry> states_;
    std::vector<StateTransition> transitions_;
    uint32_t current_state_ = INVALID_ID;
    int64_t current_state_start_ns_ = 0;
};

} // namespace helix
