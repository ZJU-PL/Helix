#pragma once

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <iomanip>
#include <initializer_list>
#include <span>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace lattix {

using Clock = std::chrono::steady_clock;
using Duration = Clock::duration;

[[nodiscard]] inline std::string format_duration(Duration d) {
    using namespace std::chrono;
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(3);
    const auto ns = duration_cast<nanoseconds>(d).count();
    if (ns < 1'000) {
        oss << ns << " ns";
    } else if (ns < 1'000'000) {
        oss << (static_cast<double>(ns) / 1'000.0) << " us";
    } else if (ns < 1'000'000'000) {
        oss << (static_cast<double>(ns) / 1'000'000.0) << " ms";
    } else {
        oss << (static_cast<double>(ns) / 1'000'000'000.0) << " s";
    }
    return oss.str();
}

struct Deadline {
    Clock::time_point end_time{};
    bool enabled = false;

    [[nodiscard]] static constexpr Deadline none() noexcept {
        return Deadline{Clock::time_point{}, false};
    }

    template <typename Rep, typename Period>
    [[nodiscard]] static Deadline after(std::chrono::duration<Rep, Period> dur) noexcept {
        const auto d = std::chrono::duration_cast<Duration>(dur);
        return Deadline{Clock::now() + d, true};
    }

    [[nodiscard]] bool expired() const noexcept {
        if (!enabled) {
            return false;
        }
        return Clock::now() >= end_time;
    }

    [[nodiscard]] Duration remaining() const noexcept {
        if (!enabled) {
            return Duration::max();
        }
        const auto now = Clock::now();
        if (now >= end_time) {
            return Duration::zero();
        }
        return end_time - now;
    }
};

struct RuleTimer {
    std::string name;
    Duration total{0};
    uint64_t calls = 0;

    void record(Duration elapsed) noexcept {
        total += elapsed;
        ++calls;
    }
};

class ScopedRuleTimer {
public:
    explicit ScopedRuleTimer(RuleTimer& timer) noexcept
        : timer_(&timer), start_(Clock::now()) {}

    ~ScopedRuleTimer() noexcept {
        if (timer_) {
            timer_->record(Clock::now() - start_);
        }
    }

    ScopedRuleTimer(const ScopedRuleTimer&) = delete;
    ScopedRuleTimer& operator=(const ScopedRuleTimer&) = delete;

private:
    RuleTimer* timer_;
    Clock::time_point start_;
};

struct SccTimer {
    size_t scc_id = 0;
    std::string label;
    Duration total{0};
    uint64_t iterations = 0;
    std::vector<RuleTimer> rules;

    RuleTimer& ensure_rule(size_t idx, std::string rule_name) {
        if (idx >= rules.size()) {
            rules.resize(idx + 1);
        }
        if (rules[idx].name.empty()) {
            rules[idx].name = std::move(rule_name);
        }
        return rules[idx];
    }

    void record(Duration elapsed, uint64_t iters = 1) noexcept {
        total += elapsed;
        iterations += iters;
    }
};

class ScopedSccTimer {
public:
    explicit ScopedSccTimer(SccTimer& timer) noexcept
        : timer_(&timer), start_(Clock::now()) {}

    ~ScopedSccTimer() noexcept {
        if (timer_) {
            timer_->total += (Clock::now() - start_);
        }
    }

    ScopedSccTimer(const ScopedSccTimer&) = delete;
    ScopedSccTimer& operator=(const ScopedSccTimer&) = delete;

private:
    SccTimer* timer_;
    Clock::time_point start_;
};

struct RuntimeStats {
    std::vector<SccTimer> sccs;

    SccTimer& ensure_scc(size_t scc_id, std::string label = {}) {
        if (scc_id >= sccs.size()) {
            sccs.resize(scc_id + 1);
        }
        sccs[scc_id].scc_id = scc_id;
        if (sccs[scc_id].label.empty() && !label.empty()) {
            sccs[scc_id].label = std::move(label);
        }
        return sccs[scc_id];
    }

    void reset() { sccs.clear(); }

    [[nodiscard]] std::string scc_times_summary() const {
        std::ostringstream oss;
        Duration grand_total{0};
        for (const auto& scc : sccs) {
            grand_total += scc.total;
            oss << "SCC " << scc.scc_id;
            if (!scc.label.empty()) {
                oss << " (" << scc.label << ")";
            }
            oss << ": " << format_duration(scc.total)
                << " (" << scc.iterations << " iters)\n";
            for (const auto& rule : scc.rules) {
                if (rule.calls == 0 && rule.name.empty()) continue;
                oss << "  rule " << rule.name << ": " << format_duration(rule.total)
                    << " (" << rule.calls << " calls)\n";
            }
        }
        oss << "Total: " << format_duration(grand_total) << "\n";
        return oss.str();
    }
};

struct RelationSizeEntry {
    std::string name;
    size_t size = 0;
};

[[nodiscard]] inline std::string format_relation_sizes_summary(
    std::span<const RelationSizeEntry> entries) {
    std::ostringstream oss;
    size_t total = 0;
    for (const auto& e : entries) {
        total += e.size;
        oss << e.name << ": " << e.size << "\n";
    }
    oss << "total_tuples: " << total << "\n";
    return oss.str();
}

[[nodiscard]] inline std::string format_relation_sizes_summary(
    std::initializer_list<RelationSizeEntry> entries) {
    std::vector<RelationSizeEntry> vec(entries);
    return format_relation_sizes_summary(std::span<const RelationSizeEntry>(vec));
}

// Helper for generated `run_timeout(dur)` loops: invokes `step_fn()` repeatedly
// until `step_fn()` returns false (fixpoint reached) or `deadline.expired()`.
// Returns true if fixpoint reached before deadline, false if timed out.
template <typename StepFn>
[[nodiscard]] inline bool run_timeout_loop(const Deadline& deadline, StepFn&& step_fn) {
    while (true) {
        if (deadline.expired()) {
            return false;
        }
        if (!step_fn()) {
            return true;
        }
    }
}

} // namespace lattix
