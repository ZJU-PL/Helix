#include "util/statistics.hpp"

#include <algorithm>
#include <iomanip>
#include <sstream>

#if defined(__unix__) || defined(__APPLE__)
#include <sys/resource.h>
#define HELIX_HAS_RUSAGE 1
#else
#define HELIX_HAS_RUSAGE 0
#endif

namespace helix {

namespace {

#if HELIX_HAS_RUSAGE
int64_t timeval_to_ns(const struct timeval& tv) noexcept {
    return static_cast<int64_t>(tv.tv_sec) * 1000000000LL +
           static_cast<int64_t>(tv.tv_usec) * 1000LL;
}
#endif

std::string to_smtlib_key(std::string_view name) {
    std::string out;
    out.reserve(name.size() + 1);
    if (name.empty() || name[0] != ':') out.push_back(':');
    for (char ch : name) {
        out.push_back(ch == '_' ? '-' : ch);
    }
    return out;
}

} // namespace

StatsRegistry::StatsRegistry() : origin_(std::chrono::steady_clock::now()) {}

int64_t StatsRegistry::sample_clock_ns(TimerMode mode) noexcept {
#if HELIX_HAS_RUSAGE
    if (mode == TimerMode::CPU_SELF || mode == TimerMode::CPU_ALL) {
        struct rusage ru{};
        int64_t ns = 0;
        if (getrusage(RUSAGE_SELF, &ru) == 0) {
            ns += timeval_to_ns(ru.ru_utime) + timeval_to_ns(ru.ru_stime);
        }
        if (mode == TimerMode::CPU_ALL) {
            struct rusage cru{};
            if (getrusage(RUSAGE_CHILDREN, &cru) == 0) {
                ns += timeval_to_ns(cru.ru_utime) + timeval_to_ns(cru.ru_stime);
            }
        }
        return ns;
    }
#else
    (void)mode;
#endif
    return std::chrono::duration_cast<std::chrono::nanoseconds>(
               std::chrono::steady_clock::now().time_since_epoch())
        .count();
}

int64_t StatsRegistry::now_wall_ns() const noexcept {
    return std::chrono::duration_cast<std::chrono::nanoseconds>(
               std::chrono::steady_clock::now() - origin_)
        .count();
}

void StatsRegistry::reset_values() noexcept {
    origin_ = std::chrono::steady_clock::now();
    for (auto& c : counters_) c.value = 0;
    for (auto& t : timers_) {
        t.total_ns = 0;
        t.start_ns = 0;
        t.depth = 0;
    }
    for (auto& s : states_) {
        s.total_ns = 0;
        s.visits = 0;
    }
    transitions_.clear();
    current_state_ = INVALID_ID;
    current_state_start_ns_ = 0;
}

uint32_t StatsRegistry::new_counter(std::string name, std::string desc) {
    uint32_t id = static_cast<uint32_t>(counters_.size());
    counters_.push_back({std::move(name), std::move(desc), 0});
    return id;
}

void StatsRegistry::inc(uint32_t id, int64_t delta) noexcept {
    if (id < counters_.size()) counters_[id].value += delta;
}

void StatsRegistry::set(uint32_t id, int64_t value) noexcept {
    if (id < counters_.size()) counters_[id].value = value;
}

void StatsRegistry::max_update(uint32_t id, int64_t value) noexcept {
    if (id < counters_.size() && value > counters_[id].value) {
        counters_[id].value = value;
    }
}

int64_t StatsRegistry::get_counter(uint32_t id) const noexcept {
    return (id < counters_.size()) ? counters_[id].value : 0;
}

uint32_t StatsRegistry::new_timer(std::string name, std::string desc, TimerMode mode) {
    uint32_t id = static_cast<uint32_t>(timers_.size());
    timers_.push_back({std::move(name), std::move(desc), mode, 0, 0, 0});
    return id;
}

void StatsRegistry::start_timer(uint32_t id) noexcept {
    if (id >= timers_.size()) return;
    TimerEntry& t = timers_[id];
    if (t.depth == 0) {
        t.start_ns = sample_clock_ns(t.mode);
    }
    ++t.depth;
}

void StatsRegistry::stop_timer(uint32_t id) noexcept {
    if (id >= timers_.size()) return;
    TimerEntry& t = timers_[id];
    if (t.depth == 0) return;
    --t.depth;
    if (t.depth == 0) {
        int64_t delta = sample_clock_ns(t.mode) - t.start_ns;
        if (delta > 0) t.total_ns += delta;
        t.start_ns = 0;
    }
}

double StatsRegistry::get_timer_seconds(uint32_t id) const noexcept {
    if (id >= timers_.size()) return 0.0;
    const TimerEntry& t = timers_[id];
    int64_t ns = t.total_ns;
    if (t.depth > 0) {
        int64_t cur = sample_clock_ns(t.mode) - t.start_ns;
        if (cur > 0) ns += cur;
    }
    return static_cast<double>(ns) * 1e-9;
}

uint32_t StatsRegistry::new_state(std::string name) {
    uint32_t id = static_cast<uint32_t>(states_.size());
    states_.push_back({std::move(name), 0, 0});
    return id;
}

void StatsRegistry::enter_state(uint32_t state_id) {
    if (state_id >= states_.size()) return;
    int64_t now = now_wall_ns();
    if (current_state_ != INVALID_ID && current_state_ < states_.size()) {
        int64_t delta = now - current_state_start_ns_;
        if (delta > 0) states_[current_state_].total_ns += delta;
    }
    current_state_ = state_id;
    current_state_start_ns_ = now;
    ++states_[state_id].visits;
    if (transitions_.size() < kMaxRecordedTransitions) {
        transitions_.push_back({state_id, static_cast<double>(now) * 1e-9});
    }
}

double StatsRegistry::get_state_seconds(uint32_t state_id) const noexcept {
    if (state_id >= states_.size()) return 0.0;
    int64_t ns = states_[state_id].total_ns;
    if (current_state_ == state_id) {
        int64_t cur = now_wall_ns() - current_state_start_ns_;
        if (cur > 0) ns += cur;
    }
    return static_cast<double>(ns) * 1e-9;
}

uint64_t StatsRegistry::get_state_visits(uint32_t state_id) const noexcept {
    return (state_id < states_.size()) ? states_[state_id].visits : 0;
}

std::string StatsRegistry::format_smtlib_fields() const {
    std::ostringstream os;
    os << std::fixed << std::setprecision(6);
    bool first = true;
    auto sep = [&]() {
        if (!first) os << ' ';
        first = false;
    };
    for (const auto& c : counters_) {
        sep();
        os << to_smtlib_key(c.name) << ' ' << c.value;
    }
    for (size_t i = 0; i < timers_.size(); ++i) {
        sep();
        os << to_smtlib_key(timers_[i].name) << ' ' << get_timer_seconds(static_cast<uint32_t>(i));
    }
    return os.str();
}

std::string StatsRegistry::format_report(std::string_view header) const {
    std::ostringstream os;
    os << "=== " << header << " ===\n";
    size_t max_w = 20;
    for (const auto& c : counters_) max_w = std::max(max_w, c.name.size());
    for (const auto& t : timers_) max_w = std::max(max_w, t.name.size());
    for (const auto& s : states_) max_w = std::max(max_w, s.name.size() + 6);

    if (!counters_.empty()) {
        os << "Counters:\n";
        for (const auto& c : counters_) {
            os << "  " << std::left << std::setw(static_cast<int>(max_w)) << c.name
               << " : " << std::right << std::setw(12) << c.value;
            if (!c.desc.empty()) os << "  # " << c.desc;
            os << "\n";
        }
    }
    if (!timers_.empty()) {
        os << "Timers (s):\n";
        os << std::fixed << std::setprecision(6);
        for (size_t i = 0; i < timers_.size(); ++i) {
            const auto& t = timers_[i];
            const char* kind = (t.mode == TimerMode::CPU_SELF)
                                   ? "cpu"
                                   : (t.mode == TimerMode::CPU_ALL ? "cpu_all" : "wall");
            os << "  " << std::left << std::setw(static_cast<int>(max_w)) << t.name
               << " : " << std::right << std::setw(12) << get_timer_seconds(static_cast<uint32_t>(i))
               << "  [" << kind << "]";
            if (!t.desc.empty()) os << " # " << t.desc;
            os << "\n";
        }
    }
    bool any_state = false;
    for (const auto& s : states_) {
        if (s.visits > 0) {
            any_state = true;
            break;
        }
    }
    if (any_state) {
        os << "Phases:\n";
        os << std::fixed << std::setprecision(6);
        for (size_t i = 0; i < states_.size(); ++i) {
            const auto& s = states_[i];
            if (s.visits == 0) continue;
            std::string label = "phase." + s.name;
            os << "  " << std::left << std::setw(static_cast<int>(max_w)) << label
               << " : " << std::right << std::setw(12) << get_state_seconds(static_cast<uint32_t>(i))
               << "s (visits=" << s.visits << ")\n";
        }
    }
    return os.str();
}

std::string StatsRegistry::format_short() const {
    std::ostringstream os;
    os << std::fixed << std::setprecision(4);
    bool first = true;
    auto sep = [&]() {
        if (!first) os << ' ';
        first = false;
    };
    for (const auto& c : counters_) {
        sep();
        os << c.name << '=' << c.value;
    }
    for (size_t i = 0; i < timers_.size(); ++i) {
        sep();
        os << timers_[i].name << '=' << get_timer_seconds(static_cast<uint32_t>(i)) << 's';
    }
    return os.str();
}

} // namespace helix
