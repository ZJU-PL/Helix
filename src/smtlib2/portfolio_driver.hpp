#pragma once

#include "option/option_map.hpp"
#include "smtlib2/helix_solver.hpp"

#include <cstdint>
#include <functional>
#include <iostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace helix {

struct PortfolioStage {
    double timeout_fraction = 0.0; // 0.0 => consume all remaining budget
    uint64_t max_timeout_ms = 0;   // 0 => no cap; else min(frac * total, max_timeout_ms)
    std::vector<std::pair<std::string, std::string>> options;
    std::string label;

    PortfolioStage& set(std::string opt, std::string val = "true") {
        options.emplace_back(std::move(opt), std::move(val));
        return *this;
    }

    PortfolioStage& cap_ms(uint64_t ms) {
        max_timeout_ms = ms;
        return *this;
    }

    std::string describe() const;
};

struct PortfolioStrategy {
    std::vector<PortfolioStage> stages;

    PortfolioStage& add(double frac = 0.0, std::string label = "", uint64_t max_ms = 0) {
        stages.push_back(PortfolioStage{frac, max_ms, {}, std::move(label)});
        return stages.back();
    }
};

struct PortfolioConfig {
    bool dry_run = false;
    bool incremental = false;
    uint32_t max_jobs = 1;
    bool print_stats = false;
};

// Built-in C++ portfolio driver (modeled after cvc5 2025 PortfolioDriver):
//   - Parses the SMT-LIB 2 input ONCE into memory up to the first (check-sat).
//   - Selects a logic-specific staged strategy (single-stage => zero fork overhead).
//   - Forks copy-on-write workers with non-blocking pipe draining (deadlock-free on
//     large get-model / get-unsat-core outputs) and strict SIGKILL deadline reaping.
//   - In incremental mode (or scripts with push/pop / multiple check-sat commands),
//     runs single-process with logic-tuned options and never forks per query.
class PortfolioDriver {
public:
    PortfolioDriver(HelixSolver& solver,
                    OptionMap& options,
                    std::ostream& out,
                    PortfolioConfig cfg);

    // Select strategy for `logic` (and whether string terms/logic are active).
    static PortfolioStrategy get_strategy(bool incremental,
                                          std::string_view logic,
                                          bool has_strings = false);

    // Parse and execute an SMT-LIB 2 script string under portfolio control.
    // Returns CLI exit code (0 on success).
    int run_script(const std::string& content, const std::string& filename);

private:
    static bool script_looks_incremental(std::string_view content);
    uint64_t resolve_total_timeout_ms() const;
    bool run_pool(const PortfolioStrategy& strategy,
                  const std::function<void()>& continue_trailing);

    HelixSolver& solver_;
    OptionMap& options_;
    std::ostream& out_;
    PortfolioConfig cfg_;
};

} // namespace helix
