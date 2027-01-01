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

struct PortfolioFeatures {
    bool has_strings = false;
    bool has_quantifiers = false;
    bool has_rec_funs = false;
    bool has_datatypes = false;
    bool has_integers = false;
    bool has_arithmetic = false;
    bool has_bitvectors = false;
    bool has_arrays = false;
    bool has_fp = false;
    bool has_special_relations = false;
    bool has_patterns = false;
    bool large_input = false;
    bool produce_proofs = false;
    bool produce_unsat_cores = false;
    bool produce_models = false;
    bool has_user_propagator = false;
    bool has_objectives = false;
    bool explicit_side_engine = false;
    bool fo_supports_unsat_cores = false;
    bool induct_supports_unsat_cores = false;
    uint64_t total_timeout_ms = 1200000ULL;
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

    // Select strategy using inspected formula/option features (quantifiers, theories,
    // input size, proof/core/model flags, timeout budget).
    static PortfolioStrategy get_strategy(bool incremental,
                                          std::string_view logic,
                                          const PortfolioFeatures& features);

    // Parse and execute an SMT-LIB 2 script string under portfolio control.
    // Returns CLI exit code (0 on success).
    int run_script(const std::string& content, const std::string& filename);

    bool last_used_fast_probe() const noexcept { return last_used_fast_probe_; }
    bool last_used_fork_pool() const noexcept { return last_used_fork_pool_; }

private:
    static bool script_looks_incremental(std::string_view content);
    static uint64_t resolve_total_timeout_ms_from(const OptionMap& opts);
    uint64_t resolve_total_timeout_ms() const;
    bool run_pool(const PortfolioStrategy& strategy,
                  const std::function<void()>& continue_trailing,
                  uint64_t remaining_budget_ms);

    HelixSolver& solver_;
    OptionMap& options_;
    std::ostream& out_;
    PortfolioConfig cfg_;
    bool last_used_fast_probe_ = false;
    bool last_used_fork_pool_ = false;
};

} // namespace helix
