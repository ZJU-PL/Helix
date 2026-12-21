#pragma once

#include "sat/sat_solver.hpp"

#include <string>
#include <vector>

namespace helix {

#ifdef HELIX_HAS_KISSAT
// Optional Kissat backend (non-incremental C API; replays buffered clauses per solve()).
class KissatSolver final : public SatSolver {
public:
    KissatSolver() = default;
    ~KissatSolver() override = default;

    int32_t new_var() override;
    void add(int32_t lit) override;
    void assume(int32_t lit) override;
    int solve() override;
    int32_t value(int32_t lit) const override;
    bool failed(int32_t lit) const override;
    void set_terminate(void* state, int (*cb)(void* state)) override;
    void set_profile(std::string_view profile) override;
    int32_t num_vars() const noexcept override { return max_var_; }
    std::string_view name() const noexcept override { return "kissat"; }

private:
    int32_t max_var_ = 0;
    std::vector<int32_t> clauses_; // 0-terminated flat clause buffer
    std::vector<int32_t> pending_assumptions_;
    std::vector<int8_t> model_snap_;
    void* term_state_ = nullptr;
    int (*term_cb_)(void*) = nullptr;
    std::string profile_ = "default";
};
#endif

} // namespace helix
