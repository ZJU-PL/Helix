#pragma once

#include "sat/sat_solver.hpp"

#ifdef SMTINTERPOL_HAS_CADICAL
#include <ccadical.h>
#endif

#include <vector>

namespace smtinterpol {

#ifdef SMTINTERPOL_HAS_CADICAL
// CaDiCaL backend via IPASIR/ccadical C API.
class CadicalSolver final : public SatSolver {
public:
    CadicalSolver();
    ~CadicalSolver() override;

    CadicalSolver(const CadicalSolver&) = delete;
    CadicalSolver& operator=(const CadicalSolver&) = delete;

    int32_t new_var() override;
    void add(int32_t lit) override;
    void assume(int32_t lit) override;
    int solve() override;
    int32_t value(int32_t lit) const override;
    bool failed(int32_t lit) const override;
    int simplify() override;
    int fixed(int32_t lit) const override;
    void set_terminate(void* state, int (*cb)(void* state)) override;
    std::string_view name() const noexcept override { return "cadical"; }

private:
    CCaDiCaL* solver_ = nullptr;
    int32_t max_var_ = 0;
    std::vector<int32_t> pending_assumptions_;
    std::vector<int8_t> model_snap_; // 1-indexed snapshot after SAT so add()/new_var() never invalidates val()
};
#endif

} // namespace smtinterpol
