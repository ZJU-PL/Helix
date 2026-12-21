#pragma once

#include "sat/sat_solver.hpp"

#ifdef HELIX_HAS_CADICAL
#include <cadical.hpp>
#endif

#include <memory>
#include <vector>

namespace helix {

#ifdef HELIX_HAS_CADICAL
// CaDiCaL 3.x backend via C++ API with IPASIR-UP ExternalPropagator support.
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
    void set_lazy_checker(LazyTheoryChecker* checker) override;
    bool supports_lazy_checker() const noexcept override { return true; }
    void set_profile(std::string_view profile) override;
    int32_t num_vars() const noexcept override { return max_var_; }
    std::string_view name() const noexcept override { return "cadical"; }

private:
    void disconnect_prop();
    struct TermAdapter;
    struct PropAdapter;

    std::unique_ptr<CaDiCaL::Solver> solver_;
    std::unique_ptr<TermAdapter> term_adapter_;
    std::unique_ptr<PropAdapter> prop_adapter_;
    LazyTheoryChecker* lazy_checker_ = nullptr;
    bool prop_connected_ = false;
    bool term_connected_ = false;
    bool dirty_vars_ = false;
    int32_t max_var_ = 0;
    std::vector<int32_t> pending_assumptions_;
    std::vector<int8_t> model_snap_; // 1-indexed snapshot after SAT so add()/new_var() never invalidates value()
};
#endif

} // namespace helix
