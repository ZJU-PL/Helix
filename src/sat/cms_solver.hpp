#pragma once

#include "sat/sat_solver.hpp"

#include <memory>
#include <unordered_set>
#include <vector>

namespace CMSat {
class SATSolver;
}

namespace helix {

#ifdef HELIX_HAS_CMS
// Optional CryptoMiniSat incremental backend.
class CmsSolver final : public SatSolver {
public:
    CmsSolver();
    ~CmsSolver() override;

    CmsSolver(const CmsSolver&) = delete;
    CmsSolver& operator=(const CmsSolver&) = delete;

    int32_t new_var() override;
    void add(int32_t lit) override;
    void assume(int32_t lit) override;
    int solve() override;
    int32_t value(int32_t lit) const override;
    bool failed(int32_t lit) const override;
    int32_t num_vars() const noexcept override { return max_var_; }
    std::string_view name() const noexcept override { return "cms"; }

private:
    std::unique_ptr<CMSat::SATSolver> solver_;
    int32_t max_var_ = 0;
    std::vector<int32_t> clause_buf_;
    std::vector<int32_t> pending_assumptions_;
    std::vector<int8_t> model_snap_;
    std::unordered_set<int32_t> failed_set_;
};
#endif

} // namespace helix
