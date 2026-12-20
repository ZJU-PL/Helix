#pragma once

#include "dpll/dpll_engine.hpp"
#include "sat/sat_solver.hpp"
#include "util/logger.hpp"

#include <memory>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

// Built-in zero-dependency CDCL SAT backend wrapping a dedicated DPLLEngine (no theories attached).
class DpllSatSolver final : public SatSolver {
public:
    DpllSatSolver(Theory& smt_theory, LogProxy& logger, TerminationRequest* term_req = nullptr);
    ~DpllSatSolver() override;

    int32_t new_var() override;
    void add(int32_t lit) override;
    void assume(int32_t lit) override;
    int solve() override;
    int32_t value(int32_t lit) const override;
    bool failed(int32_t lit) const override;
    void set_terminate(void* state, int (*cb)(void* state)) override;
    std::string_view name() const noexcept override { return "builtin"; }

private:
    Literal to_dpll_lit(int32_t lit) const;

    struct CbTerm final : public TerminationRequest {
        void* state = nullptr;
        int (*cb)(void*) = nullptr;
        bool is_termination_requested() const override { return cb && cb(state) != 0; }
    };

    std::unique_ptr<DPLLEngine> engine_;
    std::vector<BooleanVarAtom*> vars_; // 0-based: var id v -> vars_[v - 1]
    std::vector<int32_t> pending_clause_;
    std::vector<int32_t> pending_assumptions_;
    std::unordered_set<int32_t> failed_assumptions_;
    std::unique_ptr<CbTerm> cb_term_;
    bool solved_once_ = false;
};

} // namespace smtinterpol
