#pragma once

#include "sat/sat_solver.hpp"

#include <cstdint>
#include <cstdio>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace CaDiCaL {
class Solver;
}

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
    void release_model() override;
    bool failed(int32_t lit) const override;
    int simplify() override;
    int fixed(int32_t lit) const override;
    bool supports_propagate() const noexcept override { return true; }
    int propagate(std::vector<int32_t>& implied_lits) override;
    void set_phase(int32_t lit) override;
    void unphase(int32_t lit) override;
    void set_conflict_limit(int64_t limit) override;
    bool supports_lrat_tracing() const noexcept override { return true; }
    bool enable_lrat_tracing() override;
    bool lrat_tracing_enabled() const noexcept override { return lrat_enabled_; }
    std::string extract_lrat_proof() override;
    const std::vector<std::pair<uint64_t, std::vector<int32_t>>>& traced_original_clauses() const override {
        return traced_clauses_;
    }
    void set_terminate(void* state, int (*cb)(void* state)) override;
    void set_lazy_checker(LazyTheoryChecker* checker) override;
    bool supports_lazy_checker() const noexcept override { return true; }
    void set_profile(std::string_view profile) override;
    int32_t num_vars() const noexcept override { return max_var_; }
    std::string_view name() const noexcept override { return "cadical"; }

private:
    void disconnect_prop();
    void snapshot_model_if_live();
    void sync_lrat_clause_id();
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
    bool sat_model_live_ = false;
    int32_t solved_max_var_ = 0;
    std::vector<int8_t> model_snap_; // 1-indexed fallback snapshot if add()/assume() is called without release_model()
    bool lrat_enabled_ = false;
    bool lrat_concluded_ = false;
    bool lrat_dirty_id_ = false;
    long lrat_scan_pos_ = 0;
    uint64_t lrat_next_id_ = 1;
    std::FILE* lrat_file_ = nullptr;
    std::vector<int32_t> cur_clause_;
    std::vector<std::pair<uint64_t, std::vector<int32_t>>> traced_clauses_;
};
#endif

} // namespace helix
