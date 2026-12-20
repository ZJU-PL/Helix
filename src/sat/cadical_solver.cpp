#include "sat/cadical_solver.hpp"

#ifdef SMTINTERPOL_HAS_CADICAL

#include <cassert>
#include <cstdlib>

namespace smtinterpol {

CadicalSolver::CadicalSolver() : solver_(ccadical_init()) {
    ccadical_set_option(solver_, "quiet", 1);
    ccadical_set_option(solver_, "ilb", 2); // Incremental lazy backtracking
}

CadicalSolver::~CadicalSolver() {
    if (solver_) ccadical_release(solver_);
}

int32_t CadicalSolver::new_var() {
    return ++max_var_;
}

void CadicalSolver::add(int32_t lit) {
    assert(std::abs(lit) <= max_var_);
    ccadical_add(solver_, lit);
}

void CadicalSolver::assume(int32_t lit) {
    assert(lit != 0 && std::abs(lit) <= max_var_);
    pending_assumptions_.push_back(lit);
}

int CadicalSolver::solve() {
    for (int32_t a : pending_assumptions_) {
        ccadical_assume(solver_, a);
    }
    pending_assumptions_.clear();
    model_snap_.clear();
    int res = ccadical_solve(solver_);
    if (res == 10) {
        model_snap_.assign(static_cast<size_t>(max_var_) + 1, 0);
        for (int32_t v = 1; v <= max_var_; ++v) {
            int val = ccadical_val(solver_, v);
            model_snap_[v] = (val > 0) ? 1 : ((val < 0) ? -1 : 0);
        }
        return SAT;
    }
    if (res == 20) return UNSAT;
    return UNKNOWN;
}

int32_t CadicalSolver::value(int32_t lit) const {
    if (lit == 0) return 0;
    int32_t v = lit > 0 ? lit : -lit;
    if (static_cast<size_t>(v) < model_snap_.size()) {
        int8_t s = model_snap_[v];
        return lit > 0 ? s : -s;
    }
    return 0;
}

bool CadicalSolver::failed(int32_t lit) const {
    return ccadical_failed(solver_, lit) != 0;
}

int CadicalSolver::simplify() {
    return ccadical_simplify(solver_);
}

int CadicalSolver::fixed(int32_t lit) const {
    return ccadical_fixed(solver_, lit);
}

void CadicalSolver::set_terminate(void* state, int (*cb)(void* state)) {
    ccadical_set_terminate(solver_, state, cb);
}

} // namespace smtinterpol

#endif
