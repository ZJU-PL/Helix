#include "sat/kissat_solver.hpp"

#ifdef HELIX_HAS_KISSAT

extern "C" {
#include <kissat.h>
}

#include <cassert>
#include <cstdlib>

namespace helix {

int32_t KissatSolver::new_var() {
    return ++max_var_;
}

void KissatSolver::add(int32_t lit) {
    assert(std::abs(lit) <= max_var_);
    clauses_.push_back(lit);
}

void KissatSolver::assume(int32_t lit) {
    assert(lit != 0 && std::abs(lit) <= max_var_);
    pending_assumptions_.push_back(lit);
}

void KissatSolver::set_terminate(void* state, int (*cb)(void* state)) {
    term_state_ = state;
    term_cb_ = cb;
}

void KissatSolver::set_profile(std::string_view profile) {
    if (profile == "sat" || profile == "unsat" || profile == "default") {
        profile_ = std::string(profile);
    }
}

int KissatSolver::solve() {
    kissat* s = kissat_init();
    kissat_set_option(s, "quiet", 1);
    if (profile_ == "sat" || profile_ == "unsat") {
        kissat_set_configuration(s, profile_.c_str());
    }
    if (term_cb_) {
        kissat_set_terminate(s, term_state_, term_cb_);
    }
    for (int32_t lit : clauses_) kissat_add(s, lit);
    for (int32_t a : pending_assumptions_) {
        kissat_add(s, a);
        kissat_add(s, 0);
    }
    pending_assumptions_.clear();
    model_snap_.clear();
    int res = kissat_solve(s);
    if (res == 10) {
        model_snap_.assign(static_cast<size_t>(max_var_) + 1, 0);
        for (int32_t v = 1; v <= max_var_; ++v) {
            int val = kissat_value(s, v);
            model_snap_[static_cast<size_t>(v)] = (val > 0) ? 1 : ((val < 0) ? -1 : 0);
        }
        kissat_release(s);
        return SAT;
    }
    kissat_release(s);
    return (res == 20) ? UNSAT : UNKNOWN;
}

int32_t KissatSolver::value(int32_t lit) const {
    if (lit == 0) return 0;
    int32_t v = lit > 0 ? lit : -lit;
    if (static_cast<size_t>(v) < model_snap_.size()) {
        int8_t s = model_snap_[static_cast<size_t>(v)];
        return lit > 0 ? s : -s;
    }
    return 0;
}

bool KissatSolver::failed(int32_t) const {
    return false;
}

} // namespace helix

#endif
