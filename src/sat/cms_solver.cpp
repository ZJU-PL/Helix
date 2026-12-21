#include "sat/cms_solver.hpp"

#ifdef HELIX_HAS_CMS

#include <cryptominisat5/cryptominisat.h>

#include <cassert>
#include <cstdlib>

namespace helix {

CmsSolver::CmsSolver() : solver_(std::make_unique<CMSat::SATSolver>()) {}

CmsSolver::~CmsSolver() = default;

int32_t CmsSolver::new_var() {
    solver_->new_var();
    return ++max_var_;
}

void CmsSolver::add(int32_t lit) {
    assert(std::abs(lit) <= max_var_);
    if (lit == 0) {
        std::vector<CMSat::Lit> cl;
        cl.reserve(clause_buf_.size());
        for (int32_t l : clause_buf_) {
            cl.emplace_back(static_cast<uint32_t>(std::abs(l) - 1), l < 0);
        }
        solver_->add_clause(cl);
        clause_buf_.clear();
    } else {
        clause_buf_.push_back(lit);
    }
}

void CmsSolver::assume(int32_t lit) {
    assert(lit != 0 && std::abs(lit) <= max_var_);
    pending_assumptions_.push_back(lit);
}

int CmsSolver::solve() {
    std::vector<CMSat::Lit> assumps;
    assumps.reserve(pending_assumptions_.size());
    for (int32_t a : pending_assumptions_) {
        assumps.emplace_back(static_cast<uint32_t>(std::abs(a) - 1), a < 0);
    }
    pending_assumptions_.clear();
    model_snap_.clear();
    failed_set_.clear();
    CMSat::lbool res = solver_->solve(&assumps);
    if (res == CMSat::l_True) {
        const auto& m = solver_->get_model();
        model_snap_.assign(static_cast<size_t>(max_var_) + 1, 0);
        for (int32_t v = 1; v <= max_var_; ++v) {
            if (static_cast<size_t>(v - 1) < m.size()) {
                if (m[static_cast<size_t>(v - 1)] == CMSat::l_True) model_snap_[static_cast<size_t>(v)] = 1;
                else if (m[static_cast<size_t>(v - 1)] == CMSat::l_False) model_snap_[static_cast<size_t>(v)] = -1;
            }
        }
        return SAT;
    }
    if (res == CMSat::l_False) {
        for (CMSat::Lit fl : solver_->get_conflict()) {
            // CryptoMiniSat returns conflict literals negated relative to assumptions.
            int32_t v = static_cast<int32_t>(fl.var() + 1);
            failed_set_.insert(fl.sign() ? v : -v);
        }
        return UNSAT;
    }
    return UNKNOWN;
}

int32_t CmsSolver::value(int32_t lit) const {
    if (lit == 0) return 0;
    int32_t v = lit > 0 ? lit : -lit;
    if (static_cast<size_t>(v) < model_snap_.size()) {
        int8_t s = model_snap_[static_cast<size_t>(v)];
        return lit > 0 ? s : -s;
    }
    return 0;
}

bool CmsSolver::failed(int32_t lit) const {
    return failed_set_.count(lit) != 0;
}

} // namespace helix

#endif
