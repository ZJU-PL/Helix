#include "sat/dpll_sat_solver.hpp"

#include <cassert>
#include <cstdlib>

namespace smtinterpol {

DpllSatSolver::DpllSatSolver(Theory& smt_theory, LogProxy& logger, TerminationRequest* term_req)
    : engine_(std::make_unique<DPLLEngine>(smt_theory, logger, term_req)) {
    engine_->set_produce_proofs(false);
}

DpllSatSolver::~DpllSatSolver() = default;

int32_t DpllSatSolver::new_var() {
    BooleanVarAtom* a = engine_->create_bool_var(nullptr);
    vars_.push_back(a);
    return static_cast<int32_t>(vars_.size());
}

Literal DpllSatSolver::to_dpll_lit(int32_t lit) const {
    assert(lit != 0);
    uint32_t idx = static_cast<uint32_t>(std::abs(lit)) - 1u;
    assert(idx < vars_.size());
    Literal pos = vars_[idx]->get_pos_lit();
    return lit > 0 ? pos : pos.negate();
}

void DpllSatSolver::add(int32_t lit) {
    if (solved_once_) {
        // Ensure we are back at decision level 0 before injecting new global clauses.
        engine_->clear_assumptions();
        solved_once_ = false;
    }
    if (lit != 0) {
        pending_clause_.push_back(lit);
        return;
    }
    std::vector<Literal> lits;
    lits.reserve(pending_clause_.size());
    for (int32_t l : pending_clause_) {
        lits.push_back(to_dpll_lit(l));
    }
    pending_clause_.clear();
    engine_->add_formula_clause(std::move(lits));
}

void DpllSatSolver::assume(int32_t lit) {
    assert(lit != 0 && static_cast<size_t>(std::abs(lit)) <= vars_.size());
    pending_assumptions_.push_back(lit);
}

int DpllSatSolver::solve() {
    failed_assumptions_.clear();
    engine_->clear_assumptions();
    if (!pending_assumptions_.empty()) {
        std::vector<Literal> alits;
        alits.reserve(pending_assumptions_.size());
        for (int32_t a : pending_assumptions_) {
            alits.push_back(to_dpll_lit(a));
        }
        engine_->set_assumptions(std::move(alits));
    }
    engine_->set_completeness(DPLLEngine::COMPLETE);
    bool ok = engine_->solve();
    solved_once_ = true;
    if (!ok) {
        auto u = engine_->get_unsat_assumptions();
        std::unordered_set<Literal, LiteralHash> uset(u.begin(), u.end());
        for (int32_t a : pending_assumptions_) {
            if (uset.count(to_dpll_lit(a))) failed_assumptions_.insert(a);
        }
        pending_assumptions_.clear();
        return UNSAT;
    }
    pending_assumptions_.clear();
    if (engine_->get_completeness() != DPLLEngine::COMPLETE) {
        return UNKNOWN;
    }
    return SAT;
}

int32_t DpllSatSolver::value(int32_t lit) const {
    Literal dl = to_dpll_lit(lit);
    if (engine_->is_true(dl)) return 1;
    if (engine_->is_false(dl)) return -1;
    return 0;
}

bool DpllSatSolver::failed(int32_t lit) const {
    return failed_assumptions_.count(lit) > 0;
}

void DpllSatSolver::set_terminate(void* state, int (*cb)(void* state)) {
    cb_term_ = std::make_unique<CbTerm>();
    cb_term_->state = state;
    cb_term_->cb = cb;
    engine_->set_termination_request(cb_term_.get());
}

} // namespace smtinterpol
