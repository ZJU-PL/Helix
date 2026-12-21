#include "sat/cadical_solver.hpp"

#ifdef HELIX_HAS_CADICAL

#include <cadical.hpp>

#include <cassert>
#include <cstdlib>
#include <string>

namespace helix {

struct CadicalSolver::TermAdapter final : CaDiCaL::Terminator {
    void* state = nullptr;
    int (*cb)(void*) = nullptr;
    bool terminate() override { return cb && cb(state) != 0; }
};

struct CadicalSolver::PropAdapter final : CaDiCaL::ExternalPropagator {
    LazyTheoryChecker* checker = nullptr;
    int32_t max_var = 0;
    std::vector<std::vector<int32_t>> ext_clauses;
    std::vector<size_t> orig_indices;
    size_t clause_idx = 0;
    size_t lit_idx = 0;
    std::vector<int8_t> cand_snap;

    PropAdapter() {
        is_lazy = true;
        are_reasons_forgettable = false;
    }

    void notify_assignment(const std::vector<int>&) override {}
    void notify_new_decision_level() override {}
    void notify_backtrack(size_t) override {}

    bool cb_check_found_model(const std::vector<int>& model) override {
        ext_clauses.clear();
        orig_indices.clear();
        clause_idx = 0;
        lit_idx = 0;
        if (!checker) return true;
        cand_snap.assign(static_cast<size_t>(max_var) + 1, 0);
        for (int lit : model) {
            int v = lit > 0 ? lit : -lit;
            if (v >= 1 && v <= max_var) {
                cand_snap[static_cast<size_t>(v)] = (lit > 0) ? 1 : -1;
            }
        }
        auto model_val = [this](int32_t l) -> int32_t {
            if (l == 0) return 0;
            int32_t v = l > 0 ? l : -l;
            if (v < 1 || static_cast<size_t>(v) >= cand_snap.size()) return 0;
            int8_t s = cand_snap[static_cast<size_t>(v)];
            return l > 0 ? s : -s;
        };
        if (checker->check_model(model_val, ext_clauses)) {
            ext_clauses.clear();
            return true;
        }
        std::vector<std::vector<int32_t>> valid;
        valid.reserve(ext_clauses.size());
        orig_indices.reserve(ext_clauses.size());
        for (size_t i = 0; i < ext_clauses.size(); ++i) {
            auto& cl = ext_clauses[i];
            bool ok = true;
            for (int32_t l : cl) {
                int32_t v = l > 0 ? l : -l;
                if (v < 1 || v > max_var || model_val(l) != -1) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                valid.push_back(std::move(cl));
                orig_indices.push_back(i);
            }
        }
        ext_clauses.swap(valid);
        return ext_clauses.empty();
    }

    bool cb_has_external_clause(bool& is_forgettable) override {
        is_forgettable = false;
        return clause_idx < ext_clauses.size();
    }

    int cb_add_external_clause_lit() override {
        const auto& cl = ext_clauses[clause_idx];
        if (lit_idx < cl.size()) return cl[lit_idx++];
        if (checker && clause_idx < orig_indices.size()) {
            checker->on_clause_sent(orig_indices[clause_idx]);
        }
        ++clause_idx;
        lit_idx = 0;
        return 0;
    }
};

CadicalSolver::CadicalSolver()
    : solver_(std::make_unique<CaDiCaL::Solver>()),
      term_adapter_(std::make_unique<TermAdapter>()),
      prop_adapter_(std::make_unique<PropAdapter>()) {
    solver_->set("quiet", 1);
    solver_->set("ilb", 2); // Incremental lazy backtracking
}

void CadicalSolver::disconnect_prop() {
    if (prop_connected_ && solver_) {
        solver_->disconnect_external_propagator();
        prop_connected_ = false;
    }
    if (prop_adapter_) {
        prop_adapter_->checker = nullptr;
        prop_adapter_->ext_clauses.clear();
    }
}

CadicalSolver::~CadicalSolver() {
    if (solver_) {
        disconnect_prop();
        if (term_connected_) solver_->disconnect_terminator();
    }
}

int32_t CadicalSolver::new_var() {
    return ++max_var_;
}

void CadicalSolver::add(int32_t lit) {
    assert(std::abs(lit) <= max_var_);
    disconnect_prop();
    solver_->add(lit);
}

void CadicalSolver::assume(int32_t lit) {
    assert(lit != 0 && std::abs(lit) <= max_var_);
    disconnect_prop();
    pending_assumptions_.push_back(lit);
}

void CadicalSolver::set_lazy_checker(LazyTheoryChecker* checker) {
    lazy_checker_ = checker;
    if (!checker && prop_adapter_) prop_adapter_->checker = nullptr;
}

void CadicalSolver::set_profile(std::string_view profile) {
    disconnect_prop();
    if (profile == "sat" || profile == "unsat" || profile == "default") {
        std::string p(profile);
        solver_->configure(p.c_str());
        solver_->set("quiet", 1);
        solver_->set("ilb", 2);
    }
}

int CadicalSolver::solve() {
    disconnect_prop();
    for (int32_t a : pending_assumptions_) {
        solver_->assume(a);
    }
    pending_assumptions_.clear();
    model_snap_.clear();

    const bool use_prop = !dirty_vars_ && (lazy_checker_ != nullptr && max_var_ > 0 && max_var_ <= 20000);
    if (use_prop) {
        prop_adapter_->checker = lazy_checker_;
        prop_adapter_->max_var = max_var_;
        prop_adapter_->ext_clauses.clear();
        prop_adapter_->clause_idx = 0;
        prop_adapter_->lit_idx = 0;
        solver_->connect_external_propagator(prop_adapter_.get());
        prop_connected_ = true;
        for (int32_t v = 1; v <= max_var_; ++v) {
            solver_->add_observed_var(v);
        }
    }

    int res = solver_->solve();
    if (!use_prop) dirty_vars_ = true;

    if (res == 10) {
        model_snap_.assign(static_cast<size_t>(max_var_) + 1, 0);
        for (int32_t v = 1; v <= max_var_; ++v) {
            int val = solver_->val(v);
            model_snap_[static_cast<size_t>(v)] = (val > 0) ? 1 : ((val < 0) ? -1 : 0);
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
        int8_t s = model_snap_[static_cast<size_t>(v)];
        return lit > 0 ? s : -s;
    }
    return 0;
}

bool CadicalSolver::failed(int32_t lit) const {
    return solver_->failed(lit);
}

int CadicalSolver::simplify() {
    disconnect_prop();
    dirty_vars_ = true;
    return solver_->simplify();
}

int CadicalSolver::fixed(int32_t lit) const {
    return solver_->fixed(lit);
}

void CadicalSolver::set_terminate(void* state, int (*cb)(void* state)) {
    term_adapter_->state = state;
    term_adapter_->cb = cb;
    if (cb) {
        if (!term_connected_) {
            solver_->connect_terminator(term_adapter_.get());
            term_connected_ = true;
        }
    } else if (term_connected_) {
        solver_->disconnect_terminator();
        term_connected_ = false;
    }
}

} // namespace helix

#endif
