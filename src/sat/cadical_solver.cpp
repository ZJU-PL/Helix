#include "sat/cadical_solver.hpp"

#ifdef HELIX_HAS_CADICAL

#include <cadical.hpp>

#include <cassert>
#include <cstdlib>
#include <limits>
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
    solver_->set("shrink", 0);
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
        if (lrat_enabled_) {
            solver_->close_proof_trace();
            lrat_enabled_ = false;
        }
    }
    if (lrat_file_) {
        std::fclose(lrat_file_);
        lrat_file_ = nullptr;
    }
}

bool CadicalSolver::enable_lrat_tracing() {
    if (lrat_enabled_) return true;
    if (max_var_ != 0 || !traced_clauses_.empty()) return false;
    std::FILE* fp = std::tmpfile();
    if (!fp) return false;
    solver_->set("lrat", 1);
    solver_->set("binary", 0);
    if (!solver_->trace_proof(fp, "helix-lrat")) {
        std::fclose(fp);
        return false;
    }
    lrat_file_ = fp;
    lrat_enabled_ = true;
    lrat_dirty_id_ = false;
    lrat_scan_pos_ = 0;
    lrat_next_id_ = 1;
    return true;
}

void CadicalSolver::sync_lrat_clause_id() {
    if (!lrat_enabled_ || !lrat_file_ || !lrat_dirty_id_) return;
    solver_->flush_proof_trace();
    std::fflush(lrat_file_);
    std::fseek(lrat_file_, 0, SEEK_END);
    long end_pos = std::ftell(lrat_file_);
    if (end_pos > lrat_scan_pos_) {
        std::string chunk(static_cast<size_t>(end_pos - lrat_scan_pos_), '\0');
        std::fseek(lrat_file_, lrat_scan_pos_, SEEK_SET);
        size_t nr = std::fread(chunk.data(), 1, chunk.size(), lrat_file_);
        chunk.resize(nr);
        size_t p = 0;
        while (p < chunk.size()) {
            size_t eol = chunk.find('\n', p);
            size_t line_end = (eol == std::string::npos) ? chunk.size() : eol;
            size_t i = p;
            while (i < line_end && (chunk[i] == ' ' || chunk[i] == '\t')) ++i;
            if (i < line_end && chunk[i] >= '0' && chunk[i] <= '9') {
                uint64_t cid = 0;
                while (i < line_end && chunk[i] >= '0' && chunk[i] <= '9') {
                    cid = cid * 10 + static_cast<uint64_t>(chunk[i] - '0');
                    ++i;
                }
                while (i < line_end && (chunk[i] == ' ' || chunk[i] == '\t')) ++i;
                bool is_del = (i < line_end && chunk[i] == 'd');
                if (!is_del && cid >= lrat_next_id_) {
                    lrat_next_id_ = cid + 1;
                }
            }
            if (eol == std::string::npos) break;
            p = eol + 1;
        }
        lrat_scan_pos_ = end_pos;
    }
    lrat_dirty_id_ = false;
}

std::string CadicalSolver::extract_lrat_proof() {
    if (!lrat_enabled_ || !lrat_file_) return {};
    if (!lrat_concluded_) {
        solver_->conclude();
        lrat_concluded_ = true;
        lrat_dirty_id_ = true;
    }
    solver_->flush_proof_trace();
    std::fflush(lrat_file_);
    std::fseek(lrat_file_, 0, SEEK_END);
    long sz = std::ftell(lrat_file_);
    if (sz <= 0) return {};
    std::string out(static_cast<size_t>(sz), '\0');
    std::fseek(lrat_file_, 0, SEEK_SET);
    size_t nread = std::fread(out.data(), 1, static_cast<size_t>(sz), lrat_file_);
    out.resize(nread);
    return out;
}

int32_t CadicalSolver::new_var() {
    return ++max_var_;
}

void CadicalSolver::snapshot_model_if_live() {
    if (!sat_model_live_) return;
    sat_model_live_ = false;
    if (!solver_ || solved_max_var_ <= 0) return;
    model_snap_.assign(static_cast<size_t>(solved_max_var_) + 1, 0);
    for (int32_t v = 1; v <= solved_max_var_; ++v) {
        int val = solver_->val(v);
        model_snap_[static_cast<size_t>(v)] = (val > 0) ? 1 : ((val < 0) ? -1 : 0);
    }
}

void CadicalSolver::release_model() {
    sat_model_live_ = false;
}

void CadicalSolver::add(int32_t lit) {
    assert(std::abs(lit) <= max_var_);
    snapshot_model_if_live();
    disconnect_prop();
    lrat_concluded_ = false;
    if (lrat_enabled_) {
        if (lit == 0) {
            sync_lrat_clause_id();
            traced_clauses_.emplace_back(lrat_next_id_++, std::move(cur_clause_));
            cur_clause_.clear();
        } else {
            cur_clause_.push_back(lit);
        }
    }
    solver_->add(lit);
    // CaDiCaL 3.1.1 may interleave derived/deletion steps during `add(0)` (e.g., eager
    // strengthening/subsumption), advancing clause IDs before the next original clause is added.
    if (lrat_enabled_ && lit == 0) lrat_dirty_id_ = true;
}

void CadicalSolver::assume(int32_t lit) {
    assert(lit != 0 && std::abs(lit) <= max_var_);
    snapshot_model_if_live();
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
    sat_model_live_ = false;
    solved_max_var_ = 0;
    disconnect_prop();
    lrat_concluded_ = false;
    for (int32_t a : pending_assumptions_) {
        solver_->assume(a);
    }
    pending_assumptions_.clear();
    model_snap_.clear();

    const bool use_prop = !lrat_enabled_ && !dirty_vars_ &&
                          (lazy_checker_ != nullptr && max_var_ > 0 && max_var_ <= 20000);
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
    if (lrat_enabled_) lrat_dirty_id_ = true;

    if (res == 10) {
        sat_model_live_ = true;
        solved_max_var_ = max_var_;
        return SAT;
    }
    if (res == 20) return UNSAT;
    return UNKNOWN;
}

int32_t CadicalSolver::value(int32_t lit) const {
    if (lit == 0) return 0;
    int32_t v = lit > 0 ? lit : -lit;
    if (sat_model_live_) {
        if (v < 1 || v > solved_max_var_) return 0;
        int val = solver_->val(v);
        int8_t s = (val > 0) ? 1 : ((val < 0) ? -1 : 0);
        return lit > 0 ? s : -s;
    }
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
    snapshot_model_if_live();
    disconnect_prop();
    dirty_vars_ = true;
    return solver_->simplify();
}

int CadicalSolver::fixed(int32_t lit) const {
    return solver_->fixed(lit);
}

int CadicalSolver::propagate(std::vector<int32_t>& implied_lits) {
    implied_lits.clear();
    sat_model_live_ = false;
    solved_max_var_ = 0;
    disconnect_prop();
    lrat_concluded_ = false;
    for (int32_t a : pending_assumptions_) {
        solver_->assume(a);
    }
    pending_assumptions_.clear();
    model_snap_.clear();
    int res = solver_->propagate();
    dirty_vars_ = true;
    if (lrat_enabled_) lrat_dirty_id_ = true;
    if (res == 0 || res == 10) {
        std::vector<int> raw;
        solver_->implied(raw);
        implied_lits.reserve(raw.size());
        for (int l : raw) implied_lits.push_back(static_cast<int32_t>(l));
    }
    solver_->reset_assumptions();
    if (res == 20) return UNSAT;
    if (res == 10) return SAT;
    return UNKNOWN;
}

void CadicalSolver::set_phase(int32_t lit) {
    if (lit != 0 && std::abs(lit) <= max_var_) {
        snapshot_model_if_live();
        solver_->phase(lit);
    }
}

void CadicalSolver::unphase(int32_t lit) {
    if (lit != 0 && std::abs(lit) <= max_var_) {
        snapshot_model_if_live();
        solver_->unphase(lit);
    }
}

void CadicalSolver::set_conflict_limit(int64_t limit) {
    snapshot_model_if_live();
    int clamped = -1;
    if (limit >= 0) {
        clamped = (limit > std::numeric_limits<int>::max())
                      ? std::numeric_limits<int>::max()
                      : static_cast<int>(limit);
    }
    solver_->limit("conflicts", clamped);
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
