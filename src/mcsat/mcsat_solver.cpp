#include "mcsat/mcsat_solver.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <unordered_set>

namespace helix::mcsat {

// === PluginContext / TrailToken / Evaluator implementations ===

class McsatSolver::SolverEvaluator final : public Evaluator {
public:
    explicit SolverEvaluator(McsatSolver& solver) : solver_(solver) {}

    bool evaluates(TermId t, const McsatValue& expected,
                   std::vector<VariableId>& out_vars) const override {
        const TermId pos = unsigned_term(t);
        const TermKind k = solver_.terms_.kind(pos);

        if (k == TermKind::TERM_EQ) {
            return solver_.plugins_[solver_.uf_plugin_id_]->explain_evaluation(t, expected, out_vars);
        }
        if (k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0 || k == TermKind::ROOT_ATOM) {
            return solver_.plugins_[solver_.na_plugin_id_]->explain_evaluation(t, expected, out_vars);
        }
        if (k == TermKind::FF_POLY_EQ0) {
            return solver_.plugins_[solver_.ff_plugin_id_]->explain_evaluation(t, expected, out_vars);
        }
        if (solver_.terms_.is_bool(pos)) {
            return solver_.plugins_[solver_.bool_plugin_id_]->explain_evaluation(t, expected, out_vars);
        }
        return false;
    }

private:
    McsatSolver& solver_;
};

class McsatSolver::SolverPluginContext final : public PluginContext {
public:
    SolverPluginContext(McsatSolver& solver, uint32_t pid) : solver_(solver), pid_(pid) {}

    uint32_t plugin_id() const noexcept override { return pid_; }
    McsatTermTable& terms() noexcept override { return solver_.terms_; }
    const McsatTermTable& terms() const noexcept override { return solver_.terms_; }
    VariableDB& var_db() noexcept override { return solver_.var_db_; }
    const VariableDB& var_db() const noexcept override { return solver_.var_db_; }
    const Trail& trail() const noexcept override { return solver_.trail_; }
    const McsatOptions& options() const noexcept override { return solver_.options_; }
    const Evaluator* evaluator() const noexcept override { return solver_.evaluator_.get(); }

    void bump_variable(VariableId x, uint32_t n) override {
        solver_.var_queue_.bump(x, n);
    }
    double variable_activity(VariableId x) const noexcept override {
        return solver_.var_queue_.activity(x);
    }
    void set_variable_activity(VariableId x, double act) override {
        solver_.var_queue_.set_activity(x, act);
    }
    void request_top_decision(VariableId x) override {
        solver_.top_decision_vars_.push_back(x);
    }
    void hint_next_decision(VariableId x) override {
        solver_.hinted_decision_vars_.push_back(x);
    }
    void hint_value(VariableId x, const McsatValue& val) override {
        solver_.trail_.set_cached_value(x, val);
    }
    void request_restart() override { solver_.req_.restart = true; }
    void request_gc() override { solver_.req_.gc = true; }
    bool is_termination_requested() const noexcept override {
        return solver_.check_termination();
    }
    bool type_is_equality_sensitive(McsatSortId sort_id) override {
        return solver_.eq_sens_.is_type_sensitive(sort_id);
    }

private:
    McsatSolver& solver_;
    uint32_t pid_;
};

class McsatSolver::SolverTrailToken final : public TrailToken {
public:
    SolverTrailToken(McsatSolver& solver, uint32_t pid, VariableId decision_var = kNullVar)
        : solver_(solver), pid_(pid), decision_var_(decision_var) {}

    bool add(VariableId x, const McsatValue& value) override {
        return add_at_level(x, value, solver_.trail_.decision_level());
    }

    bool add_at_level(VariableId x, const McsatValue& value, uint32_t level) override {
        used_ = true;
        if (decision_var_ != kNullVar) {
            assert(x == decision_var_);
            solver_.trail_.add_decision(x, value, pid_);
            return true;
        }
        if (solver_.trail_.has_value(x)) {
            if (solver_.trail_.get_value(x) != value) {
                conflict();
                return false;
            }
            return true;
        }
        solver_.trail_.add_propagation(x, value, pid_, level);
        return true;
    }

    void conflict() override {
        used_ = true;
        solver_.trail_.set_inconsistent();
        solver_.plugin_in_conflict_ = pid_;
    }

    void lemma(TermId lemma_term) override {
        solver_.pending_lemmas_.push_back(lemma_term);
    }

    void definition_lemma(TermId lemma_term, TermId def_term) override {
        solver_.def_lemmas_.emplace_back(lemma_term, def_term);
    }

    bool used() const noexcept override { return used_; }

private:
    McsatSolver& solver_;
    uint32_t pid_;
    VariableId decision_var_;
    bool used_ = false;
};

// === McsatSolver ===

McsatSolver::McsatSolver(TerminationRequest* term_req)
    : term_req_(term_req),
      var_db_(terms_),
      trail_(var_db_),
      preprocessor_(terms_),
      eq_sens_(terms_),
      l2o_(terms_, var_db_) {
    var_db_.set_new_var_listener([this](VariableId v) {
        trail_.on_new_variable(v);
        var_queue_.on_new_variable(v);
    });
    evaluator_ = std::make_unique<SolverEvaluator>(*this);
    init_plugins();
}

McsatSolver::~McsatSolver() = default;

void McsatSolver::init_plugins() {
    plugins_.clear();
    plugin_ctxs_.clear();

    auto add = [&](std::unique_ptr<Plugin> p) -> uint32_t {
        uint32_t id = static_cast<uint32_t>(plugins_.size());
        auto ctx = std::make_unique<SolverPluginContext>(*this, id);
        p->construct(ctx.get());
        plugins_.push_back(std::move(p));
        plugin_ctxs_.push_back(std::move(ctx));
        return id;
    };

    bool_plugin_id_ = add(std::make_unique<BoolPlugin>());
    ite_plugin_id_ = add(std::make_unique<ItePlugin>());
    auto na = std::make_unique<NaPlugin>();
    na_plugin_ = na.get();
    na_plugin_id_ = add(std::move(na));
    auto ff = std::make_unique<FfPlugin>();
    ff_plugin_ = ff.get();
    ff_plugin_id_ = add(std::move(ff));
    auto uf = std::make_unique<UfPlugin>();
    uf_plugin_ = uf.get();
    uf_plugin_id_ = add(std::move(uf));
}

void McsatSolver::reset() {
    na_plugin_ = nullptr;
    ff_plugin_ = nullptr;
    uf_plugin_ = nullptr;
    plugins_.clear();
    plugin_ctxs_.clear();
    processing_reg_queue_ = false;
    pending_lemmas_.clear();
    def_lemmas_.clear();
    def_lemmas_asserted_ = 0;
    top_decision_vars_.clear();
    hinted_decision_vars_.clear();
    req_ = {};
    plugin_in_conflict_ = kAssertionSourceId;
    assumptions_decided_level_ = -1;
    level_to_assump_idx_.clear();
    unsat_assumption_indices_.clear();
    active_l2o_assumptions_.clear();
    user_scopes_.clear();
    inconsistent_push_calls_ = 0;
    elim_model_.clear();
    status_ = McsatStatus::IDLE;
    next_gc_var_threshold_ = 1024;
    stats_ = {};

    l2o_.clear();
    eq_sens_.clear();
    preprocessor_.clear();
    var_queue_.clear();
    trail_.clear();
    var_db_.clear();
    terms_.clear();

    init_plugins();
}

void McsatSolver::clear_search_state() {
    assumptions_decided_level_ = -1;
    level_to_assump_idx_.clear();
    if (!trail_.is_at_base_level()) {
        backtrack_to(trail_.decision_level_base(), true);
    }
    elim_model_.clear();
    status_ = McsatStatus::IDLE;
}

void McsatSolver::process_registration_queue() {
    if (processing_reg_queue_) return;
    processing_reg_queue_ = true;

    while (var_db_.has_pending_registrations()) {
        const VariableId v = var_db_.pop_pending_registration();
        const TermId pos_t = var_db_.get_term(v);
        const TermKind k = terms_.kind(pos_t);

        if (terms_.is_bool(pos_t)) {
            SolverTrailToken tok(*this, bool_plugin_id_);
            plugins_[bool_plugin_id_]->new_term_notify(pos_t, tok);
        }
        if (k == TermKind::ARITH_ITE || k == TermKind::TERM_ITE) {
            SolverTrailToken tok(*this, ite_plugin_id_);
            plugins_[ite_plugin_id_]->new_term_notify(pos_t, tok);
        }
        if (terms_.is_arith(pos_t) ||
            k == TermKind::POLY_EQ0 || k == TermKind::POLY_GE0 || k == TermKind::ROOT_ATOM) {
            SolverTrailToken tok(*this, na_plugin_id_);
            plugins_[na_plugin_id_]->new_term_notify(pos_t, tok);
        }
        if (terms_.is_ff(pos_t) || k == TermKind::FF_POLY_EQ0) {
            SolverTrailToken tok(*this, ff_plugin_id_);
            plugins_[ff_plugin_id_]->new_term_notify(pos_t, tok);
        }
        if (k == TermKind::UNINTERP_VAR || k == TermKind::UF_APP ||
            k == TermKind::SELECT || k == TermKind::STORE ||
            k == TermKind::CONST_ARRAY || k == TermKind::TERM_EQ ||
            k == TermKind::TERM_ITE || k == TermKind::BOOL_EQ ||
            k == TermKind::POLY_EQ0 || k == TermKind::FF_POLY_EQ0) {
            SolverTrailToken tok(*this, uf_plugin_id_);
            plugins_[uf_plugin_id_]->new_term_notify(pos_t, tok);
        }
    }

    processing_reg_queue_ = false;
}

void McsatSolver::flush_pending_lemmas() {
    while (trail_.is_consistent()) {
        std::vector<TermId> batch;
        if (!pending_lemmas_.empty()) {
            batch.swap(pending_lemmas_);
        }
        while (def_lemmas_asserted_ < def_lemmas_.size()) {
            batch.push_back(def_lemmas_[def_lemmas_asserted_++].first);
        }
        if (batch.empty()) break;

        for (TermId lem : batch) {
            if (!trail_.is_consistent()) break;
            if (trail_.is_at_base_level()) {
                assert_formula_raw(lem);
            } else {
                // Mid-search global theory tautology (e.g. ROW1 / TERM_ITE / Bool-ext):
                // install as a permanent clause into plugins so it survives backtracking.
                if (lem == kTrueTerm) continue;
                if (lem == kFalseTerm) {
                    trail_.set_inconsistent();
                    plugin_in_conflict_ = kAssertionSourceId;
                    break;
                }
                std::vector<TermId> lits;
                if (is_pos_term(lem) && terms_.kind(lem) == TermKind::OR) {
                    lits = terms_.node(lem).children;
                } else {
                    lits.push_back(lem);
                }
                for (TermId lit : lits) {
                    if (lit == kTrueTerm || lit == kFalseTerm) continue;
                    var_db_.get_or_create_var(unsigned_term(lit));
                }
                process_registration_queue();
                for (uint32_t pi = 0; trail_.is_consistent() && pi < plugins_.size(); ++pi) {
                    SolverTrailToken tok(*this, pi);
                    plugins_[pi]->new_lemma_notify(lits, tok);
                }
            }
        }
    }
}

void McsatSolver::assert_formula_raw(TermId f) {
    if (!trail_.is_consistent()) return;
    if (f == kTrueTerm) return;
    if (f == kFalseTerm) {
        trail_.set_inconsistent();
        plugin_in_conflict_ = kAssertionSourceId;
        return;
    }

    const TermId pos = unsigned_term(f);
    const VariableId v = var_db_.get_or_create_var(pos);
    process_registration_queue();
    if (!trail_.is_consistent()) return;

    const bool want = is_pos_term(f);
    if (!trail_.has_value(v)) {
        trail_.add_propagation(v, McsatValue::from_bool(want),
                               kAssertionSourceId, trail_.decision_level());
    } else if (trail_.get_bool_value(v) != want) {
        trail_.set_inconsistent();
        plugin_in_conflict_ = kAssertionSourceId;
        return;
    }

    propagate(false);
}

void McsatSolver::assert_formula(TermId f) {
    assert_formulas(std::span<const TermId>(&f, 1));
}

void McsatSolver::assert_formulas(std::span<const TermId> fs) {
    clear_search_state();
    if (!trail_.is_consistent()) return;

    // Re-assert defining equalities for any already-eliminated variables referenced inside
    // opaque theory subterms (UF_APP/SELECT/STORE/TERM_EQ/TERM_ITE) in this incremental batch.
    for (TermId f : fs) {
        std::vector<TermId> ref_defs;
        preprocessor_.collect_referenced_elim_defs(f, ref_defs);
        for (TermId def_eq : ref_defs) {
            eq_sens_.add_obligation(def_eq);
            l2o_.add_assertion(def_eq);
            assert_formula_raw(def_eq);
            flush_pending_lemmas();
            if (!trail_.is_consistent()) return;
        }
    }

    std::vector<TermId> pre;
    const bool allow_arith_elim = !(options_.na_bound && options_.na_bound_max >= 0);
    preprocessor_.preprocess_batch(fs, var_db_, pre, allow_arith_elim);

    for (TermId f : pre) {
        eq_sens_.add_obligation(f);
        l2o_.add_assertion(f);
        if (!trail_.is_consistent()) break;
        assert_formula_raw(f);
        flush_pending_lemmas();
    }
}

void McsatSolver::push_internal() {
    for (auto& p : plugins_) {
        p->push();
    }
}

void McsatSolver::pop_internal() {
    for (auto& p : plugins_) {
        p->pop();
    }
    auto& un = trail_.unassigned_log();
    for (VariableId v : un) {
        var_queue_.insert(v);
    }
    un.clear();
    hinted_decision_vars_.clear();
}

void McsatSolver::backtrack_to(uint32_t level, bool update_cache) {
    if (update_cache) {
        trail_.update_extra_cache();
    }
    while (trail_.decision_level() > level) {
        trail_.pop_level();
        pop_internal();
    }
}

void McsatSolver::push() {
    clear_search_state();
    if (!trail_.is_consistent()) {
        ++inconsistent_push_calls_;
        return;
    }
    user_scopes_.push_back(ScopeState{def_lemmas_.size()});
    push_internal();
    trail_.new_base_level();
    preprocessor_.push();
    eq_sens_.push();
    l2o_.push();
}

void McsatSolver::pop(uint32_t levels) {
    for (uint32_t l = 0; l < levels; ++l) {
        clear_search_state();
        pending_lemmas_.clear();
        if (inconsistent_push_calls_ > 0) {
            --inconsistent_push_calls_;
            status_ = McsatStatus::IDLE;
            continue;
        }
        assert(!user_scopes_.empty());
        const ScopeState s = user_scopes_.back();
        user_scopes_.pop_back();

        const uint32_t new_base = trail_.pop_base_level();
        backtrack_to(new_base, false);
        preprocessor_.pop();
        eq_sens_.pop();
        l2o_.pop();

        for (auto& p : plugins_) {
            p->on_user_pop(new_base);
        }
        notify_plugins(PluginEvent::SOLVER_POP);

        // Re-assert any theory definition lemmas created inside the popped scope
        // (they are globally valid tautologies for surviving TermIds in var_db_).
        if (def_lemmas_.size() > s.def_lemmas_size) {
            def_lemmas_asserted_ = s.def_lemmas_size;
            flush_pending_lemmas();
        }
        if (var_db_.live_count() >= next_gc_var_threshold_) {
            req_.gc = true;
        }
        status_ = McsatStatus::IDLE;
    }
}

void McsatSolver::notify_plugins(PluginEvent ev) {
    for (auto& p : plugins_) {
        p->event_notify(ev);
    }
}

bool McsatSolver::propagate(bool run_learning) {
    process_registration_queue();
    bool any_propagated = false;
    bool round_progress = false;
    uint32_t learning_rounds = 0;
    static constexpr uint32_t kMaxLearningRounds = 4;

    do {
        if (check_termination()) break;
        round_progress = false;
        for (uint32_t i = 0; trail_.is_consistent() && i < plugins_.size(); ++i) {
            SolverTrailToken tok(*this, i);
            plugins_[i]->propagate(tok);
            if (tok.used()) {
                round_progress = true;
                any_propagated = true;
            }
            process_registration_queue();
            if (!pending_lemmas_.empty() || def_lemmas_asserted_ < def_lemmas_.size()) {
                flush_pending_lemmas();
                round_progress = true;
                any_propagated = true;
            }
        }

        if (run_learning && learning_rounds < kMaxLearningRounds &&
            !round_progress && trail_.is_consistent() && trail_.is_at_base_level()) {
            ++learning_rounds;
            for (uint32_t i = 0; trail_.is_consistent() && i < plugins_.size(); ++i) {
                if (check_termination()) break;
                SolverTrailToken tok(*this, i);
                plugins_[i]->learn(tok);
                if (tok.used()) {
                    round_progress = true;
                    any_propagated = true;
                }
                process_registration_queue();
                if (!pending_lemmas_.empty()) {
                    flush_pending_lemmas();
                    round_progress = true;
                    any_propagated = true;
                }
            }
        }
    } while (round_progress && trail_.is_consistent());

    return any_propagated;
}

uint32_t McsatSolver::partial_restart_level() {
    const uint32_t base = trail_.decision_level_base();
    if (var_queue_.empty()) return base;

    double max_unassigned_act = -1.0;
    while (!var_queue_.empty()) {
        VariableId x = var_queue_.pop();
        if (var_db_.is_alive(x) && !trail_.has_value(x)) {
            max_unassigned_act = var_queue_.activity(x);
            var_queue_.insert(x);
            break;
        }
    }
    if (max_unassigned_act < 0.0) return base;

    const uint32_t cur_lvl = trail_.decision_level();
    for (VariableId v : trail_.elements()) {
        if (trail_.get_assignment_type(v) == AssignmentType::DECISION) {
            const uint32_t lv = trail_.get_level(v);
            if (lv > base && lv <= cur_lvl) {
                if (static_cast<int32_t>(lv) <= assumptions_decided_level_) continue;
                if (var_queue_.activity(v) < max_unassigned_act) {
                    return lv - 1;
                }
            }
        }
    }
    return base;
}

uint32_t McsatSolver::run_gc() {
    if (!trail_.is_consistent() || !trail_.is_at_base_level() ||
        assumptions_decided_level_ >= 0 || processing_reg_queue_ ||
        var_db_.has_pending_registrations() || !pending_lemmas_.empty() ||
        def_lemmas_asserted_ != def_lemmas_.size()) {
        return 0;
    }

    const uint32_t num_vars = var_db_.size();
    if (num_vars == 0) return 0;

    GcInfo gc(num_vars, terms_.num_terms());

    // 1. Mark all variables assigned on trail.
    for (VariableId v : trail_.elements()) {
        gc.mark(v);
    }

    // 2. Mark all user/model/theory base terms (preserving get_value, L2O, preprocessor).
    for (uint32_t vi = 0; vi < num_vars; ++vi) {
        const VariableId v = static_cast<VariableId>(vi);
        if (!var_db_.is_alive(v)) continue;
        const TermId pos_t = var_db_.get_term(v);
        switch (terms_.kind(pos_t)) {
            case TermKind::BOOL_VAR:
            case TermKind::ARITH_VAR:
            case TermKind::ARITH_CONST:
            case TermKind::FF_VAR:
            case TermKind::FF_CONST:
            case TermKind::UNINTERP_VAR:
            case TermKind::UF_APP:
            case TermKind::SELECT:
            case TermKind::STORE:
            case TermKind::CONST_ARRAY:
            case TermKind::ARITH_ITE:
            case TermKind::TERM_ITE:
                gc.mark(v);
                break;
            default:
                break;
        }
    }

    // 3. Mark definition lemmas and active assumptions.
    for (const auto& [lem, def] : def_lemmas_) {
        gc.mark_term_vars(lem, terms_, var_db_);
        gc.mark_term_vars(def, terms_, var_db_);
    }
    for (TermId a : active_l2o_assumptions_) {
        gc.mark_term_vars(a, terms_, var_db_);
    }

    // 4. Ask every plugin to mark its live roots (clauses, feasible-set reasons, EqGraph/WEQ).
    for (auto& p : plugins_) {
        p->gc_mark(gc);
    }

    // 5. Transitive subterm closure over all marked variables.
    while (gc.has_queued()) {
        const VariableId v = gc.pop_queued();
        if (var_db_.is_alive(v)) {
            gc.mark_term_vars(var_db_.get_term(v), terms_, var_db_);
        }
    }

    uint32_t reclaimed = 0;
    for (uint32_t vi = 0; vi < num_vars; ++vi) {
        const VariableId v = static_cast<VariableId>(vi);
        if (var_db_.is_alive(v) && !gc.is_marked(v)) {
            ++reclaimed;
        }
    }

    ++stats_.gc_runs;
    if (reclaimed > 0) {
        // 6. Sweep plugins BEFORE reclaiming VariableIds in var_db_.
        for (auto& p : plugins_) {
            p->gc_sweep(gc);
        }

        // 7. Scrub solver decision queues, trail caches, var_queue, and recycle VariableId slots.
        {
            size_t keep = 0;
            for (VariableId v : top_decision_vars_) {
                if (gc.is_marked(v)) top_decision_vars_[keep++] = v;
            }
            top_decision_vars_.resize(keep);
        }
        hinted_decision_vars_.clear();

        for (uint32_t vi = 0; vi < num_vars; ++vi) {
            const VariableId v = static_cast<VariableId>(vi);
            if (!var_db_.is_alive(v) || gc.is_marked(v)) continue;
            var_queue_.reset_var(v);
            trail_.reset_dead_var(v);
            var_db_.reclaim_var(v);
        }

        stats_.gc_vars_reclaimed += reclaimed;
    }

    next_gc_var_threshold_ = std::max<uint32_t>(1024u, var_db_.live_count() * 2u);
    return reclaimed;
}

uint32_t McsatSolver::force_gc_for_testing() {
    clear_search_state();
    for (auto& p : plugins_) {
        p->reduce_db();
    }
    return run_gc();
}

void McsatSolver::process_requests() {
    if (!req_.restart && !req_.gc && !req_.recache) return;

    bool full_restart = false;
    if (req_.restart) {
        req_.restart = false;
        trail_.update_extra_cache();
        uint32_t target = trail_.decision_level_base();
        const bool force_full = ((stats_.restarts % 3) == 2);
        if (options_.partial_restart && !req_.gc && !force_full) {
            target = partial_restart_level();
        }
        if (assumptions_decided_level_ >= 0 &&
            static_cast<int32_t>(target) < assumptions_decided_level_ &&
            target > trail_.decision_level_base()) {
            target = static_cast<uint32_t>(assumptions_decided_level_);
        }
        if (target == trail_.decision_level_base()) {
            full_restart = true;
            assumptions_decided_level_ = -1;
            level_to_assump_idx_.clear();
        }
        backtrack_to(target, false);
        ++stats_.restarts;
        if (full_restart) {
            notify_plugins(PluginEvent::SOLVER_RESTART);
        }
    }

    if (req_.gc && trail_.is_at_base_level() && assumptions_decided_level_ < 0) {
        req_.gc = false;
        for (auto& p : plugins_) {
            p->reduce_db();
        }
        run_gc();
    }

    if (req_.recache && trail_.is_at_base_level()) {
        req_.recache = false;
        if (options_.l2o && (req_.recache_round % 2 == 0)) {
            const bool use_cached = ((req_.recache_round / 2) % 3 != 2);
            const L2OResult lres = l2o_.run(trail_, *na_plugin_, use_cached, active_l2o_assumptions_);
            if (lres != L2OResult::SKIPPED) {
                if (lres == L2OResult::SOLUTION_FOUND) {
                    na_plugin_->on_l2o_hints_applied();
                }
                trail_.clear_extra_cache(/*keep_best=*/true);
            } else {
                trail_.recache(req_.recache_round / 2);
            }
        } else {
            const uint32_t rp = options_.l2o ? (req_.recache_round / 2) : req_.recache_round;
            trail_.recache(rp);
        }
        ++req_.recache_round;
    }
}

bool McsatSolver::decide_var(VariableId var, bool force_decision) {
    assert(var != kNullVar);
    assert(!trail_.has_value(var));

    uint32_t pid = na_plugin_id_;
    if (var_db_.is_bool(var)) {
        pid = bool_plugin_id_;
    } else if (var_db_.is_ff(var)) {
        pid = ff_plugin_id_;
    } else if (var_db_.is_uf_sort(var)) {
        pid = uf_plugin_id_;
    }
    SolverTrailToken tok(*this, pid, var);

    push_internal();
    plugins_[pid]->decide(var, tok, force_decision);

    if (!tok.used()) {
        pop_internal();
        return false;
    }

    ++stats_.decisions;
    assert(trail_.has_value(var));
    return true;
}

bool McsatSolver::decide() {
    assert(trail_.is_consistent());
    std::vector<VariableId> skipped;
    VariableId chosen = kNullVar;
    bool force_decision = false;

    while (true) {
        chosen = kNullVar;
        bool aux_choice = true;

        for (VariableId v : top_decision_vars_) {
            if (var_db_.is_alive(v) && !trail_.has_value(v)) {
                chosen = v;
                force_decision = true;
                break;
            }
        }

        if (chosen == kNullVar) {
            while (!hinted_decision_vars_.empty()) {
                VariableId v = hinted_decision_vars_.front();
                hinted_decision_vars_.pop_front();
                if (var_db_.is_alive(v) && !trail_.has_value(v)) {
                    chosen = v;
                    force_decision = true;
                    break;
                }
            }
        }

        if (chosen == kNullVar && options_.random_decision_freq > 0.0 && !var_queue_.empty()) {
            rng_state_ ^= rng_state_ >> 12;
            rng_state_ ^= rng_state_ << 25;
            rng_state_ ^= rng_state_ >> 27;
            double u = static_cast<double>((rng_state_ * 0x2545F4914F6CDD1DULL) >> 11) * (1.0 / 9007199254740992.0);
            if (u < options_.random_decision_freq) {
                VariableId rv = var_queue_.pick_random(rng_state_);
                if (rv != kNullVar && var_db_.is_alive(rv) && !trail_.has_value(rv)) {
                    chosen = rv;
                }
            }
        }

        if (chosen == kNullVar) {
            aux_choice = false;
            while (!var_queue_.empty()) {
                VariableId v = var_queue_.pop();
                if (var_db_.is_alive(v) && !trail_.has_value(v)) {
                    chosen = v;
                    break;
                }
            }
        }

        if (chosen != kNullVar) {
            if (decide_var(chosen, force_decision)) {
                break;
            }
            if (!aux_choice) {
                skipped.push_back(chosen);
            }
        } else {
            if (skipped.empty()) {
                break; // All variables assigned -> SAT!
            }
            for (VariableId v : skipped) {
                var_queue_.insert(v);
            }
            skipped.clear();
            force_decision = true;
        }
    }

    if (!skipped.empty() && chosen != kNullVar) {
        const double chosen_act = var_queue_.activity(chosen);
        for (VariableId sv : skipped) {
            var_queue_.set_activity(sv, chosen_act);
            var_queue_.insert(sv);
        }
    }

    return chosen != kNullVar;
}

bool McsatSolver::decide_one_of(const std::vector<TermId>& lits, TermId decision_bound) {
    uint32_t unassigned_count = 0;
    TermId chosen_lit = kNullTerm;
    VariableId chosen_var = kNullVar;

    for (TermId lit : lits) {
        const TermId pos = unsigned_term(lit);
        const VariableId v = var_db_.find_var(pos);
        assert(v != kNullVar);
        if (!trail_.has_value(v)) {
            ++unassigned_count;
            if (decision_bound == kNullTerm || pos > decision_bound) {
                chosen_lit = lit;
                chosen_var = v;
                break;
            }
        }
    }

    if (chosen_var != kNullVar) {
        push_internal();
        const bool val = is_pos_term(chosen_lit);
        trail_.add_decision(chosen_var, McsatValue::from_bool(val), kAssertionSourceId);
        ++stats_.decisions;
        return true;
    }

    if (unassigned_count > 0 && decision_bound != kNullTerm) {
        return decide_one_of(lits, kNullTerm);
    }
    return false;
}

uint32_t McsatSolver::compute_backtrack_level(uint32_t conflict_level) const noexcept {
    uint32_t lvl = std::max(trail_.decision_level_base(), conflict_level);
    if (assumptions_decided_level_ >= 0 &&
        static_cast<int32_t>(lvl) < assumptions_decided_level_) {
        lvl = static_cast<uint32_t>(assumptions_decided_level_);
    }
    return lvl;
}

void McsatSolver::add_lemma(const std::vector<TermId>& lemma, TermId decision_bound) {
    ++stats_.lemmas;

    std::vector<TermId> unassigned;
    uint32_t top_level = trail_.decision_level_base();
    bool already_satisfied = false;

    for (TermId disjunct : lemma) {
        if (disjunct == kFalseTerm) continue;
        if (disjunct == kTrueTerm) { already_satisfied = true; continue; }
        const TermId pos = unsigned_term(disjunct);
        const VariableId v = var_db_.get_or_create_var(pos);
        process_registration_queue();

        if (trail_.has_value(v)) {
            assert(trail_.get_value(v).is_bool());
            if (trail_.get_bool_value(v) == is_pos_term(disjunct)) {
                already_satisfied = true;
            }
            const uint32_t lv = trail_.get_level(v);
            if (lv > top_level) top_level = lv;
        } else {
            unassigned.push_back(disjunct);
        }
    }

    if (already_satisfied) {
        return;
    }

    if (unassigned.empty()) {
        // Every literal already evaluates to false at <= top_level.
        if (top_level <= trail_.decision_level_base()) {
            trail_.set_inconsistent();
            status_ = McsatStatus::UNSAT;
            return;
        }
    }

    const bool is_uip = (unassigned.size() == 1);
    if (is_uip) {
        if (assumptions_decided_level_ < 0 ||
            static_cast<int32_t>(top_level) >= assumptions_decided_level_) {
            backtrack_to(top_level, false);
        }
    }

    const uint32_t old_trail_size = trail_.size();
    for (uint32_t i = 0; i < plugins_.size(); ++i) {
        SolverTrailToken tok(*this, i);
        plugins_[i]->new_lemma_notify(lemma, tok);
    }

    propagate(false);
    const bool propagated = (trail_.size() > old_trail_size);

    if (trail_.is_consistent() && !unassigned.empty()) {
        bool any_true = false;
        for (TermId lit : unassigned) {
            VariableId v = var_db_.find_var(unsigned_term(lit));
            if (v != kNullVar && trail_.has_value(v)) {
                if (trail_.get_bool_value(v) == is_pos_term(lit)) {
                    any_true = true;
                    break;
                }
            }
        }
        bool decided = false;
        if (!any_true && !propagated) {
            decided = decide_one_of(unassigned, decision_bound);
        }
        (void)decided;
        assert(propagated || any_true || decided);
    }
}

void McsatSolver::analyze_assumption_conflict(Conflict& conflict, int64_t extra_assump_idx) {
    conflict.set_check_false(false);
    std::unordered_set<size_t> core_set;
    if (extra_assump_idx >= 0) {
        core_set.insert(static_cast<size_t>(extra_assump_idx));
    }

    const uint32_t base = trail_.decision_level_base();
    if (trail_.decision_level() > conflict.level() && conflict.level() >= base) {
        backtrack_to(conflict.level(), false);
    }

    std::vector<TermId> reasons;
    while (trail_.decision_level() > base && !trail_.empty()) {
        const VariableId var = trail_.back();
        if (trail_.get_assignment_type(var) == AssignmentType::DECISION) {
            if (conflict.contains_top_var(var) || conflict.contains_at_conflict_level(var)) {
                auto it = level_to_assump_idx_.find(trail_.get_level(var));
                if (it != level_to_assump_idx_.end()) {
                    core_set.insert(it->second);
                }
            }
            conflict.remove_decision_var(var);
            trail_.pop_decision();
            pop_internal();
            conflict.recompute_level_info();
        } else {
            if (trail_.get_level(var) == trail_.decision_level() && conflict.contains_top_var(var)) {
                const uint32_t src = trail_.get_source_id(var);
                reasons.clear();
                TermId subst = kNullTerm;
                if (src < plugins_.size()) {
                    subst = plugins_[src]->explain_propagation(var, reasons);
                } else {
                    subst = trail_.get_bool_value(var) ? kTrueTerm : kFalseTerm;
                }
                conflict.resolve_propagation(var, subst, reasons,
                    [na = na_plugin_](TermId tl, TermId pv, TermId sb, std::vector<TermId>& out) {
                        return na->eliminate_var_in_root_atom(tl, pv, sb, out);
                    });
                if (conflict.top_level_vars_count() == 0) {
                    conflict.recompute_level_info();
                }
            } else {
                trail_.pop_propagation();
            }
        }
    }

    backtrack_to(base, false);
    assumptions_decided_level_ = -1;
    level_to_assump_idx_.clear();

    unsat_assumption_indices_.assign(core_set.begin(), core_set.end());
    std::sort(unsat_assumption_indices_.begin(), unsat_assumption_indices_.end());
    status_ = McsatStatus::UNSAT;
}

void McsatSolver::analyze_conflict(uint32_t& restart_resource) {
    assert(plugin_in_conflict_ < plugins_.size());
    std::vector<TermId> reason;
    plugins_[plugin_in_conflict_]->get_conflict(reason);
    if (reason.empty()) {
        // Plugin aborted conflict explanation (timeout or CAD projection complexity limit).
        backtrack_to(trail_.decision_level_base(), false);
        assumptions_decided_level_ = -1;
        level_to_assump_idx_.clear();
        status_ = McsatStatus::UNKNOWN;
        return;
    }

    Conflict conflict(reason, true, *evaluator_, var_db_, trail_, terms_);

    uint32_t conflict_level = conflict.level();
    uint32_t bt_level = compute_backtrack_level(conflict_level);
    backtrack_to(bt_level, false);

    TermId decision_bound = kNullTerm;

    while (true) {
        if (assumptions_decided_level_ >= 0 &&
            static_cast<int32_t>(conflict_level) <= assumptions_decided_level_) {
            analyze_assumption_conflict(conflict, -1);
            return;
        }
        if (conflict_level <= trail_.decision_level_base()) {
            unsat_assumption_indices_.clear();
            backtrack_to(trail_.decision_level_base(), false);
            status_ = McsatStatus::UNSAT;
            return;
        }

        if (conflict.top_level_vars_count() == 1) {
            const VariableId top_var = conflict.get_single_top_level_var();
            const bool top_is_decision =
                (trail_.get_assignment_type(top_var) == AssignmentType::DECISION);
            // [backjump-learn]: valid when only one literal has top_var, provided:
            //   1. We never stop on a theory propagation (must resolve it so e.g. eval conflicts
            //      {P, ~P} substitute top_var out of P rather than learning tautology P \/ ~P), and
            //   2. We never stop on a Boolean propagation whose literal's complement is already
            //      in the conflict clause (again would learn tautology P \/ ~P).
            if (conflict.literal_count_of(top_var) == 1 &&
                (top_is_decision ||
                 (var_db_.is_bool(top_var) && !conflict.single_literal_has_complement(top_var)))) {
                // [backjump-learn]
                break;
            }
            if (top_is_decision) {
                // [backjump-decide]
                decision_bound = var_db_.get_term(top_var);
                break;
            }
        }

        const VariableId var = trail_.back();
        assert(trail_.get_assignment_type(var) != AssignmentType::DECISION);

        if (trail_.get_level(var) == conflict_level && conflict.contains_top_var(var)) {
            const uint32_t src = trail_.get_source_id(var);
            assert(src < plugins_.size());
            reason.clear();
            const TermId subst = plugins_[src]->explain_propagation(var, reason);
            conflict.resolve_propagation(var, subst, reason,
                [na = na_plugin_](TermId tl, TermId pv, TermId sb, std::vector<TermId>& out) {
                    return na->eliminate_var_in_root_atom(tl, pv, sb, out);
                });
        } else {
            trail_.pop_propagation();
        }

        if (conflict.top_level_vars_count() == 0) {
            conflict.recompute_level_info();
            conflict_level = conflict.level();
            bt_level = compute_backtrack_level(conflict_level);
            backtrack_to(bt_level, false);
        }
    }

    assert(conflict.top_level_vars_count() == 1);
    assert(conflict.level() == trail_.decision_level());

    // Back out of the conflict decision level before installing the lemma.
    backtrack_to(trail_.decision_level() - 1, true);

    const std::vector<TermId>& disjuncts = conflict.disjuncts();
    add_lemma(disjuncts, decision_bound);

    // Bump all variables participating in resolution.
    for (const auto& [v, cnt] : conflict.all_vars()) {
        var_queue_.bump(v, cnt);
    }

    if (var_db_.live_count() >= next_gc_var_threshold_) {
        req_.gc = true;
    }

    restart_resource += 1;
}

bool McsatSolver::check_termination() const noexcept {
    if (term_req_ && term_req_->is_termination_requested()) return true;
    if (options_.resource_limit > 0 &&
        (stats_.conflicts + stats_.decisions) >= options_.resource_limit) {
        return true;
    }
    return false;
}

void McsatSolver::build_reconstructed_model() {
    elim_model_.clear();
    preprocessor_.reconstruct_model(
        [this](TermId pos_var, McsatValue& out) -> bool {
            auto eit = elim_model_.find(pos_var);
            if (eit != elim_model_.end()) {
                out = eit->second;
                return true;
            }
            const VariableId v = var_db_.find_var(pos_var);
            if (v != kNullVar && trail_.has_value(v)) {
                out = trail_.get_value(v);
                return true;
            }
            return false;
        },
        [this](TermId pos_var, const McsatValue& val) {
            const VariableId v = var_db_.find_var(pos_var);
            if (v != kNullVar && trail_.has_value(v)) return;
            elim_model_[pos_var] = val;
        });
}

McsatStatus McsatSolver::solve() {
    return solve_with_assumptions(std::span<const TermId>{});
}

McsatStatus McsatSolver::solve_with_assumptions(std::span<const TermId> assumptions) {
    clear_search_state();
    unsat_assumption_indices_.clear();

    if (!trail_.is_consistent()) {
        status_ = McsatStatus::UNSAT;
        return status_;
    }

    flush_pending_lemmas();
    if (!trail_.is_consistent()) {
        status_ = McsatStatus::UNSAT;
        return status_;
    }

    // Prepare assumptions (apply preprocessor substitutions and register variables).
    struct ActiveAssump {
        size_t orig_idx;
        TermId lit;
        VariableId var;
        bool want;
    };
    std::vector<ActiveAssump> active_assumps;
    active_assumps.reserve(assumptions.size());
    active_l2o_assumptions_.clear();
    active_l2o_assumptions_.reserve(assumptions.size());
    struct AssumpScopeGuard {
        McsatSolver& s;
        ~AssumpScopeGuard() {
            s.active_l2o_assumptions_.clear();
            s.eq_sens_.clear_assumptions();
        }
    } assump_guard{*this};

    for (size_t i = 0; i < assumptions.size(); ++i) {
        std::vector<TermId> ref_defs;
        preprocessor_.collect_referenced_elim_defs(assumptions[i], ref_defs);
        for (TermId def_eq : ref_defs) {
            eq_sens_.add_obligation(def_eq);
            l2o_.add_assertion(def_eq);
            assert_formula_raw(def_eq);
            flush_pending_lemmas();
            if (!trail_.is_consistent()) {
                status_ = McsatStatus::UNSAT;
                return status_;
            }
        }

        TermId lit = preprocessor_.apply(assumptions[i]);
        if (lit == kTrueTerm) continue;
        if (lit == kFalseTerm) {
            unsat_assumption_indices_ = {i};
            status_ = McsatStatus::UNSAT;
            return status_;
        }
        const TermId pos = unsigned_term(lit);
        const VariableId v = var_db_.get_or_create_var(pos);
        process_registration_queue();
        flush_pending_lemmas();
        if (!trail_.is_consistent()) {
            status_ = McsatStatus::UNSAT;
            return status_;
        }
        active_assumps.push_back(ActiveAssump{i, lit, v, is_pos_term(lit)});
        active_l2o_assumptions_.push_back(lit);
    }

    eq_sens_.set_assumptions(active_l2o_assumptions_);

    rng_state_ = options_.random_seed ? options_.random_seed : 11350294ULL;
    notify_plugins(PluginEvent::SOLVER_START);

    LubyState luby;
    luby.reset(options_.restart_interval);
    uint32_t restart_resource = 0;

    uint64_t recache_limit = stats_.conflicts + (options_.l2o ? 50ULL : 500ULL);
    uint32_t recache_round = 0;
    bool run_learning = true;
    size_t assump_cursor = 0;

    while (true) {
        if (check_termination()) {
            backtrack_to(trail_.decision_level_base(), false);
            assumptions_decided_level_ = -1;
            level_to_assump_idx_.clear();
            status_ = McsatStatus::UNKNOWN;
            return status_;
        }

        if (trail_.is_consistent() && restart_resource > luby.threshold) {
            restart_resource = 0;
            luby.next();
            req_.restart = true;
        }

        if (req_.restart || req_.gc || req_.recache) {
            const bool was_restart = req_.restart;
            process_requests();
            if (was_restart && assumptions_decided_level_ < 0) {
                assump_cursor = 0;
            }
        }

        propagate(run_learning);
        run_learning = false;

        if (!trail_.is_consistent()) {
            goto handle_conflict;
        }

        if (trail_.is_at_base_level() && stats_.conflicts > recache_limit) {
            ++recache_round;
            req_.recache = true;
            double lg = std::log10(static_cast<double>(recache_round + 9));
            const double scale = options_.l2o ? 50.0 : 250.0;
            recache_limit = stats_.conflicts +
                static_cast<uint64_t>(static_cast<double>(recache_round) * lg * lg * lg * scale);
            continue;
        }

        // Decide next assumption if any remain.
        if (assump_cursor < active_assumps.size()) {
            bool decided_one = false;
            while (assump_cursor < active_assumps.size() && trail_.is_consistent()) {
                const auto& a = active_assumps[assump_cursor++];
                if (trail_.has_value(a.var)) {
                    if (trail_.get_bool_value(a.var) != a.want) {
                        // Assumption conflicts with an existing propagation/assertion!
                        Conflict conflict({negate_term(a.lit)}, false,
                                          *evaluator_, var_db_, trail_, terms_);
                        analyze_assumption_conflict(conflict, static_cast<int64_t>(a.orig_idx));
                        return status_;
                    }
                    continue;
                }
                push_internal();
                trail_.add_decision(a.var, McsatValue::from_bool(a.want), kAssertionSourceId);
                assumptions_decided_level_ = static_cast<int32_t>(trail_.decision_level());
                level_to_assump_idx_[trail_.decision_level()] = a.orig_idx;
                ++stats_.decisions;
                decided_one = true;
                break;
            }
            if (decided_one) continue;
            if (!trail_.is_consistent()) goto handle_conflict;
        }

        // Make a search decision.
        if (decide()) {
            continue;
        }

        if (!trail_.is_consistent()) {
            goto handle_conflict;
        }

        // All variables assigned and consistent -> SAT!
        status_ = McsatStatus::SAT;
        build_reconstructed_model();
        return status_;

    handle_conflict:
        ++stats_.conflicts;
        notify_plugins(PluginEvent::SOLVER_CONFLICT);

        if (trail_.is_at_base_level()) {
            unsat_assumption_indices_.clear();
            status_ = McsatStatus::UNSAT;
            return status_;
        }

        analyze_conflict(restart_resource);
        if (status_ == McsatStatus::UNSAT || status_ == McsatStatus::UNKNOWN) {
            return status_;
        }

        var_queue_.decay_activities();
    }
}

bool McsatSolver::get_value(TermId pos_term, McsatValue& out) const {
    if (status_ != McsatStatus::SAT) return false;
    pos_term = unsigned_term(pos_term);

    auto eit = elim_model_.find(pos_term);
    if (eit != elim_model_.end()) {
        out = eit->second;
        return true;
    }

    const VariableId v = var_db_.find_var(pos_term);
    if (v != kNullVar && trail_.has_value(v)) {
        out = trail_.get_value(v);
        return true;
    }
    return false;
}

} // namespace helix::mcsat
