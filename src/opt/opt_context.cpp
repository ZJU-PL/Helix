#include "opt/opt_context.hpp"
#include "opt/opt_translator.hpp"
#include "opt/opt_worker.hpp"
#include "logic/exceptions.hpp"
#include "logic/formula_features.hpp"
#include "logic/smtlib_constants.hpp"

#include <fstream>
#include <iostream>
#include <unordered_set>

namespace helix::opt {

OptContext::OptContext(Theory& th) : th_(th) {}

OptContext::~OptContext() = default;

void OptContext::unwind_worker_pareto() {
    if (!worker_ || !worker_->pareto_blocks_active) return;
    worker_->pop_temp();
    worker_->pareto_blocks_active = false;
    worker_->pareto_blocked_count = 0;
    worker_->pareto_assumps.clear();
}

void OptContext::reset_worker() {
    worker_.reset();
}

void OptContext::reset_pareto() {
    unwind_worker_pareto();
    pareto_active_ = false;
    pareto1_done_ = false;
    pareto_points_.clear();
    pareto_assumps_.clear();
    ++pareto_epoch_;
}

void OptContext::reset_box() {
    box_active_ = false;
    box_index_ = 0;
    box_models_.clear();
    box_statuses_.clear();
    box_assumps_.clear();
}

void OptContext::clear_iterators() {
    reset_box();
    reset_pareto();
}

void OptContext::reset_objective_bounds() {
    for (auto& obj : objectives_) {
        if (obj.kind == ObjKind::MaxSmt) {
            Rational total = Rational::zero();
            for (const auto& sc : obj.softs) total = total.add(sc.weight);
            obj.lower = OptValue::zero();
            obj.upper = OptValue::from_rational(total);
        } else {
            obj.lower = OptValue::neg_inf();
            obj.upper = OptValue::pos_inf();
        }
    }
}

void OptContext::set_on_model(OptOnModelCallback cb) {
    on_model_cb_ = std::move(cb);
}

const OptModelSnapshot& OptContext::get_box_model(unsigned idx) const {
    if (idx >= objectives_.size()) {
        throw SMTLIBException("Box model index out of bounds");
    }
    if (idx < box_models_.size() && box_models_[idx].available) {
        return box_models_[idx];
    }
    return model_;
}

void OptContext::push() {
    hard_marks_.push_back(hard_.size());
    tracked_marks_.push_back(tracked_.size());
    init_marks_.push_back(init_vals_.size());
    obj_marks_.push_back(objectives_.size());
    soft_trail_marks_.push_back(soft_term_trail_.size());
    hard_cache_marks_.push_back(hard_cache_);
    reset_pareto();
    reset_box();
    if (worker_) {
        if (worker_->marks.size() + 1 != hard_marks_.size()) {
            reset_worker();
        } else {
            // Flush any pending level-k assertions/declarations before pushing level k+1
            // so they remain anchored in level k.
            worker_->sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
            worker_->push_scope();
        }
    }
}

void OptContext::pop(uint32_t levels) {
    if (levels > hard_marks_.size()) {
        throw SMTLIBException("Cannot pop beyond optimize scope stack level 0");
    }
    unwind_worker_pareto();
    for (uint32_t i = 0; i < levels; ++i) {
        hard_.resize(hard_marks_.back());
        hard_is_tracked_.resize(hard_marks_.back());
        hard_marks_.pop_back();
        tracked_.resize(tracked_marks_.back());
        tracked_marks_.pop_back();
        init_vals_.resize(init_marks_.back());
        init_marks_.pop_back();
        if (!hard_cache_marks_.empty()) {
            hard_cache_ = hard_cache_marks_.back();
            hard_cache_marks_.pop_back();
        } else {
            hard_cache_ = {};
        }
        size_t st_lim = soft_trail_marks_.back();
        soft_trail_marks_.pop_back();
        while (soft_term_trail_.size() > st_lim) {
            size_t oi = soft_term_trail_.back();
            soft_term_trail_.pop_back();
            objectives_[oi].softs.pop_back();
        }
        size_t obj_lim = obj_marks_.back();
        obj_marks_.pop_back();
        while (objectives_.size() > obj_lim) {
            if (objectives_.back().kind == ObjKind::MaxSmt) {
                soft_id_to_idx_.erase(objectives_.back().soft_id);
            }
            objectives_.pop_back();
        }
        if (worker_) {
            if (worker_->marks.empty()) {
                reset_worker();
            } else {
                worker_->pop_scope();
            }
        }
    }
    model_.available = false;
    unsat_core_.clear();
    last_result_ = LBool::UNKNOWN;
    reset_pareto();
    reset_box();
}

void OptContext::add_hard(Term* f) {
    if (!f || !f->sort()->is_bool_sort()) {
        throw SMTLIBException("Hard constraint must have sort Bool");
    }
    if (calling_on_model_) {
        for (size_t i = 0; i < hard_.size(); ++i) {
            if (hard_[i] == f && (i >= hard_is_tracked_.size() || !hard_is_tracked_[i])) return;
        }
        hard_.push_back(f);
        hard_is_tracked_.push_back(0);
        callback_extra_hard_.push_back(f);
        return;
    }
    hard_.push_back(f);
    hard_is_tracked_.push_back(0);
    reset_pareto();
    reset_box();
}

void OptContext::add_hard_tracked(Term* f, Term* track_lit) {
    if (!f || !f->sort()->is_bool_sort() || !track_lit || !track_lit->sort()->is_bool_sort()) {
        throw SMTLIBException("Tracked constraint and label must have sort Bool");
    }
    hard_.push_back(f);
    hard_is_tracked_.push_back(1);
    tracked_.emplace_back(f, track_lit);
    reset_pareto();
    reset_box();
}

unsigned OptContext::add_soft(Term* f, const Rational& weight, std::string_view id) {
    if (!f || !f->sort()->is_bool_sort()) {
        throw SMTLIBException("Soft constraint must have sort Bool");
    }
    if (!weight.is_rational() || weight.is_negative()) {
        throw SMTLIBException("Soft constraint weight must be finite and non-negative");
    }
    std::string key(id);
    auto it = soft_id_to_idx_.find(key);
    unsigned idx = 0;
    if (it == soft_id_to_idx_.end()) {
        idx = static_cast<unsigned>(objectives_.size());
        Objective obj;
        obj.kind = ObjKind::MaxSmt;
        obj.soft_id = key;
        obj.lower = OptValue::zero();
        obj.upper = OptValue::zero();
        objectives_.push_back(std::move(obj));
        soft_id_to_idx_.emplace(std::move(key), idx);
    } else {
        idx = it->second;
    }
    if (!weight.is_zero()) {
        objectives_[idx].softs.push_back({f, weight});
        soft_term_trail_.push_back(idx);
    }
    reset_pareto();
    reset_box();
    return idx;
}

unsigned OptContext::add_objective(Term* obj, bool is_max) {
    if (!obj) throw SMTLIBException("Objective term must not be null");
    Sort* rs = obj->sort()->real_sort();
    if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bitvec_sort()) {
        throw SMTLIBException("Objective must be Int, Real, or BitVec");
    }
    unsigned idx = static_cast<unsigned>(objectives_.size());
    Objective o;
    o.kind = is_max ? ObjKind::Maximize : ObjKind::Minimize;
    o.term = obj;
    objectives_.push_back(std::move(o));
    reset_pareto();
    reset_box();
    return idx;
}

void OptContext::set_initial_value(Term* var, Term* val) {
    if (!var || !val) throw SMTLIBException("Initial value var and value must not be null");
    init_vals_.emplace_back(var, val);
}

const OptContext::Objective& OptContext::objective(unsigned idx) const {
    if (idx >= objectives_.size()) throw SMTLIBException("Objective index out of bounds");
    return objectives_[idx];
}

Term* OptContext::get_objective_term(unsigned idx) const {
    const auto& o = objective(idx);
    if (o.kind == ObjKind::MaxSmt) {
        return build_soft_cost_term(th_, o.softs);
    }
    return o.term;
}

OptValue OptContext::get_lower_value(unsigned idx) const { return objective(idx).lower; }
OptValue OptContext::get_upper_value(unsigned idx) const { return objective(idx).upper; }

Term* OptContext::get_lower_term(unsigned idx) const {
    const auto& o = objective(idx);
    bool prefer_int = true;
    Sort* fallback_sort = nullptr;
    if (o.kind != ObjKind::MaxSmt && o.term) {
        fallback_sort = o.term->sort();
        if (fallback_sort->real_sort()->is_real_sort()) prefer_int = false;
    }
    return o.lower.to_term(th_, prefer_int, fallback_sort);
}

Term* OptContext::get_upper_term(unsigned idx) const {
    const auto& o = objective(idx);
    bool prefer_int = true;
    Sort* fallback_sort = nullptr;
    if (o.kind != ObjKind::MaxSmt && o.term) {
        fallback_sort = o.term->sort();
        if (fallback_sort->real_sort()->is_real_sort()) prefer_int = false;
    }
    return o.upper.to_term(th_, prefer_int, fallback_sort);
}

std::vector<Term*> OptContext::get_lower_vector(unsigned idx) const {
    return objective(idx).lower.to_vector_terms(th_);
}

std::vector<Term*> OptContext::get_upper_vector(unsigned idx) const {
    return objective(idx).upper.to_vector_terms(th_);
}

void OptContext::refresh_hard_feature_cache() const {
    if (hard_cache_.scanned_hard > hard_.size() || hard_cache_.scanned_tracked > tracked_.size()) {
        hard_cache_ = {};
    }
    if (hard_cache_.scanned_hard < hard_.size()) {
        std::span<Term* const> new_hard(hard_.data() + hard_cache_.scanned_hard,
                                        hard_.size() - hard_cache_.scanned_hard);
        hard_cache_.features.merge(scan_formula_features(new_hard));
        for (Term* hf : new_hard) {
            if (!hard_cache_.has_quant && contains_quantifier(hf)) {
                hard_cache_.has_quant = true;
            }
            if (hard_cache_.all_linear && !is_pure_linear_term(hf)) {
                hard_cache_.all_linear = false;
            }
        }
        hard_cache_.scanned_hard = hard_.size();
    }
    if (hard_cache_.scanned_tracked < tracked_.size()) {
        std::vector<Term*> new_tracked;
        new_tracked.reserve((tracked_.size() - hard_cache_.scanned_tracked) * 2);
        for (size_t i = hard_cache_.scanned_tracked; i < tracked_.size(); ++i) {
            if (tracked_[i].first) new_tracked.push_back(tracked_[i].first);
            if (tracked_[i].second) new_tracked.push_back(tracked_[i].second);
        }
        hard_cache_.features.merge(scan_formula_features(new_tracked));
        hard_cache_.scanned_tracked = tracked_.size();
    }
}

OptContext::WorkerState& OptContext::ensure_worker(bool pure_linear_mode,
                                                   bool has_maxsmt,
                                                   const std::vector<Term*>& assumptions) {
    // Derive effective worker logic via incremental FormulaFeatures when no explicit logic was set.
    Logics eff_logic = Logics::all_logic();
    bool use_named_set_logic = false;
    if (!params_.logic.empty() && !has_maxsmt) {
        use_named_set_logic = true;
        eff_logic = Logics::value_of(params_.logic);
    } else if (!has_maxsmt && !on_model_cb_ &&
               (!hard_.empty() || !tracked_.empty() || !objectives_.empty() || !assumptions.empty())) {
        refresh_hard_feature_cache();
        FormulaFeatures ff = hard_cache_.features;
        std::vector<Term*> extra_terms;
        extra_terms.reserve(objectives_.size() + assumptions.size());
        for (const auto& o : objectives_) {
            if (o.kind != ObjKind::MaxSmt && o.term) extra_terms.push_back(o.term);
        }
        for (Term* a : assumptions) {
            if (a) extra_terms.push_back(a);
        }
        if (!extra_terms.empty()) {
            ff.merge(scan_formula_features(extra_terms));
        }
        if (ff.has_int && ff.has_real) ff.has_int_real_mix = true;
        eff_logic = ff.resolve_effective_logic(th_.has_logic() ? &th_.logic() : nullptr);
    }

    if (worker_ &&
        worker_->matches_config(pure_linear_mode, has_maxsmt, params_, eff_logic, init_vals_.size()) &&
        worker_->marks.size() == hard_marks_.size() &&
        worker_->synced_hard_count <= hard_.size() &&
        worker_->synced_tracked_count <= tracked_.size()) {
        ++stats_.worker_reuses;
        const bool needs_sync =
            worker_->synced_hard_count < hard_.size() ||
            worker_->synced_tracked_count < tracked_.size() ||
            worker_->synced_init_count < init_vals_.size();
        // Never assert new base-level constraints while the temporary Pareto sub-scope is open.
        if (needs_sync && worker_->pareto_blocks_active) {
            unwind_worker_pareto();
        }
        if (!worker_->pareto_blocks_active) {
            worker_->sync_slice(*this, tracked_.size(), hard_.size(), init_vals_.size(), /*clone_decls=*/true);
        }
        return *worker_;
    }

    auto s = std::make_unique<HelixSolver>();
    s->set_option(":print-success", false);
    s->set_option(":produce-models", true);
    s->set_option(":produce-assertions", true);
    s->set_option(":produce-unsat-assumptions", true);
    // User assertions were already validated against the declared logic; the internal
    // worker synthesizes auxiliary proxy equations (e.g. (= @opt_i (- v1 v2))) and
    // MaxSMT cost sums that must not be rejected under strict QF_IDL/QF_RDL checks.
    s->set_option(":strict-logic-check", false);
    s->theory().set_global_declarations(th_.global_declarations());
    if (params_.timeout_ms > 0) s->set_option(":timeout", params_.timeout_ms);
    if (params_.rlimit > 0) s->set_option(":reproducible-resource-limit", params_.rlimit);
    if (params_.random_seed != 0) s->set_option(":random-seed", params_.random_seed);
    s->set_option(":sat-solver", params_.sat_solver);
    s->set_option(":sat-profile", params_.sat_profile);
    s->set_option(":mcsat", params_.mcsat_mode);
    s->set_option(":mcsat-na-mgcd", params_.mcsat_na_mgcd);
    s->set_option(":mcsat-na-nlsat", params_.mcsat_na_nlsat);
    s->set_option(":mcsat-na-bound", params_.mcsat_na_bound);
    s->set_option(":mcsat-na-bound-min", params_.mcsat_na_bound_min);
    s->set_option(":mcsat-na-bound-max", params_.mcsat_na_bound_max);
    s->set_option(":mcsat-l2o", params_.mcsat_l2o);
    s->set_option(":mcsat-partial-restart", params_.mcsat_partial_restart);
    // Keep internal worker core minimization off during MaxSMT/OMT iterations;
    // capture_worker_unsat_core() enables it solely for user-facing UNSAT cores.
    s->set_option(smtlib::CORE_MINIMIZE, false);
    if (pure_linear_mode) {
        s->set_option(":diff-logic-fast", false);
        s->set_option(":core-preproc", false);
    }
    if (use_named_set_logic) {
        s->set_logic(params_.logic);
    } else {
        s->theory().set_logic(eff_logic);
    }

    worker_ = std::make_unique<WorkerState>(th_, std::move(s));
    worker_->pure_linear_mode = pure_linear_mode;
    worker_->has_maxsmt = has_maxsmt;
    worker_->elim_quantifiers = params_.elim_quantifiers;
    worker_->logic = params_.logic;
    worker_->effective_logic = eff_logic;
    worker_->timeout_ms = params_.timeout_ms;
    worker_->rlimit = params_.rlimit;
    worker_->random_seed = params_.random_seed;
    worker_->sat_solver = params_.sat_solver;
    worker_->sat_profile = params_.sat_profile;
    worker_->mcsat_mode = params_.mcsat_mode;
    worker_->mcsat_na_mgcd = params_.mcsat_na_mgcd;
    worker_->mcsat_na_nlsat = params_.mcsat_na_nlsat;
    worker_->mcsat_na_bound = params_.mcsat_na_bound;
    worker_->mcsat_na_bound_min = params_.mcsat_na_bound_min;
    worker_->mcsat_na_bound_max = params_.mcsat_na_bound_max;
    worker_->mcsat_l2o = params_.mcsat_l2o;
    worker_->mcsat_partial_restart = params_.mcsat_partial_restart;
    worker_->core_minimize = params_.core_minimize;
    ++stats_.worker_builds;

    // Mirror existing push/pop scopes so future pop() stays in lockstep.
    // Only clone all user declarations at the leaf scope so inner-scope declarations
    // never leak into outer scopes of the worker Theory.
    const size_t n_scopes = hard_marks_.size();
    for (size_t lvl = 0; lvl <= n_scopes; ++lvl) {
        size_t h_end = (lvl < n_scopes) ? hard_marks_[lvl] : hard_.size();
        size_t t_end = (lvl < n_scopes) ? tracked_marks_[lvl] : tracked_.size();
        size_t i_end = (lvl < n_scopes) ? init_marks_[lvl] : init_vals_.size();
        worker_->sync_slice(*this, t_end, h_end, i_end, /*clone_decls=*/(lvl == n_scopes));
        if (lvl < n_scopes) {
            worker_->push_scope();
        }
    }
    return *worker_;
}

OptModelSnapshot OptContext::translate_model_from(
    HelixSolver& worker,
    const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
    const std::string& wmodel_str,
    const std::vector<ModelBuilder::FuncInterpData>& wfis,
    const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
    const std::vector<ModelBuilder::DivZeroEntry>& wdz,
    const std::vector<ModelBuilder::FpPartialEntry>& wfp,
    const std::vector<FunctionSymbol*>& wunmat_strings) {
    OptTranslator tr(worker.theory(), th_);
    OptModelSnapshot out;
    out.available = true;
    out.model_string = wmodel_str;
    out.const_interps.reserve(wconsts.size());
    for (const auto& [fn, val] : wconsts) {
        if (is_opt_internal_aux(fn) || !th_.lookup_declared_fun(fn->name())) continue;
        out.const_interps.emplace_back(tr.translate_fun(fn), tr.translate_term(val));
    }
    out.func_interps.reserve(wfis.size());
    for (const auto& rf : wfis) {
        if (is_opt_internal_aux(rf.fun) || !th_.lookup_declared_fun(rf.fun->name())) continue;
        ModelBuilder::FuncInterpData nf;
        nf.fun = tr.translate_fun(rf.fun);
        nf.else_val = tr.translate_term(rf.else_val);
        nf.entries.reserve(rf.entries.size());
        for (const auto& e : rf.entries) {
            ModelBuilder::FunEntry ne;
            ne.args.reserve(e.args.size());
            for (Term* a : e.args) ne.args.push_back(tr.translate_term(a));
            ne.ret = tr.translate_term(e.ret);
            nf.entries.push_back(std::move(ne));
        }
        out.func_interps.push_back(std::move(nf));
    }
    out.sort_universes.reserve(wunivs.size());
    for (const auto& [s, u] : wunivs) {
        Sort* ts = tr.translate_sort(s);
        std::vector<Term*> tu;
        tu.reserve(u.size());
        for (Term* t : u) tu.push_back(tr.translate_term(t));
        out.sort_universes.emplace_back(ts, std::move(tu));
    }
    out.div_zero_interps.reserve(wdz.size());
    for (const auto& e : wdz) {
        Term* tv = e.value ? tr.translate_term(e.value) : nullptr;
        if (tv) out.div_zero_interps.push_back({e.op, e.dividend, tv});
    }
    out.fp_partial_interps = wfp;
    out.unmaterialized_strings.reserve(wunmat_strings.size());
    for (FunctionSymbol* fn : wunmat_strings) {
        if (!fn || is_opt_internal_aux(fn) || !th_.lookup_declared_fun(fn->name())) continue;
        out.unmaterialized_strings.push_back(tr.translate_fun(fn));
    }
    return out;
}

OptModelSnapshot OptContext::translate_model_snapshot(HelixSolver& worker, const OptModelSnapshot& wsnap) {
    if (!wsnap.available) return OptModelSnapshot{};
    return translate_model_from(worker,
                                wsnap.const_interps, wsnap.model_string,
                                wsnap.func_interps, wsnap.sort_universes,
                                wsnap.div_zero_interps, wsnap.fp_partial_interps,
                                wsnap.unmaterialized_strings);
}

void OptContext::copy_model_from(HelixSolver& worker,
                                 const std::vector<std::pair<FunctionSymbol*, Term*>>& wconsts,
                                 const std::string& wmodel_str,
                                 const std::vector<ModelBuilder::FuncInterpData>& wfis,
                                 const std::vector<std::pair<Sort*, std::vector<Term*>>>& wunivs,
                                 const std::vector<ModelBuilder::DivZeroEntry>& wdz,
                                 const std::vector<ModelBuilder::FpPartialEntry>& wfp,
                                 const std::vector<FunctionSymbol*>& wunmat_strings) {
    model_ = translate_model_from(worker, wconsts, wmodel_str, wfis, wunivs, wdz, wfp, wunmat_strings);
}

void OptContext::emit_model_hooks(const OptModelSnapshot& snap) {
    if (!snap.available) return;
    if (params_.dump_models && !snap.model_string.empty()) {
        std::cout << snap.model_string << "\n" << std::flush;
    }
    if (!params_.solution_prefix.empty() && !snap.model_string.empty()) {
        std::string fname = params_.solution_prefix + std::to_string(model_dump_counter_++) + ".smt2";
        std::ofstream ofs(fname);
        if (ofs) {
            ofs << snap.model_string << "\n";
        }
    }
    if (on_model_cb_) {
        auto cb = on_model_cb_;
        struct Guard {
            bool& flag;
            explicit Guard(bool& f) : flag(f) { flag = true; }
            ~Guard() { flag = false; }
        } g(calling_on_model_);
        cb(snap);
    }
}

MaxSmtConfig OptContext::make_maxsmt_cfg(WorkerState& ws, bool enable_hooks) {
    MaxSmtConfig cfg;
    cfg.maxlex_enable = params_.maxlex_enable;
    cfg.enable_core_rotate = params_.enable_core_rotate;
    cfg.lp_relaxation = params_.maxres_lp_relaxation;
    cfg.lp_relaxation_rlimit = params_.lp_relaxation_rlimit;
    cfg.elim_01 = params_.elim_01;
    cfg.enable_sat = params_.enable_sat;
    cfg.enable_lns = params_.enable_lns;
    cfg.lns_conflicts = params_.lns_conflicts;
    cfg.enable_sls = params_.enable_sls;
    cfg.incremental = params_.incremental;
    cfg.sat_solver = params_.sat_solver;
    cfg.sat_profile = params_.sat_profile;
    cfg.timeout_ms = params_.timeout_ms;
    cfg.rlimit = params_.rlimit;
    cfg.random_seed = params_.random_seed;
    if (enable_hooks && (on_model_cb_ || params_.dump_models || !params_.solution_prefix.empty())) {
        cfg.on_model = [this, &ws](const OptModelSnapshot& wsnap) {
            OptModelSnapshot ts = translate_model_snapshot(*ws.solver, wsnap);
            emit_model_hooks(ts);
        };
        cfg.drain_extra_hard = [this, &ws]() {
            std::vector<Term*> out;
            if (callback_extra_hard_.empty()) return out;
            (void)ws.tr.clone_declarations();
            out.reserve(callback_extra_hard_.size());
            for (Term* f : callback_extra_hard_) {
                out.push_back(apply_lra_qe_if_needed(ws.solver->theory(),
                                                     ws.tr.translate_term(f),
                                                     ws.elim_quantifiers));
            }
            callback_extra_hard_.clear();
            return out;
        };
    }
    return cfg;
}

OptSmtConfig OptContext::make_optsmt_cfg(WorkerState& ws, bool enable_hooks) {
    OptSmtConfig cfg;
    cfg.bisect_rounds = params_.bisect_rounds;
    cfg.timeout_ms = params_.timeout_ms;
    cfg.rlimit = params_.rlimit;
    cfg.engine = params_.optsmt_engine;
    if (enable_hooks && (on_model_cb_ || params_.dump_models || !params_.solution_prefix.empty())) {
        cfg.on_model = [this, &ws](const OptModelSnapshot& wsnap) {
            OptModelSnapshot ts = translate_model_snapshot(*ws.solver, wsnap);
            emit_model_hooks(ts);
        };
        cfg.drain_extra_hard = [this, &ws]() {
            std::vector<Term*> out;
            if (callback_extra_hard_.empty()) return out;
            (void)ws.tr.clone_declarations();
            out.reserve(callback_extra_hard_.size());
            for (Term* f : callback_extra_hard_) {
                out.push_back(apply_lra_qe_if_needed(ws.solver->theory(),
                                                     ws.tr.translate_term(f),
                                                     ws.elim_quantifiers));
            }
            callback_extra_hard_.clear();
            return out;
        };
    }
    return cfg;
}

void OptContext::capture_worker_unsat_core(WorkerState& ws,
                                           const std::vector<Term*>& assumptions,
                                           bool had_assumps) {
    unsat_core_.clear();
    if (!had_assumps && tracked_.empty()) return;
    struct ScopedCoreMin {
        HelixSolver& s;
        bool active = false;
        ScopedCoreMin(HelixSolver& solver, bool en) : s(solver), active(en) {
            if (active) s.set_option(smtlib::CORE_MINIMIZE, true);
        }
        ~ScopedCoreMin() {
            if (active) s.set_option(smtlib::CORE_MINIMIZE, false);
        }
    } cm_guard(*ws.solver, params_.core_minimize);
    std::vector<Term*> raw = ws.solver->get_unsat_assumptions();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* a : raw) {
        Term* ta = ws.tr_back.translate_term(a);
        if (seen.insert(ta).second) unsat_core_.push_back(ta);
    }
    (void)assumptions;
}


} // namespace helix::opt
