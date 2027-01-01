#include "theory/user_propagator.hpp"

#include "convert/clausifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>

namespace helix {

namespace {

inline uint64_t pair_key(size_t a, size_t b) noexcept {
    if (a > b) std::swap(a, b);
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

} // namespace

UserPropagatorTheory::UserPropagatorTheory(DPLLEngine& engine,
                                           CClosure& cc,
                                           LinArSolve& linar,
                                           Clausifier& clausifier)
    : engine_(engine), cc_(cc), linar_(linar), clausifier_(clausifier) {}

void UserPropagatorTheory::init(void* user_ctx,
                                void* cb_handle,
                                PushCallback push_eh,
                                PopCallback pop_eh) {
    user_ctx_ = user_ctx;
    cb_handle_ = cb_handle ? cb_handle : static_cast<void*>(this);
    push_eh_ = std::move(push_eh);
    pop_eh_ = std::move(pop_eh);
    active_ = true;

    if (!hooks_installed_) {
        hooks_installed_ = true;
        cc_.add_app_listener([this](CCAppTerm* app) {
            if (!active_ || !created_eh_ || !app) return;
            FunctionSymbol* fn = app->func();
            if (!fn || !created_funs_.count(fn)) return;
            Term* ft = app->flat_term();
            if (!ft || !created_seen_.insert(ft).second) return;
            created_trail_.push_back(ft);
            force_push();
            bool prev = in_callback_;
            in_callback_ = true;
            try {
                created_eh_(user_ctx_, cb_handle_, ft);
            } catch (...) {
                in_callback_ = prev;
                throw;
            }
            in_callback_ = prev;
        });
    }
}

void UserPropagatorTheory::register_created_fun(FunctionSymbol* fn) {
    if (fn) created_funs_.insert(fn);
}

void UserPropagatorTheory::register_expr(Term* expr) {
    if (!expr) return;
    if (expr_to_idx_.count(expr)) return;
    if (in_callback_) {
        pending_register_.push_back(expr);
    } else {
        internalize_watched_now(expr);
    }
}

void UserPropagatorTheory::sync_registered_exprs() {
    if (pending_register_.empty()) return;
    std::vector<Term*> todo;
    todo.swap(pending_register_);
    for (Term* e : todo) {
        internalize_watched_now(e);
    }
}

void UserPropagatorTheory::internalize_watched_now(Term* expr) {
    if (!expr || expr_to_idx_.count(expr)) return;
    WatchedEntry we;
    we.expr = expr;
    we.is_bool = expr->sort() && expr->sort()->real_sort()->is_bool_sort();

    if (we.is_bool) {
        we.bool_lit = clausifier_.to_literal(expr);
        if (we.bool_lit.is_null()) return;
        DPLLAtom* a = we.bool_lit.get_atom();
        if (a->index_in_engine < 0) engine_.add_atom(a);
        // Also ensure CC representation when eq/diseq callbacks are registered
        if (eq_eh_ || diseq_eh_) {
            we.cc_term = clausifier_.create_cc_term(expr);
        }
    } else {
        we.cc_term = clausifier_.create_cc_term(expr);
        if (expr->sort() && expr->sort()->real_sort()->is_numeric_sort()) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
            if (!aff.is_constant()) {
                bool is_int = expr->sort()->real_sort()->is_int_sort();
                we.lin_var = linar_.get_or_create_affine_var(aff, is_int, we.lin_offset, we.lin_scale);
            }
        }
    }

    size_t idx = watched_.size();
    watched_.push_back(we);
    expr_to_idx_[expr] = idx;
    if (we.is_bool && !we.bool_lit.is_null()) {
        atom_to_watched_[we.bool_lit.get_atom()].push_back(idx);
        // If already decided on the trail, notify immediately!
        if (engine_.is_true(we.bool_lit)) {
            notify_fixed(expr, engine_.smt_theory().true_term(), {we.bool_lit});
        } else if (engine_.is_false(we.bool_lit)) {
            notify_fixed(expr, engine_.smt_theory().false_term(), {we.bool_lit.negate()});
        }
    }
}

void UserPropagatorTheory::force_push() {
    if (!active_) return;
    while (pending_user_pushes_ > 0) {
        --pending_user_pushes_;
        // Mark the oldest unpushed scope frame as user_pushed
        for (auto& sf : scope_stack_) {
            if (!sf.user_pushed) {
                sf.user_pushed = true;
                break;
            }
        }
        if (push_eh_) {
            bool prev = in_callback_;
            in_callback_ = true;
            try {
                push_eh_(user_ctx_, cb_handle_);
            } catch (...) {
                in_callback_ = prev;
                throw;
            }
            in_callback_ = prev;
        }
    }
}

void UserPropagatorTheory::push_internal_frame() {
    ScopeFrame sf;
    sf.fixed_mark = fixed_trail_.size();
    sf.eq_mark = eq_trail_.size();
    sf.diseq_mark = diseq_trail_.size();
    sf.diseq_scan_mark = diseq_scan_pos_;
    sf.watched_mark = watched_.size();
    sf.created_mark = created_trail_.size();
    sf.user_pushed = false;
    scope_stack_.push_back(sf);
    ++pending_user_pushes_;
}

void UserPropagatorTheory::pop_internal_frames(size_t count) {
    if (count == 0 || scope_stack_.empty()) return;
    if (count > scope_stack_.size()) count = scope_stack_.size();

    unsigned actual_user_pops = 0;
    ScopeFrame target;
    for (size_t i = 0; i < count; ++i) {
        target = scope_stack_.back();
        scope_stack_.pop_back();
        if (target.user_pushed) {
            ++actual_user_pops;
        } else if (pending_user_pushes_ > 0) {
            --pending_user_pushes_;
        }
    }

    while (fixed_trail_.size() > target.fixed_mark) {
        fixed_reasons_.erase(fixed_trail_.back());
        fixed_trail_.pop_back();
    }
    while (eq_trail_.size() > target.eq_mark) {
        reported_eqs_.erase(eq_trail_.back());
        eq_trail_.pop_back();
    }
    while (diseq_trail_.size() > target.diseq_mark) {
        reported_diseqs_.erase(diseq_trail_.back());
        diseq_trail_.pop_back();
    }
    diseq_scan_pos_ = target.diseq_scan_mark;
    while (created_trail_.size() > target.created_mark) {
        created_seen_.erase(created_trail_.back());
        created_trail_.pop_back();
    }
    while (watched_.size() > target.watched_mark) {
        const WatchedEntry& we = watched_.back();
        expr_to_idx_.erase(we.expr);
        if (we.is_bool && !we.bool_lit.is_null()) {
            auto ait = atom_to_watched_.find(we.bool_lit.get_atom());
            if (ait != atom_to_watched_.end()) {
                auto& vec = ait->second;
                vec.erase(std::remove(vec.begin(), vec.end(), watched_.size() - 1), vec.end());
                if (vec.empty()) atom_to_watched_.erase(ait);
            }
        }
        watched_.pop_back();
    }

    prop_queue_.clear();
    prop_reasons_.clear();
    pending_conflicts_.clear();
    pending_register_.clear();
    last_cc_merge_epoch_ = UINT64_MAX;

    if (actual_user_pops > 0 && pop_eh_) {
        bool prev = in_callback_;
        in_callback_ = true;
        try {
            pop_eh_(user_ctx_, cb_handle_, actual_user_pops);
        } catch (...) {
            in_callback_ = prev;
            throw;
        }
        in_callback_ = prev;
    }
}

void UserPropagatorTheory::notify_fixed(Term* expr, Term* val, std::vector<Literal> reasons) {
    if (!active_ || !expr || !val) return;
    if (fixed_reasons_.count(expr)) return;
    fixed_reasons_.emplace(expr, std::move(reasons));
    fixed_trail_.push_back(expr);
    if (!fixed_eh_) return;
    force_push();
    bool prev = in_callback_;
    in_callback_ = true;
    try {
        fixed_eh_(user_ctx_, cb_handle_, expr, val);
    } catch (...) {
        in_callback_ = prev;
        throw;
    }
    in_callback_ = prev;
    sync_registered_exprs();
}

void UserPropagatorTheory::check_fixed_non_bool() {
    if (!active_ || watched_.empty()) return;
    Theory& th = engine_.smt_theory();
    for (size_t i = 0; i < watched_.size(); ++i) {
        const WatchedEntry& we = watched_[i];
        if (we.is_bool || fixed_reasons_.count(we.expr)) continue;

        // 1. Check tight Simplex bounds (`lower == upper` with zero infinitesimal part)
        if (we.lin_var && we.lin_var->lower.is_finite() && we.lin_var->upper.is_finite() &&
            we.lin_var->lower == we.lin_var->upper && we.lin_var->lower.eps() == 0) {
            Rational vval = we.lin_var->lower.real().mul(we.lin_scale).add(we.lin_offset);
            Sort* s = we.expr->sort()->real_sort();
            Term* val_t = nullptr;
            if (s->is_int_sort() && vval.is_integral()) {
                val_t = th.numeral(vval.numerator(), s);
            } else if (s->is_real_sort()) {
                val_t = th.constant(vval, s);
            }
            if (val_t) {
                std::vector<Literal> rs;
                if (!we.lin_var->lower_reason.is_null()) rs.push_back(we.lin_var->lower_reason);
                if (!we.lin_var->upper_reason.is_null() &&
                    we.lin_var->upper_reason != we.lin_var->lower_reason) {
                    rs.push_back(we.lin_var->upper_reason);
                }
                notify_fixed(we.expr, val_t, std::move(rs));
                continue;
            }
        }

        // 2. Check congruence equivalence class for any constant member
        if (we.cc_term) {
            CCTerm* rep = we.cc_term->rep();
            if (rep) {
                for (CCTerm* cur : rep->members) {
                    Term* ft = cur ? cur->flat_term() : nullptr;
                    if (ft && ft->is_constant()) {
                        std::vector<Literal> rs;
                        if (we.cc_term != cur) cc_.explain_eq(we.cc_term, cur, rs);
                        notify_fixed(we.expr, ft, std::move(rs));
                        break;
                    }
                }
            }
        }
    }
}

void UserPropagatorTheory::check_equalities_and_disequalities() {
    if (!active_ || (!eq_eh_ && !diseq_eh_) || watched_.size() < 2) return;

    const uint64_t cur_epoch = cc_.merge_epoch();
    if (eq_eh_ && cur_epoch != last_cc_merge_epoch_) {
        last_cc_merge_epoch_ = cur_epoch;
        // Group watched CC terms by current representative in O(W)
        std::unordered_map<CCTerm*, std::vector<size_t>> by_rep;
        for (size_t i = 0; i < watched_.size(); ++i) {
            if (watched_[i].cc_term) {
                by_rep[watched_[i].cc_term->rep()].push_back(i);
            }
        }
        for (const auto& [rep, idxs] : by_rep) {
            if (idxs.size() < 2) continue;
            for (size_t a = 0; a < idxs.size(); ++a) {
                for (size_t b = a + 1; b < idxs.size(); ++b) {
                    uint64_t pk = pair_key(idxs[a], idxs[b]);
                    if (!reported_eqs_.insert(pk).second) continue;
                    eq_trail_.push_back(pk);
                    force_push();
                    bool prev = in_callback_;
                    in_callback_ = true;
                    try {
                        eq_eh_(user_ctx_, cb_handle_, watched_[idxs[a]].expr, watched_[idxs[b]].expr);
                    } catch (...) {
                        in_callback_ = prev;
                        throw;
                    }
                    in_callback_ = prev;
                    sync_registered_exprs();
                }
            }
        }
    }

    if (diseq_eh_) {
        const auto& dstack = cc_.diseq_stack();
        if (dstack.size() > diseq_scan_pos_) {
            std::unordered_map<CCTerm*, std::vector<size_t>> by_rep;
            for (size_t i = 0; i < watched_.size(); ++i) {
                if (watched_[i].cc_term) {
                    by_rep[watched_[i].cc_term->rep()].push_back(i);
                }
            }
            while (diseq_scan_pos_ < dstack.size()) {
                const auto& de = dstack[diseq_scan_pos_++];
                if (!de.a || !de.b) continue;
                auto ita = by_rep.find(de.a->rep());
                auto itb = by_rep.find(de.b->rep());
                if (ita == by_rep.end() || itb == by_rep.end()) continue;
                for (size_t ia : ita->second) {
                    for (size_t ib : itb->second) {
                        if (ia == ib) continue;
                        uint64_t pk = pair_key(ia, ib);
                        if (!reported_diseqs_.insert(pk).second) continue;
                        diseq_trail_.push_back(pk);
                        force_push();
                        bool prev = in_callback_;
                        in_callback_ = true;
                        try {
                            diseq_eh_(user_ctx_, cb_handle_, watched_[ia].expr, watched_[ib].expr);
                        } catch (...) {
                            in_callback_ = prev;
                            throw;
                        }
                        in_callback_ = prev;
                        sync_registered_exprs();
                    }
                }
            }
        }
    }
}

bool UserPropagatorTheory::propagate_consequence(
    std::span<Term* const> fixed_deps,
    std::span<const std::pair<Term*, Term*>> eq_deps,
    Term* conseq) {
    if (!active_) return false;
    Theory& th = engine_.smt_theory();
    if (conseq == th.true_term()) return false;

    std::vector<Literal> just;
    just.reserve(fixed_deps.size() + eq_deps.size() * 2);
    std::unordered_set<Literal, LiteralHash> seen;
    auto add_reason = [&](Literal l) {
        if (!l.is_null() && seen.insert(l).second) just.push_back(l);
    };

    for (Term* f : fixed_deps) {
        if (!f) continue;
        if (auto it = fixed_reasons_.find(f); it != fixed_reasons_.end()) {
            for (Literal l : it->second) add_reason(l);
            continue;
        }
        if (auto w = expr_to_idx_.find(f); w != expr_to_idx_.end()) {
            const WatchedEntry& we = watched_[w->second];
            if (we.is_bool && !we.bool_lit.is_null()) {
                if (engine_.is_true(we.bool_lit)) add_reason(we.bool_lit);
                else if (engine_.is_false(we.bool_lit)) add_reason(we.bool_lit.negate());
            }
        }
    }

    for (const auto& [a, b] : eq_deps) {
        if (!a || !b || a == b) continue;
        CCTerm* ca = cc_.get_cc_term(a);
        CCTerm* cb = cc_.get_cc_term(b);
        if (!ca || !cb || ca->rep() != cb->rep()) continue;
        std::vector<Literal> eq_rs;
        cc_.explain_eq(ca, cb, eq_rs);
        for (Literal l : eq_rs) add_reason(l);
    }

    // Conflict (conseq is null or false)
    if (!conseq || conseq == th.false_term()) {
        std::vector<Literal> cl;
        cl.reserve(just.size());
        for (Literal l : just) cl.push_back(l.negate());
        pending_conflicts_.push_back(engine_.make_theory_clause(std::move(cl), nullptr));
        return true;
    }

    Literal clit = clausifier_.to_literal(conseq);
    if (clit.is_null()) return false;
    if (clit.get_atom()->index_in_engine < 0) engine_.add_atom(clit.get_atom());
    if (engine_.is_true(clit)) return false;

    if (engine_.is_false(clit)) {
        std::vector<Literal> cl;
        cl.reserve(just.size() + 1);
        cl.push_back(clit);
        for (Literal l : just) cl.push_back(l.negate());
        pending_conflicts_.push_back(engine_.make_theory_clause(std::move(cl), nullptr));
        return true;
    }

    // Queue unit propagation `(/\ just) => clit`
    prop_queue_.push_back(PendingProp{clit, std::move(just)});
    return true;
}

bool UserPropagatorTheory::next_split(Term* expr, unsigned bit_idx, int phase) {
    if (!expr) {
        next_split_expr_ = nullptr;
        next_split_bit_ = 0;
        next_split_phase_ = 0;
        return true;
    }
    next_split_expr_ = expr;
    next_split_bit_ = bit_idx;
    next_split_phase_ = phase;
    return true;
}

Clause* UserPropagatorTheory::pop_pending_conflict() {
    if (pending_conflicts_.empty()) return nullptr;
    Clause* c = pending_conflicts_.front();
    pending_conflicts_.pop_front();
    return c;
}

Clause* UserPropagatorTheory::start_check() {
    if (!active_) return nullptr;
    sync_registered_exprs();
    // Re-check any level-0 fixed watched bool/arith terms
    for (const WatchedEntry& we : watched_) {
        if (we.is_bool && !we.bool_lit.is_null() && !fixed_reasons_.count(we.expr)) {
            if (engine_.is_true(we.bool_lit)) {
                notify_fixed(we.expr, engine_.smt_theory().true_term(), {we.bool_lit});
            } else if (engine_.is_false(we.bool_lit)) {
                notify_fixed(we.expr, engine_.smt_theory().false_term(), {we.bool_lit.negate()});
            }
        }
    }
    check_fixed_non_bool();
    check_equalities_and_disequalities();
    return pop_pending_conflict();
}

void UserPropagatorTheory::end_check() {}

Clause* UserPropagatorTheory::set_literal(Literal lit) {
    if (!active_) return nullptr;
    if (Clause* c = pop_pending_conflict()) return c;
    auto it = atom_to_watched_.find(lit.get_atom());
    if (it != atom_to_watched_.end()) {
        // Copy indices because callback may dynamically register new expressions
        std::vector<size_t> idxs = it->second;
        Theory& th = engine_.smt_theory();
        for (size_t wi : idxs) {
            if (wi >= watched_.size()) continue;
            const WatchedEntry& we = watched_[wi];
            Term* val = (lit == we.bool_lit) ? static_cast<Term*>(th.true_term())
                                             : static_cast<Term*>(th.false_term());
            notify_fixed(we.expr, val, {lit});
            if (Clause* c = pop_pending_conflict()) return c;
        }
    }
    return pop_pending_conflict();
}

void UserPropagatorTheory::backtrack_literal(Literal /*lit*/) {}

Clause* UserPropagatorTheory::checkpoint() {
    if (!active_) return nullptr;
    sync_registered_exprs();
    if (Clause* c = pop_pending_conflict()) return c;
    check_fixed_non_bool();
    if (Clause* c = pop_pending_conflict()) return c;
    check_equalities_and_disequalities();
    return pop_pending_conflict();
}

Clause* UserPropagatorTheory::final_check() {
    if (!active_) return nullptr;
    sync_registered_exprs();
    if (Clause* c = pop_pending_conflict()) return c;
    check_fixed_non_bool();
    if (Clause* c = pop_pending_conflict()) return c;
    check_equalities_and_disequalities();
    if (Clause* c = pop_pending_conflict()) return c;

    if (final_eh_) {
        force_push();
        bool prev = in_callback_;
        in_callback_ = true;
        try {
            final_eh_(user_ctx_, cb_handle_);
        } catch (...) {
            in_callback_ = prev;
            throw;
        }
        in_callback_ = prev;
        sync_registered_exprs();
    }
    return pop_pending_conflict();
}

Literal UserPropagatorTheory::get_propagated_literal() {
    while (!prop_queue_.empty()) {
        PendingProp pp = std::move(prop_queue_.front());
        prop_queue_.pop_front();
        if (engine_.is_true(pp.lit)) continue;
        if (engine_.is_false(pp.lit)) {
            std::vector<Literal> cl;
            cl.reserve(pp.reasons.size() + 1);
            cl.push_back(pp.lit);
            for (Literal r : pp.reasons) cl.push_back(r.negate());
            pending_conflicts_.push_back(engine_.make_theory_clause(std::move(cl), nullptr));
            continue;
        }
        prop_reasons_[pp.lit] = std::move(pp.reasons);
        return pp.lit;
    }
    return Literal();
}

Clause* UserPropagatorTheory::get_unit_clause(Literal lit) {
    auto it = prop_reasons_.find(lit);
    if (it == prop_reasons_.end()) return nullptr;
    std::vector<Literal> rs = std::move(it->second);
    prop_reasons_.erase(it);
    std::vector<Literal> cl;
    cl.reserve(rs.size() + 1);
    cl.push_back(lit);
    for (Literal r : rs) {
        if (!r.is_null()) cl.push_back(r.negate());
    }
    return engine_.make_theory_clause(std::move(cl), nullptr);
}

bool UserPropagatorTheory::invoke_on_binding(Term* quant, Term* inst) {
    if (!active_ || !on_binding_eh_) return true;
    force_push();
    bool prev = in_callback_;
    in_callback_ = true;
    bool allow = true;
    try {
        allow = on_binding_eh_(user_ctx_, cb_handle_, quant, inst);
    } catch (...) {
        in_callback_ = prev;
        throw;
    }
    in_callback_ = prev;
    sync_registered_exprs();
    return allow;
}

bool UserPropagatorTheory::select_decision(Literal& in_out_lit) {
    if (!active_) return false;
    if (!decide_eh_ && !next_split_expr_) return false;

    Theory& th = engine_.smt_theory();
    if (decide_eh_) {
        Term* t = in_out_lit.get_atom() ? in_out_lit.get_atom()->get_smt_formula(th) : th.true_term();
        if (!t) t = th.true_term();
        force_push();
        bool prev = in_callback_;
        in_callback_ = true;
        try {
            decide_eh_(user_ctx_, cb_handle_, t, 0u, in_out_lit.is_positive());
        } catch (...) {
            in_callback_ = prev;
            throw;
        }
        in_callback_ = prev;
        sync_registered_exprs();
    }

    if (next_split_expr_) {
        Term* target = next_split_expr_;
        int phase = next_split_phase_;
        next_split_expr_ = nullptr;
        next_split_bit_ = 0;
        next_split_phase_ = 0;
        if (target->sort() && target->sort()->real_sort()->is_bool_sort()) {
            Literal nl = clausifier_.to_literal(target);
            if (!nl.is_null()) {
                if (nl.get_atom()->index_in_engine < 0) engine_.add_atom(nl.get_atom());
                if (engine_.is_undecided(nl)) {
                    if (phase < 0) nl = nl.negate();
                    in_out_lit = nl;
                    return true;
                }
            }
        }
    }
    return false;
}

void UserPropagatorTheory::increased_decide_level(int /*level*/) {
    if (!active_) return;
    push_internal_frame();
}

void UserPropagatorTheory::decreased_decide_level(int level) {
    if (!active_) return;
    // Target scope stack size = solver_push_depth_ + level
    const size_t target_sz = solver_push_depth_ + static_cast<size_t>(std::max(0, level));
    if (scope_stack_.size() > target_sz) {
        pop_internal_frames(scope_stack_.size() - target_sz);
    }
}

void UserPropagatorTheory::backtrack_start() {
    prop_queue_.clear();
    prop_reasons_.clear();
    pending_conflicts_.clear();
}

Clause* UserPropagatorTheory::backtrack_complete() {
    return pop_pending_conflict();
}

void UserPropagatorTheory::backtrack_all() {
    if (!active_) return;
    if (scope_stack_.size() > solver_push_depth_) {
        pop_internal_frames(scope_stack_.size() - solver_push_depth_);
    }
    // DPLLEngine::backtrack_all() unwinds ALL trail literals including level 0,
    // and CClosure::backtrack_all() unwinds ALL merges and disequalities.
    // Reset trail-derived notification caches so re-asserted level-0 facts re-notify.
    fixed_reasons_.clear();
    fixed_trail_.clear();
    reported_eqs_.clear();
    eq_trail_.clear();
    reported_diseqs_.clear();
    diseq_trail_.clear();
    diseq_scan_pos_ = 0;
    for (auto& sf : scope_stack_) {
        sf.fixed_mark = 0;
        sf.eq_mark = 0;
        sf.diseq_mark = 0;
        sf.diseq_scan_mark = 0;
    }
    prop_queue_.clear();
    prop_reasons_.clear();
    pending_conflicts_.clear();
    last_cc_merge_epoch_ = UINT64_MAX;
}

void UserPropagatorTheory::push() {
    if (!active_) return;
    ++solver_push_depth_;
    push_internal_frame();
}

void UserPropagatorTheory::pop() {
    if (!active_) return;
    if (solver_push_depth_ > 0) --solver_push_depth_;
    if (scope_stack_.size() > solver_push_depth_) {
        pop_internal_frames(scope_stack_.size() - solver_push_depth_);
    }
}

} // namespace helix
