#include "opt/optsmt_internal.hpp"

#include <algorithm>
#include <chrono>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

using namespace detail;

SymbaBoxResult optimize_box_symba(HelixSolver& s,
                                  const std::vector<BoxObjectiveSpec>& specs,
                                  const OptSmtConfig& cfg) {
    SymbaBoxResult out;
    out.results.resize(specs.size());
    if (specs.empty()) return out;

    Theory& th = s.theory();
    const size_t n = specs.size();

    struct SymbaItem {
        Term* orig = nullptr;
        Term* max_obj = nullptr;
        Term* proxy_var = nullptr;
        bool is_max = true;
        bool is_real = false;
        bool is_int = false;
        bool is_bv = false;
        uint32_t bv_width = 0;
        bool pure_lin = false;
        bool closed = false;
        bool force_fallback = false;
        bool has_initial_bound = false;
        OptValue best = OptValue::neg_inf();
        uint32_t stagnant_steps = 0;
        uint32_t global_iters = 0;
    };

    std::vector<SymbaItem> items(n);
    std::vector<size_t> arith_idxs;
    static uint64_t symba_ctr = 0;
    auto finalize_item = [&](size_t i, LBool st, const OptValue& raw_lo, const OptValue& raw_hi,
                             const std::string& reason = "") {
        auto& it = items[i];
        it.closed = true;
        out.results[i].status = st;
        out.results[i].reason_unknown = reason;
        OptValue lo = adjust_result_val(raw_lo, it.is_max, it.is_bv, it.bv_width);
        OptValue hi = adjust_result_val(raw_hi, it.is_max, it.is_bv, it.bv_width);
        if (!it.is_max) std::swap(lo, hi);
        out.results[i].lower = std::move(lo);
        out.results[i].upper = std::move(hi);
        if (st == LBool::UNKNOWN && out.overall == LBool::SAT) {
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = reason;
        }
    };

    for (size_t i = 0; i < n; ++i) {
        auto& it = items[i];
        it.orig = specs[i].term;
        it.is_max = specs[i].is_max;
        Sort* rs = it.orig ? it.orig->sort()->real_sort() : nullptr;
        if (!rs || (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bitvec_sort())) {
            out.results[i].status = LBool::UNKNOWN;
            out.results[i].reason_unknown = "objective must be Int, Real, or BitVec";
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = out.results[i].reason_unknown;
            it.closed = true;
            continue;
        }
        it.is_real = rs->is_real_sort();
        it.is_int = rs->is_int_sort();
        it.is_bv = rs->is_bitvec_sort();
        it.bv_width = it.is_bv ? rs->bitvec_width() : 0;
        it.pure_lin = specs[i].pure_linear_safe && (it.is_real || it.is_int);
        it.max_obj = it.is_max ? it.orig : mk_neg_term(th, it.orig);
        if (it.is_real || it.is_int) {
            if (specs[i].initial_bound.has_value()) {
                OptValue raw_init = it.is_max ? *specs[i].initial_bound
                                              : specs[i].initial_bound->negate();
                if (raw_init.is_pos_inf()) {
                    it.best = OptValue::pos_inf();
                    it.has_initial_bound = true;
                    finalize_item(i, LBool::SAT, OptValue::pos_inf(), OptValue::pos_inf());
                    continue;
                }
                if (raw_init.is_finite()) {
                    if (it.is_int) {
                        if (raw_init.eps_coeff < 0) {
                            raw_init = OptValue::from_rational(
                                raw_init.finite.ceil().sub(Rational::one()), 0);
                        } else if (!raw_init.finite.is_integral()) {
                            raw_init = OptValue::from_rational(raw_init.finite.floor(), 0);
                        } else {
                            raw_init.eps_coeff = 0;
                        }
                    }
                    it.best = std::move(raw_init);
                    it.has_initial_bound = true;
                }
            }
            if (it.pure_lin) {
                if (it.is_max && it.orig->is_application() &&
                    it.orig->as_app()->num_params() == 0 &&
                    it.orig->as_app()->function()->is_uninterpreted()) {
                    // Direct 0-ary uninterpreted constant is already a native Simplex variable!
                    it.proxy_var = it.orig;
                } else {
                    std::string nm = "@symba_" + std::to_string(symba_ctr++);
                    it.proxy_var = th.term(th.get_or_create_fresh_aux_fun(nm, {}, rs));
                }
            }
            arith_idxs.push_back(i);
        }
    }

    auto capture_out_model = [&]() {
        if (!cfg.capture_models && !cfg.on_model) return;
        out.have_model = true;
        capture_solver_model(s, out.const_model, out.model_string,
                             out.func_interps, out.sort_universes, out.div_zero_interps,
                             out.fp_partial_interps, out.unmaterialized_strings);
        if (cfg.on_model) {
            OptModelSnapshot snap;
            snap.available = true;
            snap.const_interps = out.const_model;
            snap.model_string = out.model_string;
            snap.func_interps = out.func_interps;
            snap.sort_universes = out.sort_universes;
            snap.div_zero_interps = out.div_zero_interps;
            snap.fp_partial_interps = out.fp_partial_interps;
            snap.unmaterialized_strings = out.unmaterialized_strings;
            cfg.on_model(snap);
        }
    };

    auto capture_item_model = [&](size_t i) {
        if (!cfg.capture_models) return;
        out.results[i].model = capture_solver_model_snapshot(s);
    };

    auto eval_and_update = [&](size_t i, bool& improved_any) {
        auto& it = items[i];
        if (it.closed) return;
        Rational rval = Rational::zero();
        if (!term_to_rational(eval_term(s, it.max_obj), rval)) return;
        OptValue cand = OptValue::from_rational(rval, 0);
        if (cand > it.best) {
            it.best = cand;
            it.stagnant_steps = 0;
            improved_any = true;
            capture_item_model(i);
        }
    };

    ScopedOptBudget budget(s, cfg.timeout_ms, cfg.rlimit);
    auto checked_sat = [&]() -> LBool {
        LBool r = s.check_sat();
        const uint64_t ticks = 8ULL + s.last_resource_used();
        budget.charge(ticks);
        out.resource_used += ticks;
        return r;
    };

    if (!arith_idxs.empty()) {
        ScopedPop sc(s);
        bool all_have_finite_init = true;
        for (size_t i : arith_idxs) {
            if (!items[i].has_initial_bound) all_have_finite_init = false;
            if (items[i].proxy_var && items[i].proxy_var != items[i].max_obj) {
                s.assert_term(th.mk_eq(items[i].proxy_var, items[i].max_obj));
            }
        }

        // Cooperative Simplex vertex/ray jumps on the current SAT Boolean branch.
        auto probe_simplex_on_branch = [&](size_t i) {
            auto& it = items[i];
            if (it.closed || !it.proxy_var || !s.has_simplex_model()) return;
            LinVar* lv = s.linar()->find_base_var(it.proxy_var);
            if (!lv) return;
            auto opt_r = s.linar()->optimize_var_max(lv);
            if (opt_r.status == LinArSolve::OptResult::UNBOUNDED) {
                finalize_item(i, LBool::SAT, OptValue::pos_inf(), OptValue::pos_inf());
                return;
            }
            if (opt_r.status == LinArSolve::OptResult::OPTIMAL) {
                s.invalidate_model();
                const bool violated_diseq = s.linar()->has_violated_active_diseq();
                if (it.is_real && (s.linar()->has_fractional_or_eps_int_var() ||
                                   (s.linar()->has_int_vars() && violated_diseq))) {
                    // Mixed-LIRA fractional Int relaxation or Int+diseq open boundary:
                    // do not accept the relaxed vertex; let the cooperative advancing
                    // disjunction try to close in 1 UNSAT call first, and if progress
                    // stagnates (`stagnant_steps >= 4 || global_iters >= 16`), fall back
                    // to `optimize_objective`'s exact fixed-Int-slice optimizer.
                    return;
                }
                if (it.is_real) {
                    Rational rval = opt_r.value.real();
                    int8_t eps = opt_r.value.eps().is_negative() ? -1 : 0;
                    OptValue cand = OptValue::from_rational(rval, eps);
                    if (eps == 0 && violated_diseq) {
                        s.push(1);
                        s.assert_term(th.mk_eq(it.proxy_var, th.constant(rval, th.real_sort())));
                        LBool eqr = checked_sat();
                        if (eqr == LBool::UNSAT) {
                            s.pop(1);
                            cand = OptValue::from_rational(rval, -1);
                        } else if (eqr == LBool::SAT) {
                            if (cand > it.best) {
                                it.best = cand;
                                capture_out_model();
                                capture_item_model(i);
                            }
                            s.pop(1);
                            return;
                        } else {
                            s.pop(1);
                            return;
                        }
                    }
                    if (cand > it.best) {
                        it.best = cand;
                        if (eps == 0 && !violated_diseq) {
                            capture_out_model();
                            capture_item_model(i);
                        }
                    }
                } else if (it.is_int && !violated_diseq &&
                           !s.linar()->has_fractional_or_eps_int_var() &&
                           opt_r.value.eps().is_zero() && opt_r.value.real().is_integral()) {
                    OptValue cand = OptValue::from_rational(opt_r.value.real(), 0);
                    if (cand > it.best) {
                        it.best = cand;
                        capture_out_model();
                        capture_item_model(i);
                    }
                }
            }
        };

        if (!all_have_finite_init) {
            if (budget.expired_or_clamp()) {
                out.overall = LBool::UNKNOWN;
                out.reason_unknown = "timeout";
                for (size_t i = 0; i < n; ++i) {
                    if (!items[i].closed) {
                        finalize_item(i, LBool::UNKNOWN, items[i].best, OptValue::pos_inf(), "timeout");
                    }
                }
                return out;
            }
            // Initial check initializes EVERY arithmetic objective simultaneously!
            LBool r0 = checked_sat();
            if (r0 == LBool::UNSAT) {
                out.overall = LBool::UNSAT;
                for (size_t i = 0; i < n; ++i) out.results[i].status = LBool::UNSAT;
                return out;
            }
            if (r0 == LBool::UNKNOWN) {
                std::string rs = opt_reason_str(s.reason_unknown());
                out.overall = LBool::UNKNOWN;
                out.reason_unknown = rs;
                for (size_t i = 0; i < n; ++i) {
                    if (!items[i].closed) {
                        finalize_item(i, LBool::UNKNOWN, items[i].best, OptValue::pos_inf(), rs);
                    }
                }
                return out;
            }

            bool init_imp = false;
            for (size_t i : arith_idxs) eval_and_update(i, init_imp);
            capture_out_model();

            // Probe Real objectives before Int objectives so an Int LP relaxation pivot never
            // leaves a fractional Int assignment before Real vertices are queried on this branch.
            for (size_t i : arith_idxs) {
                if (items[i].is_real) probe_simplex_on_branch(i);
            }
            for (size_t i : arith_idxs) {
                if (!items[i].is_real) probe_simplex_on_branch(i);
            }
        }

        // Global-Push loop: assert OR_{i in U} strict_better(obj_i, best_i).
        // A single UNSAT simultaneously closes EVERY remaining unclosed objective!
        bool need_init_disj_probe = all_have_finite_init;
        while (true) {
            std::vector<size_t> unclosed;
            for (size_t i : arith_idxs) {
                if (!items[i].closed) unclosed.push_back(i);
            }
            if (unclosed.empty()) break;

            if (budget.expired_or_clamp()) {
                for (size_t i : unclosed) {
                    finalize_item(i, LBool::UNKNOWN, items[i].best, OptValue::pos_inf(), "timeout");
                }
                break;
            }

            // If any objective is non-linear, hit mixed-LIRA fractional/diseq relaxation,
            // stagnated, or exceeded cooperative iterations, close it exactly via
            // `optimize_objective` on the same shared worker.
            // When `all_have_finite_init` is true, run the advancing disjunction once FIRST
            // so even non-linear objectives close in a single UNSAT SMT call when unchanged!
            bool handled_fallback = false;
            if (!need_init_disj_probe) {
                for (size_t i : unclosed) {
                    auto& it = items[i];
                    if (!it.pure_lin || it.force_fallback || it.stagnant_steps >= 4 || it.global_iters >= 16) {
                        OptSmtConfig sub_cfg = cfg;
                        if (cfg.rlimit > 0) sub_cfg.rlimit = budget.remaining_rlimit();
                        OptSmtResult single;
                        if (it.has_initial_bound && it.best.is_finite()) {
                            Sort* rs = it.is_real ? th.real_sort() : th.int_sort();
                            Term* lhs = it.proxy_var ? it.proxy_var : it.max_obj;
                            std::string_view cmp_op =
                                (it.best.eps_coeff < 0) ? smtlib::GEQ : smtlib::GT;
                            s.push(1);
                            s.assert_term(mk_cmp(th, cmp_op, lhs, th.constant(it.best.finite, rs)));
                            single = optimize_objective(s, it.orig, it.is_max, sub_cfg, false, it.pure_lin);
                            s.pop(1);
                            const uint64_t sub_ticks = 8ULL + s.last_resource_used();
                            budget.charge(sub_ticks);
                            out.resource_used += sub_ticks;
                            if (single.status == LBool::UNSAT) {
                                // No solution beats `it.best`: `it.best` is exact!
                                finalize_item(i, LBool::SAT, it.best, it.best);
                                handled_fallback = true;
                                break;
                            }
                            if (single.status == LBool::UNKNOWN) {
                                OptValue raw_lo = it.best;
                                OptValue raw_hi = OptValue::pos_inf();
                                OptValue s_hi = it.is_max ? single.upper : single.lower.negate();
                                if (s_hi.is_finite()) raw_hi = std::max(it.best, s_hi);
                                OptValue s_lo = it.is_max ? single.lower : single.upper.negate();
                                if (s_lo > raw_lo) raw_lo = s_lo;
                                finalize_item(i, LBool::UNKNOWN, raw_lo, raw_hi, single.reason_unknown);
                                handled_fallback = true;
                                break;
                            }
                        } else {
                            single = optimize_objective(s, it.orig, it.is_max, sub_cfg, false, it.pure_lin);
                            const uint64_t sub_ticks = 8ULL + s.last_resource_used();
                            budget.charge(sub_ticks);
                            out.resource_used += sub_ticks;
                        }
                        out.results[i].status = single.status;
                        out.results[i].lower = single.lower;
                        out.results[i].upper = single.upper;
                        out.results[i].reason_unknown = single.reason_unknown;
                        it.closed = true;
                        if (single.have_model) {
                            out.results[i].model.available = true;
                            out.results[i].model.const_interps = single.const_model;
                            out.results[i].model.model_string = single.model_string;
                            out.results[i].model.func_interps = single.func_interps;
                            out.results[i].model.sort_universes = single.sort_universes;
                            out.results[i].model.div_zero_interps = single.div_zero_interps;
                            out.results[i].model.fp_partial_interps = single.fp_partial_interps;
                            out.results[i].model.unmaterialized_strings = single.unmaterialized_strings;
                            if (!out.have_model || single.status == LBool::SAT) {
                                out.have_model = true;
                                out.const_model = std::move(single.const_model);
                                out.model_string = std::move(single.model_string);
                                out.func_interps = std::move(single.func_interps);
                                out.sort_universes = std::move(single.sort_universes);
                                out.div_zero_interps = std::move(single.div_zero_interps);
                                out.fp_partial_interps = std::move(single.fp_partial_interps);
                                out.unmaterialized_strings = std::move(single.unmaterialized_strings);
                            }
                        }
                        if (single.status == LBool::UNSAT) {
                            out.overall = LBool::UNSAT;
                            return out;
                        }
                        if (single.status == LBool::UNKNOWN && out.overall == LBool::SAT) {
                            out.overall = LBool::UNKNOWN;
                            out.reason_unknown = single.reason_unknown;
                        }
                        handled_fallback = true;
                        break;
                    }
                }
            }
            if (handled_fallback) continue;
            need_init_disj_probe = false;

            std::vector<Term*> disj;
            disj.reserve(unclosed.size());
            for (size_t i : unclosed) {
                auto& it = items[i];
                Sort* rs = it.is_real ? th.real_sort() : th.int_sort();
                Term* lhs = it.proxy_var ? it.proxy_var : it.max_obj;
                std::string_view cmp_op = (it.best.eps_coeff < 0) ? smtlib::GEQ : smtlib::GT;
                disj.push_back(mk_cmp(th, cmp_op, lhs, th.constant(it.best.finite, rs)));
            }

            s.push(1);
            s.assert_term(disj.size() == 1 ? disj[0] : th.mk_or(disj));
            LBool mr = checked_sat();
            if (mr == LBool::UNSAT) {
                s.pop(1);
                // Simultaneous optimality proof for ALL remaining unclosed objectives!
                for (size_t i : unclosed) {
                    finalize_item(i, LBool::SAT, items[i].best, items[i].best);
                }
                break;
            }
            if (mr == LBool::UNKNOWN) {
                std::string rs = opt_reason_str(s.reason_unknown());
                s.pop(1);
                for (size_t i : unclosed) {
                    finalize_item(i, LBool::UNKNOWN, items[i].best, OptValue::pos_inf(), rs);
                }
                break;
            }

            // SAT: update ALL unclosed objectives from this single model, then jump via Simplex.
            bool improved_any = false;
            for (size_t i : unclosed) {
                ++items[i].global_iters;
                OptValue prev = items[i].best;
                eval_and_update(i, improved_any);
                if (items[i].best == prev) ++items[i].stagnant_steps;
            }
            if (improved_any) capture_out_model();
            const bool has_int_vars = s.has_simplex_model() && s.linar()->has_int_vars();
            for (size_t i : unclosed) {
                if (!items[i].is_real) continue;
                OptValue prev = items[i].best;
                probe_simplex_on_branch(i);
                if (!items[i].closed && items[i].best == prev && has_int_vars) {
                    ++items[i].stagnant_steps;
                }
            }
            for (size_t i : unclosed) {
                if (items[i].is_real) continue;
                OptValue prev = items[i].best;
                probe_simplex_on_branch(i);
                if (!items[i].closed && items[i].best == prev) {
                    ++items[i].stagnant_steps;
                }
            }
            s.pop(1);
        }
    }

    // Optimize any BitVec objectives on the same shared worker using model-guided OBV.
    for (size_t i = 0; i < n; ++i) {
        if (items[i].closed) continue;
        if (budget.expired_or_clamp()) {
            finalize_item(i, LBool::UNKNOWN, OptValue::zero(),
                          OptValue::from_rational(Rational::value_of((BigInt(1) << items[i].bv_width) - BigInt(1))),
                          "timeout");
            continue;
        }
        auto single = optimize_objective(s, items[i].orig, items[i].is_max, cfg, false, false);
        out.results[i].status = single.status;
        out.results[i].lower = single.lower;
        out.results[i].upper = single.upper;
        out.results[i].reason_unknown = single.reason_unknown;
        items[i].closed = true;
        if (single.have_model) {
            out.results[i].model.available = true;
            out.results[i].model.const_interps = single.const_model;
            out.results[i].model.model_string = single.model_string;
            out.results[i].model.func_interps = single.func_interps;
            out.results[i].model.sort_universes = single.sort_universes;
            out.results[i].model.div_zero_interps = single.div_zero_interps;
            out.results[i].model.fp_partial_interps = single.fp_partial_interps;
            out.results[i].model.unmaterialized_strings = single.unmaterialized_strings;
            if (!out.have_model || i + 1 == n) {
                out.have_model = true;
                out.const_model = std::move(single.const_model);
                out.model_string = std::move(single.model_string);
                out.func_interps = std::move(single.func_interps);
                out.sort_universes = std::move(single.sort_universes);
                out.div_zero_interps = std::move(single.div_zero_interps);
                out.fp_partial_interps = std::move(single.fp_partial_interps);
                out.unmaterialized_strings = std::move(single.unmaterialized_strings);
            }
        }
        if (single.status == LBool::UNSAT) {
            out.overall = LBool::UNSAT;
            return out;
        }
        if (single.status == LBool::UNKNOWN && out.overall == LBool::SAT) {
            out.overall = LBool::UNKNOWN;
            out.reason_unknown = single.reason_unknown;
        }
    }
    return out;
}

} // namespace helix::opt
