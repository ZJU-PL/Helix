#include "chc/engines/cegar/chc_template_interp.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "opt/opt_context.hpp"

#include <algorithm>
#include <chrono>
#include <limits>
#include <map>
#include <memory>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

// Fast pure equality-elimination projection of `formula` onto `keep` (returns atomic conjuncts).
void project_local_conjuncts(Theory& th,
                             Term* formula,
                             const std::unordered_set<TermVariable*>& keep,
                             std::vector<Term*>& out_conjuncts) {
    std::vector<Term*> conjs;
    flatten_conjunction(formula, conjs);
    if (conjs.size() > 128) return;

    bool progress = true;
    int elim_steps = 0;
    while (progress && elim_steps < 64) {
        progress = false;
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            if (!c || c == th.true_term()) continue;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                TermVariable* ev = nullptr;
                Term* repl = nullptr;
                if (a->is_variable() && !keep.count(a->as_var()) &&
                    !term_contains_var(b, a->as_var()) && dag_size(b) <= 32) {
                    ev = a->as_var();
                    repl = b;
                } else if (b->is_variable() && !keep.count(b->as_var()) &&
                           !term_contains_var(a, b->as_var()) && dag_size(a) <= 32) {
                    ev = b->as_var();
                    repl = a;
                }
                if (ev && repl) {
                    std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                    conjs[i] = th.true_term();
                    std::vector<Term*> nxt;
                    nxt.reserve(conjs.size());
                    for (Term* cj : conjs) {
                        if (!cj || cj == th.true_term()) continue;
                        flatten_conjunction(simplify_chc_term(th, substitute_term(th, cj, step)), nxt);
                    }
                    conjs = std::move(nxt);
                    ++elim_steps;
                    progress = true;
                    break;
                }
            }
        }
    }

    for (Term* cj : conjs) {
        if (!cj || cj == th.true_term() || cj == th.false_term()) continue;
        if (dag_size(cj) > 48) continue;
        if (ChcTreeInterpolator::is_pure_over(cj, keep)) {
            out_conjuncts.push_back(cj);
        }
    }
}

// Optimize a list of numeric templates over `formula_a` using an isolated OptContext in `box` mode.
// Returns LBool::UNSAT if `formula_a` is unsatisfiable, LBool::SAT if finite bounds were extracted,
// or LBool::UNKNOWN on failure/timeout.
struct OptBoundResult {
    Term* parent_expr = nullptr;
    uint32_t cost = 1;
    Term* upper_pred = nullptr; // expr <= ub (or <)
    Term* lower_pred = nullptr; // lb <= expr (or <)
    Term* eq_pred = nullptr;    // expr == c when lb == ub (non-strict)
};

LBool run_box_numeric_templates(Theory& th,
                                Term* formula_a,
                                const std::vector<TermVariable*>& iface,
                                const std::vector<std::pair<Term*, NumericTemplate>>& inst_templates,
                                int64_t opt_timeout_ms,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver,
                                std::vector<OptBoundResult>& out_bounds) {
    out_bounds.clear();
    if (inst_templates.empty() || term_contains_quantifier(formula_a)) return LBool::UNKNOWN;
    if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;

    int64_t eff_timeout_ms = opt_timeout_ms;
    if (timeout && timeout->has_timeout()) {
        int64_t rem = timeout->remaining_ms();
        if (rem <= 10) return LBool::UNKNOWN;
        eff_timeout_ms = (eff_timeout_ms > 0) ? std::min<int64_t>(eff_timeout_ms, rem) : rem;
    }

    try {
        Theory opt_th(Logics::all_logic());
        ChcTermTranslator to_opt(th, opt_th);
        to_opt.clone_declarations();

        std::unordered_set<TermVariable*> all_vars;
        for (TermVariable* v : formula_a->free_vars()) all_vars.insert(v);
        for (TermVariable* v : iface) all_vars.insert(v);
        uint64_t sk_ctr = 0;
        for (TermVariable* v : all_vars) {
            Sort* ds = to_opt.translate_sort(v->sort());
            std::string nm = "@ot." + std::to_string(sk_ctr++);
            FunctionSymbol* fs = opt_th.declare_fun(nm, {}, ds);
            to_opt.bind_var(v, opt_th.term(fs));
        }

        if (timeout && timeout->is_termination_requested()) return LBool::UNKNOWN;
        Term* wa = to_opt.translate_term(formula_a);
        opt::OptContext octx(opt_th);
        octx.params().priority = "box";
        octx.params().optsmt_engine = "basic";
        octx.params().timeout_ms = eff_timeout_ms;
        if (timeout && timeout->has_timeout()) {
            octx.params().timeout_ms = std::min<int64_t>(eff_timeout_ms, timeout->remaining_ms());
            if (octx.params().timeout_ms <= 5) return LBool::UNKNOWN;
        }
        if (!sat_solver.empty() && sat_solver != "auto") {
            octx.params().sat_solver = sat_solver;
        }
        octx.add_hard(wa);

        // Order templates by cost ascending so cheapest (cost 1) bounds are computed first
        // even if the shared box timeout stops later objectives early.
        std::vector<size_t> order(inst_templates.size());
        for (size_t i = 0; i < order.size(); ++i) order[i] = i;
        std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return inst_templates[a].second.cost < inst_templates[b].second.cost;
        });

        struct SlotMeta {
            Term* parent_expr = nullptr;
            uint32_t cost = 1;
            int max_idx = -1;
            int min_idx = -1;
        };
        std::vector<SlotMeta> slots;
        slots.reserve(inst_templates.size());
        for (size_t idx : order) {
            const auto& [pe, nt] = inst_templates[idx];
            if (!pe || !pe->sort()->real_sort()->is_numeric_sort()) continue;
            Term* we = to_opt.translate_term(pe);
            if (!we || !we->sort()->is_numeric_sort()) continue;
            SlotMeta sm;
            sm.parent_expr = pe;
            sm.cost = nt.cost;
            if (nt.want_upper) sm.max_idx = static_cast<int>(octx.add_objective(we, true));
            if (nt.want_lower) sm.min_idx = static_cast<int>(octx.add_objective(we, false));
            if (sm.max_idx >= 0 || sm.min_idx >= 0) slots.push_back(sm);
        }
        if (slots.empty()) return LBool::UNKNOWN;

        LBool r = octx.optimize();
        if (r == LBool::UNSAT) return LBool::UNSAT;
        const bool partial_timeout = (r == LBool::UNKNOWN && octx.reason_unknown() == "timeout");
        if (r != LBool::SAT && !partial_timeout) return LBool::UNKNOWN;

        out_bounds.reserve(slots.size());
        for (const SlotMeta& sm : slots) {
            Sort* s = sm.parent_expr->sort()->real_sort();
            Sort* s2[2] = {s, s};
            OptBoundResult br;
            br.parent_expr = sm.parent_expr;
            br.cost = sm.cost;

            bool has_ub = false, has_lb = false;
            bool strict_ub = false, strict_lb = false;
            Rational ub_val, lb_val;

            if (sm.max_idx >= 0) {
                opt::OptValue ub = octx.get_upper_value(static_cast<unsigned>(sm.max_idx));
                bool ub_exact_or_full =
                    (r == LBool::SAT) ||
                    (ub.is_finite() && ub == octx.get_lower_value(static_cast<unsigned>(sm.max_idx)));
                if (ub_exact_or_full && ub.is_finite()) {
                    if (s->is_int_sort()) {
                        Rational b = ub.finite;
                        if (ub.eps_coeff < 0) b = b - Rational::one();
                        if (b.is_integral()) {
                            ub_val = b;
                            has_ub = true;
                            br.upper_pred = th.term(th.get_function(smtlib::LEQ, s2),
                                                    sm.parent_expr, th.constant(b, s));
                        }
                    } else {
                        ub_val = ub.finite;
                        has_ub = true;
                        strict_ub = (ub.eps_coeff < 0);
                        const char* op = strict_ub ? smtlib::LT : smtlib::LEQ;
                        br.upper_pred = th.term(th.get_function(op, s2),
                                                sm.parent_expr, th.constant(ub.finite, s));
                    }
                }
            }
            if (sm.min_idx >= 0) {
                opt::OptValue lb = octx.get_lower_value(static_cast<unsigned>(sm.min_idx));
                bool lb_exact_or_full =
                    (r == LBool::SAT) ||
                    (lb.is_finite() && lb == octx.get_upper_value(static_cast<unsigned>(sm.min_idx)));
                if (lb_exact_or_full && lb.is_finite()) {
                    if (s->is_int_sort()) {
                        Rational b = lb.finite;
                        if (lb.eps_coeff > 0) b = b + Rational::one();
                        if (b.is_integral()) {
                            lb_val = b;
                            has_lb = true;
                            br.lower_pred = th.term(th.get_function(smtlib::LEQ, s2),
                                                    th.constant(b, s), sm.parent_expr);
                        }
                    } else {
                        lb_val = lb.finite;
                        has_lb = true;
                        strict_lb = (lb.eps_coeff > 0);
                        const char* op = strict_lb ? smtlib::LT : smtlib::LEQ;
                        br.lower_pred = th.term(th.get_function(op, s2),
                                                th.constant(lb.finite, s), sm.parent_expr);
                    }
                }
            }
            if (has_ub && has_lb && !strict_ub && !strict_lb && ub_val == lb_val) {
                br.eq_pred = th.mk_eq(sm.parent_expr, th.constant(ub_val, s));
            }
            if (br.upper_pred || br.lower_pred || br.eq_pred) {
                out_bounds.push_back(br);
            }
        }
        return out_bounds.empty() && r != LBool::SAT ? LBool::UNKNOWN : LBool::SAT;
    } catch (const std::exception&) {
        return LBool::UNKNOWN;
    }
}

} // namespace

TemplateInterpolator::TemplateInterpolator(const ChcProblem& prob,
                                           const std::vector<RelLoopInfo>& loop_info,
                                           const std::vector<RelTemplates>& templates,
                                           std::string sat_solver)
    : prob_(prob),
      loop_info_(loop_info),
      templates_(templates),
      sat_solver_(std::move(sat_solver)) {}

TemplateInterpolator::NodeCandSet TemplateInterpolator::collect_node_candidates(
    uint32_t rel_id,
    Term* formula_a,
    Term* formula_b_opt,
    const std::vector<TermVariable*>& iface,
    const TimeoutHandler* timeout,
    TemplateInterpStats* st) const {
    NodeCandSet out;
    Theory& th = *prob_.th;
    const RelTemplates& rt = templates_[rel_id];
    if (timeout && timeout->is_termination_requested()) return out;

    const auto& cparams = prob_.rels[rel_id].canonical_params;
    std::unordered_map<TermVariable*, Term*> p2if, if2p;
    std::unordered_set<TermVariable*> allowed(iface.begin(), iface.end());
    for (size_t i = 0; i < cparams.size() && i < iface.size(); ++i) {
        p2if[cparams[i]] = iface[i];
        if2p[iface[i]] = cparams[i];
    }

    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> seen_cand;
    auto add_cand = [&](Term* p, uint32_t cost) {
        if (!p) return;
        p = simplify_chc_term(th, p);
        if (!p || p == th.true_term() || p == th.false_term()) return;
        if (!ChcTreeInterpolator::is_pure_over(p, allowed)) return;
        if (auto it = seen_cand.find(p); it != seen_cand.end()) {
            out.cands[it->second].cost = std::min(out.cands[it->second].cost, cost);
            return;
        }
        Term* cp = simplify_chc_term(th, substitute_term(th, p, if2p));
        seen_cand[p] = out.cands.size();
        out.cands.push_back(CandPred{p, cp ? cp : p, cost});
    };

    // 1. Numeric template bounds via OptContext (`box` mode)
    std::vector<std::pair<Term*, NumericTemplate>> inst_num;
    inst_num.reserve(rt.numeric.size());
    for (const NumericTemplate& nt : rt.numeric) {
        Term* pe = simplify_chc_term(th, substitute_term(th, nt.expr, p2if));
        if (pe && pe->sort()->real_sort()->is_numeric_sort()) {
            inst_num.emplace_back(pe, nt);
        }
    }
    if (!inst_num.empty()) {
        std::vector<OptBoundResult> bounds;
        LBool br = run_box_numeric_templates(
            th, formula_a, iface, inst_num, 120, timeout, sat_solver_, bounds);
        if (br == LBool::UNSAT) {
            out.unsat_a = true;
            return out;
        }
        if (br == LBool::SAT) {
            for (const OptBoundResult& ob : bounds) {
                if (ob.eq_pred) add_cand(ob.eq_pred, ob.cost);
                if (ob.upper_pred) add_cand(ob.upper_pred, ob.cost);
                if (ob.lower_pred) add_cand(ob.lower_pred, ob.cost);
            }
        }
    }

    // 2. Boolean / equality / Karr / tester templates via SAT-model filtering on `formula_a`
    if (timeout && timeout->is_termination_requested()) return out;
    std::unique_ptr<ChcWorkerSolver> wa_solver;
    bool wa_sat = false;
    if (!rt.boolean.empty() || formula_b_opt != nullptr) {
        wa_solver = std::make_unique<ChcWorkerSolver>(th, WorkerMode::Standard, 100, timeout, sat_solver_);
        wa_solver->assert_formula(formula_a);
        LBool ar = wa_solver->check_sat();
        if (ar == LBool::UNSAT) {
            out.unsat_a = true;
            return out;
        }
        wa_sat = (ar == LBool::SAT);
    }

    if (wa_sat && !rt.boolean.empty()) {
        std::vector<std::pair<Term*, uint32_t>> rem;
        rem.reserve(rt.boolean.size());
        for (const BoolTemplate& bt : rt.boolean) {
            Term* inst = simplify_chc_term(th, substitute_term(th, bt.pred, p2if));
            if (!inst || inst == th.true_term() || inst == th.false_term()) continue;
            if (seen_cand.count(inst)) continue;
            if (wa_solver->eval(inst) == th.true_term()) {
                rem.emplace_back(inst, bt.cost);
            }
        }
        while (!rem.empty()) {
            if (timeout && timeout->is_termination_requested()) break;
            auto [pred, cost] = rem.back();
            rem.pop_back();
            wa_solver->push(1);
            wa_solver->assert_formula(th.mk_not(pred));
            LBool cr = wa_solver->check_sat();
            if (cr == LBool::UNSAT) {
                add_cand(pred, cost);
                wa_solver->pop(1);
            } else if (cr == LBool::SAT) {
                std::vector<std::pair<Term*, uint32_t>> next_rem;
                for (const auto& [op, oc] : rem) {
                    if (wa_solver->eval(op) == th.true_term()) next_rem.emplace_back(op, oc);
                }
                rem = std::move(next_rem);
                wa_solver->pop(1);
            } else {
                wa_solver->pop(1);
            }
        }
    }

    // 3. Exact local equality-elimination projection for non-cyclic nodes (or sparse templates)
    //    so bridge/init nodes never lose exact relational or non-numeric facts!
    if (!loop_info_[rel_id].is_cyclic || out.cands.size() < 4) {
        std::vector<Term*> proj_conjs;
        project_local_conjuncts(th, formula_a, allowed, proj_conjs);
        uint32_t proj_cost = loop_info_[rel_id].is_cyclic ? 2u : 1u;
        for (Term* pc : proj_conjs) {
            add_cand(pc, proj_cost);
        }
    }

    // 4. Conditional Guard Templates (`G_core => P`) for cyclic nodes:
    //    When the suffix `formula_b_opt` entails a low-cost guard `g` (e.g. `(= n1 n2)` in eq.smt2)
    //    that does NOT hold unconditionally in `formula_a`, optimize low-cost relational templates
    //    under `formula_a /\ G` and emit minimal-guard conditional predicates `G_core => P`!
    if (wa_sat && formula_b_opt && loop_info_[rel_id].is_cyclic &&
        !rt.boolean.empty() && !inst_num.empty() &&
        (!timeout || !timeout->is_termination_requested())) {
        ChcWorkerSolver wb_guard(th, WorkerMode::Standard, 80, timeout, sat_solver_);
        wb_guard.assert_formula(formula_b_opt);
        if (wb_guard.check_sat() == LBool::SAT) {
            std::vector<std::pair<Term*, uint32_t>> g_rem;
            for (const BoolTemplate& bt : rt.boolean) {
                if (bt.cost > 2u) continue;
                Term* inst = simplify_chc_term(th, substitute_term(th, bt.pred, p2if));
                if (!inst || inst == th.true_term() || inst == th.false_term()) continue;
                if (seen_cand.count(inst)) continue; // Already holds unconditionally in A
                if (wb_guard.eval(inst) == th.true_term()) {
                    g_rem.emplace_back(inst, bt.cost);
                }
            }
            std::vector<std::pair<Term*, uint32_t>> b_guards;
            while (!g_rem.empty() && b_guards.size() < 4) {
                if (timeout && timeout->is_termination_requested()) break;
                auto [gp, gc] = g_rem.back();
                g_rem.pop_back();
                wb_guard.push(1);
                wb_guard.assert_formula(th.mk_not(gp));
                LBool gr = wb_guard.check_sat();
                if (gr == LBool::UNSAT) {
                    b_guards.emplace_back(gp, gc);
                    wb_guard.pop(1);
                } else if (gr == LBool::SAT) {
                    std::vector<std::pair<Term*, uint32_t>> next_g;
                    for (const auto& [op, oc] : g_rem) {
                        if (wb_guard.eval(op) == th.true_term()) next_g.emplace_back(op, oc);
                    }
                    g_rem = std::move(next_g);
                    wb_guard.pop(1);
                } else {
                    wb_guard.pop(1);
                }
            }

            // Partition guards into contradictory-with-A (directly giving `!g`!) vs compatible-with-A
            std::vector<std::pair<Term*, uint32_t>> compat_guards;
            for (const auto& [gp, gc] : b_guards) {
                wa_solver->push(1);
                wa_solver->assert_formula(gp);
                LBool cr = wa_solver->check_sat();
                wa_solver->pop(1);
                if (cr == LBool::UNSAT) {
                    // `formula_a => !gp` holds unconditionally!
                    add_cand(th.mk_not(gp), gc);
                } else if (cr == LBool::SAT) {
                    compat_guards.emplace_back(gp, gc);
                }
            }

            if (!compat_guards.empty()) {
                // Keep only low-cost relational templates (cost <= 2, multi-var) for conditional opt
                std::vector<std::pair<Term*, NumericTemplate>> rel_num;
                for (const auto& [pe, nt] : inst_num) {
                    if (nt.cost <= 2u && !nt.expr->is_variable()) {
                        rel_num.emplace_back(pe, nt);
                    }
                }
                if (!rel_num.empty()) {
                    std::vector<Term*> ga_parts;
                    ga_parts.push_back(formula_a);
                    for (const auto& [gp, gc] : compat_guards) ga_parts.push_back(gp);
                    Term* guarded_a = mk_conj(th, ga_parts);

                    std::vector<OptBoundResult> gbounds;
                    LBool gres = run_box_numeric_templates(
                        th, guarded_a, iface, rel_num, 80, timeout, sat_solver_, gbounds);
                    if (gres == LBool::SAT && !gbounds.empty()) {
                        // Minimize guard core for each newly discovered conditional bound
                        std::vector<Term*> w_guards;
                        std::unordered_map<Term*, std::pair<Term*, uint32_t>, TermPtrHash, TermPtrEq> wg_map;
                        for (const auto& [gp, gc] : compat_guards) {
                            Term* wg = wa_solver->to_worker(gp);
                            if (wg && wg_map.emplace(wg, std::make_pair(gp, gc)).second) {
                                w_guards.push_back(wg);
                            }
                        }

                        auto try_add_conditional = [&](Term* raw_p, uint32_t base_cost) {
                            if (!raw_p) return;
                            raw_p = simplify_chc_term(th, raw_p);
                            if (!raw_p || seen_cand.count(raw_p)) return;
                            wa_solver->push(1);
                            wa_solver->assert_formula(th.mk_not(raw_p));
                            LBool r = wa_solver->check_sat_assuming_worker(w_guards);
                            if (r == LBool::UNSAT) {
                                auto core_w = wa_solver->get_unsat_assumptions_worker();
                                wa_solver->pop(1);
                                std::vector<Term*> core_g;
                                uint32_t g_cost = 0;
                                for (Term* cw : core_w) {
                                    if (auto it = wg_map.find(cw); it != wg_map.end()) {
                                        core_g.push_back(it->second.first);
                                        g_cost += it->second.second;
                                    }
                                }
                                if (core_g.empty()) {
                                    add_cand(raw_p, base_cost);
                                } else if (core_g.size() <= 2) {
                                    Term* cond_p = th.mk_implies(mk_conj(th, core_g), raw_p);
                                    add_cand(cond_p, base_cost + g_cost);
                                    if (st) ++st->conditional_preds_generated;
                                }
                            } else {
                                wa_solver->pop(1);
                            }
                        };

                        for (const OptBoundResult& ob : gbounds) {
                            if (ob.eq_pred) try_add_conditional(ob.eq_pred, ob.cost);
                            if (ob.upper_pred) try_add_conditional(ob.upper_pred, ob.cost);
                            if (ob.lower_pred) try_add_conditional(ob.lower_pred, ob.cost);
                        }
                    }
                }
            }
        }
    }

    return out;
}

Term* TemplateInterpolator::compute_template_cut(uint32_t rel_id,
                                                 Term* formula_a,
                                                 Term* formula_b,
                                                 const std::vector<TermVariable*>& iface,
                                                 const TimeoutHandler* timeout) const {
    Theory& th = *prob_.th;
    const RelTemplates& rt = templates_[rel_id];
    if (rt.numeric.empty() && rt.boolean.empty()) return nullptr;
    if (timeout && timeout->is_termination_requested()) return nullptr;

    NodeCandSet ncs = collect_node_candidates(rel_id, formula_a, formula_b, iface, timeout, &stats_);
    if (ncs.unsat_a) return th.false_term();
    if (ncs.cands.empty()) return nullptr;

    // Tiered cost-guided selection against B_i using UNSAT assumptions core minimization
    constexpr uint32_t kTiers[] = {1u, 2u, 3u, 4u, UINT32_MAX};
    ChcWorkerSolver wb_solver(th, WorkerMode::Standard, 150, timeout, sat_solver_);
    wb_solver.assert_formula(formula_b);

    for (uint32_t max_cost : kTiers) {
        if (timeout && timeout->is_termination_requested()) return nullptr;
        std::vector<Term*> tier_worker_assumps;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w_to_parent;
        for (const auto& cp : ncs.cands) {
            if (cp.cost <= max_cost) {
                Term* wa = wb_solver.to_worker(cp.pred);
                if (wa && w_to_parent.emplace(wa, cp.pred).second) {
                    tier_worker_assumps.push_back(wa);
                }
            }
        }
        if (tier_worker_assumps.empty()) continue;

        LBool br = wb_solver.check_sat_assuming_worker(tier_worker_assumps);
        if (br == LBool::UNSAT) {
            auto core_w = wb_solver.get_unsat_assumptions_worker();
            std::vector<Term*> core_p;
            for (Term* cw : core_w) {
                if (auto it = w_to_parent.find(cw); it != w_to_parent.end()) {
                    core_p.push_back(it->second);
                }
            }
            if (core_p.empty()) {
                for (const auto& cp : ncs.cands) {
                    if (cp.cost <= max_cost) core_p.push_back(cp.pred);
                }
            }
            Term* candidate = simplify_chc_term(th, mk_conj(th, core_p));

            // Soundness verification: confirm A_i => candidate
            ChcWorkerSolver v_a(th, WorkerMode::Standard, 100, timeout, sat_solver_);
            v_a.assert_formula(formula_a);
            v_a.assert_formula(th.mk_not(candidate));
            if (v_a.check_sat() == LBool::UNSAT) {
                return candidate;
            }
        }
    }

    return nullptr;
}

TreeInterpResult TemplateInterpolator::interpolate_tree_joint(
    const ExpandedCexTree& tree,
    const TimeoutHandler* timeout,
    TemplateInterpStats* out_stats) const {
    TreeInterpResult res;
    res.status = TreeInterpStatus::Failed;
    if (tree.nodes.size() < 2) return res;

    TemplateInterpStats* st = out_stats ? out_stats : &stats_;
    ++st->joint_tree_attempts;

    Theory& th = *prob_.th;
    const size_t N = tree.nodes.size();
    const size_t M = N - 1; // internal + leaf nodes [0 .. M-1]; root is N-1

    // ---------------------------------------------------------------------
    // Stage 1: Bottom-up Whole-Tree Template Abstract Saturation
    //   Phase 1a: Fast unconditional saturation (no suffix guard overhead).
    //   Phase 1b (lazy): Only if Phase 1a does not yet refute the root, run
    //   suffix-guarded conditional template augmentation on cyclic nodes!
    // ---------------------------------------------------------------------
    std::vector<NodeCandSet> node_cands(M);
    std::vector<Term*> abs_formula(M, th.true_term());

    auto run_saturation_pass = [&](bool enable_conditional_guards) -> bool {
        for (size_t i = 0; i < M; ++i) {
            if (timeout && timeout->is_termination_requested()) return false;
            const ExpandedTreeNode& node = tree.nodes[i];
            if (!node.head_rel_id.has_value()) return false;
            uint32_t rid = *node.head_rel_id;

            std::vector<Term*> psi_parts;
            psi_parts.push_back(node.formula);
            for (uint32_t cpost : node.child_post_indices) {
                psi_parts.push_back(abs_formula[cpost]);
            }
            Term* psi_i = mk_conj(th, psi_parts);

            Term* suffix_i = nullptr;
            if (enable_conditional_guards && loop_info_[rid].is_cyclic && !templates_[rid].boolean.empty()) {
                std::vector<Term*> b_parts;
                int st_idx = tree.start_of_subtree[i];
                for (size_t k = 0; k < N; ++k) {
                    if (static_cast<int>(k) < st_idx || k > i) {
                        b_parts.push_back(tree.nodes[k].formula);
                    }
                }
                if (!b_parts.empty()) suffix_i = mk_conj(th, b_parts);
            }

            node_cands[i] = collect_node_candidates(
                rid, psi_i, suffix_i, node.interface_vars, timeout, st);
            if (node_cands[i].unsat_a) {
                node_cands[i].cands.clear();
                node_cands[i].cands.push_back(CandPred{th.false_term(), th.false_term(), 1u});
                abs_formula[i] = th.false_term();
            } else {
                std::vector<Term*> all_p;
                all_p.reserve(node_cands[i].cands.size());
                for (const auto& cp : node_cands[i].cands) all_p.push_back(cp.pred);
                abs_formula[i] = mk_conj(th, all_p);
            }
        }
        return true;
    };

    if (!run_saturation_pass(false)) return res;

    // ---------------------------------------------------------------------
    // Stage 2: Check Whole-Tree Root Refutability under Saturated Templates
    //   Build persistent per-node solvers `node_solvers[0..N-1]` once so both
    //   refutability checking and joint MaxSMT verification reuse CDCL/Simplex state!
    // ---------------------------------------------------------------------
    std::vector<std::unique_ptr<ChcWorkerSolver>> node_solvers(N);
    auto ensure_node_solver = [&](size_t k) -> ChcWorkerSolver& {
        if (!node_solvers[k]) {
            node_solvers[k] = std::make_unique<ChcWorkerSolver>(
                th, WorkerMode::Standard, 150, timeout, sat_solver_);
            node_solvers[k]->assert_formula(tree.nodes[k].formula);
        }
        return *node_solvers[k];
    };

    std::vector<size_t> parent_of(M, N - 1);
    for (size_t k = 0; k < N; ++k) {
        for (uint32_t cpost : tree.nodes[k].child_post_indices) {
            parent_of[cpost] = k;
        }
    }

    auto check_root_refuted = [&]() -> bool {
        ChcWorkerSolver& root_w = ensure_node_solver(N - 1);
        std::vector<Term*> root_all;
        for (uint32_t cpost : tree.nodes[N - 1].child_post_indices) {
            for (const auto& cp : node_cands[cpost].cands) {
                root_all.push_back(root_w.to_worker(cp.pred));
            }
        }
        return root_w.check_sat_assuming_worker(root_all) == LBool::UNSAT;
    };

    if (!check_root_refuted()) {
        // Lazy Phase 1b: retry with suffix-guarded conditional templates on cyclic nodes!
        bool has_cyclic_bool = false;
        for (size_t i = 0; i < M; ++i) {
            uint32_t rid = *tree.nodes[i].head_rel_id;
            if (loop_info_[rid].is_cyclic && !templates_[rid].boolean.empty() &&
                !templates_[rid].numeric.empty()) {
                has_cyclic_bool = true;
                break;
            }
        }
        if (!has_cyclic_bool || !run_saturation_pass(true) || !check_root_refuted()) {
            // Template abstraction alone does not refute the entire tree -> signal caller to fallback
            return res;
        }
    }

    // Pre-translate all child predicates into their parent node's persistent worker
    std::vector<std::vector<Term*>> w_child_pred(M);
    for (size_t c = 0; c < M; ++c) {
        ChcWorkerSolver& pw = ensure_node_solver(parent_of[c]);
        w_child_pred[c].reserve(node_cands[c].cands.size());
        for (const auto& cp : node_cands[c].cands) {
            w_child_pred[c].push_back(pw.to_worker(cp.pred));
        }
    }

    // ---------------------------------------------------------------------
    // Stage 3: Globally Minimum-Cost Joint Tree-Inductive Selection via
    //          Helix's OptContext Weighted MaxSMT (Lazy Hitting-Set / Horn
    //          Justification Refinement) + Shared Per-Relation Template Weights
    // ---------------------------------------------------------------------
    std::vector<std::vector<bool>> best_sel(M);
    for (size_t i = 0; i < M; ++i) best_sel[i].assign(node_cands[i].cands.size(), false);
    bool joint_optimal_ok = false;

    try {
        Theory opt_th(Logics::all_logic());
        opt::OptContext octx(opt_th);
        octx.params().maxsat_engine = "maxres";
        octx.params().timeout_ms = 150;
        if (timeout && timeout->has_timeout()) {
            octx.params().timeout_ms = std::min<int64_t>(150, timeout->remaining_ms());
            if (octx.params().timeout_ms <= 5) {
                throw std::runtime_error("timeout-before-maxsmt");
            }
        }
        if (!sat_solver_.empty() && sat_solver_ != "auto") {
            octx.params().sat_solver = sat_solver_;
        }

        // Count relation multiplicities to share template cost across loop unrollings!
        std::unordered_map<uint32_t, uint32_t> rel_mult;
        for (size_t i = 0; i < M; ++i) {
            ++rel_mult[*tree.nodes[i].head_rel_id];
        }

        std::vector<std::vector<Term*>> sel_vars(M);
        // Shared group variables: (rel_id, canon_pred) -> (group_bool_var, min_cost)
        struct GroupKey {
            uint32_t rel_id = 0;
            Term* canon = nullptr;
            bool operator==(const GroupKey& o) const noexcept {
                return rel_id == o.rel_id && canon == o.canon;
            }
        };
        struct GroupKeyHash {
            size_t operator()(const GroupKey& k) const noexcept {
                return (static_cast<size_t>(k.rel_id) * 1099511628211ULL) ^
                       (TermPtrHash{}(k.canon) * 0x9e3779b97f4a7c15ULL);
            }
        };
        std::unordered_map<GroupKey, std::pair<Term*, uint32_t>, GroupKeyHash> group_vars;
        uint64_t grp_ctr = 0;

        for (size_t i = 0; i < M; ++i) {
            uint32_t rid = *tree.nodes[i].head_rel_id;
            const bool multi_rel = (rel_mult[rid] >= 2);
            sel_vars[i].reserve(node_cands[i].cands.size());
            for (size_t p = 0; p < node_cands[i].cands.size(); ++p) {
                std::string nm = "@sel_" + std::to_string(i) + "_" + std::to_string(p);
                FunctionSymbol* fs = opt_th.declare_fun(nm, {}, opt_th.bool_sort());
                Term* sv = opt_th.term(fs);
                sel_vars[i].push_back(sv);

                uint32_t w = std::max<uint32_t>(1u, node_cands[i].cands[p].cost);
                octx.add_soft(opt_th.mk_not(sv), Rational::value_of(w), "tpl_cost");

                if (multi_rel) {
                    GroupKey gk{rid, node_cands[i].cands[p].canon_pred};
                    auto it = group_vars.find(gk);
                    Term* gv = nullptr;
                    if (it == group_vars.end()) {
                        std::string gnm = "@grp_" + std::to_string(grp_ctr++);
                        FunctionSymbol* gfs = opt_th.declare_fun(gnm, {}, opt_th.bool_sort());
                        gv = opt_th.term(gfs);
                        group_vars.emplace(gk, std::make_pair(gv, w));
                    } else {
                        gv = it->second.first;
                        it->second.second = std::min(it->second.second, w);
                    }
                    // sel[i][p] => grp[rid, canon_pred]
                    octx.add_hard(opt_th.mk_or(opt_th.mk_not(sv), gv));
                }
            }
        }
        for (const auto& [gk, gv_cost] : group_vars) {
            octx.add_soft(opt_th.mk_not(gv_cost.first),
                          Rational::value_of(static_cast<int64_t>(gv_cost.second) * 4),
                          "tpl_cost");
        }

        // Warm-start: probe root with empty assumptions to seed the first blocking clause immediately
        auto add_falsified_clause = [&](ChcWorkerSolver& solver,
                                        size_t node_k,
                                        Term* guard_sel_opt,
                                        const std::vector<std::vector<bool>>& cur_sel) -> bool {
            std::vector<Term*> falsified;
            std::vector<Term*> non_true;
            for (uint32_t cpost : tree.nodes[node_k].child_post_indices) {
                for (size_t q = 0; q < node_cands[cpost].cands.size(); ++q) {
                    if (cur_sel[cpost][q]) continue;
                    Term* ev = solver.eval_worker(w_child_pred[cpost][q]);
                    if (ev == th.false_term()) {
                        falsified.push_back(sel_vars[cpost][q]);
                    } else if (ev != th.true_term()) {
                        non_true.push_back(sel_vars[cpost][q]);
                    }
                }
            }
            if (falsified.empty()) falsified = std::move(non_true);
            if (falsified.empty()) return false;

            std::vector<Term*> clause_lits;
            if (guard_sel_opt) clause_lits.push_back(opt_th.mk_not(guard_sel_opt));
            clause_lits.insert(clause_lits.end(), falsified.begin(), falsified.end());
            octx.add_hard(mk_disj(opt_th, clause_lits));
            return true;
        };

        {
            ChcWorkerSolver& root_w = ensure_node_solver(N - 1);
            LBool r0 = root_w.check_sat();
            if (r0 == LBool::SAT) {
                if (!add_falsified_clause(root_w, N - 1, nullptr, best_sel)) {
                    throw std::runtime_error("empty-warmstart");
                }
            } else if (r0 == LBool::UNSAT) {
                // Root query itself is UNSAT with true interpolants everywhere!
                joint_optimal_ok = true;
            }
        }

        constexpr uint32_t kMaxJointRounds = 32;
        for (uint32_t round = 0; !joint_optimal_ok && round < kMaxJointRounds; ++round) {
            if (timeout && timeout->is_termination_requested()) break;
            ++st->joint_maxsmt_rounds;

            LBool or_st = octx.optimize();
            if (or_st != LBool::SAT) break;

            for (size_t i = 0; i < M; ++i) {
                for (size_t p = 0; p < sel_vars[i].size(); ++p) {
                    best_sel[i][p] = (octx.evaluate_in_model(sel_vars[i][p]) == opt_th.true_term());
                }
            }

            bool all_valid = true;
            bool clause_failed = false;

            // 1. Check root refutation under `best_sel`
            {
                ChcWorkerSolver& root_w = ensure_node_solver(N - 1);
                std::vector<Term*> assumps;
                for (uint32_t cpost : tree.nodes[N - 1].child_post_indices) {
                    for (size_t q = 0; q < best_sel[cpost].size(); ++q) {
                        if (best_sel[cpost][q]) assumps.push_back(w_child_pred[cpost][q]);
                    }
                }
                LBool rr = root_w.check_sat_assuming_worker(assumps);
                if (rr == LBool::SAT) {
                    all_valid = false;
                    if (!add_falsified_clause(root_w, N - 1, nullptr, best_sel)) {
                        clause_failed = true;
                    }
                } else if (rr != LBool::UNSAT) {
                    clause_failed = true;
                }
            }

            // 2. Check local inductiveness top-down for every active internal node
            for (size_t i = M; i-- > 0 && !clause_failed;) {
                if (tree.nodes[i].child_post_indices.empty()) continue; // leaf: valid by construction
                bool any_chosen = false;
                for (bool b : best_sel[i]) {
                    if (b) { any_chosen = true; break; }
                }
                if (!any_chosen) continue;

                ChcWorkerSolver& nw = ensure_node_solver(i);
                std::vector<Term*> base_assumps;
                for (uint32_t cpost : tree.nodes[i].child_post_indices) {
                    for (size_t q = 0; q < best_sel[cpost].size(); ++q) {
                        if (best_sel[cpost][q]) base_assumps.push_back(w_child_pred[cpost][q]);
                    }
                }

                for (size_t p = 0; p < best_sel[i].size(); ++p) {
                    if (!best_sel[i][p]) continue;
                    Term* not_p = nw.to_worker(th.mk_not(node_cands[i].cands[p].pred));
                    std::vector<Term*> assumps = base_assumps;
                    assumps.push_back(not_p);
                    LBool cr = nw.check_sat_assuming_worker(assumps);
                    if (cr == LBool::SAT) {
                        all_valid = false;
                        if (!add_falsified_clause(nw, i, sel_vars[i][p], best_sel)) {
                            clause_failed = true;
                            break;
                        }
                    } else if (cr != LBool::UNSAT) {
                        clause_failed = true;
                        break;
                    }
                }
            }

            if (clause_failed) break;
            if (all_valid) {
                joint_optimal_ok = true;
                break;
            }
        }
    } catch (const std::exception&) {
        joint_optimal_ok = false;
    }

    // ---------------------------------------------------------------------
    // Stage 3b: Deterministic 1-Pass Top-Down Tiered Core Backup
    //   If MaxSMT hit its round/time cap, we STILL know the full candidate set
    //   refutes the tree, so one fast top-down tiered-core pass extracts a
    //   guaranteed tree-inductive low-cost cover!
    // ---------------------------------------------------------------------
    if (!joint_optimal_ok) {
        for (size_t i = 0; i < M; ++i) {
            std::fill(best_sel[i].begin(), best_sel[i].end(), false);
        }
        constexpr uint32_t kTiers[] = {1u, 2u, 3u, 4u, UINT32_MAX};
        bool topdown_ok = true;

        auto justify_children_tiered = [&](size_t node_k, Term* neg_target_opt) -> bool {
            ChcWorkerSolver& nw = ensure_node_solver(node_k);
            if (neg_target_opt) {
                nw.push(1);
                nw.assert_formula(neg_target_opt);
            }
            bool found = false;
            for (uint32_t max_cost : kTiers) {
                if (timeout && timeout->is_termination_requested()) break;
                std::vector<Term*> tier_assumps;
                std::unordered_map<Term*, std::pair<uint32_t, size_t>, TermPtrHash, TermPtrEq> w2cp;
                for (uint32_t cpost : tree.nodes[node_k].child_post_indices) {
                    for (size_t q = 0; q < node_cands[cpost].cands.size(); ++q) {
                        if (node_cands[cpost].cands[q].cost <= max_cost) {
                            Term* wa = w_child_pred[cpost][q];
                            if (wa && w2cp.emplace(wa, std::make_pair(cpost, q)).second) {
                                tier_assumps.push_back(wa);
                            }
                        }
                    }
                }
                LBool r = nw.check_sat_assuming_worker(tier_assumps);
                if (r == LBool::UNSAT) {
                    auto core = nw.get_unsat_assumptions_worker();
                    for (Term* cw : core) {
                        if (auto it = w2cp.find(cw); it != w2cp.end()) {
                            best_sel[it->second.first][it->second.second] = true;
                        }
                    }
                    found = true;
                    break;
                }
            }
            if (neg_target_opt) nw.pop(1);
            return found;
        };

        if (!justify_children_tiered(N - 1, nullptr)) {
            topdown_ok = false;
        }
        for (size_t i = M; i-- > 0 && topdown_ok;) {
            if (tree.nodes[i].child_post_indices.empty()) continue;
            std::vector<Term*> targets;
            for (size_t p = 0; p < best_sel[i].size(); ++p) {
                if (best_sel[i][p]) targets.push_back(node_cands[i].cands[p].pred);
            }
            if (targets.empty()) continue;
            if (!justify_children_tiered(i, th.mk_not(mk_conj(th, targets)))) {
                topdown_ok = false;
            }
        }
        joint_optimal_ok = topdown_ok;
    }

    if (!joint_optimal_ok) return res;

    // Assemble final mapped interpolants over each relation's canonical parameters
    ++st->joint_tree_successes;
    res.status = TreeInterpStatus::Interpolated;
    res.node_interpolants.reserve(M);
    for (size_t i = 0; i < M; ++i) {
        const ExpandedTreeNode& node = tree.nodes[i];
        std::vector<Term*> chosen_preds;
        for (size_t p = 0; p < best_sel[i].size(); ++p) {
            if (best_sel[i][p]) chosen_preds.push_back(node_cands[i].cands[p].pred);
        }
        Term* raw = simplify_chc_term(th, mk_conj(th, chosen_preds));
        res.node_interpolants.emplace_back(
            *node.head_rel_id,
            ChcTreeInterpolator::map_to_canonical_params(prob_, node, raw));
    }
    return res;
}

TreeInterpResult TemplateInterpolator::interpolate_tree(const ExpandedCexTree& tree,
                                                        const TimeoutHandler* timeout) const {
    if (tree.nodes.empty()) {
        TreeInterpResult res;
        res.status = TreeInterpStatus::Failed;
        res.error = "Empty expanded CEX tree";
        return res;
    }

    const size_t N = tree.nodes.size();
    bool has_cyclic_node = false;
    bool has_quant = false;
    for (size_t i = 0; i < N; ++i) {
        if (term_contains_quantifier(tree.nodes[i].formula)) has_quant = true;
        if (i + 1 < N && tree.nodes[i].head_rel_id.has_value()) {
            uint32_t rid = *tree.nodes[i].head_rel_id;
            if (loop_info_[rid].is_cyclic &&
                (!templates_[rid].numeric.empty() || !templates_[rid].boolean.empty())) {
                has_cyclic_node = true;
            }
        }
    }

    // Fast path: non-cyclic or very large derivation trees -> standard tree interpolation directly
    if (!has_cyclic_node || N > 48 || has_quant) {
        ++stats_.plain_tree_fallbacks;
        return ChcTreeInterpolator::interpolate_tree(prob_, tree, timeout, sat_solver_);
    }

    Theory& th = *prob_.th;

    // 1. Check feasibility of the full tree first (if SAT -> RealCex!)
    {
        ChcWorkerSolver chk(th, WorkerMode::Standard, 0, timeout, sat_solver_);
        for (size_t i = 0; i < N; ++i) chk.assert_formula(tree.nodes[i].formula);
        LBool r = chk.check_sat();
        if (r == LBool::SAT) {
            TreeInterpResult res;
            res.status = TreeInterpStatus::RealCex;
            res.cex = ChcTreeInterpolator::extract_cex_from_sat_worker(prob_, tree, chk);
            return res;
        }
        if (r == LBool::UNKNOWN) {
            if (timeout && timeout->is_termination_requested()) {
                TreeInterpResult res;
                res.status = TreeInterpStatus::Failed;
                return res;
            }
            ++stats_.plain_tree_fallbacks;
            return ChcTreeInterpolator::interpolate_tree(prob_, tree, timeout, sat_solver_);
        }
    }

    // 2. Primary engine: Whole-CEX-Tree Joint Template Interpolation Abstraction
    if (N >= 2 && N <= 36) {
        TreeInterpResult joint = interpolate_tree_joint(tree, timeout, &stats_);
        if (joint.status == TreeInterpStatus::Interpolated) {
            return joint;
        }
        if (timeout && timeout->is_termination_requested()) {
            return joint;
        }
    }

    // 3. Hybrid active-forest fallback: per-cut template interpolation on cyclic nodes,
    //    falling back to Craig binary-cut interpolation only on cuts needing non-template formulas!
    ++stats_.hybrid_fallbacks;
    std::vector<Term*> raw_itps(N - 1, nullptr);
    std::vector<bool> replaced(N, false);
    std::vector<Term*> active_formula(N, nullptr);
    for (size_t k = 0; k < N; ++k) active_formula[k] = tree.nodes[k].formula;
    bool all_ok = true;

    for (size_t i = 0; i + 1 < N; ++i) {
        if (timeout && timeout->is_termination_requested()) {
            all_ok = false;
            break;
        }
        const ExpandedTreeNode& node = tree.nodes[i];
        if (!node.head_rel_id.has_value()) { all_ok = false; break; }
        uint32_t rid = *node.head_rel_id;

        std::vector<Term*> a_parts;
        a_parts.push_back(node.formula);
        for (uint32_t cpost : node.child_post_indices) {
            a_parts.push_back(raw_itps[cpost]);
        }
        Term* formula_a = mk_conj(th, a_parts);

        std::vector<Term*> b_parts;
        int st = tree.start_of_subtree[i];
        for (size_t k = 0; k < N; ++k) {
            if ((static_cast<int>(k) < st || k > i) && !replaced[k] && active_formula[k]) {
                b_parts.push_back(active_formula[k]);
            }
        }
        Term* formula_b = mk_conj(th, b_parts);

        Term* itp = nullptr;
        if (loop_info_[rid].is_cyclic) {
            itp = compute_template_cut(rid, formula_a, formula_b, node.interface_vars, timeout);
        }
        if (!itp) {
            itp = ChcTreeInterpolator::compute_binary_cut_interpolant(
                th, formula_a, formula_b, node.interface_vars, timeout, sat_solver_);
        }
        if (!itp) {
            all_ok = false;
            break;
        }
        raw_itps[i] = itp;
        for (int k = st; k < static_cast<int>(i); ++k) replaced[k] = true;
        active_formula[i] = itp;
    }

    if (!all_ok) {
        if (timeout && timeout->is_termination_requested()) {
            TreeInterpResult res;
            res.status = TreeInterpStatus::Failed;
            return res;
        }
        ++stats_.plain_tree_fallbacks;
        return ChcTreeInterpolator::interpolate_tree(prob_, tree, timeout, sat_solver_);
    }

    TreeInterpResult res;
    res.status = TreeInterpStatus::Interpolated;
    res.node_interpolants.reserve(N - 1);
    for (size_t i = 0; i + 1 < N; ++i) {
        const ExpandedTreeNode& node = tree.nodes[i];
        if (!node.head_rel_id.has_value()) continue;
        res.node_interpolants.emplace_back(
            *node.head_rel_id,
            ChcTreeInterpolator::map_to_canonical_params(prob_, node, raw_itps[i]));
    }
    return res;
}

TreeInterpResult TemplateInterpolator::interpolate(const CexDag& dag,
                                                   const TimeoutHandler* timeout) const {
    ExpandedCexTree tree;
    if (!ChcTreeInterpolator::cex_guided_expansion(prob_, dag, tree)) {
        TreeInterpResult res;
        res.status = TreeInterpStatus::Failed;
        res.error = "Failed to expand CEX DAG into tree";
        return res;
    }
    return interpolate_tree(tree, timeout);
}

} // namespace helix::chc
