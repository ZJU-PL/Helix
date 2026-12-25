#include "chc/chc_template_interp.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "opt/opt_context.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

TemplateInterpolator::TemplateInterpolator(const ChcProblem& prob,
                                           const std::vector<RelLoopInfo>& loop_info,
                                           const std::vector<RelTemplates>& templates,
                                           std::string sat_solver)
    : prob_(prob),
      loop_info_(loop_info),
      templates_(templates),
      sat_solver_(std::move(sat_solver)) {}

Term* TemplateInterpolator::compute_template_cut(uint32_t rel_id,
                                                 Term* formula_a,
                                                 Term* formula_b,
                                                 const std::vector<TermVariable*>& iface,
                                                 const TimeoutHandler* timeout) const {
    Theory& th = *prob_.th;
    const RelTemplates& rt = templates_[rel_id];
    if (rt.numeric.empty() && rt.boolean.empty()) return nullptr;
    if (timeout && timeout->is_termination_requested()) return nullptr;

    // Build substitution from canonical_params -> interface_vars
    const auto& cparams = prob_.rels[rel_id].canonical_params;
    std::unordered_map<TermVariable*, Term*> p2if;
    for (size_t i = 0; i < cparams.size() && i < iface.size(); ++i) {
        p2if[cparams[i]] = iface[i];
    }

    struct CandPred {
        Term* pred = nullptr;
        uint32_t cost = 1;
    };
    std::vector<CandPred> cands;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_cand;

    auto add_cand = [&](Term* p, uint32_t cost) {
        p = simplify_chc_term(th, p);
        if (!p || p == th.true_term() || p == th.false_term()) return;
        if (seen_cand.insert(p).second) {
            cands.push_back({p, cost});
        }
    };

    // 1. Numeric template optimization via OptContext in `box` mode on an isolated Theory.
    if (!rt.numeric.empty() && !term_contains_quantifier(formula_a)) {
        try {
            Theory opt_th(Logics::all_logic());
            ChcTermTranslator to_opt(th, opt_th);
            to_opt.clone_declarations();

            uint64_t sk_ctr = 0;
            auto skolemize_all = [&](Term* t) {
                for (TermVariable* fv : t->free_vars()) {
                    Sort* ds = to_opt.translate_sort(fv->sort());
                    std::string nm = "@ot." + std::to_string(sk_ctr++);
                    FunctionSymbol* fs = opt_th.declare_fun(nm, {}, ds);
                    to_opt.bind_var(fv, opt_th.term(fs));
                }
            };
            // Collect all vars across formula_a and iface first
            std::unordered_set<TermVariable*> all_vars;
            for (TermVariable* v : formula_a->free_vars()) all_vars.insert(v);
            for (TermVariable* v : iface) all_vars.insert(v);
            for (TermVariable* v : all_vars) {
                Sort* ds = to_opt.translate_sort(v->sort());
                std::string nm = "@ot." + std::to_string(sk_ctr++);
                FunctionSymbol* fs = opt_th.declare_fun(nm, {}, ds);
                to_opt.bind_var(v, opt_th.term(fs));
            }
            (void)skolemize_all;

            Term* wa = to_opt.translate_term(formula_a);
            opt::OptContext octx(opt_th);
            octx.params().priority = "box";
            octx.params().optsmt_engine = "basic";
            octx.params().timeout_ms = 120;
            if (timeout && timeout->has_timeout()) {
                octx.params().timeout_ms = std::min<int64_t>(120, timeout->remaining_ms());
            }
            if (!sat_solver_.empty() && sat_solver_ != "auto") {
                octx.params().sat_solver = sat_solver_;
            }
            octx.add_hard(wa);

            struct ObjMeta {
                unsigned obj_idx = 0;
                Term* parent_expr = nullptr;
                uint32_t cost = 1;
                bool is_max = true;
            };
            std::vector<ObjMeta> objs;
            for (const NumericTemplate& nt : rt.numeric) {
                Term* pe = simplify_chc_term(th, substitute_term(th, nt.expr, p2if));
                Term* we = to_opt.translate_term(pe);
                if (!we || !we->sort()->is_numeric_sort()) continue;
                if (nt.want_upper) {
                    unsigned idx = octx.add_objective(we, true);
                    objs.push_back({idx, pe, nt.cost, true});
                }
                if (nt.want_lower) {
                    unsigned idx = octx.add_objective(we, false);
                    objs.push_back({idx, pe, nt.cost, false});
                }
            }

            if (!objs.empty()) {
                LBool r = octx.optimize();
                if (r == LBool::UNSAT) {
                    return th.false_term();
                }
                if (r == LBool::SAT) {
                    for (const ObjMeta& om : objs) {
                        Sort* s = om.parent_expr->sort()->real_sort();
                        Sort* s2[2] = {s, s};
                        if (om.is_max) {
                            opt::OptValue ub = octx.get_upper_value(om.obj_idx);
                            if (ub.is_finite()) {
                                if (s->is_int_sort()) {
                                    Rational b = ub.finite;
                                    if (ub.eps_coeff < 0) b = b - Rational::one();
                                    if (b.is_integral()) {
                                        Term* bt = th.constant(b, s);
                                        add_cand(th.term(th.get_function(smtlib::LEQ, s2),
                                                         om.parent_expr, bt),
                                                 om.cost);
                                    }
                                } else {
                                    Term* bt = th.constant(ub.finite, s);
                                    const char* op = (ub.eps_coeff < 0) ? smtlib::LT : smtlib::LEQ;
                                    add_cand(th.term(th.get_function(op, s2),
                                                     om.parent_expr, bt),
                                             om.cost);
                                }
                            }
                        } else {
                            opt::OptValue lb = octx.get_lower_value(om.obj_idx);
                            if (lb.is_finite()) {
                                if (s->is_int_sort()) {
                                    Rational b = lb.finite;
                                    if (lb.eps_coeff > 0) b = b + Rational::one();
                                    if (b.is_integral()) {
                                        Term* bt = th.constant(b, s);
                                        add_cand(th.term(th.get_function(smtlib::LEQ, s2),
                                                         bt, om.parent_expr),
                                                 om.cost);
                                    }
                                } else {
                                    Term* bt = th.constant(lb.finite, s);
                                    const char* op = (lb.eps_coeff > 0) ? smtlib::LT : smtlib::LEQ;
                                    add_cand(th.term(th.get_function(op, s2),
                                                     bt, om.parent_expr),
                                             om.cost);
                                }
                            }
                        }
                    }
                }
            }
        } catch (const std::exception&) {
            // Fall through gracefully
        }
    }

    // 2. Boolean / equality / tester template implication checks with SAT-model filtering on A_i
    if (!rt.boolean.empty()) {
        ChcWorkerSolver wa_solver(th, WorkerMode::Standard, 100, timeout, sat_solver_);
        wa_solver.assert_formula(formula_a);
        LBool ar = wa_solver.check_sat();
        if (ar == LBool::UNSAT) return th.false_term();
        if (ar == LBool::SAT) {
            std::vector<CandPred> rem;
            for (const BoolTemplate& bt : rt.boolean) {
                Term* inst = simplify_chc_term(th, substitute_term(th, bt.pred, p2if));
                if (!inst || inst == th.true_term() || inst == th.false_term()) continue;
                Term* ev = wa_solver.eval(inst);
                if (ev == th.true_term()) rem.push_back({inst, bt.cost});
            }
            while (!rem.empty()) {
                if (timeout && timeout->is_termination_requested()) break;
                CandPred cur = rem.back();
                rem.pop_back();
                wa_solver.push();
                wa_solver.assert_formula(th.mk_not(cur.pred));
                LBool cr = wa_solver.check_sat();
                if (cr == LBool::UNSAT) {
                    add_cand(cur.pred, cur.cost);
                    wa_solver.pop();
                } else if (cr == LBool::SAT) {
                    // Filter remaining candidates with new counterexample model!
                    std::vector<CandPred> next_rem;
                    for (const auto& rc : rem) {
                        if (wa_solver.eval(rc.pred) == th.true_term()) next_rem.push_back(rc);
                    }
                    rem = std::move(next_rem);
                    wa_solver.pop();
                } else {
                    wa_solver.pop();
                }
            }
        }
    }

    if (cands.empty()) return nullptr;

    // 3. Tiered cost-guided selection against B_i using UNSAT assumptions core minimization!
    constexpr uint32_t kTiers[] = {1u, 2u, 4u, UINT32_MAX};
    ChcWorkerSolver wb_solver(th, WorkerMode::Standard, 150, timeout, sat_solver_);
    wb_solver.assert_formula(formula_b);

    for (uint32_t max_cost : kTiers) {
        if (timeout && timeout->is_termination_requested()) return nullptr;
        std::vector<Term*> tier_worker_assumps;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w_to_parent;
        for (const auto& cp : cands) {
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
                for (const auto& cp : cands) {
                    if (cp.cost <= max_cost) core_p.push_back(cp.pred);
                }
            }
            Term* candidate = simplify_chc_term(th, mk_conj(th, core_p));

            // Soundness sanity check: confirm A_i => candidate (takes < 1ms and guarantees exactness)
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

TreeInterpResult TemplateInterpolator::interpolate_tree(const ExpandedCexTree& tree,
                                                        const TimeoutHandler* timeout) const {
    if (tree.nodes.empty()) {
        TreeInterpResult res;
        res.status = TreeInterpStatus::Failed;
        res.error = "Empty expanded CEX tree";
        return res;
    }

    const size_t N = tree.nodes.size();
    // Check if any non-root node belongs to a cyclic relation with numeric templates
    bool has_cyclic_node = false;
    for (size_t i = 0; i + 1 < N; ++i) {
        const auto& node = tree.nodes[i];
        if (node.head_rel_id.has_value() && loop_info_[*node.head_rel_id].is_cyclic &&
            !templates_[*node.head_rel_id].numeric.empty()) {
            has_cyclic_node = true;
            break;
        }
    }

    // Fast path: non-cyclic or very large derivation trees -> standard tree interpolation directly
    if (!has_cyclic_node || N > 48) {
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
            return ChcTreeInterpolator::interpolate_tree(prob_, tree, timeout, sat_solver_);
        }
    }

    // 2. Bottom-up post-order cost-guided template interpolation with active-forest replacement
    //    (replacing each interpolated subtree [start[i], i] with raw_itps[i] so inductive tree
    //    soundness holds for both linear and nonlinear derivation trees!).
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

        // A_i = node.formula /\ (/\_{child} raw_itps[child])
        std::vector<Term*> a_parts;
        a_parts.push_back(node.formula);
        for (uint32_t cpost : node.child_post_indices) {
            a_parts.push_back(raw_itps[cpost]);
        }
        Term* formula_a = mk_conj(th, a_parts);

        // B_i = conjunction of all currently active roots outside subtree [start_of_subtree[i], i]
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
            // Fall back cleanly to ordinary Craig interpolation for this cut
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
        // Complete fallback to full tree interpolation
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
