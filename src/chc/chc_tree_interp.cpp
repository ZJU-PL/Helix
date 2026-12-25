#include "chc/chc_tree_interp.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "model/mbp/mbp.hpp"

#include <functional>
#include <unordered_set>

namespace helix::chc {

bool ChcTreeInterpolator::cex_guided_expansion(const ChcProblem& prob,
                                               const CexDag& dag,
                                               ExpandedCexTree& out_tree,
                                               uint32_t max_nodes) {
    out_tree.nodes.clear();
    out_tree.start_of_subtree.clear();
    if (dag.nodes.empty() || dag.root >= dag.nodes.size()) return false;
    Theory& th = *prob.th;
    uint32_t edge_ctr = 0;

    std::function<bool(uint32_t, uint32_t&)> expand =
        [&](uint32_t dag_idx, uint32_t& out_post_idx) -> bool {
        if (out_tree.nodes.size() >= max_nodes) return false;
        if (dag_idx >= dag.nodes.size()) return false;
        const CexDagNode& dn = dag.nodes[dag_idx];
        if (dn.clause_id >= prob.clauses.size()) return false;
        const HornClause& c = prob.clauses[dn.clause_id];
        if (dn.children.size() != c.body.size()) return false;

        int subtree_start = static_cast<int>(out_tree.nodes.size());
        std::vector<uint32_t> child_posts;
        child_posts.reserve(dn.children.size());
        for (uint32_t ch : dn.children) {
            uint32_t cpost = 0;
            if (!expand(ch, cpost)) return false;
            child_posts.push_back(cpost);
        }

        ExpandedTreeNode node;
        node.post_idx = static_cast<uint32_t>(out_tree.nodes.size());
        node.clause_id = dn.clause_id;
        node.start_of_subtree = subtree_start;
        node.child_post_indices = std::move(child_posts);

        // Fresh node-local clause variables
        for (TermVariable* v : c.vars) {
            node.var_rename[v] = th.create_fresh_term_variable("tn", v->sort());
        }

        std::vector<Term*> parts;
        if (c.constraint && c.constraint != th.true_term()) {
            parts.push_back(substitute_term(th, c.constraint, node.var_rename));
        }

        // Interface variables for this node's head (shared ONLY with parent node)
        if (c.head.has_value()) {
            node.head_rel_id = c.head->rel_id;
            const auto& sorts = prob.rels[c.head->rel_id].arg_sorts;
            node.interface_vars.reserve(sorts.size());
            for (size_t j = 0; j < sorts.size(); ++j) {
                TermVariable* iv = th.create_fresh_term_variable(
                    "if_" + std::to_string(edge_ctr++), sorts[j]);
                node.interface_vars.push_back(iv);
                Term* ha = substitute_term(th, c.head->args[j], node.var_rename);
                parts.push_back(th.mk_eq(iv, ha));
            }
        }

        // Link each child's interface variables to this node's body arguments
        for (size_t k = 0; k < c.body.size(); ++k) {
            const ExpandedTreeNode& ch = out_tree.nodes[node.child_post_indices[k]];
            if (ch.interface_vars.size() != c.body[k].args.size()) return false;
            for (size_t j = 0; j < c.body[k].args.size(); ++j) {
                Term* ba = substitute_term(th, c.body[k].args[j], node.var_rename);
                parts.push_back(th.mk_eq(ch.interface_vars[j], ba));
            }
        }

        // Attach local _size axioms inside this partition if `_size` occurs in `parts`
        std::vector<Term*> sz_axioms;
        ChcVerifier::collect_dt_size_axioms(th, parts, sz_axioms);
        for (Term* ax : sz_axioms) parts.push_back(ax);

        node.formula = simplify_chc_term(th, mk_conj(th, parts));
        out_post_idx = node.post_idx;
        out_tree.start_of_subtree.push_back(node.start_of_subtree);
        out_tree.nodes.push_back(std::move(node));
        return true;
    };

    uint32_t root_post = 0;
    return expand(dag.root, root_post);
}

bool ChcTreeInterpolator::is_pure_over(const Term* itp,
                                       const std::unordered_set<TermVariable*>& allowed_vars) {
    if (!itp) return false;
    if (term_has_leaked_aux_symbol(itp)) return false;
    for (TermVariable* fv : itp->free_vars()) {
        if (!allowed_vars.count(fv)) return false;
    }
    return true;
}

Term* ChcTreeInterpolator::map_to_canonical_params(const ChcProblem& prob,
                                                   const ExpandedTreeNode& node,
                                                   Term* itp) {
    if (!itp || !node.head_rel_id.has_value()) return nullptr;
    Theory& th = *prob.th;
    const auto& params = prob.rels[*node.head_rel_id].canonical_params;
    std::unordered_map<TermVariable*, Term*> subst;
    size_t n = std::min(node.interface_vars.size(), params.size());
    subst.reserve(n * 2 + 1);
    for (size_t j = 0; j < n; ++j) {
        subst[node.interface_vars[j]] = params[j];
    }
    return simplify_chc_term(th, substitute_term(th, itp, subst));
}

ChcCounterexample ChcTreeInterpolator::extract_cex_from_sat_worker(
    const ChcProblem& prob,
    const ExpandedCexTree& tree,
    ChcWorkerSolver& worker) {
    ChcCounterexample cex;
    cex.valid = true;
    cex.nodes.resize(tree.nodes.size());
    for (size_t i = 0; i < tree.nodes.size(); ++i) {
        const ExpandedTreeNode& en = tree.nodes[i];
        CexNode& cn = cex.nodes[i];
        cn.id = static_cast<uint32_t>(i);
        cn.clause_id = en.clause_id;
        cn.children = en.child_post_indices;
        if (en.head_rel_id.has_value()) {
            RelApp inst;
            inst.rel_id = *en.head_rel_id;
            inst.args.reserve(en.interface_vars.size());
            for (TermVariable* iv : en.interface_vars) {
                Term* v = worker.eval(iv);
                inst.args.push_back(v ? v : static_cast<Term*>(iv));
            }
            cn.head_instance = std::move(inst);
        }
        for (const auto& [orig_v, renamed_v] : en.var_rename) {
            Term* v = worker.eval(renamed_v);
            if (v) cn.model_subst[orig_v] = v;
        }
    }
    cex.root = static_cast<uint32_t>(tree.nodes.size() - 1);
    return cex;
}

namespace {

// Eliminate variables not in `keep` via equality substitution on a conjunction formula.
Term* project_by_eq_elim(Theory& th, Term* formula,
                         const std::unordered_set<TermVariable*>& keep) {
    std::vector<Term*> conjs;
    flatten_conjunction(formula, conjs);
    bool progress = true;
    while (progress) {
        progress = false;
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            if (!c || c == th.true_term()) continue;
            TermVariable* ev = nullptr;
            Term* repl = nullptr;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                bool al = a->is_variable() && !keep.count(a->as_var());
                bool bl = b->is_variable() && !keep.count(b->as_var());
                if (al && !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                    ev = a->as_var(); repl = b;
                } else if (bl && !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                    ev = b->as_var(); repl = a;
                }
            }
            if (ev && repl) {
                std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                conjs[i] = th.true_term();
                std::vector<Term*> nxt;
                for (Term* cj : conjs) {
                    if (!cj || cj == th.true_term()) continue;
                    flatten_conjunction(simplify_chc_term(th, substitute_term(th, cj, step)), nxt);
                }
                conjs = std::move(nxt);
                progress = true;
                break;
            }
        }
    }
    // Keep only conjuncts whose free vars are a subset of `keep`!
    std::vector<Term*> kept;
    for (Term* cj : conjs) {
        if (!cj || cj == th.true_term()) continue;
        bool ok = true;
        for (TermVariable* fv : cj->free_vars()) {
            if (!keep.count(fv)) { ok = false; break; }
        }
        if (ok) kept.push_back(cj);
    }
    return simplify_chc_term(th, mk_conj(th, kept));
}

} // namespace

Term* ChcTreeInterpolator::compute_binary_cut_interpolant(
    Theory& th,
    Term* formula_a,
    Term* formula_b,
    const std::vector<TermVariable*>& iface,
    const TimeoutHandler* timeout,
    const std::string& sat_solver) {
    std::unordered_set<TermVariable*> allowed(iface.begin(), iface.end());

    auto verify_bin_itp = [&](Term* cand) -> bool {
        if (!cand || !is_pure_over(cand, allowed)) return false;
        ChcWorkerSolver c1(th, WorkerMode::Standard, 200, timeout, sat_solver);
        c1.assert_formula(formula_a);
        c1.assert_formula(th.mk_not(cand));
        if (c1.check_sat() != LBool::UNSAT) return false;
        ChcWorkerSolver c2(th, WorkerMode::Standard, 200, timeout, sat_solver);
        c2.assert_formula(cand);
        c2.assert_formula(formula_b);
        return c2.check_sat() == LBool::UNSAT;
    };

    // 1. Direct 2-partition Craig interpolation on a clean ProofInterp worker
    try {
        ChcWorkerSolver w(th, WorkerMode::ProofInterp, 0, timeout, sat_solver);
        Term* wa = w.assert_named(formula_a, "@bin_a");
        Term* wb = w.assert_named(formula_b, "@bin_b");
        if (w.check_sat() == LBool::UNSAT) {
            Term* part[2] = {wa, wb};
            int starts[2] = {0, 0};
            auto itps = w.get_interpolants(part, starts);
            if (itps.size() == 1 && itps[0]) {
                Term* cand = simplify_chc_term(th, itps[0]);
                if (verify_bin_itp(cand)) return cand;
            }
        }
    } catch (const std::exception&) {
        // Fall through to pure fallbacks below
    }

    // 2. Pure fallback 1: Equality-elimination projection of A onto `iface`
    Term* proj = project_by_eq_elim(th, formula_a, allowed);
    if (proj && proj != th.true_term() && verify_bin_itp(proj)) {
        return proj;
    }

    // 3. Pure fallback 2: LRA quantifier elimination over A-local Real variables
    std::vector<TermVariable*> a_local;
    bool all_real = true;
    bool all_mbp_ok = true;
    for (TermVariable* fv : formula_a->free_vars()) {
        if (!allowed.count(fv)) {
            a_local.push_back(fv);
            Sort* rs = fv->sort()->real_sort();
            if (!rs->is_real_sort()) all_real = false;
            if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bool_sort()) {
                all_mbp_ok = false;
            }
        }
    }
    if (!a_local.empty() && all_real && !term_contains_quantifier(formula_a)) {
        bool changed = false;
        Term* ex_a = th.exists(a_local, formula_a);
        Term* qe = mbp::eliminate_lra_quantifiers(th, ex_a, changed);
        if (qe && !term_contains_quantifier(qe)) {
            Term* cand = simplify_chc_term(th, qe);
            if (verify_bin_itp(cand)) return cand;
        }
    }

    // 4. Pure fallback 3: Model-Based Projection (MBP) + UNSAT-core iterative interpolant!
    // Covers A with finitely many MBP-projected cubes C_k(iface) generalized via UNSAT core against B.
    if (all_mbp_ok && !term_contains_quantifier(formula_a) && !iface.empty()) {
        ChcWorkerSolver wa(th, WorkerMode::Standard, 0, timeout, sat_solver);
        wa.assert_formula(formula_a);
        ChcWorkerSolver wb(th, WorkerMode::Standard, 0, timeout, sat_solver);
        wb.assert_formula(formula_b);

        std::vector<Term*> a_conjs;
        flatten_conjunction(formula_a, a_conjs);
        std::vector<Term*> elim_terms(a_local.begin(), a_local.end());
        std::vector<Term*> disjuncts;

        for (uint32_t iter = 0; iter < 16; ++iter) {
            if (timeout && timeout->is_termination_requested()) break;
            LBool ra = wa.check_sat();
            if (ra == LBool::UNSAT) {
                Term* cand = simplify_chc_term(th, mk_disj(th, disjuncts));
                if (is_pure_over(cand, allowed)) return cand;
                break;
            }
            if (ra != LBool::SAT) break;

            mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return wa.eval(t); };
            Term* cube = nullptr;
            if (!elim_terms.empty()) {
                try {
                    Term* mp = mbp::generalize_model(th, eval_fn, a_conjs, elim_terms,
                                                     mbp::GenMode::PROJ_LOCAL, 8);
                    if (mp && mp != th.false_term() && is_pure_over(mp, allowed)) {
                        cube = simplify_chc_term(th, mp);
                    }
                } catch (const std::exception&) {
                    cube = nullptr;
                }
            }
            if (!cube) {
                std::vector<Term*> eqs;
                for (TermVariable* iv : iface) {
                    Term* v = wa.eval(iv);
                    if (v) eqs.push_back(th.mk_eq(iv, v));
                }
                cube = simplify_chc_term(th, mk_conj(th, eqs));
            }

            // Generalize `cube` via UNSAT core against B!
            std::vector<Term*> lits;
            flatten_conjunction(cube, lits);
            if (!lits.empty()) {
                wb.push(1);
                std::vector<Term*> w_assumps;
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w_to_orig;
                for (Term* lit : lits) {
                    Term* wl = wb.to_worker(lit);
                    w_assumps.push_back(wl);
                    w_to_orig[wl] = lit;
                }
                LBool rb = wb.check_sat_assuming_worker(w_assumps);
                if (rb == LBool::UNSAT) {
                    auto core = wb.get_unsat_assumptions_worker();
                    wb.pop(1);
                    std::vector<Term*> shrunk;
                    for (Term* wc : core) {
                        if (auto it = w_to_orig.find(wc); it != w_to_orig.end()) {
                            shrunk.push_back(it->second);
                        }
                    }
                    if (!shrunk.empty()) cube = simplify_chc_term(th, mk_conj(th, shrunk));
                } else {
                    wb.pop(1);
                    break;
                }
            }

            disjuncts.push_back(cube);
            wa.assert_formula(th.mk_not(cube));
        }
    }

    return nullptr;
}

TreeInterpResult ChcTreeInterpolator::interpolate_tree(const ChcProblem& prob,
                                                       const ExpandedCexTree& tree,
                                                       const TimeoutHandler* timeout,
                                                       const std::string& sat_solver) {
    TreeInterpResult res;
    if (tree.nodes.empty()) {
        res.status = TreeInterpStatus::Failed;
        res.error = "Empty expanded CEX tree";
        return res;
    }
    Theory& th = *prob.th;
    const size_t N = tree.nodes.size();

    // 1. Solve on proof-producing worker
    ChcWorkerSolver worker(th, WorkerMode::ProofInterp, 0, timeout, sat_solver);
    std::vector<Term*> wparts;
    wparts.reserve(N);
    for (size_t i = 0; i < N; ++i) {
        wparts.push_back(worker.assert_named(tree.nodes[i].formula, "@chc_p" + std::to_string(i)));
    }

    LBool sr = worker.check_sat();
    if (sr == LBool::SAT) {
        res.status = TreeInterpStatus::RealCex;
        res.cex = extract_cex_from_sat_worker(prob, tree, worker);
        return res;
    }
    if (sr == LBool::UNKNOWN) {
        // Retry with Standard worker (e.g. if BV or MCSAT/other fast solver can decide SAT/UNSAT)
        ChcWorkerSolver std_w(th, WorkerMode::Standard, 0, timeout, sat_solver);
        for (size_t i = 0; i < N; ++i) std_w.assert_formula(tree.nodes[i].formula);
        LBool r2 = std_w.check_sat();
        if (r2 == LBool::SAT) {
            res.status = TreeInterpStatus::RealCex;
            res.cex = extract_cex_from_sat_worker(prob, tree, std_w);
            return res;
        }
        res.status = TreeInterpStatus::Failed;
        res.error = "Worker returned unknown on CEX tree";
        return res;
    }

    // 2. UNSAT with N == 1 (root query with no body) -> shouldn't reach here for spurious CEX
    if (N == 1) {
        res.status = TreeInterpStatus::Interpolated;
        return res;
    }

    // 3. Request full tree interpolants from HelixSolver::get_interpolants
    std::vector<Term*> raw_itps;
    bool tree_itp_ok = true;
    try {
        raw_itps = worker.get_interpolants(wparts, tree.start_of_subtree);
        if (raw_itps.size() != N - 1) tree_itp_ok = false;
    } catch (const std::exception& ex) {
        tree_itp_ok = false;
        res.error = ex.what();
    }

    // 4. Verify symbol purity AND inductive tree soundness of every cut;
    //    if any cut is impure or non-inductive, repair sequentially bottom-up by replacing
    //    each interpolated subtree with its interpolant in the remaining forest!
    std::vector<Term*> final_raw(N - 1, nullptr);
    bool tree_inductive = tree_itp_ok;
    if (tree_inductive) {
        for (size_t i = 0; i + 1 < N; ++i) {
            const ExpandedTreeNode& node = tree.nodes[i];
            std::unordered_set<TermVariable*> allowed(
                node.interface_vars.begin(), node.interface_vars.end());
            if (!raw_itps[i] || !is_pure_over(raw_itps[i], allowed)) {
                tree_inductive = false;
                if (res.error.empty()) {
                    res.error = "impure-tree-itp@" + std::to_string(i) + "=" +
                                (raw_itps[i] ? raw_itps[i]->to_string() : "null");
                }
                break;
            }
            final_raw[i] = simplify_chc_term(th, raw_itps[i]);
        }
    }

    // Verify inductive tree entailment: for each node i (including root N-1),
    //   (/\_{c in children(i)} final_raw[c]) /\ node[i].formula => (i < N-1 ? final_raw[i] : false)
    if (tree_inductive) {
        for (size_t i = 0; i < N; ++i) {
            const ExpandedTreeNode& node = tree.nodes[i];
            ChcWorkerSolver chk(th, WorkerMode::Standard, 150, timeout, sat_solver);
            chk.assert_formula(node.formula);
            for (uint32_t cpost : node.child_post_indices) {
                chk.assert_formula(final_raw[cpost]);
            }
            if (i + 1 < N) {
                chk.assert_formula(th.mk_not(final_raw[i]));
            }
            LBool cr = chk.check_sat();
            if (cr != LBool::UNSAT) {
                tree_inductive = false;
                if (res.error.empty()) {
                    res.error = "non-inductive@" + std::to_string(i) + "(" +
                                std::string(lbool_to_string(cr)) + ")";
                }
                break;
            }
        }
    }

    if (!tree_inductive) {
        // Sequential bottom-up inductive tree interpolation:
        // Maintain the active forest where each completed subtree [start[c], c] is replaced by
        // its computed interpolant final_raw[c], guaranteeing A_i /\ B_i remains UNSAT by induction!
        std::fill(final_raw.begin(), final_raw.end(), nullptr);
        std::vector<bool> replaced(N, false);
        std::vector<Term*> active_formula(N, nullptr);
        for (size_t i = 0; i < N; ++i) active_formula[i] = tree.nodes[i].formula;

        bool seq_ok = true;
        for (size_t i = 0; i + 1 < N; ++i) {
            const ExpandedTreeNode& node = tree.nodes[i];
            std::vector<Term*> a_parts;
            a_parts.push_back(node.formula);
            for (uint32_t cpost : node.child_post_indices) {
                a_parts.push_back(final_raw[cpost]);
            }
            // B_i = conjunction of all currently active roots outside subtree [start[i], i]
            std::vector<Term*> b_parts;
            int st = tree.start_of_subtree[i];
            for (size_t k = 0; k < N; ++k) {
                if ((static_cast<int>(k) < st || k > i) && !replaced[k] && active_formula[k]) {
                    b_parts.push_back(active_formula[k]);
                }
            }
            Term* itp = compute_binary_cut_interpolant(
                th, mk_conj(th, a_parts), mk_conj(th, b_parts),
                node.interface_vars, timeout, sat_solver);
            if (!itp) {
                seq_ok = false;
                break;
            }
            final_raw[i] = itp;
            // Replace entire subtree [st .. i] by single active root `final_raw[i]` at slot `i`!
            for (int k = st; k < static_cast<int>(i); ++k) replaced[k] = true;
            active_formula[i] = itp;
        }
        if (!seq_ok) {
            res.status = TreeInterpStatus::Failed;
            if (res.error.empty()) res.error = "Sequential inductive tree interpolation failed";
            return res;
        }
    }

    res.status = TreeInterpStatus::Interpolated;
    res.node_interpolants.reserve(N - 1);
    for (size_t i = 0; i + 1 < N; ++i) {
        const ExpandedTreeNode& node = tree.nodes[i];
        if (!node.head_rel_id.has_value()) continue;
        Term* mapped = final_raw[i] ? map_to_canonical_params(prob, node, final_raw[i]) : nullptr;
        res.node_interpolants.emplace_back(*node.head_rel_id, mapped);
    }
    return res;
}

TreeInterpResult ChcTreeInterpolator::interpolate(const ChcProblem& prob,
                                                  const CexDag& dag,
                                                  const TimeoutHandler* timeout,
                                                  const std::string& sat_solver) {
    ExpandedCexTree tree;
    if (!cex_guided_expansion(prob, dag, tree)) {
        TreeInterpResult res;
        res.status = TreeInterpStatus::Failed;
        res.error = "Failed to expand CEX DAG into tree";
        return res;
    }
    return interpolate_tree(prob, tree, timeout, sat_solver);
}

} // namespace helix::chc
