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

bool verify_binary_interpolant(Theory& th,
                               Term* formula_a,
                               Term* formula_b,
                               Term* cand,
                               const std::unordered_set<TermVariable*>& allowed,
                               const TimeoutHandler* timeout,
                               const std::string& sat_solver) {
    if (!cand || !ChcTreeInterpolator::is_pure_over(cand, allowed)) return false;
    ChcWorkerSolver c1(th, WorkerMode::Standard, 200, timeout, sat_solver);
    c1.assert_formula(formula_a);
    c1.assert_formula(th.mk_not(cand));
    if (c1.check_sat() != LBool::UNSAT) return false;
    ChcWorkerSolver c2(th, WorkerMode::Standard, 200, timeout, sat_solver);
    c2.assert_formula(cand);
    c2.assert_formula(formula_b);
    return c2.check_sat() == LBool::UNSAT;
}

Term* compute_binary_cut_impl(Theory& th,
                              Term* formula_a,
                              Term* formula_b,
                              const std::vector<TermVariable*>& iface,
                              bool allow_disj_split,
                              const TimeoutHandler* timeout,
                              const std::string& sat_solver) {
    std::unordered_set<TermVariable*> allowed(iface.begin(), iface.end());

    auto verify_bin_itp = [&](Term* cand) -> bool {
        return verify_binary_interpolant(th, formula_a, formula_b, cand, allowed, timeout, sat_solver);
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

    // 2. Disjunctive DNF split when A or B is a top-level disjunction (avoids losing precision
    //    on multi-path / disjunctive cuts if monolithic interpolation could not complete).
    if (allow_disj_split) {
        std::vector<Term*> a_disjs;
        std::vector<Term*> b_disjs;
        flatten_disjunction(formula_a, a_disjs);
        flatten_disjunction(formula_b, b_disjs);
        if ((a_disjs.size() > 1 || b_disjs.size() > 1) &&
            a_disjs.size() <= 8 && b_disjs.size() <= 8 &&
            a_disjs.size() * b_disjs.size() <= 16) {
            std::vector<Term*> outer_disj;
            outer_disj.reserve(a_disjs.size());
            bool all_ok = true;
            for (Term* ai : a_disjs) {
                if (timeout && timeout->is_termination_requested()) { all_ok = false; break; }
                std::vector<Term*> inner_conj;
                inner_conj.reserve(b_disjs.size());
                for (Term* bj : b_disjs) {
                    if (timeout && timeout->is_termination_requested()) { all_ok = false; break; }
                    Term* sub_itp = compute_binary_cut_impl(
                        th, ai, bj, iface, false, timeout, sat_solver);
                    if (!sub_itp) { all_ok = false; break; }
                    inner_conj.push_back(sub_itp);
                }
                if (!all_ok) break;
                outer_disj.push_back(simplify_chc_term(th, mk_conj(th, inner_conj)));
            }
            if (all_ok && !outer_disj.empty()) {
                Term* cand = simplify_chc_term(th, mk_disj(th, outer_disj));
                if (verify_bin_itp(cand)) return cand;
            }
        }
    }

    // 3. Pure fallback 1: Equality-elimination projection of A onto `iface`
    Term* proj = project_by_eq_elim(th, formula_a, allowed);
    if (proj && proj != th.true_term() && verify_bin_itp(proj)) {
        return proj;
    }

    // 4. Pure fallback 2: LRA quantifier elimination over A-local Real variables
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

    // 5. Pure fallback 3: Model-Based Projection (MBP) + UNSAT-core iterative disjunctive cover!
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
                if (verify_bin_itp(cand)) return cand;
                break;
            }
            if (ra != LBool::SAT) break;

            mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return wa.eval(t); };
            Term* cube = nullptr;
            if (!elim_terms.empty()) {
                try {
                    Term* mp = mbp::generalize_model(th, eval_fn, a_conjs, elim_terms,
                                                     mbp::GenMode::PROJ_LOCAL, 8);
                    if (mp && mp != th.false_term() &&
                        ChcTreeInterpolator::is_pure_over(mp, allowed)) {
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
            std::vector<Term*> raw_lits;
            flatten_conjunction(cube, raw_lits);
            std::vector<Term*> lits;
            lits.reserve(raw_lits.size());
            for (Term* lit : raw_lits) {
                if (lit && lit != th.true_term()) lits.push_back(lit);
            }
            if (lits.empty()) {
                // `cube` is vacuously `true`: only sound if `formula_b` itself is UNSAT.
                if (wb.check_sat() != LBool::UNSAT) break;
            } else {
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

// Splice subtree rooted at `src_idx` in `src_tree` into position `dst_idx` of `dst_tree`.
CexDag splice_trees_to_dag(const ExpandedCexTree& src_tree, uint32_t src_idx,
                           const ExpandedCexTree& dst_tree, uint32_t dst_idx) {
    CexDag dag;
    std::function<uint32_t(const ExpandedCexTree&, uint32_t, bool)> emit =
        [&](const ExpandedCexTree& tr, uint32_t nid, bool in_dst) -> uint32_t {
        if (in_dst && nid == dst_idx) {
            return emit(src_tree, src_idx, false);
        }
        const ExpandedTreeNode& en = tr.nodes[nid];
        std::vector<uint32_t> ch;
        ch.reserve(en.child_post_indices.size());
        for (uint32_t cidx : en.child_post_indices) {
            ch.push_back(emit(tr, cidx, in_dst));
        }
        uint32_t did = static_cast<uint32_t>(dag.nodes.size());
        dag.nodes.push_back(CexDagNode{en.clause_id, std::move(ch)});
        return did;
    };
    dag.root = emit(dst_tree, static_cast<uint32_t>(dst_tree.nodes.size() - 1), true);
    return dag;
}

} // namespace

Term* ChcTreeInterpolator::compute_binary_cut_interpolant(
    Theory& th,
    Term* formula_a,
    Term* formula_b,
    const std::vector<TermVariable*>& iface,
    const TimeoutHandler* timeout,
    const std::string& sat_solver) {
    return compute_binary_cut_impl(th, formula_a, formula_b, iface, true, timeout, sat_solver);
}

Term* ChcTreeInterpolator::compute_disjunctive_cut_interpolant(
    Theory& th,
    Term* formula_a,
    Term* formula_b,
    const std::vector<TermVariable*>& iface,
    const TimeoutHandler* timeout,
    const std::string& sat_solver) {
    std::unordered_set<TermVariable*> allowed(iface.begin(), iface.end());

    // 1. If A or B is explicitly disjunctive, compute DNF-split interpolant directly
    std::vector<Term*> a_disjs;
    std::vector<Term*> b_disjs;
    flatten_disjunction(formula_a, a_disjs);
    flatten_disjunction(formula_b, b_disjs);
    if ((a_disjs.size() > 1 || b_disjs.size() > 1) &&
        a_disjs.size() <= 8 && b_disjs.size() <= 8 &&
        a_disjs.size() * b_disjs.size() <= 16) {
        // Prefer monolithic Craig interpolant first if it produces a concise relational formula
        Term* mono = compute_binary_cut_impl(th, formula_a, formula_b, iface, false, timeout, sat_solver);
        if (mono) return mono;

        std::vector<Term*> outer_disj;
        outer_disj.reserve(a_disjs.size());
        bool all_ok = true;
        for (Term* ai : a_disjs) {
            if (timeout && timeout->is_termination_requested()) { all_ok = false; break; }
            std::vector<Term*> inner_conj;
            inner_conj.reserve(b_disjs.size());
            for (Term* bj : b_disjs) {
                if (timeout && timeout->is_termination_requested()) { all_ok = false; break; }
                Term* sub_itp = compute_binary_cut_impl(
                    th, ai, bj, iface, false, timeout, sat_solver);
                if (!sub_itp) { all_ok = false; break; }
                inner_conj.push_back(sub_itp);
            }
            if (!all_ok) break;
            outer_disj.push_back(simplify_chc_term(th, mk_conj(th, inner_conj)));
        }
        if (all_ok && !outer_disj.empty()) {
            Term* cand = simplify_chc_term(th, mk_disj(th, outer_disj));
            if (verify_binary_interpolant(th, formula_a, formula_b, cand, allowed, timeout, sat_solver)) {
                return cand;
            }
        }
    }

    // 2. Otherwise use full binary cut (which includes MBP disjunctive cube cover)
    return compute_binary_cut_impl(th, formula_a, formula_b, iface, true, timeout, sat_solver);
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
                    res.error = "impure-tree-itp@" + std::to_string(i);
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
            if (timeout && timeout->is_termination_requested()) {
                res.status = TreeInterpStatus::Failed;
                if (res.error.empty()) res.error = "timeout";
                return res;
            }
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
            if (timeout && timeout->is_termination_requested()) {
                seq_ok = false;
                if (res.error.empty()) res.error = "timeout";
                break;
            }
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

MultiCexInterpResult ChcTreeInterpolator::interpolate_multi(const ChcProblem& prob,
                                                            std::span<const CexDag> dags,
                                                            const TimeoutHandler* timeout,
                                                            const std::string& sat_solver,
                                                            uint32_t max_nodes_per_tree) {
    MultiCexInterpResult res;
    if (dags.empty()) {
        res.status = TreeInterpStatus::Failed;
        res.error = "Empty CEX DAG batch";
        return res;
    }

    if (dags.size() == 1) {
        TreeInterpResult tr = interpolate(prob, dags[0], timeout, sat_solver);
        res.status = tr.status;
        res.rel_interpolants = std::move(tr.node_interpolants);
        res.cex = std::move(tr.cex);
        res.error = std::move(tr.error);
        return res;
    }

    Theory& th = *prob.th;

    // 1. Expand all DAGs into trees and immediately check each for a RealCex
    std::vector<ExpandedCexTree> trees;
    trees.reserve(dags.size());
    for (const CexDag& d : dags) {
        if (timeout && timeout->is_termination_requested()) {
            res.status = TreeInterpStatus::Failed;
            res.error = "timeout";
            return res;
        }
        ExpandedCexTree tr;
        if (!cex_guided_expansion(prob, d, tr, max_nodes_per_tree)) continue;
        if (tr.nodes.empty()) continue;

        ChcWorkerSolver chk(th, WorkerMode::Standard, 0, timeout, sat_solver);
        for (const ExpandedTreeNode& n : tr.nodes) chk.assert_formula(n.formula);
        LBool sr = chk.check_sat();
        if (sr == LBool::SAT) {
            res.status = TreeInterpStatus::RealCex;
            res.cex = extract_cex_from_sat_worker(prob, tr, chk);
            return res;
        }
        if (sr == LBool::UNSAT) {
            trees.push_back(std::move(tr));
        }
    }

    if (trees.empty()) {
        res.status = TreeInterpStatus::Failed;
        res.error = "No UNSAT expanded CEX trees in batch";
        return res;
    }

    // 2. Shared-relation joint disjunctive cuts across distinct CEX trees:
    //    For every relation r appearing in >= 2 trees, check (\/_j A_j) /\ (\/_j B_j).
    //    - If SAT: cross-splice subtree j_a into context j_b to extract a genuine RealCex!
    //    - If UNSAT: compute a joint Craig/disjunctive interpolant separating ALL prefixes
    //      from ALL suffixes simultaneously (eliminating alternating-path oscillation).
    struct Occ {
        size_t tree_idx = 0;
        uint32_t node_idx = 0;
    };
    std::unordered_map<uint32_t, std::vector<Occ>> rel_occs;
    for (size_t ti = 0; ti < trees.size(); ++ti) {
        const ExpandedCexTree& tr = trees[ti];
        for (size_t ni = 0; ni + 1 < tr.nodes.size(); ++ni) {
            if (tr.nodes[ni].head_rel_id.has_value()) {
                rel_occs[*tr.nodes[ni].head_rel_id].push_back(Occ{ti, static_cast<uint32_t>(ni)});
            }
        }
    }

    // Dedup set of (rel_id, term)
    std::unordered_map<uint32_t, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> emitted;
    auto record_itp = [&](uint32_t rid, Term* itp, bool is_joint) {
        if (!itp || itp == th.true_term() || itp == th.false_term()) return;
        itp = simplify_chc_term(th, itp);
        if (!itp || itp == th.true_term() || itp == th.false_term()) return;
        if (emitted[rid].insert(itp).second) {
            if (is_joint) res.joint_interpolants.emplace_back(rid, itp);
            res.rel_interpolants.emplace_back(rid, itp);
        }
    };

    constexpr size_t kMaxJointOccs = 4;
    constexpr size_t kMaxJointRels = 8;
    size_t joint_rels_tried = 0;

    for (const auto& [rid, all_occs] : rel_occs) {
        if (joint_rels_tried >= kMaxJointRels) break;
        if (timeout && timeout->is_termination_requested()) break;

        // Pick up to kMaxJointOccs occurrences from distinct trees first
        std::vector<Occ> chosen;
        std::unordered_set<size_t> used_trees;
        for (const Occ& occ : all_occs) {
            if (used_trees.insert(occ.tree_idx).second) {
                chosen.push_back(occ);
                if (chosen.size() >= kMaxJointOccs) break;
            }
        }
        if (chosen.size() < 2) continue;
        ++joint_rels_tried;

        // Create shared interface variables for relation `rid`
        const auto& sorts = prob.rels[rid].arg_sorts;
        std::vector<TermVariable*> shared_iface;
        shared_iface.reserve(sorts.size());
        for (size_t j = 0; j < sorts.size(); ++j) {
            shared_iface.push_back(th.create_fresh_term_variable(
                "jif_" + std::to_string(rid) + "_" + std::to_string(j), sorts[j]));
        }

        std::vector<Term*> a_branches;
        std::vector<Term*> b_branches;
        a_branches.reserve(chosen.size());
        b_branches.reserve(chosen.size());

        for (size_t oi = 0; oi < chosen.size(); ++oi) {
            const ExpandedCexTree& tr = trees[chosen[oi].tree_idx];
            const uint32_t ni = chosen[oi].node_idx;
            const ExpandedTreeNode& cut_node = tr.nodes[ni];
            const int st = tr.start_of_subtree[ni];

            // Build fresh renamings for A-side (subtree [st..ni]) and B-side (outside [st..ni]),
            // mapping cut_node.interface_vars identically to `shared_iface` on both sides.
            std::unordered_map<TermVariable*, Term*> a_ren;
            std::unordered_map<TermVariable*, Term*> b_ren;
            for (size_t j = 0; j < cut_node.interface_vars.size() && j < shared_iface.size(); ++j) {
                a_ren[cut_node.interface_vars[j]] = shared_iface[j];
                b_ren[cut_node.interface_vars[j]] = shared_iface[j];
            }

            std::vector<Term*> a_parts;
            std::vector<Term*> b_parts;
            for (size_t k = 0; k < tr.nodes.size(); ++k) {
                Term* nf = tr.nodes[k].formula;
                if (!nf) continue;
                bool in_sub = (static_cast<int>(k) >= st && k <= ni);
                auto& ren = in_sub ? a_ren : b_ren;
                for (TermVariable* fv : nf->free_vars()) {
                    if (!ren.count(fv)) {
                        ren[fv] = th.create_fresh_term_variable(
                            in_sub ? "ja" : "jb", fv->sort());
                    }
                }
                Term* rf = substitute_term(th, nf, ren);
                if (in_sub) a_parts.push_back(rf);
                else b_parts.push_back(rf);
            }
            a_branches.push_back(simplify_chc_term(th, mk_conj(th, a_parts)));
            b_branches.push_back(simplify_chc_term(th, mk_conj(th, b_parts)));
        }

        Term* a_joint = simplify_chc_term(th, mk_disj(th, a_branches));
        Term* b_joint = simplify_chc_term(th, mk_disj(th, b_branches));

        // Check cross-feasibility of (\/ A_i) /\ (\/ B_j)
        ChcWorkerSolver jchk(th, WorkerMode::Standard, 200, timeout, sat_solver);
        jchk.assert_formula(a_joint);
        jchk.assert_formula(b_joint);
        LBool jr = jchk.check_sat();
        if (jr == LBool::SAT) {
            // Find satisfying pair (ia, ib) and cross-splice into a genuine RealCex!
            size_t hit_a = chosen.size();
            size_t hit_b = chosen.size();
            for (size_t i = 0; i < a_branches.size(); ++i) {
                if (jchk.eval(a_branches[i]) == th.true_term()) { hit_a = i; break; }
            }
            for (size_t i = 0; i < b_branches.size(); ++i) {
                if (jchk.eval(b_branches[i]) == th.true_term()) { hit_b = i; break; }
            }
            if (hit_a < chosen.size() && hit_b < chosen.size()) {
                CexDag spliced_dag = splice_trees_to_dag(
                    trees[chosen[hit_a].tree_idx], chosen[hit_a].node_idx,
                    trees[chosen[hit_b].tree_idx], chosen[hit_b].node_idx);
                ExpandedCexTree spliced_tree;
                if (cex_guided_expansion(prob, spliced_dag, spliced_tree, max_nodes_per_tree)) {
                    ChcWorkerSolver sw(th, WorkerMode::Standard, 0, timeout, sat_solver);
                    for (const ExpandedTreeNode& sn : spliced_tree.nodes) {
                        sw.assert_formula(sn.formula);
                    }
                    if (sw.check_sat() == LBool::SAT) {
                        res.status = TreeInterpStatus::RealCex;
                        res.cex = extract_cex_from_sat_worker(prob, spliced_tree, sw);
                        return res;
                    }
                }
            }
            continue;
        }

        if (jr == LBool::UNSAT) {
            Term* raw_joint = compute_disjunctive_cut_interpolant(
                th, a_joint, b_joint, shared_iface, timeout, sat_solver);
            if (raw_joint) {
                const auto& cparams = prob.rels[rid].canonical_params;
                std::unordered_map<TermVariable*, Term*> to_canon;
                for (size_t j = 0; j < shared_iface.size() && j < cparams.size(); ++j) {
                    to_canon[shared_iface[j]] = cparams[j];
                }
                Term* mapped = simplify_chc_term(th, substitute_term(th, raw_joint, to_canon));
                record_itp(rid, mapped, true);
            }
        }
    }

    // 3. Also compute inductive tree interpolants on the primary tree (and on remaining trees
    //    only if no joint interpolants were found) to guarantee progress while keeping predicates lean.
    const size_t per_tree_limit = res.joint_interpolants.empty() ? trees.size() : 1u;
    for (size_t ti = 0; ti < per_tree_limit; ++ti) {
        if (timeout && timeout->is_termination_requested()) break;
        TreeInterpResult tr = interpolate_tree(prob, trees[ti], timeout, sat_solver);
        if (tr.status == TreeInterpStatus::RealCex) {
            res.status = TreeInterpStatus::RealCex;
            res.cex = std::move(tr.cex);
            return res;
        }
        if (tr.status == TreeInterpStatus::Interpolated) {
            for (const auto& [rid, itp] : tr.node_interpolants) {
                record_itp(rid, itp, false);
            }
        }
    }

    if (!res.rel_interpolants.empty()) {
        res.status = TreeInterpStatus::Interpolated;
    } else {
        res.status = TreeInterpStatus::Failed;
        res.error = "Multi-CEX interpolation produced no interpolants";
    }
    return res;
}

} // namespace helix::chc
