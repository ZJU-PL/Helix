#include "chc/chc_verifier.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <functional>
#include <unordered_set>

namespace helix::chc {

void ChcVerifier::collect_dt_size_axioms(Theory& th,
                                         std::span<Term* const> formulas,
                                         std::vector<Term*>& out_axioms) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_nodes;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_sized;
    std::vector<Term*> stk(formulas.begin(), formulas.end());
    std::vector<Term*> sized_args;

    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !seen_nodes.insert(t).second) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == "_size" && app->num_params() == 1 &&
                app->param(0)->sort()->real_sort()->is_datatype_sort()) {
                if (seen_sized.insert(app->param(0)).second) {
                    sized_args.push_back(app->param(0));
                }
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        }
    }

    if (sized_args.empty()) return;
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    FunctionSymbol* geq_f = th.get_function(smtlib::GEQ, i2);
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
    Term* one = th.numeral(1, is);

    // Emit axioms for each explicitly sized term:
    // - If x is a constructor application (C a_1 ... a_k), directly assert
    //   _size(x) = 1 + sum(_size(a_i)) and recursively process the strictly smaller arguments a_i.
    // - Otherwise, emit depth-1 case-split axioms (_size(x) >= 1 and is-C(x) => _size(x) = 1 + sum(_size(sel(x))))
    //   plus positivity _size(sel(x)) >= 1 WITHOUT unrolling fresh selectors infinitely.
    std::vector<Term*> queue = sized_args;
    size_t head = 0;
    const size_t max_terms = 64;
    while (head < queue.size() && queue.size() < max_terms) {
        Term* x = queue[head++];
        Sort* ds = x->sort()->real_sort();
        if (!ds->is_datatype_sort()) continue;
        SortSymbol* dsym = ds->symbol();
        Term* x_arr[1] = {x};
        Term* sx = th.term("_size", x_arr);
        out_axioms.push_back(th.term(geq_f, sx, one));

        if (x->is_application() && x->as_app()->function()->is_constructor()) {
            Term* sum = one;
            for (Term* arg : x->as_app()->parameters()) {
                if (arg->sort()->real_sort()->is_datatype_sort()) {
                    Term* aa[1] = {arg};
                    Term* sa = th.term("_size", aa);
                    sum = th.term(plus_f, sum, sa);
                    out_axioms.push_back(th.term(geq_f, sa, one));
                    if (seen_sized.insert(arg).second && queue.size() < max_terms) {
                        queue.push_back(arg);
                    }
                }
            }
            out_axioms.push_back(th.mk_eq(sx, sum));
            continue;
        }

        const auto& ctors = dsym->dt_constructors();
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            const auto& c = ctors[ci];
            FunctionSymbol* tester = th.instantiate_dt_tester(dsym, c.name, ds);
            Term* is_c = th.term(tester, x);
            Term* sum = one;
            for (size_t si = 0; si < c.selectors.size(); ++si) {
                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                Sort* ss = sel->return_sort()->real_sort();
                if (ss->is_datatype_sort()) {
                    Term* field = th.term(sel, x);
                    Term* fa[1] = {field};
                    Term* sf = th.term("_size", fa);
                    sum = th.term(plus_f, sum, sf);
                    out_axioms.push_back(th.term(geq_f, sf, one));
                }
            }
            out_axioms.push_back(th.mk_implies(is_c, th.mk_eq(sx, sum)));
        }
    }
}

bool ChcVerifier::verify_solution(const ChcProblem& prob,
                                  const ChcSolution& sol,
                                  std::string& out_error,
                                  const TimeoutHandler* timeout,
                                  const std::string& sat_solver) {
    Theory& th = *prob.th;
    for (const RelSym& r : prob.rels) {
        if (const RelInvariant* inv = sol.find(r.id)) {
            if (inv->body) {
                if (term_has_leaked_aux_symbol(inv->body)) {
                    out_error = "Invariant for relation " + r.name + " contains leaked internal auxiliary symbol";
                    return false;
                }
                std::unordered_set<TermVariable*> allowed(inv->params.begin(), inv->params.end());
                for (TermVariable* fv : inv->body->free_vars()) {
                    if (!allowed.count(fv)) {
                        out_error = "Invariant for relation " + r.name + " contains unbound variable " +
                                    std::string(fv->name());
                        return false;
                    }
                }
            }
        }
    }
    const bool pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals() && !prob.has_datatypes();

    for (const HornClause& c : prob.clauses) {
        if (timeout && timeout->is_termination_requested()) {
            out_error = "Verification timed out / cancelled";
            return false;
        }

        std::vector<Term*> conj;
        conj.reserve(c.body.size() + 2);
        for (const RelApp& b : c.body) {
            Term* bi = sol.substitute_app(th, prob, b);
            if (bi == th.false_term()) {
                conj.clear();
                conj.push_back(th.false_term());
                break;
            }
            if (bi != th.true_term()) conj.push_back(bi);
        }
        if (conj.size() == 1 && conj[0] == th.false_term()) continue;

        if (c.constraint && c.constraint != th.true_term()) {
            conj.push_back(c.constraint);
        }
        if (c.head.has_value()) {
            Term* hi = sol.substitute_app(th, prob, *c.head);
            if (hi == th.true_term()) continue;
            if (hi != th.false_term()) {
                conj.push_back(th.mk_not(hi));
            }
        }

        Term* neg_clause = simplify_chc_term(th, mk_conj(th, conj));
        if (neg_clause == th.false_term()) continue;

        std::vector<Term*> size_axioms;
        Term* one_f[1] = {neg_clause};
        collect_dt_size_axioms(th, one_f, size_axioms);

        ChcWorkerSolver worker(th, pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard,
                               0, timeout, sat_solver);
        worker.assert_formula(neg_clause);
        for (Term* ax : size_axioms) {
            worker.assert_formula(ax);
        }
        LBool r = worker.check_sat();
        if (r != LBool::UNSAT) {
            out_error = "Invariant verification failed on clause #" + std::to_string(c.id) +
                        " (expected unsat, got " + std::string(lbool_to_string(r)) + ")";
            return false;
        }
    }
    return true;
}

bool ChcVerifier::verify_counterexample(const ChcProblem& prob,
                                        const ChcCounterexample& cex,
                                        std::string& out_error,
                                        const TimeoutHandler* timeout,
                                        const std::string& sat_solver,
                                        ChcCounterexample* populate_instances) {
    if (!cex.valid || cex.nodes.empty() || cex.root >= cex.nodes.size()) {
        out_error = "Invalid counterexample: empty or out-of-range root";
        return false;
    }

    // 1. Structural & acyclicity check
    std::vector<uint8_t> color(cex.nodes.size(), 0); // 0=unvisited, 1=visiting, 2=done
    std::function<bool(uint32_t)> check_dag = [&](uint32_t nid) -> bool {
        if (nid >= cex.nodes.size()) {
            out_error = "Counterexample child node ID out of range";
            return false;
        }
        if (color[nid] == 1) {
            out_error = "Counterexample derivation contains a cycle";
            return false;
        }
        if (color[nid] == 2) return true;
        color[nid] = 1;
        const CexNode& n = cex.nodes[nid];
        if (n.clause_id >= prob.clauses.size()) {
            out_error = "Counterexample node references invalid clause ID " + std::to_string(n.clause_id);
            return false;
        }
        const HornClause& c = prob.clauses[n.clause_id];
        if (n.children.size() != c.body.size()) {
            out_error = "Counterexample node children count mismatch with clause body";
            return false;
        }
        for (size_t k = 0; k < c.body.size(); ++k) {
            uint32_t cid = n.children[k];
            if (cid >= cex.nodes.size()) {
                out_error = "Counterexample child ID out of range";
                return false;
            }
            const HornClause& cc = prob.clauses[cex.nodes[cid].clause_id];
            if (!cc.head.has_value() || cc.head->rel_id != c.body[k].rel_id) {
                out_error = "Counterexample child head relation does not match parent body relation";
                return false;
            }
            if (!check_dag(cid)) return false;
        }
        color[nid] = 2;
        return true;
    };

    if (!check_dag(cex.root)) return false;
    if (!prob.clauses[cex.nodes[cex.root].clause_id].is_query()) {
        out_error = "Counterexample root is not a query clause";
        return false;
    }

    // 2. Semantic validation: unfold derivation tree with fresh variables per visit and check SAT.
    Theory& th = *prob.th;
    std::vector<Term*> tree_constraints;
    size_t visit_count = 0;
    const size_t kMaxTreeNodes = 4096;
    // Track one representative head-arg term vector per DAG node ID so we can populate ground instances.
    std::unordered_map<uint32_t, std::pair<uint32_t, std::vector<Term*>>> node_head_terms;

    std::function<bool(uint32_t, std::vector<Term*>&)> unfold =
        [&](uint32_t nid, std::vector<Term*>& out_head_args) -> bool {
        if (++visit_count > kMaxTreeNodes) {
            out_error = "Counterexample unfolding exceeded node limit";
            return false;
        }
        const CexNode& n = cex.nodes[nid];
        const HornClause& c = prob.clauses[n.clause_id];
        std::unordered_map<TermVariable*, Term*> rename;
        for (TermVariable* v : c.vars) {
            rename[v] = th.create_fresh_term_variable("cx", v->sort());
        }
        if (c.constraint && c.constraint != th.true_term()) {
            tree_constraints.push_back(substitute_term(th, c.constraint, rename));
        }
        for (size_t k = 0; k < c.body.size(); ++k) {
            std::vector<Term*> child_head;
            if (!unfold(n.children[k], child_head)) return false;
            if (child_head.size() != c.body[k].args.size()) {
                out_error = "Counterexample arity mismatch on edge";
                return false;
            }
            for (size_t j = 0; j < child_head.size(); ++j) {
                Term* b_arg = substitute_term(th, c.body[k].args[j], rename);
                tree_constraints.push_back(th.mk_eq(b_arg, child_head[j]));
            }
        }
        out_head_args.clear();
        if (c.head.has_value()) {
            out_head_args.reserve(c.head->args.size());
            for (Term* ha : c.head->args) {
                out_head_args.push_back(substitute_term(th, ha, rename));
            }
            if (populate_instances && !node_head_terms.count(nid)) {
                node_head_terms.emplace(nid, std::make_pair(c.head->rel_id, out_head_args));
            }
        }
        return true;
    };

    std::vector<Term*> root_head;
    if (!unfold(cex.root, root_head)) return false;

    std::vector<Term*> size_axioms;
    collect_dt_size_axioms(th, tree_constraints, size_axioms);

    const bool pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals() && !prob.has_datatypes();
    ChcWorkerSolver worker(th, pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard,
                           0, timeout, sat_solver);
    for (Term* f : tree_constraints) worker.assert_formula(f);
    for (Term* ax : size_axioms) worker.assert_formula(ax);

    LBool r = worker.check_sat();
    if (r != LBool::SAT) {
        out_error = "Counterexample semantic check failed (expected sat, got " +
                    std::string(lbool_to_string(r)) + ")";
        return false;
    }

    if (populate_instances) {
        for (CexNode& pn : populate_instances->nodes) {
            pn.head_instance.reset();
        }
        for (const auto& [nid, r_args] : node_head_terms) {
            if (nid >= populate_instances->nodes.size()) continue;
            const uint32_t rid = r_args.first;
            if (rid >= prob.rels.size()) continue;
            const auto& expected_sorts = prob.rels[rid].arg_sorts;
            if (r_args.second.size() != expected_sorts.size()) continue;
            std::vector<Term*> ground_args;
            ground_args.reserve(r_args.second.size());
            bool all_ok = true;
            for (size_t j = 0; j < r_args.second.size(); ++j) {
                Term* ev = worker.eval(r_args.second[j]);
                if (!ev || !ev->free_vars().empty() ||
                    !ev->sort()->real_sort()->equals_sort(expected_sorts[j]->real_sort())) {
                    all_ok = false;
                    break;
                }
                ground_args.push_back(ev);
            }
            if (all_ok) {
                populate_instances->nodes[nid].head_instance = RelApp{rid, std::move(ground_args)};
            }
        }
    }
    return true;
}

} // namespace helix::chc
