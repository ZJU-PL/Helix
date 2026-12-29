#include "fmb/fmb_analysis.hpp"

#include "sat/cadical_solver.hpp"

#include <algorithm>
#include <numeric>
#include <unordered_map>
#include <unordered_set>

namespace helix::fmb {

namespace {

int analysis_cadical_timeout_cb(void* state) {
    auto* th = static_cast<TimeoutHandler*>(state);
    return (th && th->is_termination_requested()) ? 1 : 0;
}

struct TimeoutPoll {
    TimeoutHandler* timeout = nullptr;
    uint64_t ticks = 0;
    bool aborted = false;

    bool now() noexcept {
        if (aborted) return true;
        if (timeout && timeout->is_termination_requested()) {
            aborted = true;
            return true;
        }
        return false;
    }

    bool periodic() noexcept {
        if (aborted) return true;
        if (!timeout) return false;
        if ((++ticks & 255u) != 0u) return false;
        if (timeout->is_termination_requested()) {
            aborted = true;
            return true;
        }
        return false;
    }
};

struct UnionFind {
    std::vector<uint32_t> parent;
    explicit UnionFind(uint32_t n) : parent(n) {
        std::iota(parent.begin(), parent.end(), 0u);
    }
    uint32_t find(uint32_t x) {
        while (parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }
    void unite(uint32_t a, uint32_t b) {
        a = find(a);
        b = find(b);
        if (a != b) parent[b] = a;
    }
};

// Claessen SAT-based monotonicity check for a single inferred subsort `sub`.
// Prefers pure copy-extension (`0`) for all predicates whenever satisfiable, and respects
// any extension policy already committed by sibling subsorts of the same original SMT sort
// so multi-subsort model reconstruction never hits `+1` vs `-1` extension conflicts.
bool check_subsort_monotonic(const FmbProblem& prob,
                             const FmbSignature& sig,
                             SortId sub,
                             const std::vector<int8_t>& committed_policy,
                             std::vector<int8_t>& out_pred_policy,
                             TimeoutPoll& poll) {
    if (poll.now()) return false;
    const uint32_t num_preds = static_cast<uint32_t>(prob.preds.size());
    out_pred_policy.assign(num_preds, 0);

    // Fixed-cardinality sorts (Bool proxy, Enum DT, BitVec) are NEVER monotonic.
    const SortId orig_s = sig.sub_to_orig[sub];
    if (prob.sorts[orig_s].fixed_card > 0 || prob.sorts[orig_s].is_bool_proxy) {
        return false;
    }

    bool seen_sub = false;
    for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (poll.periodic()) return false;
        for (SortId vs : sig.clause_var_subs[ci]) {
            if (vs == sub) { seen_sub = true; break; }
        }
        if (seen_sub) break;
    }
    if (!seen_sub) return true;

    CadicalSolver sat;
    if (poll.timeout) {
        sat.set_terminate(poll.timeout, analysis_cadical_timeout_cb);
    }
    std::vector<int32_t> pF(num_preds, 0);
    std::vector<int32_t> pT(num_preds, 0);
    for (uint32_t p = 0; p < num_preds; ++p) {
        if (poll.periodic()) return false;
        pF[p] = sat.new_var();
        pT[p] = sat.new_var();
        sat.add(-pF[p]);
        sat.add(-pT[p]);
        sat.add(0);
        // Never pick a predicate extension policy that contradicts a sibling subsort of the same original sort.
        if (p < committed_policy.size()) {
            if (committed_policy[p] > 0) {
                sat.add(-pF[p]);
                sat.add(0);
            } else if (committed_policy[p] < 0) {
                sat.add(-pT[p]);
                sat.add(0);
            }
        }
    }

    auto add_clause_lits = [&](const std::vector<int32_t>& lits) {
        for (int32_t l : lits) sat.add(l);
        sat.add(0);
    };

    // Sound Claessen guards for variable `var` of sort `sub`:
    //   - `f(args) != var` with `var ∉ args` (since `f`'s range never includes the newly added element ★)
    //   - `P(..., var, ...)` under true-extension `pT[P]`, or `¬P(..., var, ...)` under false-extension `pF[P]`.
    //   NOTE: variable-variable disequality `var != z` is NOT a valid guard because `z` can also be ★!
    auto collect_guards = [&](const FmbFlatClause& cl,
                              VarId var,
                              size_t skip_lit_idx,
                              std::vector<int32_t>& out_sat_lits) -> bool {
        for (size_t li = 0; li < cl.lits.size(); ++li) {
            if (li == skip_lit_idx) continue;
            const FmbFlatLit& l = cl.lits[li];
            if (l.kind == FmbFlatLit::Kind::EqFun && !l.positive) {
                if (l.lhs == var) {
                    bool in_args = false;
                    for (VarId a : l.args) {
                        if (a == var) { in_args = true; break; }
                    }
                    if (!in_args) return true;
                }
            } else if (l.kind == FmbFlatLit::Kind::Pred) {
                bool occurs = false;
                for (size_t ai = 0; ai < l.args.size(); ++ai) {
                    if (l.args[ai] == var && sig.pred_arg_subs[l.sym][ai] == sub) {
                        occurs = true;
                        break;
                    }
                }
                if (occurs) {
                    out_sat_lits.push_back(l.positive ? pT[l.sym] : pF[l.sym]);
                }
            }
        }
        return false;
    };

    for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (poll.periodic()) return false;
        const FmbFlatClause& cl = prob.clauses[ci];
        for (size_t li = 0; li < cl.lits.size(); ++li) {
            const FmbFlatLit& l = cl.lits[li];
            if (l.kind == FmbFlatLit::Kind::EqVar) {
                if (!l.positive || l.lhs == l.rhs) continue;
                if (sig.clause_var_subs[ci][l.lhs] != sub) continue;
                // Sound Claessen rule: for positive `x = y`, BOTH `x` and `y` must be independently guarded!
                {
                    std::vector<int32_t> disj_l;
                    if (!collect_guards(cl, l.lhs, li, disj_l)) {
                        if (disj_l.empty()) return false;
                        add_clause_lits(disj_l);
                    }
                }
                {
                    std::vector<int32_t> disj_r;
                    if (!collect_guards(cl, l.rhs, li, disj_r)) {
                        if (disj_r.empty()) return false;
                        add_clause_lits(disj_r);
                    }
                }
            } else if (l.kind == FmbFlatLit::Kind::EqFun) {
                if (!l.positive) continue;
                if (sig.fun_ret_sub[l.sym] != sub) continue;
                std::vector<int32_t> disj;
                if (collect_guards(cl, l.lhs, li, disj)) continue;
                if (disj.empty()) return false;
                add_clause_lits(disj);
            } else if (l.kind == FmbFlatLit::Kind::Pred) {
                for (size_t ai = 0; ai < l.args.size(); ++ai) {
                    if (sig.pred_arg_subs[l.sym][ai] != sub) continue;
                    std::vector<int32_t> disj;
                    disj.push_back(l.positive ? -pF[l.sym] : -pT[l.sym]);
                    if (collect_guards(cl, l.args[ai], li, disj)) continue;
                    add_clause_lits(disj);
                }
            }
        }
    }

    if (poll.now()) return false;
    // First try pure copy-extension (all pF=false, pT=false) to minimize extension conflicts!
    for (uint32_t p = 0; p < num_preds; ++p) {
        sat.assume(-pF[p]);
        sat.assume(-pT[p]);
    }
    if (sat.solve() == 10) {
        // Pure copy-extension works!
        return true;
    }
    if (poll.now()) return false;

    if (sat.solve() != 10) {
        return false;
    }
    if (poll.now()) return false;

    for (uint32_t p = 0; p < num_preds; ++p) {
        if (sat.value(pT[p]) > 0) out_pred_policy[p] = +1;
        else if (sat.value(pF[p]) > 0) out_pred_policy[p] = -1;
        else out_pred_policy[p] = 0;
    }
    return true;
}

// Greedy clique lower bound per subsort + reorder `sub_constants[sub]` with maximal clique FIRST!
void compute_clique_lower_bounds(const FmbProblem& prob, FmbSignature& sig, TimeoutPoll& poll) {
    if (poll.now()) return;
    sig.sub_clique_size.assign(sig.num_subsorts, 0u);

    std::unordered_map<FunId, std::unordered_set<FunId>> adj;
    for (const auto& [a, b] : prob.const_diseqs) {
        if (poll.periodic()) return;
        if (a < prob.funs.size() && b < prob.funs.size() &&
            !prob.funs[a].is_eliminated && !prob.funs[b].is_eliminated &&
            prob.funs[a].pinned_val < 0 && prob.funs[b].pinned_val < 0 &&
            sig.fun_ret_sub[a] == sig.fun_ret_sub[b]) {
            adj[a].insert(b);
            adj[b].insert(a);
        }
    }
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        if (poll.periodic()) return;
        if (prob.sorts[sig.sub_to_orig[sub]].fixed_card > 0) continue;
        auto& consts = sig.sub_constants[sub];
        if (consts.empty()) continue;
        if (consts.size() == 1) {
            sig.sub_clique_size[sub] = 1;
            continue;
        }
        std::vector<FunId> ordered = consts;
        std::sort(ordered.begin(), ordered.end(), [&](FunId a, FunId b) {
            auto ita = adj.find(a);
            auto itb = adj.find(b);
            size_t da = (ita == adj.end()) ? 0 : ita->second.size();
            size_t db = (itb == adj.end()) ? 0 : itb->second.size();
            if (da != db) return da > db;
            if (prob.funs[a].is_skolem != prob.funs[b].is_skolem) {
                return !prob.funs[a].is_skolem && prob.funs[b].is_skolem;
            }
            return a < b;
        });
        std::vector<FunId> best_clique{ordered[0]};
        const size_t max_seeds = std::min<size_t>(ordered.size(), 24);
        for (size_t si = 0; si < max_seeds; ++si) {
            if (poll.periodic()) return;
            FunId seed = ordered[si];
            if (adj.find(seed) == adj.end()) break;
            std::vector<FunId> clique{seed};
            for (FunId cand : ordered) {
                if (poll.periodic()) return;
                if (cand == seed) continue;
                bool ok = true;
                for (FunId m : clique) {
                    auto it = adj.find(m);
                    if (it == adj.end() || !it->second.count(cand)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) clique.push_back(cand);
            }
            if (clique.size() > best_clique.size()) {
                best_clique = std::move(clique);
            }
        }
        sig.min_size[sub] = std::max(sig.min_size[sub], static_cast<uint32_t>(best_clique.size()));
        sig.sub_clique_size[sub] = static_cast<uint32_t>(best_clique.size());

        // Reorder `consts` with clique members FIRST (so they get pinned to 0..k-1 as unit clauses!)
        // followed by remaining constants sorted by disequality degree descending.
        std::unordered_set<FunId> in_clique(best_clique.begin(), best_clique.end());
        std::vector<FunId> reordered = std::move(best_clique);
        reordered.reserve(consts.size());
        for (FunId c : ordered) {
            if (!in_clique.count(c)) reordered.push_back(c);
        }
        consts = std::move(reordered);
    }
}

} // namespace

FmbSignature analyze_fmb_signature(const FmbProblem& prob,
                                   const FmbConfig& cfg,
                                   FmbStats& stats,
                                   TimeoutHandler* timeout) {
    TimeoutPoll poll{timeout, 0, false};
    auto abort_sig = []() {
        FmbSignature empty;
        empty.timed_out = true;
        return empty;
    };
    if (poll.now()) return abort_sig();

    FmbSignature sig;
    const uint32_t num_orig = static_cast<uint32_t>(prob.sorts.size());
    stats.orig_sorts = num_orig;
    stats.eliminated_funs = 0u;
    for (const auto& f : prob.funs) {
        if (f.is_eliminated) ++stats.eliminated_funs;
    }

    if (!cfg.enable_sort_inference) {
        sig.num_subsorts = num_orig;
        sig.sub_to_orig.resize(num_orig);
        std::iota(sig.sub_to_orig.begin(), sig.sub_to_orig.end(), 0u);
        sig.fun_arg_subs.resize(prob.funs.size());
        sig.fun_ret_sub.resize(prob.funs.size());
        for (size_t fi = 0; fi < prob.funs.size(); ++fi) {
            if (poll.periodic()) return abort_sig();
            sig.fun_arg_subs[fi] = prob.funs[fi].arg_sorts;
            sig.fun_ret_sub[fi] = prob.funs[fi].ret_sort;
        }
        sig.pred_arg_subs.resize(prob.preds.size());
        for (size_t pi = 0; pi < prob.preds.size(); ++pi) {
            if (poll.periodic()) return abort_sig();
            sig.pred_arg_subs[pi] = prob.preds[pi].arg_sorts;
        }
        sig.clause_var_subs.resize(prob.clauses.size());
        for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
            if (poll.periodic()) return abort_sig();
            sig.clause_var_subs[ci] = prob.clauses[ci].var_sorts;
        }
    } else {
        std::vector<SortId> node_orig;
        auto alloc_node = [&](SortId orig_s) -> uint32_t {
            uint32_t id = static_cast<uint32_t>(node_orig.size());
            node_orig.push_back(orig_s);
            return id;
        };

        std::vector<std::vector<uint32_t>> fun_arg_nodes(prob.funs.size());
        std::vector<uint32_t> fun_ret_nodes(prob.funs.size(), UINT32_MAX);
        for (size_t fi = 0; fi < prob.funs.size(); ++fi) {
            if (poll.periodic()) return abort_sig();
            if (prob.funs[fi].is_eliminated) continue;
            fun_ret_nodes[fi] = alloc_node(prob.funs[fi].ret_sort);
            for (SortId as : prob.funs[fi].arg_sorts) {
                fun_arg_nodes[fi].push_back(alloc_node(as));
            }
        }
        std::vector<std::vector<uint32_t>> pred_arg_nodes(prob.preds.size());
        for (size_t pi = 0; pi < prob.preds.size(); ++pi) {
            if (poll.periodic()) return abort_sig();
            for (SortId as : prob.preds[pi].arg_sorts) {
                pred_arg_nodes[pi].push_back(alloc_node(as));
            }
        }
        std::vector<std::vector<uint32_t>> clause_var_nodes(prob.clauses.size());
        for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
            if (poll.periodic()) return abort_sig();
            for (SortId vs : prob.clauses[ci].var_sorts) {
                clause_var_nodes[ci].push_back(alloc_node(vs));
            }
        }

        std::vector<bool> orig_has_node(num_orig, false);
        for (SortId os : node_orig) orig_has_node[os] = true;
        for (SortId os = 0; os < num_orig; ++os) {
            if (!orig_has_node[os]) alloc_node(os);
        }
        if (poll.now()) return abort_sig();

        UnionFind uf(static_cast<uint32_t>(node_orig.size()));

        // Keep fixed-cardinality sorts (Bool proxy, Enum DT, small BitVec) unified into a single subsort!
        std::vector<int32_t> fixed_sort_rep(num_orig, -1);
        for (uint32_t n = 0; n < node_orig.size(); ++n) {
            if (poll.periodic()) return abort_sig();
            SortId os = node_orig[n];
            if (prob.sorts[os].fixed_card > 0 || prob.sorts[os].is_bool_proxy) {
                if (fixed_sort_rep[os] < 0) fixed_sort_rep[os] = static_cast<int32_t>(n);
                else uf.unite(static_cast<uint32_t>(fixed_sort_rep[os]), n);
            }
        }

        for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
            if (poll.periodic()) return abort_sig();
            const FmbFlatClause& cl = prob.clauses[ci];
            const auto& vnodes = clause_var_nodes[ci];
            for (const FmbFlatLit& l : cl.lits) {
                if (l.kind == FmbFlatLit::Kind::EqVar) {
                    uf.unite(vnodes[l.lhs], vnodes[l.rhs]);
                } else if (l.kind == FmbFlatLit::Kind::EqFun) {
                    uf.unite(vnodes[l.lhs], fun_ret_nodes[l.sym]);
                    for (size_t ai = 0; ai < l.args.size(); ++ai) {
                        uf.unite(vnodes[l.args[ai]], fun_arg_nodes[l.sym][ai]);
                    }
                } else if (l.kind == FmbFlatLit::Kind::Pred) {
                    for (size_t ai = 0; ai < l.args.size(); ++ai) {
                        uf.unite(vnodes[l.args[ai]], pred_arg_nodes[l.sym][ai]);
                    }
                }
            }
        }

        std::unordered_map<uint32_t, SortId> root_to_sub;
        std::vector<SortId> first_sub_for_orig(num_orig, kInvalidSort);
        auto get_sub = [&](uint32_t node) -> SortId {
            uint32_t r = uf.find(node);
            auto it = root_to_sub.find(r);
            if (it != root_to_sub.end()) return it->second;
            SortId sid = static_cast<SortId>(sig.sub_to_orig.size());
            root_to_sub[r] = sid;
            sig.sub_to_orig.push_back(node_orig[r]);
            if (first_sub_for_orig[node_orig[r]] == kInvalidSort) {
                first_sub_for_orig[node_orig[r]] = sid;
            }
            return sid;
        };

        for (uint32_t n = 0; n < node_orig.size(); ++n) {
            if (poll.periodic()) return abort_sig();
            (void)get_sub(n);
        }

        sig.fun_arg_subs.resize(prob.funs.size());
        sig.fun_ret_sub.resize(prob.funs.size());
        for (size_t fi = 0; fi < prob.funs.size(); ++fi) {
            if (poll.periodic()) return abort_sig();
            if (prob.funs[fi].is_eliminated) {
                sig.fun_ret_sub[fi] = first_sub_for_orig[prob.funs[fi].ret_sort];
                sig.fun_arg_subs[fi].reserve(prob.funs[fi].arg_sorts.size());
                for (SortId as : prob.funs[fi].arg_sorts) {
                    sig.fun_arg_subs[fi].push_back(first_sub_for_orig[as]);
                }
                continue;
            }
            sig.fun_ret_sub[fi] = get_sub(fun_ret_nodes[fi]);
            sig.fun_arg_subs[fi].reserve(fun_arg_nodes[fi].size());
            for (uint32_t n : fun_arg_nodes[fi]) {
                sig.fun_arg_subs[fi].push_back(get_sub(n));
            }
        }
        sig.pred_arg_subs.resize(prob.preds.size());
        for (size_t pi = 0; pi < prob.preds.size(); ++pi) {
            if (poll.periodic()) return abort_sig();
            sig.pred_arg_subs[pi].reserve(pred_arg_nodes[pi].size());
            for (uint32_t n : pred_arg_nodes[pi]) {
                sig.pred_arg_subs[pi].push_back(get_sub(n));
            }
        }
        sig.clause_var_subs.resize(prob.clauses.size());
        for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
            if (poll.periodic()) return abort_sig();
            sig.clause_var_subs[ci].reserve(clause_var_nodes[ci].size());
            for (uint32_t n : clause_var_nodes[ci]) {
                sig.clause_var_subs[ci].push_back(get_sub(n));
            }
        }
        sig.num_subsorts = static_cast<uint32_t>(sig.sub_to_orig.size());
    }
    if (poll.now()) return abort_sig();

    stats.inferred_sorts = sig.num_subsorts;

    // Group 0-ary constants & find unary / binary endofunctions per uninterpreted subsort.
    sig.sub_constants.resize(sig.num_subsorts);
    sig.sub_unary_endo.assign(sig.num_subsorts, kInvalidFun);
    sig.sub_binary_endo.assign(sig.num_subsorts, kInvalidFun);
    for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
        if (poll.periodic()) return abort_sig();
        const auto& finfo = prob.funs[fi];
        if (finfo.is_eliminated || finfo.is_theory_const || finfo.is_theory_op || finfo.pinned_val >= 0) {
            continue;
        }
        const SortId rsub = sig.fun_ret_sub[fi];
        if (prob.sorts[sig.sub_to_orig[rsub]].fixed_card > 0) continue;
        if (finfo.arg_sorts.empty()) {
            sig.sub_constants[rsub].push_back(fi);
        } else if (finfo.arg_sorts.size() == 1 &&
                   sig.fun_arg_subs[fi][0] == rsub &&
                   sig.sub_unary_endo[rsub] == kInvalidFun) {
            sig.sub_unary_endo[rsub] = fi;
        } else if (finfo.arg_sorts.size() == 2 &&
                   sig.fun_arg_subs[fi][0] == rsub &&
                   sig.fun_arg_subs[fi][1] == rsub &&
                   sig.sub_binary_endo[rsub] == kInvalidFun) {
            sig.sub_binary_endo[rsub] = fi;
        }
    }

    // Track which subsorts actually appear in clauses!
    std::vector<bool> sub_used(sig.num_subsorts, false);
    for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (poll.periodic()) return abort_sig();
        for (SortId vs : sig.clause_var_subs[ci]) sub_used[vs] = true;
    }

    sig.min_size.assign(sig.num_subsorts, 1u);
    sig.max_size.assign(sig.num_subsorts, 0u);
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        const auto& os_info = prob.sorts[sig.sub_to_orig[sub]];
        if (os_info.fixed_card > 0) {
            sig.min_size[sub] = os_info.fixed_card;
            sig.max_size[sub] = os_info.fixed_card;
        } else if (!sub_used[sub]) {
            // Unused uninterpreted subsort always stays size 1 (no wasted search dimension!)
            sig.min_size[sub] = 1u;
            sig.max_size[sub] = 1u;
        }
    }
    compute_clique_lower_bounds(prob, sig, poll);
    if (poll.now()) return abort_sig();

    // Monotonicity analysis per subsort (tracking committed predicate policies per original sort).
    sig.is_monotonic.assign(sig.num_subsorts, false);
    sig.pred_ext_policy.resize(sig.num_subsorts);
    std::vector<std::vector<int8_t>> orig_committed_pol(
        num_orig, std::vector<int8_t>(prob.preds.size(), 0));
    stats.monotonic_sorts = 0;
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        if (poll.now()) return abort_sig();
        if (cfg.enable_monotonicity && sub_used[sub] && sig.max_size[sub] == 0) {
            const SortId os = sig.sub_to_orig[sub];
            sig.is_monotonic[sub] = check_subsort_monotonic(
                prob, sig, sub, orig_committed_pol[os], sig.pred_ext_policy[sub], poll);
            if (poll.now()) return abort_sig();
            if (sig.is_monotonic[sub]) {
                ++stats.monotonic_sorts;
                for (size_t p = 0; p < prob.preds.size(); ++p) {
                    if (sig.pred_ext_policy[sub][p] != 0) {
                        orig_committed_pol[os][p] = sig.pred_ext_policy[sub][p];
                    }
                }
            }
        } else {
            sig.pred_ext_policy[sub].assign(prob.preds.size(), 0);
        }
    }

    // Herbrand Image Cardinality Upper Bounds (100% sound for Skolemized clausal UF):
    //   1. ConstOnlyBound: if a subsort `sub` is returned ONLY by `k` 0-ary constants (and NO
    //      arity>=1 user/Skolem functions), any model restricts to the constants' image of size <= max(1, k)!
    //   2. SingleFunImageBound: if `sub` is returned by ONLY ONE non-constant function `f`
    //      (ignoring 0-ary ground-CSE constants `g = f(c)` which are already in `Im(f)`!)
    //      whose arguments all have max_size == 1 except ONE argument `a_pos`, then any model restricts
    //      to `Im(f)` of size <= `size(a_pos)` -> add `dim_le(dim(sub), dim(a_pos))`!
    std::vector<uint32_t> orig_sub_count(num_orig, 0u);
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        ++orig_sub_count[sig.sub_to_orig[sub]];
    }
    std::vector<uint32_t> ret_const_cnt(sig.num_subsorts, 0u);
    std::vector<uint32_t> ret_non_cse_const_cnt(sig.num_subsorts, 0u);
    std::vector<std::vector<FunId>> ret_nonconst_funs(sig.num_subsorts);
    for (FunId fi = 0; fi < prob.funs.size(); ++fi) {
        if (poll.periodic()) return abort_sig();
        const auto& finfo = prob.funs[fi];
        if (finfo.is_eliminated) continue;
        SortId rsub = sig.fun_ret_sub[fi];
        if (finfo.arg_sorts.empty()) {
            ++ret_const_cnt[rsub];
            if (!finfo.is_ground_cse) ++ret_non_cse_const_cnt[rsub];
        } else {
            ret_nonconst_funs[rsub].push_back(fi);
        }
    }
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        const SortId os = sig.sub_to_orig[sub];
        if (sig.max_size[sub] > 0) continue; // Already fixed (Bool/EnumDT/BV or unused)
        if (!sig.is_monotonic[sub] && orig_sub_count[os] > 1) continue;
        if (ret_nonconst_funs[sub].empty()) {
            uint32_t ub = std::max(1u, ret_const_cnt[sub]);
            if (ub >= sig.min_size[sub]) {
                sig.max_size[sub] = ub;
            }
        }
    }

    // Assign search dimensions:
    //   - Fixed-size subsorts (`min == max`, e.g. unused subsorts, Bool proxy, Enum DT, BitVec) get a fixed dim.
    //   - Monotonic subsorts each get their OWN independent dimension so UNSAT-core guidance
    //     keeps irrelevant monotonic sorts at size 1 instead of inflating 60+ sorts in lockstep!
    //   - Non-monotonic subsorts of the same original SMT sort share one dimension (so they never
    //     require unsafe non-monotonic extension). If an original SMT sort has both a non-monotonic
    //     dimension `d_nm` and a monotonic subsort dimension `d_m`, record `size(d_m) <= size(d_nm)`.
    sig.sub_to_dim.resize(sig.num_subsorts);
    std::vector<int32_t> orig_nonmon_dim(num_orig, -1);
    std::vector<std::vector<uint32_t>> orig_mon_dims(num_orig);
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        const SortId orig_s = sig.sub_to_orig[sub];
        if (sig.max_size[sub] > 0 && sig.min_size[sub] == sig.max_size[sub]) {
            uint32_t dim = static_cast<uint32_t>(sig.dim_min_size.size());
            sig.dim_min_size.push_back(sig.min_size[sub]);
            sig.dim_max_size.push_back(sig.max_size[sub]);
            sig.dim_is_monotonic.push_back(false);
            sig.sub_to_dim[sub] = dim;
        } else if (sig.is_monotonic[sub]) {
            uint32_t dim = static_cast<uint32_t>(sig.dim_min_size.size());
            sig.dim_min_size.push_back(sig.min_size[sub]);
            sig.dim_max_size.push_back(sig.max_size[sub]);
            sig.dim_is_monotonic.push_back(true);
            sig.sub_to_dim[sub] = dim;
            orig_mon_dims[orig_s].push_back(dim);
        } else {
            if (orig_nonmon_dim[orig_s] < 0) {
                uint32_t dim = static_cast<uint32_t>(sig.dim_min_size.size());
                orig_nonmon_dim[orig_s] = static_cast<int32_t>(dim);
                sig.dim_min_size.push_back(sig.min_size[sub]);
                sig.dim_max_size.push_back(sig.max_size[sub]);
                sig.dim_is_monotonic.push_back(false);
            } else {
                uint32_t dim = static_cast<uint32_t>(orig_nonmon_dim[orig_s]);
                sig.dim_min_size[dim] = std::max(sig.dim_min_size[dim], sig.min_size[sub]);
            }
            sig.sub_to_dim[sub] = static_cast<uint32_t>(orig_nonmon_dim[orig_s]);
        }
    }
    for (SortId os = 0; os < num_orig; ++os) {
        if (orig_nonmon_dim[os] >= 0) {
            uint32_t d_nm = static_cast<uint32_t>(orig_nonmon_dim[os]);
            for (uint32_t d_m : orig_mon_dims[os]) {
                sig.dim_le_constraints.emplace_back(d_m, d_nm);
            }
        }
    }

    auto add_dim_le = [&](uint32_t d_lo, uint32_t d_hi) {
        if (d_lo == d_hi) return;
        std::pair<uint32_t, uint32_t> con{d_lo, d_hi};
        if (std::find(sig.dim_le_constraints.begin(), sig.dim_le_constraints.end(), con) ==
            sig.dim_le_constraints.end()) {
            sig.dim_le_constraints.push_back(con);
        }
    };

    // FunctionRelationshipInference: Syntactic Injectivity & Surjectivity / Left-Right Inverse.
    for (size_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (poll.periodic()) return abort_sig();
        const FmbFlatClause& cl = prob.clauses[ci];
        if (cl.lits.size() == 3) {
            const FmbFlatLit* eq_v = nullptr;
            const FmbFlatLit* f1 = nullptr;
            const FmbFlatLit* f2 = nullptr;
            for (const FmbFlatLit& l : cl.lits) {
                if (l.kind == FmbFlatLit::Kind::EqVar && l.positive) eq_v = &l;
                else if (l.kind == FmbFlatLit::Kind::EqFun && !l.positive) {
                    if (!f1) f1 = &l;
                    else if (!f2) f2 = &l;
                }
            }
            if (eq_v && f1 && f2 &&
                f1->sym == f2->sym && f1->lhs == f2->lhs &&
                f1->args.size() == f2->args.size() && !f1->args.empty()) {
                const VarId vx = eq_v->lhs;
                const VarId vy = eq_v->rhs;
                if (vx != vy && f1->lhs != vx && f1->lhs != vy) {
                    int diff_pos = -1;
                    bool ok = true;
                    for (size_t ai = 0; ai < f1->args.size(); ++ai) {
                        VarId a1 = f1->args[ai];
                        VarId a2 = f2->args[ai];
                        if (a1 == a2) {
                            if (a1 == vx || a1 == vy) { ok = false; break; }
                        } else if ((a1 == vx && a2 == vy) || (a1 == vy && a2 == vx)) {
                            if (diff_pos >= 0) { ok = false; break; }
                            diff_pos = static_cast<int>(ai);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if (ok && diff_pos >= 0) {
                        SortId arg_sub = sig.fun_arg_subs[f1->sym][static_cast<size_t>(diff_pos)];
                        SortId ret_sub = sig.fun_ret_sub[f1->sym];
                        add_dim_le(sig.sub_to_dim[arg_sub], sig.sub_to_dim[ret_sub]);
                    }
                }
            }
        }

        // Surjectivity / Left-Right Inverse pattern (`g(args) = x` with acyclic unique negative `EqFun` defs)
        if (cl.lits.size() >= 1 && cl.lits.size() <= 8) {
            const FmbFlatLit* pos_g = nullptr;
            bool pattern_ok = true;
            const size_t nv = cl.var_sorts.size();
            std::vector<const FmbFlatLit*> def_of(nv, nullptr);
            for (const FmbFlatLit& l : cl.lits) {
                if (l.kind == FmbFlatLit::Kind::EqFun && l.positive) {
                    if (pos_g) { pattern_ok = false; break; }
                    pos_g = &l;
                } else if (l.kind == FmbFlatLit::Kind::EqFun && !l.positive) {
                    if (l.lhs >= nv || def_of[l.lhs] != nullptr) { pattern_ok = false; break; }
                    def_of[l.lhs] = &l;
                } else {
                    pattern_ok = false;
                    break;
                }
            }
            if (pattern_ok && pos_g && !pos_g->args.empty()) {
                const VarId x = pos_g->lhs;
                if (x < nv && def_of[x] == nullptr) {
                    std::vector<uint8_t> state(nv, 0);
                    std::vector<uint8_t> dep_x(nv, 0);
                    dep_x[x] = 1;
                    bool acyclic = true;
                    auto dfs_dep = [&](auto& self, VarId v) -> bool {
                        if (state[v] == 2) return true;
                        if (state[v] == 1) return false;
                        state[v] = 1;
                        if (const FmbFlatLit* d = def_of[v]) {
                            for (VarId a : d->args) {
                                if (a >= nv || !self(self, a)) return false;
                                if (dep_x[a]) dep_x[v] = 1;
                            }
                        }
                        state[v] = 2;
                        return true;
                    };
                    for (VarId v = 0; v < nv; ++v) {
                        if (!dfs_dep(dfs_dep, v)) { acyclic = false; break; }
                    }
                    if (acyclic) {
                        int x_arg_pos = -1;
                        int x_arg_cnt = 0;
                        for (size_t ai = 0; ai < pos_g->args.size(); ++ai) {
                            if (dep_x[pos_g->args[ai]]) {
                                x_arg_pos = static_cast<int>(ai);
                                ++x_arg_cnt;
                            }
                        }
                        if (x_arg_cnt == 1 && x_arg_pos >= 0) {
                            VarId v_pos = pos_g->args[static_cast<size_t>(x_arg_pos)];
                            SortId x_sub = sig.clause_var_subs[ci][x];
                            SortId vp_sub = sig.clause_var_subs[ci][v_pos];
                            add_dim_le(sig.sub_to_dim[x_sub], sig.sub_to_dim[vp_sub]);
                        }
                    }
                }
            }
        }
    }

    // SingleFunImageBound: if subsort `sub` is returned ONLY by a single non-constant function `f`
    // (0 non-CSE constants, 0 other non-const functions) and all args of `f` except ONE (`a_pos`)
    // have fixed size 1, then `size(dim(sub)) <= size(dim(a_pos))`!
    for (SortId sub = 0; sub < sig.num_subsorts; ++sub) {
        if (poll.periodic()) return abort_sig();
        const SortId os = sig.sub_to_orig[sub];
        if (sig.max_size[sub] > 0 && sig.min_size[sub] == sig.max_size[sub]) continue;
        if (!sig.is_monotonic[sub] && orig_sub_count[os] > 1) continue;
        if (ret_non_cse_const_cnt[sub] != 0 || ret_nonconst_funs[sub].size() != 1) continue;
        FunId fi = ret_nonconst_funs[sub][0];
        const auto& asubs = sig.fun_arg_subs[fi];
        int free_arg_idx = -1;
        bool ok = true;
        for (size_t ai = 0; ai < asubs.size(); ++ai) {
            uint32_t adim = sig.sub_to_dim[asubs[ai]];
            const bool is_fixed_1 = (sig.dim_min_size[adim] == 1 && sig.dim_max_size[adim] == 1);
            if (!is_fixed_1) {
                if (free_arg_idx >= 0) { ok = false; break; }
                free_arg_idx = static_cast<int>(ai);
            }
        }
        if (ok) {
            if (free_arg_idx < 0) {
                uint32_t sdim = sig.sub_to_dim[sub];
                if (sig.dim_min_size[sdim] <= 1) {
                    sig.dim_max_size[sdim] = 1;
                }
            } else {
                uint32_t sdim = sig.sub_to_dim[sub];
                uint32_t pdim = sig.sub_to_dim[asubs[static_cast<size_t>(free_arg_idx)]];
                add_dim_le(sdim, pdim);
            }
        }
    }

    // Propagate lower & upper bounds across `dim_le_constraints` until fixpoint.
    bool lb_changed = true;
    uint32_t lb_rounds = 0;
    while (lb_changed && lb_rounds <= sig.dim_min_size.size()) {
        if (poll.now()) return abort_sig();
        lb_changed = false;
        ++lb_rounds;
        for (const auto& [d_lo, d_hi] : sig.dim_le_constraints) {
            if (poll.periodic()) return abort_sig();
            if (sig.dim_min_size[d_lo] > sig.dim_min_size[d_hi]) {
                sig.dim_min_size[d_hi] = sig.dim_min_size[d_lo];
                lb_changed = true;
            }
            if (sig.dim_max_size[d_hi] > 0 &&
                (sig.dim_max_size[d_lo] == 0 || sig.dim_max_size[d_lo] > sig.dim_max_size[d_hi])) {
                sig.dim_max_size[d_lo] = sig.dim_max_size[d_hi];
                lb_changed = true;
            }
        }
    }
    if (poll.now()) return abort_sig();
    sig.num_dims = static_cast<uint32_t>(sig.dim_min_size.size());
    return sig;
}

} // namespace helix::fmb
