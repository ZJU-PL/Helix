#include "opt_join_wcoj.hpp"
#include "cpp_expr_scan.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace lattix::compiler {

namespace {

std::vector<std::string> mir_item_bound_vars(const MirBodyItem& bi) {
    std::vector<std::string> out;
    if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
        for (const auto& arg : bc->args) {
            if (auto id = expr_as_simple_ident(arg)) {
                out.push_back(*id);
            }
        }
        for (const auto& cc : bc->cond_clauses) {
            auto pv = pattern_bound_vars(cc.pat);
            out.insert(out.end(), pv.begin(), pv.end());
        }
    } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
        out = pattern_bound_vars(gen->pat);
    } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
        out = pattern_bound_vars(cond->pat);
    } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
        out = pattern_bound_vars(agg->pat);
    }
    return out;
}

bool clause_is_schedulable(
    const MirBodyClause& bc,
    const std::unordered_set<std::string>& grounded) {
    // Variables that this clause itself would newly bind (simple ident args)
    std::unordered_set<std::string> after = grounded;
    for (const auto& arg : bc.args) {
        if (auto id = expr_as_simple_ident(arg)) {
            after.insert(*id);
        } else {
            // Non-simple expression arg: all its free variables must already be grounded!
            for (const auto& fv : extract_free_vars(arg)) {
                if (!grounded.contains(fv)) {
                    return false;
                }
            }
        }
    }
    // Check inline cond_clauses on this BodyClause
    for (const auto& cc : bc.cond_clauses) {
        for (const auto& fv : extract_free_vars(cc.expr)) {
            if (!after.contains(fv)) {
                return false;
            }
        }
        for (const auto& bv : pattern_bound_vars(cc.pat)) {
            after.insert(bv);
        }
    }
    return true;
}

bool is_implicit_closure_byods(const RelationInfo& rinfo) {
    if (rinfo.is_lattice || !rinfo.ds.has_value()) {
        return false;
    }
    const std::string& p = rinfo.ds->provider;
    return p != "lattix::byods::default_ds" && p != "lattix::byods::btree_rel";
}

struct ClauseCostEstimate {
    int base = 40;
    int fanout = 0;
    int filter_drop = 0;
    std::size_t eff_bound_cols = 0;
    std::size_t first_bound_col = 0;
    int const_cols = 0;
    bool is_full_check = false;
    bool is_dynamic = false;
    bool is_closure = false;
};

ClauseCostEstimate estimate_clause_cost(
    const MirBodyClause& bc,
    const std::unordered_set<std::string>& grounded,
    const MirScc& scc,
    const MirProgram& mir,
    const std::unordered_set<std::string>& prior_recursive_rels) {
    const auto& rinfo = mir.relations.at(bc.rel);
    const std::size_t arity = bc.args.size();
    const bool is_dynamic = scc.dynamic_relations.contains(bc.rel);
    const bool is_prior_recursive = !is_dynamic && prior_recursive_rels.contains(bc.rel);
    const bool is_closure = is_implicit_closure_byods(rinfo);
    const bool is_lattice = rinfo.is_lattice;
    const std::size_t eff_arity = (is_lattice && arity > 1) ? (arity - 1) : arity;

    std::size_t bound_cols = 0;
    std::size_t eff_bound_cols = 0;
    std::size_t first_bound_col = arity;
    int const_cols = 0;

    for (std::size_t c = 0; c < arity; ++c) {
        const auto& arg = bc.args[c];
        bool is_bound = false;
        if (auto id = expr_as_simple_ident(arg)) {
            if (grounded.contains(*id)) {
                is_bound = true;
            }
        } else {
            is_bound = true;
            ++const_cols;
        }
        if (is_bound) {
            if (first_bound_col == arity) first_bound_col = c;
            ++bound_cols;
            if (c < eff_arity) ++eff_bound_cols;
        }
    }

    // Consistent log10*10 cardinality estimates across EDB, prior-SCC recursive closures,
    // incremental Delta, Total IDB, and implicit quadratic closures (eqrel/trrel).
    int base = 42;
    if (is_closure) {
        base = 85;
    } else if (is_prior_recursive) {
        if (arity <= 1) base = 30;
        else if (arity == 2) base = 50;
        else if (arity == 3) base = 54;
        else base = 58;
    } else if (!is_dynamic) {
        if (arity <= 1) base = 20;
        else if (arity == 2) base = 42;
        else if (arity == 3) base = 44;
        else if (arity == 4) base = 46;
        else base = 52;
    } else if (bc.version == MirRelVersion::Delta) {
        if (eff_arity <= 2) base = 34;
        else if (eff_arity == 3) base = 48;
        else if (eff_arity == 4) base = 48;
        else base = 54;
    } else {
        if (eff_arity <= 1) base = 42;
        else if (eff_arity == 2) base = 52;
        else if (eff_arity == 3) base = 58;
        else if (eff_arity == 4) base = 62;
        else base = 66;
    }

    ClauseCostEstimate est;
    est.base = base;
    est.eff_bound_cols = eff_bound_cols;
    est.first_bound_col = first_bound_col;
    est.const_cols = const_cols;
    est.is_dynamic = is_dynamic;
    est.is_closure = is_closure;
    est.filter_drop = static_cast<int>(bc.cond_clauses.size()) * 3;

    if (arity > 0 && bound_cols == arity) {
        est.is_full_check = true;
        est.fanout = 0;
        const int full_drop = (is_dynamic && bc.version == MirRelVersion::Delta)
                                  ? 18
                                  : ((arity == 1) ? 3 : 12);
        est.filter_drop += full_drop + const_cols * 4;
        return est;
    }

    if (bound_cols == 0) {
        est.fanout = base;
        return est;
    }

    if (is_closure) {
        est.fanout = std::max(5, 42 - const_cols * 6);
        return est;
    }

    // Unbound-column-aware fanout model:
    //   - Distinguishes functional/primary-key lookups on static EDBs from prior-SCC recursive
    //     closures (e.g. subtype transitive closure) and wide partial probes on dynamic Total/Delta
    //     IDBs (especially 2-bound/3-unbound probes like field_pts<0,1> vs selective static EDBs).
    const std::size_t unbound = (eff_arity > eff_bound_cols) ? (eff_arity - eff_bound_cols) : 0;
    const bool primary_key_only = (eff_bound_cols == 1 && first_bound_col == 0);
    int fanout = 0;

    if (is_prior_recursive) {
        if (eff_bound_cols == 1) {
            if (unbound <= 1) fanout = primary_key_only ? 14 : 18;
            else if (unbound == 2) fanout = 24;
            else fanout = 30;
        } else if (eff_bound_cols == 2) {
            if (unbound <= 1) fanout = 8;
            else if (unbound == 2) fanout = 12;
            else fanout = 20;
        } else {
            fanout = 6;
        }
    } else if (!is_dynamic) {
        if (unbound <= 1) {
            if (eff_arity == 2) {
                fanout = primary_key_only ? 4 : 10;
            } else {
                fanout = 2;
            }
        } else if (unbound == 2) {
            if (eff_bound_cols == 1) {
                fanout = primary_key_only ? 14 : 18;
            } else {
                fanout = 4;
            }
        } else {
            if (eff_bound_cols == 1) {
                if (primary_key_only) fanout = 12;
                else if (first_bound_col + 1 == eff_arity) fanout = 28;
                else fanout = 20;
            } else {
                fanout = 6;
            }
        }
    } else if (bc.version == MirRelVersion::Delta) {
        if (eff_bound_cols == 1) {
            if (unbound <= 1) fanout = primary_key_only ? 10 : 14;
            else if (unbound == 2) fanout = 22;
            else fanout = 32;
        } else if (eff_bound_cols == 2) {
            if (unbound <= 1) fanout = 4;
            else if (unbound == 2) fanout = (first_bound_col == 0) ? 10 : 14;
            else fanout = 18;
        } else {
            fanout = (unbound <= 1) ? 3 : 4;
        }
    } else {
        if (eff_bound_cols == 1) {
            if (unbound <= 1) fanout = primary_key_only ? 18 : 22;
            else if (unbound == 2) fanout = 30;
            else fanout = primary_key_only ? 38 : 42;
        } else if (eff_bound_cols == 2) {
            if (unbound <= 1) fanout = (first_bound_col == 0) ? 10 : 14;
            else if (unbound == 2) fanout = (first_bound_col == 0) ? 16 : 32;
            else fanout = (first_bound_col == 0) ? 26 : 36;
        } else {
            if (unbound <= 1) fanout = (first_bound_col == 0) ? 6 : 12;
            else fanout = (first_bound_col == 0) ? 10 : 16;
        }
    }

    fanout = std::max(0, fanout - const_cols * 2);

    // A lookup constrained ONLY by constant(s) (zero bound join variables) with >= 2 unbound
    // columns scans an entire constant-key bucket (e.g. a boolean flag like `member == 1`),
    // whose cardinality scales with the relation's base size rather than per-key join fanout.
    const std::size_t var_bound_cols =
        (bound_cols > static_cast<std::size_t>(const_cols))
            ? (bound_cols - static_cast<std::size_t>(const_cols))
            : 0;
    if (var_bound_cols == 0 && const_cols > 0 && unbound >= 2) {
        const int bucket_floor = std::max(10, base - const_cols * 10);
        fanout = std::max(fanout, bucket_floor);
    }

    // Penalize partial-key probes on lattice relations (requires secondary index maintenance).
    if (is_lattice && eff_bound_cols > 0 && eff_bound_cols < eff_arity) {
        fanout += 15;
    }

    est.fanout = fanout;
    return est;
}

struct PlanScore {
    int max_step = 1000000000;
    int sum_step = 1000000000;

    bool operator<(const PlanScore& o) const noexcept {
        if (max_step != o.max_step) return max_step < o.max_step;
        return sum_step < o.sum_step;
    }
};

std::vector<std::size_t> plan_clause_segment(
    const std::vector<MirBodyClause>& seg,
    const std::unordered_set<std::string>& initial_grounded,
    const MirScc& scc,
    const MirProgram& mir,
    const std::unordered_set<std::string>& prior_recursive_rels,
    const std::unordered_set<std::string>& head_vars,
    bool can_existential_exit) {
    const std::size_t n = seg.size();
    if (n <= 1) {
        return n == 1 ? std::vector<std::size_t>{0} : std::vector<std::size_t>{};
    }

    bool has_non_closure_delta = false;
    if (scc.is_looping) {
        for (const auto& bc : seg) {
            if (bc.version == MirRelVersion::Delta &&
                scc.dynamic_relations.contains(bc.rel) &&
                !is_implicit_closure_byods(mir.relations.at(bc.rel))) {
                has_non_closure_delta = true;
                break;
            }
        }
    }

    auto bind_clause_vars = [](const MirBodyClause& bc, std::unordered_set<std::string>& g) {
        for (const auto& arg : bc.args) {
            if (auto id = expr_as_simple_ident(arg)) {
                g.insert(*id);
            }
        }
        for (const auto& cc : bc.cond_clauses) {
            for (const auto& v : pattern_bound_vars(cc.pat)) {
                g.insert(v);
            }
        }
    };

    auto all_head_grounded = [&](const std::unordered_set<std::string>& g) -> bool {
        if (!can_existential_exit || head_vars.empty()) return false;
        for (const auto& hv : head_vars) {
            if (!g.contains(hv)) return false;
        }
        return true;
    };

    auto binds_non_head_var = [&](const MirBodyClause& bc, const std::unordered_set<std::string>& g) -> bool {
        if (!can_existential_exit || head_vars.empty()) return false;
        for (const auto& arg : bc.args) {
            if (auto id = expr_as_simple_ident(arg)) {
                if (id->rfind("__wild_", 0) == 0) continue;
                if (!g.contains(*id) && !head_vars.contains(*id)) return true;
            }
        }
        return false;
    };

    // Exact branch-and-bound over all permutations for segments up to 7 clauses.
    if (n <= 7) {
        PlanScore best_score;
        std::vector<std::size_t> best_order;
        std::vector<std::size_t> cur_order;
        cur_order.reserve(n);
        std::vector<bool> used(n, false);

        std::function<void(std::size_t, int, int, int, bool, bool, bool, const std::unordered_set<std::string>&)> dfs =
            [&](std::size_t depth, int cur_rows, int max_step, int sum_step, bool seen_delta,
                bool seen_dynamic, bool has_live_non_head, const std::unordered_set<std::string>& grounded) {
                if (max_step > best_score.max_step ||
                    (max_step == best_score.max_step && sum_step >= best_score.sum_step)) {
                    return;
                }
                if (depth == n) {
                    int final_max = max_step;
                    int final_sum = sum_step;
                    if (can_existential_exit && has_live_non_head) {
                        const int dup_head_cost = cur_rows + 4;
                        final_max = std::max(final_max, dup_head_cost);
                        final_sum += 4;
                    }
                    PlanScore cand{final_max, final_sum};
                    if (cand < best_score) {
                        best_score = cand;
                        best_order = cur_order;
                    }
                    return;
                }

                const bool head_done = all_head_grounded(grounded);
                bool any_sched = false;
                for (std::size_t c = 0; c < n; ++c) {
                    if (used[c]) continue;
                    if (!clause_is_schedulable(seg[c], grounded)) continue;
                    any_sched = true;

                    ClauseCostEstimate est =
                        estimate_clause_cost(seg[c], grounded, scc, mir, prior_recursive_rels);
                    const bool is_delta_clause =
                        (seg[c].version == MirRelVersion::Delta) && est.is_dynamic;
                    int step_cost = 0;
                    int sum_extra = 0;
                    int next_rows = cur_rows;
                    if (head_done) {
                        // Pure existential semi-join suffix: short-circuits on the first witness
                        // (<= 1 output per outer tuple, never multiplies head-table inserts).
                        step_cost = cur_rows;
                        next_rows = cur_rows;
                        sum_extra = est.is_full_check ? 0 : std::max(1, (est.fanout + 1) / 3);
                    } else if (depth == 0) {
                        // In a looping SCC with a non-closure Delta clause, scanning a static/Total
                        // relation first repeats the full outer scan every fixpoint iteration.
                        int rescan_pen =
                            (has_non_closure_delta && !is_delta_clause) ? 7 : 0;
                        step_cost = est.fanout + rescan_pen;
                        next_rows = std::max(0, est.fanout - est.filter_drop);
                    } else if (est.is_full_check) {
                        step_cost = cur_rows;
                        next_rows = std::max(0, cur_rows - est.filter_drop);
                    } else {
                        int eff_fanout = est.fanout;
                        // Avoid speculative 1-column EDB-EDB joins (e.g. actual_arg x formal_arg
                        // on arg-index, or dispatch_table x heap_type x vcall_in on type/sig)
                        // before grounding with a dynamic relation or primary-key lookup.
                        if (has_non_closure_delta && !seen_delta && !est.is_dynamic &&
                            est.eff_bound_cols == 1 && est.const_cols == 0 &&
                            (!seen_dynamic || est.first_bound_col > 0)) {
                            eff_fanout += 22;
                        }
                        // Penalize disconnected Cartesian products scheduled AFTER expanding
                        // non-head existential variables: doing so multiplies duplicate head
                        // writes and prevents existential semi-join early-exit.
                        if (can_existential_exit && has_live_non_head && est.eff_bound_cols == 0) {
                            eff_fanout += 10;
                        }
                        step_cost = cur_rows + eff_fanout;
                        next_rows = std::max(0, step_cost - est.filter_drop);
                    }

                    int next_max = std::max(max_step, step_cost);
                    int next_sum = sum_step + step_cost + sum_extra;
                    const bool next_live_non_head =
                        has_live_non_head || (!head_done && binds_non_head_var(seg[c], grounded));

                    std::unordered_set<std::string> next_grounded = grounded;
                    bind_clause_vars(seg[c], next_grounded);

                    used[c] = true;
                    cur_order.push_back(c);
                    dfs(depth + 1, next_rows, next_max, next_sum,
                        seen_delta || is_delta_clause,
                        seen_dynamic || est.is_dynamic,
                        next_live_non_head,
                        next_grounded);
                    cur_order.pop_back();
                    used[c] = false;
                }

                if (!any_sched) {
                    // Fallback: append remaining clauses in original order to preserve progress.
                    for (std::size_t c = 0; c < n; ++c) {
                        if (used[c]) continue;
                        std::unordered_set<std::string> next_grounded = grounded;
                        bind_clause_vars(seg[c], next_grounded);
                        used[c] = true;
                        cur_order.push_back(c);
                        dfs(depth + 1, cur_rows + 50, std::max(max_step, cur_rows + 50),
                            sum_step + cur_rows + 50, seen_delta, seen_dynamic,
                            has_live_non_head, next_grounded);
                        cur_order.pop_back();
                        used[c] = false;
                        break;
                    }
                }
            };

        dfs(0, 0, 0, 0, false, false, false, initial_grounded);
        if (best_order.size() == n) {
            return best_order;
        }
    }

    // Greedy fallback for large segments (n > 7).
    std::vector<bool> used(n, false);
    std::vector<std::size_t> order;
    order.reserve(n);
    std::unordered_set<std::string> grounded = initial_grounded;
    bool seen_delta = false;
    bool seen_dynamic = false;
    bool has_live_non_head = false;
    for (std::size_t step = 0; step < n; ++step) {
        const bool head_done = all_head_grounded(grounded);
        int best_idx = -1;
        int best_cost = 1000000000;
        for (std::size_t c = 0; c < n; ++c) {
            if (used[c]) continue;
            if (!clause_is_schedulable(seg[c], grounded)) continue;
            ClauseCostEstimate est =
                estimate_clause_cost(seg[c], grounded, scc, mir, prior_recursive_rels);
            const bool is_delta_clause =
                (seg[c].version == MirRelVersion::Delta) && est.is_dynamic;
            int cost = est.is_full_check ? -est.filter_drop : (est.fanout - est.filter_drop);
            if (head_done && !est.is_full_check) {
                cost = std::max(1, (est.fanout + 1) / 3) - est.filter_drop;
            } else if (step == 0 && has_non_closure_delta && !is_delta_clause) {
                cost += 7;
            } else if (step > 0 && has_non_closure_delta && !seen_delta && !est.is_dynamic &&
                       !est.is_full_check && est.eff_bound_cols == 1 && est.const_cols == 0 &&
                       (!seen_dynamic || est.first_bound_col > 0)) {
                cost += 22;
            }
            if (!head_done && can_existential_exit && has_live_non_head &&
                est.eff_bound_cols == 0 && !est.is_full_check) {
                cost += 10;
            }
            if (cost < best_cost) {
                best_cost = cost;
                best_idx = static_cast<int>(c);
            }
        }
        if (best_idx == -1) {
            for (std::size_t c = 0; c < n; ++c) {
                if (!used[c]) {
                    best_idx = static_cast<int>(c);
                    break;
                }
            }
        }
        std::size_t pick = static_cast<std::size_t>(best_idx);
        used[pick] = true;
        if (!head_done && binds_non_head_var(seg[pick], grounded)) {
            has_live_non_head = true;
        }
        if (scc.dynamic_relations.contains(seg[pick].rel)) {
            seen_dynamic = true;
            if (seg[pick].version == MirRelVersion::Delta) {
                seen_delta = true;
            }
        }
        bind_clause_vars(seg[pick], grounded);
        order.push_back(pick);
    }
    return order;
}

void recompute_rule_indices(MirRule& rule, const MirProgram& mir) {
    std::unordered_set<std::string> grounded;
    for (auto& bi : rule.body) {
        if (auto* bc = std::get_if<MirBodyClause>(&bi)) {
            const auto& rinfo = mir.relations.at(bc->rel);
            std::vector<std::size_t> key_cols;
            for (std::size_t c = 0; c < bc->args.size(); ++c) {
                if (auto id = expr_as_simple_ident(bc->args[c])) {
                    if (grounded.contains(*id)) {
                        key_cols.push_back(c);
                    } else {
                        grounded.insert(*id);
                    }
                } else {
                    key_cols.push_back(c);
                }
            }
            for (const auto& cc : bc->cond_clauses) {
                for (const auto& v : pattern_bound_vars(cc.pat)) {
                    grounded.insert(v);
                }
            }
            bc->index = make_logical_index(bc->rel, rinfo.arity(), std::move(key_cols));
        } else {
            for (const auto& v : mir_item_bound_vars(bi)) {
                grounded.insert(v);
            }
        }
    }
}

void refresh_mir_relation_indices(MirProgram& mir) {
    mir.relation_indices.clear();
    for (const auto& name : mir.relation_order) {
        const auto& rinfo = mir.relations.at(name);
        std::vector<std::size_t> full;
        for (std::size_t c = 0; c < rinfo.arity(); ++c) full.push_back(c);
        mir.relation_indices[name].insert(make_logical_index(name, rinfo.arity(), std::move(full)));
        if (rinfo.is_lattice && rinfo.arity() >= 1) {
            std::vector<std::size_t> lat_key;
            for (std::size_t c = 0; c + 1 < rinfo.arity(); ++c) lat_key.push_back(c);
            mir.relation_indices[name].insert(make_logical_index(name, rinfo.arity(), std::move(lat_key)));
        }
    }

    for (auto& scc : mir.sccs) {
        for (auto& [r, s] : scc.body_only_relations) s.clear();
        for (auto& [r, s] : scc.dynamic_relations) {
            s.clear();
            auto it = mir.relation_indices.find(r);
            if (it != mir.relation_indices.end()) {
                s.insert(it->second.begin(), it->second.end());
            }
        }
        for (const auto& rule : scc.rules) {
            for (const auto& bi : rule.body) {
                if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                    mir.relation_indices[bc->rel].insert(bc->index);
                    if (scc.dynamic_relations.contains(bc->rel)) {
                        scc.dynamic_relations[bc->rel].insert(bc->index);
                    } else {
                        scc.body_only_relations[bc->rel].insert(bc->index);
                    }
                } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                    mir.relation_indices[agg->rel].insert(agg->index);
                    if (scc.dynamic_relations.contains(agg->rel)) {
                        scc.dynamic_relations[agg->rel].insert(agg->index);
                    } else {
                        scc.body_only_relations[agg->rel].insert(agg->index);
                    }
                }
            }
        }
    }
}

bool is_wcoj_eligible_clause(const MirBodyClause& bc, const MirProgram& mir) {
    const auto& rinfo = mir.relations.at(bc.rel);
    if (!rinfo.uses_btree() || rinfo.is_lattice || rinfo.arity() < 2) {
        return false;
    }
    // Only pure equi-join atoms with distinct simple variable arguments (no constants/exprs/wildcards)
    std::unordered_set<std::string> seen;
    for (const auto& arg : bc.args) {
        auto id = expr_as_simple_ident(arg);
        if (!id || id->rfind("__wild_", 0) == 0) {
            return false;
        }
        if (!seen.insert(*id).second) {
            return false;
        }
    }
    // Disallow clauses with inline Let/IfLet (pure If filters can be checked in residual)
    for (const auto& cc : bc.cond_clauses) {
        if (cc.kind != CondClause::Kind::If) {
            return false;
        }
    }
    return true;
}

} // namespace

bool is_cyclic_join_hypergraph(const std::vector<std::vector<std::string>>& hyperedges) {
    if (hyperedges.size() < 3) {
        return false;
    }
    std::vector<std::set<std::string>> edges;
    edges.reserve(hyperedges.size());
    for (const auto& he : hyperedges) {
        std::set<std::string> s(he.begin(), he.end());
        if (!s.empty()) {
            edges.push_back(std::move(s));
        }
    }
    if (edges.size() < 3) {
        return false;
    }

    bool changed = true;
    while (changed) {
        changed = false;

        // Rule 1: Remove ear variables (appearing in <= 1 hyperedge).
        std::unordered_map<std::string, int> var_deg;
        for (const auto& e : edges) {
            for (const auto& v : e) {
                ++var_deg[v];
            }
        }
        for (auto& e : edges) {
            for (auto it = e.begin(); it != e.end();) {
                if (var_deg[*it] <= 1) {
                    it = e.erase(it);
                    changed = true;
                } else {
                    ++it;
                }
            }
        }

        // Remove empty hyperedges.
        edges.erase(
            std::remove_if(edges.begin(), edges.end(), [](const auto& e) { return e.empty(); }),
            edges.end());

        // Rule 2: Remove any hyperedge that is a subset of another hyperedge.
        for (std::size_t i = 0; i < edges.size(); ++i) {
            bool subsumed = false;
            for (std::size_t j = 0; j < edges.size(); ++j) {
                if (i == j) continue;
                if (std::includes(edges[j].begin(), edges[j].end(), edges[i].begin(), edges[i].end())) {
                    // Break symmetry if identical: remove larger index
                    if (edges[j].size() > edges[i].size() || j < i) {
                        subsumed = true;
                        break;
                    }
                }
            }
            if (subsumed) {
                edges.erase(edges.begin() + static_cast<std::ptrdiff_t>(i));
                changed = true;
                break;
            }
        }
    }

    return !edges.empty();
}

void reorder_mir_joins(MirProgram& mir) {
    std::unordered_set<std::string> prior_recursive_rels;
    for (auto& scc : mir.sccs) {
        for (auto& rule : scc.rules) {
            std::unordered_set<std::string> head_vars;
            bool rule_single_set_head = false;
            if (rule.heads.size() == 1 && !mir.relations.at(rule.heads[0].rel).is_lattice) {
                rule_single_set_head = true;
                for (const auto& arg : rule.heads[0].args) {
                    for (const auto& fv : extract_free_vars(arg)) {
                        head_vars.insert(fv);
                    }
                }
            }
            std::unordered_set<std::string> grounded;
            std::size_t i = 0;
            while (i < rule.body.size()) {
                if (!std::holds_alternative<MirBodyClause>(rule.body[i])) {
                    for (const auto& v : mir_item_bound_vars(rule.body[i])) {
                        grounded.insert(v);
                    }
                    ++i;
                    continue;
                }

                // Collect maximal contiguous run of MirBodyClause items [i, j)
                std::size_t j = i;
                while (j < rule.body.size() && std::holds_alternative<MirBodyClause>(rule.body[j])) {
                    ++j;
                }

                if (j - i >= 2) {
                    std::vector<MirBodyClause> seg;
                    seg.reserve(j - i);
                    std::unordered_set<std::string> grounded_after_seg = grounded;
                    for (std::size_t k = i; k < j; ++k) {
                        const auto& bc = std::get<MirBodyClause>(rule.body[k]);
                        seg.push_back(bc);
                        for (const auto& v : mir_item_bound_vars(rule.body[k])) {
                            grounded_after_seg.insert(v);
                        }
                    }
                    bool can_existential_exit =
                        rule_single_set_head && !head_vars.empty() && !scc.is_looping;
                    if (can_existential_exit) {
                        for (const auto& hv : head_vars) {
                            if (!grounded_after_seg.contains(hv)) {
                                can_existential_exit = false;
                                break;
                            }
                        }
                    }
                    if (can_existential_exit) {
                        for (std::size_t k = j; k < rule.body.size(); ++k) {
                            if (const auto* agg = std::get_if<HirAggClause>(&rule.body[k])) {
                                if (!agg->is_negation) {
                                    can_existential_exit = false;
                                    break;
                                }
                            }
                        }
                    }
                    std::vector<std::size_t> best_perm = plan_clause_segment(
                        seg, grounded, scc, mir, prior_recursive_rels, head_vars, can_existential_exit);
                    std::vector<MirBodyClause> ordered;
                    ordered.reserve(seg.size());
                    for (std::size_t pick : best_perm) {
                        for (const auto& arg : seg[pick].args) {
                            if (auto id = expr_as_simple_ident(arg)) {
                                grounded.insert(*id);
                            }
                        }
                        for (const auto& cc : seg[pick].cond_clauses) {
                            for (const auto& v : pattern_bound_vars(cc.pat)) {
                                grounded.insert(v);
                            }
                        }
                        ordered.push_back(std::move(seg[pick]));
                    }

                    for (std::size_t k = 0; k < ordered.size(); ++k) {
                        rule.body[i + k] = std::move(ordered[k]);
                    }
                } else {
                    for (const auto& v : mir_item_bound_vars(rule.body[i])) {
                        grounded.insert(v);
                    }
                }
                i = j;
            }
            recompute_rule_indices(rule, mir);
        }
        if (scc.is_looping) {
            for (const auto& [rname, _] : scc.dynamic_relations) {
                prior_recursive_rels.insert(rname);
            }
        }
    }
    refresh_mir_relation_indices(mir);
}

void plan_mir_wcoj(MirProgram& mir) {
    if (!mir.config.wcoj) {
        return;
    }

    for (auto& scc : mir.sccs) {
        for (auto& rule : scc.rules) {
            rule.wcoj_plan.reset();

            // Collect leading WCOJ-eligible pure equi-join atoms (before any generator/agg/let).
            std::vector<std::size_t> candidate_indices;
            std::vector<std::vector<std::string>> hyperedges;
            std::unordered_set<std::string> candidate_set;
            std::vector<std::size_t> residual;

            bool hit_barrier = false;
            for (std::size_t i = 0; i < rule.body.size(); ++i) {
                if (!hit_barrier) {
                    if (const auto* bc = std::get_if<MirBodyClause>(&rule.body[i])) {
                        if (is_wcoj_eligible_clause(*bc, mir)) {
                            candidate_indices.push_back(i);
                            hyperedges.push_back(bc->args);
                            continue;
                        }
                    } else if (const auto* cc = std::get_if<CondClause>(&rule.body[i]);
                               cc && cc->kind == CondClause::Kind::If) {
                        residual.push_back(i);
                        continue;
                    }
                    hit_barrier = true;
                }
                residual.push_back(i);
            }

            if (!is_cyclic_join_hypergraph(hyperedges)) {
                continue;
            }

            // Determine variable degree, first appearance, and C++ column type for every join var.
            std::unordered_map<std::string, int> var_degree;
            std::unordered_map<std::string, int> var_delta_bonus;
            std::unordered_map<std::string, std::size_t> var_first_seen;
            std::unordered_map<std::string, std::string> var_type;
            std::vector<std::string> all_vars;

            for (std::size_t a_idx = 0; a_idx < candidate_indices.size(); ++a_idx) {
                const auto& bc = std::get<MirBodyClause>(rule.body[candidate_indices[a_idx]]);
                const auto& rinfo = mir.relations.at(bc.rel);
                for (std::size_t c = 0; c < bc.args.size(); ++c) {
                    const std::string& v = bc.args[c];
                    if (!var_first_seen.contains(v)) {
                        var_first_seen[v] = all_vars.size();
                        var_type[v] = rinfo.field_types[c];
                        all_vars.push_back(v);
                    }
                    ++var_degree[v];
                    if (bc.version == MirRelVersion::Delta) {
                        ++var_delta_bonus[v];
                    }
                }
            }

            // Order variables: highest degree first, then delta-participating, then first appearance.
            std::vector<std::string> var_order = all_vars;
            std::sort(var_order.begin(), var_order.end(), [&](const std::string& a, const std::string& b) {
                if (var_degree[a] != var_degree[b]) return var_degree[a] > var_degree[b];
                if (var_delta_bonus[a] != var_delta_bonus[b]) return var_delta_bonus[a] > var_delta_bonus[b];
                return var_first_seen[a] < var_first_seen[b];
            });

            std::unordered_map<std::string, std::size_t> var_pos;
            for (std::size_t p = 0; p < var_order.size(); ++p) {
                var_pos[var_order[p]] = p;
            }

            WcojPlan plan;
            plan.residual_body_indices = std::move(residual);
            plan.atoms.reserve(candidate_indices.size());

            for (std::size_t body_idx : candidate_indices) {
                const auto& bc = std::get<MirBodyClause>(rule.body[body_idx]);
                const auto& rinfo = mir.relations.at(bc.rel);

                WcojAtomRef aref;
                aref.body_item_idx = body_idx;
                aref.rel = bc.rel;
                aref.version = bc.version;

                // Sort this atom's columns according to global variable order.
                std::vector<std::pair<std::size_t, std::size_t>> pos_and_col;
                for (std::size_t c = 0; c < bc.args.size(); ++c) {
                    pos_and_col.emplace_back(var_pos[bc.args[c]], c);
                }
                std::sort(pos_and_col.begin(), pos_and_col.end());

                std::vector<bool> used_col(rinfo.arity(), false);
                for (auto [vp, col] : pos_and_col) {
                    (void)vp;
                    aref.var_order_cols.push_back(col);
                    aref.required_col_order.push_back(col);
                    used_col[col] = true;
                }
                for (std::size_t c = 0; c < rinfo.arity(); ++c) {
                    if (!used_col[c]) {
                        aref.required_col_order.push_back(c);
                    }
                }
                plan.atoms.push_back(std::move(aref));
            }

            // Build Leapfrog levels for each variable in `var_order`.
            std::unordered_set<std::string> bound_so_far;
            plan.levels.reserve(var_order.size());

            for (const std::string& v : var_order) {
                WcojLevel level;
                level.var_name = v;
                level.var_type = var_type[v];

                for (std::size_t a_idx = 0; a_idx < plan.atoms.size(); ++a_idx) {
                    const auto& aref = plan.atoms[a_idx];
                    const auto& bc = std::get<MirBodyClause>(rule.body[aref.body_item_idx]);

                    // Find whether `v` appears in this atom.
                    std::optional<std::size_t> next_col;
                    for (std::size_t c = 0; c < bc.args.size(); ++c) {
                        if (bc.args[c] == v) {
                            next_col = c;
                            break;
                        }
                    }
                    if (!next_col.has_value()) {
                        continue;
                    }

                    WcojLevel::CursorSpec cspec;
                    cspec.atom_idx = a_idx;
                    cspec.next_col = *next_col;
                    // Bound columns are all columns of this atom appearing earlier in `var_order_cols`.
                    for (std::size_t col : aref.var_order_cols) {
                        if (col == *next_col) break;
                        cspec.bound_cols.push_back(col);
                        cspec.bound_vars.push_back(bc.args[col]);
                    }
                    // Deduplicate identical cursors at this level (same rel, version, bound prefix, next_col)
                    bool duplicate = false;
                    for (const auto& existing : level.cursors) {
                        const auto& ex_atom = plan.atoms[existing.atom_idx];
                        if (ex_atom.rel == aref.rel &&
                            ex_atom.version == aref.version &&
                            existing.next_col == cspec.next_col &&
                            existing.bound_cols == cspec.bound_cols &&
                            existing.bound_vars == cspec.bound_vars) {
                            duplicate = true;
                            break;
                        }
                    }
                    if (!duplicate) {
                        level.cursors.push_back(std::move(cspec));
                    }
                }

                plan.levels.push_back(std::move(level));
                bound_so_far.insert(v);
            }

            rule.wcoj_plan = std::move(plan);
        }
    }
}

void fuse_scc_common_prefixes(MirProgram& mir) {
    for (auto& scc : mir.sccs) {
        scc.fusion_groups.clear();
        for (auto& r : scc.rules) {
            r.is_fused_member = false;
        }

        // Group non-WCOJ rules whose leading MirBodyClause scans the exact same
        // (rel, version, key_cols, key_arg_exprs) and has no inline cond_clauses.
        struct PrefixKey {
            std::string rel;
            MirRelVersion version;
            std::vector<std::size_t> key_cols;
            std::vector<std::string> key_exprs;

            bool operator<(const PrefixKey& o) const {
                if (rel != o.rel) return rel < o.rel;
                if (version != o.version) return version < o.version;
                if (key_cols != o.key_cols) return key_cols < o.key_cols;
                return key_exprs < o.key_exprs;
            }
        };

        std::map<PrefixKey, std::vector<std::size_t>> buckets;
        for (std::size_t r_idx = 0; r_idx < scc.rules.size(); ++r_idx) {
            const auto& rule = scc.rules[r_idx];
            if (rule.wcoj_plan.has_value() || rule.body.empty()) {
                continue;
            }
            const auto* bc0 = std::get_if<MirBodyClause>(&rule.body[0]);
            if (!bc0 || !bc0->cond_clauses.empty()) {
                continue;
            }
            PrefixKey key;
            key.rel = bc0->rel;
            key.version = bc0->version;
            key.key_cols = bc0->index.key_cols;
            for (std::size_t kc : bc0->index.key_cols) {
                key.key_exprs.push_back(bc0->args[kc]);
            }
            buckets[key].push_back(r_idx);
        }

        for (auto& [key, indices] : buckets) {
            if (indices.size() < 2) {
                continue;
            }
            // When > 3 rules share an unindexed sequential scan prefix (e.g. `var_pts_delta`),
            // fusing all of them into one giant loop creates severe register spilling and L1
            // hash-table thrashing across distinct inner EDB probes. Sub-group by the second
            // clause's `(rel, key_cols)` so rules sharing the same inner probe stay fused while
            // unrelated rules execute in tight L1-resident loops!
            if (key.key_cols.empty() && indices.size() > 3) {
                using SubKey = std::pair<std::string, std::vector<std::size_t>>;
                std::map<SubKey, std::vector<std::size_t>> sub_buckets;
                for (std::size_t r_idx : indices) {
                    const auto& rule = scc.rules[r_idx];
                    if (rule.body.size() >= 2) {
                        if (const auto* bc1 = std::get_if<MirBodyClause>(&rule.body[1])) {
                            sub_buckets[SubKey{bc1->rel, bc1->index.key_cols}].push_back(r_idx);
                        }
                    }
                }
                for (auto& [sk, sub_indices] : sub_buckets) {
                    (void)sk;
                    if (sub_indices.size() < 2) continue;
                    PrefixFusionGroup grp;
                    grp.shared_prefix = std::get<MirBodyClause>(scc.rules[sub_indices[0]].body[0]);
                    grp.rule_indices = sub_indices;
                    for (std::size_t r_idx : sub_indices) {
                        scc.rules[r_idx].is_fused_member = true;
                    }
                    scc.fusion_groups.push_back(std::move(grp));
                }
                continue;
            }
            PrefixFusionGroup grp;
            grp.shared_prefix = std::get<MirBodyClause>(scc.rules[indices[0]].body[0]);
            grp.rule_indices = indices;
            for (std::size_t r_idx : indices) {
                scc.rules[r_idx].is_fused_member = true;
            }
            scc.fusion_groups.push_back(std::move(grp));
        }
    }
}

void optimize_mir_join_and_wcoj(MirProgram& mir) {
    reorder_mir_joins(mir);
    plan_mir_wcoj(mir);
    fuse_scc_common_prefixes(mir);
}

} // namespace lattix::compiler
