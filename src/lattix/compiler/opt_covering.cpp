#include "opt_covering.hpp"

#include <algorithm>
#include <set>
#include <unordered_set>

namespace lattix::compiler {

namespace {

bool is_strict_subset(const std::vector<std::size_t>& a, const std::vector<std::size_t>& b) {
    if (a.size() >= b.size()) return false;
    return std::includes(b.begin(), b.end(), a.begin(), a.end());
}

// Kuhn's maximum bipartite matching algorithm for DAG path cover (Dilworth's theorem).
bool kuhn_dfs(
    std::size_t u,
    const std::vector<std::vector<std::size_t>>& adj,
    std::vector<int>& match_right,
    std::vector<bool>& visited) {
    for (std::size_t v : adj[u]) {
        if (visited[v]) continue;
        visited[v] = true;
        if (match_right[v] == -1 || kuhn_dfs(static_cast<std::size_t>(match_right[v]), adj, match_right, visited)) {
            match_right[v] = static_cast<int>(u);
            return true;
        }
    }
    return false;
}

bool has_prefix_as_set(const std::vector<std::size_t>& perm, const std::vector<std::size_t>& sorted_key_set) {
    if (sorted_key_set.size() > perm.size()) return false;
    std::vector<std::size_t> pref(perm.begin(), perm.begin() + static_cast<std::ptrdiff_t>(sorted_key_set.size()));
    std::sort(pref.begin(), pref.end());
    return pref == sorted_key_set;
}

bool has_exact_ordered_prefix(const std::vector<std::size_t>& perm, const std::vector<std::size_t>& prefix) {
    if (prefix.size() > perm.size()) return false;
    for (std::size_t i = 0; i < prefix.size(); ++i) {
        if (perm[i] != prefix[i]) return false;
    }
    return true;
}

std::vector<std::size_t> complete_permutation(std::size_t arity, const std::vector<std::size_t>& prefix) {
    std::vector<std::size_t> perm;
    perm.reserve(arity);
    std::vector<bool> used(arity, false);
    for (std::size_t c : prefix) {
        if (c < arity && !used[c]) {
            used[c] = true;
            perm.push_back(c);
        }
    }
    for (std::size_t c = 0; c < arity; ++c) {
        if (!used[c]) {
            perm.push_back(c);
        }
    }
    return perm;
}

} // namespace

CoveringIndexPlan synthesize_covering_indices(
    std::size_t arity,
    const std::vector<std::vector<std::size_t>>& required_key_sets,
    const std::vector<std::vector<std::size_t>>& ordered_prefixes) {
    CoveringIndexPlan plan;
    if (arity == 0) {
        plan.physical_orders.push_back({});
        for (const auto& ks : required_key_sets) {
            plan.logical_to_physical[ks] = 0;
        }
        return plan;
    }

    // Collect distinct proper non-empty sorted subsets for the Dilworth poset.
    std::set<std::vector<std::size_t>> proper_sets;
    for (const auto& raw_ks : required_key_sets) {
        std::vector<std::size_t> s = raw_ks;
        std::sort(s.begin(), s.end());
        s.erase(std::unique(s.begin(), s.end()), s.end());
        if (!s.empty() && s.size() < arity) {
            proper_sets.insert(std::move(s));
        }
    }

    std::vector<std::vector<std::size_t>> nodes(proper_sets.begin(), proper_sets.end());
    // Sort by cardinality ascending for deterministic matching & chain ordering.
    std::stable_sort(nodes.begin(), nodes.end(), [](const auto& a, const auto& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });

    const std::size_t k = nodes.size();
    if (k == 0) {
        // Only empty and/or full key sets required -> 1 physical permutation suffices!
        if (!ordered_prefixes.empty()) {
            plan.physical_orders.push_back(complete_permutation(arity, ordered_prefixes[0]));
        } else {
            plan.physical_orders.push_back(complete_permutation(arity, {}));
        }
    } else {
        // Build strict subset containment poset DAG: u -> v iff nodes[u] ⊂ nodes[v].
        std::vector<std::vector<std::size_t>> adj(k);
        for (std::size_t u = 0; u < k; ++u) {
            for (std::size_t v = u + 1; v < k; ++v) {
                if (is_strict_subset(nodes[u], nodes[v])) {
                    adj[u].push_back(v);
                }
            }
        }

        // Maximum bipartite matching on (L = 0..k-1, R = 0..k-1, E = strict containment).
        std::vector<int> match_right(k, -1);
        for (std::size_t u = 0; u < k; ++u) {
            std::vector<bool> visited(k, false);
            kuhn_dfs(u, adj, match_right, visited);
        }

        // Reconstruct chains from matching edges: match_right[v] = u means u -> v in chain.
        std::vector<int> next_in_chain(k, -1);
        for (std::size_t v = 0; v < k; ++v) {
            if (match_right[v] != -1) {
                next_in_chain[static_cast<std::size_t>(match_right[v])] = static_cast<int>(v);
            }
        }

        for (std::size_t u = 0; u < k; ++u) {
            if (match_right[u] != -1) {
                continue; // Not a chain head
            }
            // Walk chain starting at u and emit incremental column differences to form a full permutation.
            std::vector<std::size_t> perm;
            perm.reserve(arity);
            std::vector<bool> emitted(arity, false);
            int cur = static_cast<int>(u);
            while (cur != -1) {
                for (std::size_t c : nodes[static_cast<std::size_t>(cur)]) {
                    if (c < arity && !emitted[c]) {
                        emitted[c] = true;
                        perm.push_back(c);
                    }
                }
                cur = next_in_chain[static_cast<std::size_t>(cur)];
            }
            for (std::size_t c = 0; c < arity; ++c) {
                if (!emitted[c]) {
                    perm.push_back(c);
                }
            }
            plan.physical_orders.push_back(std::move(perm));
        }
    }

    // Ensure every exact WCOJ ordered prefix is satisfied by some physical B-Tree order.
    for (const auto& op : ordered_prefixes) {
        if (op.empty()) continue;
        bool covered = false;
        for (const auto& existing : plan.physical_orders) {
            if (has_exact_ordered_prefix(existing, op)) {
                covered = true;
                break;
            }
        }
        if (!covered) {
            plan.physical_orders.push_back(complete_permutation(arity, op));
        }
    }

    // Deduplicate identical physical orders (can happen if an ordered prefix matched a completed perm).
    std::vector<std::vector<std::size_t>> unique_orders;
    for (auto& po : plan.physical_orders) {
        if (std::find(unique_orders.begin(), unique_orders.end(), po) == unique_orders.end()) {
            unique_orders.push_back(std::move(po));
        }
    }
    plan.physical_orders = std::move(unique_orders);

    // Map every required logical key set to its covering physical order index.
    for (const auto& raw_ks : required_key_sets) {
        std::vector<std::size_t> sorted_ks = raw_ks;
        std::sort(sorted_ks.begin(), sorted_ks.end());
        sorted_ks.erase(std::unique(sorted_ks.begin(), sorted_ks.end()), sorted_ks.end());
        std::size_t found_idx = 0;
        for (std::size_t p = 0; p < plan.physical_orders.size(); ++p) {
            if (has_prefix_as_set(plan.physical_orders[p], sorted_ks)) {
                found_idx = p;
                break;
            }
        }
        plan.logical_to_physical[raw_ks] = found_idx;
    }

    return plan;
}

bool verify_covering_plan(
    std::size_t arity,
    const std::vector<std::vector<std::size_t>>& required_key_sets,
    const CoveringIndexPlan& plan) {
    if (plan.physical_orders.empty()) return false;
    for (const auto& perm : plan.physical_orders) {
        if (perm.size() != arity) return false;
        std::vector<bool> seen(arity, false);
        for (std::size_t c : perm) {
            if (c >= arity || seen[c]) return false;
            seen[c] = true;
        }
    }
    for (const auto& raw_ks : required_key_sets) {
        auto it = plan.logical_to_physical.find(raw_ks);
        if (it == plan.logical_to_physical.end()) return false;
        if (it->second >= plan.physical_orders.size()) return false;
        std::vector<std::size_t> sorted_ks = raw_ks;
        std::sort(sorted_ks.begin(), sorted_ks.end());
        sorted_ks.erase(std::unique(sorted_ks.begin(), sorted_ks.end()), sorted_ks.end());
        if (!has_prefix_as_set(plan.physical_orders[it->second], sorted_ks)) {
            return false;
        }
    }
    return true;
}

void compute_covering_indices(MirProgram& mir) {
    mir.covering_plans.clear();

    // Collect all required logical key sets and WCOJ ordered prefixes per relation.
    std::unordered_map<std::string, std::vector<std::vector<std::size_t>>> req_keys;
    std::unordered_map<std::string, std::vector<std::vector<std::size_t>>> wcoj_prefixes;

    for (const auto& name : mir.relation_order) {
        auto it = mir.relation_indices.find(name);
        if (it != mir.relation_indices.end()) {
            for (const auto& lidx : it->second) {
                req_keys[name].push_back(lidx.key_cols);
            }
        }
    }

    for (const auto& scc : mir.sccs) {
        for (const auto& rule : scc.rules) {
            for (const auto& bi : rule.body) {
                if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                    req_keys[bc->rel].push_back(bc->index.key_cols);
                } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                    req_keys[agg->rel].push_back(agg->index.key_cols);
                }
            }
            if (rule.wcoj_plan.has_value()) {
                for (const auto& atom : rule.wcoj_plan->atoms) {
                    wcoj_prefixes[atom.rel].push_back(atom.required_col_order);
                }
            }
        }
    }

    for (const auto& name : mir.relation_order) {
        const auto& rinfo = mir.relations.at(name);
        if (!rinfo.uses_btree()) {
            continue;
        }
        mir.covering_plans[name] = synthesize_covering_indices(
            rinfo.arity(),
            req_keys[name],
            wcoj_prefixes[name]);
    }
}

} // namespace lattix::compiler
