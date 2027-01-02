#include "mir.hpp"

#include <algorithm>
#include <functional>
#include <sstream>
#include <stack>
#include <unordered_set>

namespace lattix::compiler {

namespace {

// Standard iterative/recursive Tarjan SCC algorithm.
// Returns SCCs in reverse topological order of edges (u -> v means v depends on u, so u must come first!).
// Wait: in Tarjan's algorithm, if edge is `producer -> consumer` (producer must execute BEFORE consumer),
// Tarjan finishes sinks (consumers) FIRST and sources (producers) LAST!
// Therefore reversing Tarjan's output yields exact topological order: producers BEFORE consumers!
struct TarjanScc {
    std::size_t n = 0;
    const std::vector<std::vector<std::size_t>>& adj;
    std::vector<int> index;
    std::vector<int> lowlink;
    std::vector<bool> on_stack;
    std::vector<std::size_t> st;
    int cur_index = 0;
    std::vector<std::vector<std::size_t>> sccs;

    TarjanScc(std::size_t num_nodes, const std::vector<std::vector<std::size_t>>& adjacency)
        : n(num_nodes),
          adj(adjacency),
          index(num_nodes, -1),
          lowlink(num_nodes, 0),
          on_stack(num_nodes, false) {}

    void strongconnect(std::size_t v) {
        index[v] = cur_index;
        lowlink[v] = cur_index;
        ++cur_index;
        st.push_back(v);
        on_stack[v] = true;

        for (std::size_t w : adj[v]) {
            if (index[w] == -1) {
                strongconnect(w);
                lowlink[v] = std::min(lowlink[v], lowlink[w]);
            } else if (on_stack[w]) {
                lowlink[v] = std::min(lowlink[v], index[w]);
            }
        }

        if (lowlink[v] == index[v]) {
            std::vector<std::size_t> comp;
            while (true) {
                std::size_t w = st.back();
                st.pop_back();
                on_stack[w] = false;
                comp.push_back(w);
                if (w == v) break;
            }
            std::sort(comp.begin(), comp.end());
            sccs.push_back(std::move(comp));
        }
    }

    std::vector<std::vector<std::size_t>> run() {
        for (std::size_t v = 0; v < n; ++v) {
            if (index[v] == -1) {
                strongconnect(v);
            }
        }
        // Reverse so producers come strictly before consumers!
        std::reverse(sccs.begin(), sccs.end());
        return std::move(sccs);
    }
};

// Semi-naive version combinations for `count` dynamic body clauses in a single rule:
// For count = 1: [Delta]
// For count = 2: [Delta, TotalDelta], [Total, Delta]
// For count = 3: [Delta, TotalDelta, TotalDelta], [Total, Delta, TotalDelta], [Total, Total, Delta]
// This guarantees every tuple combination with >= 1 Delta atom is enumerated EXACTLY ONCE!
std::vector<std::vector<MirRelVersion>> semi_naive_versions(std::size_t count) {
    if (count == 0) {
        return {};
    }
    std::vector<std::vector<MirRelVersion>> res;
    res.reserve(count);
    for (std::size_t d = 0; d < count; ++d) {
        std::vector<MirRelVersion> combo(count, MirRelVersion::TotalDelta);
        for (std::size_t i = 0; i < d; ++i) {
            combo[i] = MirRelVersion::Total;
        }
        combo[d] = MirRelVersion::Delta;
        res.push_back(std::move(combo));
    }
    return res;
}

std::vector<MirRule> expand_rule_semi_naive(
    const HirRule& rule,
    const std::unordered_set<std::string>& dynamic_rels,
    bool scc_is_looping) {
    // Collect indices of body clauses referencing dynamic relations in this SCC.
    std::vector<std::size_t> dyn_clause_positions;
    if (scc_is_looping) {
        for (std::size_t i = 0; i < rule.body.size(); ++i) {
            if (const auto* bc = std::get_if<HirBodyClause>(&rule.body[i])) {
                if (dynamic_rels.contains(bc->rel)) {
                    dyn_clause_positions.push_back(i);
                }
            }
        }
    }

    std::vector<std::vector<MirRelVersion>> combos;
    if (dyn_clause_positions.empty()) {
        combos.push_back({});
    } else {
        combos = semi_naive_versions(dyn_clause_positions.size());
    }

    std::vector<MirRule> out;
    out.reserve(combos.size());
    for (const auto& combo : combos) {
        std::vector<std::optional<MirRelVersion>> item_ver(rule.body.size(), std::nullopt);
        for (std::size_t k = 0; k < dyn_clause_positions.size(); ++k) {
            item_ver[dyn_clause_positions[k]] = combo[k];
        }
        MirRule mr;
        mr.heads = rule.heads;
        mr.span = rule.span;
        mr.body.reserve(rule.body.size());
        for (std::size_t i = 0; i < rule.body.size(); ++i) {
            const auto& bi = rule.body[i];
            if (const auto* bc = std::get_if<HirBodyClause>(&bi)) {
                MirBodyClause mbc;
                mbc.rel = bc->rel;
                mbc.index = bc->index;
                mbc.version = item_ver[i].value_or(MirRelVersion::Total);
                mbc.args = bc->args;
                mbc.cond_clauses = bc->cond_clauses;
                mbc.span = bc->span;
                mr.body.push_back(std::move(mbc));
            } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
                mr.body.push_back(*gen);
            } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
                mr.body.push_back(*cond);
            } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                mr.body.push_back(*agg);
            }
        }
        out.push_back(std::move(mr));
    }
    return out;
}

} // namespace

const char* mir_version_name(MirRelVersion v) noexcept {
    switch (v) {
        case MirRelVersion::Total: return "total";
        case MirRelVersion::Delta: return "delta";
        case MirRelVersion::TotalDelta: return "total+delta";
        case MirRelVersion::New: return "new";
    }
    return "total";
}

MirProgram compile_hir_to_mir(const HirProgram& hir) {
    const std::size_t num_rules = hir.rules.size();

    // Map relation -> set of rule indices that derive it in their head.
    std::unordered_map<std::string, std::vector<std::size_t>> rel_to_head_rules;
    for (std::size_t i = 0; i < num_rules; ++i) {
        for (const auto& h : hir.rules[i].heads) {
            auto& vec = rel_to_head_rules[h.rel];
            if (vec.empty() || vec.back() != i) {
                vec.push_back(i);
            }
        }
    }

    // Build rule dependency graph: edge (producer_rule -> consumer_rule).
    std::vector<std::vector<std::size_t>> adj(num_rules);
    for (std::size_t i = 0; i < num_rules; ++i) {
        for (const auto& bi : hir.rules[i].body) {
            std::string body_rel;
            if (const auto* bc = std::get_if<HirBodyClause>(&bi)) {
                body_rel = bc->rel;
            } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                body_rel = agg->rel;
            } else {
                continue;
            }
            auto it = rel_to_head_rules.find(body_rel);
            if (it != rel_to_head_rules.end()) {
                for (std::size_t producer : it->second) {
                    adj[producer].push_back(i);
                }
            }
        }
    }
    for (auto& neighbors : adj) {
        std::sort(neighbors.begin(), neighbors.end());
        neighbors.erase(std::unique(neighbors.begin(), neighbors.end()), neighbors.end());
    }

    TarjanScc tarjan(num_rules, adj);
    auto raw_sccs = tarjan.run();

    // Map each rule index -> its SCC index.
    std::vector<std::size_t> rule_to_scc(num_rules, 0);
    for (std::size_t s = 0; s < raw_sccs.size(); ++s) {
        for (std::size_t r : raw_sccs[s]) {
            rule_to_scc[r] = s;
        }
    }

    // Build SCC condensation DAG edges.
    std::vector<std::set<std::size_t>> scc_deps(raw_sccs.size());
    for (std::size_t u = 0; u < num_rules; ++u) {
        for (std::size_t v : adj[u]) {
            if (rule_to_scc[u] != rule_to_scc[v]) {
                scc_deps[rule_to_scc[u]].insert(rule_to_scc[v]);
            }
        }
    }

    MirProgram mir;
    mir.source_file = hir.source_file;
    mir.config = hir.config;
    mir.struct_decl = hir.struct_decl;
    mir.top_verbatim = hir.top_verbatim;
    mir.bottom_verbatim = hir.bottom_verbatim;
    mir.relation_order = hir.relation_order;
    mir.relations = hir.relations;
    mir.relation_indices = hir.relation_indices;
    mir.queries = hir.queries;
    mir.scc_deps = std::move(scc_deps);

    mir.sccs.reserve(raw_sccs.size());
    for (std::size_t s = 0; s < raw_sccs.size(); ++s) {
        MirScc scc;
        scc.id = s;
        std::unordered_set<std::string> dynamic_set;

        for (std::size_t r_idx : raw_sccs[s]) {
            const auto& hr = hir.rules[r_idx];
            for (const auto& bi : hr.body) {
                if (const auto* bc = std::get_if<HirBodyClause>(&bi)) {
                    scc.body_only_relations[bc->rel].insert(bc->index);
                } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                    scc.body_only_relations[agg->rel].insert(agg->index);
                }
            }
            for (const auto& h : hr.heads) {
                dynamic_set.insert(h.rel);
                auto& dset = scc.dynamic_relations[h.rel];
                auto it = hir.relation_indices.find(h.rel);
                if (it != hir.relation_indices.end()) {
                    dset.insert(it->second.begin(), it->second.end());
                }
            }
        }

        // Check stratification: no rule in this SCC may negate or aggregate over any
        // relation that is dynamic (derived in a head) within this same SCC!
        for (std::size_t r_idx : raw_sccs[s]) {
            const auto& hr = hir.rules[r_idx];
            for (const auto& bi : hr.body) {
                if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                    if (dynamic_set.contains(agg->rel)) {
                        if (agg->is_negation) {
                            throw CompileError(
                                agg->span,
                                "unstratifiable negative cycle: negated relation `" + agg->rel +
                                    "` cannot appear in the same recursive SCC");
                        }
                        throw CompileError(
                            agg->span,
                            "unstratifiable aggregation cycle: aggregated relation `" + agg->rel +
                                "` cannot appear in the same recursive SCC");
                    }
                }
            }
        }

        // A dynamic relation that also appears in a body of this SCC makes the SCC looping.
        for (const auto& drel : dynamic_set) {
            auto bit = scc.body_only_relations.find(drel);
            if (bit != scc.body_only_relations.end()) {
                scc.is_looping = true;
                scc.dynamic_relations[drel].insert(bit->second.begin(), bit->second.end());
                scc.body_only_relations.erase(bit);
            }
        }

        // Semi-naive MIR rule expansion for this SCC.
        for (std::size_t r_idx : raw_sccs[s]) {
            auto expanded = expand_rule_semi_naive(hir.rules[r_idx], dynamic_set, scc.is_looping);
            for (auto& mr : expanded) {
                scc.rules.push_back(std::move(mr));
            }
        }

        mir.sccs.push_back(std::move(scc));
    }

    return mir;
}

std::string mir_rule_summary(const MirRule& rule) {
    std::ostringstream os;
    for (std::size_t i = 0; i < rule.heads.size(); ++i) {
        if (i > 0) os << ", ";
        os << rule.heads[i].rel;
    }
    if (!rule.body.empty()) {
        os << " <-- ";
        for (std::size_t i = 0; i < rule.body.size(); ++i) {
            if (i > 0) os << ", ";
            const auto& bi = rule.body[i];
            if (const auto* bc = std::get_if<MirBodyClause>(&bi)) {
                os << bc->index.ir_name() << "_" << mir_version_name(bc->version);
            } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
                os << "for " << gen->pat.raw_text;
            } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
                switch (cond->kind) {
                    case CondClause::Kind::If: os << "if ..."; break;
                    case CondClause::Kind::Let: os << "let " << cond->pat.raw_text; break;
                    case CondClause::Kind::IfLet: os << "if let " << cond->pat.raw_text; break;
                }
            } else if (const auto* agg = std::get_if<HirAggClause>(&bi)) {
                os << (agg->is_negation ? "!" : "agg ") << agg->index.ir_name();
            }
        }
    }
    if (rule.wcoj_plan.has_value()) {
        os << " [WCOJ]";
    }
    return os.str();
}

std::string emit_mir_text(const MirProgram& mir) {
    std::ostringstream os;
    os << "=== Lattix MIR (" << mir.struct_decl.name << ") ===\n";
    os << "Relations (" << mir.relation_order.size() << "):\n";
    for (const auto& name : mir.relation_order) {
        const auto& r = mir.relations.at(name);
        os << "  " << (r.is_lattice ? "lattice " : "relation ") << r.name << "(";
        for (std::size_t i = 0; i < r.field_types.size(); ++i) {
            if (i > 0) os << ", ";
            os << r.field_types[i];
        }
        os << ")";
        if (r.ds.has_value()) {
            os << " [ds=" << r.ds->provider << "]";
        }
        os << "\n";
        auto cov_it = mir.covering_plans.find(name);
        if (cov_it != mir.covering_plans.end()) {
            os << "    covering physical orders (" << cov_it->second.physical_orders.size() << "): ";
            for (std::size_t p = 0; p < cov_it->second.physical_orders.size(); ++p) {
                if (p > 0) os << ", ";
                os << "[";
                for (std::size_t k = 0; k < cov_it->second.physical_orders[p].size(); ++k) {
                    if (k > 0) os << ",";
                    os << cov_it->second.physical_orders[p][k];
                }
                os << "]";
            }
            os << "\n";
        }
    }
    os << "SCCs (" << mir.sccs.size() << "):\n";
    for (const auto& scc : mir.sccs) {
        os << "  SCC " << scc.id << " (looping=" << (scc.is_looping ? "true" : "false") << "):\n";
        os << "    dynamic: ";
        bool first = true;
        for (const auto& [rname, _] : scc.dynamic_relations) {
            if (!first) os << ", ";
            first = false;
            os << rname;
        }
        os << "\n";
        if (!scc.fusion_groups.empty()) {
            os << "    fused_prefix_groups: " << scc.fusion_groups.size() << "\n";
        }
        for (std::size_t i = 0; i < scc.rules.size(); ++i) {
            os << "    rule[" << i << "]: " << mir_rule_summary(scc.rules[i]) << "\n";
        }
    }
    return os.str();
}

std::string emit_dot_graph(const MirProgram& mir) {
    std::ostringstream os;
    os << "digraph LattixSCC {\n";
    for (const auto& scc : mir.sccs) {
        os << "  scc_" << scc.id << " [label=\"SCC " << scc.id
           << (scc.is_looping ? " (loop)" : " (acyclic)") << "\\n";
        bool first = true;
        for (const auto& [rname, _] : scc.dynamic_relations) {
            if (!first) os << ", ";
            first = false;
            os << rname;
        }
        os << "\"];\n";
    }
    for (std::size_t u = 0; u < mir.scc_deps.size(); ++u) {
        for (std::size_t v : mir.scc_deps[u]) {
            os << "  scc_" << u << " -> scc_" << v << ";\n";
        }
    }
    os << "}\n";
    return os.str();
}

} // namespace lattix::compiler
