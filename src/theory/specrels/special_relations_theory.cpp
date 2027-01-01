#include "theory/specrels/special_relations_theory.hpp"

#include "convert/clausifier.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <algorithm>
#include <cstdint>
#include <queue>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::specrels {

namespace {

constexpr uint32_t kMaxTcUnfoldDepth = 64u;

struct QEdge {
    uint32_t src = 0;
    uint32_t dst = 0;
    int8_t weight = 0; // 0: non-strict (<=), -1: strict (<)
    CCTerm* orig_u = nullptr;
    CCTerm* orig_v = nullptr;
    std::vector<Literal> reasons;
};

struct QGraph {
    std::vector<CCTerm*> id_to_rep;
    std::unordered_map<CCTerm*, uint32_t> rep_to_id;
    std::vector<QEdge> edges;
    std::vector<std::vector<uint32_t>> out;
    std::vector<std::vector<uint32_t>> in;

    uint32_t intern(CCTerm* rep) {
        if (auto it = rep_to_id.find(rep); it != rep_to_id.end()) return it->second;
        uint32_t id = static_cast<uint32_t>(id_to_rep.size());
        rep_to_id.emplace(rep, id);
        id_to_rep.push_back(rep);
        out.emplace_back();
        in.emplace_back();
        return id;
    }

    uint32_t add_edge(uint32_t src, uint32_t dst, int8_t weight,
                      CCTerm* orig_u, CCTerm* orig_v, std::vector<Literal> reasons) {
        uint32_t eid = static_cast<uint32_t>(edges.size());
        edges.push_back(QEdge{src, dst, weight, orig_u, orig_v, std::move(reasons)});
        out[src].push_back(eid);
        in[dst].push_back(eid);
        return eid;
    }

    size_t num_nodes() const noexcept { return id_to_rep.size(); }

    // Shortest directed path from `start` to `target` (empty path if start == target).
    bool bfs_path(uint32_t start, uint32_t target, std::vector<uint32_t>& out_eids) const {
        out_eids.clear();
        if (start == target) return true;
        const size_t n = num_nodes();
        if (start >= n || target >= n) return false;
        std::vector<uint32_t> prev_node(n, UINT32_MAX);
        std::vector<uint32_t> prev_edge(n, UINT32_MAX);
        std::queue<uint32_t> q;
        prev_node[start] = start;
        q.push(start);
        bool found = false;
        while (!q.empty() && !found) {
            uint32_t u = q.front();
            q.pop();
            for (uint32_t eid : out[u]) {
                uint32_t v = edges[eid].dst;
                if (prev_node[v] == UINT32_MAX) {
                    prev_node[v] = u;
                    prev_edge[v] = eid;
                    if (v == target) {
                        found = true;
                        break;
                    }
                    q.push(v);
                }
            }
        }
        if (!found) return false;
        for (uint32_t cur = target; cur != start; cur = prev_node[cur]) {
            out_eids.push_back(prev_edge[cur]);
        }
        std::reverse(out_eids.begin(), out_eids.end());
        return true;
    }

    // Shortest NON-EMPTY directed path (>= 1 edge) from `start` to `target` (handles cycles start == target).
    bool bfs_nonempty_path(uint32_t start, uint32_t target, std::vector<uint32_t>& out_eids) const {
        out_eids.clear();
        const size_t n = num_nodes();
        if (start >= n || target >= n) return false;
        std::vector<uint32_t> prev_node(n, UINT32_MAX);
        std::vector<uint32_t> prev_edge(n, UINT32_MAX);
        std::queue<uint32_t> q;
        for (uint32_t eid : out[start]) {
            uint32_t v = edges[eid].dst;
            if (v == target) {
                out_eids.push_back(eid);
                return true;
            }
            if (prev_node[v] == UINT32_MAX) {
                prev_node[v] = start;
                prev_edge[v] = eid;
                q.push(v);
            }
        }
        bool found = false;
        while (!q.empty() && !found) {
            uint32_t u = q.front();
            q.pop();
            for (uint32_t eid : out[u]) {
                uint32_t v = edges[eid].dst;
                if (prev_node[v] == UINT32_MAX) {
                    prev_node[v] = u;
                    prev_edge[v] = eid;
                    if (v == target) {
                        found = true;
                        break;
                    }
                    q.push(v);
                }
            }
        }
        if (!found) return false;
        uint32_t cur = target;
        while (true) {
            uint32_t eid = prev_edge[cur];
            out_eids.push_back(eid);
            cur = prev_node[cur];
            if (cur == start) break;
        }
        std::reverse(out_eids.begin(), out_eids.end());
        return true;
    }

    bool can_reach(uint32_t start, uint32_t target) const {
        if (start == target) return true;
        const size_t n = num_nodes();
        if (start >= n || target >= n) return false;
        std::vector<uint8_t> vis(n, 0u);
        std::vector<uint32_t> stk{start};
        vis[start] = 1u;
        while (!stk.empty()) {
            uint32_t u = stk.back();
            stk.pop_back();
            for (uint32_t eid : out[u]) {
                uint32_t v = edges[eid].dst;
                if (v == target) return true;
                if (!vis[v]) {
                    vis[v] = 1u;
                    stk.push_back(v);
                }
            }
        }
        return false;
    }

    // Iterative Tarjan's SCC over all edges (returns number of SCCs; fills scc_id[v]).
    uint32_t compute_sccs(std::vector<uint32_t>& scc_id) const {
        const size_t n = num_nodes();
        scc_id.assign(n, UINT32_MAX);
        std::vector<uint32_t> disc(n, UINT32_MAX);
        std::vector<uint32_t> low(n, UINT32_MAX);
        std::vector<uint8_t> on_stk(n, 0u);
        std::vector<uint32_t> tarjan_stk;
        tarjan_stk.reserve(n);
        uint32_t timer = 0;
        uint32_t scc_count = 0;

        struct Frame {
            uint32_t v;
            size_t ei;
        };
        std::vector<Frame> call_stk;
        call_stk.reserve(n);

        for (uint32_t root = 0; root < n; ++root) {
            if (disc[root] != UINT32_MAX) continue;
            disc[root] = low[root] = timer++;
            tarjan_stk.push_back(root);
            on_stk[root] = 1u;
            call_stk.push_back({root, 0});
            while (!call_stk.empty()) {
                Frame& fr = call_stk.back();
                const uint32_t u = fr.v;
                if (fr.ei < out[u].size()) {
                    const uint32_t w = edges[out[u][fr.ei++]].dst;
                    if (disc[w] == UINT32_MAX) {
                        disc[w] = low[w] = timer++;
                        tarjan_stk.push_back(w);
                        on_stk[w] = 1u;
                        call_stk.push_back({w, 0});
                    } else if (on_stk[w]) {
                        if (disc[w] < low[u]) low[u] = disc[w];
                    }
                } else {
                    if (low[u] == disc[u]) {
                        while (true) {
                            uint32_t w = tarjan_stk.back();
                            tarjan_stk.pop_back();
                            on_stk[w] = 0u;
                            scc_id[w] = scc_count;
                            if (w == u) break;
                        }
                        ++scc_count;
                    }
                    call_stk.pop_back();
                    if (!call_stk.empty()) {
                        uint32_t p = call_stk.back().v;
                        if (low[u] < low[p]) low[p] = low[u];
                    }
                }
            }
        }
        return scc_count;
    }

    // Topological order of a DAG (Kahn's algorithm; tolerates arbitrary leftover cycles defensively).
    std::vector<uint32_t> topo_order() const {
        const size_t n = num_nodes();
        std::vector<uint32_t> indeg(n, 0u);
        for (const auto& e : edges) {
            if (e.src != e.dst) ++indeg[e.dst];
        }
        std::vector<uint32_t> order;
        order.reserve(n);
        for (uint32_t i = 0; i < n; ++i) {
            if (indeg[i] == 0) order.push_back(i);
        }
        for (size_t i = 0; i < order.size(); ++i) {
            uint32_t u = order[i];
            for (uint32_t eid : out[u]) {
                uint32_t v = edges[eid].dst;
                if (v == u) continue;
                if (--indeg[v] == 0) order.push_back(v);
            }
        }
        for (uint32_t i = 0; i < n && order.size() < n; ++i) {
            if (indeg[i] > 0) order.push_back(i);
        }
        return order;
    }
};

struct SmallUF {
    std::vector<uint32_t> parent;
    explicit SmallUF(size_t n = 0) : parent(n) {
        for (size_t i = 0; i < n; ++i) parent[i] = static_cast<uint32_t>(i);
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
        if (a != b) parent[a] = b;
    }
};

// Build the Z3 post-order forest over a DAG `g` (nodes are already distinct equivalence classes).
void build_tree_forest(const QGraph& g,
                       std::vector<uint32_t>& out_parent,
                       std::vector<uint32_t>& out_choice,
                       std::vector<uint32_t>& out_lo,
                       std::vector<uint32_t>& out_hi,
                       std::vector<std::tuple<uint32_t, uint32_t, uint32_t>>& out_choices) {
    const size_t n = g.num_nodes();
    out_parent.assign(n, UINT32_MAX);
    out_choice.assign(n, UINT32_MAX);
    out_lo.assign(n, 0u);
    out_hi.assign(n, 0u);
    out_choices.clear();

    auto is_ancestor = [&](uint32_t c1, uint32_t c2) -> bool {
        while (c2 != c1 && c2 != UINT32_MAX) {
            c2 = out_parent[c2];
        }
        return c2 == c1;
    };

    std::vector<uint32_t> order = g.topo_order();
    std::vector<uint8_t> placed(n, 0u);
    for (uint32_t c : order) {
        uint32_t lowest = UINT32_MAX;
        for (uint32_t eid : g.in[c]) {
            uint32_t p = g.edges[eid].src;
            if (p == c || !placed[p]) continue;
            if (lowest == UINT32_MAX || is_ancestor(lowest, p)) {
                lowest = p;
            } else if (!is_ancestor(p, lowest)) {
                uint32_t top = p;
                while (out_parent[top] != UINT32_MAX && !is_ancestor(out_parent[top], lowest)) {
                    top = out_parent[top];
                }
                out_parent[top] = lowest;
                out_choice[top] = static_cast<uint32_t>(out_choices.size());
                out_choices.emplace_back(lowest, p, c);
                lowest = p;
            }
        }
        if (lowest != UINT32_MAX) {
            out_parent[c] = lowest;
        }
        placed[c] = 1u;
    }

    std::vector<std::vector<uint32_t>> children(n);
    for (uint32_t c = 0; c < n; ++c) {
        if (out_parent[c] != UINT32_MAX) children[out_parent[c]].push_back(c);
    }
    uint32_t next_id = 0;
    std::vector<std::pair<uint32_t, size_t>> stk;
    for (uint32_t root = 0; root < n; ++root) {
        if (out_parent[root] != UINT32_MAX) continue;
        out_lo[root] = next_id;
        stk.emplace_back(root, 0);
        while (!stk.empty()) {
            uint32_t c = stk.back().first;
            size_t idx = stk.back().second++;
            if (idx < children[c].size()) {
                uint32_t ch = children[c][idx];
                out_lo[ch] = next_id;
                stk.emplace_back(ch, 0);
            } else {
                out_hi[c] = next_id++;
                stk.pop_back();
            }
        }
    }
}

std::string make_key_2(const FunctionSymbol* fn, const Term* a, const Term* b) {
    std::string s;
    s.reserve(48);
    s += std::to_string(fn ? fn->id() : 0u);
    s.push_back(':');
    s += std::to_string(a ? a->id() : 0u);
    s.push_back(':');
    s += std::to_string(b ? b->id() : 0u);
    return s;
}

} // namespace

SpecialRelationsTheory::SpecialRelationsTheory(DPLLEngine& engine,
                                               CClosure& cc,
                                               Clausifier& clausifier)
    : engine_(engine), cc_(cc), clausifier_(clausifier), th_(engine.smt_theory()) {}

SpecialRelationsTheory::RelState& SpecialRelationsTheory::get_or_create_rel(FunctionSymbol* decl) {
    auto it = relations_.find(decl);
    if (it != relations_.end()) return *it->second;
    auto st = std::make_unique<RelState>();
    st->decl = decl;
    st->kind = Theory::special_relation_kind(decl);
    if (st->kind == Theory::SpecialRelationKind::TransitiveClosure) {
        st->tc_base = th_.get_tc_base_relation(decl);
    }
    RelState& ref = *st;
    relations_.emplace(decl, std::move(st));
    relation_order_.push_back(decl);
    return ref;
}

FunctionSymbol* SpecialRelationsTheory::get_or_create_next_fun(RelState& rel) {
    if (!rel.next_fun) {
        Sort* dom_s = rel.decl->param_sorts()[0]->real_sort();
        Sort* dom[2] = {dom_s, dom_s};
        rel.next_fun = th_.get_or_create_fresh_aux_fun(
            "@specrel.next", dom, dom_s,
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
    }
    return rel.next_fun;
}

void SpecialRelationsTheory::register_predicate(Literal lit, CCAppTerm* cc_app, ApplicationTerm* term) {
    if (lit.is_null() || !cc_app || !term) return;
    FunctionSymbol* fn = term->function();
    if (!fn || !fn->is_special_relation() || cc_app->num_args() != 2 || term->num_params() != 2) return;

    DPLLAtom* da = lit.get_atom();
    if (auto it = dpll_atom_to_recs_.find(da); it != dpll_atom_to_recs_.end()) {
        for (size_t idx : it->second) {
            const AtomRec& ex = atoms_[idx];
            if (ex.rel == fn && ex.arg0 == cc_app->args()[0] && ex.arg1 == cc_app->args()[1]) {
                return;
            }
        }
    }

    RelState& rel = get_or_create_rel(fn);
    const size_t idx = atoms_.size();
    AtomRec rec;
    rec.rel = fn;
    rec.kind = rel.kind;
    rec.pos_lit = lit;
    rec.arg0 = cc_app->args()[0];
    rec.arg1 = cc_app->args()[1];
    rec.term0 = term->param(0);
    rec.term1 = term->param(1);
    atoms_.push_back(rec);
    rel.atom_indices.push_back(idx);
    dpll_atom_to_recs_[da].push_back(idx);
    dirty_ = true;
}

bool SpecialRelationsTheory::is_transitive_rel(FunctionSymbol* f) const noexcept {
    if (!f) return false;
    return f->is_special_relation();
}

uint32_t SpecialRelationsTheory::next_chain_depth(Term* t, FunctionSymbol* next_fn, Term* dst) const noexcept {
    uint32_t d = 0;
    while (t && t->is_application()) {
        auto* app = t->as_app();
        if (app->function() != next_fn || app->num_params() != 2 || app->param(1) != dst) break;
        ++d;
        t = app->param(0);
    }
    return d;
}

void SpecialRelationsTheory::collect_active_atoms(const RelState& rel,
                                                  std::vector<AssertedAtom>& out_pos,
                                                  std::vector<AssertedAtom>& out_neg) const {
    out_pos.clear();
    out_neg.clear();
    for (size_t idx : rel.atom_indices) {
        const AtomRec& rec = atoms_[idx];
        if (engine_.is_true(rec.pos_lit)) {
            out_pos.push_back(AssertedAtom{idx, true, rec.pos_lit});
        } else if (engine_.is_false(rec.pos_lit)) {
            out_neg.push_back(AssertedAtom{idx, false, rec.pos_lit.negate()});
        }
    }
}

void SpecialRelationsTheory::explain_bridge(CCTerm* a, CCTerm* b, std::vector<Literal>& out_reasons) {
    if (!a || !b || a == b) return;
    cc_.explain_eq(a, b, out_reasons);
}

Clause* SpecialRelationsTheory::make_conflict_clause(const std::vector<Literal>& true_reasons) {
    std::vector<Literal> cl;
    cl.reserve(true_reasons.size());
    std::unordered_set<uintptr_t> seen;
    seen.reserve(true_reasons.size() * 2 + 1);
    for (Literal r : true_reasons) {
        if (r.is_null()) continue;
        Literal nl = r.negate();
        if (seen.insert(nl.raw()).second) cl.push_back(nl);
    }
    return engine_.make_theory_clause(std::move(cl), nullptr);
}

void SpecialRelationsTheory::queue_propagation(Literal lit, std::vector<Literal> true_reasons) {
    if (lit.is_null() || engine_.is_true(lit)) return;
    prop_queue_.push_back(PendingProp{lit, std::move(true_reasons)});
}

Clause* SpecialRelationsTheory::emit_antisym_equality(CCTerm* a, CCTerm* b,
                                                      const std::vector<Literal>& true_reasons,
                                                      bool& out_progress) {
    if (!a || !b || a->rep() == b->rep()) return nullptr;
    Term* ta = a->flat_term();
    Term* tb = b->flat_term();
    if (ta && tb) {
        Term* eq_t = th_.mk_eq(ta, tb);
        if (eq_t == th_.false_term()) {
            return make_conflict_clause(true_reasons);
        }
        if (eq_t != th_.true_term()) {
            Literal eq_lit = clausifier_.to_literal(eq_t);
            if (!eq_lit.is_null()) {
                if (eq_lit.get_atom()->index_in_engine < 0) engine_.add_atom(eq_lit.get_atom());
                if (engine_.is_false(eq_lit)) {
                    std::vector<Literal> rs = true_reasons;
                    rs.push_back(eq_lit.negate());
                    return make_conflict_clause(rs);
                }
                if (engine_.is_undecided(eq_lit)) {
                    queue_propagation(eq_lit, true_reasons);
                    out_progress = true;
                    return nullptr;
                }
            }
        }
    }
    // Already true on SAT trail (or non-syntactic): directly merge in CC!
    out_progress = true;
    return cc_.merge_with_external_reason(a, b, true_reasons);
}

bool SpecialRelationsTheory::is_interpreted_domain(const FunctionSymbol* rel) noexcept {
    if (!rel || rel->num_params() == 0) return false;
    Sort* s = rel->param_sorts()[0]->real_sort();
    return s->is_bool_sort() || s->is_numeric_sort() || s->is_bitvec_sort() ||
           s->is_fp_sort() || s->is_rm_sort() || s->is_datatype_sort() ||
           s->is_string_sort() || s->is_reglan_sort() || s->is_array_sort() ||
           s->is_finite_field_sort();
}

Clause* SpecialRelationsTheory::emit_strict_disequality(CCTerm* a, CCTerm* b,
                                                        const std::vector<Literal>& true_reasons,
                                                        bool& out_progress) {
    if (!a || !b) return nullptr;
    if (a->rep() == b->rep()) {
        std::vector<Literal> rs = true_reasons;
        explain_bridge(a, b, rs);
        return make_conflict_clause(rs);
    }
    if (cc_.are_disequal(a, b)) return nullptr;
    Term* ta = a->flat_term();
    Term* tb = b->flat_term();
    if (!ta || !tb) return nullptr;
    Term* eq_t = th_.mk_eq(ta, tb);
    if (eq_t == th_.false_term()) return nullptr; // syntactically distinct constants!
    if (eq_t == th_.true_term()) return make_conflict_clause(true_reasons);
    Literal eq_lit = clausifier_.to_literal(eq_t);
    if (eq_lit.is_null()) return nullptr;
    if (eq_lit.get_atom()->index_in_engine < 0) engine_.add_atom(eq_lit.get_atom());
    if (engine_.is_true(eq_lit)) {
        std::vector<Literal> rs = true_reasons;
        rs.push_back(eq_lit);
        return make_conflict_clause(rs);
    }
    if (engine_.is_undecided(eq_lit)) {
        queue_propagation(eq_lit.negate(), true_reasons);
        out_progress = true;
    }
    return nullptr;
}

// Helper: collect true reason literals along a path in `g` from `start_term` to `target_term`.
namespace {
template <typename BridgeFn>
void collect_qpath_reasons(const QGraph& g,
                           CCTerm* start_term,
                           CCTerm* target_term,
                           const std::vector<uint32_t>& edge_ids,
                           std::vector<Literal>& out_reasons,
                           BridgeFn&& bridge) {
    if (edge_ids.empty()) {
        bridge(start_term, target_term, out_reasons);
        return;
    }
    CCTerm* cur = start_term;
    for (uint32_t eid : edge_ids) {
        const QEdge& e = g.edges[eid];
        bridge(cur, e.orig_u, out_reasons);
        out_reasons.insert(out_reasons.end(), e.reasons.begin(), e.reasons.end());
        cur = e.orig_v;
    }
    bridge(cur, target_term, out_reasons);
}
} // namespace

// ---------------------------------------------------------------------------
// 1. Partial Order: reflexive, transitive, antisymmetric
// ---------------------------------------------------------------------------
Clause* SpecialRelationsTheory::check_po(RelState& rel, bool full, bool& out_progress) {
    std::vector<AssertedAtom> pos_atoms, neg_atoms;
    collect_active_atoms(rel, pos_atoms, neg_atoms);
    if (pos_atoms.empty() && neg_atoms.empty()) return nullptr;

    QGraph g;
    for (const auto& pa : pos_atoms) {
        const AtomRec& rec = atoms_[pa.atom_idx];
        uint32_t u = g.intern(rec.arg0->rep());
        uint32_t v = g.intern(rec.arg1->rep());
        if (u != v) {
            g.add_edge(u, v, 0, rec.arg0, rec.arg1, {pa.lit});
        }
    }

    auto bridge = [&](CCTerm* x, CCTerm* y, std::vector<Literal>& rs) { explain_bridge(x, y, rs); };
    std::vector<uint32_t> path;
    std::vector<Literal> reasons;

    // Negative atoms: `not R(u, v)` conflicts if `rep(u) == rep(v)` or path `rep(u) ->* rep(v)`.
    for (const auto& na : neg_atoms) {
        const AtomRec& rec = atoms_[na.atom_idx];
        CCTerm* ru = rec.arg0->rep();
        CCTerm* rv = rec.arg1->rep();
        if (ru == rv) {
            reasons.clear();
            reasons.push_back(na.lit);
            explain_bridge(rec.arg0, rec.arg1, reasons);
            return make_conflict_clause(reasons);
        }
        auto iu = g.rep_to_id.find(ru);
        auto iv = g.rep_to_id.find(rv);
        if (iu != g.rep_to_id.end() && iv != g.rep_to_id.end() &&
            g.bfs_path(iu->second, iv->second, path)) {
            reasons.clear();
            reasons.push_back(na.lit);
            collect_qpath_reasons(g, rec.arg0, rec.arg1, path, reasons, bridge);
            return make_conflict_clause(reasons);
        }
    }

    if (!full || g.edges.empty()) return nullptr;

    // Antisymmetry: merge any SCC of size >= 2!
    std::vector<uint32_t> scc_id;
    uint32_t num_sccs = g.compute_sccs(scc_id);
    std::vector<uint32_t> first_in_scc(num_sccs, UINT32_MAX);
    for (uint32_t i = 0; i < g.num_nodes(); ++i) {
        uint32_t sc = scc_id[i];
        if (first_in_scc[sc] == UINT32_MAX) {
            first_in_scc[sc] = i;
        } else {
            uint32_t j = first_in_scc[sc];
            std::vector<uint32_t> p1, p2;
            if (g.bfs_path(j, i, p1) && g.bfs_path(i, j, p2)) {
                reasons.clear();
                collect_qpath_reasons(g, g.id_to_rep[j], g.id_to_rep[i], p1, reasons, bridge);
                collect_qpath_reasons(g, g.id_to_rep[i], g.id_to_rep[j], p2, reasons, bridge);
                if (Clause* c = emit_antisym_equality(g.id_to_rep[j], g.id_to_rep[i], reasons, out_progress)) {
                    return c;
                }
            }
        }
    }

    // Reflexivity & strict-separation disequalities for interpreted domains (Bool/Int/Real/BV/DT/...):
    // For every `not R(a, b)`, every `u` reachable from `a` and every `v` reaching `b` must have `u != v`.
    if (!out_progress && is_interpreted_domain(rel.decl) && !neg_atoms.empty()) {
        const size_t n = g.num_nodes();
        for (const auto& na : neg_atoms) {
            const AtomRec& rec = atoms_[na.atom_idx];
            if (Clause* c = emit_strict_disequality(rec.arg0, rec.arg1, {na.lit}, out_progress)) return c;
            auto ia = g.rep_to_id.find(rec.arg0->rep());
            auto ib = g.rep_to_id.find(rec.arg1->rep());
            if (ia == g.rep_to_id.end() && ib == g.rep_to_id.end()) continue;
            std::vector<uint32_t> reach_a, pre_b;
            if (ia != g.rep_to_id.end()) {
                std::vector<uint8_t> vis(n, 0u);
                std::vector<uint32_t> stk{ia->second};
                vis[ia->second] = 1u;
                while (!stk.empty()) {
                    uint32_t u = stk.back(); stk.pop_back();
                    reach_a.push_back(u);
                    for (uint32_t eid : g.out[u]) {
                        uint32_t w = g.edges[eid].dst;
                        if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                    }
                }
            }
            if (ib != g.rep_to_id.end()) {
                std::vector<uint8_t> vis(n, 0u);
                std::vector<uint32_t> stk{ib->second};
                vis[ib->second] = 1u;
                while (!stk.empty()) {
                    uint32_t v = stk.back(); stk.pop_back();
                    pre_b.push_back(v);
                    for (uint32_t eid : g.in[v]) {
                        uint32_t w = g.edges[eid].src;
                        if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                    }
                }
            }
            // Also handle cases where one endpoint wasn't in positive edges (`g`).
            if (ia != g.rep_to_id.end()) {
                for (uint32_t u : reach_a) {
                    if (g.id_to_rep[u] == rec.arg1->rep() || cc_.are_disequal(g.id_to_rep[u], rec.arg1)) continue;
                    std::vector<uint32_t> pau;
                    if (g.bfs_path(ia->second, u, pau)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(g.id_to_rep[u], rec.arg1, reasons, out_progress)) return c;
                    }
                }
            }
            if (ib != g.rep_to_id.end()) {
                for (uint32_t v : pre_b) {
                    if (rec.arg0->rep() == g.id_to_rep[v] || cc_.are_disequal(rec.arg0, g.id_to_rep[v])) continue;
                    std::vector<uint32_t> pvb;
                    if (g.bfs_path(v, ib->second, pvb)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(rec.arg0, g.id_to_rep[v], reasons, out_progress)) return c;
                    }
                }
            }
            for (uint32_t u : reach_a) {
                for (uint32_t v : pre_b) {
                    if (u == v || cc_.are_disequal(g.id_to_rep[u], g.id_to_rep[v])) continue;
                    std::vector<uint32_t> pau, pvb;
                    if (g.bfs_path(ia->second, u, pau) && g.bfs_path(v, ib->second, pvb)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                        collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(g.id_to_rep[u], g.id_to_rep[v], reasons, out_progress)) return c;
                    }
                }
            }
        }
    }
    return nullptr;
}

// ---------------------------------------------------------------------------
// 2. Linear Order: partial order + total (`~R(u,v) => v < u`)
// ---------------------------------------------------------------------------
Clause* SpecialRelationsTheory::check_lo(RelState& rel, bool full, bool& out_progress) {
    std::vector<AssertedAtom> pos_atoms, neg_atoms;
    collect_active_atoms(rel, pos_atoms, neg_atoms);
    if (pos_atoms.empty() && neg_atoms.empty()) return nullptr;

    QGraph g;
    std::vector<Literal> reasons;
    auto bridge = [&](CCTerm* x, CCTerm* y, std::vector<Literal>& rs) { explain_bridge(x, y, rs); };

    for (const auto& pa : pos_atoms) {
        const AtomRec& rec = atoms_[pa.atom_idx];
        uint32_t u = g.intern(rec.arg0->rep());
        uint32_t v = g.intern(rec.arg1->rep());
        if (u != v) {
            g.add_edge(u, v, 0, rec.arg0, rec.arg1, {pa.lit});
        }
    }
    for (const auto& na : neg_atoms) {
        const AtomRec& rec = atoms_[na.atom_idx];
        CCTerm* ru = rec.arg0->rep();
        CCTerm* rv = rec.arg1->rep();
        if (ru == rv) {
            reasons.clear();
            reasons.push_back(na.lit);
            explain_bridge(rec.arg0, rec.arg1, reasons);
            return make_conflict_clause(reasons);
        }
        uint32_t u = g.intern(ru);
        uint32_t v = g.intern(rv);
        // Totality: `not R(u, v)` implies `v < u` (strict edge v -> u of weight -1)
        g.add_edge(v, u, -1, rec.arg1, rec.arg0, {na.lit});
    }

    // O(V+E) negative-cycle detection: a weight-{0,-1} graph has a negative cycle
    // iff some strict edge (src -> dst, weight -1) lies inside a single SCC!
    std::vector<uint32_t> scc_id;
    uint32_t num_sccs = g.compute_sccs(scc_id);
    std::vector<uint32_t> path;
    for (uint32_t eid = 0; eid < g.edges.size(); ++eid) {
        const QEdge& e = g.edges[eid];
        if (e.weight < 0 && scc_id[e.src] == scc_id[e.dst]) {
            if (g.bfs_path(e.dst, e.src, path)) {
                reasons = e.reasons;
                collect_qpath_reasons(g, e.orig_v, e.orig_u, path, reasons, bridge);
                return make_conflict_clause(reasons);
            }
        }
    }

    if (!full) return nullptr;

    // No strict edge lies in an SCC, so every SCC of size >= 2 is a pure weight-0 cycle => antisymmetry!
    std::vector<uint32_t> first_in_scc(num_sccs, UINT32_MAX);
    for (uint32_t i = 0; i < g.num_nodes(); ++i) {
        uint32_t sc = scc_id[i];
        if (first_in_scc[sc] == UINT32_MAX) {
            first_in_scc[sc] = i;
        } else {
            uint32_t j = first_in_scc[sc];
            std::vector<uint32_t> p1, p2;
            if (g.bfs_path(j, i, p1) && g.bfs_path(i, j, p2)) {
                reasons.clear();
                collect_qpath_reasons(g, g.id_to_rep[j], g.id_to_rep[i], p1, reasons, bridge);
                collect_qpath_reasons(g, g.id_to_rep[i], g.id_to_rep[j], p2, reasons, bridge);
                if (Clause* c = emit_antisym_equality(g.id_to_rep[j], g.id_to_rep[i], reasons, out_progress)) {
                    return c;
                }
            }
        }
    }

    // Reflexivity & strict-separation disequalities for interpreted domains (Bool/Int/Real/BV/DT/...):
    // For every `not R(a, b)`, every `u` reachable from `a` and every `v` reaching `b` must have `u != v`.
    if (!out_progress && is_interpreted_domain(rel.decl) && !neg_atoms.empty()) {
        const size_t n = g.num_nodes();
        for (const auto& na : neg_atoms) {
            const AtomRec& rec = atoms_[na.atom_idx];
            if (Clause* c = emit_strict_disequality(rec.arg0, rec.arg1, {na.lit}, out_progress)) return c;
            auto ia = g.rep_to_id.find(rec.arg0->rep());
            auto ib = g.rep_to_id.find(rec.arg1->rep());
            if (ia == g.rep_to_id.end() && ib == g.rep_to_id.end()) continue;
            std::vector<uint32_t> reach_a, pre_b;
            if (ia != g.rep_to_id.end()) {
                std::vector<uint8_t> vis(n, 0u);
                std::vector<uint32_t> stk{ia->second};
                vis[ia->second] = 1u;
                while (!stk.empty()) {
                    uint32_t u = stk.back(); stk.pop_back();
                    reach_a.push_back(u);
                    for (uint32_t eid : g.out[u]) {
                        uint32_t w = g.edges[eid].dst;
                        if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                    }
                }
            }
            if (ib != g.rep_to_id.end()) {
                std::vector<uint8_t> vis(n, 0u);
                std::vector<uint32_t> stk{ib->second};
                vis[ib->second] = 1u;
                while (!stk.empty()) {
                    uint32_t v = stk.back(); stk.pop_back();
                    pre_b.push_back(v);
                    for (uint32_t eid : g.in[v]) {
                        uint32_t w = g.edges[eid].src;
                        if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                    }
                }
            }
            // Also handle cases where one endpoint wasn't in positive edges (`g`).
            if (ia != g.rep_to_id.end()) {
                for (uint32_t u : reach_a) {
                    if (g.id_to_rep[u] == rec.arg1->rep() || cc_.are_disequal(g.id_to_rep[u], rec.arg1)) continue;
                    std::vector<uint32_t> pau;
                    if (g.bfs_path(ia->second, u, pau)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(g.id_to_rep[u], rec.arg1, reasons, out_progress)) return c;
                    }
                }
            }
            if (ib != g.rep_to_id.end()) {
                for (uint32_t v : pre_b) {
                    if (rec.arg0->rep() == g.id_to_rep[v] || cc_.are_disequal(rec.arg0, g.id_to_rep[v])) continue;
                    std::vector<uint32_t> pvb;
                    if (g.bfs_path(v, ib->second, pvb)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(rec.arg0, g.id_to_rep[v], reasons, out_progress)) return c;
                    }
                }
            }
            for (uint32_t u : reach_a) {
                for (uint32_t v : pre_b) {
                    if (u == v || cc_.are_disequal(g.id_to_rep[u], g.id_to_rep[v])) continue;
                    std::vector<uint32_t> pau, pvb;
                    if (g.bfs_path(ia->second, u, pau) && g.bfs_path(v, ib->second, pvb)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                        collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(g.id_to_rep[u], g.id_to_rep[v], reasons, out_progress)) return c;
                    }
                }
            }
        }
    }
    return nullptr;
}

// ---------------------------------------------------------------------------
// 3. Piecewise Linear Order: disjoint union of linear orders
// ---------------------------------------------------------------------------
Clause* SpecialRelationsTheory::check_plo(RelState& rel, bool full, bool& out_progress) {
    std::vector<AssertedAtom> pos_atoms, neg_atoms;
    collect_active_atoms(rel, pos_atoms, neg_atoms);
    if (pos_atoms.empty() && neg_atoms.empty()) return nullptr;

    QGraph g;
    // Undirected graph of positive edges to justify same-component comparability soundly!
    struct UndirEdge {
        uint32_t to = 0;
        CCTerm* from_orig = nullptr;
        CCTerm* to_orig = nullptr;
        Literal lit;
    };
    std::vector<std::vector<UndirEdge>> undir;
    auto ensure_undir = [&](CCTerm* rep) -> uint32_t {
        uint32_t id = g.intern(rep);
        if (undir.size() < g.num_nodes()) undir.resize(g.num_nodes());
        return id;
    };

    for (const auto& pa : pos_atoms) {
        const AtomRec& rec = atoms_[pa.atom_idx];
        uint32_t u = ensure_undir(rec.arg0->rep());
        uint32_t v = ensure_undir(rec.arg1->rep());
        if (u != v) {
            g.add_edge(u, v, 0, rec.arg0, rec.arg1, {pa.lit});
            undir[u].push_back({v, rec.arg0, rec.arg1, pa.lit});
            undir[v].push_back({u, rec.arg1, rec.arg0, pa.lit});
        }
    }

    SmallUF uf(g.num_nodes());
    for (const auto& e : g.edges) {
        uf.unite(e.src, e.dst);
    }

    std::vector<Literal> reasons;
    auto bridge = [&](CCTerm* x, CCTerm* y, std::vector<Literal>& rs) { explain_bridge(x, y, rs); };

    // Shortest undirected positive path between two nodes in the same component (sound PLO justification!)
    auto explain_same_component = [&](uint32_t start, CCTerm* start_orig,
                                      uint32_t target, CCTerm* target_orig,
                                      std::vector<Literal>& out_rs) {
        if (start == target) {
            explain_bridge(start_orig, target_orig, out_rs);
            return;
        }
        const size_t n = undir.size();
        std::vector<uint32_t> prev_n(n, UINT32_MAX);
        std::vector<size_t> prev_e(n, 0);
        std::queue<uint32_t> q;
        prev_n[start] = start;
        q.push(start);
        bool found = false;
        while (!q.empty() && !found) {
            uint32_t u = q.front();
            q.pop();
            for (size_t ei = 0; ei < undir[u].size(); ++ei) {
                uint32_t v = undir[u][ei].to;
                if (prev_n[v] == UINT32_MAX) {
                    prev_n[v] = u;
                    prev_e[v] = ei;
                    if (v == target) { found = true; break; }
                    q.push(v);
                }
            }
        }
        if (!found) return;
        std::vector<std::pair<uint32_t, size_t>> steps;
        for (uint32_t cur = target; cur != start; cur = prev_n[cur]) {
            steps.emplace_back(prev_n[cur], prev_e[cur]);
        }
        std::reverse(steps.begin(), steps.end());
        CCTerm* cur_t = start_orig;
        for (const auto& [u, ei] : steps) {
            const UndirEdge& ue = undir[u][ei];
            explain_bridge(cur_t, ue.from_orig, out_rs);
            out_rs.push_back(ue.lit);
            cur_t = ue.to_orig;
        }
        explain_bridge(cur_t, target_orig, out_rs);
    };

    for (const auto& na : neg_atoms) {
        const AtomRec& rec = atoms_[na.atom_idx];
        CCTerm* ru = rec.arg0->rep();
        CCTerm* rv = rec.arg1->rep();
        if (ru == rv) {
            reasons.clear();
            reasons.push_back(na.lit);
            explain_bridge(rec.arg0, rec.arg1, reasons);
            return make_conflict_clause(reasons);
        }
        auto iu = g.rep_to_id.find(ru);
        auto iv = g.rep_to_id.find(rv);
        if (iu != g.rep_to_id.end() && iv != g.rep_to_id.end() &&
            uf.find(iu->second) == uf.find(iv->second)) {
            // Same undirected component -> PLO forces v < u, justified by ~R(u,v) + undirected path!
            std::vector<Literal> edge_rs;
            edge_rs.push_back(na.lit);
            explain_same_component(iu->second, rec.arg0, iv->second, rec.arg1, edge_rs);
            g.add_edge(iv->second, iu->second, -1, rec.arg1, rec.arg0, std::move(edge_rs));
        }
    }

    // Same O(V+E) Tarjan SCC negative-cycle + antisymmetry check as LO!
    std::vector<uint32_t> scc_id;
    uint32_t num_sccs = g.compute_sccs(scc_id);
    std::vector<uint32_t> path;
    for (uint32_t eid = 0; eid < g.edges.size(); ++eid) {
        const QEdge& e = g.edges[eid];
        if (e.weight < 0 && scc_id[e.src] == scc_id[e.dst]) {
            if (g.bfs_path(e.dst, e.src, path)) {
                reasons = e.reasons;
                collect_qpath_reasons(g, e.orig_v, e.orig_u, path, reasons, bridge);
                return make_conflict_clause(reasons);
            }
        }
    }

    if (!full) return nullptr;

    std::vector<uint32_t> first_in_scc(num_sccs, UINT32_MAX);
    for (uint32_t i = 0; i < g.num_nodes(); ++i) {
        uint32_t sc = scc_id[i];
        if (first_in_scc[sc] == UINT32_MAX) {
            first_in_scc[sc] = i;
        } else {
            uint32_t j = first_in_scc[sc];
            std::vector<uint32_t> p1, p2;
            if (g.bfs_path(j, i, p1) && g.bfs_path(i, j, p2)) {
                reasons.clear();
                collect_qpath_reasons(g, g.id_to_rep[j], g.id_to_rep[i], p1, reasons, bridge);
                collect_qpath_reasons(g, g.id_to_rep[i], g.id_to_rep[j], p2, reasons, bridge);
                if (Clause* c = emit_antisym_equality(g.id_to_rep[j], g.id_to_rep[i], reasons, out_progress)) {
                    return c;
                }
            }
        }
    }

    // Reflexivity & strict-separation disequalities for interpreted domains (Bool/Int/Real/BV/DT/...):
    // For every `not R(a, b)`, every `u` reachable from `a` and every `v` reaching `b` must have `u != v`.
    if (!out_progress && is_interpreted_domain(rel.decl) && !neg_atoms.empty()) {
        const size_t n = g.num_nodes();
        for (const auto& na : neg_atoms) {
            const AtomRec& rec = atoms_[na.atom_idx];
            if (Clause* c = emit_strict_disequality(rec.arg0, rec.arg1, {na.lit}, out_progress)) return c;
            auto ia = g.rep_to_id.find(rec.arg0->rep());
            auto ib = g.rep_to_id.find(rec.arg1->rep());
            if (ia == g.rep_to_id.end() && ib == g.rep_to_id.end()) continue;
            std::vector<uint32_t> reach_a, pre_b;
            if (ia != g.rep_to_id.end()) {
                std::vector<uint8_t> vis(n, 0u);
                std::vector<uint32_t> stk{ia->second};
                vis[ia->second] = 1u;
                while (!stk.empty()) {
                    uint32_t u = stk.back(); stk.pop_back();
                    reach_a.push_back(u);
                    for (uint32_t eid : g.out[u]) {
                        uint32_t w = g.edges[eid].dst;
                        if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                    }
                }
            }
            if (ib != g.rep_to_id.end()) {
                std::vector<uint8_t> vis(n, 0u);
                std::vector<uint32_t> stk{ib->second};
                vis[ib->second] = 1u;
                while (!stk.empty()) {
                    uint32_t v = stk.back(); stk.pop_back();
                    pre_b.push_back(v);
                    for (uint32_t eid : g.in[v]) {
                        uint32_t w = g.edges[eid].src;
                        if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                    }
                }
            }
            // Also handle cases where one endpoint wasn't in positive edges (`g`).
            if (ia != g.rep_to_id.end()) {
                for (uint32_t u : reach_a) {
                    if (g.id_to_rep[u] == rec.arg1->rep() || cc_.are_disequal(g.id_to_rep[u], rec.arg1)) continue;
                    std::vector<uint32_t> pau;
                    if (g.bfs_path(ia->second, u, pau)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(g.id_to_rep[u], rec.arg1, reasons, out_progress)) return c;
                    }
                }
            }
            if (ib != g.rep_to_id.end()) {
                for (uint32_t v : pre_b) {
                    if (rec.arg0->rep() == g.id_to_rep[v] || cc_.are_disequal(rec.arg0, g.id_to_rep[v])) continue;
                    std::vector<uint32_t> pvb;
                    if (g.bfs_path(v, ib->second, pvb)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(rec.arg0, g.id_to_rep[v], reasons, out_progress)) return c;
                    }
                }
            }
            for (uint32_t u : reach_a) {
                for (uint32_t v : pre_b) {
                    if (u == v || cc_.are_disequal(g.id_to_rep[u], g.id_to_rep[v])) continue;
                    std::vector<uint32_t> pau, pvb;
                    if (g.bfs_path(ia->second, u, pau) && g.bfs_path(v, ib->second, pvb)) {
                        reasons.clear();
                        reasons.push_back(na.lit);
                        collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                        collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                        if (Clause* c = emit_strict_disequality(g.id_to_rep[u], g.id_to_rep[v], reasons, out_progress)) return c;
                    }
                }
            }
        }
    }
    return nullptr;
}

// ---------------------------------------------------------------------------
// 4. Tree Order: partial order + linear predecessor chains (forests)
//    R(x, z) & R(y, z) => R(x, y) | R(y, x)
// ---------------------------------------------------------------------------
Clause* SpecialRelationsTheory::check_to(RelState& rel, bool full, bool& out_progress) {
    std::vector<AssertedAtom> pos_atoms, neg_atoms;
    collect_active_atoms(rel, pos_atoms, neg_atoms);
    if (pos_atoms.empty() && neg_atoms.empty()) return nullptr;

    QGraph g;
    for (const auto& pa : pos_atoms) {
        const AtomRec& rec = atoms_[pa.atom_idx];
        uint32_t u = g.intern(rec.arg0->rep());
        uint32_t v = g.intern(rec.arg1->rep());
        if (u != v) {
            g.add_edge(u, v, 0, rec.arg0, rec.arg1, {pa.lit});
        }
    }
    for (const auto& na : neg_atoms) {
        const AtomRec& rec = atoms_[na.atom_idx];
        g.intern(rec.arg0->rep());
        g.intern(rec.arg1->rep());
    }

    auto bridge = [&](CCTerm* x, CCTerm* y, std::vector<Literal>& rs) { explain_bridge(x, y, rs); };
    std::vector<uint32_t> path;
    std::vector<Literal> reasons;

    // Fast checkpoint: only check direct negative path conflicts
    if (!full) {
        for (const auto& na : neg_atoms) {
            const AtomRec& rec = atoms_[na.atom_idx];
            uint32_t v1 = g.rep_to_id[rec.arg0->rep()];
            uint32_t v2 = g.rep_to_id[rec.arg1->rep()];
            if (g.bfs_path(v1, v2, path)) {
                reasons.clear();
                reasons.push_back(na.lit);
                collect_qpath_reasons(g, rec.arg0, rec.arg1, path, reasons, bridge);
                return make_conflict_clause(reasons);
            }
        }
        return nullptr;
    }

    // Stage 1: Z3 final_check_to fixpoint deduction:
    //   s <= v2 & s <= w & v1 <= w & !(v1 <= v2)  ==>  s <= v1
    const size_t n = g.num_nodes();
    for (bool changed = true; changed; ) {
        changed = false;
        for (const auto& na : neg_atoms) {
            const AtomRec& rec = atoms_[na.atom_idx];
            uint32_t v1 = g.rep_to_id[rec.arg0->rep()];
            uint32_t v2 = g.rep_to_id[rec.arg1->rep()];
            if (g.bfs_path(v1, v2, path)) {
                reasons.clear();
                reasons.push_back(na.lit);
                collect_qpath_reasons(g, rec.arg0, rec.arg1, path, reasons, bridge);
                return make_conflict_clause(reasons);
            }
            if (g.can_reach(v2, v1)) continue;

            // Compute succs1 = nodes reachable from v1
            std::vector<uint8_t> succs1(n, 0u);
            {
                std::vector<uint32_t> stk{v1};
                succs1[v1] = 1u;
                while (!stk.empty()) {
                    uint32_t cur = stk.back();
                    stk.pop_back();
                    for (uint32_t eid : g.out[cur]) {
                        uint32_t nxt = g.edges[eid].dst;
                        if (!succs1[nxt]) {
                            succs1[nxt] = 1u;
                            stk.push_back(nxt);
                        }
                    }
                }
            }

            // Find first node in succs1 reachable from s
            auto find_common_succ = [&](uint32_t s) -> uint32_t {
                if (succs1[s]) return s;
                std::vector<uint8_t> vis(n, 0u);
                std::queue<uint32_t> q;
                vis[s] = 1u;
                q.push(s);
                while (!q.empty()) {
                    uint32_t cur = q.front();
                    q.pop();
                    for (uint32_t eid : g.out[cur]) {
                        uint32_t nxt = g.edges[eid].dst;
                        if (succs1[nxt]) return nxt;
                        if (!vis[nxt]) {
                            vis[nxt] = 1u;
                            q.push(nxt);
                        }
                    }
                }
                return UINT32_MAX;
            };

            auto deduce_s_le_v1 = [&](uint32_t s, uint32_t w) {
                std::vector<uint32_t> p_sv2, p_sw, p_v1w;
                if (!g.bfs_path(s, v2, p_sv2) ||
                    !g.bfs_path(s, w, p_sw) ||
                    !g.bfs_path(v1, w, p_v1w)) {
                    return;
                }
                std::vector<Literal> edge_rs;
                edge_rs.push_back(na.lit);
                collect_qpath_reasons(g, g.id_to_rep[s], rec.arg1, p_sv2, edge_rs, bridge);
                collect_qpath_reasons(g, g.id_to_rep[s], g.id_to_rep[w], p_sw, edge_rs, bridge);
                collect_qpath_reasons(g, rec.arg0, g.id_to_rep[w], p_v1w, edge_rs, bridge);
                g.add_edge(s, v1, 0, g.id_to_rep[s], g.id_to_rep[v1], std::move(edge_rs));
                changed = true;
            };

            if (uint32_t w = find_common_succ(v2); w != UINT32_MAX) {
                deduce_s_le_v1(v2, w);
                continue;
            }

            // Walk predecessors of v2 top-down
            std::vector<uint8_t> preds2_vis(n, 0u);
            std::vector<uint32_t> todo{v2};
            preds2_vis[v2] = 1u;
            for (size_t i = 0; i < todo.size(); ++i) {
                uint32_t s = todo[i];
                if (i > 0) {
                    if (g.can_reach(s, v1)) continue;
                    if (uint32_t w = find_common_succ(s); w != UINT32_MAX) {
                        deduce_s_le_v1(s, w);
                        continue; // predecessors of s now reach v1 via s -> v1
                    }
                }
                for (uint32_t eid : g.in[s]) {
                    uint32_t p = g.edges[eid].src;
                    if (!preds2_vis[p]) {
                        preds2_vis[p] = 1u;
                        todo.push_back(p);
                    }
                }
            }
        }
    }

    // Stage 2: Antisymmetry SCC equality extraction on G (including deduced edges)
    std::vector<uint32_t> scc_id;
    uint32_t num_sccs = g.compute_sccs(scc_id);
    std::vector<uint32_t> first_in_scc(num_sccs, UINT32_MAX);
    bool merged_any = false;
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t sc = scc_id[i];
        if (first_in_scc[sc] == UINT32_MAX) {
            first_in_scc[sc] = i;
        } else {
            uint32_t j = first_in_scc[sc];
            std::vector<uint32_t> p1, p2;
            if (g.bfs_path(j, i, p1) && g.bfs_path(i, j, p2)) {
                reasons.clear();
                collect_qpath_reasons(g, g.id_to_rep[j], g.id_to_rep[i], p1, reasons, bridge);
                collect_qpath_reasons(g, g.id_to_rep[i], g.id_to_rep[j], p2, reasons, bridge);
                if (Clause* c = emit_antisym_equality(g.id_to_rep[j], g.id_to_rep[i], reasons, out_progress)) {
                    return c;
                }
                merged_any = true;
            }
        }
    }
    if (merged_any) return nullptr;

    // Stage 3: Build forest and verify every negative atom against it (Z3 final_check_to_model)
    if (neg_atoms.empty()) return nullptr;

    std::vector<uint32_t> f_parent, f_choice, f_lo, f_hi;
    std::vector<std::tuple<uint32_t, uint32_t, uint32_t>> f_choices;
    build_tree_forest(g, f_parent, f_choice, f_lo, f_hi, f_choices);

    auto is_ancestor = [&](uint32_t c1, uint32_t c2) -> bool {
        while (c2 != c1 && c2 != UINT32_MAX) c2 = f_parent[c2];
        return c2 == c1;
    };

    std::unordered_set<uint32_t> bad_choices;
    bool model_ok = true;
    for (const auto& na : neg_atoms) {
        const AtomRec& rec = atoms_[na.atom_idx];
        uint32_t c1 = g.rep_to_id[rec.arg0->rep()];
        uint32_t c2 = g.rep_to_id[rec.arg1->rep()];
        if (!is_ancestor(c1, c2)) continue;
        model_ok = false;
        for (uint32_t c = c2; c != c1 && c != UINT32_MAX; c = f_parent[c]) {
            if (f_choice[c] != UINT32_MAX) bad_choices.insert(f_choice[c]);
        }
    }
    if (model_ok) {
        // Propagate strict-separation disequalities for interpreted domains (Bool/Int/Real/BV/DT/...)
        if (is_interpreted_domain(rel.decl) && !neg_atoms.empty()) {
            for (const auto& na : neg_atoms) {
                const AtomRec& rec = atoms_[na.atom_idx];
                if (Clause* c = emit_strict_disequality(rec.arg0, rec.arg1, {na.lit}, out_progress)) return c;
                uint32_t ia = g.rep_to_id[rec.arg0->rep()];
                uint32_t ib = g.rep_to_id[rec.arg1->rep()];
                std::vector<uint32_t> reach_a, pre_b;
                {
                    std::vector<uint8_t> vis(n, 0u);
                    std::vector<uint32_t> stk{ia};
                    vis[ia] = 1u;
                    while (!stk.empty()) {
                        uint32_t u = stk.back(); stk.pop_back();
                        reach_a.push_back(u);
                        for (uint32_t eid : g.out[u]) {
                            uint32_t w = g.edges[eid].dst;
                            if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                        }
                    }
                }
                {
                    std::vector<uint8_t> vis(n, 0u);
                    std::vector<uint32_t> stk{ib};
                    vis[ib] = 1u;
                    while (!stk.empty()) {
                        uint32_t v = stk.back(); stk.pop_back();
                        pre_b.push_back(v);
                        for (uint32_t eid : g.in[v]) {
                            uint32_t w = g.edges[eid].src;
                            if (!vis[w]) { vis[w] = 1u; stk.push_back(w); }
                        }
                    }
                }
                for (uint32_t u : reach_a) {
                    for (uint32_t v : pre_b) {
                        if (u == v || cc_.are_disequal(g.id_to_rep[u], g.id_to_rep[v])) continue;
                        std::vector<uint32_t> pau, pvb;
                        if (g.bfs_path(ia, u, pau) && g.bfs_path(v, ib, pvb)) {
                            reasons.clear();
                            reasons.push_back(na.lit);
                            collect_qpath_reasons(g, rec.arg0, g.id_to_rep[u], pau, reasons, bridge);
                            collect_qpath_reasons(g, g.id_to_rep[v], rec.arg1, pvb, reasons, bridge);
                            if (Clause* c = emit_strict_disequality(g.id_to_rep[u], g.id_to_rep[v], reasons, out_progress)) return c;
                        }
                    }
                }
            }
        }
        return nullptr;
    }

    bool emitted_any = false;
    for (uint32_t cidx : bad_choices) {
        const auto [v1, v2, w] = f_choices[cidx];
        std::vector<uint32_t> p1, p2;
        if (!g.bfs_path(v1, w, p1) || !g.bfs_path(v2, w, p2)) continue;
        reasons.clear();
        collect_qpath_reasons(g, g.id_to_rep[v1], g.id_to_rep[w], p1, reasons, bridge);
        collect_qpath_reasons(g, g.id_to_rep[v2], g.id_to_rep[w], p2, reasons, bridge);

        Term* t1 = g.id_to_rep[v1]->flat_term();
        Term* t2 = g.id_to_rep[v2]->flat_term();
        if (!t1 || !t2) continue;

        Literal lit1 = clausifier_.to_literal(th_.term(rel.decl, t1, t2));
        Literal lit2 = clausifier_.to_literal(th_.term(rel.decl, t2, t1));
        if (lit1.is_null() || lit2.is_null()) continue;
        if (lit1.get_atom()->index_in_engine < 0) engine_.add_atom(lit1.get_atom());
        if (lit2.get_atom()->index_in_engine < 0) engine_.add_atom(lit2.get_atom());

        // If both lit1 and lit2 are already FALSE, return immediate conflict!
        if (engine_.is_false(lit1) && engine_.is_false(lit2)) {
            reasons.push_back(lit1.negate());
            reasons.push_back(lit2.negate());
            return make_conflict_clause(reasons);
        }

        // Emit valid tree axiom: `(~path(v1,w) \/ ~path(v2,w) \/ R(v1,v2) \/ R(v2,v1))`
        std::vector<Literal> cl;
        std::unordered_set<uintptr_t> seen;
        for (Literal r : reasons) {
            if (r.is_null()) continue;
            Literal nl = r.negate();
            if (seen.insert(nl.raw()).second) cl.push_back(nl);
        }
        if (seen.insert(lit1.raw()).second) cl.push_back(lit1);
        if (seen.insert(lit2.raw()).second) cl.push_back(lit2);

        // Prefer lit2 (v2 <= v1), opposite to the forest's failed choice (v1 <= v2)!
        engine_.set_preferred_sign(lit2.get_atom(), lit2.is_negated());
        std::string key = make_key_2(rel.decl, t1, t2) + "|" + std::to_string(w);
        if (emitted_to_choice_.insert(key).second) {
            emitted_to_choice_order_.push_back(std::move(key));
            engine_.add_formula_clause(std::move(cl));
        } else if (engine_.is_undecided(lit2) || engine_.is_undecided(lit1)) {
            // Even if clause already exists, suggest splitting on the undecided literal!
        }
        if (engine_.is_undecided(lit2)) pending_suggestion_ = lit2;
        else if (engine_.is_undecided(lit1)) pending_suggestion_ = lit1;
        emitted_any = true;
        out_progress = true;
    }

    if (!emitted_any) {
        hit_incomplete_ = true;
    }
    return nullptr;
}

// ---------------------------------------------------------------------------
// 5. Transitive Closure: irreflexive (non-empty path) closure R+ of base f
// ---------------------------------------------------------------------------
Clause* SpecialRelationsTheory::check_tc(RelState& rel, bool full, bool& out_progress) {
    FunctionSymbol* f = rel.tc_base;
    if (!f) return nullptr;

    std::vector<AssertedAtom> pos_atoms, neg_atoms;
    collect_active_atoms(rel, pos_atoms, neg_atoms);

    auto bridge = [&](CCTerm* x, CCTerm* y, std::vector<Literal>& rs) { explain_bridge(x, y, rs); };
    std::vector<uint32_t> path;
    std::vector<Literal> reasons;

    // 5a. Build r_graph from all TRUE CC applications of `f` (for uninterpreted/special-rel `f`)
    //     and enforce `f(a, b) => TC(f)(a, b)`.
    QGraph r_graph;
    CCTerm* true_rep = cc_.true_cc()->rep();
    const size_t num_cc_terms = cc_.all_terms().size();
    for (size_t ci = 0; ci < num_cc_terms; ++ci) {
        CCTerm* t = cc_.all_terms()[ci];
        if (!t || !t->is_app()) continue;
        CCAppTerm* app = t->as_app();
        if (app->func() != f || app->num_args() != 2) continue;
        if (app->rep() != true_rep) continue;

        CCTerm* a0 = app->args()[0];
        CCTerm* a1 = app->args()[1];
        std::vector<Literal> f_rs;
        cc_.explain_eq(app, cc_.true_cc(), f_rs);
        uint32_t u = r_graph.intern(a0->rep());
        uint32_t v = r_graph.intern(a1->rep());
        r_graph.add_edge(u, v, 0, a0, a1, f_rs);

        if (full && a0->flat_term() && a1->flat_term()) {
            Term* tc_term = th_.term(rel.decl, a0->flat_term(), a1->flat_term());
            Literal tc_lit = clausifier_.to_literal(tc_term);
            if (!tc_lit.is_null()) {
                if (tc_lit.get_atom()->index_in_engine < 0) engine_.add_atom(tc_lit.get_atom());
                if (engine_.is_false(tc_lit)) {
                    f_rs.push_back(tc_lit.negate());
                    return make_conflict_clause(f_rs);
                }
                if (engine_.is_undecided(tc_lit)) {
                    queue_propagation(tc_lit, std::move(f_rs));
                    out_progress = true;
                }
            }
        }
    }

    // 5b. Negative TC consistency (`final_check_tc_neg`):
    //     Non-empty path of positive TC(f) edges (and TRUE f edges) contradicts `not TC(f)(u, v)`.
    if (!neg_atoms.empty()) {
        QGraph tc_graph = r_graph;
        for (const auto& pa : pos_atoms) {
            const AtomRec& rec = atoms_[pa.atom_idx];
            uint32_t u = tc_graph.intern(rec.arg0->rep());
            uint32_t v = tc_graph.intern(rec.arg1->rep());
            tc_graph.add_edge(u, v, 0, rec.arg0, rec.arg1, {pa.lit});
        }
        for (const auto& na : neg_atoms) {
            const AtomRec& rec = atoms_[na.atom_idx];
            auto iu = tc_graph.rep_to_id.find(rec.arg0->rep());
            auto iv = tc_graph.rep_to_id.find(rec.arg1->rep());
            if (iu != tc_graph.rep_to_id.end() && iv != tc_graph.rep_to_id.end() &&
                tc_graph.bfs_nonempty_path(iu->second, iv->second, path)) {
                reasons.clear();
                reasons.push_back(na.lit);
                collect_qpath_reasons(tc_graph, rec.arg0, rec.arg1, path, reasons, bridge);
                return make_conflict_clause(reasons);
            }
        }
    }

    if (!full || out_progress) return nullptr;

    // 5c. If `f` itself is already transitive (PO/LO/PLO/TO/TC): `TC(f)(x, y) <=> f(x, y)`!
    if (is_transitive_rel(f)) {
        auto enforce_equiv = [&](const AssertedAtom& aa) -> Clause* {
            const AtomRec rec = atoms_[aa.atom_idx];
            Term* f_app = th_.term(f, rec.term0, rec.term1);
            Literal f_lit = clausifier_.to_literal(f_app);
            if (f_lit.is_null()) return nullptr;
            if (f_lit.get_atom()->index_in_engine < 0) engine_.add_atom(f_lit.get_atom());
            Literal want = aa.phase ? f_lit : f_lit.negate();
            if (engine_.is_false(want)) {
                return make_conflict_clause({aa.lit, want.negate()});
            }
            if (engine_.is_undecided(want)) {
                queue_propagation(want, {aa.lit});
                out_progress = true;
            }
            return nullptr;
        };
        for (const auto& pa : pos_atoms) {
            if (Clause* c = enforce_equiv(pa)) return c;
        }
        for (const auto& na : neg_atoms) {
            if (Clause* c = enforce_equiv(na)) return c;
        }
        return nullptr;
    }

    // 5d. For every negative `not TC(f)(u, v)`, enforce contrapositive `~TC(f)(u, v) => ~f(u, v)`
    //     (crucial when `f` is a defined function like `(= y (+ x 1))` or unmaterialized edge!).
    for (const auto& na : neg_atoms) {
        const AtomRec rec = atoms_[na.atom_idx];
        Term* f_app = th_.term(f, rec.term0, rec.term1);
        Literal f_lit = clausifier_.to_literal(f_app);
        if (f_lit.is_null()) continue;
        if (f_lit.get_atom()->index_in_engine < 0) engine_.add_atom(f_lit.get_atom());
        if (engine_.is_true(f_lit)) {
            return make_conflict_clause({na.lit, f_lit});
        }
        if (engine_.is_undecided(f_lit)) {
            std::string key = make_key_2(rel.decl, rec.term0, rec.term1);
            if (emitted_tc_incl_.insert(key).second) {
                emitted_tc_incl_order_.push_back(std::move(key));
                engine_.add_formula_clause({rec.pos_lit, f_lit.negate()});
            }
            queue_propagation(f_lit.negate(), {na.lit});
            out_progress = true;
        }
    }
    if (out_progress) return nullptr;

    // 5e. Positive TC witness unfolding: every asserted `TC(f)(u, v)` must have a concrete
    //     non-empty `f`-path in `r_graph`; otherwise try direct `f(u, v)` or unfold `next(u, v)`!
    for (const auto& pa : pos_atoms) {
        const AtomRec rec = atoms_[pa.atom_idx];
        auto iu = r_graph.rep_to_id.find(rec.arg0->rep());
        auto iv = r_graph.rep_to_id.find(rec.arg1->rep());
        if (iu != r_graph.rep_to_id.end() && iv != r_graph.rep_to_id.end() &&
            r_graph.bfs_nonempty_path(iu->second, iv->second, path)) {
            continue; // Already witnessed by concrete f-edges!
        }

        Term* f_app = th_.term(f, rec.term0, rec.term1);
        Literal f_lit = clausifier_.to_literal(f_app);
        if (f_lit.is_null()) continue;
        if (f_lit.get_atom()->index_in_engine < 0) engine_.add_atom(f_lit.get_atom());

        if (engine_.is_true(f_lit)) {
            uint32_t u = r_graph.intern(rec.arg0->rep());
            uint32_t v = r_graph.intern(rec.arg1->rep());
            r_graph.add_edge(u, v, 0, rec.arg0, rec.arg1, {f_lit});
            continue;
        }
        if (engine_.is_undecided(f_lit)) {
            // Try direct 1-step edge `f(u, v)` FIRST before introducing any `next` witness!
            engine_.set_preferred_sign(f_lit.get_atom(), f_lit.is_negated());
            pending_suggestion_ = f_lit;
            out_progress = true;
            return nullptr;
        }

        // `f(u, v)` is FALSE and no `f`-path exists: unfold shortest-path witness `next(u, v)`!
        FunctionSymbol* next_fn = get_or_create_next_fun(rel);
        if (next_chain_depth(rec.term0, next_fn, rec.term1) >= kMaxTcUnfoldDepth) {
            hit_incomplete_ = true;
            continue;
        }

        Term* next_t = th_.term(next_fn, rec.term0, rec.term1);
        Term* step_f = th_.term(f, rec.term0, next_t);
        Term* rest_tc = th_.term(rel.decl, next_t, rec.term1);
        Term* close_f = th_.term(f, next_t, rec.term1);

        Literal step_lit = clausifier_.to_literal(step_f);
        Literal rest_lit = clausifier_.to_literal(rest_tc);
        Literal close_lit = clausifier_.to_literal(close_f);
        if (step_lit.is_null() || rest_lit.is_null()) continue;
        if (step_lit.get_atom()->index_in_engine < 0) engine_.add_atom(step_lit.get_atom());
        if (rest_lit.get_atom()->index_in_engine < 0) engine_.add_atom(rest_lit.get_atom());
        if (!close_lit.is_null() && close_lit.get_atom()->index_in_engine < 0) {
            engine_.add_atom(close_lit.get_atom());
        }

        if (engine_.is_true(step_lit) && engine_.is_true(rest_lit)) {
            continue;
        }

        std::string key = make_key_2(rel.decl, rec.term0, rec.term1);
        if (emitted_tc_unfold_.insert(key).second) {
            emitted_tc_unfold_order_.push_back(std::move(key));
            // TC(u, v) => f(u, v) \/ f(u, next(u, v))
            engine_.add_formula_clause({pa.lit.negate(), f_lit, step_lit});
            // TC(u, v) => f(u, v) \/ TC(next(u, v), v)
            engine_.add_formula_clause({pa.lit.negate(), f_lit, rest_lit});

            // Shortest-path acyclicity axioms: next(u, v) != v, != u, != earlier next ancestors!
            auto add_diseq_axiom = [&](Term* other) {
                Term* eq_t = th_.mk_eq(next_t, other);
                if (eq_t == th_.false_term()) return;
                if (eq_t == th_.true_term()) {
                    engine_.add_formula_clause({pa.lit.negate(), f_lit});
                    return;
                }
                Literal eq_lit = clausifier_.to_literal(eq_t);
                if (!eq_lit.is_null()) {
                    if (eq_lit.get_atom()->index_in_engine < 0) engine_.add_atom(eq_lit.get_atom());
                    engine_.add_formula_clause({pa.lit.negate(), f_lit, eq_lit.negate()});
                }
            };
            add_diseq_axiom(rec.term1);
            add_diseq_axiom(rec.term0);
            Term* anc = rec.term0;
            while (anc && anc->is_application()) {
                auto* aapp = anc->as_app();
                if (aapp->function() != next_fn || aapp->num_params() != 2 || aapp->param(1) != rec.term1) break;
                anc = aapp->param(0);
                add_diseq_axiom(anc);
            }
        }

        // Bias `f(next(u, v), v)` to TRUE to close the shortest path in minimal steps!
        if (!close_lit.is_null()) {
            engine_.set_preferred_sign(close_lit.get_atom(), close_lit.is_negated());
        }
        if (engine_.is_undecided(step_lit)) pending_suggestion_ = step_lit;
        else if (engine_.is_undecided(rest_lit)) pending_suggestion_ = rest_lit;
        else if (!close_lit.is_null() && engine_.is_undecided(close_lit)) pending_suggestion_ = close_lit;
        out_progress = true;
        return nullptr;
    }

    // Soundness invariants before declaring SAT on TC(f):
    // 1. For pure uninterpreted `f`, every asserted positive TC(f)(u, v) must have a concrete
    //    finite non-empty path in `r_graph` (guards against cyclic witness chains or depth cap).
    const bool is_uf_base = f->is_uninterpreted() && !f->is_defined();
    if (!out_progress && is_uf_base) {
        for (const auto& pa : pos_atoms) {
            const AtomRec& rec = atoms_[pa.atom_idx];
            auto iu = r_graph.rep_to_id.find(rec.arg0->rep());
            auto iv = r_graph.rep_to_id.find(rec.arg1->rep());
            if (iu == r_graph.rep_to_id.end() || iv == r_graph.rep_to_id.end() ||
                !r_graph.bfs_nonempty_path(iu->second, iv->second, path)) {
                hit_incomplete_ = true;
                break;
            }
        }
    }
    // 2. For defined/interpreted non-transitive `f` (e.g. `define-fun R(x, y) := (y = x + 1)`),
    //    negative `not TC(f)(u, v)` cannot be verified SAT finitely (undecidable in general):
    //    mark incomplete rather than returning an unsound SAT!
    if (!out_progress && !neg_atoms.empty() && !is_uf_base && !is_transitive_rel(f)) {
        hit_incomplete_ = true;
    }

    return nullptr;
}

// ---------------------------------------------------------------------------
// ITheory lifecycle & CDCL(T) callbacks
// ---------------------------------------------------------------------------
Clause* SpecialRelationsTheory::start_check() {
    hit_incomplete_ = false;
    pending_suggestion_ = Literal();
    dirty_ = !atoms_.empty();
    return nullptr;
}

Clause* SpecialRelationsTheory::set_literal(Literal lit) {
    if (atoms_.empty()) return nullptr;
    if (dpll_atom_to_recs_.count(lit.get_atom())) {
        dirty_ = true;
    }
    return nullptr;
}

void SpecialRelationsTheory::backtrack_literal(Literal lit) {
    if (atoms_.empty()) return;
    if (dpll_atom_to_recs_.count(lit.get_atom())) {
        dirty_ = true;
    }
    pending_suggestion_ = Literal();
}

Clause* SpecialRelationsTheory::checkpoint() {
    if (relations_.empty()) return nullptr;
    const uint64_t ep = cc_.merge_epoch();
    if (!dirty_ && ep == last_cc_epoch_) return nullptr;

    bool dummy_prog = false;
    for (FunctionSymbol* decl : relation_order_) {
        RelState& rel = *relations_[decl];
        Clause* c = nullptr;
        switch (rel.kind) {
            case Theory::SpecialRelationKind::PartialOrder:
                c = check_po(rel, /*full=*/false, dummy_prog);
                break;
            case Theory::SpecialRelationKind::LinearOrder:
                c = check_lo(rel, /*full=*/false, dummy_prog);
                break;
            case Theory::SpecialRelationKind::PiecewiseLinearOrder:
                c = check_plo(rel, /*full=*/false, dummy_prog);
                break;
            case Theory::SpecialRelationKind::TreeOrder:
                c = check_to(rel, /*full=*/false, dummy_prog);
                break;
            case Theory::SpecialRelationKind::TransitiveClosure:
                c = check_tc(rel, /*full=*/false, dummy_prog);
                break;
            default:
                break;
        }
        if (c) return c;
    }
    return nullptr;
}

Clause* SpecialRelationsTheory::final_check() {
    if (relations_.empty()) return nullptr;
    pending_suggestion_ = Literal();

    // Note: iterate by index because check_tc/check_to may register new relations mid-loop!
    bool any_progress = false;
    for (size_t ri = 0; ri < relation_order_.size(); ++ri) {
        RelState& rel = *relations_[relation_order_[ri]];
        Clause* c = nullptr;
        switch (rel.kind) {
            case Theory::SpecialRelationKind::PartialOrder:
                c = check_po(rel, /*full=*/true, any_progress);
                break;
            case Theory::SpecialRelationKind::LinearOrder:
                c = check_lo(rel, /*full=*/true, any_progress);
                break;
            case Theory::SpecialRelationKind::PiecewiseLinearOrder:
                c = check_plo(rel, /*full=*/true, any_progress);
                break;
            case Theory::SpecialRelationKind::TreeOrder:
                c = check_to(rel, /*full=*/true, any_progress);
                break;
            case Theory::SpecialRelationKind::TransitiveClosure:
                c = check_tc(rel, /*full=*/true, any_progress);
                break;
            default:
                break;
        }
        if (c) return c;
        if (any_progress) {
            dirty_ = true;
            return nullptr;
        }
    }

    dirty_ = false;
    last_cc_epoch_ = cc_.merge_epoch();
    return nullptr;
}

Literal SpecialRelationsTheory::get_propagated_literal() {
    while (!prop_queue_.empty()) {
        PendingProp pp = std::move(prop_queue_.front());
        prop_queue_.pop_front();
        if (engine_.is_true(pp.lit)) continue;
        prop_reasons_[pp.lit] = std::move(pp.reasons);
        return pp.lit;
    }
    return Literal();
}

Clause* SpecialRelationsTheory::get_unit_clause(Literal lit) {
    auto it = prop_reasons_.find(lit);
    if (it == prop_reasons_.end()) return nullptr;
    std::vector<Literal> rs = std::move(it->second);
    prop_reasons_.erase(it);
    std::vector<Literal> cl;
    cl.reserve(rs.size() + 1);
    cl.push_back(lit);
    std::unordered_set<uintptr_t> seen{lit.raw()};
    for (Literal r : rs) {
        if (r.is_null()) continue;
        Literal nl = r.negate();
        if (seen.insert(nl.raw()).second) cl.push_back(nl);
    }
    return engine_.make_theory_clause(std::move(cl), nullptr);
}

Literal SpecialRelationsTheory::get_suggestion() {
    Literal s = pending_suggestion_;
    pending_suggestion_ = Literal();
    if (!s.is_null() && engine_.is_undecided(s)) return s;
    return Literal();
}

int SpecialRelationsTheory::check_completeness() {
    return hit_incomplete_ ? DPLLEngine::INCOMPLETE_THEORY : DPLLEngine::COMPLETE;
}

void SpecialRelationsTheory::backtrack_start() {
    prop_queue_.clear();
    prop_reasons_.clear();
    pending_suggestion_ = Literal();
    dirty_ = !atoms_.empty();
}

void SpecialRelationsTheory::backtrack_all() {
    prop_queue_.clear();
    prop_reasons_.clear();
    pending_suggestion_ = Literal();
    dirty_ = !atoms_.empty();
    last_cc_epoch_ = UINT64_MAX;
}

void SpecialRelationsTheory::push() {
    scope_marks_.push_back(ScopeMark{
        atoms_.size(),
        emitted_tc_unfold_order_.size(),
        emitted_tc_incl_order_.size(),
        emitted_to_choice_order_.size()
    });
}

void SpecialRelationsTheory::pop() {
    prop_queue_.clear();
    prop_reasons_.clear();
    pending_suggestion_ = Literal();
    model_data_.clear();
    hit_incomplete_ = false;
    last_cc_epoch_ = UINT64_MAX;

    if (scope_marks_.empty()) return;
    ScopeMark mk = scope_marks_.back();
    scope_marks_.pop_back();

    while (atoms_.size() > mk.atoms_mark) {
        const size_t idx = atoms_.size() - 1;
        const AtomRec& rec = atoms_.back();
        if (auto rit = relations_.find(rec.rel); rit != relations_.end()) {
            auto& vec = rit->second->atom_indices;
            if (!vec.empty() && vec.back() == idx) vec.pop_back();
        }
        if (auto dit = dpll_atom_to_recs_.find(rec.pos_lit.get_atom()); dit != dpll_atom_to_recs_.end()) {
            auto& vec = dit->second;
            vec.erase(std::remove(vec.begin(), vec.end(), idx), vec.end());
            if (vec.empty()) dpll_atom_to_recs_.erase(dit);
        }
        atoms_.pop_back();
    }

    while (emitted_tc_unfold_order_.size() > mk.tc_unfold_mark) {
        emitted_tc_unfold_.erase(emitted_tc_unfold_order_.back());
        emitted_tc_unfold_order_.pop_back();
    }
    while (emitted_tc_incl_order_.size() > mk.tc_incl_mark) {
        emitted_tc_incl_.erase(emitted_tc_incl_order_.back());
        emitted_tc_incl_order_.pop_back();
    }
    while (emitted_to_choice_order_.size() > mk.to_choice_mark) {
        emitted_to_choice_.erase(emitted_to_choice_order_.back());
        emitted_to_choice_order_.pop_back();
    }
    dirty_ = !atoms_.empty();
}

// ---------------------------------------------------------------------------
// Model construction & evaluation
// ---------------------------------------------------------------------------
bool SpecialRelationsTheory::is_tc_base_relation(const FunctionSymbol* fn) const noexcept {
    if (!fn) return false;
    for (FunctionSymbol* decl : relation_order_) {
        auto it = relations_.find(decl);
        if (it == relations_.end() || !it->second) continue;
        const RelState& rel = *it->second;
        if (rel.kind == Theory::SpecialRelationKind::TransitiveClosure && rel.tc_base == fn) {
            return true;
        }
    }
    return false;
}

std::vector<SpecialRelationsTheory::RelModelData> SpecialRelationsTheory::export_model_data() const {
    std::vector<RelModelData> out;
    out.reserve(relation_order_.size());
    for (FunctionSymbol* decl : relation_order_) {
        if (auto it = model_data_.find(decl); it != model_data_.end()) {
            out.push_back(it->second);
        }
    }
    return out;
}

void SpecialRelationsTheory::build_model(
    const std::unordered_map<CCTerm*, Term*>& class_vals,
    const std::unordered_map<FunctionSymbol*, std::vector<ModelFunEntry>>& fun_tables,
    const ValueEqFn& vals_equal) {

    model_data_.clear();
    if (relations_.empty()) return;

    auto get_val = [&](CCTerm* ct) -> Term* {
        if (!ct) return nullptr;
        CCTerm* r = ct->rep();
        if (auto it = class_vals.find(r); it != class_vals.end()) return it->second;
        return r->flat_term();
    };

    auto intern_val = [&](std::vector<Term*>& vals, Term* v) -> uint32_t {
        for (uint32_t i = 0; i < vals.size(); ++i) {
            if (vals_equal(vals[i], v)) return i;
        }
        uint32_t id = static_cast<uint32_t>(vals.size());
        vals.push_back(v);
        return id;
    };

    // Build order relations first (PO, LO, PLO, TO), then TC relations (which may wrap orders).
    for (int pass = 0; pass < 2; ++pass) {
        for (FunctionSymbol* decl : relation_order_) {
            RelState& rel = *relations_[decl];
            const bool is_tc = (rel.kind == Theory::SpecialRelationKind::TransitiveClosure);
            if ((pass == 0 && is_tc) || (pass == 1 && !is_tc)) continue;

            RelModelData md;
            md.decl = decl;
            md.kind = rel.kind;
            md.tc_base = rel.tc_base;

            std::vector<AssertedAtom> pos_atoms, neg_atoms;
            collect_active_atoms(rel, pos_atoms, neg_atoms);

            if (rel.kind == Theory::SpecialRelationKind::PartialOrder) {
                std::vector<std::vector<uint32_t>> adj;
                auto add_node = [&](Term* v) -> uint32_t {
                    uint32_t id = intern_val(md.values, v);
                    if (adj.size() < md.values.size()) adj.resize(md.values.size());
                    return id;
                };
                for (const auto& pa : pos_atoms) {
                    const AtomRec& rec = atoms_[pa.atom_idx];
                    Term* vu = get_val(rec.arg0);
                    Term* vv = get_val(rec.arg1);
                    if (!vu || !vv) continue;
                    uint32_t u = add_node(vu);
                    uint32_t v = add_node(vv);
                    if (u != v) adj[u].push_back(v);
                }
                const size_t n = md.values.size();
                md.reach.resize(n);
                for (uint32_t s = 0; s < n; ++s) {
                    std::vector<uint8_t> vis(n, 0u);
                    std::vector<uint32_t> stk{s};
                    vis[s] = 1u;
                    while (!stk.empty()) {
                        uint32_t u = stk.back();
                        stk.pop_back();
                        for (uint32_t w : adj[u]) {
                            if (!vis[w]) {
                                vis[w] = 1u;
                                md.reach[s].push_back(w);
                                stk.push_back(w);
                            }
                        }
                    }
                    std::sort(md.reach[s].begin(), md.reach[s].end());
                }
            } else if (rel.kind == Theory::SpecialRelationKind::LinearOrder) {
                QGraph g;
                std::unordered_map<CCTerm*, uint32_t> rep_to_val;
                for (const auto& pa : pos_atoms) {
                    const AtomRec& rec = atoms_[pa.atom_idx];
                    uint32_t u = g.intern(rec.arg0->rep());
                    uint32_t v = g.intern(rec.arg1->rep());
                    if (u != v) g.add_edge(u, v, 0, rec.arg0, rec.arg1, {});
                }
                for (const auto& na : neg_atoms) {
                    const AtomRec& rec = atoms_[na.atom_idx];
                    uint32_t u = g.intern(rec.arg0->rep());
                    uint32_t v = g.intern(rec.arg1->rep());
                    if (u != v) g.add_edge(v, u, -1, rec.arg1, rec.arg0, {});
                }
                std::vector<uint32_t> order = g.topo_order();
                md.rank.resize(g.num_nodes(), 0u);
                for (uint32_t r = 0; r < order.size(); ++r) {
                    uint32_t node = order[r];
                    Term* val = get_val(g.id_to_rep[node]);
                    if (!val) continue;
                    uint32_t vid = intern_val(md.values, val);
                    if (md.rank.size() < md.values.size()) md.rank.resize(md.values.size(), 0u);
                    md.rank[vid] = r;
                }
            } else if (rel.kind == Theory::SpecialRelationKind::PiecewiseLinearOrder) {
                QGraph g;
                for (const auto& pa : pos_atoms) {
                    const AtomRec& rec = atoms_[pa.atom_idx];
                    uint32_t u = g.intern(rec.arg0->rep());
                    uint32_t v = g.intern(rec.arg1->rep());
                    if (u != v) g.add_edge(u, v, 0, rec.arg0, rec.arg1, {});
                }
                SmallUF uf(g.num_nodes());
                for (const auto& e : g.edges) uf.unite(e.src, e.dst);
                for (const auto& na : neg_atoms) {
                    const AtomRec& rec = atoms_[na.atom_idx];
                    auto iu = g.rep_to_id.find(rec.arg0->rep());
                    auto iv = g.rep_to_id.find(rec.arg1->rep());
                    if (iu != g.rep_to_id.end() && iv != g.rep_to_id.end() &&
                        iu->second != iv->second && uf.find(iu->second) == uf.find(iv->second)) {
                        g.add_edge(iv->second, iu->second, -1, rec.arg1, rec.arg0, {});
                    }
                }
                std::vector<uint32_t> order = g.topo_order();
                for (uint32_t r = 0; r < order.size(); ++r) {
                    uint32_t node = order[r];
                    Term* val = get_val(g.id_to_rep[node]);
                    if (!val) continue;
                    uint32_t vid = intern_val(md.values, val);
                    if (md.rank.size() < md.values.size()) {
                        md.rank.resize(md.values.size(), 0u);
                        md.comp.resize(md.values.size(), 0u);
                    }
                    md.rank[vid] = r;
                    md.comp[vid] = uf.find(node);
                }
            } else if (rel.kind == Theory::SpecialRelationKind::TreeOrder) {
                QGraph g;
                for (const auto& pa : pos_atoms) {
                    const AtomRec& rec = atoms_[pa.atom_idx];
                    uint32_t u = g.intern(rec.arg0->rep());
                    uint32_t v = g.intern(rec.arg1->rep());
                    if (u != v) g.add_edge(u, v, 0, rec.arg0, rec.arg1, {});
                }
                for (const auto& na : neg_atoms) {
                    const AtomRec& rec = atoms_[na.atom_idx];
                    g.intern(rec.arg0->rep());
                    g.intern(rec.arg1->rep());
                }
                // Replay fixpoint deductions so mk_forest builds the exact same forest as final_check_to!
                const size_t n = g.num_nodes();
                for (bool changed = true; changed; ) {
                    changed = false;
                    for (const auto& na : neg_atoms) {
                        const AtomRec& rec = atoms_[na.atom_idx];
                        uint32_t v1 = g.rep_to_id[rec.arg0->rep()];
                        uint32_t v2 = g.rep_to_id[rec.arg1->rep()];
                        if (g.can_reach(v1, v2) || g.can_reach(v2, v1)) continue;
                        std::vector<uint8_t> succs1(n, 0u);
                        std::vector<uint32_t> stk{v1};
                        succs1[v1] = 1u;
                        while (!stk.empty()) {
                            uint32_t cur = stk.back(); stk.pop_back();
                            for (uint32_t eid : g.out[cur]) {
                                uint32_t nxt = g.edges[eid].dst;
                                if (!succs1[nxt]) { succs1[nxt] = 1u; stk.push_back(nxt); }
                            }
                        }
                        auto has_common = [&](uint32_t s) -> bool {
                            if (succs1[s]) return true;
                            std::vector<uint8_t> vis(n, 0u);
                            std::vector<uint32_t> q{s};
                            vis[s] = 1u;
                            while (!q.empty()) {
                                uint32_t cur = q.back(); q.pop_back();
                                for (uint32_t eid : g.out[cur]) {
                                    uint32_t nxt = g.edges[eid].dst;
                                    if (succs1[nxt]) return true;
                                    if (!vis[nxt]) { vis[nxt] = 1u; q.push_back(nxt); }
                                }
                            }
                            return false;
                        };
                        if (has_common(v2)) {
                            g.add_edge(v2, v1, 0, g.id_to_rep[v2], g.id_to_rep[v1], {});
                            changed = true;
                            continue;
                        }
                        std::vector<uint8_t> pvis(n, 0u);
                        std::vector<uint32_t> todo{v2};
                        pvis[v2] = 1u;
                        for (size_t i = 0; i < todo.size(); ++i) {
                            uint32_t s = todo[i];
                            if (i > 0) {
                                if (g.can_reach(s, v1)) continue;
                                if (has_common(s)) {
                                    g.add_edge(s, v1, 0, g.id_to_rep[s], g.id_to_rep[v1], {});
                                    changed = true;
                                    continue;
                                }
                            }
                            for (uint32_t eid : g.in[s]) {
                                uint32_t p = g.edges[eid].src;
                                if (!pvis[p]) { pvis[p] = 1u; todo.push_back(p); }
                            }
                        }
                    }
                }
                std::vector<uint32_t> fp, fc, flo, fhi;
                std::vector<std::tuple<uint32_t, uint32_t, uint32_t>> fch;
                build_tree_forest(g, fp, fc, flo, fhi, fch);
                for (uint32_t i = 0; i < n; ++i) {
                    Term* val = get_val(g.id_to_rep[i]);
                    if (!val) continue;
                    uint32_t vid = intern_val(md.values, val);
                    if (md.lo.size() < md.values.size()) {
                        md.lo.resize(md.values.size(), 0u);
                        md.hi.resize(md.values.size(), 0u);
                    }
                    md.lo[vid] = flo[i];
                    md.hi[vid] = fhi[i];
                }
            } else if (rel.kind == Theory::SpecialRelationKind::TransitiveClosure) {
                FunctionSymbol* base = rel.tc_base;
                if (base && !is_transitive_rel(base)) {
                    std::vector<std::vector<uint32_t>> adj;
                    auto add_node = [&](Term* v) -> uint32_t {
                        uint32_t id = intern_val(md.values, v);
                        if (adj.size() < md.values.size()) adj.resize(md.values.size());
                        return id;
                    };
                    // Exact table of base relation `f` from ModelBuilder's fun_tables!
                    if (auto fit = fun_tables.find(base); fit != fun_tables.end()) {
                        for (const auto& entry : fit->second) {
                            if (entry.args.size() == 2 && entry.ret == th_.true_term()) {
                                uint32_t u = add_node(entry.args[0]);
                                uint32_t v = add_node(entry.args[1]);
                                adj[u].push_back(v);
                            }
                        }
                    }
                    // For defined base relations (not in fun_tables), also include positive TC atoms!
                    if (base->is_defined()) {
                        for (const auto& pa : pos_atoms) {
                            const AtomRec& rec = atoms_[pa.atom_idx];
                            Term* vu = get_val(rec.arg0);
                            Term* vv = get_val(rec.arg1);
                            if (!vu || !vv) continue;
                            uint32_t u = add_node(vu);
                            uint32_t v = add_node(vv);
                            adj[u].push_back(v);
                        }
                    }
                    // Non-empty transitive closure R+
                    const size_t n = md.values.size();
                    md.reach.resize(n);
                    for (uint32_t s = 0; s < n; ++s) {
                        std::vector<uint8_t> vis(n, 0u);
                        std::vector<uint32_t> stk;
                        for (uint32_t w : adj[s]) {
                            if (!vis[w]) {
                                vis[w] = 1u;
                                md.reach[s].push_back(w);
                                stk.push_back(w);
                            }
                        }
                        while (!stk.empty()) {
                            uint32_t u = stk.back();
                            stk.pop_back();
                            for (uint32_t w : adj[u]) {
                                if (!vis[w]) {
                                    vis[w] = 1u;
                                    md.reach[s].push_back(w);
                                    stk.push_back(w);
                                }
                            }
                        }
                        std::sort(md.reach[s].begin(), md.reach[s].end());
                    }
                }
            }

            model_data_[decl] = std::move(md);
        }
    }
}

Term* SpecialRelationsTheory::evaluate_model(FunctionSymbol* fn, Term* va, Term* vb,
                                             const ValueEqFn& vals_equal,
                                             const BaseEvalFn& eval_base) const {
    return evaluate_model_data(th_, model_data_, fn, va, vb, vals_equal, eval_base);
}

Term* SpecialRelationsTheory::evaluate_model_data(
    Theory& th,
    const std::unordered_map<FunctionSymbol*, RelModelData>& data,
    FunctionSymbol* fn, Term* va, Term* vb,
    const ValueEqFn& vals_equal,
    const BaseEvalFn& eval_base) {
    if (!fn || !va || !vb) return th.false_term();
    auto kind = Theory::special_relation_kind(fn);

    // Transitive closure of a transitive special relation is identical to the base relation!
    if (kind == Theory::SpecialRelationKind::TransitiveClosure) {
        FunctionSymbol* base = th.get_tc_base_relation(fn);
        if (base && Theory::special_relation_kind(base) != Theory::SpecialRelationKind::None) {
            return evaluate_model_data(th, data, base, va, vb, vals_equal, eval_base);
        }
        auto it = data.find(fn);
        if (it != data.end()) {
            const RelModelData& md = it->second;
            uint32_t ia = UINT32_MAX, ib = UINT32_MAX;
            for (uint32_t i = 0; i < md.values.size(); ++i) {
                if (ia == UINT32_MAX && vals_equal(md.values[i], va)) ia = i;
                if (ib == UINT32_MAX && vals_equal(md.values[i], vb)) ib = i;
            }
            if (ia != UINT32_MAX && ib != UINT32_MAX) {
                if (std::binary_search(md.reach[ia].begin(), md.reach[ia].end(), ib)) {
                    return th.true_term();
                }
            }
        }
        // Fallback for defined base relation or unasserted TC query: check direct 1-step base(va, vb).
        if (base && eval_base) {
            if (eval_base(base, va, vb) == th.true_term()) return th.true_term();
        }
        return th.false_term();
    }

    // All 4 order relations (PO, LO, PLO, TO) are reflexive!
    if (vals_equal(va, vb)) return th.true_term();

    auto it = data.find(fn);
    if (it == data.end()) {
        // Fresh/unasserted order relation:
        // LO must still be total (canonical string tie-break); PO/PLO/TO default to identity (=).
        if (kind == Theory::SpecialRelationKind::LinearOrder) {
            return (print_term::format_term(va, false) <= print_term::format_term(vb, false))
                       ? th.true_term()
                       : th.false_term();
        }
        return th.false_term();
    }

    const RelModelData& md = it->second;
    uint32_t ia = UINT32_MAX, ib = UINT32_MAX;
    for (uint32_t i = 0; i < md.values.size(); ++i) {
        if (ia == UINT32_MAX && vals_equal(md.values[i], va)) ia = i;
        if (ib == UINT32_MAX && vals_equal(md.values[i], vb)) ib = i;
    }

    switch (kind) {
        case Theory::SpecialRelationKind::PartialOrder:
            if (ia != UINT32_MAX && ib != UINT32_MAX &&
                std::binary_search(md.reach[ia].begin(), md.reach[ia].end(), ib)) {
                return th.true_term();
            }
            return th.false_term();

        case Theory::SpecialRelationKind::LinearOrder:
            if (ia != UINT32_MAX && ib != UINT32_MAX) {
                return (md.rank[ia] <= md.rank[ib]) ? th.true_term() : th.false_term();
            }
            if (ia != UINT32_MAX) return th.true_term();  // known elements precede unknown
            if (ib != UINT32_MAX) return th.false_term();
            return (print_term::format_term(va, false) <= print_term::format_term(vb, false))
                       ? th.true_term()
                       : th.false_term();

        case Theory::SpecialRelationKind::PiecewiseLinearOrder:
            if (ia != UINT32_MAX && ib != UINT32_MAX &&
                md.comp[ia] == md.comp[ib] && md.rank[ia] <= md.rank[ib]) {
                return th.true_term();
            }
            return th.false_term();

        case Theory::SpecialRelationKind::TreeOrder:
            if (ia != UINT32_MAX && ib != UINT32_MAX &&
                md.lo[ia] <= md.lo[ib] && md.hi[ib] <= md.hi[ia]) {
                return th.true_term();
            }
            return th.false_term();

        default:
            return th.false_term();
    }
}

} // namespace helix::specrels
