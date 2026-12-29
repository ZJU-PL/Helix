#include "mcsat/weak_eq_graph.hpp"

#include <algorithm>
#include <cassert>
#include <queue>
#include <unordered_map>

namespace helix::mcsat {

WeakEqGraph::WeakEqGraph(McsatTermTable& terms, EqGraph& eq_graph)
    : terms_(terms), eq_graph_(eq_graph) {}

void WeakEqGraph::clear() {
    array_terms_.clear();
    store_terms_.clear();
    select_terms_.clear();
    const_array_terms_.clear();
    seen_arrays_.clear();
    seen_stores_.clear();
    seen_selects_.clear();
    seen_consts_.clear();
    bool_ext_emitted_.clear();
    last_clean_state_.clear();
    for (size_t& c : last_clean_counts_) c = 0;
    stat_ext_skipped_ = 0;
}

void WeakEqGraph::add_array_term(TermId pos_arr) {
    pos_arr = unsigned_term(pos_arr);
    if (!seen_arrays_.insert(pos_arr).second) return;
    array_terms_.push_back(pos_arr);
    last_clean_state_.clear();
}

void WeakEqGraph::add_store_term(TermId pos_store) {
    pos_store = unsigned_term(pos_store);
    if (!seen_stores_.insert(pos_store).second) return;
    add_array_term(pos_store);
    store_terms_.push_back(pos_store);
    const TermNode& n = terms_.node(pos_store);
    assert(n.kind == TermKind::STORE);
    add_array_term(n.children[0]);
    last_clean_state_.clear();
}

void WeakEqGraph::add_select_term(TermId pos_select) {
    pos_select = unsigned_term(pos_select);
    if (!seen_selects_.insert(pos_select).second) return;
    select_terms_.push_back(pos_select);
    const TermNode& n = terms_.node(pos_select);
    assert(n.kind == TermKind::SELECT);
    add_array_term(n.children[0]);
    if (terms_.is_array(pos_select)) {
        add_array_term(pos_select);
    }
    last_clean_state_.clear();
}

void WeakEqGraph::add_const_array_term(TermId pos_const_arr) {
    pos_const_arr = unsigned_term(pos_const_arr);
    if (!seen_consts_.insert(pos_const_arr).second) return;
    add_array_term(pos_const_arr);
    const_array_terms_.push_back(pos_const_arr);
    last_clean_state_.clear();
}

bool WeakEqGraph::is_all_assigned() const noexcept {
    if (array_terms_.empty()) return false;
    for (TermId a : array_terms_) {
        if (!eq_graph_.has_value(a)) return false;
    }
    for (TermId st : store_terms_) {
        const auto& ch = terms_.node(st).children;
        if (!eq_graph_.has_value(ch[0]) || !eq_graph_.has_value(ch[1]) || !eq_graph_.has_value(ch[2])) {
            return false;
        }
    }
    for (TermId sel : select_terms_) {
        if (!eq_graph_.has_value(sel)) return false;
        const auto& ch = terms_.node(sel).children;
        if (!eq_graph_.has_value(ch[0]) || !eq_graph_.has_value(ch[1])) return false;
    }
    for (TermId ca : const_array_terms_) {
        const auto& ch = terms_.node(ca).children;
        if (!eq_graph_.has_value(ch[0])) return false;
    }
    return true;
}

namespace {

struct StoreEdge {
    uint32_t to = 0;
    TermId store_term = kNullTerm;
    TermId idx_term = kNullTerm;
    EqNodeId idx_rep = kNullEqNode;
};

struct ElemWitness {
    bool is_const_array = false;
    TermId term = kNullTerm;       // SELECT term or CONST_ARRAY term
    TermId arr_term = kNullTerm;   // SELECT's base array, or CONST_ARRAY itself
    TermId idx_term = kNullTerm;   // SELECT's index term (unused for CONST_ARRAY)
    TermId elem_term = kNullTerm;  // SELECT itself, or CONST_ARRAY's default_val
    EqNodeId elem_rep = kNullEqNode;
    uint32_t arr_vid = 0;
};

} // namespace

bool WeakEqGraph::check_array_conflict(std::vector<TermId>& out_conflict,
                                       TrailToken& prop,
                                       PluginContext* ctx) {
    if (!is_all_assigned()) return false;

    // Fast fingerprint check: skip if exact same array/select/store/const value assignment
    // was already verified clean.
    std::vector<EqNodeId> cur_state;
    cur_state.reserve(array_terms_.size() + store_terms_.size() * 2 + select_terms_.size() * 2 +
                      const_array_terms_.size());
    for (TermId a : array_terms_) cur_state.push_back(eq_graph_.find_rep(eq_graph_.find_term_node(a)));
    for (TermId st : store_terms_) {
        const auto& ch = terms_.node(st).children;
        cur_state.push_back(eq_graph_.find_rep(eq_graph_.find_term_node(ch[1])));
        cur_state.push_back(eq_graph_.find_rep(eq_graph_.find_term_node(ch[2])));
    }
    for (TermId sel : select_terms_) {
        cur_state.push_back(eq_graph_.find_rep(eq_graph_.find_term_node(sel)));
        cur_state.push_back(eq_graph_.find_rep(eq_graph_.find_term_node(terms_.node(sel).children[1])));
    }
    for (TermId ca : const_array_terms_) {
        cur_state.push_back(eq_graph_.find_rep(eq_graph_.find_term_node(terms_.node(ca).children[0])));
    }
    if (cur_state == last_clean_state_ &&
        last_clean_counts_[0] == array_terms_.size() &&
        last_clean_counts_[1] == store_terms_.size() &&
        last_clean_counts_[2] == select_terms_.size() &&
        last_clean_counts_[3] == const_array_terms_.size()) {
        return false;
    }

    // Partition terms by array sort_id.
    struct SortBucket {
        std::vector<TermId> arrays;
        std::vector<TermId> stores;
        std::vector<TermId> selects;
        std::vector<TermId> const_arrays;
    };
    std::unordered_map<McsatSortId, SortBucket> by_sort;
    for (TermId a : array_terms_) by_sort[terms_.sort_of(a)].arrays.push_back(a);
    for (TermId st : store_terms_) by_sort[terms_.sort_of(st)].stores.push_back(st);
    for (TermId sel : select_terms_) {
        const TermId base = terms_.node(sel).children[0];
        by_sort[terms_.sort_of(base)].selects.push_back(sel);
    }
    for (TermId ca : const_array_terms_) by_sort[terms_.sort_of(ca)].const_arrays.push_back(ca);

    for (auto& [arr_sort, bucket] : by_sort) {
        // Map distinct array EqGraph value representatives to dense vertex IDs 0..V-1.
        std::unordered_map<EqNodeId, uint32_t> rep_to_vid;
        std::vector<TermId> witness; // canonical array term per vertex
        for (TermId a : bucket.arrays) {
            const EqNodeId r = eq_graph_.find_rep(eq_graph_.find_term_node(a));
            if (rep_to_vid.find(r) == rep_to_vid.end()) {
                const uint32_t vid = static_cast<uint32_t>(witness.size());
                rep_to_vid.emplace(r, vid);
                witness.push_back(a);
            }
        }
        const uint32_t V = static_cast<uint32_t>(witness.size());
        if (V == 0) continue;

        auto vid_of = [&](TermId a) -> uint32_t {
            return rep_to_vid.at(eq_graph_.find_rep(eq_graph_.find_term_node(a)));
        };

        // Build undirected store multigraph G = (V, E).
        std::vector<std::vector<StoreEdge>> adj(V);
        for (TermId st : bucket.stores) {
            const auto& ch = terms_.node(st).children;
            const uint32_t u = vid_of(st);
            const uint32_t w = vid_of(ch[0]);
            if (u == w) continue; // self-loop store already handled via ROW1 + EqGraph congruence
            const TermId idx_t = ch[1];
            const EqNodeId idx_rep = eq_graph_.find_rep(eq_graph_.find_term_node(idx_t));
            adj[u].push_back(StoreEdge{w, st, idx_t, idx_rep});
            adj[w].push_back(StoreEdge{u, st, idx_t, idx_rep});
        }

        // Compute primary connected components (unrestricted weak equivalence).
        std::vector<uint32_t> prim_comp(V, UINT32_MAX);
        uint32_t num_prim_comps = 0;
        std::vector<uint32_t> q;
        q.reserve(V);
        for (uint32_t s = 0; s < V; ++s) {
            if (prim_comp[s] != UINT32_MAX) continue;
            const uint32_t cid = num_prim_comps++;
            prim_comp[s] = cid;
            q.clear();
            q.push_back(s);
            for (size_t head = 0; head < q.size(); ++head) {
                const uint32_t u = q[head];
                for (const StoreEdge& e : adj[u]) {
                    if (prim_comp[e.to] == UINT32_MAX) {
                        prim_comp[e.to] = cid;
                        q.push_back(e.to);
                    }
                }
            }
        }

        // Lazy cache of connected components in G \ {edges with idx_rep == avoid_rep}.
        std::unordered_map<EqNodeId, std::vector<uint32_t>> comp_at_cache;
        auto get_comp_at = [&](EqNodeId avoid_rep) -> const std::vector<uint32_t>& {
            auto it = comp_at_cache.find(avoid_rep);
            if (it != comp_at_cache.end()) return it->second;
            std::vector<uint32_t> comp(V, UINT32_MAX);
            uint32_t next_c = 0;
            for (uint32_t s = 0; s < V; ++s) {
                if (comp[s] != UINT32_MAX) continue;
                const uint32_t cid = next_c++;
                comp[s] = cid;
                q.clear();
                q.push_back(s);
                for (size_t head = 0; head < q.size(); ++head) {
                    const uint32_t u = q[head];
                    for (const StoreEdge& e : adj[u]) {
                        if (e.idx_rep == avoid_rep) continue;
                        if (comp[e.to] == UINT32_MAX) {
                            comp[e.to] = cid;
                            q.push_back(e.to);
                        }
                    }
                }
            }
            return comp_at_cache.emplace(avoid_rep, std::move(comp)).first->second;
        };

        // Shortest-path BFS in G (avoiding `avoid_rep` if != kNullEqNode).
        auto find_shortest_path = [&](uint32_t src, uint32_t dst, EqNodeId avoid_rep,
                                      std::vector<TermId>& out_store_edges) -> bool {
            out_store_edges.clear();
            if (src == dst) return true;
            std::vector<uint32_t> prev_v(V, UINT32_MAX);
            std::vector<TermId> prev_st(V, kNullTerm);
            prev_v[src] = src;
            q.clear();
            q.push_back(src);
            bool found = false;
            for (size_t head = 0; head < q.size() && !found; ++head) {
                const uint32_t u = q[head];
                for (const StoreEdge& e : adj[u]) {
                    if (avoid_rep != kNullEqNode && e.idx_rep == avoid_rep) continue;
                    if (prev_v[e.to] != UINT32_MAX) continue;
                    prev_v[e.to] = u;
                    prev_st[e.to] = e.store_term;
                    if (e.to == dst) {
                        found = true;
                        break;
                    }
                    q.push_back(e.to);
                }
            }
            if (!found) return false;
            for (uint32_t cur = dst; cur != src; cur = prev_v[cur]) {
                out_store_edges.push_back(prev_st[cur]);
            }
            std::reverse(out_store_edges.begin(), out_store_edges.end());
            return true;
        };

        // Emit EqGraph proof literals for a weak path (and index disequalities if `avoid_idx_term != kNullTerm`).
        auto explain_weak_path = [&](TermId arr1, TermId arr2,
                                     const std::vector<TermId>& store_edges,
                                     TermId avoid_idx_term) {
            TermId cur = arr1;
            for (TermId st : store_edges) {
                const auto& ch = terms_.node(st).children;
                const TermId base = ch[0];
                const TermId idx = ch[1];
                if (eq_graph_.are_equal(cur, base)) {
                    eq_graph_.explain_eq_terms(cur, base, out_conflict);
                    cur = st;
                } else {
                    assert(eq_graph_.are_equal(cur, st));
                    eq_graph_.explain_eq_terms(cur, st, out_conflict);
                    cur = base;
                }
                if (avoid_idx_term != kNullTerm) {
                    eq_graph_.explain_diseq_terms(idx, avoid_idx_term, out_conflict);
                }
            }
            eq_graph_.explain_eq_terms(cur, arr2, out_conflict);
        };

        // Group selects by index value rep.
        std::unordered_map<EqNodeId, std::vector<TermId>> selects_by_idx;
        for (TermId sel : bucket.selects) {
            const TermId idx = terms_.node(sel).children[1];
            const EqNodeId idx_rep = eq_graph_.find_rep(eq_graph_.find_term_node(idx));
            selects_by_idx[idx_rep].push_back(sel);
        }

        // === 1. ROW2: two selects at equal index in the same i-weak component with different values ===
        for (const auto& [idx_rep, sels] : selects_by_idx) {
            if (sels.size() < 2) continue;
            const auto& comp = get_comp_at(idx_rep);
            // Map component -> first seen select (with its element value rep).
            std::unordered_map<uint32_t, std::pair<TermId, EqNodeId>> comp_first;
            for (TermId sel : sels) {
                const TermId arr = terms_.node(sel).children[0];
                const uint32_t cid = comp[vid_of(arr)];
                const EqNodeId val_rep = eq_graph_.find_rep(eq_graph_.find_term_node(sel));
                auto it = comp_first.find(cid);
                if (it == comp_first.end()) {
                    comp_first.emplace(cid, std::make_pair(sel, val_rep));
                } else if (it->second.second != val_rep) {
                    const TermId s1 = it->second.first;
                    const TermId s2 = sel;
                    const TermId a1 = terms_.node(s1).children[0];
                    const TermId i1 = terms_.node(s1).children[1];
                    const TermId a2 = terms_.node(s2).children[0];
                    const TermId i2 = terms_.node(s2).children[1];

                    std::vector<TermId> path;
                    const bool ok = find_shortest_path(vid_of(a1), vid_of(a2), idx_rep, path);
                    assert(ok);
                    (void)ok;

                    explain_weak_path(a1, a2, path, i1);
                    eq_graph_.explain_eq_terms(i1, i2, out_conflict);
                    eq_graph_.explain_diseq_terms(s1, s2, out_conflict);
                    last_clean_state_.clear();
                    return true;
                }
            }
        }

        // === 2. ROW_CONST: select(a, i) i-weakly-equivalent to const_array(d) with val(s) != val(d) ===
        // Also catches const_array(d1) == const_array(d2) with d1 != d2 (valid for ALL sorts since every sort is non-empty).
        if (bucket.const_arrays.size() >= 2) {
            std::unordered_map<uint32_t, std::pair<TermId, EqNodeId>> vid_const;
            for (TermId ca : bucket.const_arrays) {
                const uint32_t v = vid_of(ca);
                const TermId dv = terms_.node(ca).children[0];
                const EqNodeId dv_rep = eq_graph_.find_rep(eq_graph_.find_term_node(dv));
                auto it = vid_const.find(v);
                if (it == vid_const.end()) {
                    vid_const.emplace(v, std::make_pair(ca, dv_rep));
                } else if (it->second.second != dv_rep) {
                    const TermId ca1 = it->second.first;
                    const TermId d1 = terms_.node(ca1).children[0];
                    eq_graph_.explain_eq_terms(ca1, ca, out_conflict);
                    eq_graph_.explain_diseq_terms(d1, dv, out_conflict);
                    last_clean_state_.clear();
                    return true;
                }
            }

            // Two const_arrays with different defaults connected by finitely many stores
            // over an infinite index sort -> impossible (disagree at any untouched index).
            auto is_guaranteed_infinite = [&](auto&& self, McsatSortId sid) -> bool {
                if (sid == kIntSort || sid == kRealSort) return true;
                const auto& si = terms_.sort_info(sid);
                if (si.kind == VarType::ARRAY) {
                    if (self(self, si.elem_sort)) return true;
                    if (self(self, si.idx_sort) && si.elem_sort == kBoolSort) return true;
                }
                return false;
            };
            const McsatSortId idx_sort = terms_.sort_info(arr_sort).idx_sort;
            if (is_guaranteed_infinite(is_guaranteed_infinite, idx_sort)) {
                std::unordered_map<uint32_t, TermId> comp_to_ca;
                for (TermId ca : bucket.const_arrays) {
                    const uint32_t cid = prim_comp[vid_of(ca)];
                    auto it = comp_to_ca.find(cid);
                    if (it == comp_to_ca.end()) {
                        comp_to_ca.emplace(cid, ca);
                    } else {
                        const TermId ca1 = it->second;
                        const TermId d1 = terms_.node(ca1).children[0];
                        const TermId d2 = terms_.node(ca).children[0];
                        const EqNodeId r1 = eq_graph_.find_rep(eq_graph_.find_term_node(d1));
                        const EqNodeId r2 = eq_graph_.find_rep(eq_graph_.find_term_node(d2));
                        if (r1 != r2) {
                            std::vector<TermId> path;
                            const bool ok = find_shortest_path(vid_of(ca1), vid_of(ca), kNullEqNode, path);
                            assert(ok);
                            (void)ok;
                            explain_weak_path(ca1, ca, path, kNullTerm);
                            eq_graph_.explain_diseq_terms(d1, d2, out_conflict);
                            last_clean_state_.clear();
                            return true;
                        }
                    }
                }
            }
        }
        if (!bucket.const_arrays.empty() && !bucket.selects.empty()) {
            for (const auto& [idx_rep, sels] : selects_by_idx) {
                const auto& comp = get_comp_at(idx_rep);
                // Map i-weak component -> (const_array term, default_val rep).
                std::unordered_map<uint32_t, std::pair<TermId, EqNodeId>> comp_const;
                for (TermId ca : bucket.const_arrays) {
                    const uint32_t cid = comp[vid_of(ca)];
                    const TermId dv = terms_.node(ca).children[0];
                    const EqNodeId dv_rep = eq_graph_.find_rep(eq_graph_.find_term_node(dv));
                    auto it = comp_const.find(cid);
                    if (it == comp_const.end()) {
                        comp_const.emplace(cid, std::make_pair(ca, dv_rep));
                    } else if (it->second.second != dv_rep) {
                        // Two const arrays in the SAME i-weak component with different defaults!
                        // Direct conflict via weak path avoiding i? Wait: they agree at i, so d1 == d2!
                        const TermId ca1 = it->second.first;
                        const TermId ca2 = ca;
                        const TermId d1 = terms_.node(ca1).children[0];
                        const TermId d2 = terms_.node(ca2).children[0];
                        const TermId i_witness = terms_.node(sels[0]).children[1];
                        std::vector<TermId> path;
                        const bool ok = find_shortest_path(vid_of(ca1), vid_of(ca2), idx_rep, path);
                        assert(ok);
                        (void)ok;
                        explain_weak_path(ca1, ca2, path, i_witness);
                        eq_graph_.explain_diseq_terms(d1, d2, out_conflict);
                        last_clean_state_.clear();
                        return true;
                    }
                }
                for (TermId sel : sels) {
                    const TermId arr = terms_.node(sel).children[0];
                    const uint32_t cid = comp[vid_of(arr)];
                    auto cit = comp_const.find(cid);
                    if (cit == comp_const.end()) continue;
                    const EqNodeId s_rep = eq_graph_.find_rep(eq_graph_.find_term_node(sel));
                    if (s_rep != cit->second.second) {
                        const TermId ca = cit->second.first;
                        const TermId dv = terms_.node(ca).children[0];
                        const TermId i_t = terms_.node(sel).children[1];
                        std::vector<TermId> path;
                        const bool ok = find_shortest_path(vid_of(arr), vid_of(ca), idx_rep, path);
                        assert(ok);
                        (void)ok;
                        explain_weak_path(arr, ca, path, i_t);
                        eq_graph_.explain_diseq_terms(sel, dv, out_conflict);
                        last_clean_state_.clear();
                        return true;
                    }
                }
            }
        }

        // Helper: for an index value `k_rep`, build component -> ElemWitness map (from selects & const_arrays).
        // Because ROW2 and ROW_CONST already passed, every component has at most one consistent elem_rep!
        std::unordered_map<EqNodeId, std::unordered_map<uint32_t, ElemWitness>> witness_at_cache;
        auto get_witnesses_at = [&](EqNodeId k_rep)
            -> const std::unordered_map<uint32_t, ElemWitness>& {
            auto it = witness_at_cache.find(k_rep);
            if (it != witness_at_cache.end()) return it->second;
            const auto& comp = get_comp_at(k_rep);
            std::unordered_map<uint32_t, ElemWitness> wmap;
            if (auto sit = selects_by_idx.find(k_rep); sit != selects_by_idx.end()) {
                for (TermId sel : sit->second) {
                    const TermId arr = terms_.node(sel).children[0];
                    const TermId idx = terms_.node(sel).children[1];
                    const uint32_t avid = vid_of(arr);
                    const uint32_t cid = comp[avid];
                    if (wmap.find(cid) == wmap.end()) {
                        const EqNodeId er = eq_graph_.find_rep(eq_graph_.find_term_node(sel));
                        wmap.emplace(cid, ElemWitness{false, sel, arr, idx, sel, er, avid});
                    }
                }
            }
            for (TermId ca : bucket.const_arrays) {
                const uint32_t avid = vid_of(ca);
                const uint32_t cid = comp[avid];
                if (wmap.find(cid) == wmap.end()) {
                    const TermId dv = terms_.node(ca).children[0];
                    const EqNodeId er = eq_graph_.find_rep(eq_graph_.find_term_node(dv));
                    wmap.emplace(cid, ElemWitness{true, ca, ca, kNullTerm, dv, er, avid});
                }
            }
            return witness_at_cache.emplace(k_rep, std::move(wmap)).first->second;
        };

        // Check weak congruence of vertices `v1` and `v2` at index `k_rep`.
        auto is_weakly_congruent_at = [&](uint32_t v1, uint32_t v2, EqNodeId k_rep) -> bool {
            const auto& comp = get_comp_at(k_rep);
            if (comp[v1] == comp[v2]) return true;
            const auto& wmap = get_witnesses_at(k_rep);
            auto it1 = wmap.find(comp[v1]);
            if (it1 == wmap.end()) return false;
            auto it2 = wmap.find(comp[v2]);
            if (it2 == wmap.end()) return false;
            return it1->second.elem_rep == it2->second.elem_rep;
        };

        // Emit weak-congruence proof for `(v1, v2)` at `(k_rep, k_term)`.
        auto explain_weak_congruence_at = [&](uint32_t v1, uint32_t v2,
                                              EqNodeId k_rep, TermId k_term) {
            const auto& comp = get_comp_at(k_rep);
            if (comp[v1] == comp[v2]) {
                std::vector<TermId> path;
                const bool ok = find_shortest_path(v1, v2, k_rep, path);
                assert(ok);
                (void)ok;
                explain_weak_path(witness[v1], witness[v2], path, k_term);
                return;
            }
            const auto& wmap = get_witnesses_at(k_rep);
            const ElemWitness& w1 = wmap.at(comp[v1]);
            const ElemWitness& w2 = wmap.at(comp[v2]);
            assert(w1.elem_rep == w2.elem_rep);

            std::vector<TermId> p1;
            bool ok1 = find_shortest_path(v1, w1.arr_vid, k_rep, p1);
            assert(ok1);
            (void)ok1;
            explain_weak_path(witness[v1], w1.arr_term, p1, k_term);
            if (!w1.is_const_array) {
                eq_graph_.explain_eq_terms(w1.idx_term, k_term, out_conflict);
            }

            std::vector<TermId> p2;
            bool ok2 = find_shortest_path(v2, w2.arr_vid, k_rep, p2);
            assert(ok2);
            (void)ok2;
            explain_weak_path(witness[v2], w2.arr_term, p2, k_term);
            if (!w2.is_const_array) {
                eq_graph_.explain_eq_terms(w2.idx_term, k_term, out_conflict);
            }

            eq_graph_.explain_eq_terms(w1.elem_term, w2.elem_term, out_conflict);
        };

        // Skip extensionality passes (EXT / EXT_CONST / EXT_BOOL) when this array sort is
        // NOT equality-sensitive under current obligations & assumptions (ROW1/ROW2/ROW_CONST
        // above already checked every read-over-write consistency constraint!).
        if (ctx != nullptr && !ctx->type_is_equality_sensitive(arr_sort)) {
            if (V >= 2) ++stat_ext_skipped_;
            continue;
        }

        // === 3. EXT: distinct arrays in the SAME primary weak-equivalence component ===
        if (V >= 2) {
            std::vector<std::vector<uint32_t>> comp_verts(num_prim_comps);
            for (uint32_t v = 0; v < V; ++v) comp_verts[prim_comp[v]].push_back(v);

            for (uint32_t cid = 0; cid < num_prim_comps; ++cid) {
                const auto& verts = comp_verts[cid];
                if (verts.size() < 2) continue;

                for (size_t i = 0; i < verts.size(); ++i) {
                    for (size_t j = i + 1; j < verts.size(); ++j) {
                        const uint32_t v1 = verts[i];
                        const uint32_t v2 = verts[j];
                        std::vector<TermId> prim_path;
                        const bool ok = find_shortest_path(v1, v2, kNullEqNode, prim_path);
                        assert(ok);
                        (void)ok;

                        // Collect unique store index values along prim_path.
                        std::vector<std::pair<EqNodeId, TermId>> diff_indices;
                        std::unordered_set<EqNodeId> seen_k;
                        for (TermId st : prim_path) {
                            const TermId idx = terms_.node(st).children[1];
                            const EqNodeId kr = eq_graph_.find_rep(eq_graph_.find_term_node(idx));
                            if (seen_k.insert(kr).second) {
                                diff_indices.emplace_back(kr, idx);
                            }
                        }

                        bool all_congruent = true;
                        for (const auto& [kr, kt] : diff_indices) {
                            if (!is_weakly_congruent_at(v1, v2, kr)) {
                                all_congruent = false;
                                break;
                            }
                        }
                        if (all_congruent) {
                            eq_graph_.explain_diseq_terms(witness[v1], witness[v2], out_conflict);
                            explain_weak_path(witness[v1], witness[v2], prim_path, kNullTerm);
                            for (const auto& [kr, kt] : diff_indices) {
                                explain_weak_congruence_at(v1, v2, kr, kt);
                            }
                            last_clean_state_.clear();
                            return true;
                        }
                    }
                }
            }
        }

        // === 4. EXT_CONST: distinct arrays in DIFFERENT components both linked to const_arrays ===
        //        with equal default values (also catches const(d1) != const(d2) when d1 == d2!).
        if (bucket.const_arrays.size() >= 2) {
            std::unordered_map<uint32_t, TermId> comp_to_ca;
            for (TermId ca : bucket.const_arrays) {
                const uint32_t cid = prim_comp[vid_of(ca)];
                comp_to_ca.emplace(cid, ca);
            }

            // Across DIFFERENT primary components whose const_arrays share the same default value:
            std::vector<std::vector<uint32_t>> comp_verts(num_prim_comps);
            for (uint32_t v = 0; v < V; ++v) comp_verts[prim_comp[v]].push_back(v);

            std::unordered_map<EqNodeId, std::vector<std::pair<uint32_t, TermId>>> comps_by_def;
            for (const auto& [cid, ca] : comp_to_ca) {
                const TermId dv = terms_.node(ca).children[0];
                const EqNodeId dr = eq_graph_.find_rep(eq_graph_.find_term_node(dv));
                comps_by_def[dr].emplace_back(cid, ca);
            }

            for (const auto& [dr, clist] : comps_by_def) {
                if (clist.size() < 2) continue;
                for (size_t a = 0; a < clist.size(); ++a) {
                    for (size_t b = a + 1; b < clist.size(); ++b) {
                        const uint32_t c1 = clist[a].first;
                        const TermId ca1 = clist[a].second;
                        const uint32_t c2 = clist[b].first;
                        const TermId ca2 = clist[b].second;
                        const uint32_t ca1_vid = vid_of(ca1);
                        const uint32_t ca2_vid = vid_of(ca2);

                        for (uint32_t v1 : comp_verts[c1]) {
                            std::vector<TermId> p1;
                            const bool ok1 = find_shortest_path(v1, ca1_vid, kNullEqNode, p1);
                            assert(ok1);
                            (void)ok1;

                            for (uint32_t v2 : comp_verts[c2]) {
                                std::vector<TermId> p2;
                                const bool ok2 = find_shortest_path(v2, ca2_vid, kNullEqNode, p2);
                                assert(ok2);
                                (void)ok2;

                                std::vector<std::pair<EqNodeId, TermId>> diff_indices;
                                std::unordered_set<EqNodeId> seen_k;
                                for (TermId st : p1) {
                                    const TermId idx = terms_.node(st).children[1];
                                    const EqNodeId kr = eq_graph_.find_rep(eq_graph_.find_term_node(idx));
                                    if (seen_k.insert(kr).second) diff_indices.emplace_back(kr, idx);
                                }
                                for (TermId st : p2) {
                                    const TermId idx = terms_.node(st).children[1];
                                    const EqNodeId kr = eq_graph_.find_rep(eq_graph_.find_term_node(idx));
                                    if (seen_k.insert(kr).second) diff_indices.emplace_back(kr, idx);
                                }

                                bool all_congruent = true;
                                for (const auto& [kr, kt] : diff_indices) {
                                    if (!is_weakly_congruent_at(v1, v2, kr)) {
                                        all_congruent = false;
                                        break;
                                    }
                                }
                                if (all_congruent) {
                                    eq_graph_.explain_diseq_terms(witness[v1], witness[v2], out_conflict);
                                    explain_weak_path(witness[v1], ca1, p1, kNullTerm);
                                    explain_weak_path(witness[v2], ca2, p2, kNullTerm);
                                    eq_graph_.explain_eq_terms(terms_.node(ca1).children[0],
                                                               terms_.node(ca2).children[0],
                                                               out_conflict);
                                    for (const auto& [kr, kt] : diff_indices) {
                                        explain_weak_congruence_at(v1, v2, kr, kt);
                                    }
                                    last_clean_state_.clear();
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }

        // === 5. EXT_BOOL: complete finite-domain extensionality for Bool-indexed arrays ===
        if (terms_.sort_info(arr_sort).idx_sort == kBoolSort && V >= 2) {
            const EqNodeId true_rep = eq_graph_.find_rep(eq_graph_.find_term_node(kTrueTerm));
            const EqNodeId false_rep = eq_graph_.find_rep(eq_graph_.find_term_node(kFalseTerm));

            for (uint32_t v1 = 0; v1 < V; ++v1) {
                for (uint32_t v2 = v1 + 1; v2 < V; ++v2) {
                    if (is_weakly_congruent_at(v1, v2, true_rep) &&
                        is_weakly_congruent_at(v1, v2, false_rep)) {
                        eq_graph_.explain_diseq_terms(witness[v1], witness[v2], out_conflict);
                        explain_weak_congruence_at(v1, v2, true_rep, kTrueTerm);
                        explain_weak_congruence_at(v1, v2, false_rep, kFalseTerm);
                        last_clean_state_.clear();
                        return true;
                    }
                }
            }

            // If no direct conflict yet, lazily emit 2-element extensionality lemma for one pair.
            for (uint32_t v1 = 0; v1 < V; ++v1) {
                for (uint32_t v2 = v1 + 1; v2 < V; ++v2) {
                    TermId a = witness[v1];
                    TermId b = witness[v2];
                    if (a > b) std::swap(a, b);
                    const uint64_t pair_key =
                        (static_cast<uint64_t>(static_cast<uint32_t>(a)) << 32) |
                        static_cast<uint64_t>(static_cast<uint32_t>(b));
                    if (bool_ext_emitted_.insert(pair_key).second) {
                        const TermId eq_ab = terms_.mk_term_eq(a, b);
                        const TermId sa_t = terms_.mk_select(a, kTrueTerm);
                        const TermId sb_t = terms_.mk_select(b, kTrueTerm);
                        const TermId sa_f = terms_.mk_select(a, kFalseTerm);
                        const TermId sb_f = terms_.mk_select(b, kFalseTerm);
                        const TermId lem = terms_.mk_or({
                            eq_ab,
                            negate_term(terms_.mk_any_eq(sa_t, sb_t)),
                            negate_term(terms_.mk_any_eq(sa_f, sb_f)),
                        });
                        prop.lemma(lem);
                        last_clean_state_.clear();
                        return false;
                    }
                }
            }
        }

        // === 6. EXT_FF: finite-domain extensionality for small FiniteField-indexed arrays ===
        const McsatSortId idx_sort_id = terms_.sort_info(arr_sort).idx_sort;
        const McsatSortInfo& idx_sort_info = terms_.sort_info(idx_sort_id);
        if (idx_sort_info.kind == VarType::FF && V >= 2 && idx_sort_info.ff_order.fits_u64()) {
            const uint64_t card = idx_sort_info.ff_order.to_u64();
            if (card >= 2 && card <= 256) {
                std::unordered_map<uint64_t, std::pair<EqNodeId, TermId>> ff_idx_map;
                auto record_ff_idx = [&](TermId idx_t) {
                    if (!eq_graph_.has_value(idx_t)) return;
                    const McsatValue& iv = eq_graph_.get_value(idx_t);
                    if (!iv.is_integer()) return;
                    const BigInt b = iv.to_bigint();
                    if (b.is_negative() || b >= idx_sort_info.ff_order || !b.fits_u64()) return;
                    const EqNodeId n = eq_graph_.find_term_node(idx_t);
                    if (n == kNullEqNode) return;
                    ff_idx_map.emplace(b.to_u64(), std::pair{eq_graph_.find_rep(n), idx_t});
                };
                for (TermId sel : bucket.selects) record_ff_idx(terms_.node(sel).children[1]);
                for (TermId st : bucket.stores) record_ff_idx(terms_.node(st).children[1]);

                if (ff_idx_map.size() == card) {
                    std::vector<std::pair<EqNodeId, TermId>> ff_elems;
                    ff_elems.reserve(static_cast<size_t>(card));
                    for (uint64_t i = 0; i < card; ++i) {
                        ff_elems.push_back(ff_idx_map.at(i));
                    }
                    for (uint32_t v1 = 0; v1 < V; ++v1) {
                        for (uint32_t v2 = v1 + 1; v2 < V; ++v2) {
                            bool all_eq = true;
                            for (const auto& [k_rep, _] : ff_elems) {
                                if (!is_weakly_congruent_at(v1, v2, k_rep)) {
                                    all_eq = false;
                                    break;
                                }
                            }
                            if (all_eq) {
                                eq_graph_.explain_diseq_terms(witness[v1], witness[v2], out_conflict);
                                for (const auto& [k_rep, k_term] : ff_elems) {
                                    explain_weak_congruence_at(v1, v2, k_rep, k_term);
                                }
                                last_clean_state_.clear();
                                return true;
                            }
                        }
                    }
                }

                // Lazily emit complete finite-domain extensionality lemma for small prime fields.
                if (card <= 16) {
                    for (uint32_t v1 = 0; v1 < V; ++v1) {
                        for (uint32_t v2 = v1 + 1; v2 < V; ++v2) {
                            TermId a = witness[v1];
                            TermId b = witness[v2];
                            if (a > b) std::swap(a, b);
                            const uint64_t pair_key =
                                (static_cast<uint64_t>(static_cast<uint32_t>(a)) << 32) |
                                static_cast<uint64_t>(static_cast<uint32_t>(b));
                            if (bool_ext_emitted_.insert(pair_key).second) {
                                std::vector<TermId> lits;
                                lits.reserve(static_cast<size_t>(card) + 1);
                                lits.push_back(terms_.mk_term_eq(a, b));
                                for (uint64_t i = 0; i < card; ++i) {
                                    const TermId kt = terms_.mk_ff_const(BigInt(i), idx_sort_id);
                                    const TermId sa = terms_.mk_select(a, kt);
                                    const TermId sb = terms_.mk_select(b, kt);
                                    lits.push_back(negate_term(terms_.mk_any_eq(sa, sb)));
                                }
                                prop.lemma(terms_.mk_or(lits));
                                last_clean_state_.clear();
                                return false;
                            }
                        }
                    }
                }
            }
        }
    }

    last_clean_state_ = std::move(cur_state);
    last_clean_counts_[0] = array_terms_.size();
    last_clean_counts_[1] = store_terms_.size();
    last_clean_counts_[2] = select_terms_.size();
    last_clean_counts_[3] = const_array_terms_.size();
    return false;
}

} // namespace helix::mcsat
