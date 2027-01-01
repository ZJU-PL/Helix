#include "theory/strings/automata_elim.hpp"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <limits>
#include <unordered_map>

namespace helix::strings {

namespace {

inline uint64_t hash_mix(uint64_t h, uint64_t v) noexcept {
    h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    return h;
}

struct TripleKey {
    uint32_t a = 0;
    ReId b = kReNone;
    ReId c = kReNone;

    bool operator==(const TripleKey& o) const noexcept {
        return a == o.a && b == o.b && c == o.c;
    }
};

struct TripleKeyHash {
    size_t operator()(const TripleKey& k) const noexcept {
        uint64_t h = hash_mix(static_cast<uint64_t>(k.a), static_cast<uint64_t>(k.b));
        h = hash_mix(h, static_cast<uint64_t>(k.c));
        return static_cast<size_t>(h);
    }
};

struct QuadKey {
    uint32_t phase = 0;
    ReId src = kReNone;
    ReId bad = kReNone;
    ReId seg = kReNone;

    bool operator==(const QuadKey& o) const noexcept {
        return phase == o.phase && src == o.src && bad == o.bad && seg == o.seg;
    }
};

struct QuadKeyHash {
    size_t operator()(const QuadKey& k) const noexcept {
        uint64_t h = hash_mix(static_cast<uint64_t>(k.phase), static_cast<uint64_t>(k.src));
        h = hash_mix(h, static_cast<uint64_t>(k.bad));
        h = hash_mix(h, static_cast<uint64_t>(k.seg));
        return static_cast<size_t>(h);
    }
};

// Reconstruct a sequence of edge characters from BFS parent pointers.
UString reconstruct_chars(const std::vector<uint32_t>& parent,
                          const std::vector<uint32_t>& parent_char,
                          uint32_t end_id) {
    std::vector<uint32_t> rev;
    uint32_t cur = end_id;
    while (cur != UINT32_MAX && parent[cur] != UINT32_MAX) {
        rev.push_back(parent_char[cur]);
        cur = parent[cur];
    }
    std::reverse(rev.begin(), rev.end());
    return UString(std::move(rev));
}

} // namespace

uint32_t estimate_re_nodes(const SymbolicDerive& derive, ReId r, uint32_t limit) {
    if (r == kInvalidRe) return limit + 1;
    std::vector<ReId> stack;
    stack.push_back(r);
    uint32_t count = 0;
    while (!stack.empty()) {
        ReId cur = stack.back();
        stack.pop_back();
        if (++count > limit) return limit + 1;
        const ReNode& nd = derive.node(cur);
        switch (nd.kind) {
            case ReKind::Concat:
                stack.push_back(nd.a);
                stack.push_back(nd.b);
                break;
            case ReKind::Comp:
            case ReKind::Star:
            case ReKind::Loop:
                stack.push_back(nd.a);
                break;
            case ReKind::Union:
            case ReKind::Inter:
                for (ReId k : nd.kids) stack.push_back(k);
                break;
            case ReKind::None:
            case ReKind::Eps:
            case ReKind::CharClass:
                break;
        }
    }
    return count;
}

ReId sym_nfa_to_regex(const SymNfa& nfa,
                      SymbolicDerive& derive,
                      uint32_t max_states,
                      uint32_t max_re_nodes) {
    const uint32_t n = nfa.num_states;
    if (n == 0 || nfa.start_state >= n || nfa.accepting.size() < n) {
        return kReNone;
    }

    // Forward reachability from start_state.
    std::vector<std::vector<uint32_t>> fwd_adj(n);
    std::vector<std::vector<uint32_t>> rev_adj(n);
    for (const auto& e : nfa.edges) {
        if (e.src >= n || e.dst >= n || e.chars.empty()) continue;
        fwd_adj[e.src].push_back(e.dst);
        rev_adj[e.dst].push_back(e.src);
    }

    std::vector<uint8_t> reach(n, 0);
    std::deque<uint32_t> q;
    reach[nfa.start_state] = 1;
    q.push_back(nfa.start_state);
    while (!q.empty()) {
        uint32_t u = q.front();
        q.pop_front();
        for (uint32_t v : fwd_adj[u]) {
            if (!reach[v]) {
                reach[v] = 1;
                q.push_back(v);
            }
        }
    }

    // Backward co-reachability from accepting reachable states.
    std::vector<uint8_t> co_reach(n, 0);
    bool any_acc = false;
    for (uint32_t i = 0; i < n; ++i) {
        if (reach[i] && nfa.accepting[i]) {
            co_reach[i] = 1;
            q.push_back(i);
            any_acc = true;
        }
    }
    if (!any_acc) return kReNone;

    while (!q.empty()) {
        uint32_t u = q.front();
        q.pop_front();
        for (uint32_t prev : rev_adj[u]) {
            if (reach[prev] && !co_reach[prev]) {
                co_reach[prev] = 1;
                q.push_back(prev);
            }
        }
    }

    if (!co_reach[nfa.start_state]) return kReNone;

    std::vector<int32_t> remap(n, -1);
    uint32_t tn = 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (reach[i] && co_reach[i]) {
            remap[i] = static_cast<int32_t>(tn++);
        }
    }
    if (tn > max_states) return kInvalidRe;

    // Fast path: check if the trimmed automaton is already universal Sigma*.
    if (tn == 1 && nfa.accepting[nfa.start_state]) {
        CharSet self_cs;
        for (const auto& e : nfa.edges) {
            if (e.src == nfa.start_state && e.dst == nfa.start_state) {
                self_cs = self_cs.unite(e.chars);
            }
        }
        if (self_cs.is_full()) return kReAll;
    }

    // State elimination (Arden's lemma) with virtual start S = tn, virtual end E = tn + 1.
    const size_t dim = static_cast<size_t>(tn) + 2u;
    const size_t S = tn;
    const size_t E = tn + 1u;
    std::vector<std::vector<ReId>> mat(dim, std::vector<ReId>(dim, kReNone));

    // Merge parallel edges into a single CharSet per (u, v) before calling mk_char_class.
    std::vector<std::vector<CharSet>> edge_cs(tn, std::vector<CharSet>(tn));
    for (const auto& e : nfa.edges) {
        if (e.src >= n || e.dst >= n || e.chars.empty()) continue;
        const int32_t u = remap[e.src];
        const int32_t v = remap[e.dst];
        if (u < 0 || v < 0) continue;
        edge_cs[u][v] = edge_cs[u][v].unite(e.chars);
    }
    for (uint32_t u = 0; u < tn; ++u) {
        for (uint32_t v = 0; v < tn; ++v) {
            if (!edge_cs[u][v].empty()) {
                mat[u][v] = derive.mk_char_class(edge_cs[u][v]);
            }
        }
    }

    mat[S][remap[nfa.start_state]] = kReEps;
    for (uint32_t i = 0; i < n; ++i) {
        if (remap[i] >= 0 && nfa.accepting[i]) {
            mat[remap[i]][E] = kReEps;
        }
    }

    const size_t nodes_before = derive.num_nodes();
    const size_t nodes_cap = nodes_before + static_cast<size_t>(max_re_nodes) * 8u;

    std::vector<uint8_t> alive(tn, 1);
    for (uint32_t step = 0; step < tn; ++step) {
        uint32_t pick = tn;
        size_t best_cost = std::numeric_limits<size_t>::max();
        for (uint32_t st = 0; st < tn; ++st) {
            if (!alive[st]) continue;
            size_t in_d = 0, out_d = 0;
            for (size_t u = 0; u < dim; ++u) {
                if (u < tn && !alive[u]) continue;
                if (u == st) continue;
                if (mat[u][st] != kReNone) ++in_d;
                if (mat[st][u] != kReNone) ++out_d;
            }
            const size_t cost = in_d * out_d;
            if (cost < best_cost) {
                best_cost = cost;
                pick = st;
            }
        }
        if (pick == tn) break;
        alive[pick] = 0;

        const ReId loop = (mat[pick][pick] == kReNone) ? kReEps : derive.mk_star(mat[pick][pick]);
        for (size_t u = 0; u < dim; ++u) {
            if (u < tn && !alive[u]) continue;
            if (mat[u][pick] == kReNone) continue;
            const ReId pre = derive.mk_concat(mat[u][pick], loop);
            for (size_t v = 0; v < dim; ++v) {
                if (v < tn && !alive[v]) continue;
                if (mat[pick][v] == kReNone) continue;
                const ReId via = derive.mk_concat(pre, mat[pick][v]);
                mat[u][v] = derive.mk_union(mat[u][v], via);
                if (derive.num_nodes() > nodes_cap) {
                    return kInvalidRe;
                }
            }
        }
    }

    return mat[S][E];
}

std::optional<UString> sym_nfa_find_witness(const SymNfa& nfa) {
    const uint32_t n = nfa.num_states;
    if (n == 0 || nfa.start_state >= n || nfa.accepting.size() < n) {
        return std::nullopt;
    }
    if (nfa.accepting[nfa.start_state]) {
        return UString{};
    }

    std::vector<std::vector<std::pair<uint32_t, uint32_t>>> adj(n);
    for (const auto& e : nfa.edges) {
        if (e.src >= n || e.dst >= n || e.chars.empty()) continue;
        adj[e.src].emplace_back(e.dst, SymbolicDerive::pick_nice_char(e.chars));
    }

    std::vector<uint8_t> vis(n, 0);
    std::vector<uint32_t> parent(n, UINT32_MAX);
    std::vector<uint32_t> parent_char(n, 0);
    std::deque<uint32_t> q;
    vis[nfa.start_state] = 1;
    q.push_back(nfa.start_state);

    while (!q.empty()) {
        uint32_t u = q.front();
        q.pop_front();
        for (const auto& [v, ch] : adj[u]) {
            if (vis[v]) continue;
            vis[v] = 1;
            parent[v] = u;
            parent_char[v] = ch;
            if (nfa.accepting[v]) {
                return reconstruct_chars(parent, parent_char, v);
            }
            q.push_back(v);
        }
    }
    return std::nullopt;
}

InclusionWitnessResult check_sft_inclusion(
    const KmpSft& sft,
    SymbolicDerive& derive,
    ReId src_re,
    ReId dst_re,
    uint32_t max_product_states,
    ReId dst_guard_re) {
    InclusionWitnessResult res;
    if (src_re == kInvalidRe || dst_re == kInvalidRe || dst_guard_re == kInvalidRe ||
        sft.num_states() == 0) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }
    if (src_re == kReNone || dst_guard_re == kReNone || dst_re == kReAll) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    const ReId comp_dst = derive.mk_comp(dst_re);
    const ReId bad_dst = (dst_guard_re == kReAll) ? comp_dst : derive.mk_inter(dst_guard_re, comp_dst);
    if (bad_dst == kReNone) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    const auto& sft_states = sft.states();
    std::vector<TripleKey> pstates;
    std::vector<uint32_t> parent;
    std::vector<uint32_t> parent_char;
    std::unordered_map<TripleKey, uint32_t, TripleKeyHash> state_id;
    std::deque<uint32_t> worklist;
    bool budget_exceeded = false;

    auto get_or_add = [&](uint32_t q, ReId s_re, ReId b_re,
                          uint32_t par, uint32_t ch) -> uint32_t {
        if (s_re == kReNone || b_re == kReNone) return UINT32_MAX;
        TripleKey key{q, s_re, b_re};
        if (auto it = state_id.find(key); it != state_id.end()) {
            return it->second;
        }
        if (pstates.size() >= max_product_states) {
            budget_exceeded = true;
            return UINT32_MAX;
        }
        const uint32_t id = static_cast<uint32_t>(pstates.size());
        pstates.push_back(key);
        parent.push_back(par);
        parent_char.push_back(ch);
        state_id.emplace(key, id);
        worklist.push_back(id);
        return id;
    };

    const uint32_t start_id = get_or_add(0u, src_re, bad_dst, UINT32_MAX, 0u);
    if (start_id == UINT32_MAX) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }

    uint64_t edges_seen = 0;
    const uint64_t max_edges = static_cast<uint64_t>(max_product_states) * 32ULL;

    while (!worklist.empty() && !budget_exceeded) {
        const uint32_t pid = worklist.front();
        worklist.pop_front();
        const uint32_t q = pstates[pid].a;
        const ReId cur_src = pstates[pid].b;
        const ReId cur_bad = pstates[pid].c;
        const KmpSft::State& st = sft_states[q];

        // Check acceptance at EOF: w in L(src_re) and T(w) in L(dst_guard_re \ dst_re).
        if (derive.is_nullable(cur_src)) {
            const ReId flushed_bad = derive.derive_word(cur_bad, st.flush_eof);
            if (derive.is_nullable(flushed_bad)) {
                UString w = reconstruct_chars(parent, parent_char, pid);
                UString tw = sft.run(w);
                res.status = InclusionWitnessResult::Status::Counterexample;
                res.witnesses = {std::move(w), std::move(tw)};
                return res;
            }
        }

        ReTransitionListPtr src_trans = derive.transitions_shared(cur_src);
        if (!src_trans) {
            budget_exceeded = true;
            break;
        }

        // Case A: explicit character-class transitions emitting constant `tr.emit`.
        for (const auto& tr : st.explicit_trans) {
            const ReId next_bad = derive.derive_word(cur_bad, tr.emit);
            if (next_bad == kReNone) continue;
            for (const auto& str : *src_trans) {
                if (str.target == kReNone) continue;
                CharSet cs = tr.chars.intersect(str.chars);
                if (cs.empty()) continue;
                if (++edges_seen > max_edges) {
                    budget_exceeded = true;
                    break;
                }
                const uint32_t ch = SymbolicDerive::pick_nice_char(cs);
                get_or_add(tr.next_state, str.target, next_bad, pid, ch);
                if (budget_exceeded) break;
            }
            if (budget_exceeded) break;
        }
        if (budget_exceeded) break;

        // Case B: catch-all transition emitting `st.catchall_emit ++ cp`.
        if (!st.catchall_chars.empty()) {
            const ReId r1 = derive.derive_word(cur_bad, st.catchall_emit);
            if (r1 != kReNone) {
                ReTransitionListPtr bad_trans = derive.transitions_shared(r1);
                if (!bad_trans) {
                    budget_exceeded = true;
                    break;
                }
                for (const auto& str : *src_trans) {
                    if (str.target == kReNone) continue;
                    CharSet base_cs = st.catchall_chars.intersect(str.chars);
                    if (base_cs.empty()) continue;
                    for (const auto& btr : *bad_trans) {
                        if (btr.target == kReNone) continue;
                        CharSet cs = base_cs.intersect(btr.chars);
                        if (cs.empty()) continue;
                        if (++edges_seen > max_edges) {
                            budget_exceeded = true;
                            break;
                        }
                        const uint32_t ch = SymbolicDerive::pick_nice_char(cs);
                        get_or_add(st.catchall_next, str.target, btr.target, pid, ch);
                        if (budget_exceeded) break;
                    }
                    if (budget_exceeded) break;
                }
            }
        }
    }

    res.status = budget_exceeded ? InclusionWitnessResult::Status::Unknown
                                 : InclusionWitnessResult::Status::Included;
    return res;
}

InclusionWitnessResult check_concat_inclusion(
    SymbolicDerive& derive,
    ReId a_re,
    ReId b_re,
    ReId guard_re,
    ReId dst_re,
    uint32_t max_product_states) {
    InclusionWitnessResult res;
    if (a_re == kInvalidRe || b_re == kInvalidRe || guard_re == kInvalidRe || dst_re == kInvalidRe) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }
    if (a_re == kReNone || b_re == kReNone || guard_re == kReNone || dst_re == kReAll) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    const ReId comp_dst = derive.mk_comp(dst_re);
    const ReId bad_dst = (guard_re == kReAll) ? comp_dst : derive.mk_inter(guard_re, comp_dst);
    if (bad_dst == kReNone) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    struct EdgeBack {
        uint32_t parent = UINT32_MAX;
        uint32_t ch = 0;
        bool is_eps = false;
    };

    std::vector<TripleKey> pstates;
    std::vector<EdgeBack> back;
    std::unordered_map<TripleKey, uint32_t, TripleKeyHash> state_id;
    std::deque<uint32_t> worklist;
    bool budget_exceeded = false;

    auto get_or_add = [&](uint32_t phase, ReId ab_re, ReId b_re_cur,
                          uint32_t par, uint32_t ch, bool is_eps) -> uint32_t {
        if (ab_re == kReNone || b_re_cur == kReNone) return UINT32_MAX;
        TripleKey key{phase, ab_re, b_re_cur};
        if (auto it = state_id.find(key); it != state_id.end()) {
            return it->second;
        }
        if (pstates.size() >= max_product_states) {
            budget_exceeded = true;
            return UINT32_MAX;
        }
        const uint32_t id = static_cast<uint32_t>(pstates.size());
        pstates.push_back(key);
        back.push_back(EdgeBack{par, ch, is_eps});
        state_id.emplace(key, id);
        worklist.push_back(id);
        return id;
    };

    if (get_or_add(0u, a_re, bad_dst, UINT32_MAX, 0u, true) == UINT32_MAX) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }

    uint64_t edges_seen = 0;
    const uint64_t max_edges = static_cast<uint64_t>(max_product_states) * 32ULL;

    while (!worklist.empty() && !budget_exceeded) {
        const uint32_t pid = worklist.front();
        worklist.pop_front();
        const uint32_t phase = pstates[pid].a;
        const ReId cur_ab = pstates[pid].b;
        const ReId cur_bad = pstates[pid].c;

        if (phase == 0u && derive.is_nullable(cur_ab)) {
            get_or_add(1u, b_re, cur_bad, pid, 0u, true);
            if (budget_exceeded) break;
        } else if (phase == 1u && derive.is_nullable(cur_ab) && derive.is_nullable(cur_bad)) {
            std::vector<uint32_t> rev_a, rev_b;
            uint32_t cur = pid;
            while (cur != UINT32_MAX && back[cur].parent != UINT32_MAX) {
                if (!back[cur].is_eps) {
                    if (pstates[cur].a == 0u) rev_a.push_back(back[cur].ch);
                    else rev_b.push_back(back[cur].ch);
                }
                cur = back[cur].parent;
            }
            std::reverse(rev_a.begin(), rev_a.end());
            std::reverse(rev_b.begin(), rev_b.end());
            UString wa(std::move(rev_a));
            UString wb(std::move(rev_b));
            UString wab = wa.concat(wb);
            res.status = InclusionWitnessResult::Status::Counterexample;
            res.witnesses = {std::move(wa), std::move(wb), std::move(wab)};
            return res;
        }

        ReTransitionListPtr ab_trans = derive.transitions_shared(cur_ab);
        ReTransitionListPtr bad_trans = derive.transitions_shared(cur_bad);
        if (!ab_trans || !bad_trans) {
            budget_exceeded = true;
            break;
        }
        for (const auto& atr : *ab_trans) {
            if (atr.target == kReNone) continue;
            for (const auto& btr : *bad_trans) {
                if (btr.target == kReNone) continue;
                CharSet cs = atr.chars.intersect(btr.chars);
                if (cs.empty()) continue;
                if (++edges_seen > max_edges) {
                    budget_exceeded = true;
                    break;
                }
                const uint32_t ch = SymbolicDerive::pick_nice_char(cs);
                get_or_add(phase, atr.target, btr.target, pid, ch, false);
                if (budget_exceeded) break;
            }
            if (budget_exceeded) break;
        }
    }

    res.status = budget_exceeded ? InclusionWitnessResult::Status::Unknown
                                 : InclusionWitnessResult::Status::Included;
    return res;
}

InclusionWitnessResult check_rewrite_inclusion(
    SymbolicDerive& derive,
    ReId src_re,
    std::span<const RewriteSegSpec> segs,
    std::span<const UString> lhs_lits,
    std::span<const UString> rhs_lits,
    ReId dst_re,
    uint32_t max_product_states,
    ReId dst_guard_re) {
    InclusionWitnessResult res;
    const size_t num_segs = segs.size();
    if (num_segs == 0 || lhs_lits.size() + 1 != num_segs || rhs_lits.size() + 1 != num_segs ||
        src_re == kInvalidRe || dst_re == kInvalidRe || dst_guard_re == kInvalidRe) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }
    for (const auto& s : segs) {
        if (s.seg_re == kInvalidRe) {
            res.status = InclusionWitnessResult::Status::Unknown;
            return res;
        }
        if (s.seg_re == kReNone) {
            res.status = InclusionWitnessResult::Status::Included;
            return res;
        }
    }
    if (src_re == kReNone || dst_guard_re == kReNone || dst_re == kReAll) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    const ReId comp_dst = derive.mk_comp(dst_re);
    const ReId bad_dst = (dst_guard_re == kReAll) ? comp_dst : derive.mk_inter(dst_guard_re, comp_dst);
    if (bad_dst == kReNone) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    struct EdgeBack {
        uint32_t parent = UINT32_MAX;
        uint32_t ch = 0;
        bool is_eps = false;
    };

    std::vector<QuadKey> pstates;
    std::vector<EdgeBack> back;
    std::unordered_map<QuadKey, uint32_t, QuadKeyHash> state_id;
    std::deque<uint32_t> worklist;
    bool budget_exceeded = false;

    auto get_or_add = [&](uint32_t phase, ReId s_re, ReId b_re, ReId seg_cur,
                          uint32_t par, uint32_t ch, bool is_eps) -> uint32_t {
        if (s_re == kReNone || b_re == kReNone || seg_cur == kReNone) return UINT32_MAX;
        QuadKey key{phase, s_re, b_re, seg_cur};
        if (auto it = state_id.find(key); it != state_id.end()) {
            return it->second;
        }
        if (pstates.size() >= max_product_states) {
            budget_exceeded = true;
            return UINT32_MAX;
        }
        const uint32_t id = static_cast<uint32_t>(pstates.size());
        pstates.push_back(key);
        back.push_back(EdgeBack{par, ch, is_eps});
        state_id.emplace(key, id);
        worklist.push_back(id);
        return id;
    };

    if (get_or_add(0u, src_re, bad_dst, segs[0].seg_re, UINT32_MAX, 0u, true) == UINT32_MAX) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }

    uint64_t edges_seen = 0;
    const uint64_t max_edges = static_cast<uint64_t>(max_product_states) * 32ULL;

    while (!worklist.empty() && !budget_exceeded) {
        const uint32_t pid = worklist.front();
        worklist.pop_front();
        const uint32_t phase = pstates[pid].phase;
        const ReId cur_src = pstates[pid].src;
        const ReId cur_bad = pstates[pid].bad;
        const ReId cur_seg = pstates[pid].seg;
        const RewriteSegSpec& spec = segs[phase];

        // Phase jump when the current segment regex is nullable.
        if (derive.is_nullable(cur_seg)) {
            if (phase + 1 < num_segs) {
                const ReId next_src = derive.derive_word(cur_src, lhs_lits[phase]);
                const ReId next_bad = derive.derive_word(cur_bad, rhs_lits[phase]);
                get_or_add(phase + 1u, next_src, next_bad, segs[phase + 1].seg_re, pid, 0u, true);
                if (budget_exceeded) break;
            } else if (derive.is_nullable(cur_src) && derive.is_nullable(cur_bad)) {
                // Reconstruct per-segment words r_0 .. r_{k}.
                std::vector<std::vector<uint32_t>> seg_rev(num_segs);
                uint32_t cur = pid;
                while (cur != UINT32_MAX && back[cur].parent != UINT32_MAX) {
                    if (!back[cur].is_eps) {
                        seg_rev[pstates[cur].phase].push_back(back[cur].ch);
                    }
                    cur = back[cur].parent;
                }
                UString x_val, y_val;
                for (size_t i = 0; i < num_segs; ++i) {
                    std::reverse(seg_rev[i].begin(), seg_rev[i].end());
                    UString ri(std::move(seg_rev[i]));
                    if (segs[i].on_lhs) x_val.append(ri);
                    if (segs[i].on_rhs) y_val.append(ri);
                    if (i + 1 < num_segs) {
                        x_val.append(lhs_lits[i]);
                        y_val.append(rhs_lits[i]);
                    }
                }
                res.status = InclusionWitnessResult::Status::Counterexample;
                res.witnesses = {std::move(x_val), std::move(y_val)};
                return res;
            }
        }

        // Advance one character in segment `phase`.
        ReTransitionListPtr seg_trans = derive.transitions_shared(cur_seg);
        if (!seg_trans) {
            budget_exceeded = true;
            break;
        }
        ReTransitionListPtr src_trans;
        ReTransitionListPtr bad_trans;
        if (spec.on_lhs) {
            src_trans = derive.transitions_shared(cur_src);
            if (!src_trans) { budget_exceeded = true; break; }
        }
        if (spec.on_rhs) {
            bad_trans = derive.transitions_shared(cur_bad);
            if (!bad_trans) { budget_exceeded = true; break; }
        }

        for (const auto& gtr : *seg_trans) {
            if (gtr.target == kReNone) continue;
            if (spec.on_lhs && spec.on_rhs) {
                for (const auto& str : *src_trans) {
                    if (str.target == kReNone) continue;
                    CharSet cs1 = gtr.chars.intersect(str.chars);
                    if (cs1.empty()) continue;
                    for (const auto& btr : *bad_trans) {
                        if (btr.target == kReNone) continue;
                        CharSet cs = cs1.intersect(btr.chars);
                        if (cs.empty()) continue;
                        if (++edges_seen > max_edges) { budget_exceeded = true; break; }
                        get_or_add(phase, str.target, btr.target, gtr.target,
                                   pid, SymbolicDerive::pick_nice_char(cs), false);
                        if (budget_exceeded) break;
                    }
                    if (budget_exceeded) break;
                }
            } else if (spec.on_lhs) {
                for (const auto& str : *src_trans) {
                    if (str.target == kReNone) continue;
                    CharSet cs = gtr.chars.intersect(str.chars);
                    if (cs.empty()) continue;
                    if (++edges_seen > max_edges) { budget_exceeded = true; break; }
                    get_or_add(phase, str.target, cur_bad, gtr.target,
                               pid, SymbolicDerive::pick_nice_char(cs), false);
                    if (budget_exceeded) break;
                }
            } else if (spec.on_rhs) {
                for (const auto& btr : *bad_trans) {
                    if (btr.target == kReNone) continue;
                    CharSet cs = gtr.chars.intersect(btr.chars);
                    if (cs.empty()) continue;
                    if (++edges_seen > max_edges) { budget_exceeded = true; break; }
                    get_or_add(phase, cur_src, btr.target, gtr.target,
                               pid, SymbolicDerive::pick_nice_char(cs), false);
                    if (budget_exceeded) break;
                }
            } else {
                // Segment dropped from both sides: only needs satisfiability of seg_re.
                if (++edges_seen > max_edges) { budget_exceeded = true; break; }
                get_or_add(phase, cur_src, cur_bad, gtr.target,
                           pid, SymbolicDerive::pick_nice_char(gtr.chars), false);
            }
            if (budget_exceeded) break;
        }
    }

    res.status = budget_exceeded ? InclusionWitnessResult::Status::Unknown
                                 : InclusionWitnessResult::Status::Included;
    return res;
}

InclusionWitnessResult check_dup_inclusion(
    SymbolicDerive& derive,
    ReId src_re,
    ReId dst_re,
    const UString& lhs_pre,
    const UString& lhs_suf,
    const UString& rhs_pre,
    const UString& rhs_mid,
    const UString& rhs_suf,
    ReId guard_re,
    uint32_t max_dfa_states,
    uint32_t max_monoid_states) {
    InclusionWitnessResult res;
    if (src_re == kInvalidRe || dst_re == kInvalidRe || guard_re == kInvalidRe) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }
    if (src_re == kReNone || guard_re == kReNone || dst_re == kReAll) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    // Helper: determinize a ReId into explicit derivative states and collect its transition CharSets.
    struct RawDfa {
        std::vector<ReId> states;
        std::vector<uint8_t> acc;
        std::vector<ReTransitionListPtr> trans;
        bool ok = false;
    };
    auto build_raw = [&](ReId start) -> RawDfa {
        RawDfa d;
        std::unordered_map<ReId, uint32_t> id_map;
        std::deque<ReId> q;
        auto add = [&](ReId r) -> uint32_t {
            if (auto it = id_map.find(r); it != id_map.end()) return it->second;
            if (d.states.size() >= max_dfa_states) return UINT32_MAX;
            uint32_t id = static_cast<uint32_t>(d.states.size());
            id_map.emplace(r, id);
            d.states.push_back(r);
            d.acc.push_back(derive.is_nullable(r) ? 1u : 0u);
            d.trans.push_back(nullptr);
            q.push_back(r);
            return id;
        };
        if (add(start) == UINT32_MAX) return d;
        while (!q.empty()) {
            ReId cur = q.front();
            q.pop_front();
            uint32_t cid = id_map[cur];
            auto tr = derive.transitions_shared(cur);
            if (!tr) return d;
            d.trans[cid] = tr;
            for (const auto& e : *tr) {
                if (add(e.target) == UINT32_MAX) return d;
            }
        }
        d.ok = true;
        return d;
    };

    const ReId src_start = derive.derive_word(src_re, lhs_pre);
    if (src_start == kReNone) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }
    const RawDfa ds = build_raw(src_start);
    const RawDfa dg = build_raw(guard_re);
    const RawDfa dd = build_raw(dst_re);
    if (!ds.ok || !dg.ok || !dd.ok) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }

    // Build shared minterm partition across all three DFAs.
    std::vector<CharSet> basis;
    auto collect_basis = [&](const RawDfa& d) {
        for (const auto& tl : d.trans) {
            if (!tl) continue;
            for (const auto& e : *tl) {
                if (!e.chars.empty() && !e.chars.is_full()) {
                    basis.push_back(e.chars);
                }
            }
        }
    };
    collect_basis(ds);
    collect_basis(dg);
    collect_basis(dd);
    std::vector<CharSet> minterms = CharSet::partition_minterms(basis);
    if (minterms.empty() || minterms.size() > 32u) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }
    const uint32_t M = static_cast<uint32_t>(minterms.size());
    std::vector<uint32_t> reps(M);
    for (uint32_t a = 0; a < M; ++a) reps[a] = SymbolicDerive::pick_nice_char(minterms[a]);

    auto build_table = [&](const RawDfa& d) -> std::vector<std::vector<uint16_t>> {
        std::unordered_map<ReId, uint16_t> id_map;
        for (uint16_t i = 0; i < d.states.size(); ++i) id_map[d.states[i]] = i;
        std::vector<std::vector<uint16_t>> tbl(d.states.size(), std::vector<uint16_t>(M, 0));
        for (size_t q = 0; q < d.states.size(); ++q) {
            for (uint32_t a = 0; a < M; ++a) {
                ReId nxt = kReNone;
                for (const auto& e : *d.trans[q]) {
                    if (e.chars.contains(reps[a])) { nxt = e.target; break; }
                }
                tbl[q][a] = id_map.at(nxt);
            }
        }
        return tbl;
    };

    const auto go_s = build_table(ds);
    const auto go_g = build_table(dg);
    const auto go_d = build_table(dd);

    const uint16_t ns = static_cast<uint16_t>(ds.states.size());
    const uint16_t ng = static_cast<uint16_t>(dg.states.size());
    const uint16_t nd = static_cast<uint16_t>(dd.states.size());

    auto find_state_after = [&](const RawDfa& d, uint16_t start_q, const UString& w) -> uint16_t {
        ReId r = derive.derive_word(d.states[start_q], w);
        for (uint16_t i = 0; i < d.states.size(); ++i) {
            if (d.states[i] == r) return i;
        }
        return UINT16_MAX;
    };

    const uint16_t q_d0 = find_state_after(dd, 0, rhs_pre);
    if (q_d0 == UINT16_MAX) {
        res.status = InclusionWitnessResult::Status::Unknown;
        return res;
    }

    // Precompute acceptance after consuming lhs_suf / rhs_suf, and co-reachability (dead-state pruning).
    std::vector<uint8_t> acc_suf_s(ns, 0), acc_suf_d(nd, 0);
    for (uint16_t q = 0; q < ns; ++q) {
        acc_suf_s[q] = derive.is_nullable(derive.derive_word(ds.states[q], lhs_suf)) ? 1u : 0u;
    }
    for (uint16_t q = 0; q < nd; ++q) {
        acc_suf_d[q] = derive.is_nullable(derive.derive_word(dd.states[q], rhs_suf)) ? 1u : 0u;
    }

    auto compute_co_reach = [&](uint16_t n, const std::vector<std::vector<uint16_t>>& go,
                                const std::vector<uint8_t>& acc_vec) -> std::vector<uint8_t> {
        std::vector<std::vector<uint16_t>> rev(n);
        for (uint16_t q = 0; q < n; ++q) {
            for (uint32_t a = 0; a < M; ++a) rev[go[q][a]].push_back(q);
        }
        std::vector<uint8_t> cr(n, 0);
        std::deque<uint16_t> q;
        for (uint16_t i = 0; i < n; ++i) {
            if (acc_vec[i]) { cr[i] = 1; q.push_back(i); }
        }
        while (!q.empty()) {
            uint16_t u = q.front();
            q.pop_front();
            for (uint16_t prev : rev[u]) {
                if (!cr[prev]) { cr[prev] = 1; q.push_back(prev); }
            }
        }
        return cr;
    };
    const auto cr_s = compute_co_reach(ns, go_s, acc_suf_s);
    const auto cr_g = compute_co_reach(ng, go_g, dg.acc);

    // Precompute delta_d(q, rhs_mid) for every state q in dfa_dst (using derive_word directly).
    std::vector<ReId> mid_res(nd, kReNone);
    for (uint16_t q = 0; q < nd; ++q) {
        mid_res[q] = derive.derive_word(dd.states[q], rhs_mid);
    }
    // Map mid_res into state indices of dd (if rhs_mid is non-empty and jumps outside dd, fall back).
    std::unordered_map<ReId, uint16_t> dd_id;
    for (uint16_t i = 0; i < nd; ++i) dd_id[dd.states[i]] = i;
    std::vector<uint16_t> after_mid(nd, 0);
    for (uint16_t q = 0; q < nd; ++q) {
        auto it = dd_id.find(mid_res[q]);
        if (it == dd_id.end()) {
            res.status = InclusionWitnessResult::Status::Unknown;
            return res;
        }
        after_mid[q] = it->second;
    }

    // BFS over reachable tuples (s_val, g_val, d_first, f_d[0..nd-1]).
    struct MonoidState {
        uint16_t s_val = 0;
        uint16_t g_val = 0;
        uint16_t d_first = 0;
        std::vector<uint16_t> f_d;

        bool operator==(const MonoidState& o) const noexcept {
            return s_val == o.s_val && g_val == o.g_val && d_first == o.d_first && f_d == o.f_d;
        }
    };
    struct MonoidHash {
        size_t operator()(const MonoidState& st) const noexcept {
            uint64_t h = hash_mix(st.s_val, st.g_val);
            h = hash_mix(h, st.d_first);
            for (uint16_t v : st.f_d) h = hash_mix(h, v);
            return static_cast<size_t>(h);
        }
    };

    MonoidState init;
    init.s_val = 0;
    init.g_val = 0;
    init.d_first = q_d0;
    init.f_d.resize(nd);
    for (uint16_t q = 0; q < nd; ++q) init.f_d[q] = q;

    if (!cr_s[init.s_val] || !cr_g[init.g_val]) {
        res.status = InclusionWitnessResult::Status::Included;
        return res;
    }

    std::vector<MonoidState> states;
    std::vector<uint32_t> parent;
    std::vector<uint32_t> parent_char;
    std::unordered_map<MonoidState, uint32_t, MonoidHash> seen;
    std::deque<uint32_t> wl;

    states.push_back(init);
    parent.push_back(UINT32_MAX);
    parent_char.push_back(0);
    seen.emplace(init, 0u);
    wl.push_back(0u);

    while (!wl.empty()) {
        const uint32_t sid = wl.front();
        wl.pop_front();
        const MonoidState cur = states[sid]; // copy by value; loop below appends to `states`

        // Check violation: lhs ∈ L(src) /\ x ∈ L(guard) /\ rhs ∉ L(dst).
        if (acc_suf_s[cur.s_val] && dg.acc[cur.g_val]) {
            const uint16_t d_end = cur.f_d[after_mid[cur.d_first]];
            if (!acc_suf_d[d_end]) {
                UString x = reconstruct_chars(parent, parent_char, sid);
                UString lhs = lhs_pre.concat(x).concat(lhs_suf);
                UString rhs = rhs_pre.concat(x).concat(rhs_mid).concat(x).concat(rhs_suf);
                res.status = InclusionWitnessResult::Status::Counterexample;
                res.witnesses = {std::move(lhs), std::move(rhs)};
                return res;
            }
        }

        for (uint32_t a = 0; a < M; ++a) {
            const uint16_t ns_val = go_s[cur.s_val][a];
            const uint16_t ng_val = go_g[cur.g_val][a];
            if (!cr_s[ns_val] || !cr_g[ng_val]) continue;

            MonoidState nxt;
            nxt.s_val = ns_val;
            nxt.g_val = ng_val;
            nxt.d_first = go_d[cur.d_first][a];
            nxt.f_d.resize(nd);
            for (uint16_t q = 0; q < nd; ++q) {
                nxt.f_d[q] = go_d[cur.f_d[q]][a];
            }
            if (seen.count(nxt)) continue;
            if (states.size() >= max_monoid_states) {
                res.status = InclusionWitnessResult::Status::Unknown;
                return res;
            }
            const uint32_t nid = static_cast<uint32_t>(states.size());
            seen.emplace(nxt, nid);
            states.push_back(std::move(nxt));
            parent.push_back(sid);
            parent_char.push_back(reps[a]);
            wl.push_back(nid);
        }
    }

    res.status = InclusionWitnessResult::Status::Included;
    return res;
}

} // namespace helix::strings
