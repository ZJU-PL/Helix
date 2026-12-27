#include "theory/strings/regex_length_abs.hpp"

#include <algorithm>
#include <deque>
#include <functional>
#include <limits>
#include <numeric>
#include <unordered_set>

namespace helix::strings {

namespace {

constexpr uint32_t kInfDist = std::numeric_limits<uint32_t>::max();

} // namespace

RegexLengthAbs::RegexLengthAbs(StringState& state, SymbolicDerive& derive)
    : state_(state), derive_(derive) {}

const LengthAbsInfo& RegexLengthAbs::analyze(ReId r) {
    if (auto it = cache_.find(r); it != cache_.end()) {
        return it->second;
    }
    if (cache_.size() > 16384) {
        cache_.clear();
    }
    auto [it, _] = cache_.emplace(r, compute_info(r));
    return it->second;
}

LengthAbsInfo RegexLengthAbs::compute_info(ReId r) {
    LengthAbsInfo info;
    if (r == kInvalidRe || r == kReNone) {
        info.complete = true;
        info.is_empty = true;
        return info;
    }
    if (r == kReEps) {
        info.complete = true;
        info.is_empty = false;
        info.is_finite = true;
        info.min_len = 0;
        info.max_len = 0;
        info.finite_lengths = {0};
        return info;
    }
    if (r == kReAll) {
        info.complete = true;
        info.is_empty = false;
        info.is_finite = false;
        info.min_len = 0;
        info.period = 1;
        return info;
    }

    // Fast O(|spine|) structural abstraction for large bounded loops Loop(lo, hi, sub)
    // and Concat chains containing a large loop so patterns like
    // `Prefix ++ ((_ re.loop 10000 10000) R) ++ Suffix` never hit DFA state explosion.
    {
        const ReNode& root_nd = derive_.node(r);
        if (root_nd.kind == ReKind::Loop && root_nd.lo >= 1 && root_nd.hi > 4) {
            const LengthAbsInfo sub = analyze(root_nd.a); // copy by value (cache may rehash)
            if (sub.complete) {
                if (sub.is_empty) {
                    info.complete = true;
                    info.is_empty = true;
                    return info;
                }
                const uint64_t min_p = static_cast<uint64_t>(root_nd.lo) * static_cast<uint64_t>(sub.min_len);
                if (min_p <= 1000000000ULL) {
                    if (!sub.is_finite) {
                        info.complete = true;
                        info.is_empty = false;
                        info.is_finite = false;
                        info.min_len = static_cast<uint32_t>(min_p);
                        info.period = sub.period;
                        return info;
                    }
                    if (sub.min_len == sub.max_len) {
                        const uint64_t max_p = static_cast<uint64_t>(root_nd.hi) * static_cast<uint64_t>(sub.max_len);
                        if (max_p <= 1000000000ULL) {
                            info.complete = true;
                            info.is_empty = false;
                            info.is_finite = true;
                            info.min_len = static_cast<uint32_t>(min_p);
                            info.max_len = static_cast<uint32_t>(max_p);
                            if (root_nd.lo == root_nd.hi) {
                                info.finite_lengths = {info.min_len};
                            }
                            return info;
                        }
                    }
                }
            }
        } else if (root_nd.kind == ReKind::Concat) {
            std::vector<ReId> spine;
            ReId cur = r;
            bool has_large_loop = false;
            while (derive_.node(cur).kind == ReKind::Concat) {
                ReId fa = derive_.node(cur).a;
                if (derive_.node(fa).kind == ReKind::Loop && derive_.node(fa).hi > 4) {
                    has_large_loop = true;
                }
                spine.push_back(fa);
                cur = derive_.node(cur).b;
            }
            if (derive_.node(cur).kind == ReKind::Loop && derive_.node(cur).hi > 4) {
                has_large_loop = true;
            }
            spine.push_back(cur);
            if (has_large_loop) {
                uint64_t sum_min = 0;
                uint64_t sum_max = 0;
                bool all_complete = true;
                bool any_infinite = false;
                bool all_inf_period1 = true;
                bool all_fin_exact = true;
                for (ReId f : spine) {
                    const LengthAbsInfo sub = analyze(f); // copy by value
                    if (!sub.complete) {
                        all_complete = false;
                        break;
                    }
                    if (sub.is_empty) {
                        info.complete = true;
                        info.is_empty = true;
                        return info;
                    }
                    sum_min += sub.min_len;
                    if (sum_min > 1000000000ULL) {
                        all_complete = false;
                        break;
                    }
                    if (!sub.is_finite) {
                        any_infinite = true;
                        if (sub.period != 1) all_inf_period1 = false;
                    } else {
                        sum_max += sub.max_len;
                        if (sub.min_len != sub.max_len) all_fin_exact = false;
                    }
                }
                if (all_complete) {
                    if (any_infinite && all_inf_period1) {
                        info.complete = true;
                        info.is_empty = false;
                        info.is_finite = false;
                        info.min_len = static_cast<uint32_t>(sum_min);
                        info.period = 1;
                        return info;
                    }
                    if (!any_infinite && all_fin_exact && sum_max <= 1000000000ULL) {
                        info.complete = true;
                        info.is_empty = false;
                        info.is_finite = true;
                        info.min_len = static_cast<uint32_t>(sum_min);
                        info.max_len = static_cast<uint32_t>(sum_max);
                        info.finite_lengths = {info.min_len};
                        return info;
                    }
                }
            }
        }
    }

    // Step 1: Explore reachable derivative DFA states up to kMaxDfaStates (omitting kReNone).
    std::unordered_map<ReId, uint32_t> state_to_idx;
    std::vector<ReId> idx_to_state;
    std::vector<std::vector<uint32_t>> adj;
    std::vector<bool> accepting;

    state_to_idx.emplace(r, 0u);
    idx_to_state.push_back(r);
    adj.emplace_back();
    accepting.push_back(derive_.is_nullable(r));

    for (size_t head = 0; head < idx_to_state.size(); ++head) {
        ReId cur = idx_to_state[head];
        ReTransitionListPtr trs = derive_.transitions_shared(cur);
        for (const auto& tr : *trs) {
            if (tr.target == kReNone) continue;
            auto [it, inserted] = state_to_idx.emplace(
                tr.target, static_cast<uint32_t>(idx_to_state.size()));
            if (inserted) {
                if (idx_to_state.size() >= kMaxDfaStates) {
                    info.complete = false;
                    return info;
                }
                idx_to_state.push_back(tr.target);
                adj.emplace_back();
                accepting.push_back(derive_.is_nullable(tr.target));
            }
            adj[head].push_back(it->second);
        }
        auto& nbrs = adj[head];
        std::sort(nbrs.begin(), nbrs.end());
        nbrs.erase(std::unique(nbrs.begin(), nbrs.end()), nbrs.end());
    }

    const uint32_t n = static_cast<uint32_t>(idx_to_state.size());
    info.complete = true;

    // Step 2: Backward BFS from accepting states to trim to co-reachable subgraph.
    std::vector<std::vector<uint32_t>> radj(n);
    for (uint32_t u = 0; u < n; ++u) {
        for (uint32_t v : adj[u]) {
            radj[v].push_back(u);
        }
    }

    std::vector<bool> co_reach(n, false);
    std::deque<uint32_t> bq;
    for (uint32_t u = 0; u < n; ++u) {
        if (accepting[u]) {
            co_reach[u] = true;
            bq.push_back(u);
        }
    }
    while (!bq.empty()) {
        uint32_t u = bq.front();
        bq.pop_front();
        for (uint32_t p : radj[u]) {
            if (!co_reach[p]) {
                co_reach[p] = true;
                bq.push_back(p);
            }
        }
    }

    if (!co_reach[0]) {
        info.is_empty = true;
        return info;
    }

    // Build trimmed adjacency list (only vertices both reachable from 0 and co-reachable from Accept).
    std::vector<std::vector<uint32_t>> tadj(n);
    for (uint32_t u = 0; u < n; ++u) {
        if (!co_reach[u]) continue;
        for (uint32_t v : adj[u]) {
            if (co_reach[v]) {
                tadj[u].push_back(v);
            }
        }
    }

    // Step 3: Shortest accepting length (min_len) via BFS from 0.
    {
        std::vector<uint32_t> dist(n, kInfDist);
        std::deque<uint32_t> q;
        dist[0] = 0;
        q.push_back(0);
        uint32_t best = kInfDist;
        while (!q.empty()) {
            uint32_t u = q.front();
            q.pop_front();
            if (accepting[u]) {
                best = dist[u];
                break;
            }
            for (uint32_t v : tadj[u]) {
                if (dist[v] == kInfDist) {
                    dist[v] = dist[u] + 1;
                    q.push_back(v);
                }
            }
        }
        if (best == kInfDist) {
            info.is_empty = true;
            return info;
        }
        info.min_len = best;
    }

    // Step 4: Tarjan's SCC algorithm on the trimmed graph (n <= 256).
    std::vector<int32_t> index(n, -1);
    std::vector<int32_t> lowlink(n, 0);
    std::vector<bool> on_stack(n, false);
    std::vector<uint32_t> tarjan_stack;
    std::vector<int32_t> scc_id(n, -1);
    std::vector<std::vector<uint32_t>> sccs;
    int32_t cur_idx = 0;

    std::function<void(uint32_t)> strongconnect = [&](uint32_t u) {
        index[u] = lowlink[u] = cur_idx++;
        tarjan_stack.push_back(u);
        on_stack[u] = true;
        for (uint32_t v : tadj[u]) {
            if (index[v] == -1) {
                strongconnect(v);
                lowlink[u] = std::min(lowlink[u], lowlink[v]);
            } else if (on_stack[v]) {
                lowlink[u] = std::min(lowlink[u], index[v]);
            }
        }
        if (lowlink[u] == index[u]) {
            int32_t cid = static_cast<int32_t>(sccs.size());
            sccs.emplace_back();
            while (true) {
                uint32_t w = tarjan_stack.back();
                tarjan_stack.pop_back();
                on_stack[w] = false;
                scc_id[w] = cid;
                sccs.back().push_back(w);
                if (w == u) break;
            }
        }
    };

    for (uint32_t u = 0; u < n; ++u) {
        if (co_reach[u] && index[u] == -1) {
            strongconnect(u);
        }
    }

    // Identify non-trivial SCCs (size >= 2, or size == 1 with a self-loop).
    std::vector<size_t> non_trivial_sccs;
    for (size_t ci = 0; ci < sccs.size(); ++ci) {
        if (sccs[ci].size() >= 2) {
            non_trivial_sccs.push_back(ci);
        } else if (sccs[ci].size() == 1) {
            uint32_t u = sccs[ci][0];
            if (std::binary_search(tadj[u].begin(), tadj[u].end(), u)) {
                non_trivial_sccs.push_back(ci);
            }
        }
    }

    // Case A: Acyclic trimmed DFA -> finite set of accepted lengths (all < n <= 256).
    if (non_trivial_sccs.empty()) {
        info.is_finite = true;
        std::vector<bool> cur_layer(n, false), next_layer(n, false);
        cur_layer[0] = true;
        uint32_t max_l = 0;
        for (uint32_t len = 0; len < n; ++len) {
            bool any_state = false;
            bool any_acc = false;
            std::fill(next_layer.begin(), next_layer.end(), false);
            for (uint32_t u = 0; u < n; ++u) {
                if (!cur_layer[u]) continue;
                any_state = true;
                if (accepting[u]) any_acc = true;
                for (uint32_t v : tadj[u]) {
                    next_layer[v] = true;
                }
            }
            if (!any_state) break;
            if (any_acc) {
                info.finite_lengths.push_back(len);
                max_l = len;
            }
            cur_layer.swap(next_layer);
        }
        info.max_len = max_l;
        return info;
    }

    // Case B: Cyclic trimmed DFA -> compute global cycle-length GCD across all non-trivial SCCs.
    info.is_finite = false;
    uint32_t g = 0;
    for (size_t ci : non_trivial_sccs) {
        const auto& scc = sccs[ci];
        int32_t cid = static_cast<int32_t>(ci);
        std::vector<int32_t> depth(n, -1);
        std::deque<uint32_t> q;
        depth[scc[0]] = 0;
        q.push_back(scc[0]);
        while (!q.empty()) {
            uint32_t u = q.front();
            q.pop_front();
            for (uint32_t v : tadj[u]) {
                if (scc_id[v] != cid) continue;
                if (depth[v] == -1) {
                    depth[v] = depth[u] + 1;
                    q.push_back(v);
                }
            }
        }
        for (uint32_t u : scc) {
            if (depth[u] < 0) continue;
            for (uint32_t v : tadj[u]) {
                if (scc_id[v] != cid || depth[v] < 0) continue;
                int32_t diff = depth[u] + 1 - depth[v];
                uint32_t adiff = static_cast<uint32_t>(diff < 0 ? -diff : diff);
                if (adiff > 0) {
                    g = (g == 0) ? adiff : std::gcd(g, adiff);
                }
            }
        }
    }
    info.period = (g == 0) ? 1u : g;

    if (info.period <= 1 || info.period > kMaxPeriod) {
        return info;
    }

    // Mark vertices reachable from any non-trivial SCC (`on_or_after_cycle`).
    std::vector<bool> on_or_after_cycle(n, false);
    {
        std::deque<uint32_t> q;
        for (size_t ci : non_trivial_sccs) {
            for (uint32_t u : sccs[ci]) {
                if (!on_or_after_cycle[u]) {
                    on_or_after_cycle[u] = true;
                    q.push_back(u);
                }
            }
        }
        while (!q.empty()) {
            uint32_t u = q.front();
            q.pop_front();
            for (uint32_t v : tadj[u]) {
                if (!on_or_after_cycle[v]) {
                    on_or_after_cycle[v] = true;
                    q.push_back(v);
                }
            }
        }
    }

    // Collect accepting lengths achievable strictly within the acyclic prefix (!on_or_after_cycle).
    if (!on_or_after_cycle[0]) {
        std::vector<bool> cur_layer(n, false), next_layer(n, false);
        cur_layer[0] = true;
        for (uint32_t len = 0; len < n; ++len) {
            bool any_state = false;
            bool any_acc = false;
            std::fill(next_layer.begin(), next_layer.end(), false);
            for (uint32_t u = 0; u < n; ++u) {
                if (!cur_layer[u]) continue;
                any_state = true;
                if (accepting[u]) any_acc = true;
                for (uint32_t v : tadj[u]) {
                    if (!on_or_after_cycle[v]) {
                        next_layer[v] = true;
                    }
                }
            }
            if (!any_state) break;
            if (any_acc) info.acyclic_lengths.push_back(len);
            cur_layer.swap(next_layer);
        }
    }

    // BFS over product graph (state u, length mod period) to find exact minimum accepting length
    // for every reachable residue class at cycle-capable accepting states.
    const uint32_t p = info.period;
    std::vector<uint32_t> dist(static_cast<size_t>(n) * p, kInfDist);
    std::deque<std::pair<uint32_t, uint32_t>> pq;
    dist[0] = 0;
    pq.push_back({0u, 0u});

    while (!pq.empty()) {
        auto [u, rem] = pq.front();
        pq.pop_front();
        uint32_t d = dist[static_cast<size_t>(u) * p + rem];
        uint32_t nrem = (rem + 1u == p) ? 0u : (rem + 1u);
        for (uint32_t v : tadj[u]) {
            size_t key = static_cast<size_t>(v) * p + nrem;
            if (dist[key] == kInfDist) {
                dist[key] = d + 1u;
                pq.push_back({v, nrem});
            }
        }
    }

    std::vector<uint32_t> best_start(p, kInfDist);
    for (uint32_t u = 0; u < n; ++u) {
        if (!accepting[u] || !on_or_after_cycle[u]) continue;
        for (uint32_t rem = 0; rem < p; ++rem) {
            uint32_t d = dist[static_cast<size_t>(u) * p + rem];
            if (d < best_start[rem]) {
                best_start[rem] = d;
            }
        }
    }
    for (uint32_t rem = 0; rem < p; ++rem) {
        if (best_start[rem] != kInfDist) {
            info.cyclic_progressions.push_back({rem, best_start[rem]});
        }
    }

    return info;
}

Clause* RegexLengthAbs::check_narrow_range(
    CCTerm* /*eqc_rep*/, Term* x_term, ReId r,
    const std::vector<Literal>& re_exp,
    const std::vector<Literal>& lemma_exp,
    const LenBounds& bounds) {
    if (!bounds.has_ub) return nullptr;

    // Negative upper bound directly contradicts str.len >= 0.
    if (bounds.ub < BigInt(0)) {
        return state_.emit_conflict(bounds.ub_reasons);
    }

    BigInt eff_lb_big = (bounds.has_lb && bounds.lb > BigInt(0)) ? bounds.lb : BigInt(0);
    if (eff_lb_big > bounds.ub) {
        std::vector<Literal> conf = bounds.lb_reasons;
        conf.insert(conf.end(), bounds.ub_reasons.begin(), bounds.ub_reasons.end());
        return state_.emit_conflict(conf);
    }

    if (bounds.ub > BigInt(kMaxNarrowUpper)) return nullptr;
    if ((bounds.ub - eff_lb_big) > BigInt(kMaxNarrowSpan)) return nullptr;

    const uint32_t lb = static_cast<uint32_t>(eff_lb_big.to_u64());
    const uint32_t ub = static_cast<uint32_t>(bounds.ub.to_u64());

    // Layered BFS over derivative transitions for depths 0..ub.
    std::vector<ReId> cur_layer = {r};
    std::vector<uint32_t> accepted;
    std::vector<uint32_t> impossible;
    size_t total_visits = 1;
    constexpr size_t kMaxNarrowVisits = 8192;

    for (uint32_t d = 0; d <= ub; ++d) {
        if (d >= lb) {
            bool ok = false;
            for (ReId q : cur_layer) {
                if (derive_.is_nullable(q)) {
                    ok = true;
                    break;
                }
            }
            if (ok) accepted.push_back(d);
            else impossible.push_back(d);
        }
        if (d == ub || cur_layer.empty()) continue;

        std::vector<ReId> next_layer;
        std::unordered_set<ReId> seen;
        for (ReId q : cur_layer) {
            ReTransitionListPtr trs = derive_.transitions_shared(q);
            for (const auto& tr : *trs) {
                if (tr.target == kReNone) continue;
                if (seen.insert(tr.target).second) {
                    next_layer.push_back(tr.target);
                    if (++total_visits > kMaxNarrowVisits) {
                        return nullptr; // budget exceeded: bail soundly
                    }
                }
            }
        }
        cur_layer.swap(next_layer);
    }

    // Immediate conflict if no length in [lb, ub] is accepted!
    if (accepted.empty()) {
        std::vector<Literal> conf = re_exp;
        if (lb > 0) {
            conf.insert(conf.end(), bounds.lb_reasons.begin(), bounds.lb_reasons.end());
        }
        conf.insert(conf.end(), bounds.ub_reasons.begin(), bounds.ub_reasons.end());
        return state_.emit_conflict(conf);
    }

    // Narrow-range refinement lemma: rule out impossible lengths inside [lb, ub].
    if (!impossible.empty()) {
        std::vector<Literal> exp = lemma_exp;
        if (lb > 0) {
            exp.insert(exp.end(), bounds.lb_reasons.begin(), bounds.lb_reasons.end());
        }
        exp.insert(exp.end(), bounds.ub_reasons.begin(), bounds.ub_reasons.end());

        Term* len_x = state_.mk_len(x_term);
        if (accepted.size() <= 8) {
            std::vector<Term*> disjs;
            disjs.reserve(accepted.size());
            for (uint32_t l : accepted) {
                disjs.push_back(state_.th().mk_eq(len_x, state_.mk_int(static_cast<int64_t>(l))));
            }
            Term* concl = disjs.size() == 1 ? disjs[0] : state_.th().mk_or(disjs);
            state_.emit_lemma(exp, concl, /*is_split=*/false);
        } else if (impossible.size() <= 8) {
            std::vector<Term*> conjs;
            conjs.reserve(impossible.size());
            for (uint32_t l : impossible) {
                conjs.push_back(state_.th().mk_not(
                    state_.th().mk_eq(len_x, state_.mk_int(static_cast<int64_t>(l)))));
            }
            Term* concl = conjs.size() == 1 ? conjs[0] : state_.th().mk_and(conjs);
            state_.emit_lemma(exp, concl, /*is_split=*/false);
        }
    }
    return nullptr;
}

Clause* RegexLengthAbs::check_eqc(CCTerm* eqc_rep, ReId r, const std::vector<Literal>& re_exp) {
    if (!state_.config().strings_len_abs) return nullptr;
    if (!eqc_rep || r == kInvalidRe || r == kReAll) return nullptr;
    if (r == kReNone) {
        return state_.emit_conflict(re_exp);
    }

    LenBounds bounds = state_.get_len_bounds(eqc_rep);
    CCTerm* x_cc = bounds.len_arg ? bounds.len_arg : eqc_rep;
    Term* x_term = x_cc->flat_term();

    std::vector<Literal> lemma_exp = re_exp;
    if (x_cc != eqc_rep) {
        state_.explain_eq(x_cc, eqc_rep, lemma_exp);
    }

    // 1. Fast narrow-range check (lb == ub or ub - lb <= 32).
    if (Clause* conf = check_narrow_range(eqc_rep, x_term, r, re_exp, lemma_exp, bounds)) {
        return conf;
    }

    // 2. General semilinear length abstraction (when derivative DFA <= 256 states).
    const LengthAbsInfo& info = analyze(r);
    if (!info.complete) {
        // Fast O(AST) syntactic min_len lower bound when DFA exceeds kMaxDfaStates
        // (avoids blocking len != 0, 1, 2, ... one-by-one on large regexes).
        const uint32_t syn_min = derive_.syntactic_min_len(r);
        if (syn_min == std::numeric_limits<uint32_t>::max()) {
            return state_.emit_conflict(re_exp);
        }
        if (syn_min > 0) {
            if (bounds.has_ub && bounds.ub < BigInt(syn_min)) {
                std::vector<Literal> conf = re_exp;
                conf.insert(conf.end(), bounds.ub_reasons.begin(), bounds.ub_reasons.end());
                return state_.emit_conflict(conf);
            }
            if (!bounds.has_lb || bounds.lb < BigInt(syn_min)) {
                Term* len_x = state_.mk_len(x_term);
                Term* lb_concl = state_.mk_int_ge(len_x, state_.mk_int(static_cast<int64_t>(syn_min)));
                state_.emit_lemma(lemma_exp, lb_concl, /*is_split=*/false);
            }
        }
        return nullptr;
    }

    if (info.is_empty) {
        return state_.emit_conflict(re_exp);
    }

    // Fast contradiction checks against LinArSolve bounds before emitting lemmas.
    if (bounds.has_ub && bounds.ub < BigInt(info.min_len)) {
        std::vector<Literal> conf = re_exp;
        conf.insert(conf.end(), bounds.ub_reasons.begin(), bounds.ub_reasons.end());
        return state_.emit_conflict(conf);
    }
    if (info.is_finite && bounds.has_lb && bounds.lb > BigInt(info.max_len)) {
        std::vector<Literal> conf = re_exp;
        conf.insert(conf.end(), bounds.lb_reasons.begin(), bounds.lb_reasons.end());
        return state_.emit_conflict(conf);
    }

    Term* len_x = state_.mk_len(x_term);

    // Emit min_len lower bound if not already entailed by LinArSolve.
    if (info.min_len > 0 && (!bounds.has_lb || bounds.lb < BigInt(info.min_len))) {
        Term* lb_concl = state_.mk_int_ge(len_x, state_.mk_int(static_cast<int64_t>(info.min_len)));
        state_.emit_lemma(lemma_exp, lb_concl, /*is_split=*/false);
    }

    // Emit max_len upper bound (and exact length/finite set) if DFA is acyclic.
    if (info.is_finite) {
        if (info.min_len == info.max_len) {
            if (!bounds.has_lb || !bounds.has_ub ||
                bounds.lb != BigInt(info.min_len) || bounds.ub != BigInt(info.max_len)) {
                Term* eq_concl = state_.th().mk_eq(
                    len_x, state_.mk_int(static_cast<int64_t>(info.min_len)));
                state_.emit_lemma(lemma_exp, eq_concl, /*is_split=*/false);
            }
        } else {
            if (!bounds.has_ub || bounds.ub > BigInt(info.max_len)) {
                Term* ub_concl = state_.mk_int_le(
                    len_x, state_.mk_int(static_cast<int64_t>(info.max_len)));
                state_.emit_lemma(lemma_exp, ub_concl, /*is_split=*/false);
            }
            // If exact finite length set has gaps and is small, emit exact disjunction.
            const uint32_t span_count = info.max_len - info.min_len + 1u;
            if (!info.finite_lengths.empty() &&
                info.finite_lengths.size() < span_count &&
                info.finite_lengths.size() <= 8) {
                std::vector<Term*> disjs;
                disjs.reserve(info.finite_lengths.size());
                for (uint32_t l : info.finite_lengths) {
                    disjs.push_back(state_.th().mk_eq(
                        len_x, state_.mk_int(static_cast<int64_t>(l))));
                }
                Term* concl = disjs.size() == 1 ? disjs[0] : state_.th().mk_or(disjs);
                state_.emit_lemma(lemma_exp, concl, /*is_split=*/false);
            }
        }
        return nullptr;
    }

    // Emit periodic modular linear progression when SCC cycle GCD period > 1
    // and strictly fewer than `period` residues are reachable at cyclic accepting states.
    if (info.period > 1 && !info.cyclic_progressions.empty() &&
        info.cyclic_progressions.size() < info.period) {
        // Filter acyclic-only lengths not already covered by a cyclic progression.
        std::vector<uint32_t> acyc_only;
        for (uint32_t l : info.acyclic_lengths) {
            uint32_t rem = l % info.period;
            bool covered = false;
            for (const auto& [r_rem, start] : info.cyclic_progressions) {
                if (r_rem == rem && l >= start) {
                    covered = true;
                    break;
                }
            }
            if (!covered) acyc_only.push_back(l);
        }

        const size_t total_disjs = acyc_only.size() + info.cyclic_progressions.size();
        if (total_disjs > 0 && total_disjs <= 8) {
            Term* key_args[2] = {x_term, state_.mk_int(static_cast<int64_t>(r))};
            Term* sk_k = state_.get_or_create_skolem("re_len_k", key_args, state_.int_sort());
            Term* zero = state_.mk_int(0);
            Term* per_t = state_.mk_int(static_cast<int64_t>(info.period));
            Term* k_nonneg = state_.mk_int_ge(sk_k, zero);
            Term* per_mul_k = state_.mk_int_mul(per_t, sk_k);

            std::vector<Term*> disjs;
            disjs.reserve(total_disjs);
            for (uint32_t l : acyc_only) {
                disjs.push_back(state_.th().mk_eq(len_x, state_.mk_int(static_cast<int64_t>(l))));
            }
            for (const auto& [/*rem*/ _, start] : info.cyclic_progressions) {
                Term* rhs = (start == 0)
                    ? per_mul_k
                    : state_.mk_int_add(state_.mk_int(static_cast<int64_t>(start)), per_mul_k);
                disjs.push_back(state_.th().mk_eq(len_x, rhs));
            }

            Term* body = disjs.size() == 1 ? disjs[0] : state_.th().mk_or(disjs);
            Term* concl = state_.th().mk_and(k_nonneg, body);
            state_.emit_lemma(lemma_exp, concl, /*is_split=*/false);
        }
    }

    return nullptr;
}

} // namespace helix::strings
