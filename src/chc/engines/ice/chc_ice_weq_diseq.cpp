#include "chc/engines/ice/chc_ice_weq_diseq.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <limits>
#include <unordered_set>
#include <vector>

namespace helix::chc {

namespace {

using namespace helix::strings;

bool extract_ustr(Term* t, UString& out) {
    t = strip_annotations(t);
    if (!t || !t->is_constant() || !t->as_const()->is_string()) return false;
    out = from_utf8(t->as_const()->raw_string());
    return true;
}

struct FlatAtom {
    TermVariable* var = nullptr;
    UString lit;
};

bool flatten_concat(Term* t, std::vector<FlatAtom>& out) {
    t = strip_annotations(t);
    if (!t) return false;
    if (t->is_variable() && t->sort()->real_sort()->is_string_sort()) {
        out.push_back(FlatAtom{t->as_var(), {}});
        return true;
    }
    UString u;
    if (extract_ustr(t, u)) {
        if (!u.empty()) out.push_back(FlatAtom{nullptr, std::move(u)});
        return true;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::STR_CONCAT) {
        for (Term* p : t->as_app()->parameters()) {
            if (!flatten_concat(p, out)) return false;
        }
        return true;
    }
    return false;
}

// Compute co-reachable states of a small derivative DFA built from `re`.
struct SmallDfa {
    std::vector<ReId> states;
    std::vector<uint8_t> acc;
    std::vector<uint8_t> co_reach;
    std::vector<ReTransitionListPtr> trans;
    bool ok = false;
};

SmallDfa build_small_dfa(SymbolicDerive& derive, ReId start, uint32_t max_states) {
    SmallDfa d;
    if (start == kInvalidRe) return d;
    std::unordered_map<ReId, uint32_t> id_map;
    std::deque<ReId> q;
    auto add = [&](ReId r) -> uint32_t {
        if (auto it = id_map.find(r); it != id_map.end()) return it->second;
        if (d.states.size() >= max_states) return UINT32_MAX;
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
            if (e.target == kReNone) continue;
            if (add(e.target) == UINT32_MAX) return d;
        }
    }
    const size_t n = d.states.size();
    std::vector<std::vector<uint32_t>> rev(n);
    for (uint32_t u = 0; u < n; ++u) {
        if (!d.trans[u]) continue;
        for (const auto& e : *d.trans[u]) {
            if (e.target == kReNone) continue;
            rev[id_map.at(e.target)].push_back(u);
        }
    }
    d.co_reach.assign(n, 0u);
    std::deque<uint32_t> bq;
    for (uint32_t i = 0; i < n; ++i) {
        if (d.acc[i]) { d.co_reach[i] = 1u; bq.push_back(i); }
    }
    while (!bq.empty()) {
        uint32_t u = bq.front();
        bq.pop_front();
        for (uint32_t p : rev[u]) {
            if (!d.co_reach[p]) { d.co_reach[p] = 1u; bq.push_back(p); }
        }
    }
    d.ok = true;
    return d;
}

std::unordered_map<ReId, uint32_t> index_states(const SmallDfa& d) {
    std::unordered_map<ReId, uint32_t> m;
    for (uint32_t i = 0; i < d.states.size(); ++i) m.emplace(d.states[i], i);
    return m;
}

std::optional<int64_t> max_len_of_re(SymbolicDerive& derive, ReId re, uint32_t max_states = 128) {
    if (re == kReNone) return 0;
    if (re == kReEps) return 0;
    if (re == kReAll) return std::nullopt;
    SmallDfa d = build_small_dfa(derive, re, max_states);
    if (!d.ok || !d.co_reach[0]) return std::nullopt;
    const auto id_map = index_states(d);
    const size_t n = d.states.size();
    // Detect cycle on co-reachable subgraph via DFS.
    std::vector<uint8_t> color(n, 0);
    std::vector<int64_t> dp(n, 0);
    auto dfs = [&](auto&& self, uint32_t u) -> int64_t {
        if (color[u] == 1) return -1; // cycle => unbounded
        if (color[u] == 2) return dp[u];
        color[u] = 1;
        int64_t best = 0;
        for (const auto& e : *d.trans[u]) {
            if (e.target == kReNone) continue;
            uint32_t v = id_map.at(e.target);
            if (!d.co_reach[v]) continue;
            int64_t sub = self(self, v);
            if (sub < 0) return -1;
            best = std::max(best, sub + 1);
        }
        color[u] = 2;
        dp[u] = best;
        return best;
    };
    int64_t ans = dfs(dfs, 0);
    if (ans < 0) return std::nullopt;
    return ans;
}

bool compute_flat_edge_chars(SymbolicDerive& derive,
                             const std::vector<FlatAtom>& flat,
                             const std::unordered_map<TermVariable*, ReId>& var_res,
                             bool from_end,
                             CharSet& out_chars,
                             bool& out_can_be_empty) {
    out_chars = CharSet::empty_set();
    out_can_be_empty = true;
    const size_t n = flat.size();
    for (size_t step = 0; step < n && out_can_be_empty; ++step) {
        const FlatAtom& a = flat[from_end ? (n - 1 - step) : step];
        if (!a.var) {
            if (!a.lit.empty()) {
                uint32_t cp = from_end ? a.lit.back() : a.lit.front();
                out_chars = out_chars.unite(CharSet::singleton(cp));
                out_can_be_empty = false;
            }
        } else {
            auto it = var_res.find(a.var);
            ReId re = (it != var_res.end()) ? it->second : kReAll;
            CharSet cs;
            bool emp = true;
            if (!WeqDiseqProver::edge_chars(derive, re, cs, emp, from_end)) {
                return false;
            }
            out_chars = out_chars.unite(cs);
            out_can_be_empty = emp;
        }
    }
    return true;
}

// Check single variable's exact possible first chars (for Lyndon-Schutzenberger).
bool var_first_chars(SymbolicDerive& derive,
                     TermVariable* v,
                     const std::unordered_map<TermVariable*, ReId>& var_res,
                     CharSet& out_cs,
                     bool& out_can_be_empty) {
    auto it = var_res.find(v);
    ReId re = (it != var_res.end()) ? it->second : kReAll;
    return WeqDiseqProver::edge_chars(derive, re, out_cs, out_can_be_empty, false);
}

// Check exact single-var equality definitions inside a conjunction (with 1-pass expansion).
ReId compile_single_var_re(SymbolicDerive& derive, Term* f, TermVariable* tv) {
    f = strip_annotations(f);
    if (!f || !f->is_application()) return kInvalidRe;
    auto* a = f->as_app();
    std::string_view fn = a->function()->name();
    auto ps = a->parameters();
    if (fn == smtlib::NOT && ps.size() == 1) {
        ReId r = compile_single_var_re(derive, ps[0], tv);
        return (r == kInvalidRe) ? kInvalidRe : derive.mk_comp(r);
    }
    if ((fn == smtlib::STR_IN_RE || fn == smtlib::STR_IN_RE_LEGACY) && ps.size() == 2 &&
        strip_annotations(ps[0]) == tv) {
        return derive.compile(ps[1]);
    }
    if (fn == smtlib::EQUALS && ps.size() == 2) {
        UString u;
        if (strip_annotations(ps[0]) == tv && extract_ustr(ps[1], u)) return derive.mk_string(u);
        if (strip_annotations(ps[1]) == tv && extract_ustr(ps[0], u)) return derive.mk_string(u);
    }
    if (fn == smtlib::STR_PREFIXOF && ps.size() == 2) {
        UString u;
        if (strip_annotations(ps[1]) == tv && extract_ustr(ps[0], u)) {
            return derive.mk_concat(derive.mk_string(u), kReAll);
        }
    }
    if (fn == smtlib::STR_SUFFIXOF && ps.size() == 2) {
        UString u;
        if (strip_annotations(ps[1]) == tv && extract_ustr(ps[0], u)) {
            return derive.mk_concat(kReAll, derive.mk_string(u));
        }
    }
    if (fn == smtlib::STR_CONTAINS && ps.size() == 2) {
        UString u;
        if (strip_annotations(ps[0]) == tv && extract_ustr(ps[1], u)) {
            return u.empty() ? kReAll : derive.mk_concat(derive.mk_concat(kReAll, derive.mk_string(u)), kReAll);
        }
    }
    return kInvalidRe;
}

} // namespace

// =========================================================================
// WeqDiseqProver
// =========================================================================

bool WeqDiseqProver::char_count_bounds(SymbolicDerive& derive,
                                        ReId re,
                                        uint32_t cp,
                                        CharCountBounds& out,
                                        uint32_t max_states) {
    out = CharCountBounds{0, std::nullopt};
    if (re == kInvalidRe) return false;
    if (re == kReNone) { out = CharCountBounds{0, 0}; return true; }
    if (re == kReEps) { out = CharCountBounds{0, 0}; return true; }
    if (re == kReAll) { out = CharCountBounds{0, std::nullopt}; return true; }

    SmallDfa d = build_small_dfa(derive, re, max_states);
    if (!d.ok || !d.co_reach[0]) return false;
    const auto id_map = index_states(d);
    const size_t n = d.states.size();

    // 1. Minimum count of `cp` along any accepting path via 0-1 BFS!
    const int64_t kInf = std::numeric_limits<int64_t>::max() / 4;
    std::vector<int64_t> dist(n, kInf);
    std::deque<uint32_t> dq;
    dist[0] = 0;
    dq.push_front(0);
    while (!dq.empty()) {
        uint32_t u = dq.front();
        dq.pop_front();
        for (const auto& e : *d.trans[u]) {
            if (e.target == kReNone) continue;
            uint32_t v = id_map.at(e.target);
            if (!d.co_reach[v]) continue;
            // Weight 0 if transition allows ANY char != cp; weight 1 iff ONLY cp is allowed.
            const bool must_cp = (e.chars.is_singleton() && e.chars.contains(cp));
            const int64_t w = must_cp ? 1 : 0;
            if (dist[u] + w < dist[v]) {
                dist[v] = dist[u] + w;
                if (w == 0) dq.push_front(v);
                else dq.push_back(v);
            }
        }
    }
    int64_t best_min = kInf;
    for (uint32_t i = 0; i < n; ++i) {
        if (d.acc[i] && dist[i] < best_min) best_min = dist[i];
    }
    if (best_min == kInf) return false;
    out.min_count = best_min;

    // 2. Maximum count of `cp`: check whether any co-reachable state can take a `cp` edge
    //    inside a cycle (if not, simple longest-path DP gives exact upper bound!).
    bool can_hit_cp = false;
    for (uint32_t u = 0; u < n; ++u) {
        if (!d.co_reach[u]) continue;
        for (const auto& e : *d.trans[u]) {
            if (e.target == kReNone) continue;
            uint32_t v = id_map.at(e.target);
            if (d.co_reach[v] && e.chars.contains(cp)) {
                can_hit_cp = true;
                break;
            }
        }
        if (can_hit_cp) break;
    }
    if (!can_hit_cp) {
        out.max_count = 0;
        return true;
    }

    // Check if any cycle containing a `cp`-edge exists on co-reachable states.
    std::vector<std::vector<std::pair<uint32_t, bool>>> adj(n);
    for (uint32_t u = 0; u < n; ++u) {
        if (!d.co_reach[u]) continue;
        for (const auto& e : *d.trans[u]) {
            if (e.target == kReNone) continue;
            uint32_t v = id_map.at(e.target);
            if (!d.co_reach[v]) continue;
            adj[u].emplace_back(v, e.chars.contains(cp));
        }
    }
    // Check via Bellman-Ford style reachability: does any edge (u -> v) with cp allow u reachable from v?
    bool unbounded = false;
    for (uint32_t u = 0; u < n && !unbounded; ++u) {
        if (!d.co_reach[u]) continue;
        for (const auto& [v, has_cp] : adj[u]) {
            if (!has_cp) continue;
            std::vector<uint8_t> vis(n, 0);
            std::deque<uint32_t> q{v};
            vis[v] = 1;
            while (!q.empty()) {
                uint32_t x = q.front();
                q.pop_front();
                if (x == u) { unbounded = true; break; }
                for (const auto& [y, _] : adj[x]) {
                    if (!vis[y]) { vis[y] = 1; q.push_back(y); }
                }
            }
            if (unbounded) break;
        }
    }
    if (unbounded) {
        out.max_count = std::nullopt;
        return true;
    }
    // No cycle contains a cp-edge: bounded relaxation computes exact max count!
    std::vector<int64_t> mx(n, -1);
    mx[0] = 0;
    for (size_t iter = 0; iter < n * 2; ++iter) {
        bool ch = false;
        for (uint32_t u = 0; u < n; ++u) {
            if (mx[u] < 0) continue;
            for (const auto& [v, has_cp] : adj[u]) {
                int64_t cand = mx[u] + (has_cp ? 1 : 0);
                if (cand > mx[v]) { mx[v] = cand; ch = true; }
            }
        }
        if (!ch) break;
    }
    int64_t best_max = 0;
    for (uint32_t i = 0; i < n; ++i) {
        if (d.acc[i] && mx[i] > best_max) best_max = mx[i];
    }
    out.max_count = best_max;
    return true;
}

bool WeqDiseqProver::edge_chars(SymbolicDerive& derive,
                                ReId re,
                                CharSet& out_chars,
                                bool& out_can_be_empty,
                                bool from_end,
                                uint32_t max_states) {
    out_chars = CharSet::empty_set();
    out_can_be_empty = true;
    if (re == kInvalidRe) return false;
    if (re == kReNone) { out_can_be_empty = false; return true; }
    if (re == kReEps) { out_can_be_empty = true; return true; }
    if (re == kReAll) { out_chars = CharSet::full(); out_can_be_empty = true; return true; }

    SmallDfa d = build_small_dfa(derive, re, max_states);
    if (!d.ok) return false;
    out_can_be_empty = (d.acc[0] != 0);
    if (!from_end) {
        const auto id_map = index_states(d);
        for (const auto& e : *d.trans[0]) {
            if (e.target == kReNone) continue;
            uint32_t v = id_map.at(e.target);
            if (d.co_reach[v]) out_chars = out_chars.unite(e.chars);
        }
        return true;
    }
    const auto id_map = index_states(d);
    for (uint32_t u = 0; u < d.states.size(); ++u) {
        if (!d.co_reach[u]) continue;
        for (const auto& e : *d.trans[u]) {
            if (e.target == kReNone) continue;
            uint32_t v = id_map.at(e.target);
            if (d.acc[v]) out_chars = out_chars.unite(e.chars);
        }
    }
    return true;
}

bool WeqDiseqProver::disprove_eq(SymbolicDerive& derive,
                                  Term* lhs_t,
                                  Term* rhs_t,
                                  const std::unordered_map<TermVariable*, ReId>& var_res,
                                  std::string* out_reason) {
    std::vector<FlatAtom> lhs, rhs;
    if (!flatten_concat(lhs_t, lhs) || !flatten_concat(rhs_t, rhs)) return false;

    // Rule 1: Edge-character disjointness (first and last char).
    {
        CharSet lf, rf, ll, rl;
        bool le = false, re = false;
        if (compute_flat_edge_chars(derive, lhs, var_res, false, lf, le) &&
            compute_flat_edge_chars(derive, rhs, var_res, false, rf, re)) {
            if (!le && !re && !lf.intersects(rf)) {
                if (out_reason) *out_reason = "disjoint-first-char";
                return true;
            }
        }
        if (compute_flat_edge_chars(derive, lhs, var_res, true, ll, le) &&
            compute_flat_edge_chars(derive, rhs, var_res, true, rl, re)) {
            if (!le && !re && !ll.intersects(rl)) {
                if (out_reason) *out_reason = "disjoint-last-char";
                return true;
            }
        }
    }

    // Collect variable coefficients and constant diff across lhs - rhs.
    std::unordered_map<TermVariable*, int64_t> var_coeff;
    for (const auto& a : lhs) if (a.var) var_coeff[a.var] += 1;
    for (const auto& a : rhs) if (a.var) var_coeff[a.var] -= 1;

    // Rule 2: Exact length-bound imbalance.
    {
        int64_t c_diff = 0;
        for (const auto& a : lhs) if (!a.var) c_diff += static_cast<int64_t>(a.lit.size());
        for (const auto& a : rhs) if (!a.var) c_diff -= static_cast<int64_t>(a.lit.size());
        int64_t min_d = c_diff, max_d = c_diff;
        bool min_ok = true, max_ok = true;
        for (const auto& [v, coef] : var_coeff) {
            if (coef == 0) continue;
            auto it = var_res.find(v);
            ReId re = (it != var_res.end()) ? it->second : kReAll;
            uint32_t mn = derive.syntactic_min_len(re);
            if (mn == UINT32_MAX) return true; // empty var guard => vacuously unsat
            auto mx = max_len_of_re(derive, re);
            if (coef > 0) {
                min_d += coef * static_cast<int64_t>(mn);
                if (mx.has_value()) max_d += coef * (*mx);
                else max_ok = false;
            } else {
                if (mx.has_value()) min_d += coef * (*mx);
                else min_ok = false;
                max_d += coef * static_cast<int64_t>(mn);
            }
        }
        if ((min_ok && min_d > 0) || (max_ok && max_d < 0)) {
            if (out_reason) *out_reason = "length-imbalance";
            return true;
        }
    }

    // Rule 3: Exact Parikh character-count homomorphism imbalance (#ch(lhs) != #ch(rhs)).
    {
        std::unordered_set<uint32_t> chars;
        auto add_re_chars = [&](ReId re) {
            if (re == kReAll || re == kReNone || re == kReEps) return;
            SmallDfa d = build_small_dfa(derive, re, 64);
            if (!d.ok) return;
            for (const auto& tl : d.trans) {
                if (!tl) continue;
                for (const auto& e : *tl) {
                    if (e.chars.is_singleton() && chars.size() < 16) {
                        chars.insert(*e.chars.min_char());
                    }
                }
            }
        };
        for (const auto& a : lhs) if (!a.var) for (uint32_t cp : a.lit) if (chars.size() < 16) chars.insert(cp);
        for (const auto& a : rhs) if (!a.var) for (uint32_t cp : a.lit) if (chars.size() < 16) chars.insert(cp);
        for (const auto& [v, _] : var_coeff) {
            if (auto it = var_res.find(v); it != var_res.end()) add_re_chars(it->second);
        }

        for (uint32_t cp : chars) {
            int64_t c_diff = 0;
            for (const auto& a : lhs) if (!a.var) for (uint32_t x : a.lit) if (x == cp) ++c_diff;
            for (const auto& a : rhs) if (!a.var) for (uint32_t x : a.lit) if (x == cp) --c_diff;
            int64_t min_d = c_diff, max_d = c_diff;
            bool min_ok = true, max_ok = true;
            for (const auto& [v, coef] : var_coeff) {
                if (coef == 0) continue;
                auto it = var_res.find(v);
                ReId re = (it != var_res.end()) ? it->second : kReAll;
                CharCountBounds cb;
                if (!char_count_bounds(derive, re, cp, cb)) {
                    min_ok = false;
                    max_ok = false;
                    break;
                }
                if (coef > 0) {
                    min_d += coef * cb.min_count;
                    if (cb.max_count.has_value()) max_d += coef * (*cb.max_count);
                    else max_ok = false;
                } else {
                    if (cb.max_count.has_value()) min_d += coef * (*cb.max_count);
                    else min_ok = false;
                    max_d += coef * cb.min_count;
                }
            }
            if ((min_ok && min_d > 0) || (max_ok && max_d < 0)) {
                if (out_reason) *out_reason = "parikh-count-imbalance";
                return true;
            }
        }
    }

    // Rule 4: Lyndon-Schutzenberger quadratic commutativity cancellation.
    // Strip any identical leading/trailing atoms first.
    size_t l0 = 0, r0 = 0, l1 = lhs.size(), r1 = rhs.size();
    while (l0 < l1 && r0 < r1 && lhs[l0].var && lhs[l0].var == rhs[r0].var) { ++l0; ++r0; }
    while (l1 > l0 && r1 > r0 && lhs[l1 - 1].var && lhs[l1 - 1].var == rhs[r1 - 1].var) { --l1; --r1; }
    const size_t llen = l1 - l0;
    const size_t rlen = r1 - r0;

    // 4a. A B = B A (non-empty A, B with disjoint first characters) => contradiction.
    if (llen == 2 && rlen == 2 && lhs[l0].var && lhs[l0 + 1].var &&
        rhs[r0].var && rhs[r0 + 1].var &&
        lhs[l0].var == rhs[r0 + 1].var && lhs[l0 + 1].var == rhs[r0].var &&
        lhs[l0].var != lhs[l0 + 1].var) {
        CharSet fa, fb;
        bool ea = true, eb = true;
        if (var_first_chars(derive, lhs[l0].var, var_res, fa, ea) &&
            var_first_chars(derive, lhs[l0 + 1].var, var_res, fb, eb) &&
            !ea && !eb && !fa.intersects(fb)) {
            if (out_reason) *out_reason = "lyndon-schutzenberger-comm";
            return true;
        }
    }

    // 4b. Z Y X = X X Z (and symmetric X X Z = Z Y X):
    //   |X| = |Y|; by Levi's lemma + Lyndon-Schutzenberger:
    //     |Z| == |X|  => Y = X                       (needs first(X) /\ first(Y) == 0)
    //     |Z| <  |X|  => X = Z u, Y = u Z, Z u = u Z (needs first(Z) /\ first(Y) == 0)
    //     |Z| >  |X|  => Z = X^k r, X = r s, Y = s r, r s = s r (needs first(X) /\ first(Y) == 0)
    auto check_zyx_xxz = [&](size_t s0, size_t e0, const std::vector<FlatAtom>& a,
                             size_t s1, size_t e1, const std::vector<FlatAtom>& b) -> bool {
        if (e0 - s0 != 3 || e1 - s1 != 3) return false;
        TermVariable* Z = a[s0].var;
        TermVariable* Y = a[s0 + 1].var;
        TermVariable* X = a[s0 + 2].var;
        if (!X || !Y || !Z || X == Y || Y == Z || X == Z) return false;
        if (b[s1].var != X || b[s1 + 1].var != X || b[s1 + 2].var != Z) return false;
        CharSet fx, fy, fz;
        bool ex = true, ey = true, ez = true;
        if (!var_first_chars(derive, X, var_res, fx, ex) ||
            !var_first_chars(derive, Y, var_res, fy, ey) ||
            !var_first_chars(derive, Z, var_res, fz, ez)) {
            return false;
        }
        if (ex || ey) return false;
        if (!fx.intersects(fy) && !fz.intersects(fy)) {
            if (out_reason) *out_reason = "lyndon-schutzenberger-zyx-xxz";
            return true;
        }
        return false;
    };
    if (check_zyx_xxz(l0, l1, lhs, r0, r1, rhs) ||
        check_zyx_xxz(r0, r1, rhs, l0, l1, lhs)) {
        return true;
    }

    return false;
}

bool WeqDiseqProver::try_refute_clause_conjuncts(Theory& th,
                                                  Term* neg_clause,
                                                  std::string* out_reason) {
    (void)th;
    if (!neg_clause) return false;
    std::vector<Term*> conjs;
    flatten_conjunction(neg_clause, conjs);

    SymbolicDerive derive;
    std::unordered_map<TermVariable*, ReId> var_res;
    auto add_re = [&](TermVariable* v, ReId r) {
        auto it = var_res.find(v);
        var_res[v] = (it == var_res.end()) ? r : derive.mk_inter(it->second, r);
    };
    std::vector<std::pair<Term*, Term*>> str_eqs;

    for (Term* cj : conjs) {
        cj = strip_annotations(cj);
        if (!cj) continue;
        auto fvs = cj->free_vars();
        if (fvs.size() == 1 && fvs[0]->sort()->real_sort()->is_string_sort()) {
            ReId r = compile_single_var_re(derive, cj, fvs[0]);
            if (r != kInvalidRe) {
                add_re(fvs[0], r);
                continue;
            }
        }
        if (cj->is_application() && cj->as_app()->function()->name() == smtlib::EQUALS &&
            cj->as_app()->num_params() == 2) {
            Term* a = strip_annotations(cj->as_app()->param(0));
            Term* b = strip_annotations(cj->as_app()->param(1));
            if (a && b && a->sort()->real_sort()->is_string_sort()) {
                str_eqs.emplace_back(a, b);
            }
        }
    }

    if (str_eqs.empty()) return false;

    // Build simple variable-definition substitution map from `(= var concat_expr)`.
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> var_defs;
    for (const auto& [a, b] : str_eqs) {
        if (a->is_variable() && !term_contains_var(b, a->as_var()) && !var_defs.count(a)) {
            var_defs.emplace(a, b);
        } else if (b->is_variable() && !term_contains_var(a, b->as_var()) && !var_defs.count(b)) {
            var_defs.emplace(b, a);
        }
    }

    // Check every pair of string equalities after substituting known variable definitions.
    for (size_t i = 0; i < str_eqs.size(); ++i) {
        Term* a = str_eqs[i].first;
        Term* b = str_eqs[i].second;
        if (disprove_eq(derive, a, b, var_res, out_reason)) return true;
    }
    // Check transitive pair `L = expr1 /\ R = expr2 /\ L = R` (e.g. from `not (distinct L R)`!).
    if (var_defs.size() >= 2) {
        for (const auto& [a, b] : str_eqs) {
            auto ita = var_defs.find(a);
            auto itb = var_defs.find(b);
            if (ita != var_defs.end() && itb != var_defs.end() && ita->second != itb->second) {
                if (disprove_eq(derive, ita->second, itb->second, var_res, out_reason)) return true;
            }
        }
    }
    return false;
}

} // namespace helix::chc
