#include "proof/proof_simplifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/resolute_rules.hpp"
#include "theory/cclosure/cc_term.hpp"

#include <algorithm>
#include <functional>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

Term* unwrap_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

Term* strip_neg(Term* t, bool& is_neg) {
    t = unwrap_annot(t);
    is_neg = false;
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        is_neg = !is_neg;
        t = unwrap_annot(t->as_app()->param(0));
    }
    return t;
}

Term* norm_lit(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) {
            atom = th.term(th.get_equals_fun(a->sort()->real_sort()), b, a);
        }
    }
    return neg ? th.term(th.not_fun(), atom) : atom;
}

constexpr uint32_t kNoLit = UINT32_MAX;

struct LitInterner {
    Theory& th;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> raw_to_id;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> atom_to_even;
    uint32_t next_even = 0;

    uint32_t intern(Term* t) {
        t = unwrap_annot(t);
        if (!t) return kNoLit;
        if (auto it = raw_to_id.find(t); it != raw_to_id.end()) return it->second;
        bool neg = false;
        Term* atom = strip_neg(t, neg);
        if (!atom) return kNoLit;
        if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
            atom->as_app()->num_params() == 2) {
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (b->id() < a->id()) {
                atom = th.term(th.get_equals_fun(a->sort()->real_sort()), b, a);
            }
        }
        auto [ait, ins] = atom_to_even.emplace(atom, next_even);
        if (ins) next_even += 2;
        uint32_t id = neg ? (ait->second | 1u) : ait->second;
        raw_to_id.emplace(t, id);
        return id;
    }

    static constexpr uint32_t neg_of(uint32_t id) noexcept { return id ^ 1u; }
};

using LitVec = std::vector<uint32_t>;

inline bool lit_contains(const LitVec& v, uint32_t id) noexcept {
    if (v.size() <= 16) {
        for (uint32_t x : v) {
            if (x == id) return true;
            if (x > id) return false;
        }
        return false;
    }
    return std::binary_search(v.begin(), v.end(), id);
}

inline void lit_sort_unique(LitVec& v) {
    if (v.size() <= 1) return;
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
}

inline LitVec extract_lit_ids(LitInterner& li, Term* ct) {
    ct = unwrap_annot(ct);
    LitVec out;
    if (!ct || ct == li.th.false_term()) return out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        const auto& ps = ct->as_app()->parameters();
        out.reserve(ps.size());
        for (Term* p : ps) out.push_back(li.intern(p));
        lit_sort_unique(out);
        return out;
    }
    out.push_back(li.intern(ct));
    return out;
}

inline LitVec resolve_lit_vecs(const LitVec& a, uint32_t drop_a, bool skip_a,
                               const LitVec& b, uint32_t drop_b, bool skip_b) {
    LitVec out;
    size_t i = skip_a ? a.size() : 0, j = skip_b ? b.size() : 0;
    size_t na = a.size(), nb = b.size();
    out.reserve((na - i) + (nb - j));
    while (i < na && j < nb) {
        uint32_t x = a[i];
        if (x == drop_a) { ++i; continue; }
        uint32_t y = b[j];
        if (y == drop_b) { ++j; continue; }
        if (x < y) { out.push_back(x); ++i; }
        else if (y < x) { out.push_back(y); ++j; }
        else { out.push_back(x); ++i; ++j; }
    }
    while (i < na) {
        uint32_t x = a[i++];
        if (x != drop_a) out.push_back(x);
    }
    while (j < nb) {
        uint32_t y = b[j++];
        if (y != drop_b) out.push_back(y);
    }
    return out;
}

inline void intersect_lit_vec_inplace(LitVec& acc, const LitVec& inc) {
    size_t i = 0, j = 0, w = 0;
    const size_t na = acc.size(), nb = inc.size();
    while (i < na && j < nb) {
        if (acc[i] < inc[j]) ++i;
        else if (inc[j] < acc[i]) ++j;
        else { acc[w++] = acc[i++]; ++j; }
    }
    acc.resize(w);
}

// Dense 0..N-1 node indexer backed by Term::tmp_ctr (restored to 0 on destruction).
struct DagIndexer {
    std::vector<Term*> nodes;
    DagIndexer() = default;
    ~DagIndexer() {
        for (Term* t : nodes) t->tmp_ctr = 0;
    }
    DagIndexer(const DagIndexer&) = delete;
    DagIndexer& operator=(const DagIndexer&) = delete;

    uint32_t get_or_add(Term* t, bool& added) {
        if (t->tmp_ctr > 0) {
            added = false;
            return static_cast<uint32_t>(t->tmp_ctr - 1);
        }
        added = true;
        nodes.push_back(t);
        t->tmp_ctr = static_cast<int32_t>(nodes.size());
        return static_cast<uint32_t>(nodes.size() - 1);
    }

    int32_t find(Term* t) const noexcept {
        return t->tmp_ctr - 1;
    }

    size_t size() const noexcept { return nodes.size(); }
};

inline bool is_res_term(Term* node) noexcept {
    Term* raw = unwrap_annot(node);
    return raw && raw->is_application() && raw->as_app()->function()->name() == "res" &&
           raw->as_app()->num_params() == 3;
}

size_t count_dag_nodes(Term* root) {
    if (!root) return 0;
    DagIndexer idx;
    bool added = false;
    idx.get_or_add(root, added);
    for (size_t i = 0; i < idx.nodes.size(); ++i) {
        Term* raw = unwrap_annot(idx.nodes[i]);
        if (raw && raw->is_application() && raw->as_app()->function()->name() == "res" &&
            raw->as_app()->num_params() == 3) {
            Term* p1 = raw->as_app()->param(1);
            Term* p2 = raw->as_app()->param(2);
            if (p1) idx.get_or_add(p1, added);
            if (p2) idx.get_or_add(p2, added);
        }
    }
    return idx.size();
}

struct ResKey {
    uint32_t piv;
    Term* p1;
    Term* p2;
    bool operator==(const ResKey& o) const noexcept {
        return piv == o.piv && p1 == o.p1 && p2 == o.p2;
    }
};

struct ResKeyHash {
    size_t operator()(const ResKey& k) const noexcept {
        size_t h = static_cast<size_t>(k.piv) * 0x9e3779b97f4a7c15ULL;
        h ^= hash_utils::hash_ptr(k.p1) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        h ^= hash_utils::hash_ptr(k.p2) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

struct SimpInfo {
    Term* node = nullptr;
    LitVec lits;
    uint32_t raw_leaf = kNoLit; // unsplit normalized leaf formula (handles unit `(or ...)` clauses)
};

bool is_eq_pair(Term* t, Term*& a, Term*& b);

bool is_exact_atomic_eq_axiom(ResoluteRule rule, const std::vector<Term*>& lits) {
    if (rule == ResoluteRule::REFL) {
        Term *a = nullptr, *b = nullptr;
        return lits.size() == 1 && is_eq_pair(lits[0], a, b) && a == b;
    }
    if (rule == ResoluteRule::SYMM) {
        if (lits.size() != 2) return false;
        for (int k = 0; k < 2; ++k) {
            bool n0 = false, n1 = false;
            Term* at0 = strip_neg(lits[k], n0);
            Term* at1 = strip_neg(lits[1 - k], n1);
            Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
            if (n0 && !n1 && is_eq_pair(at0, a0, a1) && is_eq_pair(at1, b0, b1) &&
                a0 == b1 && a1 == b0) {
                return true;
            }
        }
        return false;
    }
    if (rule == ResoluteRule::CONG) {
        if (lits.size() < 2) return false;
        Term* concl = unwrap_annot(lits.back());
        Term *fa = nullptr, *fb = nullptr;
        if (!is_eq_pair(concl, fa, fb) || !fa->is_application() || !fb->is_application() ||
            fa->as_app()->function() != fb->as_app()->function() ||
            fa->as_app()->num_params() != fb->as_app()->num_params() ||
            fa->as_app()->num_params() + 1 != lits.size()) {
            return false;
        }
        for (size_t i = 0; i < fa->as_app()->num_params(); ++i) {
            bool ng = false;
            Term* at = strip_neg(lits[i], ng);
            Term *ea = nullptr, *eb = nullptr;
            if (!ng || !is_eq_pair(at, ea, eb)) return false;
            if (ea != fa->as_app()->param(i) ||
                eb != fb->as_app()->param(i)) {
                return false;
            }
        }
        return true;
    }
    if (rule == ResoluteRule::TRANS) {
        if (lits.size() < 3) return false;
        bool pneg = false;
        Term* pat = strip_neg(lits.back(), pneg);
        Term *pa = nullptr, *pb = nullptr;
        if (pneg || !is_eq_pair(pat, pa, pb)) return false;
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> adj;
        for (size_t i = 0; i + 1 < lits.size(); ++i) {
            bool ng = false;
            Term* at = strip_neg(lits[i], ng);
            Term *ea = nullptr, *eb = nullptr;
            if (!ng || !is_eq_pair(at, ea, eb)) return false;
            adj[ea].push_back(eb);
            adj[eb].push_back(ea);
        }
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{pa};
        std::vector<Term*> q{pa};
        for (size_t qi = 0; qi < q.size(); ++qi) {
            if (q[qi] == pb) return true;
            auto it = adj.find(q[qi]);
            if (it == adj.end()) continue;
            for (Term* nxt : it->second) {
                if (vis.insert(nxt).second) q.push_back(nxt);
            }
        }
        return false;
    }
    return false;
}

std::vector<Term*> extract_raw_or_lits(Term* t) {
    t = unwrap_annot(t);
    std::vector<Term*> out;
    if (!t) return out;
    if (t->is_application() && t->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : t->as_app()->parameters()) out.push_back(unwrap_annot(p));
    } else {
        out.push_back(t);
    }
    return out;
}

Term* lower_coarse_eq_leaves(Theory& th, Term* root) {
    if (!root) return nullptr;
    FunctionSymbol* axiom_fn = nullptr;
    FunctionSymbol* res_fn = nullptr;
    auto ensure_fns = [&]() {
        if (axiom_fn && res_fn) return;
        Sort* bs = th.bool_sort();
        Sort* p1[1] = {bs};
        Sort* p3[3] = {bs, bs, bs};
        axiom_fn = th.get_or_create_instantiated_fun("axiom", {}, p1, bs, FunctionSymbol::INTERNAL);
        res_fn = th.get_or_create_instantiated_fun("res", {}, p3, bs, FunctionSymbol::INTERNAL);
    };
    DagIndexer idx;
    bool added = false;
    idx.get_or_add(root, added);
    std::vector<std::pair<int32_t, int32_t>> children;
    for (size_t i = 0; i < idx.nodes.size(); ++i) {
        Term* node = idx.nodes[i];
        if (is_res_term(node)) {
            auto* app = unwrap_annot(node)->as_app();
            int32_t c1 = static_cast<int32_t>(idx.get_or_add(app->param(1), added));
            int32_t c2 = static_cast<int32_t>(idx.get_or_add(app->param(2), added));
            children.emplace_back(c1, c2);
        } else {
            children.emplace_back(-1, -1);
        }
    }
    const size_t n = idx.size();
    std::vector<uint8_t> vis(n, 0);
    std::vector<uint32_t> order;
    order.reserve(n);
    std::vector<std::pair<uint32_t, bool>> st{{0, false}};
    while (!st.empty()) {
        auto [id, post] = st.back();
        st.pop_back();
        if (post) { order.push_back(id); continue; }
        if (vis[id]) continue;
        vis[id] = 1;
        st.push_back({id, true});
        auto [c1, c2] = children[id];
        if (c2 >= 0 && !vis[c2]) st.push_back({static_cast<uint32_t>(c2), false});
        if (c1 >= 0 && !vis[c1]) st.push_back({static_cast<uint32_t>(c1), false});
    }
    std::vector<Term*> rebuilt(n, nullptr);
    for (uint32_t id : order) {
        auto [c1, c2] = children[id];
        Term* node = idx.nodes[id];
        if (c1 < 0) {
            rebuilt[id] = node;
            Term* raw = unwrap_annot(node);
            if (!raw || !raw->is_application()) continue;
            auto* app = raw->as_app();
            if (app->function()->name() != "axiom" || app->num_params() != 1) continue;
            Term* arg = app->param(0);
            if (!arg || !arg->is_annotated()) continue;
            ResoluteRule rule = ResoluteRule::AXIOM;
            bool has_rule = false;
            for (const auto& an : arg->as_annot()->annotations()) {
                if (parse_resolute_rule(an.key, rule)) { has_rule = true; break; }
            }
            if (!has_rule || (rule != ResoluteRule::CONG && rule != ResoluteRule::TRANS &&
                              rule != ResoluteRule::SYMM && rule != ResoluteRule::REFL)) {
                continue;
            }
            std::vector<Term*> lits = extract_raw_or_lits(arg);
            if (is_exact_atomic_eq_axiom(rule, lits)) continue;
            ensure_fns();
            Term* lowered = ProofSimplifier::elaborate_cc_lemma_terms(th, lits, axiom_fn, res_fn);
            if (!lowered) lowered = ProofSimplifier::elaborate_la_eq_lemma(th, lits, axiom_fn, res_fn);
            if (lowered) rebuilt[id] = lowered;
            continue;
        }
        Term* np1 = rebuilt[c1];
        Term* np2 = rebuilt[c2];
        auto* app = unwrap_annot(node)->as_app();
        if (np1 == app->param(1) && np2 == app->param(2)) rebuilt[id] = node;
        else rebuilt[id] = th.term(app->function(), app->param(0), np1, np2);
    }
    return rebuilt[0];
}

} // namespace

Term* ProofSimplifier::simplify(Theory& th, Term* proof_term, ProofSimplifyStats* out_stats) {
    if (!proof_term) return nullptr;
    proof_term = lower_coarse_eq_leaves(th, proof_term);
    ProofSimplifyStats st_local;
    LitInterner li{th, {}, {}, 0};

    auto run_bottom_up = [&](Term* root, size_t* out_nodes) -> Term* {
        // Assign dense IDs in BFS order; reverse order is a valid bottom-up topological order.
        DagIndexer idx;
        bool added = false;
        idx.get_or_add(root, added);
        std::vector<std::pair<int32_t, int32_t>> children;
        for (size_t i = 0; i < idx.nodes.size(); ++i) {
            Term* node = idx.nodes[i];
            if (is_res_term(node)) {
                auto* app = unwrap_annot(node)->as_app();
                Term* p1 = app->param(1);
                Term* p2 = app->param(2);
                int32_t c1 = p1 ? static_cast<int32_t>(idx.get_or_add(p1, added)) : -1;
                int32_t c2 = p2 ? static_cast<int32_t>(idx.get_or_add(p2, added)) : -1;
                children.emplace_back(c1, c2);
            } else {
                children.emplace_back(-1, -1);
            }
        }
        const size_t n = idx.size();
        if (out_nodes) *out_nodes = n;
        // Assign dense IDs for all reachable nodes; post-order DFS gives bottom-up topological order.
        std::vector<uint8_t> vis(n, 0);
        std::vector<uint32_t> order;
        order.reserve(n);
        std::vector<std::pair<uint32_t, bool>> st{{0, false}};
        while (!st.empty()) {
            auto [id, post] = st.back();
            st.pop_back();
            if (post) {
                order.push_back(id);
                continue;
            }
            if (vis[id]) continue;
            vis[id] = 1;
            st.push_back({id, true});
            auto [c1, c2] = children[id];
            if (c2 >= 0 && !vis[c2]) st.push_back({static_cast<uint32_t>(c2), false});
            if (c1 >= 0 && !vis[c1]) st.push_back({static_cast<uint32_t>(c1), false});
        }

        std::vector<SimpInfo> memo(n);
        std::unordered_map<ResKey, Term*, ResKeyHash> cse_res;
        cse_res.reserve(n);

        for (uint32_t id : order) {
            Term* node = idx.nodes[id];
            Term* raw = unwrap_annot(node);
            if (!raw || !raw->is_application()) {
                memo[id] = {node, {}, kNoLit};
                continue;
            }
            auto* app = raw->as_app();
            if (app->function()->name() != "res" || app->num_params() != 3) {
                if (app->function()->name() == "quant" && app->num_params() == 3) {
                    Term* eq_q = th.term(th.get_equals_fun(th.bool_sort()),
                                         unwrap_annot(app->param(0)), unwrap_annot(app->param(1)));
                    uint32_t lid = li.intern(eq_q);
                    memo[id] = {node, {lid}, lid};
                    continue;
                }
                LitVec ls = (app->num_params() == 1) ? extract_lit_ids(li, app->param(0)) : LitVec{};
                uint32_t rl = (app->num_params() == 1) ? li.intern(app->param(0)) : kNoLit;
                memo[id] = {node, std::move(ls), rl};
                continue;
            }
            auto [c1, c2] = children[id];
            const auto& i1 = memo[c1];
            const auto& i2 = memo[c2];
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            uint32_t piv = li.intern(app->param(0));
            uint32_t npiv = LitInterner::neg_of(piv);
            bool p1_pos = lit_contains(i1.lits, piv);
            bool p1_neg = lit_contains(i1.lits, npiv);
            bool p2_pos = lit_contains(i2.lits, piv);
            bool p2_neg = lit_contains(i2.lits, npiv);
            bool p1_unit_pos = !p1_pos && i1.raw_leaf == piv;
            bool p1_unit_neg = !p1_neg && i1.raw_leaf == npiv;
            bool p2_unit_pos = !p2_pos && i2.raw_leaf == piv;
            bool p2_unit_neg = !p2_neg && i2.raw_leaf == npiv;
            bool use_p1_unit = false, use_p2_unit = false;
            bool dir1 = p1_pos && p2_neg;
            bool dir2 = p1_neg && p2_pos;
            if (!dir1 && !dir2) {
                if ((p1_pos || p1_unit_pos) && (p2_neg || p2_unit_neg)) {
                    dir1 = true; use_p1_unit = p1_unit_pos; use_p2_unit = p2_unit_neg;
                } else if ((p1_neg || p1_unit_neg) && (p2_pos || p2_unit_pos)) {
                    dir2 = true; use_p1_unit = p1_unit_neg; use_p2_unit = p2_unit_pos;
                }
            }
            if (!dir1 && !dir2) {
                ++st_local.eliminated_res;
                if (!p1_pos && !p1_neg && !p1_unit_pos && !p1_unit_neg) memo[id] = i1;
                else memo[id] = i2;
                continue;
            }
            if (i1.lits.empty() && !use_p1_unit) {
                ++st_local.eliminated_res;
                memo[id] = i1;
                continue;
            }
            if (i2.lits.empty() && !use_p2_unit) {
                ++st_local.eliminated_res;
                memo[id] = i2;
                continue;
            }
            uint32_t drop1 = dir1 ? piv : npiv;
            uint32_t drop2 = dir1 ? npiv : piv;
            LitVec out = resolve_lit_vecs(i1.lits, drop1, use_p1_unit, i2.lits, drop2, use_p2_unit);
            Term* s1 = i1.node;
            Term* s2 = i2.node;
            Term* canon_piv = app->param(0);
            ResKey key{piv, s1, s2};
            auto cit = cse_res.find(key);
            if (cit != cse_res.end()) {
                ++st_local.merged_cse;
                memo[id] = {cit->second, std::move(out), kNoLit};
                continue;
            }
            Term* rebuilt = (s1 == p1 && s2 == p2) ? node : th.term(app->function(), canon_piv, s1, s2);
            cse_res.emplace(key, rebuilt);
            memo[id] = {rebuilt, std::move(out), kNoLit};
        }
        return memo[0].node;
    };

    // Pass 1: Bottom-up dead-resolution pruning + CSE sharing
    Term* cur = run_bottom_up(proof_term, &st_local.nodes_before);

    // Pass 2: Full-DAG RecyclePivots (exact port of SMTInterpol's OccurrenceCounter.java
    // + RecyclePivots.java). Handles arbitrary fan-out (`counts[n] > 1`) via safe-literal
    // intersection in strict last-visit topological order, indexed densely via DagIndexer.
    bool recycled = false;
    {
        DagIndexer idx;
        bool added = false;
        idx.get_or_add(cur, added);
        std::vector<std::pair<int32_t, int32_t>> children;
        for (size_t i = 0; i < idx.nodes.size(); ++i) {
            Term* node = idx.nodes[i];
            if (is_res_term(node)) {
                auto* app = unwrap_annot(node)->as_app();
                int32_t c1 = static_cast<int32_t>(idx.get_or_add(app->param(1), added));
                int32_t c2 = static_cast<int32_t>(idx.get_or_add(app->param(2), added));
                children.emplace_back(c1, c2);
            } else {
                children.emplace_back(-1, -1);
            }
        }
        const size_t n = idx.size();
        std::vector<uint32_t> counts(n, 0);
        counts[0] = 1;
        for (size_t i = 0; i < n; ++i) {
            auto [c1, c2] = children[i];
            if (c1 >= 0) ++counts[c1];
            if (c2 >= 0) ++counts[c2];
        }
        std::vector<uint8_t> vis(n, 0);
        std::vector<uint32_t> order;
        order.reserve(n);
        {
            std::vector<std::pair<uint32_t, bool>> st{{0, false}};
            while (!st.empty()) {
                auto [id, post] = st.back();
                st.pop_back();
                if (post) {
                    order.push_back(id);
                    continue;
                }
                if (vis[id]) continue;
                vis[id] = 1;
                st.push_back({id, true});
                auto [c1, c2] = children[id];
                if (c2 >= 0 && !vis[c2]) st.push_back({static_cast<uint32_t>(c2), false});
                if (c1 >= 0 && !vis[c1]) st.push_back({static_cast<uint32_t>(c1), false});
            }
        }
        std::vector<LitVec> proven(n);
        std::vector<uint32_t> raw_leaf(n, kNoLit);
        std::vector<uint32_t> piv_id(n, kNoLit);
        std::vector<uint32_t> npiv_id(n, kNoLit);
        bool proven_exact = true;
        for (uint32_t id : order) {
            auto [c1, c2] = children[id];
            Term* raw = unwrap_annot(idx.nodes[id]);
            if (c1 < 0) {
                if (raw && raw->is_application()) {
                    auto* rapp = raw->as_app();
                    if (rapp->function()->name() == "quant" && rapp->num_params() == 3) {
                        Term* eq_q = th.term(th.get_equals_fun(th.bool_sort()),
                                             unwrap_annot(rapp->param(0)), unwrap_annot(rapp->param(1)));
                        uint32_t lid = li.intern(eq_q);
                        proven[id] = {lid};
                        raw_leaf[id] = lid;
                        continue;
                    }
                    if (rapp->num_params() == 1) {
                        proven[id] = extract_lit_ids(li, rapp->param(0));
                        raw_leaf[id] = li.intern(rapp->param(0));
                        continue;
                    }
                }
                proven_exact = false;
                continue;
            }
            auto* app = raw->as_app();
            uint32_t piv = li.intern(app->param(0));
            uint32_t npiv = LitInterner::neg_of(piv);
            piv_id[id] = piv;
            npiv_id[id] = npiv;
            const auto& l1 = proven[c1];
            const auto& l2 = proven[c2];
            uint32_t r1 = raw_leaf[c1];
            uint32_t r2 = raw_leaf[c2];
            bool l1_p = lit_contains(l1, piv), l1_n = lit_contains(l1, npiv);
            bool l2_p = lit_contains(l2, piv), l2_n = lit_contains(l2, npiv);
            bool dir1 = l1_p && l2_n;
            bool dir2 = l1_n && l2_p;
            bool use_u1 = false, use_u2 = false;
            if (!dir1 && !dir2) {
                if ((l1_p || r1 == piv) && (l2_n || r2 == npiv)) {
                    dir1 = true; use_u1 = !l1_p; use_u2 = !l2_n;
                } else if ((l1_n || r1 == npiv) && (l2_p || r2 == piv)) {
                    dir2 = true; use_u1 = !l1_n; use_u2 = !l2_p;
                }
            }
            if (!dir1 && !dir2) {
                proven_exact = false;
                proven[id] = l1;
                continue;
            }
            uint32_t drop1 = dir1 ? piv : npiv;
            uint32_t drop2 = dir1 ? npiv : piv;
            proven[id] = resolve_lit_vecs(l1, drop1, use_u1, l2, drop2, use_u2);
        }

        // Top-down safe-literal propagation in strict reverse-postorder (parents before children!).
        // Even simpler and faster than explicit todo stack with vector copies: `order` reversed IS
        // a valid topological order where every parent is processed strictly before both children!
        // Skip recycling if any node's conclusion could not be tracked exactly (otherwise a bogus
        // `proven[0]` could seed `safe_acc[0]` and soundly break a valid proof).
        std::vector<uint8_t> has_safe(n, 0);
        std::vector<LitVec> safe_acc(n);
        std::vector<int32_t> replaced(n, -1);
        if (proven_exact) {
            has_safe[0] = 1;
            safe_acc[0] = proven[0];
        }
        auto push_safe = [&](int32_t cid, const LitVec& src, uint32_t extra = kNoLit) {
            if (cid < 0 || children[cid].first < 0) return;
            if (!has_safe[cid]) {
                has_safe[cid] = 1;
                if (extra == kNoLit) {
                    safe_acc[cid] = src;
                } else {
                    LitVec& dst = safe_acc[cid];
                    dst.reserve(src.size() + 1);
                    auto pos = std::lower_bound(src.begin(), src.end(), extra);
                    dst.insert(dst.end(), src.begin(), pos);
                    if (pos == src.end() || *pos != extra) dst.push_back(extra);
                    dst.insert(dst.end(), pos, src.end());
                }
                return;
            }
            if (extra == kNoLit) {
                intersect_lit_vec_inplace(safe_acc[cid], src);
                return;
            }
            // Intersect `safe_acc[cid]` with `(src U {extra})` without allocating!
            LitVec& acc = safe_acc[cid];
            size_t i = 0, j = 0, w = 0;
            const size_t na = acc.size(), nb = src.size();
            bool used_extra = false;
            while (i < na && (j < nb || !used_extra)) {
                uint32_t y;
                bool from_extra = false;
                if (!used_extra && (j >= nb || extra <= src[j])) {
                    y = extra;
                    used_extra = true;
                    from_extra = true;
                    if (j < nb && src[j] == extra) ++j;
                } else {
                    y = src[j];
                }
                if (acc[i] < y) ++i;
                else if (y < acc[i]) { if (!from_extra) ++j; }
                else { acc[w++] = acc[i++]; if (!from_extra) ++j; }
            }
            acc.resize(w);
        };
        for (size_t ri = order.size(); ri-- > 0; ) {
            uint32_t id = order[ri];
            auto [c1, c2] = children[id];
            if (c1 < 0 || !has_safe[id]) continue;
            const LitVec& ms = safe_acc[id];
            uint32_t piv = piv_id[id];
            uint32_t npiv = npiv_id[id];
            const auto& l1 = proven[c1];
            const auto& l2 = proven[c2];
            bool dir1 = lit_contains(l1, piv) && lit_contains(l2, npiv);
            bool dir2 = lit_contains(l1, npiv) && lit_contains(l2, piv);
            if (!dir1 && !dir2) {
                push_safe(c2, ms);
                push_safe(c1, ms);
                continue;
            }
            uint32_t lit1 = dir1 ? piv : npiv;
            uint32_t lit2 = dir1 ? npiv : piv;
            if (lit_contains(ms, lit1)) {
                replaced[id] = c1;
                recycled = true;
                push_safe(c1, ms);
            } else if (lit_contains(ms, lit2)) {
                replaced[id] = c2;
                recycled = true;
                push_safe(c2, ms);
            } else {
                push_safe(c2, ms, lit2);
                push_safe(c1, ms, lit1);
            }
        }
        if (recycled) {
            std::vector<Term*> rebuilt(n, nullptr);
            for (uint32_t id : order) {
                if (replaced[id] >= 0) {
                    rebuilt[id] = rebuilt[replaced[id]];
                    continue;
                }
                auto [c1, c2] = children[id];
                Term* node = idx.nodes[id];
                if (c1 < 0) {
                    rebuilt[id] = node;
                    continue;
                }
                Term* np1 = rebuilt[c1];
                Term* np2 = rebuilt[c2];
                auto* app = unwrap_annot(node)->as_app();
                if (np1 == app->param(1) && np2 == app->param(2)) {
                    rebuilt[id] = node;
                } else {
                    rebuilt[id] = th.term(app->function(), app->param(0), np1, np2);
                }
            }
            cur = rebuilt[0];
        }
    }

    // Pass 3: Re-prune and re-CSE if RecyclePivots eliminated any resolutions
    Term* result = recycled ? run_bottom_up(cur, &st_local.nodes_after) : cur;
    if (!recycled) st_local.nodes_after = count_dag_nodes(result);
    if (out_stats) *out_stats = st_local;
    return result;
}

namespace {

Term* mk_raw_not(Theory& th, Term* t) {
    return th.term(th.not_fun(), unwrap_annot(t));
}

Term* mk_raw_eq(Theory& th, Term* a, Term* b) {
    return th.term(th.get_equals_fun(a->sort()->real_sort()), a, b);
}

bool is_eq_pair(Term* t, Term*& a, Term*& b) {
    t = unwrap_annot(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::EQUALS ||
        t->as_app()->num_params() != 2) {
        return false;
    }
    a = t->as_app()->param(0);
    b = t->as_app()->param(1);
    return true;
}

bool is_store_term(Term* t, Term*& base, Term*& idx, Term*& val) {
    t = unwrap_annot(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::STORE ||
        t->as_app()->num_params() != 3) {
        return false;
    }
    base = unwrap_annot(t->as_app()->param(0));
    idx = unwrap_annot(t->as_app()->param(1));
    val = unwrap_annot(t->as_app()->param(2));
    return true;
}

bool is_select_term(Term* t, Term*& arr, Term*& idx) {
    t = unwrap_annot(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::SELECT ||
        t->as_app()->num_params() != 2) {
        return false;
    }
    arr = unwrap_annot(t->as_app()->param(0));
    idx = unwrap_annot(t->as_app()->param(1));
    return true;
}

bool is_const_arr_term(Term* t, Term*& val) {
    t = unwrap_annot(t);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::CONST_SYM ||
        t->as_app()->num_params() != 1) {
        return false;
    }
    val = unwrap_annot(t->as_app()->param(0));
    return true;
}

struct ResBuilder {
    Theory& th;
    FunctionSymbol* axiom_fn;
    FunctionSymbol* res_fn;

    Term* mk_ax(ResoluteRule rule, const std::vector<Term*>& lits, std::string_view param = {}) {
        Term* ct = nullptr;
        if (lits.empty()) ct = th.false_term();
        else if (lits.size() == 1) ct = unwrap_annot(lits[0]);
        else {
            std::vector<Term*> raw;
            raw.reserve(lits.size());
            for (Term* l : lits) raw.push_back(unwrap_annot(l));
            ct = th.term(th.or_fun(), raw);
        }
        std::vector<Annotation> anns;
        Annotation a;
        a.key = th.intern_string(resolute_rule_name(rule));
        if (!param.empty()) a.value = th.intern_string(param);
        else a.value = std::monostate{};
        anns.push_back(a);
        return th.term(axiom_fn, th.annotated_term(anns, ct));
    }

    Term* mk_res(Term* piv, Term* p1, Term* p2) {
        return th.term(res_fn, unwrap_annot(piv), p1, p2);
    }

    Term* mk_refl(Term* a) {
        return mk_ax(ResoluteRule::REFL, {mk_raw_eq(th, a, a)});
    }

    // Prove `(or (not (= a b)) (= b a))`
    Term* mk_symm(Term* a, Term* b) {
        return mk_ax(ResoluteRule::SYMM, {mk_raw_not(th, mk_raw_eq(th, a, b)), mk_raw_eq(th, b, a)});
    }

    // Apply symmetry to a proof of `(= a b)` to obtain a proof of `(= b a)`.
    Term* flip_eq_proof(Term* pf, Term* a, Term* b) {
        if (!pf || a == b) return pf;
        return mk_res(mk_raw_eq(th, a, b), pf, mk_symm(a, b));
    }
};

struct PairPtrHash {
    size_t operator()(const std::pair<uintptr_t, uintptr_t>& p) const noexcept {
        return p.first ^ (p.second * 0x9e3779b97f4a7c15ULL);
    }
};

// Local proof-producing congruence closure (acyclic spanning forest over negated equalities
// and congruence edges), mirroring SMTInterpol's CCProofGenerator / ProofSimplifier.
struct LocalCC {
    Theory& th;
    ResBuilder& rb;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> terms;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> sz;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> parents;

    struct ForestEdge {
        Term* to = nullptr;
        bool is_cong = false;
        uint32_t merge_time = 0;     // strictly increasing union-find merge timestamp
        Term* neg_lit_raw = nullptr; // exact `(not (= x y))` in clause if !is_cong
        Term* eq_lhs = nullptr;      // oriented lhs of neg_lit_raw
        Term* eq_rhs = nullptr;      // oriented rhs of neg_lit_raw
        Term* cong_from = nullptr;   // app term at `u`
        Term* cong_to = nullptr;     // app term at `to`
    };
    std::unordered_map<Term*, std::vector<ForestEdge>, TermPtrHash, TermPtrEq> forest;

    // Proven literal tracking per built Resolute term (ensures every open literal stays in clause).
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> allowed_norm_lits;
    std::unordered_map<std::pair<uintptr_t, uintptr_t>, std::pair<bool, Term*>, PairPtrHash> eq_pf_cache;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> refl_cache;
    size_t prove_budget = 50000;

    Term* cached_refl(Term* t) {
        if (auto it = refl_cache.find(t); it != refl_cache.end()) return it->second;
        Term* r = rb.mk_refl(t);
        refl_cache.emplace(t, r);
        return r;
    }

    void collect_subterms(Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back();
            st.pop_back();
            if (!t || !terms.insert(t).second) continue;
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    }

    Term* find(Term* x) {
        Term* r = x;
        while (true) {
            auto it = uf.find(r);
            if (it == uf.end() || it->second == r) break;
            r = it->second;
        }
        while (x != r) {
            auto it = uf.find(x);
            Term* p = it->second;
            it->second = r;
            x = p;
        }
        return r;
    }

    bool build(const std::vector<Term*>& clause_lits, size_t max_terms = 4096) {
        std::vector<std::tuple<Term*, Term*, Term*>> neg_eqs;
        for (Term* lt : clause_lits) {
            allowed_norm_lits.insert(norm_lit(th, lt));
            bool neg = false;
            Term* atom = strip_neg(lt, neg);
            Term *a = nullptr, *b = nullptr;
            if (is_eq_pair(atom, a, b)) {
                collect_subterms(a);
                collect_subterms(b);
                if (neg && a != b) {
                    Term* raw_n = unwrap_annot(lt);
                    neg_eqs.emplace_back(raw_n, a, b);
                }
            } else {
                collect_subterms(atom);
            }
            if (terms.size() > max_terms) return false;
        }

        struct SigKey {
            FunctionSymbol* fn;
            std::vector<Term*> args;
            bool operator==(const SigKey& o) const noexcept { return fn == o.fn && args == o.args; }
        };
        struct SigHash {
            size_t operator()(const SigKey& k) const noexcept {
                size_t h = hash_utils::hash_ptr(k.fn);
                for (Term* a : k.args) h ^= hash_utils::hash_ptr(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::unordered_map<SigKey, Term*, SigHash> sig;
        struct Pending {
            Term* a;
            Term* b;
            bool is_cong;
            Term* raw_lit;
        };
        std::vector<Pending> pending;
        for (const auto& [raw_n, a, b] : neg_eqs) {
            pending.push_back({a, b, false, raw_n});
        }
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_p;
        for (Term* t : terms) {
            if (!t->is_application() || t->as_app()->num_params() == 0) continue;
            seen_p.clear();
            for (Term* p : t->as_app()->parameters()) {
                if (seen_p.insert(p).second) parents[p].push_back(t);
            }
        }
        auto rehash = [&](Term* t) {
            auto* app = t->as_app();
            SigKey k{app->function(), {}};
            k.args.reserve(app->num_params());
            for (Term* p : app->parameters()) k.args.push_back(find(p));
            auto [it, ins] = sig.emplace(std::move(k), t);
            if (!ins && find(it->second) != find(t)) {
                pending.push_back({it->second, t, true, nullptr});
            }
        };
        for (Term* t : terms) {
            if (t->is_application() && t->as_app()->num_params() > 0) rehash(t);
        }
        uint32_t steps = 0;
        while (!pending.empty() && steps < 200000) {
            ++steps;
            Pending p = pending.back();
            pending.pop_back();
            Term* r1 = find(p.a);
            Term* r2 = find(p.b);
            if (r1 == r2) continue;
            // Record spanning-forest edge strictly before merging so graph stays acyclic.
            if (p.is_cong) {
                forest[p.a].push_back({p.b, true, steps, nullptr, nullptr, nullptr, p.a, p.b});
                forest[p.b].push_back({p.a, true, steps, nullptr, nullptr, nullptr, p.b, p.a});
            } else {
                forest[p.a].push_back({p.b, false, steps, p.raw_lit, p.a, p.b, nullptr, nullptr});
                forest[p.b].push_back({p.a, false, steps, p.raw_lit, p.a, p.b, nullptr, nullptr});
            }
            size_t s1 = sz.count(r1) ? sz[r1] : 1;
            size_t s2 = sz.count(r2) ? sz[r2] : 1;
            if (s1 > s2) { std::swap(r1, r2); std::swap(s1, s2); }
            uf[r1] = r2;
            sz[r2] = s1 + s2;
            auto pit = parents.find(r1);
            if (pit != parents.end()) {
                std::vector<Term*> mv = std::move(pit->second);
                parents.erase(pit);
                auto& dst = parents[r2];
                dst.reserve(dst.size() + mv.size());
                for (Term* par : mv) {
                    dst.push_back(par);
                    rehash(par);
                }
            }
        }
        return true;
    }

    // Prove `(= src dst)` from `neg_eqs`.
    // Returns `{ok, pf}` where `pf == nullptr` means `(not (= src dst))` is already
    // directly assumed in the clause (open assumption, no step needed).
    std::pair<bool, Term*> prove_eq(Term* src, Term* dst, int depth = 0, uint32_t max_time = UINT32_MAX) {
        src = unwrap_annot(src);
        dst = unwrap_annot(dst);
        if (src == dst) return {true, cached_refl(src)};
        if (find(src) != find(dst)) return {false, nullptr};
        if (depth > 64 || prove_budget == 0) return {false, nullptr};
        auto ckey = std::make_pair(reinterpret_cast<uintptr_t>(src), reinterpret_cast<uintptr_t>(dst));
        if (auto cit = eq_pf_cache.find(ckey); cit != eq_pf_cache.end()) {
            return cit->second;
        }
        --prove_budget;
        // BFS on the acyclic proof forest from `src` to `dst` respecting union-find timestamps.
        struct Parent { Term* prev = nullptr; ForestEdge edge; };
        std::unordered_map<Term*, Parent, TermPtrHash, TermPtrEq> prev;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{src};
        std::vector<Term*> q{src};
        bool found = false;
        for (size_t qi = 0; qi < q.size() && !found; ++qi) {
            Term* u = q[qi];
            auto it = forest.find(u);
            if (it == forest.end()) continue;
            for (const ForestEdge& e : it->second) {
                if (e.merge_time >= max_time) continue;
                if (vis.insert(e.to).second) {
                    prev.emplace(e.to, Parent{u, e});
                    if (e.to == dst) { found = true; break; }
                    q.push_back(e.to);
                }
            }
        }
        if (!found) {
            // Note: only cache unconditional (max_time == UINT32_MAX) failures; time-bounded
            // misses could succeed under a looser bound.
            if (max_time == UINT32_MAX) eq_pf_cache.emplace(ckey, std::make_pair(false, nullptr));
            return {false, nullptr};
        }
        std::vector<std::pair<Term*, ForestEdge>> path;
        for (Term* cur = dst; cur != src; ) {
            auto it = prev.find(cur);
            path.emplace_back(it->second.prev, it->second.edge);
            cur = it->second.prev;
        }
        std::reverse(path.begin(), path.end());

        auto prove_edge = [&](Term* u, const ForestEdge& e) -> std::pair<bool, Term*> {
            Term* v = e.to;
            if (!e.is_cong) {
                if (e.eq_lhs == u && e.eq_rhs == v) {
                    // `(not (= u v))` is an open clause literal.
                    return {true, nullptr};
                }
                // Reversed premise `(not (= v u))` -> apply `:symm`.
                return {true, rb.mk_symm(v, u)};
            }
            const auto* au = e.cong_from->as_app();
            const auto* av = e.cong_to->as_app();
            if (au->function() != av->function() || au->num_params() != av->num_params()) {
                return {false, nullptr};
            }
            size_t n = au->num_params();
            std::vector<Term*> cong_lits;
            cong_lits.reserve(n + 1);
            std::vector<std::pair<Term*, Term*>> arg_pfs;
            for (size_t i = 0; i < n; ++i) {
                Term* ai = au->param(i);
                Term* bi = av->param(i);
                cong_lits.push_back(mk_raw_not(th, mk_raw_eq(th, ai, bi)));
                auto [ok_i, pf_i] = prove_eq(ai, bi, depth + 1, e.merge_time);
                if (!ok_i) return {false, nullptr};
                if (pf_i) arg_pfs.emplace_back(mk_raw_eq(th, ai, bi), pf_i);
            }
            cong_lits.push_back(mk_raw_eq(th, u, v));
            Term* cur_pf = rb.mk_ax(ResoluteRule::CONG, cong_lits);
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> resolved_pivs;
            for (const auto& [eq_i, pf_i] : arg_pfs) {
                Term* neq_i = norm_lit(th, eq_i);
                if (!resolved_pivs.insert(neq_i).second) continue;
                cur_pf = rb.mk_res(eq_i, pf_i, cur_pf);
            }
            return {true, cur_pf};
        };

        if (path.size() == 1) {
            auto [ok_e, pf_e] = prove_edge(path[0].first, path[0].second);
            if (ok_e) eq_pf_cache.emplace(ckey, std::make_pair(true, pf_e));
            else if (max_time == UINT32_MAX) eq_pf_cache.emplace(ckey, std::make_pair(false, nullptr));
            return {ok_e, pf_e};
        }
        std::vector<Term*> tr_lits;
        tr_lits.reserve(path.size() + 1);
        std::vector<std::pair<Term*, Term*>> edge_pfs;
        for (const auto& [u, e] : path) {
            Term* eq_uv = mk_raw_eq(th, u, e.to);
            tr_lits.push_back(mk_raw_not(th, eq_uv));
            auto [ok_e, pf_e] = prove_edge(u, e);
            if (!ok_e) {
                if (max_time == UINT32_MAX) eq_pf_cache.emplace(ckey, std::make_pair(false, nullptr));
                return {false, nullptr};
            }
            if (pf_e) edge_pfs.emplace_back(eq_uv, pf_e);
        }
        tr_lits.push_back(mk_raw_eq(th, src, dst));
        Term* cur_pf = rb.mk_ax(ResoluteRule::TRANS, tr_lits);
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> resolved_pivs;
        for (const auto& [eq_uv, pf_e] : edge_pfs) {
            Term* neq = norm_lit(th, eq_uv);
            if (!resolved_pivs.insert(neq).second) continue;
            cur_pf = rb.mk_res(eq_uv, pf_e, cur_pf);
        }
        eq_pf_cache.emplace(ckey, std::make_pair(true, cur_pf));
        return {true, cur_pf};
    }

    // Check that every open literal in the emitted Resolute proof is present in the clause.
    bool verify_subclause(Term* pf) const {
        if (!pf) return false;
        LitInterner li{th, {}, {}, 0};
        LitVec allowed;
        allowed.reserve(allowed_norm_lits.size());
        for (Term* t : allowed_norm_lits) allowed.push_back(li.intern(t));
        lit_sort_unique(allowed);
        std::unordered_map<Term*, LitVec, TermPtrHash, TermPtrEq> memo;
        struct Frame { Term* n; bool post; };
        std::vector<Frame> st{{pf, false}};
        while (!st.empty()) {
            auto [n, post] = st.back();
            st.pop_back();
            if (!n || memo.count(n)) continue;
            Term* raw = unwrap_annot(n);
            if (!raw || !raw->is_application()) return false;
            auto* app = raw->as_app();
            if (app->function()->name() != "res" || app->num_params() != 3) {
                if (app->function()->name() == "quant" && app->num_params() == 3) {
                    Term* eq_q = th.term(th.get_equals_fun(th.bool_sort()),
                                         unwrap_annot(app->param(0)), unwrap_annot(app->param(1)));
                    memo[n] = {li.intern(eq_q)};
                    continue;
                }
                memo[n] = (app->num_params() == 1) ? extract_lit_ids(li, app->param(0)) : LitVec{};
                continue;
            }
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({n, true});
                if (!memo.count(p2)) st.push_back({p2, false});
                if (!memo.count(p1)) st.push_back({p1, false});
            } else {
                uint32_t piv = li.intern(app->param(0));
                uint32_t npiv = LitInterner::neg_of(piv);
                const auto& l1 = memo[p1];
                const auto& l2 = memo[p2];
                bool dir1 = lit_contains(l1, piv) && lit_contains(l2, npiv);
                bool dir2 = lit_contains(l1, npiv) && lit_contains(l2, piv);
                if (!dir1 && !dir2) return false;
                uint32_t d1 = dir1 ? piv : npiv;
                uint32_t d2 = dir1 ? npiv : piv;
                memo[n] = resolve_lit_vecs(l1, d1, false, l2, d2, false);
            }
        }
        auto it = memo.find(pf);
        if (it == memo.end()) return false;
        for (uint32_t l : it->second) {
            if (!lit_contains(allowed, l)) return false;
        }
        return true;
    }
};

Term* prove_trans_chain(ResBuilder& rb,
                        const std::vector<Term*>& chain_terms,
                        const std::vector<Term*>& step_pfs) {
    // chain_terms has k+1 terms; step_pfs[m] proves `(= chain_terms[m] chain_terms[m+1])` (or nullptr if open).
    if (chain_terms.empty()) return nullptr;
    if (chain_terms.size() == 1) return rb.mk_refl(chain_terms[0]);
    if (chain_terms.size() == 2) return step_pfs[0];
    std::vector<Term*> tr_lits;
    tr_lits.reserve(chain_terms.size());
    for (size_t m = 0; m + 1 < chain_terms.size(); ++m) {
        tr_lits.push_back(mk_raw_not(rb.th, mk_raw_eq(rb.th, chain_terms[m], chain_terms[m + 1])));
    }
    tr_lits.push_back(mk_raw_eq(rb.th, chain_terms.front(), chain_terms.back()));
    Term* cur = rb.mk_ax(ResoluteRule::TRANS, tr_lits);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> resolved;
    for (size_t m = 0; m < step_pfs.size(); ++m) {
        if (!step_pfs[m]) continue;
        Term* eq_m = mk_raw_eq(rb.th, chain_terms[m], chain_terms[m + 1]);
        Term* neq = norm_lit(rb.th, eq_m);
        if (!resolved.insert(neq).second) continue;
        cur = rb.mk_res(eq_m, step_pfs[m], cur);
    }
    return cur;
}

} // namespace

Term* ProofSimplifier::elaborate_cc_lemma_terms(Theory& th,
                                                const std::vector<Term*>& raw_lits,
                                                FunctionSymbol* axiom_fn,
                                                FunctionSymbol* res_fn) {
    if (raw_lits.empty() || raw_lits.size() > 256) return nullptr;
    std::vector<Term*> clause_lits;
    clause_lits.reserve(raw_lits.size());
    std::vector<std::pair<Term*, Term*>> pos_eqs;
    for (Term* lt : raw_lits) {
        Term* f = unwrap_annot(lt);
        if (!f) return nullptr;
        clause_lits.push_back(f);
        bool neg = false;
        Term* atom = strip_neg(f, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) return nullptr;
        if (!neg) pos_eqs.emplace_back(a, b);
    }
    ResBuilder rb{th, axiom_fn, res_fn};
    LocalCC lcc{th, rb, {}, {}, {}, {}, {}, {}, {}, {}, 50000};
    if (!lcc.build(clause_lits)) return nullptr;

    // 1. Direct positive equality goal satisfied by congruence closure.
    for (auto [a, b] : pos_eqs) {
        if (a == b || lcc.find(a) == lcc.find(b)) {
            auto [ok, pf] = lcc.prove_eq(a, b);
            if (ok && pf && lcc.verify_subclause(pf)) return pf;
        }
    }
    // 2. Contradiction `true = false`.
    if (lcc.find(th.true_term()) == lcc.find(th.false_term())) {
        auto [ok, pf_tf] = lcc.prove_eq(th.true_term(), th.false_term());
        if (ok && pf_tf) {
            Term* eq_tf = mk_raw_eq(th, th.true_term(), th.false_term());
            Term* n_eq_tf = mk_raw_not(th, eq_tf);
            Term* n_true = mk_raw_not(th, th.true_term());
            Term* ep = rb.mk_ax(ResoluteRule::IFF_MINUS1, {n_eq_tf, n_true, th.false_term()});
            Term* r1 = rb.mk_res(eq_tf, pf_tf, ep);
            Term* r2 = rb.mk_res(th.true_term(), rb.mk_ax(ResoluteRule::TRUE_PLUS, {th.true_term()}), r1);
            Term* r3 = rb.mk_res(th.false_term(), r2, rb.mk_ax(ResoluteRule::FALSE_MINUS, {mk_raw_not(th, th.false_term())}));
            if (lcc.verify_subclause(r3)) return r3;
        }
    }
    // 3. Contradiction between two numeric terms whose affine difference is a nonzero constant.
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> num_classes;
    for (Term* t : lcc.terms) {
        if (t->sort()->real_sort()->is_numeric_sort()) {
            num_classes[lcc.find(t)].push_back(t);
        }
    }
    for (const auto& [rep, members] : num_classes) {
        (void)rep;
        if (members.size() < 2) continue;
        for (size_t i = 0; i < members.size(); ++i) {
            SMTAffineTerm ai = SMTAffineTerm::from_term(members[i]);
            for (size_t j = i + 1; j < members.size(); ++j) {
                SMTAffineTerm diff = ai;
                diff.add(Rational::mone(), SMTAffineTerm::from_term(members[j]));
                if (!diff.is_constant() || diff.constant().is_zero()) continue;
                auto [ok, pf_ab] = lcc.prove_eq(members[i], members[j]);
                if (!ok || !pf_ab) continue;
                Term* eq_ab = mk_raw_eq(th, members[i], members[j]);
                int sg = diff.constant().signum();
                if (members[j]->id() < members[i]->id()) sg = -sg;
                std::string coeff = (sg > 0) ? "1" : "-1";
                Term* f_ax = rb.mk_ax(ResoluteRule::FARKAS, {mk_raw_not(th, eq_ab)}, coeff);
                Term* fin = rb.mk_res(eq_ab, pf_ab, f_ax);
                if (lcc.verify_subclause(fin)) return fin;
            }
        }
    }
    return nullptr;
}

Term* ProofSimplifier::elaborate_cc_lemma(Theory& th,
                                          const std::vector<Literal>& lits,
                                          const CCAnnotation* cc_ann,
                                          FunctionSymbol* axiom_fn,
                                          FunctionSymbol* res_fn) {
    (void)cc_ann;
    if (lits.empty() || lits.size() > 256) return nullptr;
    std::vector<Term*> clause_lits;
    clause_lits.reserve(lits.size());
    for (Literal l : lits) clause_lits.push_back(unwrap_annot(l.get_smt_formula(th)));
    return elaborate_cc_lemma_terms(th, clause_lits, axiom_fn, res_fn);
}

Term* ProofSimplifier::elaborate_la_eq_lemma(Theory& th,
                                             const std::vector<Term*>& raw_lits,
                                             FunctionSymbol* axiom_fn,
                                             FunctionSymbol* res_fn) {
    if (raw_lits.empty() || raw_lits.size() > 256) return nullptr;
    std::vector<Term*> lits;
    lits.reserve(raw_lits.size());
    for (Term* x : raw_lits) lits.push_back(unwrap_annot(x));
    ResBuilder rb{th, axiom_fn, res_fn};

    auto prove_affine_zero_eq = [&](Term* pa, Term* pb, Term* eq_lit) -> Term* {
        if (pa == pb) return rb.mk_refl(pa);
        Sort* ls1[2] = {pa->sort(), pb->sort()};
        Sort* ls2[2] = {pb->sort(), pa->sort()};
        FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
        FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
        if (!le_f1 || !le_f2) return nullptr;
        Term* le_ab = th.term(le_f1, pa, pb);
        Term* le_ba = th.term(le_f2, pb, pa);
        Term* nle_ab = mk_raw_not(th, le_ab);
        Term* nle_ba = mk_raw_not(th, le_ba);
        Term* tri = rb.mk_ax(ResoluteRule::TRICHOTOMY, {eq_lit, nle_ab, nle_ba});
        Term* f1 = rb.mk_ax(ResoluteRule::FARKAS, {le_ab}, "1");
        Term* f2 = rb.mk_ax(ResoluteRule::FARKAS, {le_ba}, "1");
        return rb.mk_res(le_ba, f2, rb.mk_res(le_ab, f1, tri));
    };

    // Case 1: 1- or 2-literal linear arithmetic equality equivalence:
    //   `(= pa pb)` with `pa - pb == 0`, or `(= pa pb) \/ (not (= na nb))` with `dp = k * dn`.
    for (size_t pi = 0; pi < lits.size(); ++pi) {
        bool pneg = false;
        Term* pat = strip_neg(lits[pi], pneg);
        Term *pa = nullptr, *pb = nullptr;
        if (pneg || !is_eq_pair(pat, pa, pb) ||
            !pa->sort()->real_sort()->is_numeric_sort() ||
            !pb->sort()->real_sort()->is_numeric_sort()) continue;
        SMTAffineTerm dp = SMTAffineTerm::from_term(pa);
        dp.add(Rational::mone(), SMTAffineTerm::from_term(pb));
        if (dp.is_zero()) {
            if (Term* pf = prove_affine_zero_eq(pa, pb, lits[pi])) return pf;
            continue;
        }
        if (dp.summands().empty()) continue;
        Sort* ls1[2] = {pa->sort(), pb->sort()};
        Sort* ls2[2] = {pb->sort(), pa->sort()};
        FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
        FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
        if (!le_f1 || !le_f2) continue;
        Term* le_ab = th.term(le_f1, pa, pb);
        Term* le_ba = th.term(le_f2, pb, pa);
        Term* nle_ab = mk_raw_not(th, le_ab);
        Term* nle_ba = mk_raw_not(th, le_ba);
        for (size_t ni = 0; ni < lits.size(); ++ni) {
            if (ni == pi) continue;
            bool nneg = false;
            Term* nat = strip_neg(lits[ni], nneg);
            Term *na = nullptr, *nb = nullptr;
            if (!nneg || !is_eq_pair(nat, na, nb) ||
                !na->sort()->real_sort()->is_numeric_sort() ||
                !nb->sort()->real_sort()->is_numeric_sort()) continue;
            SMTAffineTerm dn = SMTAffineTerm::from_term(na);
            dn.add(Rational::mone(), SMTAffineTerm::from_term(nb));
            if (dn.summands().size() != dp.summands().size()) continue;
            const auto& fe = *dp.summands().begin();
            auto* bptr = dn.summands().find_ptr(fe.key);
            if (!bptr || bptr->is_zero() || fe.value.is_zero()) continue;
            Rational k = fe.value.div(*bptr);
            if (k.is_zero() || dp.constant() != k.mul(dn.constant())) continue;
            bool match = true;
            for (const auto& ent : dp.summands()) {
                auto* bp = dn.summands().find_ptr(ent.key);
                if (!bp || ent.value != k.mul(*bp)) { match = false; break; }
            }
            if (!match) continue;
            Term* tri = rb.mk_ax(ResoluteRule::TRICHOTOMY, {lits[pi], nle_ab, nle_ba});
            Rational k_norm = (nb->id() < na->id()) ? k.negate() : k;
            Term* f1 = rb.mk_ax(ResoluteRule::FARKAS, {le_ab, lits[ni]}, "1," + k_norm.to_string());
            Term* f2 = rb.mk_ax(ResoluteRule::FARKAS, {le_ba, lits[ni]}, "1," + k_norm.negate().to_string());
            return rb.mk_res(le_ba, f2, rb.mk_res(le_ab, f1, tri));
        }
    }

    // Case 2: 3-literal transitivity across an affine identity:
    //   `(cl (= A B) (not (= X A)) (not (= Y B)))` where `SMTAffineTerm(X) == SMTAffineTerm(Y)`.
    if (lits.size() == 3) {
        auto parse_neg_eq = [](Term* lt, Term*& x, Term*& y) -> bool {
            bool ng = false;
            Term* at = strip_neg(lt, ng);
            if (!ng || !is_eq_pair(at, x, y)) return false;
            x = unwrap_annot(x);
            y = unwrap_annot(y);
            return true;
        };
        for (size_t pi = 0; pi < 3; ++pi) {
            bool pneg = false;
            Term* pat = strip_neg(lits[pi], pneg);
            Term *A = nullptr, *B = nullptr;
            if (pneg || !is_eq_pair(pat, A, B)) continue;
            A = unwrap_annot(A);
            B = unwrap_annot(B);
            size_t i1 = (pi + 1) % 3, i2 = (pi + 2) % 3;
            Term *e1a = nullptr, *e1b = nullptr, *e2a = nullptr, *e2b = nullptr;
            if (!parse_neg_eq(lits[i1], e1a, e1b) || !parse_neg_eq(lits[i2], e2a, e2b)) continue;
            auto match_order = [&](size_t ia, Term* ea, Term* eb, size_t ib, Term* fa, Term* fb) -> Term* {
                Term* X = nullptr;
                bool flip_a = false;
                if (ea == A) { X = eb; flip_a = false; }
                else if (eb == A) { X = ea; flip_a = true; }
                else return nullptr;
                Term* Y = nullptr;
                bool flip_b = false;
                if (fb == B) { Y = fa; flip_b = false; }
                else if (fa == B) { Y = fb; flip_b = true; }
                else return nullptr;
                if (!X->sort()->real_sort()->is_numeric_sort() ||
                    !Y->sort()->real_sort()->is_numeric_sort()) return nullptr;
                SMTAffineTerm dx = SMTAffineTerm::from_term(X);
                dx.add(Rational::mone(), SMTAffineTerm::from_term(Y));
                if (!dx.is_zero()) return nullptr;
                Term* eq_xy = mk_raw_eq(th, X, Y);
                Term* pf_xy = prove_affine_zero_eq(X, Y, eq_xy);
                if (!pf_xy) return nullptr;
                Term* eq_ax = mk_raw_eq(th, A, X);
                Term* eq_yb = mk_raw_eq(th, Y, B);
                Term* tr = rb.mk_ax(ResoluteRule::TRANS,
                                    {mk_raw_not(th, eq_ax), mk_raw_not(th, eq_xy),
                                     mk_raw_not(th, eq_yb), pat});
                Term* cur = rb.mk_res(eq_xy, pf_xy, tr);
                if (flip_a) {
                    Term* br = rb.mk_symm(X, A);
                    cur = rb.mk_res(eq_ax, br, cur);
                }
                if (flip_b) {
                    Term* br = rb.mk_symm(B, Y);
                    cur = rb.mk_res(eq_yb, br, cur);
                }
                (void)ia; (void)ib;
                return cur;
            };
            if (Term* r = match_order(i1, e1a, e1b, i2, e2a, e2b)) return r;
            if (Term* r = match_order(i2, e2a, e2b, i1, e1a, e1b)) return r;
        }
    }
    return nullptr;
}

Term* ProofSimplifier::elaborate_array_weakeq_lemma(Theory& th,
                                                    const std::vector<Literal>& lits,
                                                    const CCAnnotation* cc_ann,
                                                    FunctionSymbol* axiom_fn,
                                                    FunctionSymbol* res_fn) {
    if (!cc_ann || lits.empty() || lits.size() > 512) return nullptr;
    const std::string& rule = cc_ann->rule();
    if (rule != "readOverWeakEQ" && rule != "readConstWeakEQ" && rule != "weakeqExt") return nullptr;
    std::vector<Term*> clause_lits;
    clause_lits.reserve(lits.size());
    std::vector<std::pair<Term*, Term*>> pos_eqs;
    for (Literal l : lits) {
        Term* f = unwrap_annot(l.get_smt_formula(th));
        clause_lits.push_back(f);
        bool neg = false;
        Term* atom = strip_neg(f, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) return nullptr;
        if (!neg) pos_eqs.emplace_back(a, b);
    }

    ResBuilder rb{th, axiom_fn, res_fn};
    LocalCC lcc{th, rb, {}, {}, {}, {}, {}, {}, {}, {}, 50000};
    if (!lcc.build(clause_lits)) return nullptr;

    // Helper: prove `(= sk wi)` from a matching positive guard `(= ga gb)` in the clause.
    auto resolve_index_diseq = [&](Term* step_pf, Term* sk, Term* wi) -> Term* {
        Term* rw = lcc.find(wi);
        Term* rk = lcc.find(sk);
        if (rw == rk) return nullptr;
        Term* eq_sk_wi = mk_raw_eq(th, sk, wi);
        for (auto [ga, gb] : pos_eqs) {
            Term* rga = lcc.find(ga);
            Term* rgb = lcc.find(gb);
            bool d1 = (rk == rga && rw == rgb);
            bool d2 = (rk == rgb && rw == rga);
            if (!d1 && !d2) continue;
            Term* ta = d1 ? ga : gb;
            Term* tb = d1 ? gb : ga;
            if (sk == ta && wi == tb) return step_pf;
            if (sk == tb && wi == ta) {
                // `(= wi sk)` -> `(= sk wi)` via :symm, resolve with step_pf!
                return rb.mk_res(eq_sk_wi, rb.mk_symm(tb, ta), step_pf);
            }
            auto [ok1, pf1] = lcc.prove_eq(ta, sk);
            auto [ok2, pf2] = lcc.prove_eq(wi, tb);
            if (!ok1 || !ok2) continue;
            std::vector<Term*> chain;
            std::vector<Term*> pfs;
            chain.push_back(ta);
            if (ta != sk) { chain.push_back(sk); pfs.push_back(pf1); }
            chain.push_back(wi); pfs.push_back(nullptr); // open `(= sk wi)`
            if (wi != tb) { chain.push_back(tb); pfs.push_back(pf2); }
            Term* tr = prove_trans_chain(rb, chain, pfs);
            if (!tr) continue;
            return rb.mk_res(eq_sk_wi, tr, step_pf);
        }
        return nullptr;
    };

    // Helper: prove `(= (select u wi) (select v wi))` across a single strong equality edge `u = v`.
    auto prove_strong_select_edge = [&](Term* u, Term* v, Term* wi) -> std::pair<bool, Term*> {
        Term* su = th.term(th.get_select_fun(u->sort()), u, wi);
        Term* sv = th.term(th.get_select_fun(v->sort()), v, wi);
        if (u == v) return {true, rb.mk_refl(su)};
        auto [ok_uv, pf_uv] = lcc.prove_eq(u, v);
        if (!ok_uv) return {false, nullptr};
        Term* eq_uv = mk_raw_eq(th, u, v);
        Term* eq_ww = mk_raw_eq(th, wi, wi);
        Term* cg = rb.mk_ax(ResoluteRule::CONG,
                            {mk_raw_not(th, eq_uv), mk_raw_not(th, eq_ww), mk_raw_eq(th, su, sv)});
        Term* cur = rb.mk_res(eq_ww, rb.mk_refl(wi), cg);
        if (pf_uv) cur = rb.mk_res(eq_uv, pf_uv, cur);
        return {true, cur};
    };

    // Helper: prove `(= (select u wi) (select v wi))` across a store edge (either direction).
    auto prove_store_select_edge = [&](Term* u, Term* v, Term* wi) -> std::pair<bool, Term*> {
        Term *base = nullptr, *sk = nullptr, *sv = nullptr;
        bool fwd = false;
        if (is_store_term(u, base, sk, sv) && base == v) fwd = true;
        else if (is_store_term(v, base, sk, sv) && base == u) fwd = false;
        else return {false, nullptr};
        Term* sto_t = fwd ? u : v;
        Term* sel_sto = th.term(th.get_select_fun(sto_t->sort()), sto_t, wi);
        Term* sel_base = th.term(th.get_select_fun(base->sort()), base, wi);
        Term* eq_sk_wi = mk_raw_eq(th, sk, wi);
        Term* eq_sels = mk_raw_eq(th, sel_sto, sel_base);
        Term* ss2 = rb.mk_ax(ResoluteRule::SELECTSTORE2, {eq_sk_wi, eq_sels});
        Term* bridged = resolve_index_diseq(ss2, sk, wi);
        if (!bridged) return {false, nullptr};
        if (!fwd) bridged = rb.flip_eq_proof(bridged, sel_sto, sel_base);
        return {true, bridged};
    };

    // Helper: prove `(= (select arr i1) (select arr i2))` using `i1 = i2`.
    auto prove_select_idx_cong = [&](Term* arr, Term* i1, Term* i2) -> std::pair<bool, Term*> {
        Term* s1 = th.term(th.get_select_fun(arr->sort()), arr, i1);
        Term* s2 = th.term(th.get_select_fun(arr->sort()), arr, i2);
        if (i1 == i2) return {true, rb.mk_refl(s1)};
        auto [ok_i, pf_i] = lcc.prove_eq(i1, i2);
        if (!ok_i) return {false, nullptr};
        Term* eq_aa = mk_raw_eq(th, arr, arr);
        Term* eq_i = mk_raw_eq(th, i1, i2);
        Term* cg = rb.mk_ax(ResoluteRule::CONG,
                            {mk_raw_not(th, eq_aa), mk_raw_not(th, eq_i), mk_raw_eq(th, s1, s2)});
        Term* cur = rb.mk_res(eq_aa, rb.mk_refl(arr), cg);
        if (pf_i) cur = rb.mk_res(eq_i, pf_i, cur);
        return {true, cur};
    };

    // Build weak-path edge sequence from `cc_ann->paths()[0]` if available.
    auto prove_path_from_segment = [&](Term* start_a, Term* dest_a, Term* wi,
                                       const CCAnnotation::WeakPathSegment& seg) -> std::pair<bool, Term*> {
        if (seg.terms.empty() || seg.terms.size() != seg.store_idxs.size() + 1) return {false, nullptr};
        bool rev = false;
        if (unwrap_annot(seg.terms.front()) == start_a && unwrap_annot(seg.terms.back()) == dest_a) {
            rev = false;
        } else if (unwrap_annot(seg.terms.front()) == dest_a && unwrap_annot(seg.terms.back()) == start_a) {
            rev = true;
        } else {
            return {false, nullptr};
        }
        std::vector<Term*> chain_terms;
        std::vector<Term*> step_pfs;
        size_t m_cnt = seg.store_idxs.size();
        chain_terms.reserve(m_cnt + 1);
        step_pfs.reserve(m_cnt);
        auto term_at = [&](size_t idx) -> Term* {
            return unwrap_annot(rev ? seg.terms[m_cnt - idx] : seg.terms[idx]);
        };
        auto idx_at = [&](size_t idx) -> Term* {
            return seg.store_idxs[rev ? (m_cnt - 1 - idx) : idx];
        };
        chain_terms.push_back(th.term(th.get_select_fun(term_at(0)->sort()), term_at(0), wi));
        for (size_t m = 0; m < m_cnt; ++m) {
            Term* u = term_at(m);
            Term* v = term_at(m + 1);
            if (idx_at(m) == nullptr) {
                auto [ok, pf] = prove_strong_select_edge(u, v, wi);
                if (!ok) return {false, nullptr};
                chain_terms.push_back(th.term(th.get_select_fun(v->sort()), v, wi));
                step_pfs.push_back(pf);
            } else {
                auto [ok, pf] = prove_store_select_edge(u, v, wi);
                if (!ok) return {false, nullptr};
                chain_terms.push_back(th.term(th.get_select_fun(v->sort()), v, wi));
                step_pfs.push_back(pf);
            }
        }
        return {true, prove_trans_chain(rb, chain_terms, step_pfs)};
    };

    // Fallback weak-i BFS over LocalCC terms (handles paths whose endpoints were merged by CC).
    auto prove_path_bfs = [&](Term* start_a, Term* dest_a, Term* wi) -> std::pair<bool, Term*> {
        struct WEdge { Term* to; bool is_store; };
        std::unordered_map<Term*, std::vector<WEdge>, TermPtrHash, TermPtrEq> wadj;
        Term* rwi = lcc.find(wi);
        auto idx_guarded = [&](Term* k) -> bool {
            Term* rk = lcc.find(k);
            if (rk == rwi) return false;
            for (auto [ga, gb] : pos_eqs) {
                Term* rga = lcc.find(ga), *rgb = lcc.find(gb);
                if ((rga == rwi && rgb == rk) || (rga == rk && rgb == rwi)) return true;
            }
            return false;
        };
        for (Term* t : lcc.terms) {
            Term *base = nullptr, *sk = nullptr, *sv = nullptr;
            if (!is_store_term(t, base, sk, sv)) continue;
            if (!idx_guarded(sk)) continue;
            wadj[t].push_back({base, true});
            wadj[base].push_back({t, true});
        }
        // Connect equivalence-class peers via forest edges (all proven by LocalCC).
        for (const auto& [u, edges] : lcc.forest) {
            if (!u->sort()->real_sort()->is_array_sort()) continue;
            for (const auto& e : edges) {
                if (e.to->sort()->real_sort()->is_array_sort()) {
                    wadj[u].push_back({e.to, false});
                }
            }
        }
        std::unordered_map<Term*, std::pair<Term*, bool>, TermPtrHash, TermPtrEq> prev;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{start_a};
        std::vector<Term*> q{start_a};
        bool found = false;
        for (size_t qi = 0; qi < q.size() && !found; ++qi) {
            auto it = wadj.find(q[qi]);
            if (it == wadj.end()) continue;
            for (const auto& e : it->second) {
                if (vis.insert(e.to).second) {
                    prev.emplace(e.to, std::make_pair(q[qi], e.is_store));
                    if (e.to == dest_a) { found = true; break; }
                    q.push_back(e.to);
                }
            }
        }
        if (!found) return {false, nullptr};
        std::vector<std::tuple<Term*, Term*, bool>> steps;
        for (Term* cur = dest_a; cur != start_a; ) {
            auto it = prev.find(cur);
            steps.emplace_back(it->second.first, cur, it->second.second);
            cur = it->second.first;
        }
        std::reverse(steps.begin(), steps.end());
        std::vector<Term*> chain_terms;
        std::vector<Term*> step_pfs;
        chain_terms.push_back(th.term(th.get_select_fun(start_a->sort()), start_a, wi));
        for (auto [u, v, is_st] : steps) {
            auto [ok, pf] = is_st ? prove_store_select_edge(u, v, wi) : prove_strong_select_edge(u, v, wi);
            if (!ok) return {false, nullptr};
            chain_terms.push_back(th.term(th.get_select_fun(v->sort()), v, wi));
            step_pfs.push_back(pf);
        }
        return {true, prove_trans_chain(rb, chain_terms, step_pfs)};
    };

    if (rule == "weakeqExt") {
        if (cc_ann->paths().empty()) return nullptr;
        const auto& seg = cc_ann->paths()[0];
        if (seg.terms.size() < 2 || seg.terms.size() != seg.store_idxs.size() + 1) return nullptr;
        for (auto [ga, gb] : pos_eqs) {
            if (!ga->sort()->real_sort()->is_array_sort()) continue;
            bool rev = false;
            if (unwrap_annot(seg.terms.front()) == ga && unwrap_annot(seg.terms.back()) == gb) {
                rev = false;
            } else if (unwrap_annot(seg.terms.front()) == gb && unwrap_annot(seg.terms.back()) == ga) {
                rev = true;
            } else {
                continue;
            }
            const size_t m_cnt = seg.store_idxs.size();
            auto term_at = [&](size_t idx) -> Term* {
                return unwrap_annot(rev ? seg.terms[m_cnt - idx] : seg.terms[idx]);
            };
            auto idx_at = [&](size_t idx) -> Term* {
                Term* k = seg.store_idxs[rev ? (m_cnt - 1 - idx) : idx];
                return k ? unwrap_annot(k) : nullptr;
            };
            FunctionSymbol* diff_fn = th.get_diff_fun(ga->sort());
            if (!diff_fn) continue;
            Term* diff_t = th.term(diff_fn, ga, gb);
            Term* sel_ga_d = th.term(th.get_select_fun(ga->sort()), ga, diff_t);
            Term* sel_gb_d = th.term(th.get_select_fun(gb->sort()), gb, diff_t);
            Term* eq_sel_d = mk_raw_eq(th, sel_ga_d, sel_gb_d);

            // Build main select chain along `seg` at index `diff_t`, keeping `(= k diff_t)` open
            // for every store index `k` along the path.
            std::vector<Term*> chain_terms;
            std::vector<Term*> step_pfs;
            std::vector<Term*> open_ks;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_k;
            chain_terms.reserve(m_cnt + 1);
            step_pfs.reserve(m_cnt);
            chain_terms.push_back(sel_ga_d);
            bool ok_main = true;
            for (size_t m = 0; m < m_cnt; ++m) {
                Term* u = term_at(m);
                Term* v = term_at(m + 1);
                Term* sv = th.term(th.get_select_fun(v->sort()), v, diff_t);
                if (!idx_at(m)) {
                    auto [ok, pf] = prove_strong_select_edge(u, v, diff_t);
                    if (!ok) { ok_main = false; break; }
                    chain_terms.push_back(sv);
                    step_pfs.push_back(pf);
                } else {
                    Term *base = nullptr, *sk = nullptr, *sval = nullptr;
                    bool fwd = false;
                    if (is_store_term(u, base, sk, sval) && base == v) fwd = true;
                    else if (is_store_term(v, base, sk, sval) && base == u) fwd = false;
                    else { ok_main = false; break; }
                    Term* sto_t = fwd ? u : v;
                    Term* sel_sto = th.term(th.get_select_fun(sto_t->sort()), sto_t, diff_t);
                    Term* sel_base = th.term(th.get_select_fun(base->sort()), base, diff_t);
                    Term* eq_sk_d = mk_raw_eq(th, sk, diff_t);
                    Term* eq_sels = mk_raw_eq(th, sel_sto, sel_base);
                    Term* ss2 = rb.mk_ax(ResoluteRule::SELECTSTORE2, {eq_sk_d, eq_sels});
                    if (!fwd) ss2 = rb.flip_eq_proof(ss2, sel_sto, sel_base);
                    if (seen_k.insert(sk).second) open_ks.push_back(sk);
                    chain_terms.push_back(sv);
                    step_pfs.push_back(ss2);
                }
            }
            if (!ok_main || open_ks.empty()) continue;
            Term* main_pf = prove_trans_chain(rb, chain_terms, step_pfs);
            if (!main_pf) continue;

            // Eliminate each open `(= k diff_t)` using the matching negated select equality in clause.
            bool ok_all_k = true;
            for (Term* k : open_ks) {
                Term* eq_k_d = mk_raw_eq(th, k, diff_t);
                Term* sel_ga_k = th.term(th.get_select_fun(ga->sort()), ga, k);
                Term* sel_gb_k = th.term(th.get_select_fun(gb->sort()), gb, k);
                // Check if `(not (= (select a1 i1) (select a2 i2)))` matches `(ga, k) ~ (gb, k)`.
                bool eliminated = false;
                Term* rga = lcc.find(ga);
                Term* rgb = lcc.find(gb);
                Term* rk = lcc.find(k);
                for (Term* lt : clause_lits) {
                    bool neg = false;
                    Term* atom = strip_neg(lt, neg);
                    Term *lhs = nullptr, *rhs = nullptr;
                    if (!neg || !is_eq_pair(atom, lhs, rhs)) continue;
                    Term *la = nullptr, *li = nullptr, *ra = nullptr, *ri = nullptr;
                    if (!is_select_term(lhs, la, li) || !is_select_term(rhs, ra, ri)) continue;
                    bool d1 = (lcc.find(la) == rga && lcc.find(ra) == rgb &&
                               lcc.find(li) == rk && lcc.find(ri) == rk);
                    bool d2 = (lcc.find(la) == rgb && lcc.find(ra) == rga &&
                               lcc.find(li) == rk && lcc.find(ri) == rk);
                    if (!d1 && !d2) continue;
                    Term* a1 = d1 ? la : ra;
                    Term* i1 = d1 ? li : ri;
                    Term* a2 = d1 ? ra : la;
                    Term* i2 = d1 ? ri : li;
                    // Build `(= sel_ga_d sel_gb_d)` from open `(= k diff_t)` and open `(= lhs rhs)`.
                    std::vector<Term*> sub_chain;
                    std::vector<Term*> sub_pfs;
                    sub_chain.push_back(sel_ga_d);
                    // Step 1: `(select ga diff) = (select ga k)` via `:cong` + `:refl(ga)` + `:symm(k, diff)`.
                    {
                        Term* eq_aa = mk_raw_eq(th, ga, ga);
                        Term* eq_dk = mk_raw_eq(th, diff_t, k);
                        Term* cg = rb.mk_ax(ResoluteRule::CONG,
                                            {mk_raw_not(th, eq_aa), mk_raw_not(th, eq_dk),
                                             mk_raw_eq(th, sel_ga_d, sel_ga_k)});
                        Term* c1 = rb.mk_res(eq_aa, lcc.cached_refl(ga), cg);
                        Term* c2 = rb.mk_res(eq_dk, rb.mk_symm(k, diff_t), c1);
                        sub_chain.push_back(sel_ga_k);
                        sub_pfs.push_back(c2);
                    }
                    // Step 2: `(select ga k) = (select a1 k) = (select a1 i1)` if needed.
                    if (ga != a1) {
                        auto [ok1, pf1] = prove_strong_select_edge(ga, a1, k);
                        if (!ok1) continue;
                        sub_chain.push_back(th.term(th.get_select_fun(a1->sort()), a1, k));
                        sub_pfs.push_back(pf1);
                    }
                    if (k != i1) {
                        auto [ok1, pf1] = prove_select_idx_cong(a1, k, i1);
                        if (!ok1) continue;
                        sub_chain.push_back(th.term(th.get_select_fun(a1->sort()), a1, i1));
                        sub_pfs.push_back(pf1);
                    }
                    // Step 3: open `(= (select a1 i1) (select a2 i2))` (oriented as `d1` or flipped via `:symm`).
                    sub_chain.push_back(th.term(th.get_select_fun(a2->sort()), a2, i2));
                    sub_pfs.push_back(d1 ? nullptr : rb.mk_symm(lhs, rhs));
                    // Step 4: `(select a2 i2) = (select a2 k) = (select gb k)` if needed.
                    if (i2 != k) {
                        auto [ok2, pf2] = prove_select_idx_cong(a2, i2, k);
                        if (!ok2) continue;
                        sub_chain.push_back(th.term(th.get_select_fun(a2->sort()), a2, k));
                        sub_pfs.push_back(pf2);
                    }
                    if (a2 != gb) {
                        auto [ok2, pf2] = prove_strong_select_edge(a2, gb, k);
                        if (!ok2) continue;
                        sub_chain.push_back(sel_gb_k);
                        sub_pfs.push_back(pf2);
                    }
                    // Step 5: `(select gb k) = (select gb diff)` via `:cong` + `:refl(gb)` + open `(= k diff)`.
                    {
                        Term* eq_bb = mk_raw_eq(th, gb, gb);
                        Term* cg = rb.mk_ax(ResoluteRule::CONG,
                                            {mk_raw_not(th, eq_bb), mk_raw_not(th, eq_k_d),
                                             mk_raw_eq(th, sel_gb_k, sel_gb_d)});
                        Term* c1 = rb.mk_res(eq_bb, lcc.cached_refl(gb), cg);
                        sub_chain.push_back(sel_gb_d);
                        sub_pfs.push_back(c1);
                    }
                    Term* sub_pf = prove_trans_chain(rb, sub_chain, sub_pfs);
                    if (!sub_pf) continue;
                    main_pf = rb.mk_res(eq_k_d, main_pf, sub_pf);
                    eliminated = true;
                    break;
                }
                if (!eliminated) { ok_all_k = false; break; }
            }
            if (!ok_all_k) continue;
            Term* ext_ax = rb.mk_ax(ResoluteRule::EXTDIFF, {mk_raw_eq(th, ga, gb), mk_raw_not(th, eq_sel_d)});
            Term* fin = rb.mk_res(eq_sel_d, main_pf, ext_ax);
            if (fin && lcc.verify_subclause(fin)) return fin;
        }
        return nullptr;
    }

    if (rule == "readOverWeakEQ") {
        for (auto [ga, gb] : pos_eqs) {
            Term *sa1 = nullptr, *si1 = nullptr, *sa2 = nullptr, *si2 = nullptr;
            if (!is_select_term(ga, sa1, si1) || !is_select_term(gb, sa2, si2)) continue;
            if (lcc.find(si1) != lcc.find(si2)) continue;
            Term* wi = si1;
            std::pair<bool, Term*> mid{false, nullptr};
            if (!cc_ann->paths().empty()) {
                const auto& seg = cc_ann->paths()[0];
                if (seg.weak_idx) wi = unwrap_annot(seg.weak_idx);
                if (lcc.find(wi) == lcc.find(si1) && lcc.find(wi) == lcc.find(si2)) {
                    mid = prove_path_from_segment(sa1, sa2, wi, seg);
                }
            }
            if (!mid.first) {
                wi = si1;
                mid = prove_path_bfs(sa1, sa2, wi);
            }
            if (!mid.first) continue;
            std::vector<Term*> chain;
            std::vector<Term*> pfs;
            Term* s1_wi = th.term(th.get_select_fun(sa1->sort()), sa1, wi);
            Term* s2_wi = th.term(th.get_select_fun(sa2->sort()), sa2, wi);
            chain.push_back(ga);
            if (si1 != wi) {
                auto [ok1, pf1] = prove_select_idx_cong(sa1, si1, wi);
                if (!ok1) continue;
                chain.push_back(s1_wi); pfs.push_back(pf1);
            }
            if (sa1 != sa2) {
                chain.push_back(s2_wi); pfs.push_back(mid.second);
            }
            if (wi != si2) {
                auto [ok2, pf2] = prove_select_idx_cong(sa2, wi, si2);
                if (!ok2) continue;
                chain.push_back(gb); pfs.push_back(pf2);
            }
            Term* fin = prove_trans_chain(rb, chain, pfs);
            if (fin && lcc.verify_subclause(fin)) return fin;
        }
        return nullptr;
    }

    // `readConstWeakEQ`: `(select a i) = v` when `a ~_i (const v)`
    for (auto [ga, gb] : pos_eqs) {
        for (int side = 0; side < 2; ++side) {
            Term* sel_t = (side == 0) ? ga : gb;
            Term* val_t = (side == 0) ? gb : ga;
            Term *sa = nullptr, *si = nullptr;
            if (!is_select_term(sel_t, sa, si)) continue;
            // Find `(const val_t)` in clause terms.
            Term* con_t = nullptr;
            for (Term* t : lcc.terms) {
                Term* cv = nullptr;
                if (is_const_arr_term(t, cv) && cv == val_t && t->sort()->equals_sort(sa->sort())) {
                    con_t = t;
                    break;
                }
            }
            if (!con_t) continue;
            Term* wi = si;
            std::pair<bool, Term*> mid{false, nullptr};
            if (!cc_ann->paths().empty()) {
                const auto& seg = cc_ann->paths()[0];
                if (seg.weak_idx) wi = unwrap_annot(seg.weak_idx);
                if (lcc.find(wi) == lcc.find(si)) mid = prove_path_from_segment(sa, con_t, wi, seg);
            }
            if (!mid.first) { wi = si; mid = prove_path_bfs(sa, con_t, wi); }
            if (!mid.first) continue;
            std::vector<Term*> chain;
            std::vector<Term*> pfs;
            Term* sel_wi = th.term(th.get_select_fun(sa->sort()), sa, wi);
            Term* sel_con = th.term(th.get_select_fun(con_t->sort()), con_t, wi);
            chain.push_back(sel_t);
            if (si != wi) {
                auto [ok1, pf1] = prove_select_idx_cong(sa, si, wi);
                if (!ok1) continue;
                chain.push_back(sel_wi); pfs.push_back(pf1);
            }
            if (sa != con_t) {
                chain.push_back(sel_con); pfs.push_back(mid.second);
            }
            Term* c_ax = rb.mk_ax(ResoluteRule::CONST, {mk_raw_eq(th, sel_con, val_t)});
            chain.push_back(val_t); pfs.push_back(c_ax);
            Term* fin = prove_trans_chain(rb, chain, pfs);
            if (!fin) continue;
            if (side == 1) fin = rb.flip_eq_proof(fin, ga, gb);
            if (fin && lcc.verify_subclause(fin)) return fin;
        }
    }
    return nullptr;
}

} // namespace helix
