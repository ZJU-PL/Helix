#include "proof/proof_simplifier.hpp"
#include "logic/smtlib_constants.hpp"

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
        if (b->id() < a->id()) atom = th.mk_eq(b, a);
    }
    return neg ? th.term(th.not_fun(), atom) : atom;
}

Term* neg_norm_lit(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.mk_eq(b, a);
    }
    return neg ? atom : th.term(th.not_fun(), atom);
}

using LitSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;

LitSet extract_lits(Theory& th, Term* ct) {
    ct = unwrap_annot(ct);
    LitSet out;
    if (!ct || ct == th.false_term()) return out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) out.insert(norm_lit(th, p));
        return out;
    }
    out.insert(norm_lit(th, ct));
    return out;
}

size_t count_dag_nodes(Term* root) {
    if (!root) return 0;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> st{root};
    while (!st.empty()) {
        Term* n = st.back();
        st.pop_back();
        if (!n || !vis.insert(n).second) continue;
        Term* raw = unwrap_annot(n);
        if (raw && raw->is_application() && raw->as_app()->function()->name() == "res" &&
            raw->as_app()->num_params() == 3) {
            st.push_back(raw->as_app()->param(1));
            st.push_back(raw->as_app()->param(2));
        }
    }
    return vis.size();
}

struct ResKey {
    Term* piv;
    Term* p1;
    Term* p2;
    bool operator==(const ResKey& o) const noexcept {
        return piv == o.piv && p1 == o.p1 && p2 == o.p2;
    }
};

struct ResKeyHash {
    size_t operator()(const ResKey& k) const noexcept {
        size_t h = hash_utils::hash_ptr(k.piv);
        h ^= hash_utils::hash_ptr(k.p1) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        h ^= hash_utils::hash_ptr(k.p2) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

struct SimpInfo {
    Term* node = nullptr;
    LitSet lits;
    Term* raw_leaf = nullptr; // unsplit normalized leaf formula (handles unit `(or ...)` clauses)
};

} // namespace

Term* ProofSimplifier::simplify(Theory& th, Term* proof_term, ProofSimplifyStats* out_stats) {
    if (!proof_term) return nullptr;
    ProofSimplifyStats st_local;
    st_local.nodes_before = count_dag_nodes(proof_term);

    auto run_bottom_up = [&](Term* root) -> Term* {
        std::unordered_map<Term*, SimpInfo, TermPtrHash, TermPtrEq> memo;
        std::unordered_map<ResKey, Term*, ResKeyHash> cse_res;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cse_leaf;

        struct Frame { Term* node; bool post; };
        std::vector<Frame> st{{root, false}};
        while (!st.empty()) {
            auto [node, post] = st.back();
            st.pop_back();
            if (!node || memo.count(node)) continue;
            Term* raw = unwrap_annot(node);
            if (!raw || !raw->is_application()) {
                memo[node] = {node, {}};
                continue;
            }
            auto* app = raw->as_app();
            std::string_view fn = app->function()->name();
            if (fn != "res" || app->num_params() != 3) {
                Term* canon = node;
                if (auto it = cse_leaf.find(node); it != cse_leaf.end()) {
                    canon = it->second;
                    if (canon != node) ++st_local.merged_cse;
                } else {
                    cse_leaf[node] = node;
                }
                LitSet ls = (app->num_params() == 1) ? extract_lits(th, app->param(0)) : LitSet{};
                Term* rl = (app->num_params() == 1) ? norm_lit(th, app->param(0)) : nullptr;
                memo[node] = {canon, std::move(ls), rl};
                continue;
            }
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!memo.count(p1)) st.push_back({p1, false});
                if (!memo.count(p2)) st.push_back({p2, false});
                continue;
            }
            const auto& i1 = memo[p1];
            const auto& i2 = memo[p2];
            Term* piv = norm_lit(th, app->param(0));
            Term* npiv = neg_norm_lit(th, app->param(0));
            bool p1_pos = i1.lits.count(piv) > 0;
            bool p1_neg = i1.lits.count(npiv) > 0;
            bool p2_pos = i2.lits.count(piv) > 0;
            bool p2_neg = i2.lits.count(npiv) > 0;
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
                if (!p1_pos && !p1_neg && !p1_unit_pos && !p1_unit_neg) memo[node] = i1;
                else memo[node] = i2;
                continue;
            }
            if (i1.lits.empty() && !use_p1_unit) {
                ++st_local.eliminated_res;
                memo[node] = i1;
                continue;
            }
            if (i2.lits.empty() && !use_p2_unit) {
                ++st_local.eliminated_res;
                memo[node] = i2;
                continue;
            }
            LitSet out;
            Term* drop1 = dir1 ? piv : npiv;
            Term* drop2 = dir1 ? npiv : piv;
            out.reserve(i1.lits.size() + i2.lits.size());
            if (!use_p1_unit) {
                for (Term* l : i1.lits) if (l != drop1) out.insert(l);
            }
            if (!use_p2_unit) {
                for (Term* l : i2.lits) if (l != drop2) out.insert(l);
            }
            Term* s1 = i1.node;
            Term* s2 = i2.node;
            Term* canon_piv = app->param(0);
            ResKey key{piv, s1, s2};
            auto cit = cse_res.find(key);
            if (cit != cse_res.end()) {
                ++st_local.merged_cse;
                memo[node] = {cit->second, std::move(out), nullptr};
                continue;
            }
            Term* rebuilt = (s1 == p1 && s2 == p2) ? node : th.term(app->function(), canon_piv, s1, s2);
            cse_res[key] = rebuilt;
            memo[node] = {rebuilt, std::move(out), nullptr};
        }
        return memo.count(root) ? memo[root].node : root;
    };

    // Pass 1: Bottom-up dead-resolution pruning + CSE sharing
    Term* cur = run_bottom_up(proof_term);

    // Pass 2: RecyclePivots (RecyclePivots.java) — safe dominator-literal recycling on tree nodes
    // Compute proven literals and parent counts first, then recycle redundant pivot resolutions.
    std::unordered_map<Term*, LitSet, TermPtrHash, TermPtrEq> proven;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> indeg;
    {
        std::vector<std::pair<Term*, bool>> st{{cur, false}};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{cur};
        indeg[cur] = 0;
        while (!st.empty()) {
            auto [node, post] = st.back();
            st.pop_back();
            if (proven.count(node)) continue;
            Term* raw = unwrap_annot(node);
            if (!raw || !raw->is_application() || raw->as_app()->function()->name() != "res" ||
                raw->as_app()->num_params() != 3) {
                proven[node] = (raw && raw->is_application() && raw->as_app()->num_params() == 1)
                    ? extract_lits(th, raw->as_app()->param(0)) : LitSet{};
                continue;
            }
            auto* app = raw->as_app();
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({node, true});
                ++indeg[p1];
                ++indeg[p2];
                if (vis.insert(p1).second) st.push_back({p1, false});
                if (vis.insert(p2).second) st.push_back({p2, false});
            } else {
                Term* piv = norm_lit(th, app->param(0));
                Term* npiv = neg_norm_lit(th, app->param(0));
                const auto& l1 = proven[p1];
                const auto& l2 = proven[p2];
                bool dir1 = l1.count(piv) > 0 && l2.count(npiv) > 0;
                Term* drop1 = dir1 ? piv : npiv;
                Term* drop2 = dir1 ? npiv : piv;
                LitSet out;
                for (Term* l : l1) if (l != drop1) out.insert(l);
                for (Term* l : l2) if (l != drop2) out.insert(l);
                proven[node] = std::move(out);
            }
        }
    }
    bool recycled = false;
    {
        std::unordered_map<Term*, LitSet, TermPtrHash, TermPtrEq> safe;
        safe[cur] = {};
        std::vector<Term*> order;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> seen_parents;
        std::vector<Term*> q{cur};
        for (size_t qi = 0; qi < q.size(); ++qi) {
            Term* node = q[qi];
            order.push_back(node);
            Term* raw = unwrap_annot(node);
            if (!raw || !raw->is_application() || raw->as_app()->function()->name() != "res" ||
                raw->as_app()->num_params() != 3) continue;
            auto* app = raw->as_app();
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            Term* piv = norm_lit(th, app->param(0));
            Term* npiv = neg_norm_lit(th, app->param(0));
            const auto& sl = safe[node];
            if (indeg[p1] == 1 && indeg[p2] == 1) {
                const auto& l1 = proven[p1];
                const auto& l2 = proven[p2];
                bool dir1 = l1.count(piv) > 0 && l2.count(npiv) > 0;
                bool dir2 = l1.count(npiv) > 0 && l2.count(piv) > 0;
                if (dir1 || dir2) {
                    Term* lit1 = dir1 ? piv : npiv;
                    Term* lit2 = dir1 ? npiv : piv;
                    if (!sl.count(lit1) && !sl.count(lit2)) {
                        LitSet s1 = sl; s1.insert(lit1);
                        LitSet s2 = sl; s2.insert(lit2);
                        safe[p1] = std::move(s1);
                        safe[p2] = std::move(s2);
                    } else {
                        safe[p1] = sl;
                        safe[p2] = sl;
                    }
                } else {
                    safe[p1] = sl;
                    safe[p2] = sl;
                }
            }
            if (++seen_parents[p1] == indeg[p1]) q.push_back(p1);
            if (++seen_parents[p2] == indeg[p2]) q.push_back(p2);
        }
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> rebuilt_map;
        for (auto it = order.rbegin(); it != order.rend(); ++it) {
            Term* node = *it;
            Term* raw = unwrap_annot(node);
            if (!raw || !raw->is_application() || raw->as_app()->function()->name() != "res" ||
                raw->as_app()->num_params() != 3) {
                rebuilt_map[node] = node;
                continue;
            }
            auto* app = raw->as_app();
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            Term* np1 = rebuilt_map.count(p1) ? rebuilt_map[p1] : p1;
            Term* np2 = rebuilt_map.count(p2) ? rebuilt_map[p2] : p2;
            Term* piv = norm_lit(th, app->param(0));
            Term* npiv = neg_norm_lit(th, app->param(0));
            auto sit = safe.find(node);
            if (sit != safe.end() && !sit->second.empty()) {
                const auto& l1 = proven[p1];
                const auto& l2 = proven[p2];
                bool dir1 = l1.count(piv) > 0 && l2.count(npiv) > 0;
                bool dir2 = l1.count(npiv) > 0 && l2.count(piv) > 0;
                if (dir1 && sit->second.count(piv)) {
                    rebuilt_map[node] = np1;
                    ++st_local.eliminated_res;
                    recycled = true;
                    continue;
                }
                if (dir1 && sit->second.count(npiv)) {
                    rebuilt_map[node] = np2;
                    ++st_local.eliminated_res;
                    recycled = true;
                    continue;
                }
                if (dir2 && sit->second.count(npiv)) {
                    rebuilt_map[node] = np1;
                    ++st_local.eliminated_res;
                    recycled = true;
                    continue;
                }
                if (dir2 && sit->second.count(piv)) {
                    rebuilt_map[node] = np2;
                    ++st_local.eliminated_res;
                    recycled = true;
                    continue;
                }
            }
            rebuilt_map[node] = (np1 == p1 && np2 == p2) ? node : th.term(app->function(), app->param(0), np1, np2);
        }
        cur = rebuilt_map.count(cur) ? rebuilt_map[cur] : cur;
    }

    // Pass 3: Re-prune and re-CSE if RecyclePivots eliminated any resolutions
    Term* result = recycled ? run_bottom_up(cur) : cur;
    st_local.nodes_after = count_dag_nodes(result);
    if (out_stats) *out_stats = st_local;
    return result;
}

} // namespace helix
