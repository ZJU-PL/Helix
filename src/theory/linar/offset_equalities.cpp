#include "theory/linar/offset_equalities.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix {

OffsetEqualityTable::OffsetEqualityTable() {
    ensure_var(kZeroVar);
}

uint32_t OffsetEqualityTable::ensure_var(uint32_t ext_id) {
    auto [it, ins] = ext_to_int_.emplace(ext_id, static_cast<uint32_t>(vars_.size()));
    if (ins) {
        uint32_t idx = it->second;
        int_to_ext_.push_back(ext_id);
        VarState st;
        st.root = idx;
        st.offset = Rational::zero();
        st.members.push_back(idx);
        vars_.push_back(std::move(st));
    }
    return it->second;
}

void OffsetEqualityTable::reroot(uint32_t x, std::vector<SavedLink>& saved) {
    std::vector<uint32_t> path;
    uint32_t cur = x;
    while (vars_[cur].parent != UINT32_MAX) {
        path.push_back(cur);
        cur = vars_[cur].parent;
    }
    if (path.empty()) return;
    // Save old tree links along path before reversing
    for (uint32_t node : path) {
        saved.push_back({node, vars_[node].parent, vars_[node].parent_edge});
    }
    saved.push_back({cur, vars_[cur].parent, vars_[cur].parent_edge});
    for (size_t i = path.size(); i > 0; --i) {
        uint32_t child = path[i - 1];
        uint32_t par = vars_[child].parent;
        uint32_t e = vars_[child].parent_edge;
        vars_[par].parent = child;
        vars_[par].parent_edge = e;
    }
    vars_[x].parent = UINT32_MAX;
    vars_[x].parent_edge = UINT32_MAX;
}

OffsetEqualityTable::NormKey OffsetEqualityTable::normalize_poly(const Poly& p) const {
    if (p.def.size() == 1) {
        const auto& [ext_v, coeff] = p.def[0];
        NormKey key;
        auto it = ext_to_int_.find(ext_v);
        if (it == ext_to_int_.end()) {
            key.const_off = p.const_off;
            if (!coeff.is_zero()) key.terms.emplace_back(ext_v, coeff);
            return key;
        }
        uint32_t iv = it->second;
        uint32_t r_ext = int_to_ext_[vars_[iv].root];
        key.const_off = vars_[iv].offset.is_zero() ? p.const_off : p.const_off.add(coeff.mul(vars_[iv].offset));
        if (r_ext != kZeroVar && !coeff.is_zero()) key.terms.emplace_back(r_ext, coeff);
        return key;
    }
    std::unordered_map<uint32_t, Rational> acc;
    Rational coff = p.const_off;
    for (const auto& [ext_v, coeff] : p.def) {
        auto it = ext_to_int_.find(ext_v);
        if (it == ext_to_int_.end()) {
            acc[ext_v] = acc[ext_v].add(coeff);
            continue;
        }
        uint32_t iv = it->second;
        uint32_t r = vars_[iv].root;
        uint32_t r_ext = int_to_ext_[r];
        if (!vars_[iv].offset.is_zero()) {
            coff = coff.add(coeff.mul(vars_[iv].offset));
        }
        if (r_ext != kZeroVar) {
            acc[r_ext] = acc[r_ext].add(coeff);
        }
    }
    NormKey key;
    key.const_off = coff;
    key.terms.reserve(acc.size());
    for (auto& [v, c] : acc) {
        if (!c.is_zero()) key.terms.emplace_back(v, c);
    }
    std::sort(key.terms.begin(), key.terms.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    return key;
}

void OffsetEqualityTable::collect_poly_eq_edges(uint32_t p1, uint32_t p2,
                                                std::vector<uint32_t>& out) const {
    std::unordered_set<uint32_t> seen_edges;
    // Every variable in p1/p2 that was replaced by its root (or zero) contributes its path to root.
    auto add_var_to_root = [&](uint32_t ext_v) {
        auto it = ext_to_int_.find(ext_v);
        if (it == ext_to_int_.end()) return;
        uint32_t cur = it->second;
        while (vars_[cur].parent != UINT32_MAX) {
            uint32_t e = vars_[cur].parent_edge;
            if (e != UINT32_MAX && seen_edges.insert(e).second) out.push_back(e);
            cur = vars_[cur].parent;
        }
    };
    for (const auto& [v, _] : polys_[p1].def) add_var_to_root(v);
    for (const auto& [v, _] : polys_[p2].def) add_var_to_root(v);
}

void OffsetEqualityTable::reindex_poly(uint32_t pidx, std::vector<ImpliedEq>& out_eqs) {
    if (poly_in_table_[pidx]) {
        auto it = norm_table_.find(poly_keys_[pidx]);
        if (it != norm_table_.end() && it->second == pidx) {
            norm_table_.erase(it);
        }
        poly_in_table_[pidx] = 0;
    }
    NormKey nk = normalize_poly(polys_[pidx]);
    poly_keys_[pidx] = nk;
    auto [it, ins] = norm_table_.emplace(nk, pidx);
    if (ins) {
        poly_in_table_[pidx] = 1;
    } else if (it->second != pidx) {
        ImpliedEq eq;
        eq.term1_tag = polys_[it->second].term_tag;
        eq.term2_tag = polys_[pidx].term_tag;
        collect_poly_eq_edges(it->second, pidx, eq.edge_indices);
        out_eqs.push_back(std::move(eq));
    }
}

void OffsetEqualityTable::register_poly(uint32_t term_tag,
                                        const std::vector<std::pair<uint32_t, Rational>>& terms,
                                        const Rational& const_off) {
    Poly p;
    p.term_tag = term_tag;
    p.def = terms;
    p.const_off = const_off;
    uint32_t pidx = static_cast<uint32_t>(polys_.size());
    polys_.push_back(std::move(p));
    poly_keys_.push_back({});
    poly_in_table_.push_back(0);
    for (const auto& [ext_v, _] : polys_.back().def) {
        uint32_t iv = ensure_var(ext_v);
        vars_[iv].dep_polys.push_back(pidx);
    }
    std::vector<ImpliedEq> dummy;
    reindex_poly(pidx, dummy);
}

bool OffsetEqualityTable::assert_offset_eq(uint32_t lhs_id, uint32_t rhs_id, const Rational& k,
                                           uint32_t reason_tag, std::vector<ImpliedEq>& out_eqs) {
    uint32_t u = ensure_var(lhs_id);
    uint32_t v = ensure_var(rhs_id);
    uint32_t ru = vars_[u].root;
    uint32_t rv = vars_[v].root;
    if (ru == rv) return false;

    // Keep kZeroVar (index 0) as root if present; otherwise merge smaller class into larger.
    bool swap = false;
    if (rv == 0) swap = false;
    else if (ru == 0) swap = true;
    else if (vars_[ru].members.size() > vars_[rv].members.size()) swap = true;

    uint32_t a = u, b = v;
    Rational kab = k; // a - b = kab
    if (swap) {
        std::swap(a, b);
        kab = kab.negate();
        std::swap(ru, rv);
    }
    // Now ru merges into rv:
    //   a = ru + off_a, b = rv + off_b, a - b = kab
    //   => ru = rv + (off_b + kab - off_a)
    Rational delta = vars_[b].offset.add(kab).sub(vars_[a].offset);

    MergeUndo undo;
    undo.old_root = ru;
    undo.new_root = rv;
    undo.old_members_size = vars_[rv].members.size();
    undo.edges_size = edges_.size();

    uint32_t eidx = static_cast<uint32_t>(edges_.size());
    edges_.push_back({lhs_id, rhs_id, k, reason_tag});

    reroot(a, undo.saved_tree);
    undo.saved_tree.push_back({a, vars_[a].parent, vars_[a].parent_edge});
    vars_[a].parent = b;
    vars_[a].parent_edge = eidx;

    std::vector<uint32_t> affected_polys;
    for (uint32_t m : vars_[ru].members) {
        vars_[m].root = rv;
        vars_[m].offset = vars_[m].offset.add(delta);
        vars_[rv].members.push_back(m);
        for (uint32_t pidx : vars_[m].dep_polys) affected_polys.push_back(pidx);
    }
    merge_undo_.push_back(std::move(undo));

    std::sort(affected_polys.begin(), affected_polys.end());
    affected_polys.erase(std::unique(affected_polys.begin(), affected_polys.end()), affected_polys.end());
    for (uint32_t pidx : affected_polys) {
        reindex_poly(pidx, out_eqs);
    }
    return true;
}

bool OffsetEqualityTable::explain_same_class(uint32_t x_id, uint32_t y_id,
                                             std::vector<uint32_t>& out_edge_indices) const {
    auto ix = ext_to_int_.find(x_id);
    auto iy = ext_to_int_.find(y_id);
    if (ix == ext_to_int_.end() || iy == ext_to_int_.end()) return false;
    uint32_t x = ix->second;
    uint32_t y = iy->second;
    if (vars_[x].root != vars_[y].root) return false;
    // Collect LCA path in proof tree
    std::unordered_map<uint32_t, size_t> x_anc;
    std::vector<uint32_t> x_edges;
    uint32_t cur = x;
    while (true) {
        x_anc[cur] = x_edges.size();
        if (vars_[cur].parent == UINT32_MAX) break;
        x_edges.push_back(vars_[cur].parent_edge);
        cur = vars_[cur].parent;
    }
    cur = y;
    std::vector<uint32_t> y_edges;
    while (!x_anc.count(cur)) {
        if (vars_[cur].parent == UINT32_MAX) return false;
        y_edges.push_back(vars_[cur].parent_edge);
        cur = vars_[cur].parent;
    }
    size_t cut = x_anc[cur];
    for (size_t i = 0; i < cut; ++i) out_edge_indices.push_back(x_edges[i]);
    for (uint32_t e : y_edges) out_edge_indices.push_back(e);
    return true;
}

void OffsetEqualityTable::backtrack_to(size_t m) {
    if (merge_undo_.size() <= m) return;
    std::vector<uint32_t> affected_polys;
    while (merge_undo_.size() > m) {
        MergeUndo undo = std::move(merge_undo_.back());
        merge_undo_.pop_back();
        // Restore proof-tree parent links in reverse save order
        for (size_t i = undo.saved_tree.size(); i > 0; --i) {
            const SavedLink& sl = undo.saved_tree[i - 1];
            vars_[sl.node].parent = sl.parent;
            vars_[sl.node].parent_edge = sl.parent_edge;
        }
        // Recover delta from any moved member (members[old_members_size .. end))
        uint32_t rv = undo.new_root;
        uint32_t ru = undo.old_root;
        Rational delta = vars_[ru].offset;
        for (size_t i = undo.old_members_size; i < vars_[rv].members.size(); ++i) {
            uint32_t mem = vars_[rv].members[i];
            vars_[mem].root = ru;
            vars_[mem].offset = vars_[mem].offset.sub(delta);
            for (uint32_t pidx : vars_[mem].dep_polys) affected_polys.push_back(pidx);
        }
        vars_[rv].members.resize(undo.old_members_size);
        edges_.resize(undo.edges_size);
    }
    std::sort(affected_polys.begin(), affected_polys.end());
    affected_polys.erase(std::unique(affected_polys.begin(), affected_polys.end()), affected_polys.end());
    std::vector<ImpliedEq> dummy;
    for (uint32_t pidx : affected_polys) {
        if (pidx < polys_.size()) reindex_poly(pidx, dummy);
    }
}

void OffsetEqualityTable::clear() {
    backtrack_to(0);
    ext_to_int_.clear();
    int_to_ext_.clear();
    vars_.clear();
    polys_.clear();
    poly_keys_.clear();
    poly_in_table_.clear();
    norm_table_.clear();
    edges_.clear();
    poly_marks_.clear();
    ensure_var(kZeroVar);
}

void OffsetEqualityTable::push() {
    poly_marks_.push_back(polys_.size());
}

void OffsetEqualityTable::pop() {
    if (poly_marks_.empty()) return;
    size_t mark = poly_marks_.back();
    poly_marks_.pop_back();
    while (polys_.size() > mark) {
        uint32_t pidx = static_cast<uint32_t>(polys_.size() - 1);
        if (poly_in_table_[pidx]) {
            auto it = norm_table_.find(poly_keys_[pidx]);
            if (it != norm_table_.end() && it->second == pidx) norm_table_.erase(it);
        }
        for (const auto& [ext_v, _] : polys_.back().def) {
            auto it = ext_to_int_.find(ext_v);
            if (it != ext_to_int_.end()) {
                auto& deps = vars_[it->second].dep_polys;
                if (!deps.empty() && deps.back() == pidx) deps.pop_back();
            }
        }
        polys_.pop_back();
        poly_keys_.pop_back();
        poly_in_table_.pop_back();
    }
}

} // namespace helix
