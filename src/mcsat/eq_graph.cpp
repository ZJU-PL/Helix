#include "mcsat/eq_graph.hpp"

#include <algorithm>
#include <cassert>

namespace helix::mcsat {

namespace {

inline void hash_combine(size_t& seed, size_t v) noexcept {
    seed ^= v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2);
}

} // namespace

size_t EqGraph::SigKeyHash::operator()(const SigKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.func_tag) * 0x9e3779b97f4a7c15ULL;
    for (EqNodeId a : k.arg_reps) hash_combine(h, static_cast<size_t>(a));
    return h;
}

size_t EqGraph::ValueKeyHash::operator()(const ValueKey& k) const noexcept {
    size_t h = static_cast<size_t>(k.sort_group) * 0x517cc1b727220a95ULL;
    hash_combine(h, k.value.hash());
    return h;
}

EqGraph::EqGraph(McsatTermTable& terms, const VariableDB& var_db, const Trail& trail)
    : terms_(terms), var_db_(var_db), trail_(trail) {
    clear();
}

void EqGraph::clear() {
    nodes_.clear();
    parent_.clear();
    class_size_.clear();
    next_.clear();
    adj_.clear();
    term_to_node_.clear();
    value_to_node_.clear();
    pos_to_neg_bool_node_.clear();
    apps_.clear();
    node_to_app_.clear();
    app_use_list_.clear();
    sig_table_.clear();
    eq_atoms_.clear();
    atom_term_to_eq_.clear();
    eq_use_list_.clear();
    recent_terms_.clear();
    recent_apps_.clear();
    recent_eqs_.clear();
    pending_recheck_terms_.clear();
    pending_recheck_apps_.clear();
    pending_recheck_eqs_.clear();
    merge_undo_.clear();
    scopes_.clear();
    current_scope_ = 0;
    trail_i_ = 0;
    next_edge_id_ = 1;
    merge_queue_.clear();
    merge_head_ = 0;
    propagated_.clear();
    propagated_head_ = 0;
    in_conflict_ = false;
    conflict_lhs_ = kNullEqNode;
    conflict_rhs_ = kNullEqNode;
    conflict_kind_ = EdgeKind::TRAIL_VALUE;
    conflict_aux_term_ = kNullTerm;
    app_stamp_.clear();
    cur_app_stamp_ = 0;
    eq_stamp_.clear();
    cur_eq_stamp_ = 0;
    bfs_stamp_.clear();
    cur_bfs_stamp_ = 0;
    bfs_parent_node_.clear();
    bfs_parent_edge_.clear();

    // Initialize built-in Boolean constant nodes and bind them at base scope 0.
    true_val_node_ = get_or_create_value_node(kBoolSort, McsatValue::from_bool(true));
    false_val_node_ = get_or_create_value_node(kBoolSort, McsatValue::from_bool(false));
    true_term_node_ = add_term(kTrueTerm);
    false_term_node_ = add_term(kFalseTerm);

    enqueue_merge(true_term_node_, true_val_node_, EdgeKind::TRAIL_VALUE);
    enqueue_merge(false_term_node_, false_val_node_, EdgeKind::TRAIL_VALUE);
    drain_merge_queue();
    propagated_.clear();
    propagated_head_ = 0;
}

EqNodeId EqGraph::get_or_create_value_node(McsatSortId sort_group, const McsatValue& val) {
    ValueKey key{sort_group, val};
    if (auto it = value_to_node_.find(key); it != value_to_node_.end()) {
        return it->second;
    }
    const EqNodeId id = static_cast<EqNodeId>(nodes_.size());
    Node n;
    n.is_value = true;
    n.term = kNullTerm;
    n.sort_group = sort_group;
    n.value = val;
    nodes_.push_back(std::move(n));
    parent_.push_back(id);
    class_size_.push_back(1);
    next_.push_back(id);
    adj_.emplace_back();
    app_use_list_.emplace_back();
    eq_use_list_.emplace_back();
    value_to_node_.emplace(std::move(key), id);
    return id;
}

EqNodeId EqGraph::add_term(TermId t) {
    if (!terms_.is_bool(t)) {
        t = unsigned_term(t);
    }
    if (auto it = term_to_node_.find(t); it != term_to_node_.end()) {
        return it->second;
    }
    const EqNodeId id = static_cast<EqNodeId>(nodes_.size());
    Node n;
    n.is_value = false;
    n.term = t;
    n.sort_group = terms_.value_sort_group(t);
    nodes_.push_back(std::move(n));
    parent_.push_back(id);
    class_size_.push_back(1);
    next_.push_back(id);
    adj_.emplace_back();
    app_use_list_.emplace_back();
    eq_use_list_.emplace_back();
    term_to_node_.emplace(t, id);

    if (terms_.is_bool(t) && is_neg_term(t) && t != kFalseTerm) {
        const TermId pos = unsigned_term(t);
        pos_to_neg_bool_node_[pos] = id;
        // If positive term is already assigned on the trail before trail_i_, bind immediately.
        const VariableId v = var_db_.find_var(pos);
        if (v != kNullVar && trail_.has_value(v) && trail_.get_index(v) < trail_i_) {
            const bool bval = !trail_.get_bool_value(v);
            enqueue_merge(id, bval ? true_val_node_ : false_val_node_, EdgeKind::TRAIL_VALUE);
        }
    } else if (t != kTrueTerm && t != kFalseTerm) {
        // If term was already assigned on the trail before trail_i_, bind immediately.
        const VariableId v = var_db_.find_var(unsigned_term(t));
        if (v != kNullVar && trail_.has_value(v) && trail_.get_index(v) < trail_i_) {
            const McsatValue& tv = trail_.get_value(v);
            EqNodeId vnode = get_or_create_value_node(nodes_[id].sort_group, tv);
            enqueue_merge(id, vnode, EdgeKind::TRAIL_VALUE);
        }
    }
    if (current_scope_ > 0 && t != kTrueTerm && t != kFalseTerm) {
        recent_terms_.emplace_back(id, current_scope_);
    }
    return id;
}

EqGraph::SigKey EqGraph::compute_sig(const AppInfo& info) const {
    SigKey key;
    key.func_tag = info.func_tag;
    key.arg_reps.reserve(info.arg_nodes.size());
    for (EqNodeId a : info.arg_nodes) {
        key.arg_reps.push_back(find_rep(a));
    }
    return key;
}

void EqGraph::remove_from_sig_table(uint32_t app_idx) {
    auto it = sig_table_.find(apps_[app_idx].indexed_sig);
    if (it == sig_table_.end()) return;
    auto& bucket = it->second;
    for (size_t i = 0; i < bucket.size(); ++i) {
        if (bucket[i] == app_idx) {
            bucket[i] = bucket.back();
            bucket.pop_back();
            break;
        }
    }
    if (bucket.empty()) {
        sig_table_.erase(it);
    }
}

void EqGraph::insert_into_sig_table(uint32_t app_idx, bool emit_congruences) {
    SigKey sig = compute_sig(apps_[app_idx]);
    auto& bucket = sig_table_[sig];
    if (emit_congruences && !bucket.empty()) {
        const EqNodeId u = apps_[app_idx].app_node;
        const EqNodeId v = apps_[bucket[0]].app_node;
        if (find_rep(u) != find_rep(v)) {
            enqueue_merge(u, v, EdgeKind::CONGRUENCE);
        }
    }
    bucket.push_back(app_idx);
    apps_[app_idx].indexed_sig = std::move(sig);
}

void EqGraph::add_uf_app(TermId pos_app) {
    pos_app = unsigned_term(pos_app);
    const EqNodeId app_node = add_term(pos_app);
    if (node_to_app_.count(app_node) > 0) return;

    const TermNode& tn = terms_.node(pos_app);
    assert(tn.kind == TermKind::UF_APP);

    AppInfo info;
    info.app_node = app_node;
    info.func_tag = static_cast<uint64_t>(tn.func_id);
    info.added_scope = current_scope_;
    info.arg_nodes.reserve(tn.children.size());
    for (TermId c : tn.children) {
        info.arg_nodes.push_back(add_term(c));
    }

    const uint32_t app_idx = static_cast<uint32_t>(apps_.size());
    apps_.push_back(std::move(info));
    node_to_app_.emplace(app_node, app_idx);
    for (EqNodeId a : apps_[app_idx].arg_nodes) {
        app_use_list_[a].push_back(app_idx);
    }
    insert_into_sig_table(app_idx, /*emit_congruences=*/true);
    if (current_scope_ > 0) {
        recent_apps_.push_back(app_idx);
    }
}

void EqGraph::add_select(TermId pos_select) {
    pos_select = unsigned_term(pos_select);
    const EqNodeId app_node = add_term(pos_select);
    if (node_to_app_.count(app_node) > 0) return;

    const TermNode& tn = terms_.node(pos_select);
    assert(tn.kind == TermKind::SELECT);

    AppInfo info;
    info.app_node = app_node;
    info.func_tag = kSelectFuncTag;
    info.added_scope = current_scope_;
    info.arg_nodes.reserve(2);
    info.arg_nodes.push_back(add_term(tn.children[0]));
    info.arg_nodes.push_back(add_term(tn.children[1]));

    const uint32_t app_idx = static_cast<uint32_t>(apps_.size());
    apps_.push_back(std::move(info));
    node_to_app_.emplace(app_node, app_idx);
    for (EqNodeId a : apps_[app_idx].arg_nodes) {
        app_use_list_[a].push_back(app_idx);
    }
    insert_into_sig_table(app_idx, /*emit_congruences=*/true);
    if (current_scope_ > 0) {
        recent_apps_.push_back(app_idx);
    }
}

void EqGraph::add_eq_atom(TermId pos_eq_atom, TermId lhs, TermId rhs) {
    pos_eq_atom = unsigned_term(pos_eq_atom);
    if (atom_term_to_eq_.count(pos_eq_atom) > 0) return;

    const EqNodeId atom_node = add_term(pos_eq_atom);
    const EqNodeId lhs_node = add_term(lhs);
    const EqNodeId rhs_node = add_term(rhs);

    EqAtomInfo info;
    info.atom_node = atom_node;
    info.atom_term = pos_eq_atom;
    info.lhs = lhs_node;
    info.rhs = rhs_node;
    info.added_scope = current_scope_;

    const uint32_t eq_idx = static_cast<uint32_t>(eq_atoms_.size());
    eq_atoms_.push_back(info);
    atom_term_to_eq_.emplace(pos_eq_atom, eq_idx);
    eq_use_list_[lhs_node].push_back(eq_idx);
    if (rhs_node != lhs_node) {
        eq_use_list_[rhs_node].push_back(eq_idx);
    }
    if (current_scope_ > 0) {
        recent_eqs_.push_back(eq_idx);
    }

    // Immediate consistency/propagation check against current classes & trail.
    check_single_eq_atom(eq_idx);
    const VariableId av = var_db_.find_var(pos_eq_atom);
    if (av != kNullVar && trail_.has_value(av) && trail_.get_index(av) < trail_i_) {
        if (trail_.get_bool_value(av)) {
            enqueue_merge(lhs_node, rhs_node, EdgeKind::TRUE_EQUALITY, pos_eq_atom);
        }
    }
}

EqNodeId EqGraph::find_term_node(TermId t) const noexcept {
    if (!terms_.is_bool(t)) t = unsigned_term(t);
    auto it = term_to_node_.find(t);
    return it == term_to_node_.end() ? kNullEqNode : it->second;
}

EqNodeId EqGraph::find_rep(EqNodeId n) const noexcept {
    while (parent_[n] != n) {
        n = parent_[n];
    }
    return n;
}

bool EqGraph::are_equal(TermId a, TermId b) const noexcept {
    const EqNodeId na = find_term_node(a);
    const EqNodeId nb = find_term_node(b);
    if (na == kNullEqNode || nb == kNullEqNode) return false;
    return find_rep(na) == find_rep(nb);
}

bool EqGraph::has_value(TermId t) const noexcept {
    const EqNodeId n = find_term_node(t);
    if (n == kNullEqNode) return false;
    return nodes_[find_rep(n)].is_value;
}

const McsatValue& EqGraph::get_value(TermId t) const noexcept {
    const EqNodeId n = find_term_node(t);
    assert(n != kNullEqNode);
    const EqNodeId r = find_rep(n);
    assert(nodes_[r].is_value);
    return nodes_[r].value;
}

void EqGraph::enqueue_merge(EqNodeId lhs, EqNodeId rhs, EdgeKind kind, TermId aux_term) {
    if (in_conflict_) return;
    merge_queue_.push_back(PendingMerge{lhs, rhs, kind, aux_term});
}

void EqGraph::check_single_eq_atom(uint32_t eq_idx) {
    if (in_conflict_) return;
    const EqAtomInfo& eq = eq_atoms_[eq_idx];
    const EqNodeId ra = find_rep(eq.lhs);
    const EqNodeId rb = find_rep(eq.rhs);
    if (ra == rb) {
        if (find_rep(eq.atom_node) != find_rep(true_term_node_)) {
            enqueue_merge(eq.atom_node, true_term_node_, EdgeKind::EQ_REFLEXIVITY, eq.atom_term);
        }
    } else if (nodes_[ra].is_value && nodes_[rb].is_value) {
        if (find_rep(eq.atom_node) != find_rep(false_term_node_)) {
            enqueue_merge(eq.atom_node, false_term_node_, EdgeKind::EQ_EVALUATION, eq.atom_term);
        }
    }
}

void EqGraph::rehash_apps_in_class(EqNodeId class_node, bool emit_congruences) {
    if (app_stamp_.size() < apps_.size()) {
        app_stamp_.resize(apps_.size(), 0);
    }
    ++cur_app_stamp_;
    std::vector<uint32_t> touched;

    EqNodeId cur = class_node;
    do {
        for (uint32_t app_idx : app_use_list_[cur]) {
            if (app_stamp_[app_idx] != cur_app_stamp_) {
                app_stamp_[app_idx] = cur_app_stamp_;
                touched.push_back(app_idx);
            }
        }
        cur = next_[cur];
    } while (cur != class_node);

    for (uint32_t app_idx : touched) {
        remove_from_sig_table(app_idx);
    }
    for (uint32_t app_idx : touched) {
        insert_into_sig_table(app_idx, emit_congruences);
    }
}

void EqGraph::check_eq_atoms_in_class(EqNodeId class_node) {
    if (in_conflict_) return;
    if (eq_stamp_.size() < eq_atoms_.size()) {
        eq_stamp_.resize(eq_atoms_.size(), 0);
    }
    ++cur_eq_stamp_;

    EqNodeId cur = class_node;
    do {
        for (uint32_t eq_idx : eq_use_list_[cur]) {
            if (eq_stamp_[eq_idx] != cur_eq_stamp_) {
                eq_stamp_[eq_idx] = cur_eq_stamp_;
                check_single_eq_atom(eq_idx);
                if (in_conflict_) return;
            }
        }
        cur = next_[cur];
    } while (cur != class_node);
}

void EqGraph::notify_class_got_value(EqNodeId class_node, EqNodeId val_node) {
    const McsatValue& val = nodes_[val_node].value;
    EqNodeId cur = class_node;
    do {
        if (!nodes_[cur].is_value) {
            const TermId t = nodes_[cur].term;
            if (t != kTrueTerm && t != kFalseTerm) {
                propagated_.push_back(PropagatedEntry{cur, t, val});
            }
        }
        cur = next_[cur];
    } while (cur != class_node);
}

void EqGraph::merge_once(const PendingMerge& pm) {
    if (in_conflict_) return;
    const EqNodeId r1 = find_rep(pm.lhs);
    const EqNodeId r2 = find_rep(pm.rhs);
    if (r1 == r2) return;

    const bool v1 = nodes_[r1].is_value;
    const bool v2 = nodes_[r2].is_value;
    if (v1 && v2) {
        // Two distinct value nodes forced equal -> conflict!
        in_conflict_ = true;
        conflict_lhs_ = pm.lhs;
        conflict_rhs_ = pm.rhs;
        conflict_kind_ = pm.kind;
        conflict_aux_term_ = pm.aux_term;
        return;
    }

    // Choose root: value node ALWAYS wins; otherwise union by size.
    EqNodeId r_root = r1;
    EqNodeId r_child = r2;
    if (v2) {
        r_root = r2;
        r_child = r1;
    } else if (!v1 && class_size_[r1] < class_size_[r2]) {
        r_root = r2;
        r_child = r1;
    }

    const bool child_gains_value = nodes_[r_root].is_value;
    if (child_gains_value) {
        // Collect newly-valued terms in r_child's class BEFORE splicing lists.
        notify_class_got_value(r_child, r_root);
    }

    // Add undirected proof edge between pm.lhs and pm.rhs.
    const uint32_t eid = next_edge_id_++;
    adj_[pm.lhs].push_back(ProofEdge{pm.rhs, pm.kind, pm.aux_term, eid});
    adj_[pm.rhs].push_back(ProofEdge{pm.lhs, pm.kind, pm.aux_term, eid});

    // Record undo info BEFORE mutating parent_ / class_size_ / next_.
    const uint32_t old_root_size = class_size_[r_root];
    merge_undo_.push_back(MergeUndo{r_child, r_root, old_root_size, pm.lhs, pm.rhs});

    // Update union-find root and re-hash ONLY r_child's class BEFORE splicing next_!
    // (Wait: parent_[r_child] = r_root is set FIRST so compute_sig sees the new rep,
    // while next_ is still un-spliced so rehash_apps_in_class walks ONLY r_child's class!)
    parent_[r_child] = r_root;
    class_size_[r_root] += class_size_[r_child];

    rehash_apps_in_class(r_child, /*emit_congruences=*/true);
    check_eq_atoms_in_class(r_child);

    // Splice circular lists: O(1) swap of next_[r_root] and next_[r_child].
    std::swap(next_[r_root], next_[r_child]);
}

void EqGraph::drain_merge_queue() {
    while (merge_head_ < merge_queue_.size() && !in_conflict_) {
        PendingMerge pm = merge_queue_[merge_head_++];
        merge_once(pm);
    }
    merge_queue_.clear();
    merge_head_ = 0;
}

void EqGraph::process_rechecks() {
    if (!pending_recheck_terms_.empty()) {
        std::vector<EqNodeId> todo;
        todo.swap(pending_recheck_terms_);
        for (EqNodeId id : todo) {
            if (in_conflict_) break;
            const TermId t = nodes_[id].term;
            if (t == kTrueTerm || t == kFalseTerm) continue;
            if (terms_.is_bool(t) && is_neg_term(t)) {
                const VariableId v = var_db_.find_var(unsigned_term(t));
                if (v != kNullVar && trail_.has_value(v) && trail_.get_index(v) < trail_i_) {
                    const bool bval = !trail_.get_bool_value(v);
                    enqueue_merge(id, bval ? true_val_node_ : false_val_node_, EdgeKind::TRAIL_VALUE);
                }
            } else {
                const VariableId v = var_db_.find_var(unsigned_term(t));
                if (v != kNullVar && trail_.has_value(v) && trail_.get_index(v) < trail_i_) {
                    const McsatValue& tv = trail_.get_value(v);
                    EqNodeId vnode = get_or_create_value_node(nodes_[id].sort_group, tv);
                    enqueue_merge(id, vnode, EdgeKind::TRAIL_VALUE);
                }
            }
        }
        drain_merge_queue();
        if (in_conflict_) return;
    }
    if (!pending_recheck_apps_.empty()) {
        std::vector<uint32_t> todo;
        todo.swap(pending_recheck_apps_);
        for (uint32_t app_idx : todo) {
            if (in_conflict_) break;
            auto it = sig_table_.find(apps_[app_idx].indexed_sig);
            if (it != sig_table_.end() && it->second.size() > 1) {
                const EqNodeId u = apps_[app_idx].app_node;
                const EqNodeId v = apps_[it->second[0]].app_node;
                if (u != v && find_rep(u) != find_rep(v)) {
                    enqueue_merge(u, v, EdgeKind::CONGRUENCE);
                } else if (it->second.size() > 1) {
                    const EqNodeId v2 = apps_[it->second[1]].app_node;
                    if (u != v2 && find_rep(u) != find_rep(v2)) {
                        enqueue_merge(u, v2, EdgeKind::CONGRUENCE);
                    }
                }
            }
        }
    }
    if (!pending_recheck_eqs_.empty()) {
        std::vector<uint32_t> todo;
        todo.swap(pending_recheck_eqs_);
        for (uint32_t eq_idx : todo) {
            if (in_conflict_) break;
            check_single_eq_atom(eq_idx);
            const EqAtomInfo& eq = eq_atoms_[eq_idx];
            const VariableId av = var_db_.find_var(eq.atom_term);
            if (av != kNullVar && trail_.has_value(av) && trail_.get_index(av) < trail_i_) {
                if (trail_.get_bool_value(av) && find_rep(eq.lhs) != find_rep(eq.rhs)) {
                    enqueue_merge(eq.lhs, eq.rhs, EdgeKind::TRUE_EQUALITY, eq.atom_term);
                }
            }
        }
    }
}

void EqGraph::propagate_trail() {
    if (in_conflict_) return;

    process_rechecks();
    drain_merge_queue();
    if (in_conflict_) return;

    const uint32_t tsize = trail_.size();
    while (trail_i_ < tsize && !in_conflict_) {
        const VariableId v = trail_.at(trail_i_++);
        const TermId pos_t = var_db_.get_term(v);
        const McsatValue& val = trail_.get_value(v);

        // 1. Bind term node to its trail value node if present in EqGraph.
        if (auto it = term_to_node_.find(pos_t); it != term_to_node_.end()) {
            const EqNodeId tnode = it->second;
            const EqNodeId vnode = get_or_create_value_node(nodes_[tnode].sort_group, val);
            enqueue_merge(tnode, vnode, EdgeKind::TRAIL_VALUE);
        }

        // 2. If a negated Bool term node exists for `pos_t`, bind it to `!val`.
        if (val.is_bool()) {
            if (auto nit = pos_to_neg_bool_node_.find(pos_t); nit != pos_to_neg_bool_node_.end()) {
                const EqNodeId neg_node = nit->second;
                const EqNodeId neg_vnode = val.bool_value() ? false_val_node_ : true_val_node_;
                enqueue_merge(neg_node, neg_vnode, EdgeKind::TRAIL_VALUE);
            }
        }

        // 3. If `pos_t` is a watched equality atom assigned TRUE, merge its endpoints.
        if (val.is_bool() && val.bool_value()) {
            if (auto eit = atom_term_to_eq_.find(pos_t); eit != atom_term_to_eq_.end()) {
                const EqAtomInfo& eq = eq_atoms_[eit->second];
                enqueue_merge(eq.lhs, eq.rhs, EdgeKind::TRUE_EQUALITY, eq.atom_term);
            }
        }

        drain_merge_queue();
    }
}

void EqGraph::drain_propagated_terms(std::vector<PropagatedEntry>& out) {
    while (propagated_head_ < propagated_.size()) {
        out.push_back(std::move(propagated_[propagated_head_++]));
    }
    propagated_.clear();
    propagated_head_ = 0;
}

void EqGraph::find_forest_path(EqNodeId src, EqNodeId dst,
                               std::vector<EqNodeId>& out_nodes,
                               std::vector<ProofEdge>& out_edges) const {
    out_nodes.clear();
    out_edges.clear();
    if (src == dst) {
        out_nodes.push_back(src);
        return;
    }

    const size_t n = nodes_.size();
    if (bfs_stamp_.size() < n) {
        bfs_stamp_.resize(n, 0);
        bfs_parent_node_.resize(n, kNullEqNode);
        bfs_parent_edge_.resize(n);
    }
    ++cur_bfs_stamp_;

    std::vector<EqNodeId> q;
    q.push_back(src);
    bfs_stamp_[src] = cur_bfs_stamp_;
    bfs_parent_node_[src] = kNullEqNode;

    bool found = false;
    for (size_t head = 0; head < q.size() && !found; ++head) {
        const EqNodeId u = q[head];
        for (const ProofEdge& e : adj_[u]) {
            if (bfs_stamp_[e.to] == cur_bfs_stamp_) continue;
            bfs_stamp_[e.to] = cur_bfs_stamp_;
            bfs_parent_node_[e.to] = u;
            bfs_parent_edge_[e.to] = e;
            if (e.to == dst) {
                found = true;
                break;
            }
            q.push_back(e.to);
        }
    }
    assert(found);

    // Reconstruct path src -> ... -> dst.
    for (EqNodeId cur = dst; cur != src; cur = bfs_parent_node_[cur]) {
        out_nodes.push_back(cur);
        out_edges.push_back(bfs_parent_edge_[cur]);
    }
    out_nodes.push_back(src);
    std::reverse(out_nodes.begin(), out_nodes.end());
    std::reverse(out_edges.begin(), out_edges.end());
}

void EqGraph::emit_literal(TermId lit, std::vector<TermId>& out_reasons) const {
    if (lit == kNullTerm || lit == kTrueTerm) return;
    out_reasons.push_back(lit);
}

void EqGraph::explain_single_edge(EqNodeId u, EqNodeId v, EdgeKind kind, TermId aux_term,
                                  std::vector<TermId>& out_reasons) {
    switch (kind) {
        case EdgeKind::TRUE_EQUALITY:
            emit_literal(aux_term, out_reasons);
            break;
        case EdgeKind::CONGRUENCE: {
            const AppInfo& au = apps_[node_to_app_.at(u)];
            const AppInfo& av = apps_[node_to_app_.at(v)];
            assert(au.func_tag == av.func_tag);
            assert(au.arg_nodes.size() == av.arg_nodes.size());
            for (size_t i = 0; i < au.arg_nodes.size(); ++i) {
                explain_nodes(au.arg_nodes[i], av.arg_nodes[i], out_reasons);
            }
            break;
        }
        case EdgeKind::EQ_REFLEXIVITY: {
            const EqAtomInfo& eq = eq_atoms_[atom_term_to_eq_.at(aux_term)];
            explain_nodes(eq.lhs, eq.rhs, out_reasons);
            break;
        }
        case EdgeKind::EQ_EVALUATION: {
            const EqAtomInfo& eq = eq_atoms_[atom_term_to_eq_.at(aux_term)];
            const TermId t1 = explain_to_root_value(eq.lhs, out_reasons);
            const TermId t2 = explain_to_root_value(eq.rhs, out_reasons);
            emit_literal(negate_term(terms_.mk_any_eq(t1, t2)), out_reasons);
            break;
        }
        case EdgeKind::TRAIL_VALUE:
            // Value-node crossings are handled directly in explain_nodes / explain_to_root_value.
            assert(false);
            break;
    }
}

void EqGraph::explain_nodes(EqNodeId src, EqNodeId dst, std::vector<TermId>& out_reasons) {
    assert(!nodes_[src].is_value && !nodes_[dst].is_value);
    if (src == dst) return;

    std::vector<EqNodeId> path_nodes;
    std::vector<ProofEdge> path_edges;
    find_forest_path(src, dst, path_nodes, path_edges);

    const size_t m = path_edges.size();
    size_t i = 0;
    while (i < m) {
        const EqNodeId u = path_nodes[i];
        const EqNodeId w = path_nodes[i + 1];
        if (nodes_[w].is_value) {
            // Crossing a VALUE node: u --(TRAIL_VALUE)--> w --(TRAIL_VALUE)--> next_term
            assert(i + 1 < m);
            assert(path_edges[i].kind == EdgeKind::TRAIL_VALUE);
            assert(path_edges[i + 1].kind == EdgeKind::TRAIL_VALUE);
            const EqNodeId next_term = path_nodes[i + 2];
            assert(!nodes_[next_term].is_value);
            emit_literal(terms_.mk_any_eq(nodes_[u].term, nodes_[next_term].term), out_reasons);
            i += 2;
        } else {
            explain_single_edge(u, w, path_edges[i].kind, path_edges[i].aux_term, out_reasons);
            i += 1;
        }
    }
}

TermId EqGraph::explain_to_root_value(EqNodeId src, std::vector<TermId>& out_reasons) {
    assert(!nodes_[src].is_value);
    const EqNodeId root = find_rep(src);
    assert(nodes_[root].is_value);

    std::vector<EqNodeId> path_nodes;
    std::vector<ProofEdge> path_edges;
    find_forest_path(src, root, path_nodes, path_edges);
    assert(path_nodes.size() >= 2);
    assert(path_edges.back().kind == EdgeKind::TRAIL_VALUE);

    const EqNodeId last_term = path_nodes[path_nodes.size() - 2];
    assert(!nodes_[last_term].is_value);

    // Explain path src -> ... -> last_term (not including the final TRAIL_VALUE edge to root).
    const size_t m = path_edges.size() - 1;
    size_t i = 0;
    while (i < m) {
        const EqNodeId u = path_nodes[i];
        const EqNodeId w = path_nodes[i + 1];
        if (nodes_[w].is_value) {
            assert(i + 1 < m);
            const EqNodeId next_term = path_nodes[i + 2];
            emit_literal(terms_.mk_any_eq(nodes_[u].term, nodes_[next_term].term), out_reasons);
            i += 2;
        } else {
            explain_single_edge(u, w, path_edges[i].kind, path_edges[i].aux_term, out_reasons);
            i += 1;
        }
    }

    return nodes_[last_term].term;
}

TermId EqGraph::explain_term_propagation(EqNodeId node, std::vector<TermId>& out_reasons) {
    return explain_to_root_value(node, out_reasons);
}

void EqGraph::get_conflict(std::vector<TermId>& out_conflict) {
    assert(in_conflict_);
    if (conflict_kind_ == EdgeKind::TRAIL_VALUE) {
        // One side is a term node, the other is a value node.
        const EqNodeId term_node = nodes_[conflict_lhs_].is_value ? conflict_rhs_ : conflict_lhs_;
        assert(!nodes_[term_node].is_value);
        const TermId t1 = explain_to_root_value(term_node, out_conflict);
        const TermId t2 = nodes_[term_node].term;
        emit_literal(negate_term(terms_.mk_any_eq(t1, t2)), out_conflict);
    } else {
        assert(!nodes_[conflict_lhs_].is_value && !nodes_[conflict_rhs_].is_value);
        const TermId t1 = explain_to_root_value(conflict_lhs_, out_conflict);
        const TermId t2 = explain_to_root_value(conflict_rhs_, out_conflict);
        explain_single_edge(conflict_lhs_, conflict_rhs_, conflict_kind_, conflict_aux_term_, out_conflict);
        emit_literal(negate_term(terms_.mk_any_eq(t1, t2)), out_conflict);
    }
}

void EqGraph::explain_eq_terms(TermId t1, TermId t2, std::vector<TermId>& out_reasons) {
    const EqNodeId n1 = find_term_node(t1);
    const EqNodeId n2 = find_term_node(t2);
    assert(n1 != kNullEqNode && n2 != kNullEqNode);
    assert(find_rep(n1) == find_rep(n2));
    explain_nodes(n1, n2, out_reasons);
}

void EqGraph::explain_diseq_terms(TermId t1, TermId t2, std::vector<TermId>& out_reasons) {
    const EqNodeId n1 = find_term_node(t1);
    const EqNodeId n2 = find_term_node(t2);
    assert(n1 != kNullEqNode && n2 != kNullEqNode);
    const EqNodeId r1 = find_rep(n1);
    const EqNodeId r2 = find_rep(n2);
    assert(r1 != r2 && nodes_[r1].is_value && nodes_[r2].is_value);
    (void)r1;
    (void)r2;
    const TermId lt1 = explain_to_root_value(n1, out_reasons);
    const TermId lt2 = explain_to_root_value(n2, out_reasons);
    emit_literal(negate_term(terms_.mk_any_eq(lt1, lt2)), out_reasons);
}

void EqGraph::get_forbidden_abstract_ids(TermId t, std::unordered_set<int64_t>& out_forbidden) const {
    const EqNodeId n = find_term_node(t);
    if (n == kNullEqNode) return;
    const EqNodeId my_rep = find_rep(n);
    const EqNodeId false_rep = find_rep(false_term_node_);

    EqNodeId cur = n;
    do {
        for (uint32_t eq_idx : eq_use_list_[cur]) {
            const EqAtomInfo& eq = eq_atoms_[eq_idx];
            if (find_rep(eq.atom_node) != false_rep) continue;
            const EqNodeId ra = find_rep(eq.lhs);
            const EqNodeId rb = find_rep(eq.rhs);
            EqNodeId other_rep = kNullEqNode;
            if (ra == my_rep) other_rep = rb;
            else if (rb == my_rep) other_rep = ra;
            else continue;
            if (nodes_[other_rep].is_value && nodes_[other_rep].value.is_abstract()) {
                out_forbidden.insert(nodes_[other_rep].value.abstract_value());
            }
        }
        cur = next_[cur];
    } while (cur != n);
}

void EqGraph::push() {
    scopes_.push_back(ScopeFrame{merge_undo_.size(), trail_i_, next_edge_id_});
    ++current_scope_;
}

void EqGraph::pop() {
    assert(!scopes_.empty());
    const ScopeFrame sf = scopes_.back();
    scopes_.pop_back();
    --current_scope_;

    // Clear conflict, merge queue, and unconsumed propagations.
    in_conflict_ = false;
    conflict_lhs_ = kNullEqNode;
    conflict_rhs_ = kNullEqNode;
    merge_queue_.clear();
    merge_head_ = 0;
    propagated_.clear();
    propagated_head_ = 0;

    // Undo merges in strict LIFO order.
    while (merge_undo_.size() > sf.merge_undo_size) {
        const MergeUndo u = merge_undo_.back();
        merge_undo_.pop_back();

        // 1. Unsplice circular class list (exact inverse of std::swap(next_[r_root], next_[r_child])).
        std::swap(next_[u.r_root], next_[u.r_child]);

        // 2. Restore union-find parent & size of r_child / r_root.
        parent_[u.r_child] = u.r_child;
        class_size_[u.r_root] = u.old_root_size;

        // 3. Remove proof edge from adjacency lists (LIFO guarantees it is at the back!).
        assert(!adj_[u.edge_u].empty() && adj_[u.edge_u].back().to == u.edge_v);
        assert(!adj_[u.edge_v].empty() && adj_[u.edge_v].back().to == u.edge_u);
        adj_[u.edge_u].pop_back();
        adj_[u.edge_v].pop_back();

        // 4. Re-hash ONLY r_child's class apps back to their restored representatives.
        rehash_apps_in_class(u.r_child, /*emit_congruences=*/false);
    }

    trail_i_ = sf.trail_i;
    next_edge_id_ = sf.next_edge_id;

    // Schedule recheck for any persistent terms / apps / eq_atoms added at a popped scope.
    for (size_t i = 0; i < recent_terms_.size();) {
        if (recent_terms_[i].second > current_scope_) {
            recent_terms_[i].second = current_scope_;
            pending_recheck_terms_.push_back(recent_terms_[i].first);
        }
        if (recent_terms_[i].second == 0) {
            recent_terms_[i] = recent_terms_.back();
            recent_terms_.pop_back();
        } else {
            ++i;
        }
    }
    for (size_t i = 0; i < recent_apps_.size();) {
        const uint32_t app_idx = recent_apps_[i];
        if (apps_[app_idx].added_scope > current_scope_) {
            apps_[app_idx].added_scope = current_scope_;
            pending_recheck_apps_.push_back(app_idx);
        }
        if (apps_[app_idx].added_scope == 0) {
            recent_apps_[i] = recent_apps_.back();
            recent_apps_.pop_back();
        } else {
            ++i;
        }
    }
    for (size_t i = 0; i < recent_eqs_.size();) {
        const uint32_t eq_idx = recent_eqs_[i];
        if (eq_atoms_[eq_idx].added_scope > current_scope_) {
            eq_atoms_[eq_idx].added_scope = current_scope_;
            pending_recheck_eqs_.push_back(eq_idx);
        }
        if (eq_atoms_[eq_idx].added_scope == 0) {
            recent_eqs_[i] = recent_eqs_.back();
            recent_eqs_.pop_back();
        } else {
            ++i;
        }
    }
}

} // namespace helix::mcsat
