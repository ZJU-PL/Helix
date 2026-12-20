#include "theory/cclosure/weak_congruence_path.hpp"

#include <algorithm>

namespace smtinterpol {

WeakCongruencePath::WeakCongruencePath(CClosure& cc, const std::vector<CCAppTerm*>& stores)
    : cc_(cc) {
    size_t n = cc_.all_terms().size();
    adj_.resize(n);
    uf_.resize(n);
    for (uint32_t i = 0; i < n; ++i) uf_[i] = i;
    bfs_stamp_.assign(n, 0);
    bfs_prev_.resize(n);
    idx_stamp_.assign(n, 0);
    for (CCAppTerm* sto : stores) {
        if (!sto || sto->num_args() != 3) continue;
        CCTerm* base = sto->arg(0);
        CCTerm* idx = sto->arg(1);
        CCTerm* rs = sto->rep();
        CCTerm* rb = base->rep();
        if (rs == rb) continue;
        uint32_t max_id = std::max({rs->id(), rb->id(), idx ? idx->id() : 0u});
        if (max_id >= adj_.size()) {
            size_t old_n = adj_.size();
            size_t new_n = static_cast<size_t>(max_id) + 1;
            adj_.resize(new_n);
            uf_.resize(new_n);
            for (size_t i = old_n; i < new_n; ++i) uf_[i] = static_cast<uint32_t>(i);
            bfs_stamp_.resize(new_n, 0);
            bfs_prev_.resize(new_n);
            idx_stamp_.resize(new_n, 0);
        }
        adj_[rs->id()].push_back({sto, base, rb, idx});
        adj_[rb->id()].push_back({base, sto, rs, idx});
        uint32_t fs = uf_find(rs->id());
        uint32_t fb = uf_find(rb->id());
        if (fs != fb) uf_[fs] = fb;
    }
}

uint32_t WeakCongruencePath::uf_find(uint32_t x) const {
    if (x >= uf_.size()) return x;
    uint32_t r = x;
    while (uf_[r] != r) r = uf_[r];
    while (x != r) {
        uint32_t p = uf_[x];
        uf_[x] = r;
        x = p;
    }
    return r;
}

bool WeakCongruencePath::same_primary_component(CCTerm* a, CCTerm* b) const {
    if (!a || !b) return false;
    CCTerm* ra = a->rep();
    CCTerm* rb = b->rep();
    if (ra == rb) return true;
    return uf_find(ra->id()) == uf_find(rb->id());
}

WeakCongruencePath::PathResult WeakCongruencePath::bfs_path(CCTerm* start, CCTerm* dest,
                                                            CCTerm* avoid_idx) const {
    PathResult res;
    if (!start || !dest) return res;
    if (!start->sort()->equals_sort(dest->sort())) return res;
    CCTerm* rs = start->rep();
    CCTerm* rd = dest->rep();
    res.segment.weak_idx = avoid_idx ? avoid_idx->flat_term() : nullptr;

    if (rs == rd) {
        res.found = true;
        res.segment.terms.push_back(start->flat_term());
        if (start != dest) {
            cc_.explain_eq(start, dest, res.true_reasons);
            res.segment.terms.push_back(dest->flat_term());
            res.segment.store_idxs.push_back(nullptr);
        }
        return res;
    }

    if (!same_primary_component(rs, rd)) return res;
    if (rs->id() >= adj_.size() || rd->id() >= adj_.size()) return res;

    CCTerm* avoid_rep = avoid_idx ? avoid_idx->rep() : nullptr;
    if (++cur_stamp_ == 0) {
        std::fill(bfs_stamp_.begin(), bfs_stamp_.end(), 0);
        cur_stamp_ = 1;
    }
    const uint32_t stamp = cur_stamp_;
    bfs_q_.clear();
    bfs_q_.push_back(rs);
    bfs_stamp_[rs->id()] = stamp;
    bfs_prev_[rs->id()] = Parent{};

    bool reached = false;
    for (size_t qi = 0; qi < bfs_q_.size() && !reached; ++qi) {
        CCTerm* u = bfs_q_[qi];
        for (const AdjEdge& e : adj_[u->id()]) {
            if (avoid_rep && e.store_idx && e.store_idx->rep() == avoid_rep) continue;
            uint32_t vid = e.to_rep->id();
            if (bfs_stamp_[vid] == stamp) continue;
            bfs_stamp_[vid] = stamp;
            bfs_prev_[vid] = Parent{u, e};
            if (e.to_rep == rd) {
                reached = true;
                break;
            }
            bfs_q_.push_back(e.to_rep);
        }
    }
    if (!reached) return res;

    // Reconstruct edges in forward order start -> dest
    std::vector<AdjEdge> edges;
    for (CCTerm* cur = rd; cur != rs; cur = bfs_prev_[cur->id()].prev_rep) {
        edges.push_back(bfs_prev_[cur->id()].edge);
    }
    std::reverse(edges.begin(), edges.end());

    if (++cur_idx_stamp_ == 0) {
        std::fill(idx_stamp_.begin(), idx_stamp_.end(), 0);
        cur_idx_stamp_ = 1;
    }
    const uint32_t idx_stamp = cur_idx_stamp_;
    CCTerm* cur_member = start;
    res.segment.terms.push_back(start->flat_term());
    for (const AdjEdge& e : edges) {
        if (cur_member != e.from_member) {
            cc_.explain_eq(cur_member, e.from_member, res.true_reasons);
            res.segment.terms.push_back(e.from_member->flat_term());
            res.segment.store_idxs.push_back(nullptr);
        }
        res.segment.terms.push_back(e.to_member->flat_term());
        res.segment.store_idxs.push_back(e.store_idx ? e.store_idx->flat_term() : nullptr);
        if (e.store_idx) {
            uint32_t iid = e.store_idx->id();
            if (iid >= idx_stamp_.size()) idx_stamp_.resize(static_cast<size_t>(iid) + 1, 0);
            if (idx_stamp_[iid] != idx_stamp) {
                idx_stamp_[iid] = idx_stamp;
                res.store_indices.push_back(e.store_idx);
                if (avoid_idx) {
                    res.index_diseqs.emplace_back(avoid_idx, e.store_idx);
                }
            }
        }
        cur_member = e.to_member;
    }
    if (cur_member != dest) {
        cc_.explain_eq(cur_member, dest, res.true_reasons);
        res.segment.terms.push_back(dest->flat_term());
        res.segment.store_idxs.push_back(nullptr);
    }
    res.found = true;
    return res;
}

WeakCongruencePath::PathResult WeakCongruencePath::find_primary_path(CCTerm* start, CCTerm* dest) const {
    return bfs_path(start, dest, nullptr);
}

WeakCongruencePath::PathResult WeakCongruencePath::find_weak_path(CCTerm* start, CCTerm* dest,
                                                                  CCTerm* idx) const {
    return bfs_path(start, dest, idx);
}

} // namespace smtinterpol
