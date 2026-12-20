#pragma once

#include "theory/cclosure/cclosure.hpp"

#include <vector>

namespace smtinterpol {

// Weak-equivalence path builder modeled after SMTInterpol's WeakCongruencePath.java
// (Christ-Hoenicke-Nutz / Hoenicke-Schindler, IJCAR 2015/2018).
//
// Operates directly on CClosure equivalence classes and store edges (store(a, i, v) <-> a):
//   - Primary paths ignore all store indices (used for constStoreEq and weakeqExt).
//   - Weak-i paths traverse only store edges whose index representative != i_rep
//     (used for readOverWeakEQ, readConstWeakEQ, and weakeqExt index justifications).
// Produces exact negated conflict/lemma reason literals AND CCAnnotation::WeakPathSegment
// records for proof-level ArrayInterpolator.
class WeakCongruencePath {
public:
    struct PathResult {
        bool found = false;
        CCAnnotation::WeakPathSegment segment;
        std::vector<Literal> true_reasons;   // CC equality literals along the path (to be negated in lemma)
        std::vector<std::pair<CCTerm*, CCTerm*>> index_diseqs; // (idx, store_idx) pairs requiring idx != store_idx
        std::vector<CCTerm*> store_indices;  // distinct store index terms encountered along the path
    };

    WeakCongruencePath(CClosure& cc, const std::vector<CCAppTerm*>& stores);

    // Find a shortest primary path (CC equalities + store edges) between `start` and `dest`.
    PathResult find_primary_path(CCTerm* start, CCTerm* dest) const;

    // Find a shortest weak-i path between `start` and `dest` avoiding store edges whose index
    // representative equals `idx->rep()` (or is unconditionally equal to `idx`).
    // Only traverses edges where `idx` and `store_idx` are NOT in the same CC class.
    PathResult find_weak_path(CCTerm* start, CCTerm* dest, CCTerm* idx) const;

    // Check if `a` and `b` are in the same primary store component.
    bool same_primary_component(CCTerm* a, CCTerm* b) const;

private:
    struct AdjEdge {
        CCTerm* from_member;   // member inside `u`'s CC class
        CCTerm* to_member;     // member inside `v`'s CC class
        CCTerm* to_rep;
        CCTerm* store_idx;     // nullptr for pure CC step (none stored directly)
    };
    struct Parent {
        CCTerm* prev_rep = nullptr;
        AdjEdge edge{};
    };

    PathResult bfs_path(CCTerm* start, CCTerm* dest, CCTerm* avoid_idx) const;

    CClosure& cc_;
    std::vector<std::vector<AdjEdge>> adj_;
    mutable std::vector<uint32_t> uf_;
    mutable std::vector<uint32_t> bfs_stamp_;
    mutable std::vector<Parent> bfs_prev_;
    mutable std::vector<CCTerm*> bfs_q_;
    mutable std::vector<uint32_t> idx_stamp_;
    mutable uint32_t cur_stamp_ = 0;
    mutable uint32_t cur_idx_stamp_ = 0;
    uint32_t uf_find(uint32_t x) const;
};

} // namespace smtinterpol
