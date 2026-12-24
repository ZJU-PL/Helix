#pragma once

#include "logic/rational.hpp"

#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace helix {

// Incremental offset-equality table for Simplex -> Egraph equality propagation.
//
// Tracks equivalence classes of arithmetic variables modulo constant offsets:
//   x = root(x) + offset(x)
// where vertex 0 is reserved for the constant `0` (so `x = k` is `x = 0 + k`).
//
// Also tracks normalized linear polynomials (representing shared Egraph terms):
// whenever two distinct tracked terms normalize to the same polynomial modulo the
// active offset classes, emits `(t1_id, t2_id)` along with exact proof-tree edges
// explaining every offset equality used.
class OffsetEqualityTable {
public:
    static constexpr uint32_t kZeroVar = 0;

    struct OffsetEdge {
        uint32_t lhs_id = 0;    // external var_id (or 0 for constant)
        uint32_t rhs_id = 0;    // external var_id (or 0 for constant)
        Rational k;             // lhs - rhs = k
        uint32_t reason_tag = 0;// opaque caller tag (e.g. bound_undo idx or lit index)
    };

    struct ImpliedEq {
        uint32_t term1_tag = 0;
        uint32_t term2_tag = 0;
        std::vector<uint32_t> edge_indices; // indices into asserted edges_
    };

    OffsetEqualityTable();

    // Register a shared Egraph term mapped to polynomial `sum c_i * var_i + const_off`.
    // Returns false if already registered.
    void register_poly(uint32_t term_tag,
                       const std::vector<std::pair<uint32_t, Rational>>& terms,
                       const Rational& const_off);

    // Assert `lhs - rhs = k` (use kZeroVar for 0) with opaque reason_tag.
    // Returns true if the merge joined two distinct offset classes.
    bool assert_offset_eq(uint32_t lhs_id, uint32_t rhs_id, const Rational& k,
                          uint32_t reason_tag, std::vector<ImpliedEq>& out_eqs);

    // Collect edge indices proving `x` and `y` belong to the same offset class.
    bool explain_same_class(uint32_t x_id, uint32_t y_id,
                            std::vector<uint32_t>& out_edge_indices) const;

    const OffsetEdge& edge(uint32_t idx) const noexcept { return edges_[idx]; }

    // Undo / backtracking support (strict LIFO matching DPLL trail)
    size_t mark() const noexcept { return merge_undo_.size(); }
    void backtrack_to(size_t m);
    void clear();

    // Push/pop scoping for registered polynomials
    void push();
    void pop();

private:
    struct VarState {
        uint32_t root = 0;
        Rational offset = Rational::zero(); // var = root + offset
        uint32_t parent_edge = UINT32_MAX;  // edge index to proof-tree parent
        uint32_t parent = UINT32_MAX;       // proof-tree parent internal index
        std::vector<uint32_t> members;      // valid on root
        std::vector<uint32_t> dep_polys;    // poly indices referencing this var
    };

    struct Poly {
        uint32_t term_tag = 0;
        std::vector<std::pair<uint32_t, Rational>> def; // sorted (ext_var_id, coeff)
        Rational const_off = Rational::zero();
    };

    struct NormKey {
        std::vector<std::pair<uint32_t, Rational>> terms;
        Rational const_off;
        bool operator==(const NormKey& o) const noexcept {
            return const_off == o.const_off && terms == o.terms;
        }
    };
    struct NormKeyHash {
        size_t operator()(const NormKey& k) const noexcept {
            size_t h = k.const_off.hash_code();
            for (const auto& [v, c] : k.terms) {
                const size_t term_h =
                    (static_cast<size_t>(v) * 0x9e3779b97f4a7c15ULL) ^ c.hash_code();
                h ^= term_h + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
            return h;
        }
    };

    struct SavedLink {
        uint32_t node;
        uint32_t parent;
        uint32_t parent_edge;
    };

    struct MergeUndo {
        uint32_t old_root;
        uint32_t new_root;
        size_t old_members_size;
        size_t edges_size;
        std::vector<SavedLink> saved_tree;
    };

    uint32_t ensure_var(uint32_t ext_id);
    void reroot(uint32_t x, std::vector<SavedLink>& saved);
    NormKey normalize_poly(const Poly& p) const;
    void reindex_poly(uint32_t pidx, std::vector<ImpliedEq>& out_eqs);
    void collect_poly_eq_edges(uint32_t p1, uint32_t p2, std::vector<uint32_t>& out) const;

    std::unordered_map<uint32_t, uint32_t> ext_to_int_;
    std::vector<uint32_t> int_to_ext_;
    std::vector<VarState> vars_;
    std::vector<Poly> polys_;
    std::vector<OffsetEdge> edges_;
    std::vector<MergeUndo> merge_undo_;
    std::unordered_map<NormKey, uint32_t, NormKeyHash> norm_table_;
    std::vector<NormKey> poly_keys_;
    std::vector<uint8_t> poly_in_table_;

    std::vector<size_t> poly_marks_;
};

} // namespace helix
