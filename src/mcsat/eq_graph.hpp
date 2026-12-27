#pragma once

#include "mcsat/mcsat_term_table.hpp"
#include "mcsat/mcsat_types.hpp"
#include "mcsat/trail.hpp"
#include "mcsat/variable_db.hpp"

#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix::mcsat {

using EqNodeId = uint32_t;
inline constexpr EqNodeId kNullEqNode = 0xFFFFFFFFu;

// Scoped proof-producing congruence closure & equality graph for MCSAT.
//
// Maintains:
//   - Persistent term nodes (TermId -> EqNodeId) and type-safe value nodes
//     keyed by (value_sort_group, McsatValue)
//   - Non-path-compressed union-find with circular class lists (value nodes always root)
//   - Exact scoped congruence signature table for UF_APP and SELECT
//   - Equality watches for TERM_EQ, BOOL_EQ, and 2-var linear POLY_EQ0 (a - b = 0)
//   - Acyclic proof forest supporting exact MCSAT conflict & propagation explanation
//   - Forbidden abstract-value queries for UfPlugin decisions
class EqGraph {
public:
    EqGraph(McsatTermTable& terms, const VariableDB& var_db, const Trail& trail);

    // Register terms & structural definitions (idempotent, persistent across push/pop).
    EqNodeId add_term(TermId t);
    void add_uf_app(TermId pos_app);
    void add_select(TermId pos_select);
    void add_eq_atom(TermId pos_eq_atom, TermId lhs, TermId rhs);

    // Process new trail assignments and run congruence closure to fixpoint (or conflict).
    void propagate_trail();

    // Conflict state
    bool in_conflict() const noexcept { return in_conflict_; }
    void get_conflict(std::vector<TermId>& out_conflict);

    // Terms that acquired a value via EqGraph (not yet emitted to TrailToken).
    struct PropagatedEntry {
        EqNodeId node = kNullEqNode;
        TermId term = kNullTerm;
        McsatValue value;
    };
    bool has_propagated_terms() const noexcept { return propagated_head_ < propagated_.size(); }
    void drain_propagated_terms(std::vector<PropagatedEntry>& out);

    // Explains why `node` has its root value: populates `out_reasons` (all TRUE on trail)
    // and returns `subst` (the trail-valued term at the value root, or kTrueTerm/kFalseTerm)
    // such that `(and out_reasons) => (term(node) = subst)`.
    TermId explain_term_propagation(EqNodeId node, std::vector<TermId>& out_reasons);

    // Query current equivalence / value status.
    bool has_term(TermId t) const noexcept { return term_to_node_.count(t) > 0; }
    EqNodeId find_term_node(TermId t) const noexcept;
    EqNodeId find_rep(EqNodeId n) const noexcept;
    bool are_equal(TermId a, TermId b) const noexcept;
    bool has_value(TermId t) const noexcept;
    const McsatValue& get_value(TermId t) const noexcept;
    bool is_value_node(EqNodeId n) const noexcept { return nodes_[n].is_value; }
    TermId term_of(EqNodeId n) const noexcept { return nodes_[n].term; }
    const McsatValue& value_of(EqNodeId n) const noexcept { return nodes_[n].value; }

    // Explains `t1 == t2` (requires `are_equal(t1, t2)`) into `out_reasons`.
    void explain_eq_terms(TermId t1, TermId t2, std::vector<TermId>& out_reasons);
    // Explains `t1 != t2` (requires both have distinct values in EqGraph) into `out_reasons`.
    void explain_diseq_terms(TermId t1, TermId t2, std::vector<TermId>& out_reasons);

    // Collects abstract value IDs forbidden for `t` by currently-false equality atoms.
    void get_forbidden_abstract_ids(TermId t, std::unordered_set<int64_t>& out_forbidden) const;

    // Scoped backtracking
    void push();
    void pop();
    void clear();

    // Visits every non-value TermId registered in EqGraph (for GC marking).
    template <typename Fn>
    void for_each_registered_term(Fn&& fn) const {
        for (const auto& [t, _] : term_to_node_) fn(t);
        for (const auto& [t, _] : atom_term_to_eq_) fn(t);
    }

private:
    enum class EdgeKind : uint8_t {
        TRAIL_VALUE = 0,
        TRUE_EQUALITY = 1,
        CONGRUENCE = 2,
        EQ_REFLEXIVITY = 3,
        EQ_EVALUATION = 4,
    };

    struct Node {
        bool is_value = false;
        TermId term = kNullTerm;
        McsatSortId sort_group = kNullSort;
        McsatValue value;
    };

    struct ProofEdge {
        EqNodeId to = kNullEqNode;
        EdgeKind kind = EdgeKind::TRAIL_VALUE;
        TermId aux_term = kNullTerm; // eq_atom for TRUE_EQUALITY / EQ_REFLEXIVITY / EQ_EVALUATION
        uint32_t edge_id = 0;
    };

    struct PendingMerge {
        EqNodeId lhs = kNullEqNode;
        EqNodeId rhs = kNullEqNode;
        EdgeKind kind = EdgeKind::TRAIL_VALUE;
        TermId aux_term = kNullTerm;
    };

    // Signature key for congruence closure (UF_APP uses func_id; SELECT uses kSelectFuncTag).
    struct SigKey {
        uint64_t func_tag = 0;
        std::vector<EqNodeId> arg_reps;
        bool operator==(const SigKey& o) const noexcept {
            return func_tag == o.func_tag && arg_reps == o.arg_reps;
        }
    };
    struct SigKeyHash {
        size_t operator()(const SigKey& k) const noexcept;
    };

    struct ValueKey {
        McsatSortId sort_group = kNullSort;
        McsatValue value;
        bool operator==(const ValueKey& o) const noexcept {
            return sort_group == o.sort_group && value == o.value;
        }
    };
    struct ValueKeyHash {
        size_t operator()(const ValueKey& k) const noexcept;
    };

    struct AppInfo {
        EqNodeId app_node = kNullEqNode;
        uint64_t func_tag = 0;
        std::vector<EqNodeId> arg_nodes;
        SigKey indexed_sig;
        uint32_t added_scope = 0;
    };

    struct EqAtomInfo {
        EqNodeId atom_node = kNullEqNode;
        TermId atom_term = kNullTerm;
        EqNodeId lhs = kNullEqNode;
        EqNodeId rhs = kNullEqNode;
        uint32_t added_scope = 0;
    };

    struct MergeUndo {
        EqNodeId r_child = kNullEqNode;
        EqNodeId r_root = kNullEqNode;
        uint32_t old_root_size = 0;
        EqNodeId edge_u = kNullEqNode;
        EqNodeId edge_v = kNullEqNode;
    };

    struct ScopeFrame {
        size_t merge_undo_size = 0;
        uint32_t trail_i = 0;
        uint32_t next_edge_id = 0;
    };

    static constexpr uint64_t kSelectFuncTag = 0x8000000000000000ULL;

    EqNodeId get_or_create_value_node(McsatSortId sort_group, const McsatValue& val);
    SigKey compute_sig(const AppInfo& info) const;
    void enqueue_merge(EqNodeId lhs, EqNodeId rhs, EdgeKind kind, TermId aux_term = kNullTerm);
    void drain_merge_queue();
    void merge_once(const PendingMerge& pm);
    void rehash_apps_in_class(EqNodeId class_node, bool emit_congruences);
    void check_eq_atoms_in_class(EqNodeId class_node);
    void check_single_eq_atom(uint32_t eq_idx);
    void notify_class_got_value(EqNodeId class_node, EqNodeId val_node);
    void remove_from_sig_table(uint32_t app_idx);
    void insert_into_sig_table(uint32_t app_idx, bool emit_congruences);
    void process_rechecks();

    // Proof forest traversal & explanation
    void find_forest_path(EqNodeId src, EqNodeId dst,
                          std::vector<EqNodeId>& out_nodes,
                          std::vector<ProofEdge>& out_edges) const;
    void explain_nodes(EqNodeId src, EqNodeId dst, std::vector<TermId>& out_reasons);
    TermId explain_to_root_value(EqNodeId src, std::vector<TermId>& out_reasons);
    void explain_single_edge(EqNodeId u, EqNodeId v, EdgeKind kind, TermId aux_term,
                             std::vector<TermId>& out_reasons);
    void emit_literal(TermId lit, std::vector<TermId>& out_reasons) const;

    McsatTermTable& terms_;
    const VariableDB& var_db_;
    const Trail& trail_;

    std::vector<Node> nodes_;
    std::vector<EqNodeId> parent_;
    std::vector<uint32_t> class_size_;
    std::vector<EqNodeId> next_; // circular singly-linked class list
    std::vector<std::vector<ProofEdge>> adj_;

    // Persistent structural tables
    std::unordered_map<TermId, EqNodeId> term_to_node_;
    std::unordered_map<ValueKey, EqNodeId, ValueKeyHash> value_to_node_;
    std::unordered_map<TermId, EqNodeId> pos_to_neg_bool_node_; // pos Bool TermId -> node(negate_term(pos))

    std::vector<AppInfo> apps_;
    std::unordered_map<EqNodeId, uint32_t> node_to_app_;
    std::vector<std::vector<uint32_t>> app_use_list_; // EqNodeId -> app indices using this node
    std::unordered_map<SigKey, std::vector<uint32_t>, SigKeyHash> sig_table_;

    std::vector<EqAtomInfo> eq_atoms_;
    std::unordered_map<TermId, uint32_t> atom_term_to_eq_;
    std::vector<std::vector<uint32_t>> eq_use_list_; // EqNodeId -> eq_atom indices touching this node

    // Recheck lists for persistent terms/apps/eqs added at scope > 0 and subsequently popped
    std::vector<std::pair<EqNodeId, uint32_t>> recent_terms_;
    std::vector<uint32_t> recent_apps_;
    std::vector<uint32_t> recent_eqs_;
    std::vector<EqNodeId> pending_recheck_terms_;
    std::vector<uint32_t> pending_recheck_apps_;
    std::vector<uint32_t> pending_recheck_eqs_;

    // Built-in Boolean constant nodes
    EqNodeId true_val_node_ = kNullEqNode;
    EqNodeId false_val_node_ = kNullEqNode;
    EqNodeId true_term_node_ = kNullEqNode;
    EqNodeId false_term_node_ = kNullEqNode;

    // Scoped dynamic state
    std::vector<MergeUndo> merge_undo_;
    std::vector<ScopeFrame> scopes_;
    uint32_t current_scope_ = 0;
    uint32_t trail_i_ = 0;
    uint32_t next_edge_id_ = 1;

    // Merge queue & propagation buffer
    std::vector<PendingMerge> merge_queue_;
    size_t merge_head_ = 0;
    std::vector<PropagatedEntry> propagated_;
    size_t propagated_head_ = 0;

    // Conflict state
    bool in_conflict_ = false;
    EqNodeId conflict_lhs_ = kNullEqNode;
    EqNodeId conflict_rhs_ = kNullEqNode;
    EdgeKind conflict_kind_ = EdgeKind::TRAIL_VALUE;
    TermId conflict_aux_term_ = kNullTerm;

    // Reusable deduplication stamps
    mutable std::vector<uint32_t> app_stamp_;
    mutable uint32_t cur_app_stamp_ = 0;
    mutable std::vector<uint32_t> eq_stamp_;
    mutable uint32_t cur_eq_stamp_ = 0;
    mutable std::vector<uint32_t> bfs_stamp_;
    mutable uint32_t cur_bfs_stamp_ = 0;
    mutable std::vector<EqNodeId> bfs_parent_node_;
    mutable std::vector<ProofEdge> bfs_parent_edge_;
};

} // namespace helix::mcsat
