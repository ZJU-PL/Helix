#pragma once

#include "chc/chc_clause.hpp"
#include "chc/engines/symabs/chc_symabs_wto.hpp"
#include "logic/rational.hpp"
#include "opt/opt_value.hpp"

#include <cstdint>
#include <map>
#include <vector>

namespace helix::chc {

enum class SymAbsDomainKind : uint8_t {
    Auto = 0,     // Escalates Interval -> Zone -> Octagon -> PolyTemplate
    Interval,
    Zone,
    Octagon,
    PolyTemplate,
};

// =========================================================================
// OptValue Arithmetic Helpers for Extended DBM Bounds
// =========================================================================

// Upper-bound addition: (e1 <= a) /\ (e2 <= b) => e1 + e2 <= opt_bound_add(a, b).
opt::OptValue opt_bound_add(const opt::OptValue& a, const opt::OptValue& b);
// Upper-bound halving: 2*e <= a => e <= opt_bound_half(a).
opt::OptValue opt_bound_half(const opt::OptValue& a);
// Upper-bound doubling: e <= a => 2*e <= opt_bound_twice(a).
opt::OptValue opt_bound_twice(const opt::OptValue& a);
// Exact integer tightening: for integer expression e, e <= a (or < r) => e <= tight(a) with eps = 0.
opt::OptValue opt_tighten_int(const opt::OptValue& a);

// =========================================================================
// Per-Relation Template Layout (Uniform Across Interval/Zone/Octagon/Poly)
// =========================================================================

enum class TemplateSlotKind : uint8_t {
    IntervalEntry = 0, // Single unary bound in Interval vector
    ZoneCell,          // (cluster_idx, row, col) in (k+1)x(k+1) Zone DBM
    OctagonUnary,      // (cluster_idx, row, col) in 2kx2k Octagon DBM (DBM stores 2 * bound!)
    OctagonBinary,     // (cluster_idx, row, col) + coherent twin (col^1, row^1)
    ExtraPoly,         // Index into extra_bounds vector (PolyTemplate domain)
};

struct LinearTemplate {
    std::vector<uint32_t> var_idxs; // Indices into RelSym::canonical_params
    std::vector<Rational> coeffs;   // Same length as var_idxs
    bool is_int_only = true;        // True iff all participating params have Int sort

    TemplateSlotKind slot_kind = TemplateSlotKind::IntervalEntry;
    uint32_t cluster_idx = 0;
    uint32_t row = 0;
    uint32_t col = 0;
    uint32_t extra_idx = 0;
    // Associated parameter index for unary threshold lookup (UINT32_MAX if relational).
    uint32_t unary_param_idx = UINT32_MAX;
    bool unary_is_neg = false;
};

struct ClusterInfo {
    std::vector<uint32_t> param_idxs; // Canonical param indices in this cluster
    std::vector<bool> is_int;         // Parallel Int-sort flags
};

struct RelDomainLayout {
    uint32_t rel_id = 0;
    SymAbsDomainKind domain = SymAbsDomainKind::Interval; // Concrete domain (never Auto)
    bool use_bool_partition = false;
    std::vector<uint32_t> num_params;
    std::vector<uint32_t> bool_params;
    // Demand-driven semantic partition guards (Bool terms over rs.canonical_params).
    std::vector<Term*> partition_guards;
    std::vector<ClusterInfo> clusters;
    std::vector<ExtraTemplateSpec> extra_specs;
    std::vector<LinearTemplate> templates;

    size_t partition_bit_count() const noexcept {
        return use_bool_partition ? (bool_params.size() + partition_guards.size()) : 0u;
    }

    Term* build_partition_bit_term(Theory& th,
                                   const RelSym& rs,
                                   size_t bit_idx,
                                   std::span<Term* const> arg_terms = {}) const;

    static RelDomainLayout build(const RelSym& rs,
                                 const RelVarPacking& packing,
                                 SymAbsDomainKind concrete_domain,
                                 uint32_t max_partition_bits,
                                 std::span<Term* const> extra_guards = {});

    // Build the SMT arithmetic term for template `t` over `arg_terms` (length == rs.arity()).
    static Term* build_template_expr(Theory& th,
                                     const RelSym& rs,
                                     const LinearTemplate& tmpl,
                                     std::span<Term* const> arg_terms);
};

// =========================================================================
// Numeric Abstract State (Interval / Zone DBM / Octagon DBM / PolyTemplate)
// =========================================================================

class NumericState {
public:
    NumericState() = default;

    static NumericState bottom(const RelDomainLayout& layout);
    static NumericState top(const RelDomainLayout& layout);

    bool is_bottom() const noexcept { return is_bottom_; }
    bool is_top(const RelDomainLayout& layout) const noexcept;

    // Template-indexed bound access (always in template's native maximization space!).
    opt::OptValue get_template_bound(const RelDomainLayout& layout, size_t tid) const;
    void set_template_bound(const RelDomainLayout& layout, size_t tid, const opt::OptValue& val);

    // Tight / strong DBM closure (Interval feasibility, Zone Floyd-Warshall, Octagon
    // strong closure + Bagnara-Hill-Zaffanella Int tight diagonal closure).
    // Returns false if state becomes BOTTOM.
    // IMPORTANT (Mine 2006): NEVER call close() on the result of widen() during ascending iteration!
    bool close(const RelDomainLayout& layout);

    // Sound partial order: returns true iff every entry of `*this` is <= corresponding entry of `other`.
    bool is_leq(const NumericState& other) const noexcept;
    bool equals(const NumericState& other) const noexcept;

    // Least upper bound (entry-wise max; returns closed state when inputs are closed for Interval).
    static NumericState join(const RelDomainLayout& layout,
                             const NumericState& a,
                             const NumericState& b);

    // Widening (Mine 2006 discipline): left operand `a` MUST NOT be re-closed!
    // When `use_thresholds` is true, jumps unstable entries to the next finite threshold in
    // `thresholds` (or PosInf if none exists). Otherwise jumps directly to PosInf.
    static NumericState widen(const RelDomainLayout& layout,
                              const NumericState& a,
                              const NumericState& b,
                              const SymAbsThresholds* thresholds,
                              bool use_thresholds);

    // Descending narrowing: tightens PosInf or weaker bounds from `a` using `b`.
    static NumericState narrow(const RelDomainLayout& layout,
                               const NumericState& a,
                               const NumericState& b);

    // Concretize into a quantifier-free SMT formula over `rs.canonical_params` (or `arg_terms`).
    Term* concretize(Theory& th,
                     const RelSym& rs,
                     const RelDomainLayout& layout,
                     std::span<Term* const> arg_terms = {}) const;

    // Extract individual compact atoms for VerifiedInductive hint sharing.
    void collect_atoms(Theory& th,
                       const RelSym& rs,
                       const RelDomainLayout& layout,
                       std::vector<Term*>& out_atoms) const;

private:
    bool is_bottom_ = true;
    // Interval mode: 2 * num_params.size() bounds
    std::vector<opt::OptValue> interval_bounds_;
    // Zone / Octagon / PolyTemplate mode: one flattened square DBM per cluster
    // (Zone: (k+1)x(k+1), Octagon/PolyTemplate: (2k)x(2k))
    std::vector<uint32_t> dbm_dims_;
    std::vector<std::vector<opt::OptValue>> dbms_;
    // PolyTemplate extra linear template upper bounds
    std::vector<opt::OptValue> extra_bounds_;
};

// =========================================================================
// Three-Valued Boolean Lattice + Small-Bool Control-State Partitioning
// =========================================================================

enum class BoolVal3 : uint8_t {
    Bottom = 0,
    False = 1,
    True = 2,
    Top = 3,
};

inline BoolVal3 bool3_join(BoolVal3 a, BoolVal3 b) noexcept {
    return static_cast<BoolVal3>(static_cast<uint8_t>(a) | static_cast<uint8_t>(b));
}

inline bool bool3_leq(BoolVal3 a, BoolVal3 b) noexcept {
    return (static_cast<uint8_t>(a) & static_cast<uint8_t>(b)) == static_cast<uint8_t>(a);
}

class PartitionedRelState {
public:
    PartitionedRelState() = default;

    static PartitionedRelState bottom(const RelDomainLayout& layout);
    static PartitionedRelState top(const RelDomainLayout& layout);

    bool is_bottom() const noexcept;
    bool is_top(const RelDomainLayout& layout) const noexcept;

    bool is_leq(const PartitionedRelState& other) const noexcept;
    bool equals(const PartitionedRelState& other) const noexcept;

    // Close all numeric states inside (used on freshly abstracted states / joins / narrowing;
    // NEVER on widening results!).
    void close_all(const RelDomainLayout& layout);

    static PartitionedRelState join(const RelDomainLayout& layout,
                                    const PartitionedRelState& a,
                                    const PartitionedRelState& b);

    static PartitionedRelState widen(const RelDomainLayout& layout,
                                     const PartitionedRelState& a,
                                     const PartitionedRelState& b,
                                     const SymAbsThresholds* thresholds,
                                     bool use_thresholds);

    // Per-partition widening with independent widening_delay / threshold budgets per Bool mask.
    // Preserves Mine (2006) discipline (never closes after widening) and never consumes delay on BOTTOM.
    static PartitionedRelState widen_with_counters(const RelDomainLayout& layout,
                                                   const PartitionedRelState& a,
                                                   const PartitionedRelState& b,
                                                   const SymAbsThresholds* thresholds,
                                                   uint32_t widening_delay,
                                                   uint32_t max_threshold_steps,
                                                   uint32_t& single_counter,
                                                   std::map<uint8_t, uint32_t>& part_counters);

    static PartitionedRelState narrow(const RelDomainLayout& layout,
                                      const PartitionedRelState& a,
                                      const PartitionedRelState& b);

    // Collect all finite template bounds (unary and relational) as runtime landmarks.
    void collect_finite_landmarks(const RelDomainLayout& layout,
                                  std::vector<std::pair<uint32_t, Rational>>& out_unary,
                                  std::vector<Rational>& out_rel) const;

    Term* concretize(Theory& th,
                     const RelSym& rs,
                     const RelDomainLayout& layout,
                     std::span<Term* const> arg_terms = {}) const;

    // Extract compact inductive lemmas for VerifiedInductive hint export.
    void collect_inductive_atoms(Theory& th,
                                 const RelSym& rs,
                                 const RelDomainLayout& layout,
                                 std::vector<Term*>& out_atoms) const;

    // Direct accessors for the abstract transformer (chc_symabs_alpha)
    bool use_bool_partition() const noexcept { return use_bool_partition_; }
    std::map<uint8_t, NumericState>& partitions() noexcept { return partitions_; }
    const std::map<uint8_t, NumericState>& partitions() const noexcept { return partitions_; }

    NumericState& single_num() noexcept { return single_num_; }
    const NumericState& single_num() const noexcept { return single_num_; }

    std::vector<BoolVal3>& bool_vals() noexcept { return bool_vals_; }
    const std::vector<BoolVal3>& bool_vals() const noexcept { return bool_vals_; }

private:
    bool use_bool_partition_ = false;
    // Sorted deterministic map: mask (bit k = value of bool_params[k]) -> non-bottom NumericState
    std::map<uint8_t, NumericState> partitions_;
    // Unpartitioned fallback
    NumericState single_num_;
    std::vector<BoolVal3> bool_vals_;
};

} // namespace helix::chc
