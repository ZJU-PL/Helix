#pragma once

#include "hir.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>

namespace lattix::compiler {

enum class MirRelVersion {
    Total,
    Delta,
    TotalDelta,
    New
};

[[nodiscard]] const char* mir_version_name(MirRelVersion v) noexcept;

struct MirBodyClause {
    std::string rel;
    LogicalIndex index;
    MirRelVersion version = MirRelVersion::Total;
    std::vector<std::string> args;
    std::vector<CondClause> cond_clauses;
    SourceSpan span;
};

using MirBodyItem = std::variant<MirBodyClause, GeneratorClause, CondClause, HirAggClause>;

// Phase 2 WCOJ Leapfrog Triejoin plan attached to a MirRule when cyclic multi-way equi-join is detected.
struct WcojAtomRef {
    std::size_t body_item_idx = 0; // index into MirRule::body
    std::string rel;
    MirRelVersion version = MirRelVersion::Total;
    // Maps global variable order position -> column index in this relation (if this atom contains that var)
    std::vector<std::size_t> var_order_cols; // columns of this relation in global var order
    // Required full column permutation for this B-Tree (starts with var_order_cols, then remaining cols)
    std::vector<std::size_t> required_col_order;
};

struct WcojLevel {
    std::string var_name;
    std::string var_type;
    // Participating atoms at this level: (atom_idx in WcojPlan::atoms, bound_cols before this level, next_col)
    struct CursorSpec {
        std::size_t atom_idx = 0;
        std::vector<std::size_t> bound_cols;
        std::vector<std::string> bound_vars;
        std::size_t next_col = 0;
    };
    std::vector<CursorSpec> cursors;
};

struct WcojPlan {
    std::vector<WcojAtomRef> atoms;
    std::vector<WcojLevel> levels;
    // Indices of MirRule::body items NOT part of the WCOJ core (evaluated inside the innermost WCOJ loop)
    std::vector<std::size_t> residual_body_indices;
};

struct MirRule {
    std::vector<HirHeadClause> heads;
    std::vector<MirBodyItem> body;
    SourceSpan span;
    std::optional<WcojPlan> wcoj_plan;
    bool is_fused_member = false;
};

// Phase 2 SCC common-prefix loop fusion (Subplan CSE):
// Groups rules within an SCC that share an identical leading MirBodyClause.
struct PrefixFusionGroup {
    MirBodyClause shared_prefix;
    std::vector<std::size_t> rule_indices; // indices into MirScc::rules
};

struct MirScc {
    std::size_t id = 0;
    bool is_looping = false;
    std::vector<MirRule> rules;
    // Relations appearing in rule heads of this SCC (and their required indices)
    std::map<std::string, std::set<LogicalIndex>> dynamic_relations;
    // Relations appearing ONLY in rule bodies of this SCC
    std::map<std::string, std::set<LogicalIndex>> body_only_relations;
    // Phase 2 prefix fusion groups (indices into `rules`)
    std::vector<PrefixFusionGroup> fusion_groups;
};

// Phase 2 Dilworth minimal covering index plan for a B-Tree relation.
struct CoveringIndexPlan {
    // Minimal list of physical B-Tree column permutations covering all logical indices.
    std::vector<std::vector<std::size_t>> physical_orders;
    // Maps logical index key_cols -> index in `physical_orders`.
    std::map<std::vector<std::size_t>, std::size_t> logical_to_physical;
};

struct MirProgram {
    std::string source_file;
    HirConfig config;
    StructDecl struct_decl;
    std::vector<VerbatimBlock> top_verbatim;
    std::vector<VerbatimBlock> bottom_verbatim;
    std::vector<std::string> relation_order;
    std::unordered_map<std::string, RelationInfo> relations;
    std::unordered_map<std::string, std::set<LogicalIndex>> relation_indices;
    std::vector<QueryDecl> queries;
    std::vector<MirScc> sccs;
    // SCC dependency edges: scc_deps[u] contains v if SCC v depends on SCC u.
    std::vector<std::set<std::size_t>> scc_deps;
    // Phase 2 covering index plans (populated by opt_covering for B-Tree relations)
    std::unordered_map<std::string, CoveringIndexPlan> covering_plans;
};

// Build rule dependency graph, compute topological Tarjan SCCs, verify stratification
// (rejecting negative/aggregator cycles with exact file:line:col CompileError), and
// expand looping SCCs into 4-version Semi-Naive MIR.
[[nodiscard]] MirProgram compile_hir_to_mir(const HirProgram& hir);

// Human-readable MIR dump for `--emit-mir`.
[[nodiscard]] std::string emit_mir_text(const MirProgram& mir);

// Graphviz DOT dump of SCC dependency graph for `--emit-dot`.
[[nodiscard]] std::string emit_dot_graph(const MirProgram& mir);

// Short summary of a single MIR rule (used in rule timing summaries and diagnostics).
[[nodiscard]] std::string mir_rule_summary(const MirRule& rule);

} // namespace lattix::compiler
