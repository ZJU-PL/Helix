#pragma once

#include "ast.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>

namespace lattix::compiler {

struct HirConfig {
    bool parallel = false;
    bool inter_rule_parallelism = false;
    bool wcoj = false;
    bool covering_indices = false;
    bool magic_sets = false;
    bool measure_rule_times = false;
    bool generate_run_timeout = false;
    bool emit_line_directives = true;
    std::string target_namespace;
    DsSpec default_ds{"lattix::byods::default_ds", {}, {}};
};

struct RelationInfo {
    std::string name;
    std::vector<std::string> field_types;
    bool is_lattice = false;
    std::optional<std::string> init_expr;
    std::optional<DsSpec> ds; // nullopt for lattices
    bool explicit_ds = false; // true if user wrote #[ds(...)] directly on relation
    SourceSpan span;

    [[nodiscard]] std::size_t arity() const noexcept { return field_types.size(); }
    [[nodiscard]] bool uses_btree() const noexcept {
        return !is_lattice && ds.has_value() &&
               (ds->provider == "lattix::byods::btree_rel" || ds->provider == "btree_rel");
    }
};

struct LogicalIndex {
    std::string rel_name;
    std::vector<std::size_t> key_cols; // ordered bound column indices
    std::vector<std::size_t> val_cols; // remaining column indices in ascending order

    bool operator==(const LogicalIndex& o) const = default;
    bool operator<(const LogicalIndex& o) const {
        if (rel_name != o.rel_name) return rel_name < o.rel_name;
        return key_cols < o.key_cols;
    }

    [[nodiscard]] std::string ir_name() const;
    [[nodiscard]] bool is_full_index(std::size_t arity) const noexcept { return key_cols.size() == arity; }
    [[nodiscard]] bool is_no_index() const noexcept { return key_cols.empty(); }
};

[[nodiscard]] LogicalIndex make_logical_index(
    std::string rel_name,
    std::size_t arity,
    std::vector<std::size_t> key_cols);

struct HirHeadClause {
    std::string rel;
    std::vector<std::string> args;
    SourceSpan span;
};

struct HirBodyClause {
    std::string rel;
    LogicalIndex index;
    std::vector<std::string> args;
    std::vector<CondClause> cond_clauses;
    SourceSpan span;
};

struct HirAggClause {
    Pattern pat;
    std::string aggregator_expr;
    std::vector<std::string> bound_args;
    std::string rel;
    LogicalIndex index;
    std::vector<std::string> rel_args;
    // Pairs of (column index in rel, aggregator bound variable name)
    std::vector<std::pair<std::size_t, std::string>> agg_col_indices;
    bool is_negation = false;
    SourceSpan span;
};

using HirBodyItem = std::variant<HirBodyClause, GeneratorClause, CondClause, HirAggClause>;

struct HirRule {
    std::vector<HirHeadClause> heads;
    std::vector<HirBodyItem> body;
    SourceSpan span;
};

struct HirProgram {
    std::string source_file;
    HirConfig config;
    StructDecl struct_decl;
    std::vector<VerbatimBlock> top_verbatim;
    std::vector<VerbatimBlock> bottom_verbatim;
    std::vector<std::string> relation_order;
    std::unordered_map<std::string, RelationInfo> relations;
    // Per relation, all logical indices needed (always includes full index, and for lattices key index 0..n-2)
    std::unordered_map<std::string, std::set<LogicalIndex>> relation_indices;
    std::vector<QueryDecl> queries;
    std::vector<HirRule> rules;
};

// Normalize short BYODS provider names (e.g. "eqrel" -> "lattix::byods::eqrel").
[[nodiscard]] std::string normalize_ds_provider(const std::string& raw);

// Lower a parsed ProgramAst into HIR (DNF disjunctions, negation->agg, pattern/wildcard/repeated-var
// desugaring, bound-variable tracking, and logical index inference).
[[nodiscard]] HirProgram compile_to_hir(const ProgramAst& ast, const CompilerOptions& opts = {});

// Recompute left-to-right logical indices for all rules and refresh `prog.relation_indices`.
// Called after HIR transforms (e.g. Magic Sets) that add or rewrite rules.
void recompute_hir_indices(HirProgram& prog);

} // namespace lattix::compiler
