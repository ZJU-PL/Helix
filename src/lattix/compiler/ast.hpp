#pragma once

#include <cstdint>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

namespace lattix::compiler {

struct SourceSpan {
    std::string file;
    int line = 1;
    int col = 1;
    int end_line = 1;
    int end_col = 1;

    bool operator==(const SourceSpan&) const = default;

    [[nodiscard]] std::string format() const {
        std::ostringstream os;
        os << (file.empty() ? "<input>" : file) << ":" << line << ":" << col;
        return os.str();
    }
};

class CompileError : public std::runtime_error {
public:
    CompileError(SourceSpan span, std::string msg)
        : std::runtime_error(span.format() + ": error: " + msg),
          span_(std::move(span)),
          raw_message_(std::move(msg)) {}

    [[nodiscard]] const SourceSpan& span() const noexcept { return span_; }
    [[nodiscard]] const std::string& raw_message() const noexcept { return raw_message_; }

private:
    SourceSpan span_;
    std::string raw_message_;
};

struct Attribute {
    bool is_inner = false; // #![...] vs #[...]
    std::string name;
    std::string raw_args;
    std::vector<std::string> args;
    SourceSpan span;
};

struct DsSpec {
    std::string provider; // e.g., "lattix::byods::default_ds", "lattix::byods::eqrel", "lattix::byods::btree_rel"
    std::vector<std::string> args;
    SourceSpan span;

    bool operator==(const DsSpec& o) const = default;
};

struct VerbatimBlock {
    std::string code;
    SourceSpan span;
};

struct StructDecl {
    std::string name = "LattixProgram";
    // Normalized C++ template parameter declarations, e.g. "typename N", "std::size_t K"
    std::vector<std::string> template_params;
    // Corresponding template argument names, e.g. "N", "K"
    std::vector<std::string> template_arg_names;
    std::string requires_clause;
    SourceSpan span;
};

struct RelationDecl {
    std::vector<Attribute> attrs;
    bool is_lattice = false;
    std::string name;
    std::vector<std::string> field_types;
    std::optional<std::string> init_expr;
    SourceSpan span;
};

struct QueryDecl {
    std::string rel;
    // Empty => `query rel;` (all columns free)
    // Non-empty => `query rel(arg0, arg1, ...);` where `_` / free var is free and expr/literal is bound
    std::vector<std::string> args;
    SourceSpan span;
};

enum class PatternKind {
    Wildcard,    // _
    Var,         // x, &x, mut x
    Tuple,       // (), (a, b)
    Constructor, // Dual(x), Some(x), None, Point { x, y }
    Literal,     // 42, true, "foo", 'a'
    Raw          // fallback raw expression/pattern
};

struct Pattern {
    PatternKind kind = PatternKind::Wildcard;
    std::string name;
    std::vector<Pattern> subpats;
    std::vector<std::string> field_names; // optional struct field names
    bool is_ref = false;
    SourceSpan span;
    std::string raw_text;
};

inline void collect_pattern_bound_vars(const Pattern& pat, std::vector<std::string>& out) {
    switch (pat.kind) {
        case PatternKind::Wildcard:
        case PatternKind::Literal:
        case PatternKind::Raw:
            break;
        case PatternKind::Var:
            if (!pat.name.empty() && pat.name != "_") {
                out.push_back(pat.name);
            }
            break;
        case PatternKind::Tuple:
        case PatternKind::Constructor:
            for (const auto& sub : pat.subpats) {
                collect_pattern_bound_vars(sub, out);
            }
            break;
    }
}

[[nodiscard]] inline std::vector<std::string> pattern_bound_vars(const Pattern& pat) {
    std::vector<std::string> out;
    collect_pattern_bound_vars(pat, out);
    return out;
}

inline void pattern_rename_vars(Pattern& pat, const std::unordered_map<std::string, std::string>& mapping) {
    switch (pat.kind) {
        case PatternKind::Var: {
            auto it = mapping.find(pat.name);
            if (it != mapping.end()) {
                pat.name = it->second;
            }
            break;
        }
        case PatternKind::Tuple:
        case PatternKind::Constructor:
            for (auto& sub : pat.subpats) {
                pattern_rename_vars(sub, mapping);
            }
            break;
        case PatternKind::Wildcard:
        case PatternKind::Literal:
        case PatternKind::Raw:
            break;
    }
}

struct CondClause {
    enum class Kind { If, Let, IfLet };
    Kind kind = Kind::If;
    Pattern pat;
    std::string expr;
    SourceSpan span;
};

struct BodyClauseArg {
    bool is_pattern = false;
    Pattern pat;
    std::string expr;
    SourceSpan span;
};

struct BodyClause {
    std::string rel;
    std::vector<BodyClauseArg> args;
    std::vector<CondClause> cond_clauses;
    SourceSpan span;
};

struct NegationClause {
    std::string rel;
    std::vector<std::string> args;
    SourceSpan span;
};

struct GeneratorClause {
    Pattern pat;
    std::string expr;
    SourceSpan span;
};

struct AggClause {
    Pattern pat;
    std::string aggregator_expr;
    std::vector<std::string> bound_args;
    std::string rel;
    std::vector<std::string> rel_args;
    SourceSpan span;
};

struct MacroCall {
    std::string name;
    std::vector<std::string> args;
    SourceSpan span;
};

struct DisjunctionClause;

using BodyItem = std::variant<
    BodyClause,
    NegationClause,
    GeneratorClause,
    CondClause,
    AggClause,
    DisjunctionClause,
    MacroCall>;

struct DisjunctionClause {
    std::vector<std::vector<BodyItem>> disjuncts;
    SourceSpan span;
};

struct HeadClause {
    std::string rel;
    std::vector<std::string> args;
    SourceSpan span;
};

using HeadItem = std::variant<HeadClause, MacroCall>;

struct RuleDecl {
    std::vector<HeadItem> heads;
    std::vector<BodyItem> body;
    SourceSpan span;
};

struct MacroParam {
    enum class Kind { Expr, Ident };
    std::string name; // without leading '$'
    Kind kind = Kind::Expr;
    SourceSpan span;
};

struct MacroDef {
    std::string name;
    std::vector<MacroParam> params;
    std::string body_source;
    SourceSpan span;
    SourceSpan body_span;
};

struct ProgramAst {
    std::string source_file;
    std::vector<Attribute> inner_attrs;
    std::vector<VerbatimBlock> top_verbatim;
    std::vector<VerbatimBlock> bottom_verbatim;
    std::optional<StructDecl> struct_decl;
    std::vector<RelationDecl> relations;
    std::vector<QueryDecl> queries;
    std::vector<MacroDef> macros;
    std::vector<RuleDecl> rules;
};

struct CompilerOptions {
    bool parallel = false;
    bool inter_rule_parallelism = false;
    bool wcoj = false;
    bool covering_indices = false;
    bool magic_sets = false;
    bool measure_rule_times = false;
    bool generate_run_timeout = false;
    bool emit_line_directives = true;
    std::string target_namespace;
    std::vector<std::string> include_dirs;
    std::string default_ds;
};

} // namespace lattix::compiler
