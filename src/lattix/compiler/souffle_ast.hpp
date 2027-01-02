#pragma once

#include "lattix/compiler/ast.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace lattix::compiler::souffle {

using lattix::compiler::CompileError;
using lattix::compiler::SourceSpan;

// ============================================================================
// Qualified Names & Annotations
// ============================================================================

struct QualifiedName {
    std::vector<std::string> parts;
    SourceSpan span;

    [[nodiscard]] bool empty() const noexcept { return parts.empty(); }
    [[nodiscard]] bool is_simple() const noexcept { return parts.size() == 1; }
    [[nodiscard]] const std::string& simple() const { return parts.back(); }

    [[nodiscard]] std::string str() const {
        std::string out;
        for (std::size_t i = 0; i < parts.size(); ++i) {
            if (i > 0) out.push_back('.');
            out += parts[i];
        }
        return out;
    }

    [[nodiscard]] std::string mangled() const {
        std::string out;
        for (std::size_t i = 0; i < parts.size(); ++i) {
            if (i > 0) out += "__";
            out += parts[i];
        }
        return out;
    }

    bool operator==(const QualifiedName& o) const { return parts == o.parts; }
    bool operator!=(const QualifiedName& o) const { return parts != o.parts; }
    bool operator<(const QualifiedName& o) const { return parts < o.parts; }
};

struct SouffleAnnotation {
    enum class Kind : uint8_t { Normal, DocComment };
    enum class Style : uint8_t { Outer, Inner };

    Kind kind = Kind::Normal;
    Style style = Style::Outer;
    std::string key;
    std::string raw_tokens;
    SourceSpan span;
};

// ============================================================================
// Forward Declarations for Expressions & Body Literals
// ============================================================================

struct Expr;
using ExprPtr = std::unique_ptr<Expr>;

struct BodyLiteral;

// ============================================================================
// Expressions (Souffle `arg` productions)
// ============================================================================

enum class UnaryOp : uint8_t {
    Neg,  // -e
    BNot, // bnot e / ~e
    LNot, // lnot e / !e
};

enum class BinaryOp : uint8_t {
    // Ordered matching Souffle precedence groups
    LOr,   // lor
    LXor,  // lxor
    LAnd,  // land
    BOr,   // bor
    BXor,  // bxor
    BAnd,  // band
    BShl,  // bshl
    BShr,  // bshr
    BShru, // bshru
    Add,   // +
    Sub,   // -
    Mul,   // *
    Div,   // /
    Mod,   // %
    Pow,   // ^ (right-associative, highest precedence!)
};

enum class AggOp : uint8_t {
    Count,
    Min,
    Max,
    Sum,
    Mean,
};

struct VarExpr {
    std::string name;
};

struct WildcardExpr {};

struct IntLitExpr {
    std::string raw;
    int64_t value = 0;
};

struct UintLitExpr {
    std::string raw;
    uint64_t value = 0;
};

struct FloatLitExpr {
    std::string raw;
    double value = 0.0;
};

struct StringLitExpr {
    std::string value; // unescaped string contents
};

struct NilExpr {};

struct CounterExpr {}; // autoinc() or deprecated $

struct IterationCounterExpr {}; // recursive_iteration_cnt()

struct UnaryExpr {
    UnaryOp op = UnaryOp::Neg;
    ExprPtr operand;
};

struct BinaryExpr {
    BinaryOp op = BinaryOp::Add;
    ExprPtr lhs;
    ExprPtr rhs;
};

struct IntrinsicFunctorExpr {
    // Built-ins: cat, ord, range, strlen, substr, to_float, to_number, to_string, to_unsigned,
    // min, max, and math functors (sin, cos, tan, asin, acos, atan, sinh, cosh, tanh,
    // asinh, acosh, atanh, log, exp, abs, floor, ceil, round).
    std::string name;
    std::vector<ExprPtr> args;
};

struct UserFunctorExpr {
    std::string name; // @name(args...)
    std::vector<ExprPtr> args;
};

struct TypeCastExpr {
    ExprPtr expr;
    QualifiedName target_type; // as(expr, target_type)
};

struct RecordInitExpr {
    std::vector<ExprPtr> fields; // [e1, e2, ...]
};

struct BranchInitExpr {
    QualifiedName branch; // $branch(e1, ...)
    std::vector<ExprPtr> args;
};

struct AggregateExpr {
    AggOp op = AggOp::Count;
    ExprPtr target_expr; // nullptr for count; non-null for min/max/sum/mean
    std::vector<BodyLiteral> body;
};

struct UserAggregateExpr {
    std::string name;    // @@name target : init, body
    ExprPtr init_expr;   // initial accumulator value
    ExprPtr target_expr; // optional target expression
    std::vector<BodyLiteral> body;
};

using ExprVariant = std::variant<
    VarExpr,
    WildcardExpr,
    IntLitExpr,
    UintLitExpr,
    FloatLitExpr,
    StringLitExpr,
    NilExpr,
    CounterExpr,
    IterationCounterExpr,
    UnaryExpr,
    BinaryExpr,
    IntrinsicFunctorExpr,
    UserFunctorExpr,
    TypeCastExpr,
    RecordInitExpr,
    BranchInitExpr,
    AggregateExpr,
    UserAggregateExpr>;

struct Expr {
    ExprVariant node;
    SourceSpan span;
};

// ============================================================================
// Body Literals (Atoms, Constraints, Negations, Disjunctions)
// ============================================================================

enum class BinaryConstraintOp : uint8_t {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Match,
    Contains,
    NotMatch,
    NotContains,
};

[[nodiscard]] inline BinaryConstraintOp negate_constraint_op(BinaryConstraintOp op) noexcept {
    switch (op) {
        case BinaryConstraintOp::Eq: return BinaryConstraintOp::Ne;
        case BinaryConstraintOp::Ne: return BinaryConstraintOp::Eq;
        case BinaryConstraintOp::Lt: return BinaryConstraintOp::Ge;
        case BinaryConstraintOp::Le: return BinaryConstraintOp::Gt;
        case BinaryConstraintOp::Gt: return BinaryConstraintOp::Le;
        case BinaryConstraintOp::Ge: return BinaryConstraintOp::Lt;
        case BinaryConstraintOp::Match: return BinaryConstraintOp::NotMatch;
        case BinaryConstraintOp::NotMatch: return BinaryConstraintOp::Match;
        case BinaryConstraintOp::Contains: return BinaryConstraintOp::NotContains;
        case BinaryConstraintOp::NotContains: return BinaryConstraintOp::Contains;
    }
    return BinaryConstraintOp::Ne;
}

struct Atom {
    QualifiedName rel;
    std::vector<ExprPtr> args;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

struct BinaryConstraint {
    BinaryConstraintOp op = BinaryConstraintOp::Eq;
    ExprPtr lhs;
    ExprPtr rhs;
    SourceSpan span;
};

struct BooleanConstraint {
    bool value = true;
    SourceSpan span;
};

struct NegationLit {
    std::unique_ptr<BodyLiteral> inner;
    SourceSpan span;
};

struct DisjunctionLit {
    // Each branch is a conjunction of BodyLiterals.
    std::vector<std::vector<BodyLiteral>> branches;
    SourceSpan span;
};

using BodyLiteralVariant = std::variant<
    Atom,
    BinaryConstraint,
    BooleanConstraint,
    NegationLit,
    DisjunctionLit>;

struct BodyLiteral {
    BodyLiteralVariant node;
    SourceSpan span;
};

// ============================================================================
// Deep Clone Helpers for Expressions & Body Literals
// ============================================================================

[[nodiscard]] inline ExprPtr clone_expr(const Expr& e);
[[nodiscard]] inline BodyLiteral clone_literal(const BodyLiteral& lit);

[[nodiscard]] inline std::vector<ExprPtr> clone_expr_list(const std::vector<ExprPtr>& xs) {
    std::vector<ExprPtr> out;
    out.reserve(xs.size());
    for (const auto& x : xs) {
        out.push_back(x ? clone_expr(*x) : nullptr);
    }
    return out;
}

[[nodiscard]] inline std::vector<BodyLiteral> clone_literal_list(const std::vector<BodyLiteral>& xs) {
    std::vector<BodyLiteral> out;
    out.reserve(xs.size());
    for (const auto& x : xs) {
        out.push_back(clone_literal(x));
    }
    return out;
}

[[nodiscard]] inline Atom clone_atom(const Atom& a) {
    Atom out;
    out.rel = a.rel;
    out.args = clone_expr_list(a.args);
    out.annotations = a.annotations;
    out.span = a.span;
    return out;
}

[[nodiscard]] inline ExprPtr clone_expr(const Expr& e) {
    auto out = std::make_unique<Expr>();
    out->span = e.span;
    out->node = std::visit(
            [](const auto& n) -> ExprVariant {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, VarExpr> || std::is_same_v<T, WildcardExpr> ||
                              std::is_same_v<T, IntLitExpr> || std::is_same_v<T, UintLitExpr> ||
                              std::is_same_v<T, FloatLitExpr> || std::is_same_v<T, StringLitExpr> ||
                              std::is_same_v<T, NilExpr> || std::is_same_v<T, CounterExpr> ||
                              std::is_same_v<T, IterationCounterExpr>) {
                    return n;
                } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                    return UnaryExpr{n.op, n.operand ? clone_expr(*n.operand) : nullptr};
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    return BinaryExpr{n.op, n.lhs ? clone_expr(*n.lhs) : nullptr,
                            n.rhs ? clone_expr(*n.rhs) : nullptr};
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr>) {
                    return IntrinsicFunctorExpr{n.name, clone_expr_list(n.args)};
                } else if constexpr (std::is_same_v<T, UserFunctorExpr>) {
                    return UserFunctorExpr{n.name, clone_expr_list(n.args)};
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    return TypeCastExpr{n.expr ? clone_expr(*n.expr) : nullptr, n.target_type};
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    return RecordInitExpr{clone_expr_list(n.fields)};
                } else if constexpr (std::is_same_v<T, BranchInitExpr>) {
                    return BranchInitExpr{n.branch, clone_expr_list(n.args)};
                } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                    return AggregateExpr{n.op, n.target_expr ? clone_expr(*n.target_expr) : nullptr,
                            clone_literal_list(n.body)};
                } else if constexpr (std::is_same_v<T, UserAggregateExpr>) {
                    return UserAggregateExpr{n.name, n.init_expr ? clone_expr(*n.init_expr) : nullptr,
                            n.target_expr ? clone_expr(*n.target_expr) : nullptr,
                            clone_literal_list(n.body)};
                }
            },
            e.node);
    return out;
}

[[nodiscard]] inline BodyLiteral clone_literal(const BodyLiteral& lit) {
    BodyLiteral out;
    out.span = lit.span;
    out.node = std::visit(
            [](const auto& n) -> BodyLiteralVariant {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, Atom>) {
                    return clone_atom(n);
                } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                    return BinaryConstraint{n.op, n.lhs ? clone_expr(*n.lhs) : nullptr,
                            n.rhs ? clone_expr(*n.rhs) : nullptr, n.span};
                } else if constexpr (std::is_same_v<T, BooleanConstraint>) {
                    return n;
                } else if constexpr (std::is_same_v<T, NegationLit>) {
                    return NegationLit{n.inner ? std::make_unique<BodyLiteral>(clone_literal(*n.inner)) : nullptr,
                            n.span};
                } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                    DisjunctionLit d;
                    d.span = n.span;
                    d.branches.reserve(n.branches.size());
                    for (const auto& br : n.branches) {
                        d.branches.push_back(clone_literal_list(br));
                    }
                    return d;
                }
            },
            lit.node);
    return out;
}

// ============================================================================
// DNF Expansion Helper (Exact Souffle De Morgan + Disjunction Normalization)
// ============================================================================
// Converts any nested conjunction/disjunction/negation body into a list of flat
// conjunctions containing ONLY: Atom, NegationLit(Atom), BinaryConstraint, BooleanConstraint.

namespace detail_dnf {

using FlatClause = std::vector<BodyLiteral>;
using Dnf = std::vector<FlatClause>;

inline Dnf conjunct_dnf(Dnf a, const Dnf& b) {
    if (a.empty() || b.empty()) return {};
    if (a.size() == 1 && b.size() == 1) {
        for (const auto& lit : b[0]) {
            a[0].push_back(clone_literal(lit));
        }
        return a;
    }
    Dnf out;
    out.reserve(a.size() * b.size());
    for (const auto& ca : a) {
        for (const auto& cb : b) {
            FlatClause merged = clone_literal_list(ca);
            for (const auto& lit : cb) {
                merged.push_back(clone_literal(lit));
            }
            out.push_back(std::move(merged));
        }
    }
    return out;
}

inline BodyLiteral negate_flat_literal(const BodyLiteral& lit) {
    if (const auto* a = std::get_if<Atom>(&lit.node)) {
        BodyLiteral inner{clone_atom(*a), lit.span};
        return BodyLiteral{NegationLit{std::make_unique<BodyLiteral>(std::move(inner)), lit.span}, lit.span};
    }
    if (const auto* neg = std::get_if<NegationLit>(&lit.node)) {
        if (neg->inner) {
            return clone_literal(*neg->inner);
        }
    }
    if (const auto* bc = std::get_if<BinaryConstraint>(&lit.node)) {
        return BodyLiteral{
                BinaryConstraint{negate_constraint_op(bc->op),
                        bc->lhs ? clone_expr(*bc->lhs) : nullptr,
                        bc->rhs ? clone_expr(*bc->rhs) : nullptr, bc->span},
                lit.span};
    }
    if (const auto* b = std::get_if<BooleanConstraint>(&lit.node)) {
        return BodyLiteral{BooleanConstraint{!b->value, b->span}, lit.span};
    }
    return clone_literal(lit);
}

inline Dnf negate_dnf(const Dnf& d) {
    // !(C1 ; C2 ; ...) = (!C1) , (!C2) , ...
    // where !(L1 , L2 , ...) = !L1 ; !L2 ; ...
    Dnf res;
    res.emplace_back(); // true (single empty clause)
    for (const auto& clause : d) {
        Dnf step;
        for (const auto& lit : clause) {
            FlatClause single;
            single.push_back(negate_flat_literal(lit));
            step.push_back(std::move(single));
        }
        res = conjunct_dnf(std::move(res), step);
    }
    return res;
}

inline Dnf expand_literal_to_dnf(const BodyLiteral& lit);

inline Dnf expand_conj_to_dnf(const std::vector<BodyLiteral>& lits) {
    Dnf res;
    res.emplace_back(); // single empty conjunction
    for (const auto& lit : lits) {
        Dnf sub = expand_literal_to_dnf(lit);
        res = conjunct_dnf(std::move(res), sub);
    }
    return res;
}

inline Dnf expand_literal_to_dnf(const BodyLiteral& lit) {
    if (const auto* disj = std::get_if<DisjunctionLit>(&lit.node)) {
        Dnf out;
        for (const auto& br : disj->branches) {
            Dnf sub = expand_conj_to_dnf(br);
            for (auto& c : sub) {
                out.push_back(std::move(c));
            }
        }
        return out;
    }
    if (const auto* neg = std::get_if<NegationLit>(&lit.node)) {
        if (!neg->inner) return {};
        return negate_dnf(expand_literal_to_dnf(*neg->inner));
    }
    Dnf out;
    FlatClause single;
    single.push_back(clone_literal(lit));
    out.push_back(std::move(single));
    return out;
}

} // namespace detail_dnf

[[nodiscard]] inline std::vector<std::vector<BodyLiteral>> expand_body_to_dnf(
        const std::vector<BodyLiteral>& body) {
    return detail_dnf::expand_conj_to_dnf(body);
}

// ============================================================================
// Type, Relation, Functor, Lattice, Directive, Clause, Component Declarations
// ============================================================================

struct Attribute {
    std::string name; // may be empty in positional `.functor f(number): number`
    QualifiedName type;
    bool is_lattice = false; // `x: T<>`
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

struct AdtBranchDecl {
    std::string name;
    std::vector<Attribute> fields;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

enum class TypeDeclKind : uint8_t {
    Subset, // .type T <: Base  (also deprecated .number_type / .symbol_type / .type T)
    Alias,  // .type T = Base
    Union,  // .type T = A | B | ...
    Record, // .type T = [a: A, b: B]
    Adt,    // .type T = B1 { a: A } | B2 {}
};

struct TypeDecl {
    TypeDeclKind kind = TypeDeclKind::Subset;
    std::string name;
    QualifiedName base_type;                 // Subset / Alias
    std::vector<QualifiedName> union_types;  // Union
    std::vector<Attribute> record_fields;    // Record
    std::vector<AdtBranchDecl> adt_branches; // Adt
    bool is_deprecated = false;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

enum class LatticeOp : uint8_t {
    Bottom,
    Top,
    Lub,
    Glb,
    Leq,
};

struct LatticeDecl {
    std::string name;
    std::vector<std::pair<LatticeOp, ExprPtr>> operators;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

enum class RelationQualifier : uint8_t {
    Input,       // deprecated qualifier
    Output,      // deprecated qualifier
    PrintSize,   // deprecated qualifier
    Overridable,
    Inline,
    NoInline,
    Magic,
    NoMagic,
};

enum class RelationRepr : uint8_t {
    Default,
    BTree,
    Brie,
    BTreeDelete,
    EqRel,
};

struct ChoiceDomain {
    std::vector<std::string> keys;
    SourceSpan span;
};

struct RelationDecl {
    std::string name;
    std::vector<Attribute> attributes;
    std::vector<RelationQualifier> qualifiers;
    RelationRepr repr = RelationRepr::Default;
    std::vector<ChoiceDomain> choice_domains;
    std::optional<QualifiedName> debug_delta_of; // `.decl d = debug_delta(r)`
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;

    [[nodiscard]] bool has_qualifier(RelationQualifier q) const noexcept {
        return std::find(qualifiers.begin(), qualifiers.end(), q) != qualifiers.end();
    }
};

struct FunctorDecl {
    std::string name;
    std::vector<Attribute> params;
    QualifiedName return_type;
    bool stateful = false;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

enum class DirectiveKind : uint8_t {
    Input,
    Output,
    PrintSize,
    LimitSize,
};

struct Directive {
    DirectiveKind kind = DirectiveKind::Input;
    QualifiedName relation;
    std::vector<std::pair<std::string, std::string>> params;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;

    [[nodiscard]] std::optional<std::string> get_param(std::string_view key) const {
        for (const auto& [k, v] : params) {
            if (k == key) return v;
        }
        return std::nullopt;
    }
};

struct Pragma {
    std::string key;
    std::string value;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

struct ExecutionPlan {
    // Pairs of (version, 1-based body atom order)
    std::vector<std::pair<int32_t, std::vector<uint32_t>>> orders;
    SourceSpan span;
};

struct Clause {
    std::vector<Atom> heads;
    bool is_subsumptive = false;
    std::optional<Atom> subsumed_head;  // `less` in `less <= greater :- body.`
    std::optional<Atom> subsuming_head; // `greater` in `less <= greater :- body.`
    std::vector<BodyLiteral> body;
    std::optional<ExecutionPlan> plan;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;

    [[nodiscard]] bool is_fact() const noexcept { return !is_subsumptive && body.empty(); }
};

struct ComponentTypeRef {
    std::string name;
    std::vector<QualifiedName> type_params;
    SourceSpan span;
};

struct ComponentInit {
    std::string instance_name;
    ComponentTypeRef component_type;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

struct ComponentDecl {
    ComponentTypeRef head;
    std::vector<ComponentTypeRef> base_components;
    std::vector<TypeDecl> types;
    std::vector<LatticeDecl> lattices;
    std::vector<RelationDecl> relations;
    std::vector<Clause> clauses;
    std::vector<Directive> directives;
    std::vector<std::string> overrides;
    std::vector<ComponentInit> inits;
    std::vector<ComponentDecl> nested_components;
    std::vector<SouffleAnnotation> annotations;
    SourceSpan span;
};

struct SouffleProgram {
    std::string source_file;
    std::vector<TypeDecl> types;
    std::vector<LatticeDecl> lattices;
    std::vector<FunctorDecl> functors;
    std::vector<RelationDecl> relations;
    std::vector<Clause> clauses;
    std::vector<Directive> directives;
    std::vector<Pragma> pragmas;
    std::vector<ComponentDecl> components;
    std::vector<ComponentInit> inits;
};

} // namespace lattix::compiler::souffle
