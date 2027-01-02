#include "lattix/compiler/souffle_sema.hpp"
#include "lattix/compiler/cpp_expr_scan.hpp"

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <functional>
#include <iomanip>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace lattix::compiler::souffle {

namespace {

// ============================================================================
// String & Identifier Utilities
// ============================================================================

std::string escape_cpp_str(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (unsigned char c : s) {
        switch (c) {
            case '\\': out += "\\\\"; break;
            case '"': out += "\\\""; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            case '\0': out += "\\0"; break;
            default:
                if (c < 0x20 || c >= 0x7f) {
                    std::ostringstream hex;
                    hex << "\\x" << std::hex << std::setw(2) << std::setfill('0')
                        << static_cast<unsigned>(c);
                    out += hex.str();
                } else {
                    out.push_back(static_cast<char>(c));
                }
                break;
        }
    }
    return out;
}

bool is_reserved_rel_member_name(std::string_view s) {
    static const std::unordered_set<std::string_view> kReserved = {
        "run", "run_impl", "run_timeout", "update_indices", "summary",
        "scc_times_summary", "relation_sizes_summary", "stats_",
        "load_facts", "store_outputs", "print_sizes", "ctx",
        "SouffleProgram", "SouffleProgramCore"
    };
    return kReserved.contains(s) || lattix::compiler::is_cpp_keyword_or_builtin(s);
}

std::string sanitize_ident_chars(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 4);
    for (unsigned char c : s) {
        if (std::isalnum(c) || c == '_') {
            out.push_back(static_cast<char>(c));
        } else if (c == '.') {
            out += "__";
        } else if (c == '?') {
            out += "_q_";
        } else {
            out.push_back('_');
        }
    }
    if (out.empty() || std::isdigit(static_cast<unsigned char>(out[0]))) {
        out = "id_" + out;
    }
    return out;
}

std::string mangle_var_name(const std::string& v) {
    return "sv_" + sanitize_ident_chars(v);
}

// ============================================================================
// Stage 1: Component Instantiation & Flattening
// ============================================================================

struct CompScope {
    std::vector<std::string> prefix;
    CompScope* parent = nullptr;
    std::unordered_set<std::string> local_rels;
    std::unordered_set<std::string> local_types;
    std::unordered_set<std::string> local_adt_branches;
    std::unordered_map<std::string, std::unique_ptr<CompScope>> sub_inits;
    std::vector<std::string> sub_init_order;
    std::unordered_map<std::string, const ComponentDecl*> visible_comps;

    struct Layer {
        const ComponentDecl* decl = nullptr;
        std::unordered_map<std::string, QualifiedName> type_subst;
        std::unordered_set<std::string> overridden_rels;
    };
    std::vector<Layer> layers;

    [[nodiscard]] std::string qualify(const std::string& simple) const {
        if (prefix.empty()) return simple;
        std::string out;
        for (const auto& p : prefix) {
            out += p;
            out.push_back('.');
        }
        out += simple;
        return out;
    }

    [[nodiscard]] QualifiedName qualify_qn(const std::string& simple, SourceSpan sp) const {
        QualifiedName qn;
        qn.parts = prefix;
        qn.parts.push_back(simple);
        qn.span = sp;
        return qn;
    }
};

class ComponentFlattener {
public:
    explicit ComponentFlattener(const SouffleProgram& src) : src_(src) {}

    SouffleProgram flatten() {
        root_ = std::make_unique<CompScope>();
        for (const auto& c : src_.components) {
            root_->visible_comps[c.head.name] = &c;
        }
        for (const auto& t : src_.types) {
            root_->local_types.insert(t.name);
            if (t.kind == TypeDeclKind::Adt) {
                for (const auto& br : t.adt_branches) {
                    root_->local_adt_branches.insert(br.name);
                }
            }
        }
        for (const auto& r : src_.relations) {
            root_->local_rels.insert(r.name);
        }

        // Pass 1: instantiate all top-level .init trees
        for (const auto& init : src_.inits) {
            instantiate_init(root_.get(), init, {});
        }

        // Pass 2: emit flattened program
        SouffleProgram out;
        out.source_file = src_.source_file;
        out.pragmas = src_.pragmas;
        out.functors = src_.functors;
        for (const auto& lat : src_.lattices) {
            LatticeDecl ld;
            ld.name = lat.name;
            ld.annotations = lat.annotations;
            ld.span = lat.span;
            for (const auto& [op, ep] : lat.operators) {
                ld.operators.emplace_back(op, ep ? clone_expr(*ep) : nullptr);
            }
            out.lattices.push_back(std::move(ld));
        }

        // Top-level types & relations first
        for (const auto& t : src_.types) {
            add_type(out, rewrite_type_decl(root_.get(), t, {}));
        }
        for (const auto& r : src_.relations) {
            add_relation(out, rewrite_rel_decl(root_.get(), r, {}));
        }

        // Component-scoped types & relations (Pass 2a)
        for (const auto& sub_name : root_->sub_init_order) {
            emit_scope_decls(out, root_->sub_inits[sub_name].get());
        }

        // Top-level clauses & directives
        for (const auto& cl : src_.clauses) {
            out.clauses.push_back(rewrite_clause(root_.get(), cl, {}));
        }
        for (const auto& dir : src_.directives) {
            out.directives.push_back(rewrite_directive(root_.get(), dir));
        }

        // Component-scoped clauses & directives (Pass 2b)
        for (const auto& sub_name : root_->sub_init_order) {
            emit_scope_clauses_and_dirs(out, root_->sub_inits[sub_name].get());
        }

        // Convert deprecated inline qualifiers (.decl r(...) input/output/printsize) to Directives
        std::set<std::pair<DirectiveKind, std::string>> existing_dirs;
        for (const auto& d : out.directives) {
            existing_dirs.emplace(d.kind, d.relation.str());
        }
        for (const auto& r : out.relations) {
            auto maybe_add = [&](RelationQualifier q, DirectiveKind dk) {
                if (r.has_qualifier(q) && !existing_dirs.contains({dk, r.name})) {
                    Directive d;
                    d.kind = dk;
                    d.relation = split_qname(r.name, r.span);
                    d.span = r.span;
                    out.directives.push_back(std::move(d));
                    existing_dirs.emplace(dk, r.name);
                }
            };
            maybe_add(RelationQualifier::Input, DirectiveKind::Input);
            maybe_add(RelationQualifier::Output, DirectiveKind::Output);
            maybe_add(RelationQualifier::PrintSize, DirectiveKind::PrintSize);
        }

        return out;
    }

private:
    const SouffleProgram& src_;
    std::unique_ptr<CompScope> root_;
    std::unordered_set<std::string> emitted_types_;
    std::unordered_map<std::string, std::size_t> emitted_rel_idx_;

    static QualifiedName split_qname(const std::string& s, SourceSpan sp) {
        QualifiedName qn;
        qn.span = sp;
        std::size_t pos = 0;
        while (pos <= s.size()) {
            std::size_t dot = s.find('.', pos);
            if (dot == std::string::npos) {
                qn.parts.push_back(s.substr(pos));
                break;
            }
            qn.parts.push_back(s.substr(pos, dot - pos));
            pos = dot + 1;
        }
        return qn;
    }

    static bool is_primitive_type_name(std::string_view s) {
        return s == "number" || s == "unsigned" || s == "float" || s == "symbol";
    }

    const ComponentDecl* lookup_component(CompScope* sc, const std::string& name) const {
        for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
            auto it = cur->visible_comps.find(name);
            if (it != cur->visible_comps.end()) {
                return it->second;
            }
        }
        return nullptr;
    }

    QualifiedName substitute_type_ref(
        CompScope* sc,
        const QualifiedName& qn,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        if (qn.is_simple()) {
            auto it = subst.find(qn.simple());
            if (it != subst.end()) {
                return it->second;
            }
            if (is_primitive_type_name(qn.simple())) {
                return qn;
            }
        }
        return resolve_type_qn(sc, qn);
    }

    QualifiedName resolve_type_qn(CompScope* sc, const QualifiedName& qn) const {
        if (qn.empty()) return qn;
        if (qn.is_simple()) {
            const std::string& name = qn.simple();
            if (is_primitive_type_name(name)) return qn;
            for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
                if (cur->local_types.contains(name)) {
                    return cur->qualify_qn(name, qn.span);
                }
            }
            return qn;
        }
        // Qualified type: walk parent chain for first part in sub_inits
        for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
            CompScope* target = follow_sub_inits(cur, qn.parts, qn.parts.size() - 1);
            if (target && target->local_types.contains(qn.parts.back())) {
                return target->qualify_qn(qn.parts.back(), qn.span);
            }
        }
        return qn;
    }

    QualifiedName resolve_rel_qn(CompScope* sc, const QualifiedName& qn) const {
        if (qn.empty()) return qn;
        if (qn.is_simple()) {
            const std::string& name = qn.simple();
            for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
                if (cur->local_rels.contains(name)) {
                    return cur->qualify_qn(name, qn.span);
                }
            }
            return qn;
        }
        for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
            CompScope* target = follow_sub_inits(cur, qn.parts, qn.parts.size() - 1);
            if (target) {
                // Target may declare the rel locally, or resolve it in its scope
                if (target->local_rels.contains(qn.parts.back())) {
                    return target->qualify_qn(qn.parts.back(), qn.span);
                }
                return target->qualify_qn(qn.parts.back(), qn.span);
            }
        }
        return qn;
    }

    QualifiedName resolve_branch_qn(CompScope* sc, const QualifiedName& qn) const {
        if (qn.empty()) return qn;
        if (qn.is_simple()) {
            const std::string& name = qn.simple();
            for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
                if (cur->local_adt_branches.contains(name)) {
                    return cur->qualify_qn(name, qn.span);
                }
            }
            return qn;
        }
        for (CompScope* cur = sc; cur != nullptr; cur = cur->parent) {
            CompScope* target = follow_sub_inits(cur, qn.parts, qn.parts.size() - 1);
            if (target && target->local_adt_branches.contains(qn.parts.back())) {
                return target->qualify_qn(qn.parts.back(), qn.span);
            }
        }
        return qn;
    }

    static CompScope* follow_sub_inits(
        CompScope* start,
        const std::vector<std::string>& parts,
        std::size_t count) {
        CompScope* cur = start;
        for (std::size_t i = 0; i < count; ++i) {
            auto it = cur->sub_inits.find(parts[i]);
            if (it == cur->sub_inits.end()) return nullptr;
            cur = it->second.get();
        }
        return cur;
    }

    void instantiate_init(
        CompScope* parent,
        const ComponentInit& init,
        const std::unordered_map<std::string, QualifiedName>& parent_subst,
        int depth = 0) {
        if (depth > 32) {
            throw CompileError(init.span, "component instantiation depth limit exceeded for `" +
                                              init.instance_name + "`");
        }
        std::string comp_name = init.component_type.name;
        if (auto sit = parent_subst.find(comp_name); sit != parent_subst.end() && !sit->second.empty()) {
            comp_name = sit->second.simple();
        }
        const ComponentDecl* decl = lookup_component(parent, comp_name);
        if (!decl) {
            throw CompileError(init.span, "undefined component `" + comp_name + "`");
        }
        if (decl->head.type_params.size() != init.component_type.type_params.size()) {
            throw CompileError(
                init.span,
                "wrong number of type arguments for component `" + init.component_type.name + "`");
        }

        std::unordered_map<std::string, QualifiedName> subst;
        for (std::size_t i = 0; i < decl->head.type_params.size(); ++i) {
            const std::string& formal = decl->head.type_params[i].simple();
            subst[formal] = substitute_type_ref(parent, init.component_type.type_params[i], parent_subst);
        }

        CompScope* sub = nullptr;
        auto it = parent->sub_inits.find(init.instance_name);
        if (it == parent->sub_inits.end()) {
            auto sc = std::make_unique<CompScope>();
            sc->prefix = parent->prefix;
            sc->prefix.push_back(init.instance_name);
            sc->parent = parent;
            sub = sc.get();
            parent->sub_inits.emplace(init.instance_name, std::move(sc));
            parent->sub_init_order.push_back(init.instance_name);
        } else {
            sub = it->second.get();
        }

        populate_component(sub, decl, subst, {}, depth + 1);
    }

    void populate_component(
        CompScope* sc,
        const ComponentDecl* decl,
        const std::unordered_map<std::string, QualifiedName>& subst,
        const std::unordered_set<std::string>& overridden_from_child,
        int depth) {
        if (depth > 32) {
            throw CompileError(decl->span, "component inheritance depth limit exceeded for `" +
                                               decl->head.name + "`");
        }

        // Make nested components visible before processing bases/inits
        for (const auto& nc : decl->nested_components) {
            sc->visible_comps[nc.head.name] = &nc;
        }

        // Compute override set passed down to base components
        std::unordered_set<std::string> base_overrides = overridden_from_child;
        for (const auto& ov : decl->overrides) {
            base_overrides.insert(ov);
        }

        // First populate base components (left-to-right multiple inheritance)
        for (const auto& bref : decl->base_components) {
            std::string bname = bref.name;
            if (auto sit = subst.find(bname); sit != subst.end() && !sit->second.empty()) {
                bname = sit->second.simple();
            }
            const ComponentDecl* bdecl = lookup_component(sc, bname);
            if (!bdecl) {
                throw CompileError(bref.span, "undefined base component `" + bname + "`");
            }
            if (bdecl->head.type_params.size() != bref.type_params.size()) {
                throw CompileError(
                    bref.span,
                    "wrong number of type arguments for base component `" + bref.name + "`");
            }
            std::unordered_map<std::string, QualifiedName> bsubst;
            for (std::size_t i = 0; i < bdecl->head.type_params.size(); ++i) {
                const std::string& formal = bdecl->head.type_params[i].simple();
                bsubst[formal] = substitute_type_ref(sc, bref.type_params[i], subst);
            }
            populate_component(sc, bdecl, bsubst, base_overrides, depth + 1);
        }

        // Register this component's own types & relations in `sc`
        for (const auto& t : decl->types) {
            sc->local_types.insert(t.name);
            if (t.kind == TypeDeclKind::Adt) {
                for (const auto& br : t.adt_branches) {
                    sc->local_adt_branches.insert(br.name);
                }
            }
        }
        for (const auto& r : decl->relations) {
            sc->local_rels.insert(r.name);
        }

        // Record this layer for Pass 2 emission
        sc->layers.push_back(CompScope::Layer{decl, subst, overridden_from_child});

        // Instantiate nested `.init`s (with empty overrides: comp-override2 semantics!)
        for (const auto& init : decl->inits) {
            instantiate_init(sc, init, subst, depth + 1);
        }
    }

    void add_type(SouffleProgram& out, TypeDecl td) {
        if (emitted_types_.insert(td.name).second) {
            out.types.push_back(std::move(td));
        }
    }

    void add_relation(SouffleProgram& out, RelationDecl rd) {
        auto it = emitted_rel_idx_.find(rd.name);
        if (it == emitted_rel_idx_.end()) {
            emitted_rel_idx_[rd.name] = out.relations.size();
            out.relations.push_back(std::move(rd));
        } else {
            // Merge qualifiers/repr/choice-domains if redeclared via inheritance
            auto& existing = out.relations[it->second];
            for (auto q : rd.qualifiers) {
                if (!existing.has_qualifier(q)) existing.qualifiers.push_back(q);
            }
            if (existing.repr == RelationRepr::Default && rd.repr != RelationRepr::Default) {
                existing.repr = rd.repr;
            }
            if (existing.choice_domains.empty() && !rd.choice_domains.empty()) {
                existing.choice_domains = rd.choice_domains;
            }
        }
    }

    TypeDecl rewrite_type_decl(
        CompScope* sc,
        const TypeDecl& t,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        TypeDecl out = t;
        out.name = sc->qualify(t.name);
        if (!out.base_type.empty()) {
            out.base_type = substitute_type_ref(sc, out.base_type, subst);
        }
        for (auto& u : out.union_types) {
            u = substitute_type_ref(sc, u, subst);
        }
        for (auto& f : out.record_fields) {
            f.type = substitute_type_ref(sc, f.type, subst);
        }
        for (auto& br : out.adt_branches) {
            br.name = sc->qualify(br.name);
            for (auto& f : br.fields) {
                f.type = substitute_type_ref(sc, f.type, subst);
            }
        }
        return out;
    }

    RelationDecl rewrite_rel_decl(
        CompScope* sc,
        const RelationDecl& r,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        RelationDecl out = r;
        out.name = sc->qualify(r.name);
        for (auto& a : out.attributes) {
            a.type = substitute_type_ref(sc, a.type, subst);
        }
        if (out.debug_delta_of.has_value()) {
            out.debug_delta_of = resolve_rel_qn(sc, *out.debug_delta_of);
        }
        return out;
    }

    ExprPtr rewrite_expr(
        CompScope* sc,
        const Expr& e,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        auto out = std::make_unique<Expr>();
        out->span = e.span;
        out->node = std::visit(
            [&](const auto& n) -> ExprVariant {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, VarExpr> || std::is_same_v<T, WildcardExpr> ||
                              std::is_same_v<T, IntLitExpr> || std::is_same_v<T, UintLitExpr> ||
                              std::is_same_v<T, FloatLitExpr> || std::is_same_v<T, StringLitExpr> ||
                              std::is_same_v<T, NilExpr> || std::is_same_v<T, CounterExpr> ||
                              std::is_same_v<T, IterationCounterExpr>) {
                    return n;
                } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                    return UnaryExpr{n.op, n.operand ? rewrite_expr(sc, *n.operand, subst) : nullptr};
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    return BinaryExpr{n.op,
                                      n.lhs ? rewrite_expr(sc, *n.lhs, subst) : nullptr,
                                      n.rhs ? rewrite_expr(sc, *n.rhs, subst) : nullptr};
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr>) {
                    std::vector<ExprPtr> args;
                    args.reserve(n.args.size());
                    for (const auto& a : n.args) args.push_back(a ? rewrite_expr(sc, *a, subst) : nullptr);
                    return IntrinsicFunctorExpr{n.name, std::move(args)};
                } else if constexpr (std::is_same_v<T, UserFunctorExpr>) {
                    std::vector<ExprPtr> args;
                    args.reserve(n.args.size());
                    for (const auto& a : n.args) args.push_back(a ? rewrite_expr(sc, *a, subst) : nullptr);
                    return UserFunctorExpr{n.name, std::move(args)};
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    return TypeCastExpr{
                        n.expr ? rewrite_expr(sc, *n.expr, subst) : nullptr,
                        substitute_type_ref(sc, n.target_type, subst)};
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    std::vector<ExprPtr> fs;
                    fs.reserve(n.fields.size());
                    for (const auto& f : n.fields) fs.push_back(f ? rewrite_expr(sc, *f, subst) : nullptr);
                    return RecordInitExpr{std::move(fs)};
                } else if constexpr (std::is_same_v<T, BranchInitExpr>) {
                    std::vector<ExprPtr> args;
                    args.reserve(n.args.size());
                    for (const auto& a : n.args) args.push_back(a ? rewrite_expr(sc, *a, subst) : nullptr);
                    return BranchInitExpr{resolve_branch_qn(sc, n.branch), std::move(args)};
                } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                    std::vector<BodyLiteral> body;
                    body.reserve(n.body.size());
                    for (const auto& lit : n.body) body.push_back(rewrite_literal(sc, lit, subst));
                    return AggregateExpr{
                        n.op,
                        n.target_expr ? rewrite_expr(sc, *n.target_expr, subst) : nullptr,
                        std::move(body)};
                } else if constexpr (std::is_same_v<T, UserAggregateExpr>) {
                    std::vector<BodyLiteral> body;
                    body.reserve(n.body.size());
                    for (const auto& lit : n.body) body.push_back(rewrite_literal(sc, lit, subst));
                    return UserAggregateExpr{
                        n.name,
                        n.init_expr ? rewrite_expr(sc, *n.init_expr, subst) : nullptr,
                        n.target_expr ? rewrite_expr(sc, *n.target_expr, subst) : nullptr,
                        std::move(body)};
                }
            },
            e.node);
        return out;
    }

    Atom rewrite_atom(
        CompScope* sc,
        const Atom& a,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        Atom out;
        out.rel = resolve_rel_qn(sc, a.rel);
        out.args.reserve(a.args.size());
        for (const auto& arg : a.args) {
            out.args.push_back(arg ? rewrite_expr(sc, *arg, subst) : nullptr);
        }
        out.annotations = a.annotations;
        out.span = a.span;
        return out;
    }

    BodyLiteral rewrite_literal(
        CompScope* sc,
        const BodyLiteral& lit,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        BodyLiteral out;
        out.span = lit.span;
        out.node = std::visit(
            [&](const auto& n) -> BodyLiteralVariant {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, Atom>) {
                    return rewrite_atom(sc, n, subst);
                } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                    return BinaryConstraint{
                        n.op,
                        n.lhs ? rewrite_expr(sc, *n.lhs, subst) : nullptr,
                        n.rhs ? rewrite_expr(sc, *n.rhs, subst) : nullptr,
                        n.span};
                } else if constexpr (std::is_same_v<T, BooleanConstraint>) {
                    return n;
                } else if constexpr (std::is_same_v<T, NegationLit>) {
                    return NegationLit{
                        n.inner ? std::make_unique<BodyLiteral>(rewrite_literal(sc, *n.inner, subst))
                                : nullptr,
                        n.span};
                } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                    DisjunctionLit d;
                    d.span = n.span;
                    d.branches.reserve(n.branches.size());
                    for (const auto& br : n.branches) {
                        std::vector<BodyLiteral> rbr;
                        rbr.reserve(br.size());
                        for (const auto& bl : br) rbr.push_back(rewrite_literal(sc, bl, subst));
                        d.branches.push_back(std::move(rbr));
                    }
                    return d;
                }
            },
            lit.node);
        return out;
    }

    Clause rewrite_clause(
        CompScope* sc,
        const Clause& cl,
        const std::unordered_map<std::string, QualifiedName>& subst) const {
        Clause out;
        out.is_subsumptive = cl.is_subsumptive;
        out.plan = cl.plan;
        out.annotations = cl.annotations;
        out.span = cl.span;
        for (const auto& h : cl.heads) {
            out.heads.push_back(rewrite_atom(sc, h, subst));
        }
        if (cl.subsumed_head) out.subsumed_head = rewrite_atom(sc, *cl.subsumed_head, subst);
        if (cl.subsuming_head) out.subsuming_head = rewrite_atom(sc, *cl.subsuming_head, subst);
        out.body.reserve(cl.body.size());
        for (const auto& lit : cl.body) {
            out.body.push_back(rewrite_literal(sc, lit, subst));
        }
        return out;
    }

    Directive rewrite_directive(CompScope* sc, const Directive& dir) const {
        Directive out = dir;
        out.relation = resolve_rel_qn(sc, dir.relation);
        return out;
    }

    void emit_scope_decls(SouffleProgram& out, CompScope* sc) {
        for (const auto& layer : sc->layers) {
            for (const auto& t : layer.decl->types) {
                add_type(out, rewrite_type_decl(sc, t, layer.type_subst));
            }
            for (const auto& r : layer.decl->relations) {
                add_relation(out, rewrite_rel_decl(sc, r, layer.type_subst));
            }
        }
        for (const auto& sub_name : sc->sub_init_order) {
            emit_scope_decls(out, sc->sub_inits[sub_name].get());
        }
    }

    void emit_scope_clauses_and_dirs(SouffleProgram& out, CompScope* sc) {
        for (const auto& layer : sc->layers) {
            for (const auto& cl : layer.decl->clauses) {
                if (cl.is_subsumptive) {
                    if (cl.subsumed_head && cl.subsumed_head->rel.is_simple() &&
                        layer.overridden_rels.contains(cl.subsumed_head->rel.simple())) {
                        continue;
                    }
                    out.clauses.push_back(rewrite_clause(sc, cl, layer.type_subst));
                } else {
                    // Filter out heads overridden by derived component
                    Clause filtered = rewrite_clause(sc, cl, layer.type_subst);
                    std::vector<Atom> kept_heads;
                    for (std::size_t i = 0; i < cl.heads.size(); ++i) {
                        const auto& orig_h = cl.heads[i];
                        if (orig_h.rel.is_simple() &&
                            layer.overridden_rels.contains(orig_h.rel.simple())) {
                            continue;
                        }
                        kept_heads.push_back(std::move(filtered.heads[i]));
                    }
                    if (!kept_heads.empty()) {
                        filtered.heads = std::move(kept_heads);
                        out.clauses.push_back(std::move(filtered));
                    }
                }
            }
            for (const auto& dir : layer.decl->directives) {
                out.directives.push_back(rewrite_directive(sc, dir));
            }
        }
        for (const auto& sub_name : sc->sub_init_order) {
            emit_scope_clauses_and_dirs(out, sc->sub_inits[sub_name].get());
        }
    }
};

// ============================================================================
// Stage 2: Type System Resolution & SemType Representation
// ============================================================================

enum class BaseType : uint8_t {
    Unknown = 0,
    Signed,
    Unsigned,
    Float,
    Symbol,
    Record,
    Adt,
};

struct SemType {
    BaseType base = BaseType::Unknown;
    std::string type_name;
    std::vector<SemType> anon_record_fields;

    [[nodiscard]] bool known() const noexcept { return base != BaseType::Unknown; }
    [[nodiscard]] std::string cpp_type() const {
        switch (base) {
            case BaseType::Unsigned: return "uint32_t";
            case BaseType::Float: return "float";
            case BaseType::Signed:
            case BaseType::Symbol:
            case BaseType::Record:
            case BaseType::Adt:
            case BaseType::Unknown:
            default:
                return "int32_t";
        }
    }
};

struct ResolvedTypeInfo {
    std::string name;
    BaseType base = BaseType::Symbol;
    std::vector<std::string> record_fields;
    struct AdtBranch {
        std::string name; // canonical (possibly component-prefixed)
        std::string display_name; // unqualified display name for $Branch formatting
        int32_t tag = 0;
        std::vector<std::string> field_types;
    };
    std::vector<AdtBranch> adt_branches;
};

struct BranchLookupEntry {
    std::string adt_type;
    std::string canonical_name;
    int32_t tag = 0;
    std::vector<std::string> field_types;
};

class TypeEnv {
public:
    void build(const SouffleProgram& prog) {
        // Register built-in primitives
        types_["number"] = ResolvedTypeInfo{"number", BaseType::Signed, {}, {}};
        types_["unsigned"] = ResolvedTypeInfo{"unsigned", BaseType::Unsigned, {}, {}};
        types_["float"] = ResolvedTypeInfo{"float", BaseType::Float, {}, {}};
        types_["symbol"] = ResolvedTypeInfo{"symbol", BaseType::Symbol, {}, {}};

        for (const auto& td : prog.types) {
            decl_map_[td.name] = &td;
            decl_order_.push_back(td.name);
        }

        // Resolve all declared types (with cycle guard)
        for (const auto& name : decl_order_) {
            std::unordered_set<std::string> visiting;
            (void)resolve_type_impl(name, visiting);
        }

        // Register ADT branches (both canonical name and unambiguous simple suffix)
        std::unordered_map<std::string, int> simple_counts;
        for (const auto& name : decl_order_) {
            const auto& info = types_.at(name);
            if (info.base != BaseType::Adt) continue;
            for (const auto& br : info.adt_branches) {
                BranchLookupEntry ent{name, br.name, br.tag, br.field_types};
                branches_[br.name] = ent;
                simple_counts[br.display_name]++;
            }
        }
        for (const auto& name : decl_order_) {
            const auto& info = types_.at(name);
            if (info.base != BaseType::Adt) continue;
            for (const auto& br : info.adt_branches) {
                if (simple_counts[br.display_name] == 1 && !branches_.contains(br.display_name)) {
                    branches_[br.display_name] =
                        BranchLookupEntry{name, br.name, br.tag, br.field_types};
                }
            }
        }
    }

    [[nodiscard]] SemType sem_type_of(const std::string& type_name) const {
        auto it = types_.find(type_name);
        if (it != types_.end()) {
            return SemType{it->second.base, it->second.name, {}};
        }
        if (type_name == "number") return SemType{BaseType::Signed, "number", {}};
        if (type_name == "unsigned") return SemType{BaseType::Unsigned, "unsigned", {}};
        if (type_name == "float") return SemType{BaseType::Float, "float", {}};
        return SemType{BaseType::Symbol, type_name.empty() ? "symbol" : type_name, {}};
    }

    [[nodiscard]] const ResolvedTypeInfo* find_type(const std::string& name) const {
        auto it = types_.find(name);
        return (it == types_.end()) ? nullptr : &it->second;
    }

    [[nodiscard]] const BranchLookupEntry* find_branch(const QualifiedName& qn) const {
        std::string full = qn.str();
        if (auto it = branches_.find(full); it != branches_.end()) return &it->second;
        if (!qn.empty()) {
            if (auto it = branches_.find(qn.simple()); it != branches_.end()) return &it->second;
        }
        return nullptr;
    }

    [[nodiscard]] const std::vector<std::string>& decl_order() const noexcept { return decl_order_; }

private:
    std::unordered_map<std::string, const TypeDecl*> decl_map_;
    std::vector<std::string> decl_order_;
    std::unordered_map<std::string, ResolvedTypeInfo> types_;
    std::unordered_map<std::string, BranchLookupEntry> branches_;
    int32_t next_branch_tag_ = 0;

    static std::string last_component(const std::string& s) {
        auto pos = s.rfind('.');
        return (pos == std::string::npos) ? s : s.substr(pos + 1);
    }

    const ResolvedTypeInfo& resolve_type_impl(
        const std::string& name,
        std::unordered_set<std::string>& visiting) {
        if (auto it = types_.find(name); it != types_.end()) {
            return it->second;
        }
        auto dit = decl_map_.find(name);
        if (dit == decl_map_.end() || visiting.contains(name)) {
            static const ResolvedTypeInfo kFallback{"symbol", BaseType::Symbol, {}, {}};
            return kFallback;
        }
        visiting.insert(name);
        const TypeDecl* td = dit->second;
        ResolvedTypeInfo info;
        info.name = name;

        switch (td->kind) {
            case TypeDeclKind::Subset:
            case TypeDeclKind::Alias: {
                if (td->base_type.empty()) {
                    info.base = BaseType::Symbol;
                } else {
                    const auto& base_info = resolve_type_impl(td->base_type.str(), visiting);
                    info.base = base_info.base;
                    info.record_fields = base_info.record_fields;
                    info.adt_branches = base_info.adt_branches;
                }
                break;
            }
            case TypeDeclKind::Union: {
                info.base = BaseType::Symbol;
                for (const auto& ut : td->union_types) {
                    const auto& ui = resolve_type_impl(ut.str(), visiting);
                    if (ui.base != BaseType::Unknown) {
                        info.base = ui.base;
                        if (ui.base == BaseType::Record) info.record_fields = ui.record_fields;
                        if (ui.base == BaseType::Adt) info.adt_branches = ui.adt_branches;
                        break;
                    }
                }
                break;
            }
            case TypeDeclKind::Record: {
                info.base = BaseType::Record;
                for (const auto& f : td->record_fields) {
                    info.record_fields.push_back(f.type.str());
                }
                break;
            }
            case TypeDeclKind::Adt: {
                info.base = BaseType::Adt;
                for (const auto& br : td->adt_branches) {
                    ResolvedTypeInfo::AdtBranch ab;
                    ab.name = br.name;
                    ab.display_name = last_component(br.name);
                    ab.tag = next_branch_tag_++;
                    for (const auto& f : br.fields) {
                        ab.field_types.push_back(f.type.str());
                    }
                    info.adt_branches.push_back(std::move(ab));
                }
                break;
            }
        }

        visiting.erase(name);
        auto [ins_it, _] = types_.emplace(name, std::move(info));
        return ins_it->second;
    }
};

// ============================================================================
// AST Traversal & Alpha-Renaming Helpers (for Inlining & Aggregates)
// ============================================================================

void collect_vars_in_expr(const Expr& e, std::unordered_set<std::string>& out, bool enter_agg = false);
void collect_vars_in_literal(const BodyLiteral& lit, std::unordered_set<std::string>& out, bool enter_agg = false);

void collect_vars_in_expr(const Expr& e, std::unordered_set<std::string>& out, bool enter_agg) {
    std::visit(
        [&](const auto& n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, VarExpr>) {
                out.insert(n.name);
            } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                if (n.operand) collect_vars_in_expr(*n.operand, out, enter_agg);
            } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                if (n.lhs) collect_vars_in_expr(*n.lhs, out, enter_agg);
                if (n.rhs) collect_vars_in_expr(*n.rhs, out, enter_agg);
            } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                 std::is_same_v<T, UserFunctorExpr> ||
                                 std::is_same_v<T, BranchInitExpr>) {
                for (const auto& a : n.args) {
                    if (a) collect_vars_in_expr(*a, out, enter_agg);
                }
            } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                for (const auto& f : n.fields) {
                    if (f) collect_vars_in_expr(*f, out, enter_agg);
                }
            } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                if (n.expr) collect_vars_in_expr(*n.expr, out, enter_agg);
            } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                if (enter_agg) {
                    if (n.target_expr) collect_vars_in_expr(*n.target_expr, out, true);
                    for (const auto& bl : n.body) collect_vars_in_literal(bl, out, true);
                }
            } else if constexpr (std::is_same_v<T, UserAggregateExpr>) {
                if (enter_agg) {
                    if (n.init_expr) collect_vars_in_expr(*n.init_expr, out, true);
                    if (n.target_expr) collect_vars_in_expr(*n.target_expr, out, true);
                    for (const auto& bl : n.body) collect_vars_in_literal(bl, out, true);
                }
            }
        },
        e.node);
}

void collect_vars_in_literal(const BodyLiteral& lit, std::unordered_set<std::string>& out, bool enter_agg) {
    std::visit(
        [&](const auto& n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, Atom>) {
                for (const auto& a : n.args) {
                    if (a) collect_vars_in_expr(*a, out, enter_agg);
                }
            } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                if (n.lhs) collect_vars_in_expr(*n.lhs, out, enter_agg);
                if (n.rhs) collect_vars_in_expr(*n.rhs, out, enter_agg);
            } else if constexpr (std::is_same_v<T, NegationLit>) {
                if (n.inner) collect_vars_in_literal(*n.inner, out, enter_agg);
            } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                for (const auto& br : n.branches) {
                    for (const auto& bl : br) collect_vars_in_literal(bl, out, enter_agg);
                }
            }
        },
        lit.node);
}

void rename_vars_expr(Expr& e, const std::unordered_map<std::string, std::string>& map);
void rename_vars_literal(BodyLiteral& lit, const std::unordered_map<std::string, std::string>& map);

void rename_vars_expr(Expr& e, const std::unordered_map<std::string, std::string>& map) {
    std::visit(
        [&](auto& n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, VarExpr>) {
                if (auto it = map.find(n.name); it != map.end()) n.name = it->second;
            } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                if (n.operand) rename_vars_expr(*n.operand, map);
            } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                if (n.lhs) rename_vars_expr(*n.lhs, map);
                if (n.rhs) rename_vars_expr(*n.rhs, map);
            } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                 std::is_same_v<T, UserFunctorExpr> ||
                                 std::is_same_v<T, BranchInitExpr>) {
                for (auto& a : n.args) {
                    if (a) rename_vars_expr(*a, map);
                }
            } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                for (auto& f : n.fields) {
                    if (f) rename_vars_expr(*f, map);
                }
            } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                if (n.expr) rename_vars_expr(*n.expr, map);
            } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                if (n.target_expr) rename_vars_expr(*n.target_expr, map);
                for (auto& bl : n.body) rename_vars_literal(bl, map);
            } else if constexpr (std::is_same_v<T, UserAggregateExpr>) {
                if (n.init_expr) rename_vars_expr(*n.init_expr, map);
                if (n.target_expr) rename_vars_expr(*n.target_expr, map);
                for (auto& bl : n.body) rename_vars_literal(bl, map);
            }
        },
        e.node);
}

void rename_vars_literal(BodyLiteral& lit, const std::unordered_map<std::string, std::string>& map) {
    std::visit(
        [&](auto& n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, Atom>) {
                for (auto& a : n.args) {
                    if (a) rename_vars_expr(*a, map);
                }
            } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                if (n.lhs) rename_vars_expr(*n.lhs, map);
                if (n.rhs) rename_vars_expr(*n.rhs, map);
            } else if constexpr (std::is_same_v<T, NegationLit>) {
                if (n.inner) rename_vars_literal(*n.inner, map);
            } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                for (auto& br : n.branches) {
                    for (auto& bl : br) rename_vars_literal(bl, map);
                }
            }
        },
        lit.node);
}

void rewrite_rel_in_literal(
    BodyLiteral& lit,
    const std::string& from_rel,
    const std::string& to_rel);

void rewrite_rel_in_expr(Expr& e, const std::string& from_rel, const std::string& to_rel) {
    std::visit(
        [&](auto& n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, UnaryExpr>) {
                if (n.operand) rewrite_rel_in_expr(*n.operand, from_rel, to_rel);
            } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                if (n.lhs) rewrite_rel_in_expr(*n.lhs, from_rel, to_rel);
                if (n.rhs) rewrite_rel_in_expr(*n.rhs, from_rel, to_rel);
            } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                 std::is_same_v<T, UserFunctorExpr> ||
                                 std::is_same_v<T, BranchInitExpr>) {
                for (auto& a : n.args) {
                    if (a) rewrite_rel_in_expr(*a, from_rel, to_rel);
                }
            } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                for (auto& f : n.fields) {
                    if (f) rewrite_rel_in_expr(*f, from_rel, to_rel);
                }
            } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                if (n.expr) rewrite_rel_in_expr(*n.expr, from_rel, to_rel);
            } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                if (n.target_expr) rewrite_rel_in_expr(*n.target_expr, from_rel, to_rel);
                for (auto& bl : n.body) rewrite_rel_in_literal(bl, from_rel, to_rel);
            } else if constexpr (std::is_same_v<T, UserAggregateExpr>) {
                if (n.init_expr) rewrite_rel_in_expr(*n.init_expr, from_rel, to_rel);
                if (n.target_expr) rewrite_rel_in_expr(*n.target_expr, from_rel, to_rel);
                for (auto& bl : n.body) rewrite_rel_in_literal(bl, from_rel, to_rel);
            }
        },
        e.node);
}

void rewrite_rel_in_literal(BodyLiteral& lit, const std::string& from_rel, const std::string& to_rel) {
    std::visit(
        [&](auto& n) {
            using T = std::decay_t<decltype(n)>;
            if constexpr (std::is_same_v<T, Atom>) {
                if (n.rel.str() == from_rel) {
                    n.rel.parts = {to_rel};
                }
                for (auto& a : n.args) {
                    if (a) rewrite_rel_in_expr(*a, from_rel, to_rel);
                }
            } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                if (n.lhs) rewrite_rel_in_expr(*n.lhs, from_rel, to_rel);
                if (n.rhs) rewrite_rel_in_expr(*n.rhs, from_rel, to_rel);
            } else if constexpr (std::is_same_v<T, NegationLit>) {
                if (n.inner) rewrite_rel_in_literal(*n.inner, from_rel, to_rel);
            } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                for (auto& br : n.branches) {
                    for (auto& bl : br) rewrite_rel_in_literal(bl, from_rel, to_rel);
                }
            }
        },
        lit.node);
}

// ============================================================================
// Stage 3: Inline Relation Expansion
// ============================================================================

class InlineExpander {
public:
    void run(SouffleProgram& prog) {
        std::unordered_set<std::string> inline_rels;
        std::unordered_map<std::string, const RelationDecl*> rel_decls;
        for (const auto& r : prog.relations) {
            rel_decls[r.name] = &r;
            if (r.has_qualifier(RelationQualifier::Inline)) {
                inline_rels.insert(r.name);
            }
        }
        if (inline_rels.empty()) return;

        // Collect DNF rules for every inline relation
        struct InlineRule {
            Atom head;
            std::vector<BodyLiteral> body;
            SourceSpan span;
        };
        std::unordered_map<std::string, std::vector<InlineRule>> inline_rules;
        std::vector<Clause> non_inline_clauses;

        for (const auto& cl : prog.clauses) {
            if (cl.is_subsumptive) {
                non_inline_clauses.push_back(clone_clause(cl));
                continue;
            }
            bool any_non_inline = false;
            for (const auto& h : cl.heads) {
                std::string rname = h.rel.str();
                if (inline_rels.contains(rname)) {
                    auto dnfs = expand_body_to_dnf(cl.body);
                    for (auto& conj : dnfs) {
                        inline_rules[rname].push_back(InlineRule{clone_atom(h), std::move(conj), cl.span});
                    }
                } else {
                    any_non_inline = true;
                }
            }
            if (any_non_inline) {
                Clause kept = clone_clause(cl);
                kept.heads.erase(
                    std::remove_if(kept.heads.begin(), kept.heads.end(),
                                   [&](const Atom& h) { return inline_rels.contains(h.rel.str()); }),
                    kept.heads.end());
                non_inline_clauses.push_back(std::move(kept));
            }
        }

        // Helper: check if an inline relation's rules are purely fact/constraint-only (safe for De Morgan negation)
        auto is_pure_constraint_inline = [&](const std::string& rname) -> bool {
            auto it = inline_rules.find(rname);
            if (it == inline_rules.end()) return true;
            for (const auto& ir : it->second) {
                std::unordered_set<std::string> head_vars;
                for (const auto& a : ir.head.args) {
                    if (a) collect_vars_in_expr(*a, head_vars, false);
                }
                for (const auto& lit : ir.body) {
                    if (std::holds_alternative<Atom>(lit.node) ||
                        std::holds_alternative<NegationLit>(lit.node)) {
                        return false;
                    }
                    std::unordered_set<std::string> lvars;
                    collect_vars_in_literal(lit, lvars, true);
                    for (const auto& v : lvars) {
                        if (!head_vars.contains(v)) return false;
                    }
                }
            }
            return true;
        };

        std::unordered_set<std::string> materialized_neg_rels;

        std::function<std::vector<std::vector<BodyLiteral>>(const std::vector<BodyLiteral>&, int)>
            expand_body;

        expand_body = [&](const std::vector<BodyLiteral>& body, int depth)
            -> std::vector<std::vector<BodyLiteral>> {
            if (depth > 48) {
                throw CompileError(SourceSpan{}, "inline relation expansion recursion depth limit exceeded");
            }
            auto dnfs = expand_body_to_dnf(body);
            std::vector<std::vector<BodyLiteral>> result;

            for (auto& conj : dnfs) {
                // Expand inside any nested aggregate bodies first
                for (auto& lit : conj) {
                    expand_aggs_in_literal(lit, expand_body, depth + 1);
                }

                // Find first literal referencing an inline relation
                std::size_t inl_pos = conj.size();
                bool is_neg = false;
                for (std::size_t i = 0; i < conj.size(); ++i) {
                    if (const auto* a = std::get_if<Atom>(&conj[i].node)) {
                        if (inline_rels.contains(a->rel.str())) {
                            inl_pos = i;
                            is_neg = false;
                            break;
                        }
                    } else if (const auto* neg = std::get_if<NegationLit>(&conj[i].node)) {
                        if (neg->inner) {
                            if (const auto* na = std::get_if<Atom>(&neg->inner->node)) {
                                if (inline_rels.contains(na->rel.str())) {
                                    inl_pos = i;
                                    is_neg = true;
                                    break;
                                }
                            }
                        }
                    }
                }

                if (inl_pos == conj.size()) {
                    result.push_back(std::move(conj));
                    continue;
                }

                if (!is_neg) {
                    const Atom& call = std::get<Atom>(conj[inl_pos].node);
                    const std::string rname = call.rel.str();
                    auto rit = inline_rules.find(rname);
                    if (rit == inline_rules.end() || rit->second.empty()) {
                        // Empty inline relation => branch is unsatisfiable
                        continue;
                    }
                    for (const auto& ir : rit->second) {
                        if (ir.head.args.size() != call.args.size()) {
                            throw CompileError(call.span, "arity mismatch calling inline relation `" + rname + "`");
                        }
                        // Alpha-rename all vars in ir
                        std::unordered_set<std::string> rvars;
                        for (const auto& ha : ir.head.args) {
                            if (ha) collect_vars_in_expr(*ha, rvars, true);
                        }
                        for (const auto& bl : ir.body) {
                            collect_vars_in_literal(bl, rvars, true);
                        }
                        const int uid = counter_++;
                        std::unordered_map<std::string, std::string> rmap;
                        for (const auto& v : rvars) {
                            rmap[v] = "__inl_" + std::to_string(uid) + "_" + v;
                        }

                        std::vector<BodyLiteral> next_conj;
                        next_conj.reserve(conj.size() + ir.body.size() + call.args.size());
                        for (std::size_t i = 0; i < conj.size(); ++i) {
                            if (i != inl_pos) next_conj.push_back(clone_literal(conj[i]));
                        }
                        for (std::size_t a = 0; a < call.args.size(); ++a) {
                            if (!call.args[a] || !ir.head.args[a]) continue;
                            if (std::holds_alternative<WildcardExpr>(call.args[a]->node) ||
                                std::holds_alternative<WildcardExpr>(ir.head.args[a]->node)) {
                                continue;
                            }
                            ExprPtr h_renamed = clone_expr(*ir.head.args[a]);
                            rename_vars_expr(*h_renamed, rmap);
                            next_conj.push_back(BodyLiteral{
                                BinaryConstraint{
                                    BinaryConstraintOp::Eq,
                                    clone_expr(*call.args[a]),
                                    std::move(h_renamed),
                                    call.span},
                                call.span});
                        }
                        for (const auto& bl : ir.body) {
                            BodyLiteral cbl = clone_literal(bl);
                            rename_vars_literal(cbl, rmap);
                            next_conj.push_back(std::move(cbl));
                        }
                        auto sub = expand_body(next_conj, depth + 1);
                        for (auto& sc : sub) result.push_back(std::move(sc));
                    }
                } else {
                    // Negated inline relation: !r(args...)
                    const Atom& call = std::get<Atom>(std::get<NegationLit>(conj[inl_pos].node).inner->node);
                    const std::string rname = call.rel.str();
                    auto rit = inline_rules.find(rname);
                    if (rit == inline_rules.end() || rit->second.empty()) {
                        // !empty(...) is always true
                        std::vector<BodyLiteral> next_conj;
                        for (std::size_t i = 0; i < conj.size(); ++i) {
                            if (i != inl_pos) next_conj.push_back(clone_literal(conj[i]));
                        }
                        auto sub = expand_body(next_conj, depth + 1);
                        for (auto& sc : sub) result.push_back(std::move(sc));
                        continue;
                    }

                    if (is_pure_constraint_inline(rname)) {
                        // De Morgan: !(R1 \/ R2 \/ ...) = (!R1) /\ (!R2) /\ ...
                        std::vector<BodyLiteral> next_conj;
                        for (std::size_t i = 0; i < conj.size(); ++i) {
                            if (i != inl_pos) next_conj.push_back(clone_literal(conj[i]));
                        }
                        for (const auto& ir : rit->second) {
                            // Map each head variable -> corresponding call argument
                            std::unordered_map<std::string, const Expr*> head_var_bind;
                            std::vector<BodyLiteral> rule_conds;
                            bool can_subst = true;
                            for (std::size_t a = 0; a < call.args.size(); ++a) {
                                if (!call.args[a] || !ir.head.args[a]) continue;
                                if (std::holds_alternative<WildcardExpr>(ir.head.args[a]->node)) continue;
                                if (const auto* hv = std::get_if<VarExpr>(&ir.head.args[a]->node)) {
                                    auto bit = head_var_bind.find(hv->name);
                                    if (bit == head_var_bind.end()) {
                                        head_var_bind[hv->name] = call.args[a].get();
                                    } else {
                                        rule_conds.push_back(BodyLiteral{
                                            BinaryConstraint{
                                                BinaryConstraintOp::Eq,
                                                clone_expr(*bit->second),
                                                clone_expr(*call.args[a]),
                                                call.span},
                                            call.span});
                                    }
                                } else {
                                    if (std::holds_alternative<WildcardExpr>(call.args[a]->node)) {
                                        can_subst = false;
                                        break;
                                    }
                                    rule_conds.push_back(BodyLiteral{
                                        BinaryConstraint{
                                            BinaryConstraintOp::Eq,
                                            clone_expr(*call.args[a]),
                                            clone_expr(*ir.head.args[a]),
                                            call.span},
                                        call.span});
                                }
                            }
                            if (!can_subst) {
                                // Fallback: materialize
                                materialized_neg_rels.insert(rname);
                                Atom mat_call = clone_atom(call);
                                mat_call.rel.parts = {"__mat_inl_" + sanitize_ident_chars(rname)};
                                BodyLiteral inner{std::move(mat_call), call.span};
                                next_conj.clear();
                                for (std::size_t i = 0; i < conj.size(); ++i) {
                                    if (i == inl_pos) {
                                        next_conj.push_back(BodyLiteral{
                                            NegationLit{std::make_unique<BodyLiteral>(std::move(inner)), call.span},
                                            call.span});
                                    } else {
                                        next_conj.push_back(clone_literal(conj[i]));
                                    }
                                }
                                break;
                            }
                            for (const auto& bl : ir.body) {
                                BodyLiteral cbl = clone_literal(bl);
                                subst_vars_with_exprs_literal(cbl, head_var_bind);
                                rule_conds.push_back(std::move(cbl));
                            }
                            // Replace any head vars in rule_conds (from RHS of Eq)
                            for (auto& rc : rule_conds) {
                                subst_vars_with_exprs_literal(rc, head_var_bind);
                            }
                            if (rule_conds.empty()) {
                                // Rule holds unconditionally -> !r is false!
                                next_conj.push_back(BodyLiteral{BooleanConstraint{false, call.span}, call.span});
                            } else {
                                DisjunctionLit neg_rule;
                                neg_rule.span = call.span;
                                for (const auto& rc : rule_conds) {
                                    BodyLiteral nrc = detail_dnf::negate_flat_literal(rc);
                                    std::vector<BodyLiteral> br;
                                    br.push_back(std::move(nrc));
                                    neg_rule.branches.push_back(std::move(br));
                                }
                                next_conj.push_back(BodyLiteral{std::move(neg_rule), call.span});
                            }
                        }
                        auto sub = expand_body(next_conj, depth + 1);
                        for (auto& sc : sub) result.push_back(std::move(sc));
                    } else {
                        // Materialize this inline relation for negation
                        materialized_neg_rels.insert(rname);
                        std::vector<BodyLiteral> next_conj;
                        for (std::size_t i = 0; i < conj.size(); ++i) {
                            if (i == inl_pos) {
                                Atom mat_call = clone_atom(call);
                                mat_call.rel.parts = {"__mat_inl_" + sanitize_ident_chars(rname)};
                                BodyLiteral inner{std::move(mat_call), call.span};
                                next_conj.push_back(BodyLiteral{
                                    NegationLit{std::make_unique<BodyLiteral>(std::move(inner)), call.span},
                                    call.span});
                            } else {
                                next_conj.push_back(clone_literal(conj[i]));
                            }
                        }
                        auto sub = expand_body(next_conj, depth + 1);
                        for (auto& sc : sub) result.push_back(std::move(sc));
                    }
                }
            }
            return result;
        };

        std::vector<Clause> expanded_clauses;
        for (const auto& cl : non_inline_clauses) {
            if (cl.body.empty()) {
                expanded_clauses.push_back(clone_clause(cl));
                continue;
            }
            auto branches = expand_body(cl.body, 0);
            for (auto& br : branches) {
                Clause nc;
                nc.is_subsumptive = cl.is_subsumptive;
                for (const auto& h : cl.heads) nc.heads.push_back(clone_atom(h));
                if (cl.subsumed_head) nc.subsumed_head = clone_atom(*cl.subsumed_head);
                if (cl.subsuming_head) nc.subsuming_head = clone_atom(*cl.subsuming_head);
                nc.body = std::move(br);
                nc.span = cl.span;
                expanded_clauses.push_back(std::move(nc));
            }
        }

        // Materialize any negated inline relations that had body atoms
        std::unordered_set<std::string> done_mat;
        while (done_mat.size() < materialized_neg_rels.size()) {
            std::vector<std::string> todo;
            for (const auto& r : materialized_neg_rels) {
                if (!done_mat.contains(r)) todo.push_back(r);
            }
            for (const auto& rname : todo) {
                done_mat.insert(rname);
                const std::string mat_name = "__mat_inl_" + sanitize_ident_chars(rname);
                if (auto dit = rel_decls.find(rname); dit != rel_decls.end()) {
                    RelationDecl mdecl = *dit->second;
                    mdecl.name = mat_name;
                    mdecl.qualifiers.erase(
                        std::remove(mdecl.qualifiers.begin(), mdecl.qualifiers.end(), RelationQualifier::Inline),
                        mdecl.qualifiers.end());
                    prog.relations.push_back(std::move(mdecl));
                }
                if (auto rit = inline_rules.find(rname); rit != inline_rules.end()) {
                    for (const auto& ir : rit->second) {
                        auto branches = expand_body(ir.body, 0);
                        if (ir.body.empty()) {
                            Clause c;
                            Atom h = clone_atom(ir.head);
                            h.rel.parts = {mat_name};
                            c.heads.push_back(std::move(h));
                            c.span = ir.span;
                            expanded_clauses.push_back(std::move(c));
                        } else {
                            for (auto& br : branches) {
                                Clause c;
                                Atom h = clone_atom(ir.head);
                                h.rel.parts = {mat_name};
                                c.heads.push_back(std::move(h));
                                c.body = std::move(br);
                                c.span = ir.span;
                                expanded_clauses.push_back(std::move(c));
                            }
                        }
                    }
                }
            }
        }

        // Remove inline relations from prog.relations
        prog.relations.erase(
            std::remove_if(prog.relations.begin(), prog.relations.end(),
                           [&](const RelationDecl& r) { return inline_rels.contains(r.name); }),
            prog.relations.end());
        prog.clauses = std::move(expanded_clauses);
    }

private:
    int counter_ = 0;

    static Clause clone_clause(const Clause& cl) {
        Clause out;
        out.is_subsumptive = cl.is_subsumptive;
        for (const auto& h : cl.heads) out.heads.push_back(clone_atom(h));
        if (cl.subsumed_head) out.subsumed_head = clone_atom(*cl.subsumed_head);
        if (cl.subsuming_head) out.subsuming_head = clone_atom(*cl.subsuming_head);
        out.body = clone_literal_list(cl.body);
        out.plan = cl.plan;
        out.annotations = cl.annotations;
        out.span = cl.span;
        return out;
    }

    static void subst_vars_with_exprs_expr(
        ExprPtr& ep,
        const std::unordered_map<std::string, const Expr*>& map) {
        if (!ep) return;
        if (const auto* ve = std::get_if<VarExpr>(&ep->node)) {
            if (auto it = map.find(ve->name); it != map.end() && it->second) {
                ep = clone_expr(*it->second);
            }
            return;
        }
        std::visit(
            [&](auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, UnaryExpr>) {
                    subst_vars_with_exprs_expr(n.operand, map);
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    subst_vars_with_exprs_expr(n.lhs, map);
                    subst_vars_with_exprs_expr(n.rhs, map);
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                     std::is_same_v<T, UserFunctorExpr> ||
                                     std::is_same_v<T, BranchInitExpr>) {
                    for (auto& a : n.args) subst_vars_with_exprs_expr(a, map);
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    for (auto& f : n.fields) subst_vars_with_exprs_expr(f, map);
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    subst_vars_with_exprs_expr(n.expr, map);
                }
            },
            ep->node);
    }

    static void subst_vars_with_exprs_literal(
        BodyLiteral& lit,
        const std::unordered_map<std::string, const Expr*>& map) {
        std::visit(
            [&](auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, Atom>) {
                    for (auto& a : n.args) subst_vars_with_exprs_expr(a, map);
                } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                    subst_vars_with_exprs_expr(n.lhs, map);
                    subst_vars_with_exprs_expr(n.rhs, map);
                } else if constexpr (std::is_same_v<T, NegationLit>) {
                    if (n.inner) subst_vars_with_exprs_literal(*n.inner, map);
                }
            },
            lit.node);
    }

    template <typename ExpandFn>
    static void expand_aggs_in_expr(Expr& e, ExpandFn& expand_body, int depth) {
        std::visit(
            [&](auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, UnaryExpr>) {
                    if (n.operand) expand_aggs_in_expr(*n.operand, expand_body, depth);
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    if (n.lhs) expand_aggs_in_expr(*n.lhs, expand_body, depth);
                    if (n.rhs) expand_aggs_in_expr(*n.rhs, expand_body, depth);
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                     std::is_same_v<T, UserFunctorExpr> ||
                                     std::is_same_v<T, BranchInitExpr>) {
                    for (auto& a : n.args) {
                        if (a) expand_aggs_in_expr(*a, expand_body, depth);
                    }
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    for (auto& f : n.fields) {
                        if (f) expand_aggs_in_expr(*f, expand_body, depth);
                    }
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    if (n.expr) expand_aggs_in_expr(*n.expr, expand_body, depth);
                } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                    if (n.target_expr) expand_aggs_in_expr(*n.target_expr, expand_body, depth);
                    auto expanded = expand_body(n.body, depth);
                    if (expanded.empty()) {
                        n.body.clear();
                        n.body.push_back(BodyLiteral{BooleanConstraint{false, e.span}, e.span});
                    } else if (expanded.size() == 1) {
                        n.body = std::move(expanded[0]);
                    } else {
                        DisjunctionLit dl;
                        dl.branches = std::move(expanded);
                        dl.span = e.span;
                        n.body.clear();
                        n.body.push_back(BodyLiteral{std::move(dl), e.span});
                    }
                }
            },
            e.node);
    }

    template <typename ExpandFn>
    static void expand_aggs_in_literal(BodyLiteral& lit, ExpandFn& expand_body, int depth) {
        std::visit(
            [&](auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, Atom>) {
                    for (auto& a : n.args) {
                        if (a) expand_aggs_in_expr(*a, expand_body, depth);
                    }
                } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                    if (n.lhs) expand_aggs_in_expr(*n.lhs, expand_body, depth);
                    if (n.rhs) expand_aggs_in_expr(*n.rhs, expand_body, depth);
                } else if constexpr (std::is_same_v<T, NegationLit>) {
                    if (n.inner) expand_aggs_in_literal(*n.inner, expand_body, depth);
                }
            },
            lit.node);
    }
};

// ============================================================================
// Stage 4: Subsumption Rewriting (Non-Recursive Pruning + Recursive Lattice)
// ============================================================================

struct LatticeSubsumptionInfo {
    bool is_min = true; // true => Dual<T> (smaller wins), false => T (larger wins)
    std::size_t val_col = 0;
    BaseType val_base = BaseType::Signed;
};

// Checks if a relation is recursive in the program's non-subsumptive dependency graph.
std::unordered_set<std::string> find_recursive_relations(const SouffleProgram& prog) {
    std::unordered_map<std::string, std::unordered_set<std::string>> adj;
    std::function<void(const std::string&, const BodyLiteral&)> add_lit_deps =
        [&](const std::string& head_rel, const BodyLiteral& lit) {
            std::visit(
                [&](const auto& n) {
                    using T = std::decay_t<decltype(n)>;
                    if constexpr (std::is_same_v<T, Atom>) {
                        adj[head_rel].insert(n.rel.str());
                        for (const auto& a : n.args) {
                            if (a) {
                                // check aggregates inside args
                                std::function<void(const Expr&)> scan_e = [&](const Expr& e) {
                                    if (const auto* ag = std::get_if<AggregateExpr>(&e.node)) {
                                        for (const auto& bl : ag->body) add_lit_deps(head_rel, bl);
                                    } else if (const auto* u = std::get_if<UnaryExpr>(&e.node)) {
                                        if (u->operand) scan_e(*u->operand);
                                    } else if (const auto* b = std::get_if<BinaryExpr>(&e.node)) {
                                        if (b->lhs) scan_e(*b->lhs);
                                        if (b->rhs) scan_e(*b->rhs);
                                    } else if (const auto* f = std::get_if<IntrinsicFunctorExpr>(&e.node)) {
                                        for (const auto& x : f->args) if (x) scan_e(*x);
                                    }
                                };
                                scan_e(*a);
                            }
                        }
                    } else if constexpr (std::is_same_v<T, NegationLit>) {
                        if (n.inner) add_lit_deps(head_rel, *n.inner);
                    } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                        for (const auto& br : n.branches) {
                            for (const auto& bl : br) add_lit_deps(head_rel, bl);
                        }
                    } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                        auto scan_side = [&](const ExprPtr& ep) {
                            if (!ep) return;
                            std::function<void(const Expr&)> scan_e = [&](const Expr& e) {
                                if (const auto* ag = std::get_if<AggregateExpr>(&e.node)) {
                                    for (const auto& bl : ag->body) add_lit_deps(head_rel, bl);
                                } else if (const auto* u = std::get_if<UnaryExpr>(&e.node)) {
                                    if (u->operand) scan_e(*u->operand);
                                } else if (const auto* b = std::get_if<BinaryExpr>(&e.node)) {
                                    if (b->lhs) scan_e(*b->lhs);
                                    if (b->rhs) scan_e(*b->rhs);
                                }
                            };
                            scan_e(*ep);
                        };
                        scan_side(n.lhs);
                        scan_side(n.rhs);
                    }
                },
                lit.node);
        };

    for (const auto& cl : prog.clauses) {
        if (cl.is_subsumptive) continue;
        for (const auto& h : cl.heads) {
            std::string hr = h.rel.str();
            for (const auto& lit : cl.body) add_lit_deps(hr, lit);
        }
    }

    std::unordered_set<std::string> rec;
    for (const auto& r : prog.relations) {
        std::unordered_set<std::string> vis;
        std::vector<std::string> st;
        if (auto it = adj.find(r.name); it != adj.end()) {
            for (const auto& nxt : it->second) st.push_back(nxt);
        }
        while (!st.empty()) {
            std::string cur = st.back();
            st.pop_back();
            if (cur == r.name) {
                rec.insert(r.name);
                break;
            }
            if (!vis.insert(cur).second) continue;
            if (auto it = adj.find(cur); it != adj.end()) {
                for (const auto& nxt : it->second) st.push_back(nxt);
            }
        }
    }
    return rec;
}

std::optional<LatticeSubsumptionInfo> try_match_lattice_subsumption(
    const RelationDecl& rdecl,
    const std::vector<const Clause*>& sub_clauses,
    const TypeEnv& tenv) {
    if (sub_clauses.size() != 1 || rdecl.attributes.empty()) return std::nullopt;
    const Clause& cl = *sub_clauses[0];
    if (!cl.subsumed_head || !cl.subsuming_head) return std::nullopt;
    const Atom& h1 = *cl.subsumed_head;
    const Atom& h2 = *cl.subsuming_head;
    const std::size_t arity = rdecl.attributes.size();
    if (h1.args.size() != arity || h2.args.size() != arity) return std::nullopt;

    // Require all key columns 0..arity-2 to be identical simple variables, and last col to be distinct simple vars
    std::unordered_set<std::string> key_vars;
    for (std::size_t i = 0; i + 1 < arity; ++i) {
        const auto* v1 = h1.args[i] ? std::get_if<VarExpr>(&h1.args[i]->node) : nullptr;
        const auto* v2 = h2.args[i] ? std::get_if<VarExpr>(&h2.args[i]->node) : nullptr;
        if (!v1 || !v2 || v1->name != v2->name) return std::nullopt;
        if (!key_vars.insert(v1->name).second) return std::nullopt;
    }
    const auto* val1 = h1.args[arity - 1] ? std::get_if<VarExpr>(&h1.args[arity - 1]->node) : nullptr;
    const auto* val2 = h2.args[arity - 1] ? std::get_if<VarExpr>(&h2.args[arity - 1]->node) : nullptr;
    if (!val1 || !val2 || val1->name == val2->name) return std::nullopt;
    if (key_vars.contains(val1->name) || key_vars.contains(val2->name)) return std::nullopt;

    // Check value column is numeric (Signed, Unsigned, or Float)
    BaseType vbase = tenv.sem_type_of(rdecl.attributes[arity - 1].type.str()).base;
    if (vbase != BaseType::Signed && vbase != BaseType::Unsigned && vbase != BaseType::Float) {
        return std::nullopt;
    }

    // Body must be a single order constraint comparing val1 and val2
    if (cl.body.size() != 1) return std::nullopt;
    const auto* bc = std::get_if<BinaryConstraint>(&cl.body[0].node);
    if (!bc || !bc->lhs || !bc->rhs) return std::nullopt;
    const auto* lv = std::get_if<VarExpr>(&bc->lhs->node);
    const auto* rv = std::get_if<VarExpr>(&bc->rhs->node);
    if (!lv || !rv) return std::nullopt;

    // h1(val1) <= h2(val2) means val1 is subsumed by val2 (val2 wins!).
    // If val2 <= val1 or val2 < val1 (or val1 >= val2 or val1 > val2) -> smaller wins (MIN / Dual)
    // If val1 <= val2 or val1 < val2 (or val2 >= val1 or val2 > val1) -> larger wins (MAX)
    bool is_min = false;
    if (lv->name == val2->name && rv->name == val1->name &&
        (bc->op == BinaryConstraintOp::Le || bc->op == BinaryConstraintOp::Lt)) {
        is_min = true;
    } else if (lv->name == val1->name && rv->name == val2->name &&
               (bc->op == BinaryConstraintOp::Ge || bc->op == BinaryConstraintOp::Gt)) {
        is_min = true;
    } else if (lv->name == val1->name && rv->name == val2->name &&
               (bc->op == BinaryConstraintOp::Le || bc->op == BinaryConstraintOp::Lt)) {
        is_min = false;
    } else if (lv->name == val2->name && rv->name == val1->name &&
               (bc->op == BinaryConstraintOp::Ge || bc->op == BinaryConstraintOp::Gt)) {
        is_min = false;
    } else {
        return std::nullopt;
    }

    return LatticeSubsumptionInfo{is_min, arity - 1, vbase};
}

// ============================================================================
// Stage 5-8: Type Inference, Aggregate Lowering, Grounding Scheduler & AST Builder
// ============================================================================

struct RelMeta {
    std::string canonical_name;
    std::string cpp_name;
    std::vector<std::string> attr_names;
    std::vector<std::string> attr_type_names;
    std::vector<SemType> attr_sem_types;
    bool is_nullary = false;
    bool is_eqrel = false;
    std::vector<std::vector<std::size_t>> choice_key_cols;
    std::optional<LatticeSubsumptionInfo> lattice_sub;
    bool is_internal = false;
};

class SouffleLowerer {
public:
    SouffleLowerer(const SouffleProgram& src_prog, const LowerOptions& opts)
        : src_prog_(src_prog), opts_(opts) {}

    LowerResult run() {
        // 1. Flatten components
        ComponentFlattener flattener(src_prog_);
        prog_ = flattener.flatten();

        // 2. Build type environment
        tenv_.build(prog_);

        // 3. Expand inline relations
        InlineExpander inliner;
        inliner.run(prog_);

        // 4. Analyze & rewrite subsumption rules
        rewrite_subsumption();
        recursive_rels_ = find_recursive_relations(prog_);

        // 5. Register all relations & allocate safe unique C++ identifiers
        register_relations();

        // 6. Lower all clauses into Lattix rules (with type inference, agg lifting, destructuring, scheduling)
        for (const auto& cl : prog_.clauses) {
            if (cl.is_subsumptive) continue;
            lower_top_clause(cl);
        }

        // 7. Build ProgramAst (verbatim runtime helper + struct decl + relations + rules + wrapper & main)
        return finalize_program();
    }

private:
    const SouffleProgram& src_prog_;
    SouffleProgram prog_;
    LowerOptions opts_;
    TypeEnv tenv_;

    std::vector<std::string> rel_order_;
    std::unordered_map<std::string, RelMeta> rels_;
    std::unordered_set<std::string> used_cpp_names_;
    std::unordered_map<std::string, LatticeSubsumptionInfo> lattice_sub_map_;
    std::unordered_set<std::string> recursive_rels_;
    std::unordered_set<std::string> current_head_rels_;

    std::vector<lattix::compiler::RelationDecl> lattix_rels_;
    std::vector<lattix::compiler::RuleDecl> lattix_rules_;

    int fresh_id_ = 0;

    std::string fresh_name(const std::string& prefix) {
        return prefix + std::to_string(fresh_id_++);
    }

    std::string alloc_cpp_rel_name(const std::string& canonical) {
        std::string base = sanitize_ident_chars(canonical);
        if (is_reserved_rel_member_name(base)) {
            base = "rel_" + base;
        }
        std::string candidate = base;
        int suffix = 1;
        while (!used_cpp_names_.insert(candidate).second) {
            candidate = base + "_" + std::to_string(suffix++);
        }
        return candidate;
    }

    void rewrite_subsumption() {
        std::unordered_map<std::string, std::vector<const Clause*>> sub_by_rel;
        for (const auto& cl : prog_.clauses) {
            if (cl.is_subsumptive && cl.subsumed_head) {
                sub_by_rel[cl.subsumed_head->rel.str()].push_back(&cl);
            }
        }
        if (sub_by_rel.empty()) return;

        auto recursive_rels = find_recursive_relations(prog_);
        std::unordered_map<std::string, const RelationDecl*> rdecl_map;
        for (const auto& r : prog_.relations) rdecl_map[r.name] = &r;

        // Classify each subsumed relation: Lattice vs Stratified Raw/Subsumed Pruning
        std::unordered_set<std::string> pruned_rels;
        for (const auto& [rname, sclauses] : sub_by_rel) {
            auto rit = rdecl_map.find(rname);
            if (rit == rdecl_map.end()) continue;
            if (recursive_rels.contains(rname)) {
                if (auto lat = try_match_lattice_subsumption(*rit->second, sclauses, tenv_)) {
                    lattice_sub_map_[rname] = *lat;
                    continue;
                }
            }
            pruned_rels.insert(rname);
        }

        if (pruned_rels.empty()) {
            // Remove handled subsumptive clauses
            prog_.clauses.erase(
                std::remove_if(prog_.clauses.begin(), prog_.clauses.end(),
                               [](const Clause& c) { return c.is_subsumptive; }),
                prog_.clauses.end());
            return;
        }

        std::vector<RelationDecl> new_rels;
        std::vector<Clause> new_clauses;

        // Map pruned rel `R` -> `__raw_R` and `__subsumed_R`
        std::unordered_map<std::string, std::string> raw_name_of;
        std::unordered_map<std::string, std::string> sub_name_of;

        for (const auto& rname : pruned_rels) {
            auto rit = rdecl_map.find(rname);
            if (rit == rdecl_map.end()) continue;
            std::string raw_n = "__raw_" + sanitize_ident_chars(rname);
            std::string sub_n = "__subsumed_" + sanitize_ident_chars(rname);
            raw_name_of[rname] = raw_n;
            sub_name_of[rname] = sub_n;

            RelationDecl raw_decl = *rit->second;
            raw_decl.name = raw_n;
            raw_decl.qualifiers.clear();
            raw_decl.repr = RelationRepr::Default;
            new_rels.push_back(std::move(raw_decl));

            RelationDecl sub_decl = *rit->second;
            sub_decl.name = sub_n;
            sub_decl.qualifiers.clear();
            sub_decl.repr = RelationRepr::Default;
            new_rels.push_back(std::move(sub_decl));
        }

        // Redirect non-subsumptive rules writing to pruned rel `R` to write to `__raw_R`
        // (and if recursive, redirect self-body reads in those rules to `__raw_R` as well)
        for (const auto& cl : prog_.clauses) {
            if (cl.is_subsumptive) continue;
            Clause nc;
            nc.span = cl.span;
            std::unordered_set<std::string> self_pruned;
            for (const auto& h : cl.heads) {
                Atom ah = clone_atom(h);
                std::string hr = h.rel.str();
                if (auto it = raw_name_of.find(hr); it != raw_name_of.end()) {
                    ah.rel.parts = {it->second};
                    self_pruned.insert(hr);
                }
                nc.heads.push_back(std::move(ah));
            }
            nc.body = clone_literal_list(cl.body);
            for (const auto& sr : self_pruned) {
                for (auto& bl : nc.body) {
                    rewrite_rel_in_literal(bl, sr, raw_name_of[sr]);
                }
            }
            new_clauses.push_back(std::move(nc));
        }

        // Emit __subsumed_R rules and final `R(v...) :- __raw_R(v...), !__subsumed_R(v...).`
        for (const auto& rname : pruned_rels) {
            const auto& rdecl = *rdecl_map.at(rname);
            const std::string& raw_n = raw_name_of[rname];
            const std::string& sub_n = sub_name_of[rname];

            for (const Clause* scl : sub_by_rel[rname]) {
                if (!scl->subsumed_head || !scl->subsuming_head) continue;
                Atom h1 = clone_atom(*scl->subsumed_head);
                Atom h2 = clone_atom(*scl->subsuming_head);

                Clause sc;
                sc.span = scl->span;
                Atom sh = clone_atom(h1);
                sh.rel.parts = {sub_n};
                sc.heads.push_back(std::move(sh));

                // Require both h1 and h2 in __raw_R
                Atom b1 = clone_atom(h1);
                b1.rel.parts = {raw_n};
                Atom b2 = clone_atom(h2);
                b2.rel.parts = {raw_n};
                sc.body.push_back(BodyLiteral{std::move(b1), scl->span});
                sc.body.push_back(BodyLiteral{std::move(b2), scl->span});

                // Require h1 != h2 (a tuple never subsumes itself!)
                if (!h1.args.empty() && h1.args.size() == h2.args.size()) {
                    DisjunctionLit neq_disj;
                    neq_disj.span = scl->span;
                    for (std::size_t i = 0; i < h1.args.size(); ++i) {
                        if (!h1.args[i] || !h2.args[i]) continue;
                        if (std::holds_alternative<WildcardExpr>(h1.args[i]->node) ||
                            std::holds_alternative<WildcardExpr>(h2.args[i]->node)) {
                            continue;
                        }
                        std::vector<BodyLiteral> br;
                        br.push_back(BodyLiteral{
                            BinaryConstraint{
                                BinaryConstraintOp::Ne,
                                clone_expr(*h1.args[i]),
                                clone_expr(*h2.args[i]),
                                scl->span},
                            scl->span});
                        neq_disj.branches.push_back(std::move(br));
                    }
                    if (!neq_disj.branches.empty()) {
                        sc.body.push_back(BodyLiteral{std::move(neq_disj), scl->span});
                    }
                }

                // Append subsumption body (rewriting any reference to `rname` -> `__raw_R`)
                for (const auto& bl : scl->body) {
                    BodyLiteral cbl = clone_literal(bl);
                    rewrite_rel_in_literal(cbl, rname, raw_n);
                    sc.body.push_back(std::move(cbl));
                }
                new_clauses.push_back(std::move(sc));
            }

            // Final filtered relation: R(v0, ...) :- __raw_R(v0, ...), !__subsumed_R(v0, ...).
            Clause fin;
            fin.span = rdecl.span;
            Atom fh;
            fh.rel.parts = {rname};
            fh.span = rdecl.span;
            Atom fb;
            fb.rel.parts = {raw_n};
            fb.span = rdecl.span;
            Atom fneg;
            fneg.rel.parts = {sub_n};
            fneg.span = rdecl.span;
            for (std::size_t i = 0; i < rdecl.attributes.size(); ++i) {
                std::string vn = "__sub_v" + std::to_string(i);
                auto mkv = [&]() {
                    auto e = std::make_unique<Expr>();
                    e->node = VarExpr{vn};
                    e->span = rdecl.span;
                    return e;
                };
                fh.args.push_back(mkv());
                fb.args.push_back(mkv());
                fneg.args.push_back(mkv());
            }
            fin.heads.push_back(std::move(fh));
            fin.body.push_back(BodyLiteral{std::move(fb), rdecl.span});
            BodyLiteral inner{std::move(fneg), rdecl.span};
            fin.body.push_back(BodyLiteral{
                NegationLit{std::make_unique<BodyLiteral>(std::move(inner)), rdecl.span},
                rdecl.span});
            new_clauses.push_back(std::move(fin));
        }

        // Also redirect .input directives targeting pruned rel `R` to load into `__raw_R`
        for (auto& dir : prog_.directives) {
            if (dir.kind == DirectiveKind::Input) {
                if (auto it = raw_name_of.find(dir.relation.str()); it != raw_name_of.end()) {
                    // Preserve original filename if not explicitly set
                    if (!dir.get_param("filename").has_value()) {
                        dir.params.emplace_back("filename", dir.relation.str() + ".facts");
                    }
                    dir.relation.parts = {it->second};
                }
            }
        }

        for (auto& nr : new_rels) prog_.relations.push_back(std::move(nr));
        prog_.clauses = std::move(new_clauses);
    }

    void register_relations() {
        for (const auto& rd : prog_.relations) {
            RelMeta meta;
            meta.canonical_name = rd.name;
            meta.cpp_name = alloc_cpp_rel_name(rd.name);
            meta.is_nullary = rd.attributes.empty();
            meta.is_eqrel = (rd.repr == RelationRepr::EqRel && rd.attributes.size() == 2);
            if (auto lit = lattice_sub_map_.find(rd.name); lit != lattice_sub_map_.end()) {
                meta.lattice_sub = lit->second;
            }

            for (const auto& attr : rd.attributes) {
                meta.attr_names.push_back(attr.name);
                std::string tn = attr.type.str();
                meta.attr_type_names.push_back(tn);
                meta.attr_sem_types.push_back(tenv_.sem_type_of(tn));
            }

            // Resolve choice-domain column indices
            for (const auto& cd : rd.choice_domains) {
                std::vector<std::size_t> cols;
                for (const auto& key_name : cd.keys) {
                    bool found = false;
                    for (std::size_t i = 0; i < rd.attributes.size(); ++i) {
                        if (rd.attributes[i].name == key_name) {
                            cols.push_back(i);
                            found = true;
                            break;
                        }
                    }
                    if (!found) {
                        throw CompileError(cd.span, "choice-domain attribute `" + key_name +
                                                        "` not found in relation `" + rd.name + "`");
                    }
                }
                if (!cols.empty()) {
                    meta.choice_key_cols.push_back(std::move(cols));
                }
            }

            // Build Lattix RelationDecl
            lattix::compiler::RelationDecl ad;
            ad.name = meta.cpp_name;
            ad.span = rd.span;
            if (meta.is_nullary) {
                ad.field_types = {"uint8_t"};
            } else {
                for (std::size_t i = 0; i < meta.attr_sem_types.size(); ++i) {
                    std::string ct = meta.attr_sem_types[i].cpp_type();
                    if (meta.lattice_sub && i == meta.lattice_sub->val_col) {
                        ad.is_lattice = true;
                        if (meta.lattice_sub->is_min) {
                            ct = "lattix::Dual<" + ct + ">";
                        }
                    }
                    ad.field_types.push_back(std::move(ct));
                }
            }

            if (!ad.is_lattice) {
                if (meta.is_eqrel) {
                    lattix::compiler::Attribute attr;
                    attr.name = "ds";
                    attr.args = {"lattix::byods::eqrel"};
                    attr.span = rd.span;
                    ad.attrs.push_back(std::move(attr));
                } else if (!meta.choice_key_cols.empty()) {
                    lattix::compiler::Attribute attr;
                    attr.name = "ds";
                    attr.args.push_back("lattix::souffle::choice_ds");
                    for (const auto& cols : meta.choice_key_cols) {
                        std::ostringstream ks;
                        ks << "lattix::souffle::choice_key<";
                        for (std::size_t k = 0; k < cols.size(); ++k) {
                            if (k > 0) ks << ", ";
                            ks << cols[k];
                        }
                        ks << ">";
                        attr.args.push_back(ks.str());
                    }
                    attr.span = rd.span;
                    ad.attrs.push_back(std::move(attr));
                }
            }

            lattix_rels_.push_back(std::move(ad));
            rel_order_.push_back(rd.name);
            rels_.emplace(rd.name, std::move(meta));
        }
    }

    // Create an internal auxiliary Lattix relation (for aggregates or negated complex patterns)
    const RelMeta& create_aux_relation(
        const std::string& prefix,
        const std::vector<SemType>& col_types,
        SourceSpan span) {
        std::string cname = fresh_name(prefix);
        RelMeta meta;
        meta.canonical_name = cname;
        meta.cpp_name = alloc_cpp_rel_name(cname);
        meta.is_internal = true;
        meta.is_nullary = col_types.empty();
        meta.attr_sem_types = col_types;
        for (const auto& st : col_types) {
            meta.attr_type_names.push_back(st.type_name.empty() ? "number" : st.type_name);
        }

        lattix::compiler::RelationDecl ad;
        ad.name = meta.cpp_name;
        ad.span = span;
        if (col_types.empty()) {
            ad.field_types = {"uint8_t"};
        } else {
            for (const auto& st : col_types) ad.field_types.push_back(st.cpp_type());
        }
        lattix_rels_.push_back(std::move(ad));
        rel_order_.push_back(cname);
        auto [it, _] = rels_.emplace(cname, std::move(meta));
        return it->second;
    }

    const RelMeta& lookup_rel(const QualifiedName& qn) const {
        std::string s = qn.str();
        auto it = rels_.find(s);
        if (it == rels_.end()) {
            throw CompileError(qn.span, "undefined Souffle relation `" + s + "`");
        }
        return it->second;
    }

    // ------------------------------------------------------------------------
    // Per-Rule Constraint-Based Type Inference
    // ------------------------------------------------------------------------
    struct RuleTypeMap {
        std::unordered_map<std::string, SemType> var_types;
        std::unordered_map<const Expr*, SemType> expr_types;
    };

    static bool merge_sem_type(SemType& dst, const SemType& src) {
        if (!src.known()) return false;
        bool changed = false;
        if (!dst.known()) {
            dst = src;
            return true;
        }
        // Prefer named type over unnamed of same base
        if (dst.base == src.base) {
            if (dst.type_name.empty() && !src.type_name.empty()) {
                dst.type_name = src.type_name;
                changed = true;
            }
            if (dst.base == BaseType::Record && !src.anon_record_fields.empty()) {
                if (dst.anon_record_fields.size() < src.anon_record_fields.size()) {
                    dst.anon_record_fields.resize(src.anon_record_fields.size());
                    changed = true;
                }
                for (std::size_t i = 0; i < src.anon_record_fields.size(); ++i) {
                    if (merge_sem_type(dst.anon_record_fields[i], src.anon_record_fields[i])) {
                        changed = true;
                    }
                }
            }
            return changed;
        }
        // If dst was defaulted/weak, allow float/unsigned precedence? No: only Unknown -> concrete.
        return false;
    }

    std::vector<SemType> record_field_types_of(const SemType& st, std::size_t arity) const {
        std::vector<SemType> out(arity);
        if (!st.type_name.empty()) {
            if (const auto* rti = tenv_.find_type(st.type_name)) {
                if (rti->base == BaseType::Record && rti->record_fields.size() == arity) {
                    for (std::size_t i = 0; i < arity; ++i) {
                        out[i] = tenv_.sem_type_of(rti->record_fields[i]);
                    }
                    return out;
                }
            }
        }
        for (std::size_t i = 0; i < arity && i < st.anon_record_fields.size(); ++i) {
            out[i] = st.anon_record_fields[i];
        }
        return out;
    }

    bool propagate_expr_type(
        const Expr& e,
        SemType expected,
        RuleTypeMap& tm,
        const std::unordered_set<std::string>& local_only_vars) const {
        bool changed = false;
        SemType& cur = tm.expr_types[&e];
        if (merge_sem_type(cur, expected)) changed = true;

        std::visit(
            [&](const auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, VarExpr>) {
                    (void)local_only_vars;
                    SemType& vt = tm.var_types[n.name];
                    if (merge_sem_type(vt, cur)) changed = true;
                    if (merge_sem_type(cur, vt)) changed = true;
                } else if constexpr (std::is_same_v<T, WildcardExpr>) {
                    // accepts any expected type
                } else if constexpr (std::is_same_v<T, IntLitExpr>) {
                    // Polymorphic integer literal: adopts expected Unsigned/Float/Signed if known!
                } else if constexpr (std::is_same_v<T, UintLitExpr>) {
                    if (merge_sem_type(cur, SemType{BaseType::Unsigned, "unsigned", {}})) changed = true;
                } else if constexpr (std::is_same_v<T, FloatLitExpr>) {
                    if (merge_sem_type(cur, SemType{BaseType::Float, "float", {}})) changed = true;
                } else if constexpr (std::is_same_v<T, StringLitExpr>) {
                    if (merge_sem_type(cur, SemType{BaseType::Symbol, "symbol", {}})) changed = true;
                } else if constexpr (std::is_same_v<T, NilExpr>) {
                    if (merge_sem_type(cur, SemType{BaseType::Record, "", {}})) changed = true;
                } else if constexpr (std::is_same_v<T, CounterExpr> ||
                                     std::is_same_v<T, IterationCounterExpr>) {
                    if (merge_sem_type(cur, SemType{BaseType::Signed, "number", {}})) changed = true;
                } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                    if (n.operand) {
                        if (propagate_expr_type(*n.operand, cur, tm, local_only_vars)) changed = true;
                        if (merge_sem_type(cur, tm.expr_types[n.operand.get()])) changed = true;
                    }
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    if (n.lhs) {
                        if (propagate_expr_type(*n.lhs, cur, tm, local_only_vars)) changed = true;
                        if (merge_sem_type(cur, tm.expr_types[n.lhs.get()])) changed = true;
                    }
                    if (n.rhs) {
                        if (propagate_expr_type(*n.rhs, cur, tm, local_only_vars)) changed = true;
                        if (merge_sem_type(cur, tm.expr_types[n.rhs.get()])) changed = true;
                    }
                    if (n.lhs && cur.known()) {
                        if (propagate_expr_type(*n.lhs, cur, tm, local_only_vars)) changed = true;
                    }
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    SemType target = tenv_.sem_type_of(n.target_type.str());
                    if (merge_sem_type(cur, target)) changed = true;
                    if (n.expr) {
                        if (propagate_expr_type(*n.expr, SemType{}, tm, local_only_vars)) changed = true;
                    }
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    SemType rec_st{BaseType::Record, "", {}};
                    if (merge_sem_type(cur, rec_st)) changed = true;
                    auto ftypes = record_field_types_of(cur, n.fields.size());
                    if (cur.anon_record_fields.size() < n.fields.size()) {
                        cur.anon_record_fields.resize(n.fields.size());
                        changed = true;
                    }
                    for (std::size_t i = 0; i < n.fields.size(); ++i) {
                        if (!n.fields[i]) continue;
                        if (propagate_expr_type(*n.fields[i], ftypes[i], tm, local_only_vars)) changed = true;
                        if (merge_sem_type(cur.anon_record_fields[i], tm.expr_types[n.fields[i].get()])) {
                            changed = true;
                        }
                    }
                } else if constexpr (std::is_same_v<T, BranchInitExpr>) {
                    if (const auto* br = tenv_.find_branch(n.branch)) {
                        if (merge_sem_type(cur, SemType{BaseType::Adt, br->adt_type, {}})) changed = true;
                        for (std::size_t i = 0; i < n.args.size(); ++i) {
                            SemType ft = (i < br->field_types.size())
                                             ? tenv_.sem_type_of(br->field_types[i])
                                             : SemType{};
                            if (n.args[i]) {
                                if (propagate_expr_type(*n.args[i], ft, tm, local_only_vars)) changed = true;
                            }
                        }
                    } else {
                        if (merge_sem_type(cur, SemType{BaseType::Adt, "", {}})) changed = true;
                        for (const auto& a : n.args) {
                            if (a && propagate_expr_type(*a, SemType{}, tm, local_only_vars)) changed = true;
                        }
                    }
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr>) {
                    const std::string& fn = n.name;
                    if (fn == "cat") {
                        if (merge_sem_type(cur, SemType{BaseType::Symbol, "symbol", {}})) changed = true;
                        for (const auto& a : n.args) {
                            if (a && propagate_expr_type(*a, SemType{BaseType::Symbol, "symbol", {}}, tm, local_only_vars))
                                changed = true;
                        }
                    } else if (fn == "substr") {
                        if (merge_sem_type(cur, SemType{BaseType::Symbol, "symbol", {}})) changed = true;
                        if (n.args.size() >= 1 && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{BaseType::Symbol, "symbol", {}}, tm, local_only_vars);
                        if (n.args.size() >= 2 && n.args[1])
                            changed |= propagate_expr_type(*n.args[1], SemType{BaseType::Signed, "number", {}}, tm, local_only_vars);
                        if (n.args.size() >= 3 && n.args[2])
                            changed |= propagate_expr_type(*n.args[2], SemType{BaseType::Signed, "number", {}}, tm, local_only_vars);
                    } else if (fn == "strlen") {
                        if (merge_sem_type(cur, SemType{BaseType::Signed, "number", {}})) changed = true;
                        if (!n.args.empty() && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{BaseType::Symbol, "symbol", {}}, tm, local_only_vars);
                    } else if (fn == "ord") {
                        if (merge_sem_type(cur, SemType{BaseType::Signed, "number", {}})) changed = true;
                        if (!n.args.empty() && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{}, tm, local_only_vars);
                    } else if (fn == "to_number") {
                        if (merge_sem_type(cur, SemType{BaseType::Signed, "number", {}})) changed = true;
                        if (!n.args.empty() && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{}, tm, local_only_vars);
                    } else if (fn == "to_unsigned") {
                        if (merge_sem_type(cur, SemType{BaseType::Unsigned, "unsigned", {}})) changed = true;
                        if (!n.args.empty() && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{}, tm, local_only_vars);
                    } else if (fn == "to_float") {
                        if (merge_sem_type(cur, SemType{BaseType::Float, "float", {}})) changed = true;
                        if (!n.args.empty() && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{}, tm, local_only_vars);
                    } else if (fn == "to_string") {
                        if (merge_sem_type(cur, SemType{BaseType::Symbol, "symbol", {}})) changed = true;
                        if (!n.args.empty() && n.args[0])
                            changed |= propagate_expr_type(*n.args[0], SemType{}, tm, local_only_vars);
                    } else if (fn == "min" || fn == "max" || fn == "range" || fn == "abs") {
                        for (const auto& a : n.args) {
                            if (a) {
                                changed |= propagate_expr_type(*a, cur, tm, local_only_vars);
                                changed |= merge_sem_type(cur, tm.expr_types[a.get()]);
                            }
                        }
                        if (cur.known()) {
                            for (const auto& a : n.args) {
                                if (a) changed |= propagate_expr_type(*a, cur, tm, local_only_vars);
                            }
                        }
                    } else {
                        // Math functors (sin, cos, tan, log, exp, floor, ceil, round, ...) -> Float
                        if (merge_sem_type(cur, SemType{BaseType::Float, "float", {}})) changed = true;
                        for (const auto& a : n.args) {
                            if (a) changed |= propagate_expr_type(*a, SemType{BaseType::Float, "float", {}}, tm, local_only_vars);
                        }
                    }
                } else if constexpr (std::is_same_v<T, UserFunctorExpr>) {
                    for (const auto& fd : prog_.functors) {
                        if (fd.name == n.name) {
                            changed |= merge_sem_type(cur, tenv_.sem_type_of(fd.return_type.str()));
                            for (std::size_t i = 0; i < n.args.size() && i < fd.params.size(); ++i) {
                                if (n.args[i]) {
                                    changed |= propagate_expr_type(
                                        *n.args[i], tenv_.sem_type_of(fd.params[i].type.str()), tm, local_only_vars);
                                }
                            }
                            break;
                        }
                    }
                } else if constexpr (std::is_same_v<T, AggregateExpr>) {
                    if (n.op == AggOp::Count) {
                        changed |= merge_sem_type(cur, SemType{BaseType::Signed, "number", {}});
                    } else if (n.op == AggOp::Mean) {
                        changed |= merge_sem_type(cur, SemType{BaseType::Float, "float", {}});
                    }
                    // Infer inner aggregate body in a scoped map sharing only non-shadowed vars
                    RuleTypeMap inner_tm;
                    // Seed with known outer vars (except ones bound strictly inside agg)
                    std::unordered_set<std::string> inner_vars;
                    if (n.target_expr) collect_vars_in_expr(*n.target_expr, inner_vars, false);
                    for (const auto& bl : n.body) collect_vars_in_literal(bl, inner_vars, false);
                    for (const auto& v : inner_vars) {
                        if (!local_only_vars.contains(v)) {
                            if (auto it = tm.var_types.find(v); it != tm.var_types.end() && it->second.known()) {
                                inner_tm.var_types[v] = it->second;
                            }
                        }
                    }
                    for (int iter = 0; iter < 12; ++iter) {
                        bool ich = false;
                        for (const auto& bl : n.body) {
                            ich |= propagate_literal_type(bl, inner_tm, {});
                        }
                        if (n.target_expr) {
                            SemType exp_t = (n.op == AggOp::Mean) ? SemType{BaseType::Float, "float", {}} : cur;
                            ich |= propagate_expr_type(*n.target_expr, exp_t, inner_tm, {});
                            if (n.op != AggOp::Count && n.op != AggOp::Mean) {
                                ich |= merge_sem_type(cur, inner_tm.expr_types[n.target_expr.get()]);
                            }
                        }
                        if (!ich) break;
                    }
                    if (n.target_expr && n.op != AggOp::Count && n.op != AggOp::Mean) {
                        changed |= merge_sem_type(cur, inner_tm.expr_types[n.target_expr.get()]);
                    }
                    // Export inferred types of witness/shared vars back to outer tm
                    for (const auto& [v, vt] : inner_tm.var_types) {
                        if (!local_only_vars.contains(v) && tm.var_types.contains(v)) {
                            changed |= merge_sem_type(tm.var_types[v], vt);
                        }
                    }
                } else if constexpr (std::is_same_v<T, UserAggregateExpr>) {
                    if (n.init_expr) changed |= propagate_expr_type(*n.init_expr, cur, tm, local_only_vars);
                }
            },
            e.node);
        return changed;
    }

    bool propagate_literal_type(
        const BodyLiteral& lit,
        RuleTypeMap& tm,
        const std::unordered_set<std::string>& local_only_vars) const {
        bool changed = false;
        std::visit(
            [&](const auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, Atom>) {
                    const auto& rm = lookup_rel(n.rel);
                    if (n.args.size() != rm.attr_sem_types.size()) {
                        throw CompileError(
                            n.span,
                            "wrong arity for relation `" + rm.canonical_name + "` (expected " +
                                std::to_string(rm.attr_sem_types.size()) + ", found " +
                                std::to_string(n.args.size()) + ")");
                    }
                    for (std::size_t i = 0; i < n.args.size(); ++i) {
                        if (n.args[i]) {
                            changed |= propagate_expr_type(*n.args[i], rm.attr_sem_types[i], tm, local_only_vars);
                        }
                    }
                } else if constexpr (std::is_same_v<T, BinaryConstraint>) {
                    if (n.op == BinaryConstraintOp::Match || n.op == BinaryConstraintOp::NotMatch ||
                        n.op == BinaryConstraintOp::Contains || n.op == BinaryConstraintOp::NotContains) {
                        SemType sym{BaseType::Symbol, "symbol", {}};
                        if (n.lhs) changed |= propagate_expr_type(*n.lhs, sym, tm, local_only_vars);
                        if (n.rhs) changed |= propagate_expr_type(*n.rhs, sym, tm, local_only_vars);
                    } else {
                        // If lhs = agg_expr (or agg_expr = rhs), LHS var might be shadowed inside agg!
                        std::unordered_set<std::string> agg_local_lhs;
                        std::unordered_set<std::string> agg_local_rhs;
                        if (n.op == BinaryConstraintOp::Eq && n.lhs && n.rhs) {
                            if (const auto* lv = std::get_if<VarExpr>(&n.lhs->node);
                                lv && std::holds_alternative<AggregateExpr>(n.rhs->node)) {
                                agg_local_rhs.insert(lv->name);
                            }
                            if (const auto* rv = std::get_if<VarExpr>(&n.rhs->node);
                                rv && std::holds_alternative<AggregateExpr>(n.lhs->node)) {
                                agg_local_lhs.insert(rv->name);
                            }
                        }
                        SemType lt = n.lhs ? tm.expr_types[n.lhs.get()] : SemType{};
                        SemType rt = n.rhs ? tm.expr_types[n.rhs.get()] : SemType{};
                        if (n.lhs) changed |= propagate_expr_type(*n.lhs, rt, tm, agg_local_lhs);
                        if (n.rhs) changed |= propagate_expr_type(*n.rhs, lt, tm, agg_local_rhs);
                        lt = n.lhs ? tm.expr_types[n.lhs.get()] : SemType{};
                        rt = n.rhs ? tm.expr_types[n.rhs.get()] : SemType{};
                        if (n.lhs && rt.known()) changed |= propagate_expr_type(*n.lhs, rt, tm, agg_local_lhs);
                        if (n.rhs && lt.known()) changed |= propagate_expr_type(*n.rhs, lt, tm, agg_local_rhs);
                    }
                } else if constexpr (std::is_same_v<T, NegationLit>) {
                    if (n.inner) changed |= propagate_literal_type(*n.inner, tm, local_only_vars);
                } else if constexpr (std::is_same_v<T, DisjunctionLit>) {
                    for (const auto& br : n.branches) {
                        for (const auto& bl : br) changed |= propagate_literal_type(bl, tm, local_only_vars);
                    }
                }
            },
            lit.node);
        return changed;
    }

    RuleTypeMap infer_types(
        const std::vector<Atom>& heads,
        const std::vector<BodyLiteral>& body,
        const std::unordered_map<std::string, SemType>& outer_var_types = {}) const {
        RuleTypeMap tm;
        // Pre-register all outer variables (in head or non-agg body)
        std::unordered_set<std::string> all_vars;
        for (const auto& h : heads) {
            for (const auto& a : h.args) if (a) collect_vars_in_expr(*a, all_vars, false);
        }
        for (const auto& bl : body) collect_vars_in_literal(bl, all_vars, false);
        for (const auto& v : all_vars) {
            tm.var_types[v] = SemType{};
        }
        for (const auto& [v, vt] : outer_var_types) {
            tm.var_types[v] = vt;
        }

        for (int iter = 0; iter < 20; ++iter) {
            bool changed = false;
            for (const auto& h : heads) {
                const auto& rm = lookup_rel(h.rel);
                if (h.args.size() != rm.attr_sem_types.size()) {
                    throw CompileError(
                        h.span,
                        "wrong arity for head relation `" + rm.canonical_name + "` (expected " +
                            std::to_string(rm.attr_sem_types.size()) + ", found " +
                            std::to_string(h.args.size()) + ")");
                }
                for (std::size_t i = 0; i < h.args.size(); ++i) {
                    if (h.args[i]) {
                        changed |= propagate_expr_type(*h.args[i], rm.attr_sem_types[i], tm, {});
                    }
                }
            }
            for (const auto& bl : body) {
                changed |= propagate_literal_type(bl, tm, {});
            }
            if (!changed) break;
        }

        // Default any remaining Unknown types to Signed (number)
        for (auto& [_, st] : tm.var_types) {
            if (!st.known()) st = SemType{BaseType::Signed, "number", {}};
        }
        for (auto& [_, st] : tm.expr_types) {
            if (!st.known()) st = SemType{BaseType::Signed, "number", {}};
        }
        return tm;
    }

    SemType type_of_expr(const Expr& e, const RuleTypeMap& tm) const {
        if (auto it = tm.expr_types.find(&e); it != tm.expr_types.end() && it->second.known()) {
            return it->second;
        }
        if (const auto* ve = std::get_if<VarExpr>(&e.node)) {
            if (auto it = tm.var_types.find(ve->name); it != tm.var_types.end() && it->second.known()) {
                return it->second;
            }
        }
        if (std::holds_alternative<UintLitExpr>(e.node)) return SemType{BaseType::Unsigned, "unsigned", {}};
        if (std::holds_alternative<FloatLitExpr>(e.node)) return SemType{BaseType::Float, "float", {}};
        if (std::holds_alternative<StringLitExpr>(e.node)) return SemType{BaseType::Symbol, "symbol", {}};
        if (std::holds_alternative<NilExpr>(e.node)) return SemType{BaseType::Record, "", {}};
        return SemType{BaseType::Signed, "number", {}};
    }

    // ------------------------------------------------------------------------
    // C++ Expression Emission
    // ------------------------------------------------------------------------
    std::string emit_cpp_expr(const Expr& e, const RuleTypeMap& tm) const {
        const SemType et = type_of_expr(e, tm);
        const std::string ct = et.cpp_type();

        return std::visit(
            [&](const auto& n) -> std::string {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, VarExpr>) {
                    return mangle_var_name(n.name);
                } else if constexpr (std::is_same_v<T, WildcardExpr>) {
                    return "_";
                } else if constexpr (std::is_same_v<T, IntLitExpr>) {
                    if (et.base == BaseType::Float) {
                        return "static_cast<float>(" + std::to_string(n.value) + "LL)";
                    }
                    if (et.base == BaseType::Unsigned) {
                        return "static_cast<uint32_t>(" +
                               std::to_string(static_cast<uint64_t>(n.value)) + "ULL)";
                    }
                    return "static_cast<int32_t>(" + std::to_string(n.value) + "LL)";
                } else if constexpr (std::is_same_v<T, UintLitExpr>) {
                    if (et.base == BaseType::Float) {
                        return "static_cast<float>(" + std::to_string(n.value) + "ULL)";
                    }
                    return "static_cast<uint32_t>(" + std::to_string(n.value) + "ULL)";
                } else if constexpr (std::is_same_v<T, FloatLitExpr>) {
                    std::ostringstream fs;
                    fs << std::setprecision(10) << n.value;
                    std::string s = fs.str();
                    if (s.find('.') == std::string::npos && s.find('e') == std::string::npos &&
                        s.find('E') == std::string::npos) {
                        s += ".0";
                    }
                    return "static_cast<float>(" + s + ")";
                } else if constexpr (std::is_same_v<T, StringLitExpr>) {
                    return "lattix::souffle::active_ctx().sym_tab.intern(\"" +
                           escape_cpp_str(n.value) + "\")";
                } else if constexpr (std::is_same_v<T, NilExpr>) {
                    return "lattix::souffle::NIL_RECORD";
                } else if constexpr (std::is_same_v<T, CounterExpr>) {
                    return "lattix::souffle::active_ctx().autoinc_ctr.next()";
                } else if constexpr (std::is_same_v<T, IterationCounterExpr>) {
                    return "int32_t{0}";
                } else if constexpr (std::is_same_v<T, UnaryExpr>) {
                    if (!n.operand) return "int32_t{0}";
                    // Special-case `-2147483648` and `--2` to avoid signed overflow / `--` token paste
                    if (n.op == UnaryOp::Neg) {
                        if (const auto* il = std::get_if<IntLitExpr>(&n.operand->node)) {
                            if (et.base == BaseType::Float) {
                                return "static_cast<float>(-(" + std::to_string(il->value) + "LL))";
                            }
                            if (et.base == BaseType::Signed) {
                                return "static_cast<int32_t>(-(" + std::to_string(il->value) + "LL))";
                            }
                        }
                        if (const auto* fl = std::get_if<FloatLitExpr>(&n.operand->node)) {
                            std::ostringstream fs;
                            fs << "(-static_cast<float>(" << std::setprecision(10) << fl->value << "))";
                            return fs.str();
                        }
                    }
                    std::string op_cpp = emit_cpp_expr(*n.operand, tm);
                    switch (n.op) {
                        case UnaryOp::Neg: return "lattix::souffle::fn::neg<" + ct + ">(" + op_cpp + ")";
                        case UnaryOp::BNot: return "lattix::souffle::fn::bnot<" + ct + ">(" + op_cpp + ")";
                        case UnaryOp::LNot: return "lattix::souffle::fn::lnot<" + ct + ">(" + op_cpp + ")";
                    }
                    return op_cpp;
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    std::string l = emit_cpp_expr(*n.lhs, tm);
                    std::string r = emit_cpp_expr(*n.rhs, tm);
                    if (n.op == BinaryOp::Add && et.base == BaseType::Symbol) {
                        return "lattix::souffle::fn::cat(lattix::souffle::active_ctx().sym_tab, " +
                               l + ", " + r + ")";
                    }
                    switch (n.op) {
                        case BinaryOp::Add: return "lattix::souffle::fn::add<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::Sub: return "lattix::souffle::fn::sub<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::Mul: return "lattix::souffle::fn::mul<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::Div: return "lattix::souffle::fn::div<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::Mod: return "lattix::souffle::fn::mod<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::Pow:
                            return "lattix::souffle::fn::pow(static_cast<" + ct + ">(" + l +
                                   "), static_cast<" + ct + ">(" + r + "))";
                        case BinaryOp::BAnd: return "lattix::souffle::fn::band<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::BOr: return "lattix::souffle::fn::bor<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::BXor: return "lattix::souffle::fn::bxor<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::BShl: return "lattix::souffle::fn::bshl<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::BShr: return "lattix::souffle::fn::bshr<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::BShru: return "lattix::souffle::fn::bshru<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::LAnd: return "lattix::souffle::fn::land<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::LOr: return "lattix::souffle::fn::lor<" + ct + ">(" + l + ", " + r + ")";
                        case BinaryOp::LXor: return "lattix::souffle::fn::lxor<" + ct + ">(" + l + ", " + r + ")";
                    }
                    return l;
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    std::string inner = emit_cpp_expr(*n.expr, tm);
                    SemType from_t = type_of_expr(*n.expr, tm);
                    if (from_t.base == et.base) {
                        return inner;
                    }
                    return "lattix::souffle::from_domain<" + ct + ">(lattix::souffle::to_domain(" +
                           inner + "))";
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    if (n.fields.empty()) {
                        return "lattix::souffle::active_ctx().rec_tab.pack_record()";
                    }
                    std::ostringstream os;
                    os << "lattix::souffle::active_ctx().rec_tab.pack_record_values(";
                    for (std::size_t i = 0; i < n.fields.size(); ++i) {
                        if (i > 0) os << ", ";
                        os << emit_cpp_expr(*n.fields[i], tm);
                    }
                    os << ")";
                    return os.str();
                } else if constexpr (std::is_same_v<T, BranchInitExpr>) {
                    const auto* br = tenv_.find_branch(n.branch);
                    if (!br) {
                        throw CompileError(e.span, "unknown ADT branch `$" + n.branch.str() + "`");
                    }
                    if (n.args.empty()) {
                        return "lattix::souffle::active_ctx().rec_tab.pack_adt(" +
                               std::to_string(br->tag) + ")";
                    }
                    std::ostringstream os;
                    os << "lattix::souffle::active_ctx().rec_tab.pack_adt_values(" << br->tag;
                    for (const auto& a : n.args) {
                        os << ", " << emit_cpp_expr(*a, tm);
                    }
                    os << ")";
                    return os.str();
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr>) {
                    return emit_intrinsic_functor(n, et, tm, e.span);
                } else if constexpr (std::is_same_v<T, UserFunctorExpr>) {
                    throw CompileError(
                        e.span,
                        "external user-defined FFI functor `@" + n.name +
                            "` is not supported without external C functor library linkage");
                } else {
                    throw CompileError(e.span, "internal error: unlifted aggregate expression in emit_cpp_expr");
                }
            },
            e.node);
    }

    std::string emit_intrinsic_functor(
        const IntrinsicFunctorExpr& fn,
        const SemType& ret_t,
        const RuleTypeMap& tm,
        SourceSpan span) const {
        const std::string& name = fn.name;
        const std::string st = "lattix::souffle::active_ctx().sym_tab";
        auto arg_cpp = [&](std::size_t i) -> std::string {
            if (i >= fn.args.size() || !fn.args[i]) {
                throw CompileError(span, "missing argument " + std::to_string(i) + " to `" + name + "`");
            }
            return emit_cpp_expr(*fn.args[i], tm);
        };

        if (name == "cat") {
            std::ostringstream os;
            os << "lattix::souffle::fn::cat(" << st;
            for (std::size_t i = 0; i < fn.args.size(); ++i) os << ", " << arg_cpp(i);
            os << ")";
            return os.str();
        }
        if (name == "strlen") {
            return "lattix::souffle::fn::strlen(" + st + ", " + arg_cpp(0) + ")";
        }
        if (name == "substr") {
            return "lattix::souffle::fn::substr(" + st + ", " + arg_cpp(0) + ", " + arg_cpp(1) +
                   ", " + arg_cpp(2) + ")";
        }
        if (name == "ord") {
            return "lattix::souffle::fn::ord(" + arg_cpp(0) + ")";
        }
        if (name == "to_number") {
            SemType at = type_of_expr(*fn.args[0], tm);
            if (at.base == BaseType::Symbol) {
                return "lattix::souffle::fn::to_number(" + st + ", " + arg_cpp(0) + ")";
            }
            return "lattix::souffle::fn::to_number(" + arg_cpp(0) + ")";
        }
        if (name == "to_unsigned") {
            SemType at = type_of_expr(*fn.args[0], tm);
            if (at.base == BaseType::Symbol) {
                return "lattix::souffle::fn::to_unsigned(" + st + ", " + arg_cpp(0) + ")";
            }
            return "lattix::souffle::fn::to_unsigned(" + arg_cpp(0) + ")";
        }
        if (name == "to_float") {
            SemType at = type_of_expr(*fn.args[0], tm);
            if (at.base == BaseType::Symbol) {
                return "lattix::souffle::fn::to_float(" + st + ", " + arg_cpp(0) + ")";
            }
            return "lattix::souffle::fn::to_float(" + arg_cpp(0) + ")";
        }
        if (name == "to_string") {
            SemType at = type_of_expr(*fn.args[0], tm);
            switch (at.base) {
                case BaseType::Unsigned:
                    return "lattix::souffle::fn::to_string_u(" + st + ", " + arg_cpp(0) + ")";
                case BaseType::Float:
                    return "lattix::souffle::fn::to_string_f(" + st + ", " + arg_cpp(0) + ")";
                case BaseType::Symbol:
                    return "lattix::souffle::fn::to_string_s(" + st + ", " + arg_cpp(0) + ")";
                default:
                    return "lattix::souffle::fn::to_string_i(" + st + ", " + arg_cpp(0) + ")";
            }
        }
        if (name == "min" || name == "max") {
            std::ostringstream os;
            if (ret_t.base == BaseType::Symbol) {
                os << "lattix::souffle::fn::" << (name == "min" ? "sym_min(" : "sym_max(") << st;
                for (std::size_t i = 0; i < fn.args.size(); ++i) os << ", " << arg_cpp(i);
                os << ")";
            } else {
                os << "lattix::souffle::fn::" << (name == "min" ? "smin<" : "smax<")
                   << ret_t.cpp_type() << ">(";
                for (std::size_t i = 0; i < fn.args.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << "static_cast<" << ret_t.cpp_type() << ">(" << arg_cpp(i) << ")";
                }
                os << ")";
            }
            return os.str();
        }
        // Math functors
        return "lattix::souffle::fn::" + name + "(" + arg_cpp(0) + ")";
    }

    std::string emit_constraint_cond(const BinaryConstraint& bc, const RuleTypeMap& tm) const {
        std::string l = emit_cpp_expr(*bc.lhs, tm);
        std::string r = emit_cpp_expr(*bc.rhs, tm);
        SemType lt = type_of_expr(*bc.lhs, tm);
        const std::string st = "lattix::souffle::active_ctx().sym_tab";
        switch (bc.op) {
            case BinaryConstraintOp::Eq: return "((" + l + ") == (" + r + "))";
            case BinaryConstraintOp::Ne: return "((" + l + ") != (" + r + "))";
            case BinaryConstraintOp::Lt:
                return (lt.base == BaseType::Symbol)
                           ? ("lattix::souffle::fn::sym_lt(" + st + ", " + l + ", " + r + ")")
                           : ("((" + l + ") < (" + r + "))");
            case BinaryConstraintOp::Le:
                return (lt.base == BaseType::Symbol)
                           ? ("lattix::souffle::fn::sym_le(" + st + ", " + l + ", " + r + ")")
                           : ("((" + l + ") <= (" + r + "))");
            case BinaryConstraintOp::Gt:
                return (lt.base == BaseType::Symbol)
                           ? ("lattix::souffle::fn::sym_gt(" + st + ", " + l + ", " + r + ")")
                           : ("((" + l + ") > (" + r + "))");
            case BinaryConstraintOp::Ge:
                return (lt.base == BaseType::Symbol)
                           ? ("lattix::souffle::fn::sym_ge(" + st + ", " + l + ", " + r + ")")
                           : ("((" + l + ") >= (" + r + "))");
            case BinaryConstraintOp::Match:
                return "lattix::souffle::fn::match(" + st + ", " + l + ", " + r + ")";
            case BinaryConstraintOp::NotMatch:
                return "lattix::souffle::not_match(" + st + ", " + l + ", " + r + ")";
            case BinaryConstraintOp::Contains:
                return "lattix::souffle::fn::contains(" + st + ", " + l + ", " + r + ")";
            case BinaryConstraintOp::NotContains:
                return "(!lattix::souffle::fn::contains(" + st + ", " + l + ", " + r + "))";
        }
        return "true";
    }

    // ------------------------------------------------------------------------
    // Pattern Destructuring & Lifting Helpers
    // ------------------------------------------------------------------------
    static bool is_range_expr(const Expr& e) {
        if (const auto* f = std::get_if<IntrinsicFunctorExpr>(&e.node)) {
            return f->name == "range";
        }
        return false;
    }

    static bool is_destructure_pattern(const Expr& e) {
        return std::holds_alternative<VarExpr>(e.node) ||
               std::holds_alternative<WildcardExpr>(e.node) ||
               std::holds_alternative<NilExpr>(e.node) ||
               std::holds_alternative<RecordInitExpr>(e.node) ||
               std::holds_alternative<BranchInitExpr>(e.node);
    }

    // Checks if an expression contains any unbound variable (outside aggregates)
    static bool has_unbound_var(const Expr& e, const std::unordered_set<std::string>& grounded) {
        std::unordered_set<std::string> vars;
        collect_vars_in_expr(e, vars, false);
        for (const auto& v : vars) {
            if (!grounded.contains(v)) return true;
        }
        return false;
    }

    // Checks if a pattern expression can be destructured given `grounded` (i.e. all non-pattern
    // sub-expressions inside it have their free vars grounded).
    static bool can_destructure_pattern(
        const Expr& e,
        const std::unordered_set<std::string>& grounded) {
        if (std::holds_alternative<VarExpr>(e.node) ||
            std::holds_alternative<WildcardExpr>(e.node) ||
            std::holds_alternative<NilExpr>(e.node)) {
            return true;
        }
        if (const auto* r = std::get_if<RecordInitExpr>(&e.node)) {
            for (const auto& f : r->fields) {
                if (f && !can_destructure_pattern(*f, grounded)) return false;
            }
            return true;
        }
        if (const auto* b = std::get_if<BranchInitExpr>(&e.node)) {
            for (const auto& a : b->args) {
                if (a && !can_destructure_pattern(*a, grounded)) return false;
            }
            return true;
        }
        return !has_unbound_var(e, grounded);
    }

    static void collect_pattern_vars(const Expr& e, std::unordered_set<std::string>& out) {
        if (const auto* v = std::get_if<VarExpr>(&e.node)) {
            out.insert(v->name);
        } else if (const auto* r = std::get_if<RecordInitExpr>(&e.node)) {
            for (const auto& f : r->fields) if (f) collect_pattern_vars(*f, out);
        } else if (const auto* b = std::get_if<BranchInitExpr>(&e.node)) {
            for (const auto& a : b->args) if (a) collect_pattern_vars(*a, out);
        }
    }

    void emit_destructure(
        const Expr& pat,
        const std::string& val_cpp,
        const SemType& val_type,
        const RuleTypeMap& tm,
        std::unordered_set<std::string>& grounded,
        std::vector<lattix::compiler::BodyItem>& out_items,
        SourceSpan span) {
        if (std::holds_alternative<WildcardExpr>(pat.node)) {
            return;
        }
        if (const auto* v = std::get_if<VarExpr>(&pat.node)) {
            if (!grounded.contains(v->name)) {
                grounded.insert(v->name);
                lattix::compiler::Pattern p;
                p.kind = lattix::compiler::PatternKind::Var;
                p.name = mangle_var_name(v->name);
                p.raw_text = p.name;
                p.span = span;
                out_items.push_back(lattix::compiler::CondClause{
                    lattix::compiler::CondClause::Kind::Let, std::move(p), val_cpp, span});
            } else {
                out_items.push_back(lattix::compiler::CondClause{
                    lattix::compiler::CondClause::Kind::If,
                    lattix::compiler::Pattern{},
                    "((" + mangle_var_name(v->name) + ") == (" + val_cpp + "))",
                    span});
            }
            return;
        }
        if (std::holds_alternative<NilExpr>(pat.node)) {
            out_items.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::If,
                lattix::compiler::Pattern{},
                "((" + val_cpp + ") == lattix::souffle::NIL_RECORD)",
                span});
            return;
        }
        if (const auto* rec = std::get_if<RecordInitExpr>(&pat.node)) {
            std::string tmp = fresh_name("__srec_");
            lattix::compiler::Pattern tp;
            tp.kind = lattix::compiler::PatternKind::Var;
            tp.name = tmp;
            tp.raw_text = tmp;
            tp.span = span;
            out_items.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::Let, std::move(tp), val_cpp, span});
            out_items.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::If,
                lattix::compiler::Pattern{},
                "(" + tmp + " != lattix::souffle::NIL_RECORD)",
                span});
            auto ftypes = record_field_types_of(val_type, rec->fields.size());
            for (std::size_t i = 0; i < rec->fields.size(); ++i) {
                if (!rec->fields[i] || std::holds_alternative<WildcardExpr>(rec->fields[i]->node)) {
                    continue;
                }
                SemType ft = ftypes[i].known() ? ftypes[i] : type_of_expr(*rec->fields[i], tm);
                std::string f_cpp =
                    "lattix::souffle::from_domain<" + ft.cpp_type() +
                    ">(lattix::souffle::active_ctx().rec_tab.unpack_record_field(" + tmp + ", " +
                    std::to_string(i) + "))";
                emit_destructure(*rec->fields[i], f_cpp, ft, tm, grounded, out_items, span);
            }
            return;
        }
        if (const auto* br = std::get_if<BranchInitExpr>(&pat.node)) {
            const auto* binfo = tenv_.find_branch(br->branch);
            if (!binfo) {
                throw CompileError(pat.span, "unknown ADT branch `$" + br->branch.str() + "`");
            }
            std::string tmp = fresh_name("__sadt_");
            lattix::compiler::Pattern tp;
            tp.kind = lattix::compiler::PatternKind::Var;
            tp.name = tmp;
            tp.raw_text = tmp;
            tp.span = span;
            out_items.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::Let, std::move(tp), val_cpp, span});
            out_items.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::If,
                lattix::compiler::Pattern{},
                "(lattix::souffle::active_ctx().rec_tab.adt_branch(" + tmp + ") == " +
                    std::to_string(binfo->tag) + ")",
                span});
            for (std::size_t i = 0; i < br->args.size(); ++i) {
                if (!br->args[i] || std::holds_alternative<WildcardExpr>(br->args[i]->node)) {
                    continue;
                }
                SemType ft = (i < binfo->field_types.size())
                                 ? tenv_.sem_type_of(binfo->field_types[i])
                                 : type_of_expr(*br->args[i], tm);
                std::string f_cpp =
                    "lattix::souffle::from_domain<" + ft.cpp_type() +
                    ">(lattix::souffle::active_ctx().rec_tab.unpack_adt_field(" + tmp + ", " +
                    std::to_string(i) + "))";
                emit_destructure(*br->args[i], f_cpp, ft, tm, grounded, out_items, span);
            }
            return;
        }
        // Fallback: fully grounded value expression comparison
        std::string p_cpp = emit_cpp_expr(pat, tm);
        out_items.push_back(lattix::compiler::CondClause{
            lattix::compiler::CondClause::Kind::If,
            lattix::compiler::Pattern{},
            "((" + p_cpp + ") == (" + val_cpp + "))",
            span});
    }

    // ------------------------------------------------------------------------
    // Core Conjunction Lowering (used for BOTH top-level rules & aggregate bodies!)
    // ------------------------------------------------------------------------
    struct LiftedAgg {
        std::string result_var;      // variable receiving aggregate result (may be fresh)
        bool result_var_is_fresh = false;
        SemType result_type;
        AggregateExpr agg;
        SourceSpan span;
    };

    struct LiftedRange {
        ExprPtr lhs; // target pattern / var receiving range element
        SemType elem_type;
        std::vector<ExprPtr> range_args; // 2 or 3 args
        SourceSpan span;
    };

    struct SchedAtom {
        Atom atom;
        std::vector<std::pair<std::string, std::pair<ExprPtr, SemType>>> deferred_pats;
    };

    // Recursively lifts nested AggregateExpr and range(...) out of an expression
    void lift_special_exprs(
        ExprPtr& ep,
        bool is_top_eq_rhs,
        std::vector<LiftedAgg>& lifted_aggs,
        std::vector<LiftedRange>& lifted_ranges,
        RuleTypeMap& tm) {
        if (!ep) return;
        if (!is_top_eq_rhs) {
            if (auto* ag = std::get_if<AggregateExpr>(&ep->node)) {
                SemType st = type_of_expr(*ep, tm);
                std::string fv = fresh_name("__aggv_");
                tm.var_types[fv] = st;
                LiftedAgg la;
                la.result_var = fv;
                la.result_var_is_fresh = true;
                la.result_type = st;
                la.agg = AggregateExpr{
                    ag->op,
                    ag->target_expr ? clone_expr(*ag->target_expr) : nullptr,
                    clone_literal_list(ag->body)};
                la.span = ep->span;
                lifted_aggs.push_back(std::move(la));
                auto repl = std::make_unique<Expr>();
                repl->node = VarExpr{fv};
                repl->span = ep->span;
                tm.expr_types[repl.get()] = st;
                ep = std::move(repl);
                return;
            }
            if (is_range_expr(*ep)) {
                auto& fn = std::get<IntrinsicFunctorExpr>(ep->node);
                for (auto& a : fn.args) lift_special_exprs(a, false, lifted_aggs, lifted_ranges, tm);
                SemType st = type_of_expr(*ep, tm);
                std::string fv = fresh_name("__rngv_");
                tm.var_types[fv] = st;
                auto lhs_v = std::make_unique<Expr>();
                lhs_v->node = VarExpr{fv};
                lhs_v->span = ep->span;
                tm.expr_types[lhs_v.get()] = st;
                lifted_ranges.push_back(LiftedRange{
                    std::move(lhs_v), st, clone_expr_list(fn.args), ep->span});
                auto repl = std::make_unique<Expr>();
                repl->node = VarExpr{fv};
                repl->span = ep->span;
                tm.expr_types[repl.get()] = st;
                ep = std::move(repl);
                return;
            }
        }
        std::visit(
            [&](auto& n) {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, UnaryExpr>) {
                    lift_special_exprs(n.operand, false, lifted_aggs, lifted_ranges, tm);
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    lift_special_exprs(n.lhs, false, lifted_aggs, lifted_ranges, tm);
                    lift_special_exprs(n.rhs, false, lifted_aggs, lifted_ranges, tm);
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                     std::is_same_v<T, UserFunctorExpr> ||
                                     std::is_same_v<T, BranchInitExpr>) {
                    for (auto& a : n.args) lift_special_exprs(a, false, lifted_aggs, lifted_ranges, tm);
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    for (auto& f : n.fields) lift_special_exprs(f, false, lifted_aggs, lifted_ranges, tm);
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    lift_special_exprs(n.expr, false, lifted_aggs, lifted_ranges, tm);
                }
            },
            ep->node);
    }

    void lower_top_clause(const Clause& cl) {
        if (cl.body.empty()) {
            // Pure fact (may still contain range(...) or aggregates in heads!)
            std::vector<Atom> heads;
            for (const auto& h : cl.heads) heads.push_back(clone_atom(h));
            std::vector<BodyLiteral> empty_body;
            lower_conjunction_rule(heads, empty_body, cl.span);
            return;
        }
        auto branches = expand_body_to_dnf(cl.body);
        for (auto& conj : branches) {
            std::vector<Atom> heads;
            for (const auto& h : cl.heads) heads.push_back(clone_atom(h));
            lower_conjunction_rule(heads, conj, cl.span);
        }
    }

    void lower_conjunction_rule(
        std::vector<Atom>& heads,
        std::vector<BodyLiteral>& conj,
        SourceSpan span) {
        // Check BooleanConstraint(false) -> drop branch
        std::vector<BodyLiteral> filtered;
        for (auto& lit : conj) {
            if (const auto* bc = std::get_if<BooleanConstraint>(&lit.node)) {
                if (!bc->value) return;
                continue;
            }
            filtered.push_back(std::move(lit));
        }

        // Infer types across heads + body
        RuleTypeMap tm = infer_types(heads, filtered);

        // Lower body items with empty initial grounded set
        std::unordered_set<std::string> initial_grounded;
        std::vector<lattix::compiler::BodyItem> lattix_body;
        std::unordered_set<std::string> head_vars;
        for (const auto& h : heads) {
            for (const auto& a : h.args) if (a) collect_vars_in_expr(*a, head_vars, false);
        }

        // Lift aggregates / range from head expressions too
        std::vector<LiftedAgg> head_aggs;
        std::vector<LiftedRange> head_ranges;
        for (auto& h : heads) {
            for (auto& a : h.args) lift_special_exprs(a, false, head_aggs, head_ranges, tm);
        }

        auto saved_heads = current_head_rels_;
        current_head_rels_.clear();
        for (const auto& h : heads) current_head_rels_.insert(h.rel.str());

        bool ok = lower_conjunction_body(
            filtered, head_vars, std::move(head_aggs), std::move(head_ranges),
            tm, initial_grounded, lattix_body, span);
        current_head_rels_ = std::move(saved_heads);
        if (!ok) {
            return;
        }

        // Emit Lattix RuleDecl with lowered heads
        lattix::compiler::RuleDecl rd;
        rd.span = span;
        rd.body = std::move(lattix_body);
        for (const auto& h : heads) {
            const auto& rm = lookup_rel(h.rel);
            lattix::compiler::HeadClause hc;
            hc.rel = rm.cpp_name;
            hc.span = h.span;
            if (rm.is_nullary) {
                hc.args.push_back("uint8_t{0}");
            } else {
                for (std::size_t i = 0; i < h.args.size(); ++i) {
                    std::string val = emit_cpp_expr(*h.args[i], tm);
                    if (rm.lattice_sub && i == rm.lattice_sub->val_col && rm.lattice_sub->is_min) {
                        val = "lattix::Dual<" + rm.attr_sem_types[i].cpp_type() + ">(" + val + ")";
                    }
                    hc.args.push_back(std::move(val));
                }
            }
            rd.heads.push_back(std::move(hc));
        }
        lattix_rules_.push_back(std::move(rd));
    }

    bool lower_conjunction_body(
        std::vector<BodyLiteral>& lits,
        const std::unordered_set<std::string>& exported_vars,
        std::vector<LiftedAgg> extra_aggs,
        std::vector<LiftedRange> extra_ranges,
        RuleTypeMap& tm,
        std::unordered_set<std::string>& grounded,
        std::vector<lattix::compiler::BodyItem>& out_body,
        SourceSpan span) {
        std::vector<Atom> pos_atoms;
        std::vector<Atom> neg_atoms;
        std::vector<BinaryConstraint> eq_constraints;
        std::vector<BinaryConstraint> filter_constraints;
        std::vector<LiftedAgg> aggs = std::move(extra_aggs);
        std::vector<LiftedRange> ranges = std::move(extra_ranges);

        // Classify literals and lift nested aggregates, ranges, and atom record/ADT patterns
        for (auto& lit : lits) {
            if (const auto* bc = std::get_if<BooleanConstraint>(&lit.node)) {
                if (!bc->value) return false;
                continue;
            }
            if (auto* a = std::get_if<Atom>(&lit.node)) {
                const auto& rm = lookup_rel(a->rel);
                for (std::size_t i = 0; i < a->args.size(); ++i) {
                    lift_special_exprs(a->args[i], false, aggs, ranges, tm);
                    if (!a->args[i]) continue;
                    // Record/ADT patterns or compound variable-referencing expressions inside positive
                    // atom args (e.g. `tak(X-1, Y, Z, ...)` or `tak(N, 0, N+1, ...)`) -> extract to
                    // temp var + Eq so cyclic expression dependencies & self-refs schedule cleanly!
                    bool extract_arg =
                        std::holds_alternative<RecordInitExpr>(a->args[i]->node) ||
                        std::holds_alternative<BranchInitExpr>(a->args[i]->node);
                    if (!extract_arg &&
                        !std::holds_alternative<VarExpr>(a->args[i]->node) &&
                        !std::holds_alternative<WildcardExpr>(a->args[i]->node)) {
                        std::unordered_set<std::string> arg_vars;
                        collect_vars_in_expr(*a->args[i], arg_vars, false);
                        if (!arg_vars.empty()) extract_arg = true;
                    }
                    if (extract_arg) {
                        std::string tv = fresh_name("__sapat_");
                        SemType st = rm.attr_sem_types[i];
                        tm.var_types[tv] = st;
                        auto tv_expr1 = std::make_unique<Expr>();
                        tv_expr1->node = VarExpr{tv};
                        tv_expr1->span = a->args[i]->span;
                        tm.expr_types[tv_expr1.get()] = st;
                        auto tv_expr2 = std::make_unique<Expr>();
                        tv_expr2->node = VarExpr{tv};
                        tv_expr2->span = a->args[i]->span;
                        tm.expr_types[tv_expr2.get()] = st;
                        eq_constraints.push_back(BinaryConstraint{
                            BinaryConstraintOp::Eq,
                            std::move(tv_expr1),
                            std::move(a->args[i]),
                            a->span});
                        a->args[i] = std::move(tv_expr2);
                    }
                }
                pos_atoms.push_back(std::move(*a));
            } else if (auto* neg = std::get_if<NegationLit>(&lit.node)) {
                if (neg->inner) {
                    if (auto* na = std::get_if<Atom>(&neg->inner->node)) {
                        for (auto& arg : na->args) lift_special_exprs(arg, false, aggs, ranges, tm);
                        neg_atoms.push_back(std::move(*na));
                    } else if (auto* nbc = std::get_if<BinaryConstraint>(&neg->inner->node)) {
                        BinaryConstraint flipped{
                            negate_constraint_op(nbc->op),
                            std::move(nbc->lhs),
                            std::move(nbc->rhs),
                            nbc->span};
                        lift_special_exprs(flipped.lhs, false, aggs, ranges, tm);
                        lift_special_exprs(flipped.rhs, false, aggs, ranges, tm);
                        if (flipped.op == BinaryConstraintOp::Eq) {
                            eq_constraints.push_back(std::move(flipped));
                        } else {
                            filter_constraints.push_back(std::move(flipped));
                        }
                    } else if (const auto* nbool = std::get_if<BooleanConstraint>(&neg->inner->node)) {
                        if (nbool->value) return false;
                    }
                }
            } else if (auto* bc = std::get_if<BinaryConstraint>(&lit.node)) {
                if (bc->op == BinaryConstraintOp::Eq && bc->lhs && bc->rhs) {
                    // Check direct `x = agg` / `agg = x`
                    if (auto* rag = std::get_if<AggregateExpr>(&bc->rhs->node)) {
                        lift_special_exprs(bc->lhs, false, aggs, ranges, tm);
                        SemType st = type_of_expr(*bc->rhs, tm);
                        if (const auto* lv = std::get_if<VarExpr>(&bc->lhs->node)) {
                            aggs.push_back(LiftedAgg{
                                lv->name, false, st,
                                AggregateExpr{rag->op, rag->target_expr ? clone_expr(*rag->target_expr) : nullptr,
                                              clone_literal_list(rag->body)},
                                bc->span});
                        } else {
                            std::string fv = fresh_name("__aggv_");
                            tm.var_types[fv] = st;
                            aggs.push_back(LiftedAgg{
                                fv, true, st,
                                AggregateExpr{rag->op, rag->target_expr ? clone_expr(*rag->target_expr) : nullptr,
                                              clone_literal_list(rag->body)},
                                bc->span});
                            if (!std::holds_alternative<WildcardExpr>(bc->lhs->node)) {
                                auto fve = std::make_unique<Expr>();
                                fve->node = VarExpr{fv};
                                fve->span = bc->span;
                                tm.expr_types[fve.get()] = st;
                                eq_constraints.push_back(BinaryConstraint{
                                    BinaryConstraintOp::Eq, std::move(bc->lhs), std::move(fve), bc->span});
                            }
                        }
                        continue;
                    }
                    if (auto* lag = std::get_if<AggregateExpr>(&bc->lhs->node)) {
                        lift_special_exprs(bc->rhs, false, aggs, ranges, tm);
                        SemType st = type_of_expr(*bc->lhs, tm);
                        if (const auto* rv = std::get_if<VarExpr>(&bc->rhs->node)) {
                            aggs.push_back(LiftedAgg{
                                rv->name, false, st,
                                AggregateExpr{lag->op, lag->target_expr ? clone_expr(*lag->target_expr) : nullptr,
                                              clone_literal_list(lag->body)},
                                bc->span});
                        } else {
                            std::string fv = fresh_name("__aggv_");
                            tm.var_types[fv] = st;
                            aggs.push_back(LiftedAgg{
                                fv, true, st,
                                AggregateExpr{lag->op, lag->target_expr ? clone_expr(*lag->target_expr) : nullptr,
                                              clone_literal_list(lag->body)},
                                bc->span});
                            if (!std::holds_alternative<WildcardExpr>(bc->rhs->node)) {
                                auto fve = std::make_unique<Expr>();
                                fve->node = VarExpr{fv};
                                fve->span = bc->span;
                                tm.expr_types[fve.get()] = st;
                                eq_constraints.push_back(BinaryConstraint{
                                    BinaryConstraintOp::Eq, std::move(fve), std::move(bc->rhs), bc->span});
                            }
                        }
                        continue;
                    }
                    // Check direct `x = range(...)` / `range(...) = x`
                    if (is_range_expr(*bc->rhs)) {
                        lift_special_exprs(bc->lhs, false, aggs, ranges, tm);
                        auto& rfn = std::get<IntrinsicFunctorExpr>(bc->rhs->node);
                        for (auto& a : rfn.args) lift_special_exprs(a, false, aggs, ranges, tm);
                        SemType st = type_of_expr(*bc->rhs, tm);
                        ranges.push_back(LiftedRange{
                            std::move(bc->lhs), st, std::move(rfn.args), bc->span});
                        continue;
                    }
                    if (is_range_expr(*bc->lhs)) {
                        lift_special_exprs(bc->rhs, false, aggs, ranges, tm);
                        auto& lfn = std::get<IntrinsicFunctorExpr>(bc->lhs->node);
                        for (auto& a : lfn.args) lift_special_exprs(a, false, aggs, ranges, tm);
                        SemType st = type_of_expr(*bc->lhs, tm);
                        ranges.push_back(LiftedRange{
                            std::move(bc->rhs), st, std::move(lfn.args), bc->span});
                        continue;
                    }
                    lift_special_exprs(bc->lhs, false, aggs, ranges, tm);
                    lift_special_exprs(bc->rhs, false, aggs, ranges, tm);
                    eq_constraints.push_back(std::move(*bc));
                } else {
                    lift_special_exprs(bc->lhs, false, aggs, ranges, tm);
                    lift_special_exprs(bc->rhs, false, aggs, ranges, tm);
                    filter_constraints.push_back(std::move(*bc));
                }
            }
        }

        // Compute `outer_groundable`: all variables groundable WITHOUT aggregates
        std::unordered_set<std::string> outer_groundable = grounded;
        for (int iter = 0; iter < 32; ++iter) {
            std::size_t before = outer_groundable.size();
            for (const auto& a : pos_atoms) {
                for (const auto& arg : a.args) {
                    if (arg) {
                        if (const auto* v = std::get_if<VarExpr>(&arg->node)) {
                            outer_groundable.insert(v->name);
                        }
                    }
                }
            }
            for (const auto& r : ranges) {
                bool ok = true;
                for (const auto& ra : r.range_args) {
                    if (ra && has_unbound_var(*ra, outer_groundable)) ok = false;
                }
                if (ok && r.lhs) collect_pattern_vars(*r.lhs, outer_groundable);
            }
            for (const auto& eq : eq_constraints) {
                if (eq.lhs && eq.rhs) {
                    if (!has_unbound_var(*eq.rhs, outer_groundable) &&
                        can_destructure_pattern(*eq.lhs, outer_groundable)) {
                        collect_pattern_vars(*eq.lhs, outer_groundable);
                    }
                    if (!has_unbound_var(*eq.lhs, outer_groundable) &&
                        can_destructure_pattern(*eq.rhs, outer_groundable)) {
                        collect_pattern_vars(*eq.rhs, outer_groundable);
                    }
                }
            }
            if (outer_groundable.size() == before) break;
        }

        // Collect all variables mentioned outside each aggregate (for witness detection!)
        std::unordered_set<std::string> non_agg_vars = exported_vars;
        for (const auto& a : pos_atoms) {
            for (const auto& arg : a.args) if (arg) collect_vars_in_expr(*arg, non_agg_vars, false);
        }
        for (const auto& a : neg_atoms) {
            for (const auto& arg : a.args) if (arg) collect_vars_in_expr(*arg, non_agg_vars, false);
        }
        for (const auto& eq : eq_constraints) {
            if (eq.lhs) collect_vars_in_expr(*eq.lhs, non_agg_vars, false);
            if (eq.rhs) collect_vars_in_expr(*eq.rhs, non_agg_vars, false);
        }
        for (const auto& fc : filter_constraints) {
            if (fc.lhs) collect_vars_in_expr(*fc.lhs, non_agg_vars, false);
            if (fc.rhs) collect_vars_in_expr(*fc.rhs, non_agg_vars, false);
        }
        for (const auto& r : ranges) {
            if (r.lhs) collect_vars_in_expr(*r.lhs, non_agg_vars, false);
            for (const auto& ra : r.range_args) if (ra) collect_vars_in_expr(*ra, non_agg_vars, false);
        }

        // Grounding-aware scheduler loop
        std::vector<bool> used_pos(pos_atoms.size(), false);
        std::vector<bool> used_neg(neg_atoms.size(), false);
        std::vector<bool> used_eq(eq_constraints.size(), false);
        std::vector<bool> used_filt(filter_constraints.size(), false);
        std::vector<bool> used_rng(ranges.size(), false);
        std::vector<bool> used_agg(aggs.size(), false);

        auto all_done = [&]() {
            auto all_true = [](const std::vector<bool>& v) {
                return std::all_of(v.begin(), v.end(), [](bool b) { return b; });
            };
            return all_true(used_pos) && all_true(used_neg) && all_true(used_eq) &&
                   all_true(used_filt) && all_true(used_rng) && all_true(used_agg);
        };

        // Precompute grouping vars and witness vars for each aggregate
        std::unordered_set<std::string> all_agg_result_vars;
        for (const auto& ag : aggs) all_agg_result_vars.insert(ag.result_var);

        std::vector<std::vector<std::string>> agg_group_vars(aggs.size());
        std::vector<std::vector<std::string>> agg_witness_vars(aggs.size());
        for (std::size_t i = 0; i < aggs.size(); ++i) {
            std::unordered_set<std::string> inner_v;
            if (aggs[i].agg.target_expr) collect_vars_in_expr(*aggs[i].agg.target_expr, inner_v, true);
            for (const auto& bl : aggs[i].agg.body) collect_vars_in_literal(bl, inner_v, true);

            std::vector<std::string> sorted_iv(inner_v.begin(), inner_v.end());
            std::sort(sorted_iv.begin(), sorted_iv.end());
            for (const auto& v : sorted_iv) {
                if (outer_groundable.contains(v)) {
                    agg_group_vars[i].push_back(v);
                } else if (non_agg_vars.contains(v) && !all_agg_result_vars.contains(v)) {
                    agg_witness_vars[i].push_back(v);
                }
            }
        }

        while (!all_done()) {
            bool progress = false;

            // Priority 1: Fully grounded filter constraints
            for (std::size_t i = 0; i < filter_constraints.size(); ++i) {
                if (used_filt[i]) continue;
                const auto& fc = filter_constraints[i];
                if (fc.lhs && has_unbound_var(*fc.lhs, grounded)) continue;
                if (fc.rhs && has_unbound_var(*fc.rhs, grounded)) continue;
                used_filt[i] = true;
                out_body.push_back(lattix::compiler::CondClause{
                    lattix::compiler::CondClause::Kind::If,
                    lattix::compiler::Pattern{},
                    emit_constraint_cond(fc, tm),
                    fc.span});
                progress = true;
            }
            if (progress) continue;

            // Priority 2: Fully grounded Eq checks OR progress-making Eq unifications / destructurings
            for (std::size_t i = 0; i < eq_constraints.size(); ++i) {
                if (used_eq[i]) continue;
                const auto& eq = eq_constraints[i];
                if (!eq.lhs || !eq.rhs) { used_eq[i] = true; progress = true; continue; }
                bool l_ground = !has_unbound_var(*eq.lhs, grounded);
                bool r_ground = !has_unbound_var(*eq.rhs, grounded);
                if (l_ground && r_ground) {
                    used_eq[i] = true;
                    out_body.push_back(lattix::compiler::CondClause{
                        lattix::compiler::CondClause::Kind::If,
                        lattix::compiler::Pattern{},
                        emit_constraint_cond(eq, tm),
                        eq.span});
                    progress = true;
                    break;
                }
                if (r_ground && can_destructure_pattern(*eq.lhs, grounded)) {
                    used_eq[i] = true;
                    std::string r_cpp = emit_cpp_expr(*eq.rhs, tm);
                    emit_destructure(*eq.lhs, r_cpp, type_of_expr(*eq.rhs, tm), tm, grounded, out_body, eq.span);
                    progress = true;
                    break;
                }
                if (l_ground && can_destructure_pattern(*eq.rhs, grounded)) {
                    used_eq[i] = true;
                    std::string l_cpp = emit_cpp_expr(*eq.lhs, tm);
                    emit_destructure(*eq.rhs, l_cpp, type_of_expr(*eq.lhs, tm), tm, grounded, out_body, eq.span);
                    progress = true;
                    break;
                }
            }
            if (progress) continue;

            // Priority 3: Ready positive atoms (prefer highest bound ratio / fewest unbound vars)
            std::size_t best_pos = pos_atoms.size();
            int best_score = std::numeric_limits<int>::max();
            for (std::size_t i = 0; i < pos_atoms.size(); ++i) {
                if (used_pos[i]) continue;
                const auto& a = pos_atoms[i];
                bool ready = true;
                int unbound = 0;
                int bound = 0;
                for (const auto& arg : a.args) {
                    if (!arg || std::holds_alternative<WildcardExpr>(arg->node)) continue;
                    if (const auto* v = std::get_if<VarExpr>(&arg->node)) {
                        if (grounded.contains(v->name)) ++bound;
                        else ++unbound;
                    } else {
                        if (has_unbound_var(*arg, grounded)) {
                            ready = false;
                            break;
                        }
                        ++bound;
                    }
                }
                if (!ready) continue;
                int score = unbound * 10 - bound * 3;
                if (score < best_score) {
                    best_score = score;
                    best_pos = i;
                }
            }
            if (best_pos < pos_atoms.size()) {
                used_pos[best_pos] = true;
                emit_positive_atom(pos_atoms[best_pos], tm, grounded, out_body);
                progress = true;
                continue;
            }

            // Priority 4: Ready range(...) generators
            for (std::size_t i = 0; i < ranges.size(); ++i) {
                if (used_rng[i]) continue;
                const auto& rg = ranges[i];
                bool ready = true;
                for (const auto& ra : rg.range_args) {
                    if (ra && has_unbound_var(*ra, grounded)) { ready = false; break; }
                }
                if (!ready) continue;
                used_rng[i] = true;
                emit_range_generator(rg, tm, grounded, out_body);
                progress = true;
                break;
            }
            if (progress) continue;

            // Priority 5: Ready negated atoms (all non-wildcard/non-local-only vars grounded)
            for (std::size_t i = 0; i < neg_atoms.size(); ++i) {
                if (used_neg[i]) continue;
                const auto& na = neg_atoms[i];
                if (can_emit_negated_atom(na, grounded, exported_vars, neg_atoms, i)) {
                    used_neg[i] = true;
                    emit_negated_atom(na, tm, grounded, out_body);
                    progress = true;
                    break;
                }
            }
            if (progress) continue;

            // Priority 6: Ready aggregates (all outer-groundable grouping vars are now grounded!)
            for (std::size_t i = 0; i < aggs.size(); ++i) {
                if (used_agg[i]) continue;
                bool ready = true;
                for (const auto& gv : agg_group_vars[i]) {
                    if (!grounded.contains(gv)) { ready = false; break; }
                }
                if (!ready) continue;
                used_agg[i] = true;
                emit_aggregate(aggs[i], agg_group_vars[i], agg_witness_vars[i], tm, grounded, out_body);
                progress = true;
                break;
            }
            if (progress) continue;

            // If a negated atom still has ungrounded variables that are existential-only, emit it
            for (std::size_t i = 0; i < neg_atoms.size(); ++i) {
                if (used_neg[i]) continue;
                used_neg[i] = true;
                emit_negated_atom(neg_atoms[i], tm, grounded, out_body);
                progress = true;
                break;
            }
            if (progress) continue;

            // If we reach here, some constraint/atom has genuinely ungrounded variables
            throw CompileError(span, "unable to ground all variables in Souffle rule body");
        }

        return true;
    }

    void emit_positive_atom(
        const Atom& a,
        const RuleTypeMap& tm,
        std::unordered_set<std::string>& grounded,
        std::vector<lattix::compiler::BodyItem>& out_body) {
        const auto& rm = lookup_rel(a.rel);
        lattix::compiler::BodyClause bc;
        bc.rel = rm.cpp_name;
        bc.span = a.span;

        if (rm.is_nullary) {
            bc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "uint8_t{0}", a.span});
            out_body.push_back(std::move(bc));
            return;
        }

        std::vector<lattix::compiler::CondClause> post_conds;
        for (std::size_t i = 0; i < a.args.size(); ++i) {
            const auto& arg = a.args[i];
            const bool is_dual_lat =
                rm.lattice_sub.has_value() && i == rm.lattice_sub->val_col && rm.lattice_sub->is_min;

            if (!arg || std::holds_alternative<WildcardExpr>(arg->node)) {
                bc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", a.span});
                continue;
            }
            if (const auto* v = std::get_if<VarExpr>(&arg->node)) {
                if (is_dual_lat) {
                    if (grounded.contains(v->name)) {
                        bc.args.push_back(lattix::compiler::BodyClauseArg{
                            false, {},
                            "lattix::Dual<" + rm.attr_sem_types[i].cpp_type() + ">(" +
                                mangle_var_name(v->name) + ")",
                            arg->span});
                    } else {
                        std::string dw = fresh_name("__dual_");
                        bc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, dw, arg->span});
                        grounded.insert(v->name);
                        lattix::compiler::Pattern p;
                        p.kind = lattix::compiler::PatternKind::Var;
                        p.name = mangle_var_name(v->name);
                        p.raw_text = p.name;
                        p.span = arg->span;
                        post_conds.push_back(lattix::compiler::CondClause{
                            lattix::compiler::CondClause::Kind::Let, std::move(p), dw + ".value", arg->span});
                    }
                } else {
                    bc.args.push_back(lattix::compiler::BodyClauseArg{
                        false, {}, mangle_var_name(v->name), arg->span});
                    grounded.insert(v->name);
                }
            } else {
                std::string expr_cpp = emit_cpp_expr(*arg, tm);
                if (is_dual_lat) {
                    expr_cpp = "lattix::Dual<" + rm.attr_sem_types[i].cpp_type() + ">(" + expr_cpp + ")";
                }
                bc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, std::move(expr_cpp), arg->span});
            }
        }
        out_body.push_back(std::move(bc));
        for (auto& pc : post_conds) out_body.push_back(std::move(pc));
    }

    void emit_range_generator(
        const LiftedRange& rg,
        const RuleTypeMap& tm,
        std::unordered_set<std::string>& grounded,
        std::vector<lattix::compiler::BodyItem>& out_body) {
        if (rg.range_args.size() < 2 || rg.range_args.size() > 3) {
            throw CompileError(rg.span, "`range` requires 2 or 3 arguments");
        }
        const std::string ct = rg.elem_type.cpp_type();
        std::ostringstream gexpr;
        gexpr << "lattix::souffle::fn::range<" << ct << ">(static_cast<" << ct << ">("
              << emit_cpp_expr(*rg.range_args[0], tm) << "), static_cast<" << ct << ">("
              << emit_cpp_expr(*rg.range_args[1], tm) << ")";
        if (rg.range_args.size() == 3) {
            gexpr << ", static_cast<" << ct << ">(" << emit_cpp_expr(*rg.range_args[2], tm) << ")";
        }
        gexpr << ")";

        if (rg.lhs) {
            if (const auto* v = std::get_if<VarExpr>(&rg.lhs->node); v && !grounded.contains(v->name)) {
                grounded.insert(v->name);
                lattix::compiler::Pattern p;
                p.kind = lattix::compiler::PatternKind::Var;
                p.name = mangle_var_name(v->name);
                p.raw_text = p.name;
                p.span = rg.span;
                out_body.push_back(lattix::compiler::GeneratorClause{std::move(p), gexpr.str(), rg.span});
                return;
            }
        }
        std::string tmp = fresh_name("__rg_");
        lattix::compiler::Pattern tp;
        tp.kind = lattix::compiler::PatternKind::Var;
        tp.name = tmp;
        tp.raw_text = tmp;
        tp.span = rg.span;
        out_body.push_back(lattix::compiler::GeneratorClause{std::move(tp), gexpr.str(), rg.span});
        if (rg.lhs) {
            emit_destructure(*rg.lhs, tmp, rg.elem_type, tm, grounded, out_body, rg.span);
        }
    }

    static bool can_emit_negated_atom(
        const Atom& na,
        const std::unordered_set<std::string>& grounded,
        const std::unordered_set<std::string>& exported_vars,
        const std::vector<Atom>& /*all_negs*/,
        std::size_t /*idx*/) {
        std::unordered_set<std::string> vars;
        for (const auto& arg : na.args) {
            if (arg) collect_vars_in_expr(*arg, vars, false);
        }
        for (const auto& v : vars) {
            if (!grounded.contains(v) && exported_vars.contains(v)) {
                return false;
            }
        }
        // Also ensure any complex expression inside negated atom has all vars grounded
        for (const auto& arg : na.args) {
            if (!arg || std::holds_alternative<WildcardExpr>(arg->node) ||
                std::holds_alternative<VarExpr>(arg->node)) {
                continue;
            }
            if (std::holds_alternative<RecordInitExpr>(arg->node) ||
                std::holds_alternative<BranchInitExpr>(arg->node)) {
                // Can be handled via helper relation if grounded vars are ready
                continue;
            }
            if (has_unbound_var(*arg, grounded)) return false;
        }
        return true;
    }

    void emit_negated_atom(
        const Atom& na,
        const RuleTypeMap& tm,
        const std::unordered_set<std::string>& grounded,
        std::vector<lattix::compiler::BodyItem>& out_body) {
        const auto& rm = lookup_rel(na.rel);
        if (rm.is_nullary) {
            out_body.push_back(lattix::compiler::NegationClause{rm.cpp_name, {"uint8_t{0}"}, na.span});
            return;
        }

        // Check if negated atom needs a stratified helper relation (e.g., unbound record/ADT pattern
        // like `!A(x, [_, 5])` or repeated existential var `!A(x, z, z)`)
        std::unordered_map<std::string, int> ungrounded_var_counts;
        bool needs_helper = false;
        for (const auto& arg : na.args) {
            if (!arg || std::holds_alternative<WildcardExpr>(arg->node)) continue;
            if (const auto* v = std::get_if<VarExpr>(&arg->node)) {
                if (!grounded.contains(v->name)) {
                    if (++ungrounded_var_counts[v->name] > 1) needs_helper = true;
                }
            } else if (has_unbound_var(*arg, grounded) ||
                       std::holds_alternative<RecordInitExpr>(arg->node) ||
                       std::holds_alternative<BranchInitExpr>(arg->node)) {
                // If record/ADT contains any wildcard or unbound var, use helper relation
                bool has_wild_or_unbound = has_unbound_var(*arg, grounded);
                std::function<void(const Expr&)> chk_wild = [&](const Expr& e) {
                    if (std::holds_alternative<WildcardExpr>(e.node)) has_wild_or_unbound = true;
                    else if (const auto* r = std::get_if<RecordInitExpr>(&e.node)) {
                        for (const auto& f : r->fields) if (f) chk_wild(*f);
                    } else if (const auto* b = std::get_if<BranchInitExpr>(&e.node)) {
                        for (const auto& a : b->args) if (a) chk_wild(*a);
                    }
                };
                chk_wild(*arg);
                if (has_wild_or_unbound) needs_helper = true;
            }
        }

        if (needs_helper) {
            // Collect grounded vars referenced in na
            std::unordered_set<std::string> gset;
            for (const auto& arg : na.args) if (arg) collect_vars_in_expr(*arg, gset, false);
            std::vector<std::string> gvars;
            std::vector<SemType> gtypes;
            for (const auto& v : gset) {
                if (grounded.contains(v)) {
                    gvars.push_back(v);
                }
            }
            std::sort(gvars.begin(), gvars.end());
            for (const auto& v : gvars) {
                auto it = tm.var_types.find(v);
                gtypes.push_back(it != tm.var_types.end() ? it->second : SemType{BaseType::Signed, "number", {}});
            }

            const RelMeta& hrel = create_aux_relation("__neg_h_", gtypes, na.span);
            // Build positive rule: __neg_h(gvars...) :- na.
            Atom hh;
            hh.rel.parts = {hrel.canonical_name};
            hh.span = na.span;
            for (const auto& v : gvars) {
                auto ve = std::make_unique<Expr>();
                ve->node = VarExpr{v};
                ve->span = na.span;
                hh.args.push_back(std::move(ve));
            }
            std::vector<Atom> hheads;
            hheads.push_back(std::move(hh));
            std::vector<BodyLiteral> hbody;
            hbody.push_back(BodyLiteral{clone_atom(na), na.span});
            lower_conjunction_rule(hheads, hbody, na.span);

            // Emit !__neg_h(gvars...)
            lattix::compiler::NegationClause nc;
            nc.rel = hrel.cpp_name;
            nc.span = na.span;
            if (gvars.empty()) {
                nc.args.push_back("uint8_t{0}");
            } else {
                for (const auto& v : gvars) nc.args.push_back(mangle_var_name(v));
            }
            out_body.push_back(std::move(nc));
            return;
        }

        lattix::compiler::NegationClause nc;
        nc.rel = rm.cpp_name;
        nc.span = na.span;
        for (std::size_t i = 0; i < na.args.size(); ++i) {
            const auto& arg = na.args[i];
            const bool is_dual_lat =
                rm.lattice_sub.has_value() && i == rm.lattice_sub->val_col && rm.lattice_sub->is_min;
            if (!arg || std::holds_alternative<WildcardExpr>(arg->node)) {
                nc.args.push_back("_");
            } else if (const auto* v = std::get_if<VarExpr>(&arg->node); v && !grounded.contains(v->name)) {
                // Existential single-occurrence var in negated atom => wildcard!
                nc.args.push_back("_");
            } else {
                std::string expr_cpp = emit_cpp_expr(*arg, tm);
                if (is_dual_lat) {
                    expr_cpp = "lattix::Dual<" + rm.attr_sem_types[i].cpp_type() + ">(" + expr_cpp + ")";
                }
                nc.args.push_back(std::move(expr_cpp));
            }
        }
        out_body.push_back(std::move(nc));
    }

    // ------------------------------------------------------------------------
    // Stratified Aggregate Lowering (count / min / max / sum / mean + witnesses + nesting!)
    // ------------------------------------------------------------------------
    static bool contains_agg_or_range(const Expr& e) {
        if (std::holds_alternative<AggregateExpr>(e.node) ||
            std::holds_alternative<UserAggregateExpr>(e.node) ||
            is_range_expr(e)) {
            return true;
        }
        return std::visit(
            [](const auto& n) -> bool {
                using T = std::decay_t<decltype(n)>;
                if constexpr (std::is_same_v<T, UnaryExpr>) {
                    return n.operand && contains_agg_or_range(*n.operand);
                } else if constexpr (std::is_same_v<T, BinaryExpr>) {
                    return (n.lhs && contains_agg_or_range(*n.lhs)) ||
                           (n.rhs && contains_agg_or_range(*n.rhs));
                } else if constexpr (std::is_same_v<T, IntrinsicFunctorExpr> ||
                                     std::is_same_v<T, UserFunctorExpr> ||
                                     std::is_same_v<T, BranchInitExpr>) {
                    for (const auto& a : n.args) if (a && contains_agg_or_range(*a)) return true;
                    return false;
                } else if constexpr (std::is_same_v<T, RecordInitExpr>) {
                    for (const auto& f : n.fields) if (f && contains_agg_or_range(*f)) return true;
                    return false;
                } else if constexpr (std::is_same_v<T, TypeCastExpr>) {
                    return n.expr && contains_agg_or_range(*n.expr);
                } else {
                    return false;
                }
            },
            e.node);
    }

    static bool is_single_atom_agg_branch(const std::vector<BodyLiteral>& br) {
        int atom_cnt = 0;
        for (const auto& bl : br) {
            if (const auto* a = std::get_if<Atom>(&bl.node)) {
                ++atom_cnt;
                for (const auto& arg : a->args) {
                    if (arg && contains_agg_or_range(*arg)) return false;
                }
            } else if (std::holds_alternative<NegationLit>(bl.node)) {
                return false;
            } else if (const auto* bc = std::get_if<BinaryConstraint>(&bl.node)) {
                if (bc->lhs && contains_agg_or_range(*bc->lhs)) return false;
                if (bc->rhs && contains_agg_or_range(*bc->rhs)) return false;
            }
        }
        return atom_cnt == 1;
    }

    // Inline lower-stratum single-atom aggregate for recursive rules where external grouping vars
    // come from the recursive head SCC (e.g. aggregates_non_materialised.dl).
    bool try_emit_inline_recursive_agg(
        const LiftedAgg& la,
        const std::vector<BodyLiteral>& br,
        const std::unordered_map<std::string, SemType>& outer_g_types,
        std::unordered_set<std::string>& outer_grounded,
        std::vector<lattix::compiler::BodyItem>& out_body) {
        if (!is_single_atom_agg_branch(br)) return false;
        const Atom* single_atom = nullptr;
        std::vector<const BinaryConstraint*> constraints;
        for (const auto& bl : br) {
            if (const auto* a = std::get_if<Atom>(&bl.node)) {
                single_atom = a;
            } else if (const auto* bc = std::get_if<BinaryConstraint>(&bl.node)) {
                constraints.push_back(bc);
            } else if (const auto* boolc = std::get_if<BooleanConstraint>(&bl.node)) {
                if (!boolc->value) return false;
            }
        }
        if (!single_atom) return false;
        const auto& rm = lookup_rel(single_atom->rel);
        // Ensure atom relation is NOT in the same recursive SCC as current rule heads
        if (current_head_rels_.contains(rm.canonical_name) || recursive_rels_.contains(rm.canonical_name)) {
            return false;
        }
        // Only handle simple var/wildcard/const args (no nested record/ADT destructuring here)
        for (const auto& arg : single_atom->args) {
            if (arg && (std::holds_alternative<RecordInitExpr>(arg->node) ||
                        std::holds_alternative<BranchInitExpr>(arg->node))) {
                return false;
            }
        }

        RuleTypeMap btm = infer_types({}, br, outer_g_types);
        SemType target_t = la.result_type;
        if (la.agg.target_expr) {
            SemType exp_t = (la.agg.op == AggOp::Mean)
                                ? SemType{BaseType::Float, "float", {}}
                                : (la.agg.op == AggOp::Count ? SemType{BaseType::Signed, "number", {}}
                                                             : la.result_type);
            for (int it = 0; it < 10; ++it) {
                bool ch = propagate_expr_type(*la.agg.target_expr, exp_t, btm, {});
                for (const auto& bl : br) ch |= propagate_literal_type(bl, btm, {});
                if (!ch) break;
            }
            for (auto& [_, st] : btm.var_types) if (!st.known()) st = SemType{BaseType::Signed, "number", {}};
            for (auto& [_, st] : btm.expr_types) if (!st.known()) st = SemType{BaseType::Signed, "number", {}};
            if (la.agg.op != AggOp::Count && la.agg.op != AggOp::Mean) {
                target_t = type_of_expr(*la.agg.target_expr, btm);
            }
        }
        if (la.agg.op == AggOp::Mean) target_t = SemType{BaseType::Float, "float", {}};
        if (la.agg.op == AggOp::Count) target_t = SemType{BaseType::Signed, "number", {}};

        // Emit O(1) empty stratification marker: `__sdep_N(0) <-- R(_, ...), if false;` + `!__sdep_N(0)`
        const RelMeta& dep_rel = create_aux_relation("__sdep_", {}, la.span);
        {
            lattix::compiler::RuleDecl dr;
            dr.span = la.span;
            dr.heads.push_back(lattix::compiler::HeadClause{dep_rel.cpp_name, {"uint8_t{0}"}, la.span});
            lattix::compiler::BodyClause dbc;
            dbc.rel = rm.cpp_name;
            dbc.span = la.span;
            if (rm.is_nullary) {
                dbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "uint8_t{0}", la.span});
            } else {
                for (std::size_t i = 0; i < rm.attr_sem_types.size(); ++i) {
                    dbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
                }
            }
            dr.body.push_back(std::move(dbc));
            dr.body.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::If, lattix::compiler::Pattern{}, "false", la.span});
            lattix_rules_.push_back(std::move(dr));
        }
        out_body.push_back(lattix::compiler::NegationClause{dep_rel.cpp_name, {"uint8_t{0}"}, la.span});

        // Build inline lambda returning lattix::agg::AggResult<ResT>
        const std::string res_ct = target_t.cpp_type();
        std::ostringstream lam;
        lam << "([&]() -> lattix::agg::AggResult<" << res_ct << "> { ";
        if (la.agg.op == AggOp::Count) {
            lam << "int32_t __scnt = 0; ";
        } else if (la.agg.op == AggOp::Sum) {
            lam << res_ct << " __ssum{0}; ";
        } else if (la.agg.op == AggOp::Mean) {
            lam << "double __ssum = 0.0; std::size_t __scnt = 0; ";
        } else {
            lam << "bool __shas = false; " << res_ct << " __sbest{}; ";
        }

        lam << "this->" << rm.cpp_name
            << ".template view<lattix::byods::RelVersion::Total>().for_each_tuple([&](const auto& __stup) { ";
        std::unordered_set<std::string> inner_bound = outer_grounded;
        std::vector<std::string> checks;
        if (!rm.is_nullary) {
            for (std::size_t c = 0; c < single_atom->args.size(); ++c) {
                const auto& arg = single_atom->args[c];
                if (!arg || std::holds_alternative<WildcardExpr>(arg->node)) continue;
                std::string col_e = "std::get<" + std::to_string(c) + ">(__stup)";
                if (rm.lattice_sub && c == rm.lattice_sub->val_col && rm.lattice_sub->is_min) {
                    col_e += ".value";
                }
                if (const auto* v = std::get_if<VarExpr>(&arg->node)) {
                    if (!inner_bound.contains(v->name)) {
                        inner_bound.insert(v->name);
                        lam << "const auto " << mangle_var_name(v->name) << " = " << col_e << "; ";
                    } else {
                        checks.push_back("((" + col_e + ") == (" + mangle_var_name(v->name) + "))");
                    }
                } else {
                    checks.push_back("((" + col_e + ") == (" + emit_cpp_expr(*arg, btm) + "))");
                }
            }
        }
        // Schedule simple equality bindings and filter constraints inside lambda
        std::vector<bool> used_c(constraints.size(), false);
        for (std::size_t step = 0; step < constraints.size(); ++step) {
            bool prog_c = false;
            for (std::size_t ci = 0; ci < constraints.size(); ++ci) {
                if (used_c[ci]) continue;
                const auto* bc = constraints[ci];
                if (bc->op == BinaryConstraintOp::Eq && bc->lhs && bc->rhs) {
                    bool lg = !has_unbound_var(*bc->lhs, inner_bound);
                    bool rg = !has_unbound_var(*bc->rhs, inner_bound);
                    if (!lg && rg) {
                        if (const auto* lv = std::get_if<VarExpr>(&bc->lhs->node)) {
                            inner_bound.insert(lv->name);
                            lam << "const auto " << mangle_var_name(lv->name) << " = ("
                                << emit_cpp_expr(*bc->rhs, btm) << "); ";
                            used_c[ci] = true;
                            prog_c = true;
                            continue;
                        }
                    } else if (lg && !rg) {
                        if (const auto* rv = std::get_if<VarExpr>(&bc->rhs->node)) {
                            inner_bound.insert(rv->name);
                            lam << "const auto " << mangle_var_name(rv->name) << " = ("
                                << emit_cpp_expr(*bc->lhs, btm) << "); ";
                            used_c[ci] = true;
                            prog_c = true;
                            continue;
                        }
                    }
                }
                if ((!bc->lhs || !has_unbound_var(*bc->lhs, inner_bound)) &&
                    (!bc->rhs || !has_unbound_var(*bc->rhs, inner_bound))) {
                    checks.push_back(emit_constraint_cond(*bc, btm));
                    used_c[ci] = true;
                    prog_c = true;
                }
            }
            if (!prog_c) break;
        }
        if (!checks.empty()) {
            lam << "if (";
            for (std::size_t k = 0; k < checks.size(); ++k) {
                if (k > 0) lam << " && ";
                lam << "(" << checks[k] << ")";
            }
            lam << ") { ";
        }
        if (la.agg.op == AggOp::Count) {
            lam << "++__scnt; ";
        } else {
            std::string tv = la.agg.target_expr ? emit_cpp_expr(*la.agg.target_expr, btm) : (res_ct + "{0}");
            if (la.agg.op == AggOp::Sum) {
                lam << "__ssum = lattix::souffle::fn::add<" << res_ct << ">(__ssum, static_cast<"
                    << res_ct << ">(" << tv << ")); ";
            } else if (la.agg.op == AggOp::Mean) {
                lam << "__ssum += static_cast<double>(" << tv << "); ++__scnt; ";
            } else if (la.agg.op == AggOp::Min) {
                lam << "const " << res_ct << " __sv = static_cast<" << res_ct << ">(" << tv << "); ";
                if (target_t.base == BaseType::Symbol) {
                    lam << "if (!__shas || lattix::souffle::fn::sym_lt(lattix::souffle::active_ctx().sym_tab, __sv, __sbest)) { __sbest = __sv; __shas = true; } ";
                } else {
                    lam << "if (!__shas || __sv < __sbest) { __sbest = __sv; __shas = true; } ";
                }
            } else if (la.agg.op == AggOp::Max) {
                lam << "const " << res_ct << " __sv = static_cast<" << res_ct << ">(" << tv << "); ";
                if (target_t.base == BaseType::Symbol) {
                    lam << "if (!__shas || lattix::souffle::fn::sym_gt(lattix::souffle::active_ctx().sym_tab, __sv, __sbest)) { __sbest = __sv; __shas = true; } ";
                } else {
                    lam << "if (!__shas || __sbest < __sv) { __sbest = __sv; __shas = true; } ";
                }
            }
        }
        if (!checks.empty()) lam << "} ";
        lam << "}); ";
        if (la.agg.op == AggOp::Count) {
            lam << "return lattix::agg::AggResult<int32_t>(__scnt); })()";
        } else if (la.agg.op == AggOp::Sum) {
            lam << "return lattix::agg::AggResult<" << res_ct << ">(__ssum); })()";
        } else if (la.agg.op == AggOp::Mean) {
            lam << "return __scnt == 0 ? lattix::agg::AggResult<float>{} : lattix::agg::AggResult<float>(static_cast<float>(__ssum / static_cast<double>(__scnt))); })()";
        } else {
            lam << "return __shas ? lattix::agg::AggResult<" << res_ct << ">(__sbest) : lattix::agg::AggResult<" << res_ct << ">{}; })()";
        }

        std::string res_v = fresh_name("__saggr_");
        lattix::compiler::Pattern gp;
        gp.kind = lattix::compiler::PatternKind::Var;
        gp.name = res_v;
        gp.raw_text = res_v;
        gp.span = la.span;
        out_body.push_back(lattix::compiler::GeneratorClause{std::move(gp), lam.str(), la.span});

        if (!outer_grounded.contains(la.result_var)) {
            outer_grounded.insert(la.result_var);
            lattix::compiler::Pattern rp;
            rp.kind = lattix::compiler::PatternKind::Var;
            rp.name = mangle_var_name(la.result_var);
            rp.raw_text = rp.name;
            rp.span = la.span;
            out_body.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::Let, std::move(rp), res_v, la.span});
        } else {
            out_body.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::If,
                lattix::compiler::Pattern{},
                "((" + mangle_var_name(la.result_var) + ") == (" + res_v + "))",
                la.span});
        }
        return true;
    }

    void replace_wildcards_in_agg_body(
        std::vector<BodyLiteral>& body,
        std::vector<std::string>& fresh_wild_vars) {
        std::function<void(Expr&)> walk_e = [&](Expr& e) {
            if (std::holds_alternative<WildcardExpr>(e.node)) {
                std::string wv = fresh_name("__saw_");
                fresh_wild_vars.push_back(wv);
                e.node = VarExpr{wv};
            } else if (auto* r = std::get_if<RecordInitExpr>(&e.node)) {
                for (auto& f : r->fields) if (f) walk_e(*f);
            } else if (auto* b = std::get_if<BranchInitExpr>(&e.node)) {
                for (auto& a : b->args) if (a) walk_e(*a);
            }
        };
        for (auto& lit : body) {
            if (auto* a = std::get_if<Atom>(&lit.node)) {
                for (auto& arg : a->args) if (arg) walk_e(*arg);
            }
        }
    }

    // Checks which grouping vars `G` are NOT groundable inside the aggregate body `B` alone
    std::vector<std::string> find_ungrounded_in_agg(
        const std::vector<std::string>& group_vars,
        const std::vector<BodyLiteral>& body_branches_sample) const {
        // Compute vars groundable by positive atoms / ranges / unifications in body alone
        std::unordered_set<std::string> body_ground;
        for (int iter = 0; iter < 16; ++iter) {
            std::size_t before = body_ground.size();
            for (const auto& lit : body_branches_sample) {
                if (const auto* a = std::get_if<Atom>(&lit.node)) {
                    for (const auto& arg : a->args) {
                        if (arg) collect_pattern_vars(*arg, body_ground);
                    }
                } else if (const auto* bc = std::get_if<BinaryConstraint>(&lit.node)) {
                    if (bc->op == BinaryConstraintOp::Eq && bc->lhs && bc->rhs) {
                        if (is_range_expr(*bc->rhs)) {
                            const auto& rf = std::get<IntrinsicFunctorExpr>(bc->rhs->node);
                            bool ok = true;
                            for (const auto& ra : rf.args) if (ra && has_unbound_var(*ra, body_ground)) ok = false;
                            if (ok) collect_pattern_vars(*bc->lhs, body_ground);
                        } else if (is_range_expr(*bc->lhs)) {
                            const auto& lf = std::get<IntrinsicFunctorExpr>(bc->lhs->node);
                            bool ok = true;
                            for (const auto& la : lf.args) if (la && has_unbound_var(*la, body_ground)) ok = false;
                            if (ok) collect_pattern_vars(*bc->rhs, body_ground);
                        } else {
                            if (!has_unbound_var(*bc->rhs, body_ground) &&
                                can_destructure_pattern(*bc->lhs, body_ground)) {
                                collect_pattern_vars(*bc->lhs, body_ground);
                            }
                            if (!has_unbound_var(*bc->lhs, body_ground) &&
                                can_destructure_pattern(*bc->rhs, body_ground)) {
                                collect_pattern_vars(*bc->rhs, body_ground);
                            }
                        }
                    }
                }
            }
            if (body_ground.size() == before) break;
        }
        std::vector<std::string> ext;
        for (const auto& g : group_vars) {
            if (!body_ground.contains(g)) ext.push_back(g);
        }
        return ext;
    }

    void emit_aggregate(
        const LiftedAgg& la,
        const std::vector<std::string>& group_vars,
        const std::vector<std::string>& witness_vars,
        RuleTypeMap& outer_tm,
        std::unordered_set<std::string>& outer_grounded,
        std::vector<lattix::compiler::BodyItem>& out_body) {
        auto body_dnfs = expand_body_to_dnf(la.agg.body);

        // Determine outer grouping var types
        std::unordered_map<std::string, SemType> outer_g_types;
        std::vector<SemType> group_sem_types;
        for (const auto& gv : group_vars) {
            SemType gst = outer_tm.var_types.contains(gv)
                              ? outer_tm.var_types[gv]
                              : SemType{BaseType::Signed, "number", {}};
            outer_g_types[gv] = gst;
            group_sem_types.push_back(gst);
        }

        // Check if any branch needs external domain grounding for some `g` in `group_vars`
        std::unordered_set<std::string> ext_g_set;
        for (const auto& br : body_dnfs) {
            auto ext = find_ungrounded_in_agg(group_vars, br);
            ext_g_set.insert(ext.begin(), ext.end());
        }
        std::vector<std::string> ext_g;
        std::vector<SemType> ext_g_types;
        for (std::size_t i = 0; i < group_vars.size(); ++i) {
            if (ext_g_set.contains(group_vars[i])) {
                ext_g.push_back(group_vars[i]);
                ext_g_types.push_back(group_sem_types[i]);
            }
        }

        // If `ext_g` is non-empty and current rule head is recursive, avoid a fake aggregation cycle
        // by evaluating single-atom lower-stratum aggregate bodies inline!
        if (!ext_g.empty() && witness_vars.empty() && body_dnfs.size() == 1) {
            bool head_is_rec = false;
            for (const auto& hr : current_head_rels_) {
                if (recursive_rels_.contains(hr)) { head_is_rec = true; break; }
            }
            if (head_is_rec &&
                try_emit_inline_recursive_agg(la, body_dnfs[0], outer_g_types, outer_grounded, out_body)) {
                return;
            }
        }

        // If `ext_g` is non-empty, materialize `__agg_dom_N(ext_g...)` from the current outer prefix `out_body`!
        std::optional<std::string> dom_rel_cpp;
        std::optional<std::string> dom_rel_canon;
        if (!ext_g.empty()) {
            const RelMeta& dom_rel = create_aux_relation("__agg_dom_", ext_g_types, la.span);
            dom_rel_cpp = dom_rel.cpp_name;
            dom_rel_canon = dom_rel.canonical_name;

            lattix::compiler::RuleDecl dom_rule;
            dom_rule.span = la.span;
            dom_rule.body = out_body; // exact outer prefix grounding `ext_g`!
            lattix::compiler::HeadClause dh;
            dh.rel = dom_rel.cpp_name;
            dh.span = la.span;
            for (const auto& gv : ext_g) dh.args.push_back(mangle_var_name(gv));
            dom_rule.heads.push_back(std::move(dh));
            lattix_rules_.push_back(std::move(dom_rule));
        }

        // Replace wildcards in positive atoms of each branch with fresh witness vars so multiset
        // cardinality (sum/count/mean) is preserved 100% faithfully!
        std::vector<std::string> all_witness_cols;
        std::unordered_set<std::string> witness_col_set;
        std::unordered_set<std::string> group_set(group_vars.begin(), group_vars.end());
        std::unordered_set<std::string> exported_witness_set(witness_vars.begin(), witness_vars.end());

        // First include exported witness vars in deterministic order
        for (const auto& wv : witness_vars) {
            if (witness_col_set.insert(wv).second) all_witness_cols.push_back(wv);
        }

        // Per-branch wildcard replacement & variable discovery
        std::vector<std::vector<std::string>> branch_wilds(body_dnfs.size());
        std::vector<RuleTypeMap> branch_tms(body_dnfs.size());
        SemType target_sem_type = la.result_type;

        for (std::size_t bi = 0; bi < body_dnfs.size(); ++bi) {
            // Souffle counts wildcard slots ONLY in non-materialised single-atom aggregate bodies;
            // multi-atom / nested-aggregate bodies project only named variables!
            if (body_dnfs.size() == 1 && is_single_atom_agg_branch(body_dnfs[bi])) {
                replace_wildcards_in_agg_body(body_dnfs[bi], branch_wilds[bi]);
            }

            // Infer types for this branch
            RuleTypeMap btm = infer_types({}, body_dnfs[bi], outer_g_types);
            if (la.agg.target_expr) {
                SemType exp_t = (la.agg.op == AggOp::Mean)
                                    ? SemType{BaseType::Float, "float", {}}
                                    : (la.agg.op == AggOp::Count ? SemType{BaseType::Signed, "number", {}}
                                                                 : la.result_type);
                for (int it = 0; it < 12; ++it) {
                    bool ch = propagate_expr_type(*la.agg.target_expr, exp_t, btm, {});
                    for (const auto& bl : body_dnfs[bi]) ch |= propagate_literal_type(bl, btm, {});
                    if (!ch) break;
                }
                for (auto& [_, st] : btm.var_types) if (!st.known()) st = SemType{BaseType::Signed, "number", {}};
                for (auto& [_, st] : btm.expr_types) if (!st.known()) st = SemType{BaseType::Signed, "number", {}};
                if (la.agg.op != AggOp::Count && la.agg.op != AggOp::Mean) {
                    target_sem_type = type_of_expr(*la.agg.target_expr, btm);
                }
            }
            branch_tms[bi] = std::move(btm);

            // Collect all local witness variables in this branch (for multiset preservation)
            std::unordered_set<std::string> bvars;
            for (const auto& bl : body_dnfs[bi]) collect_vars_in_literal(bl, bvars, false);
            if (la.agg.target_expr) collect_vars_in_expr(*la.agg.target_expr, bvars, false);
            std::vector<std::string> sbvars(bvars.begin(), bvars.end());
            std::sort(sbvars.begin(), sbvars.end());
            for (const auto& v : sbvars) {
                if (!group_set.contains(v) && witness_col_set.insert(v).second) {
                    all_witness_cols.push_back(v);
                }
            }
        }

        // Propagate inferred types of exported witness vars back to outer_tm!
        for (const auto& wv : witness_vars) {
            if (!body_dnfs.empty() && branch_tms[0].var_types.contains(wv)) {
                outer_tm.var_types[wv] = branch_tms[0].var_types[wv];
            }
        }
        if (la.agg.op == AggOp::Mean) {
            target_sem_type = SemType{BaseType::Float, "float", {}};
        }

        // Witness relation schema:
        //   [group_vars..., (branch_id if >1 branches), all_witness_cols..., (target_val if != Count)]
        //   Ensure >= 1 column (dummy uint8_t if completely empty, e.g. `count : { p() }`).
        const bool need_branch_col = (body_dnfs.size() > 1);
        const bool need_val_col = (la.agg.op != AggOp::Count);

        std::vector<SemType> w_col_types;
        for (const auto& gst : group_sem_types) w_col_types.push_back(gst);
        if (need_branch_col) w_col_types.push_back(SemType{BaseType::Signed, "number", {}});
        std::vector<SemType> wit_sem_types;
        for (const auto& wv : all_witness_cols) {
            SemType wt{BaseType::Signed, "number", {}};
            for (const auto& btm : branch_tms) {
                if (auto it = btm.var_types.find(wv); it != btm.var_types.end() && it->second.known()) {
                    wt = it->second;
                    break;
                }
            }
            wit_sem_types.push_back(wt);
            w_col_types.push_back(wt);
        }
        if (need_val_col) w_col_types.push_back(target_sem_type);
        const bool add_dummy_col = w_col_types.empty();
        if (add_dummy_col) w_col_types.push_back(SemType{BaseType::Signed, "number", {}});

        const RelMeta& wrel = create_aux_relation("__agg_w_", w_col_types, la.span);

        // Emit one Lattix rule per DNF branch populating `__agg_w_`
        for (std::size_t bi = 0; bi < body_dnfs.size(); ++bi) {
            auto& br = body_dnfs[bi];
            auto& btm = branch_tms[bi];

            std::vector<BodyLiteral> br_lits = clone_literal_list(br);
            // If `dom_rel` exists, prepend `__agg_dom(ext_g...)` to ground external group vars
            if (dom_rel_canon.has_value()) {
                Atom da;
                da.rel.parts = {*dom_rel_canon};
                da.span = la.span;
                for (const auto& gv : ext_g) {
                    auto ve = std::make_unique<Expr>();
                    ve->node = VarExpr{gv};
                    ve->span = la.span;
                    btm.expr_types[ve.get()] = outer_g_types[gv];
                    da.args.push_back(std::move(ve));
                }
                br_lits.insert(br_lits.begin(), BodyLiteral{std::move(da), la.span});
            }

            // Lift any nested aggregates/ranges inside target_expr too
            ExprPtr target_clone = la.agg.target_expr ? clone_expr(*la.agg.target_expr) : nullptr;
            if (target_clone) {
                for (int it = 0; it < 6; ++it) {
                    if (!propagate_expr_type(*target_clone, target_sem_type, btm, {})) break;
                }
            }
            std::vector<LiftedAgg> t_aggs;
            std::vector<LiftedRange> t_ranges;
            if (target_clone) lift_special_exprs(target_clone, false, t_aggs, t_ranges, btm);

            std::unordered_set<std::string> br_exported(group_vars.begin(), group_vars.end());
            br_exported.insert(all_witness_cols.begin(), all_witness_cols.end());
            if (target_clone) collect_vars_in_expr(*target_clone, br_exported, false);

            std::unordered_set<std::string> br_grounded;
            std::vector<lattix::compiler::BodyItem> br_lattix_body;
            if (!lower_conjunction_body(
                    br_lits, br_exported, std::move(t_aggs), std::move(t_ranges),
                    btm, br_grounded, br_lattix_body, la.span)) {
                continue;
            }

            lattix::compiler::HeadClause wh;
            wh.rel = wrel.cpp_name;
            wh.span = la.span;
            for (const auto& gv : group_vars) wh.args.push_back(mangle_var_name(gv));
            if (need_branch_col) wh.args.push_back("int32_t{" + std::to_string(bi) + "}");
            for (std::size_t wi = 0; wi < all_witness_cols.size(); ++wi) {
                const std::string& wv = all_witness_cols[wi];
                if (br_grounded.contains(wv)) {
                    wh.args.push_back(mangle_var_name(wv));
                } else {
                    // Variable not present in this branch of a multi-branch DNF -> default 0
                    wh.args.push_back(wit_sem_types[wi].cpp_type() + "{0}");
                }
            }
            if (need_val_col) {
                std::string val_cpp = target_clone ? emit_cpp_expr(*target_clone, btm) : "int32_t{0}";
                wh.args.push_back("static_cast<" + target_sem_type.cpp_type() + ">(" + val_cpp + ")");
            }
            if (add_dummy_col) wh.args.push_back("int32_t{0}");

            lattix::compiler::RuleDecl wrule;
            wrule.span = la.span;
            wrule.heads.push_back(std::move(wh));
            wrule.body = std::move(br_lattix_body);
            lattix_rules_.push_back(std::move(wrule));
        }

        // For Count/Sum/Mean with reaching witness variables (exported from nested min/max),
        // project distinct (group_vars..., witness_vars...) first and group the outer aggregate by them!
        const bool witness_is_groupby =
            !witness_vars.empty() && (la.agg.op != AggOp::Min && la.agg.op != AggOp::Max);
        if (witness_is_groupby) {
            std::vector<SemType> proj_types = group_sem_types;
            for (const auto& wv : witness_vars) {
                SemType wt{BaseType::Signed, "number", {}};
                for (std::size_t wi = 0; wi < all_witness_cols.size(); ++wi) {
                    if (all_witness_cols[wi] == wv) { wt = wit_sem_types[wi]; break; }
                }
                proj_types.push_back(wt);
            }
            const RelMeta& wit_rel = create_aux_relation("__sagg_wit_", proj_types, la.span);

            // __sagg_wit_(G..., W...) <-- __agg_w_(G..., _, W..., _, ...);
            lattix::compiler::RuleDecl prule;
            prule.span = la.span;
            lattix::compiler::HeadClause ph;
            ph.rel = wit_rel.cpp_name;
            ph.span = la.span;
            lattix::compiler::BodyClause pbc;
            pbc.rel = wrel.cpp_name;
            pbc.span = la.span;
            for (const auto& gv : group_vars) {
                std::string mv = mangle_var_name(gv);
                ph.args.push_back(mv);
                pbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, mv, la.span});
            }
            if (need_branch_col) {
                pbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
            }
            for (const auto& wv : all_witness_cols) {
                if (exported_witness_set.contains(wv)) {
                    std::string mv = mangle_var_name(wv);
                    ph.args.push_back(mv);
                    pbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, mv, la.span});
                } else {
                    pbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
                }
            }
            if (need_val_col) {
                pbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
            }
            if (add_dummy_col) {
                pbc.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
            }
            prule.heads.push_back(std::move(ph));
            prule.body.push_back(std::move(pbc));
            lattix_rules_.push_back(std::move(prule));

            // Bind exported witnesses in outer rule BEFORE computing the grouped aggregate!
            lattix::compiler::BodyClause bind_w;
            bind_w.rel = wit_rel.cpp_name;
            bind_w.span = la.span;
            for (const auto& gv : group_vars) {
                bind_w.args.push_back(lattix::compiler::BodyClauseArg{false, {}, mangle_var_name(gv), la.span});
            }
            for (const auto& wv : witness_vars) {
                bind_w.args.push_back(lattix::compiler::BodyClauseArg{false, {}, mangle_var_name(wv), la.span});
                outer_grounded.insert(wv);
            }
            out_body.push_back(std::move(bind_w));
        }

        // Emit Lattix AggClause in outer rule!
        std::string agg_res_var = fresh_name("__saggr_");
        lattix::compiler::AggClause ac;
        ac.span = la.span;
        ac.rel = wrel.cpp_name;
        ac.pat.kind = lattix::compiler::PatternKind::Var;
        ac.pat.name = agg_res_var;
        ac.pat.raw_text = agg_res_var;
        ac.pat.span = la.span;

        for (const auto& gv : group_vars) ac.rel_args.push_back(mangle_var_name(gv));
        if (need_branch_col) ac.rel_args.push_back("_");
        for (std::size_t wi = 0; wi < all_witness_cols.size(); ++wi) {
            if (witness_is_groupby && exported_witness_set.contains(all_witness_cols[wi])) {
                ac.rel_args.push_back(mangle_var_name(all_witness_cols[wi]));
            } else {
                ac.rel_args.push_back("_");
            }
        }

        if (la.agg.op == AggOp::Count) {
            if (add_dummy_col) ac.rel_args.push_back("_");
            ac.aggregator_expr = "lattix::souffle::agg::count";
        } else {
            std::string tcol_var = fresh_name("__satcol_");
            ac.rel_args.push_back(tcol_var);
            ac.bound_args.push_back(tcol_var);
            const std::string tct = target_sem_type.cpp_type();
            switch (la.agg.op) {
                case AggOp::Min:
                    ac.aggregator_expr =
                        (target_sem_type.base == BaseType::Symbol)
                            ? "lattix::souffle::agg::SymMinFn{&lattix::souffle::active_ctx().sym_tab}"
                            : ("lattix::souffle::agg::MinFn<" + tct + ">{}");
                    break;
                case AggOp::Max:
                    ac.aggregator_expr =
                        (target_sem_type.base == BaseType::Symbol)
                            ? "lattix::souffle::agg::SymMaxFn{&lattix::souffle::active_ctx().sym_tab}"
                            : ("lattix::souffle::agg::MaxFn<" + tct + ">{}");
                    break;
                case AggOp::Sum:
                    ac.aggregator_expr = "lattix::souffle::agg::SumFn<" + tct + ">{}";
                    break;
                case AggOp::Mean:
                    ac.aggregator_expr = "lattix::souffle::agg::mean";
                    break;
                case AggOp::Count:
                    ac.aggregator_expr = "lattix::souffle::agg::count";
                    break;
            }
        }
        out_body.push_back(std::move(ac));

        // Bind or check outer result variable
        if (!outer_grounded.contains(la.result_var)) {
            outer_grounded.insert(la.result_var);
            lattix::compiler::Pattern rp;
            rp.kind = lattix::compiler::PatternKind::Var;
            rp.name = mangle_var_name(la.result_var);
            rp.raw_text = rp.name;
            rp.span = la.span;
            out_body.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::Let, std::move(rp), agg_res_var, la.span});
        } else {
            out_body.push_back(lattix::compiler::CondClause{
                lattix::compiler::CondClause::Kind::If,
                lattix::compiler::Pattern{},
                "((" + mangle_var_name(la.result_var) + ") == (" + agg_res_var + "))",
                la.span});
        }

        // If min/max exports witness variables to outer rule, join back with `__agg_w_` matching `agg_res_var`!
        if (!witness_vars.empty() && !witness_is_groupby && need_val_col) {
            lattix::compiler::BodyClause wjoin;
            wjoin.rel = wrel.cpp_name;
            wjoin.span = la.span;
            for (const auto& gv : group_vars) {
                wjoin.args.push_back(lattix::compiler::BodyClauseArg{false, {}, mangle_var_name(gv), la.span});
            }
            if (need_branch_col) {
                wjoin.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
            }
            for (const auto& wv : all_witness_cols) {
                if (exported_witness_set.contains(wv)) {
                    wjoin.args.push_back(lattix::compiler::BodyClauseArg{false, {}, mangle_var_name(wv), la.span});
                    outer_grounded.insert(wv);
                } else {
                    wjoin.args.push_back(lattix::compiler::BodyClauseArg{false, {}, "_", la.span});
                }
            }
            wjoin.args.push_back(lattix::compiler::BodyClauseArg{false, {}, agg_res_var, la.span});
            out_body.push_back(std::move(wjoin));
        }
    }

    // ------------------------------------------------------------------------
    // Stage 8: Finalize ProgramAst + Runtime Wrapper + Souffle I/O + CLI main
    // ------------------------------------------------------------------------
    static std::string emit_runtime_support_verbatim() {
        return R"CPP(
#include "lattix/souffle/souffle_runtime.hpp"

#ifndef LATTIX_SOUFFLE_LOWER_RUNTIME_DEFINED
#define LATTIX_SOUFFLE_LOWER_RUNTIME_DEFINED
namespace lattix::souffle {

struct RuntimeContext {
    SymbolTable sym_tab;
    RecordTable rec_tab;
    TypeRegistry types;
    fn::AutoIncCounter autoinc_ctr;
};

inline std::atomic<RuntimeContext*>& active_ctx_ptr() noexcept {
    static std::atomic<RuntimeContext*> ptr{nullptr};
    return ptr;
}

inline RuntimeContext& fallback_ctx() {
    static RuntimeContext ctx;
    return ctx;
}

[[nodiscard]] inline RuntimeContext& active_ctx() noexcept {
    RuntimeContext* p = active_ctx_ptr().load(std::memory_order_relaxed);
    return p ? *p : fallback_ctx();
}

struct ScopedContext {
    RuntimeContext* prev = nullptr;
    explicit ScopedContext(RuntimeContext& ctx) noexcept
        : prev(active_ctx_ptr().exchange(&ctx, std::memory_order_acq_rel)) {}
    ~ScopedContext() {
        active_ctx_ptr().store(prev, std::memory_order_release);
    }
    ScopedContext(const ScopedContext&) = delete;
    ScopedContext& operator=(const ScopedContext&) = delete;
};

// Souffle 2.5 !match(pat, str): invalid regex returns false for BOTH match and !match.
[[nodiscard]] inline bool not_match(const SymbolTable& st, SymbolId pattern_id, SymbolId str_id) {
    const std::string& pat = st.resolve(pattern_id);
    const std::string& str = st.resolve(str_id);
    struct CacheEntry {
        bool valid = false;
        std::regex re;
    };
    thread_local std::unordered_map<std::string, CacheEntry> cache;
    auto it = cache.find(pat);
    if (it == cache.end()) {
        if (cache.size() >= 4096) cache.clear();
        CacheEntry entry;
        try {
            entry.re = std::regex(pat, std::regex::ECMAScript);
            entry.valid = true;
        } catch (const std::regex_error&) {
            entry.valid = false;
        }
        it = cache.emplace(pat, std::move(entry)).first;
    }
    if (!it->second.valid) return false;
    return !std::regex_match(str, it->second.re);
}

namespace agg {

struct CountFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<int32_t> operator()(Range&& range) const {
        if constexpr (std::ranges::sized_range<Range>) {
            return lattix::agg::AggResult<int32_t>(static_cast<int32_t>(std::ranges::size(range)));
        } else {
            int32_t n = 0;
            for (auto it = std::ranges::begin(range), end = std::ranges::end(range); it != end; ++it) {
                ++n;
            }
            return lattix::agg::AggResult<int32_t>(n);
        }
    }
};

template <typename T>
struct SumFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<T> operator()(Range&& range) const {
        T acc{0};
        for (auto&& elem : range) {
            acc = fn::add<T>(acc, static_cast<T>(lattix::agg::detail::unwrap_col(elem)));
        }
        return lattix::agg::AggResult<T>(acc);
    }
};

template <typename T>
struct MinFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<T> operator()(Range&& range) const {
        auto it = std::ranges::begin(range);
        auto end = std::ranges::end(range);
        if (it == end) return lattix::agg::AggResult<T>{};
        T best = static_cast<T>(lattix::agg::detail::unwrap_col(*it));
        ++it;
        for (; it != end; ++it) {
            T v = static_cast<T>(lattix::agg::detail::unwrap_col(*it));
            if (v < best) best = v;
        }
        return lattix::agg::AggResult<T>(best);
    }
};

template <typename T>
struct MaxFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<T> operator()(Range&& range) const {
        auto it = std::ranges::begin(range);
        auto end = std::ranges::end(range);
        if (it == end) return lattix::agg::AggResult<T>{};
        T best = static_cast<T>(lattix::agg::detail::unwrap_col(*it));
        ++it;
        for (; it != end; ++it) {
            T v = static_cast<T>(lattix::agg::detail::unwrap_col(*it));
            if (best < v) best = v;
        }
        return lattix::agg::AggResult<T>(best);
    }
};

struct SymMinFn {
    const SymbolTable* st = nullptr;
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<SymbolId> operator()(Range&& range) const {
        auto it = std::ranges::begin(range);
        auto end = std::ranges::end(range);
        if (it == end) return lattix::agg::AggResult<SymbolId>{};
        SymbolId best = lattix::agg::detail::unwrap_col(*it);
        ++it;
        for (; it != end; ++it) {
            SymbolId v = lattix::agg::detail::unwrap_col(*it);
            if (st->resolve(v) < st->resolve(best)) best = v;
        }
        return lattix::agg::AggResult<SymbolId>(best);
    }
};

struct SymMaxFn {
    const SymbolTable* st = nullptr;
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<SymbolId> operator()(Range&& range) const {
        auto it = std::ranges::begin(range);
        auto end = std::ranges::end(range);
        if (it == end) return lattix::agg::AggResult<SymbolId>{};
        SymbolId best = lattix::agg::detail::unwrap_col(*it);
        ++it;
        for (; it != end; ++it) {
            SymbolId v = lattix::agg::detail::unwrap_col(*it);
            if (st->resolve(best) < st->resolve(v)) best = v;
        }
        return lattix::agg::AggResult<SymbolId>(best);
    }
};

struct MeanFn {
    template <std::ranges::input_range Range>
    [[nodiscard]] lattix::agg::AggResult<float> operator()(Range&& range) const {
        double sum = 0.0;
        std::size_t n = 0;
        for (auto&& elem : range) {
            sum += static_cast<double>(lattix::agg::detail::unwrap_col(elem));
            ++n;
        }
        if (n == 0) return lattix::agg::AggResult<float>{};
        return lattix::agg::AggResult<float>(static_cast<float>(sum / static_cast<double>(n)));
    }
};

inline constexpr CountFn count{};
inline constexpr MeanFn mean{};

} // namespace agg

template <std::size_t... Cols>
struct choice_key {};

template <typename Tuple, bool Parallel = false, typename... KeySpecs>
struct choice_ds {
    using InnerRel = typename lattix::byods::default_ds<Tuple, Parallel>::RelType;

    template <typename Spec>
    struct DomainStore;

    template <std::size_t... Cols>
    struct DomainStore<choice_key<Cols...>> {
        using KeyTuple = std::tuple<std::tuple_element_t<Cols, Tuple>...>;
        lattix::FlatHashSet<KeyTuple> seen;

        static KeyTuple project(const Tuple& t) {
            return KeyTuple(std::get<Cols>(t)...);
        }
        [[nodiscard]] bool contains(const Tuple& t) const {
            return seen.contains(project(t));
        }
        void record(const Tuple& t) {
            (void)seen.insert(project(t));
        }
        void clear() { seen.clear(); }
    };

    class RelType {
    public:
        using tuple_type = Tuple;
        using provider_type = choice_ds<Tuple, Parallel, KeySpecs...>;
        static constexpr bool is_parallel = Parallel;
        static constexpr std::size_t arity = std::tuple_size_v<Tuple>;

        bool insert(const Tuple& t) {
            if (!try_claim_all(t)) return false;
            return inner_.insert(t);
        }
        bool insert(Tuple&& t) {
            if (!try_claim_all(t)) return false;
            return inner_.insert(std::move(t));
        }
        template <typename... Args>
        bool emplace(Args&&... args) {
            return insert(Tuple(std::forward<Args>(args)...));
        }
        bool push_back(const Tuple& t) { return insert(t); }
        bool push_back(Tuple&& t) { return insert(std::move(t)); }

        bool insert_parallel(std::size_t wid, const Tuple& t) {
            if (!try_claim_all(t)) return false;
            return inner_.insert_parallel(wid, t);
        }
        bool insert_concurrent(const Tuple& t) {
            if (!try_claim_all(t)) return false;
            return inner_.insert_concurrent(t);
        }

        void update_indices() { inner_.update_indices(); }
        void prepare_scc() { inner_.prepare_scc(); }
        bool merge_delta() { return inner_.merge_delta(); }

        [[nodiscard]] std::size_t size() const noexcept { return inner_.size(); }
        [[nodiscard]] std::size_t len() const noexcept { return inner_.len(); }
        [[nodiscard]] bool empty() const noexcept { return inner_.empty(); }
        [[nodiscard]] bool delta_empty() const noexcept { return inner_.delta_empty(); }
        [[nodiscard]] bool contains(const Tuple& t) const noexcept { return inner_.contains(t); }
        [[nodiscard]] std::vector<Tuple> to_vec() const { return inner_.to_vec(); }

        void clear() {
            std::lock_guard<std::mutex> lk(mu_);
            std::apply([](auto&... ds) { (ds.clear(), ...); }, domains_);
            inner_.clear();
        }

        template <lattix::byods::RelVersion Ver, std::size_t... Cols>
        [[nodiscard]] auto view() const noexcept {
            return inner_.template view<Ver, Cols...>();
        }

    private:
        bool try_claim_all(const Tuple& t) {
            if constexpr (sizeof...(KeySpecs) == 0) {
                return true;
            } else {
                std::lock_guard<std::mutex> lk(mu_);
                bool conflict = false;
                std::apply([&](const auto&... ds) {
                    conflict = (ds.contains(t) || ...);
                }, domains_);
                if (conflict) return false;
                std::apply([&](auto&... ds) {
                    (ds.record(t), ...);
                }, domains_);
                return true;
            }
        }

        InnerRel inner_;
        mutable std::mutex mu_;
        std::tuple<DomainStore<KeySpecs>...> domains_;
    };
};

} // namespace lattix::souffle
#endif // LATTIX_SOUFFLE_LOWER_RUNTIME_DEFINED
)CPP";
    }

    std::string emit_wrapper_and_main(
        const std::vector<Directive>& input_dirs,
        const std::vector<Directive>& output_dirs,
        const std::vector<Directive>& printsize_dirs,
        const std::vector<Directive>& limitsize_dirs) const {
        const std::string core_name = opts_.struct_name + "Core";
        const std::string& pub_name = opts_.struct_name;
        const std::string& ns = opts_.target_namespace;

        std::ostringstream os;
        if (!ns.empty()) {
            os << "namespace " << ns << " {\n\n";
        }

        os << "struct " << pub_name << " : public " << core_name << " {\n";
        os << "    lattix::souffle::RuntimeContext ctx;\n\n";

        // Constructor: populate TypeRegistry with all resolved Souffle types (records, ADTs, primitives)
        os << "    " << pub_name << "() {\n";
        for (const auto& tname : tenv_.decl_order()) {
            const auto* ti = tenv_.find_type(tname);
            if (!ti) continue;
            switch (ti->base) {
                case BaseType::Signed:
                    os << "        ctx.types.register_primitive(\"" << escape_cpp_str(tname)
                       << "\", lattix::souffle::TypeKind::Signed);\n";
                    break;
                case BaseType::Unsigned:
                    os << "        ctx.types.register_primitive(\"" << escape_cpp_str(tname)
                       << "\", lattix::souffle::TypeKind::Unsigned);\n";
                    break;
                case BaseType::Float:
                    os << "        ctx.types.register_primitive(\"" << escape_cpp_str(tname)
                       << "\", lattix::souffle::TypeKind::Float);\n";
                    break;
                case BaseType::Symbol:
                    os << "        ctx.types.register_primitive(\"" << escape_cpp_str(tname)
                       << "\", lattix::souffle::TypeKind::Symbol);\n";
                    break;
                case BaseType::Record: {
                    os << "        ctx.types.register_record(\"" << escape_cpp_str(tname) << "\", {";
                    for (std::size_t i = 0; i < ti->record_fields.size(); ++i) {
                        if (i > 0) os << ", ";
                        os << "\"" << escape_cpp_str(ti->record_fields[i]) << "\"";
                    }
                    os << "});\n";
                    break;
                }
                case BaseType::Adt: {
                    os << "        ctx.types.register_adt(\"" << escape_cpp_str(tname) << "\", {\n";
                    for (const auto& br : ti->adt_branches) {
                        os << "            lattix::souffle::AdtBranchDesc{\""
                           << escape_cpp_str(br.display_name) << "\", " << br.tag << ", {";
                        for (std::size_t i = 0; i < br.field_types.size(); ++i) {
                            if (i > 0) os << ", ";
                            os << "\"" << escape_cpp_str(br.field_types[i]) << "\"";
                        }
                        os << "}},\n";
                    }
                    os << "        });\n";
                    break;
                }
                default:
                    break;
            }
        }
        os << "    }\n\n";

        auto emit_io_params = [&](const Directive& dir, const RelMeta& rm, const std::string& dir_var, bool is_input) {
            os << "            lattix::souffle::io::IoParams __p;\n";
            if (is_input) {
                os << "            __p.fact_dir = " << dir_var << ";\n";
            } else {
                os << "            __p.output_dir = " << dir_var << ";\n";
            }
            for (const auto& [k, v] : dir.params) {
                if (k == "IO") {
                    os << "            __p.io = \"" << escape_cpp_str(v) << "\";\n";
                } else if (k == "filename") {
                    os << "            __p.filename = \"" << escape_cpp_str(v) << "\";\n";
                } else if (k == "delimiter") {
                    os << "            __p.delimiter = \"" << escape_cpp_str(v) << "\";\n";
                } else if (k == "headers") {
                    bool hv = (v == "true" || v == "1");
                    os << "            __p.headers = " << (hv ? "true" : "false") << ";\n";
                    os << "            __p.headers_explicit = true;\n";
                } else if (k == "rfc4180") {
                    bool rv = (v == "true" || v == "1");
                    os << "            __p.rfc4180 = " << (rv ? "true" : "false") << ";\n";
                } else if (k == "columns") {
                    os << "            __p.columns = \"" << escape_cpp_str(v) << "\";\n";
                }
            }
            if (!rm.is_nullary) {
                os << "            __p.attribute_names = {";
                for (std::size_t i = 0; i < rm.attr_names.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << "\"" << escape_cpp_str(rm.attr_names[i]) << "\"";
                }
                os << "};\n";
                os << "            __p.column_types = {";
                for (std::size_t i = 0; i < rm.attr_type_names.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << "\"" << escape_cpp_str(rm.attr_type_names[i]) << "\"";
                }
                os << "};\n";
            }
        };

        // load_facts(fact_dir)
        os << "    void load_facts(const std::string& fact_dir = \"" << escape_cpp_str(opts_.default_fact_dir)
           << "\") {\n";
        os << "        (void)fact_dir;\n";
        os << "        lattix::souffle::ScopedContext __guard(ctx);\n";
        for (const auto& dir : input_dirs) {
            auto it = rels_.find(dir.relation.str());
            if (it == rels_.end()) continue;
            const auto& rm = it->second;
            os << "        {\n";
            emit_io_params(dir, rm, "fact_dir", /*is_input=*/true);
            os << "            lattix::souffle::io::load_tsv_csv(\"" << escape_cpp_str(rm.canonical_name)
               << "\", __p, ctx.sym_tab, ctx.rec_tab, ctx.types,\n";
            os << "                [&](const std::vector<lattix::souffle::RamDomain>& __row) {\n";
            if (rm.is_nullary) {
                os << "                    (void)__row;\n";
                os << "                    this->" << rm.cpp_name << ".insert(std::tuple<uint8_t>{0});\n";
            } else {
                os << "                    this->" << rm.cpp_name << ".insert(std::make_tuple(";
                for (std::size_t i = 0; i < rm.attr_sem_types.size(); ++i) {
                    if (i > 0) os << ", ";
                    std::string ct = rm.attr_sem_types[i].cpp_type();
                    std::string val = "lattix::souffle::from_domain<" + ct + ">(__row[" + std::to_string(i) + "])";
                    if (rm.lattice_sub && i == rm.lattice_sub->val_col && rm.lattice_sub->is_min) {
                        val = "lattix::Dual<" + ct + ">(" + val + ")";
                    }
                    os << val;
                }
                os << "));\n";
            }
            os << "                });\n";
            os << "        }\n";
        }
        os << "    }\n\n";

        // run() and run_timeout(...)
        os << "    void run() {\n";
        os << "        lattix::souffle::ScopedContext __guard(ctx);\n";
        os << "        " << core_name << "::run();\n";
        for (const auto& ldir : limitsize_dirs) {
            auto it = rels_.find(ldir.relation.str());
            if (it == rels_.end()) continue;
            if (auto nv = ldir.get_param("n")) {
                os << "        if (this->" << it->second.cpp_name << ".size() > static_cast<std::size_t>("
                   << *nv << "ULL)) {\n";
                os << "            throw std::runtime_error(\"limitsize exceeded for relation "
                   << escape_cpp_str(it->second.canonical_name) << "\");\n";
                os << "        }\n";
            }
        }
        os << "    }\n\n";

        os << "    template <typename Rep, typename Period>\n";
        os << "    bool run_timeout(std::chrono::duration<Rep, Period> timeout) {\n";
        os << "        lattix::souffle::ScopedContext __guard(ctx);\n";
        os << "        return " << core_name << "::run_timeout(timeout);\n";
        os << "    }\n\n";

        // store_outputs(out_dir)
        os << "    void store_outputs(const std::string& out_dir = \"" << escape_cpp_str(opts_.default_out_dir)
           << "\") const {\n";
        os << "        (void)out_dir;\n";
        for (const auto& dir : output_dirs) {
            auto it = rels_.find(dir.relation.str());
            if (it == rels_.end()) continue;
            const auto& rm = it->second;
            os << "        {\n";
            emit_io_params(dir, rm, "out_dir", /*is_input=*/false);
            os << "            std::vector<std::vector<lattix::souffle::RamDomain>> __rows;\n";
            os << "            this->" << rm.cpp_name
               << ".template view<lattix::byods::RelVersion::Total>().for_each_tuple([&](const auto& __t) {\n";
            if (rm.is_nullary) {
                os << "                (void)__t;\n";
                os << "                __rows.emplace_back();\n";
            } else {
                os << "                __rows.push_back({";
                for (std::size_t i = 0; i < rm.attr_sem_types.size(); ++i) {
                    if (i > 0) os << ", ";
                    std::string elem = "std::get<" + std::to_string(i) + ">(__t)";
                    if (rm.lattice_sub && i == rm.lattice_sub->val_col && rm.lattice_sub->is_min) {
                        elem += ".value";
                    }
                    os << "lattix::souffle::to_domain(" << elem << ")";
                }
                os << "});\n";
            }
            os << "            });\n";
            os << "            lattix::souffle::io::store_tsv_csv(\"" << escape_cpp_str(rm.canonical_name)
               << "\", __p, ctx.sym_tab, ctx.rec_tab, ctx.types, __rows);\n";
            os << "        }\n";
        }
        for (const auto& dir : printsize_dirs) {
            auto it = rels_.find(dir.relation.str());
            if (it == rels_.end()) continue;
            const auto& rm = it->second;
            os << "        lattix::souffle::io::print_size(\"" << escape_cpp_str(rm.canonical_name)
               << "\", this->" << rm.cpp_name << ".size());\n";
        }
        os << "    }\n";

        os << "};\n";

        if (!ns.empty()) {
            os << "\n} // namespace " << ns << "\n";
        }

        // Emit Souffle-compatible CLI main(argc, argv) when requested (--run)
        if (opts_.emit_main) {
            std::string qual = ns.empty() ? pub_name : (ns + "::" + pub_name);
            os << "\n#include <cstdlib>\n";
            os << "int main(int argc, char** argv) {\n";
            os << "    std::string fact_dir = \"" << escape_cpp_str(opts_.default_fact_dir) << "\";\n";
            os << "    std::string out_dir = \"" << escape_cpp_str(opts_.default_out_dir) << "\";\n";
            os << "    int num_threads = 0;\n";
            os << "    for (int i = 1; i < argc; ++i) {\n";
            os << "        std::string a = argv[i];\n";
            os << "        if ((a == \"-F\" || a == \"--fact-dir\") && i + 1 < argc) {\n";
            os << "            fact_dir = argv[++i];\n";
            os << "        } else if (a.rfind(\"-F\", 0) == 0 && a.size() > 2) {\n";
            os << "            fact_dir = a.substr(2);\n";
            os << "        } else if ((a == \"-D\" || a == \"--output-dir\") && i + 1 < argc) {\n";
            os << "            out_dir = argv[++i];\n";
            os << "        } else if (a.rfind(\"-D\", 0) == 0 && a.size() > 2) {\n";
            os << "            out_dir = a.substr(2);\n";
            os << "        } else if ((a == \"-j\" || a == \"--jobs\") && i + 1 < argc) {\n";
            os << "            num_threads = std::atoi(argv[++i]);\n";
            os << "        } else if (a.rfind(\"-j\", 0) == 0 && a.size() > 2) {\n";
            os << "            num_threads = std::atoi(a.c_str() + 2);\n";
            os << "        }\n";
            os << "    }\n";
            os << "    if (num_threads > 0) {\n";
            os << "        std::string __nt = std::to_string(num_threads);\n";
            os << "#ifndef _WIN32\n";
            os << "        ::setenv(\"LATTIX_NUM_THREADS\", __nt.c_str(), 1);\n";
            os << "#else\n";
            os << "        ::_putenv_s(\"LATTIX_NUM_THREADS\", __nt.c_str());\n";
            os << "#endif\n";
            os << "    }\n";
            os << "    " << qual << " prog;\n";
            os << "    prog.load_facts(fact_dir);\n";
            os << "    prog.run();\n";
            os << "    prog.store_outputs(out_dir);\n";
            os << "    return 0;\n";
            os << "}\n";
        }
        return os.str();
    }

    std::string build_lattix_debug_text(const lattix::compiler::ProgramAst& ast) const {
        std::ostringstream os;
        os << "// Lowered Lattix IR from Souffle: " << ast.source_file << "\n";
        os << "struct " << opts_.struct_name << ";\n";
        for (const auto& r : ast.relations) {
            for (const auto& attr : r.attrs) {
                os << "#[" << attr.name << "(";
                for (std::size_t i = 0; i < attr.args.size(); ++i) {
                    if (i > 0) os << ", ";
                    os << attr.args[i];
                }
                os << ")]\n";
            }
            os << (r.is_lattice ? "lattice " : "relation ") << r.name << "(";
            for (std::size_t i = 0; i < r.field_types.size(); ++i) {
                if (i > 0) os << ", ";
                os << r.field_types[i];
            }
            os << ");\n";
        }
        os << "\n";
        for (const auto& rule : ast.rules) {
            for (std::size_t i = 0; i < rule.heads.size(); ++i) {
                if (i > 0) os << ", ";
                const auto& h = std::get<lattix::compiler::HeadClause>(rule.heads[i]);
                os << h.rel << "(";
                for (std::size_t a = 0; a < h.args.size(); ++a) {
                    if (a > 0) os << ", ";
                    os << h.args[a];
                }
                os << ")";
            }
            if (!rule.body.empty()) {
                os << " <--\n";
                for (std::size_t i = 0; i < rule.body.size(); ++i) {
                    os << "    ";
                    const auto& bi = rule.body[i];
                    if (const auto* bc = std::get_if<lattix::compiler::BodyClause>(&bi)) {
                        os << bc->rel << "(";
                        for (std::size_t a = 0; a < bc->args.size(); ++a) {
                            if (a > 0) os << ", ";
                            os << bc->args[a].expr;
                        }
                        os << ")";
                    } else if (const auto* neg = std::get_if<lattix::compiler::NegationClause>(&bi)) {
                        os << "!" << neg->rel << "(";
                        for (std::size_t a = 0; a < neg->args.size(); ++a) {
                            if (a > 0) os << ", ";
                            os << neg->args[a];
                        }
                        os << ")";
                    } else if (const auto* gen = std::get_if<lattix::compiler::GeneratorClause>(&bi)) {
                        os << "for " << gen->pat.raw_text << " in " << gen->expr;
                    } else if (const auto* cond = std::get_if<lattix::compiler::CondClause>(&bi)) {
                        if (cond->kind == lattix::compiler::CondClause::Kind::Let) {
                            os << "let " << cond->pat.raw_text << " = " << cond->expr;
                        } else {
                            os << "if " << cond->expr;
                        }
                    } else if (const auto* agg = std::get_if<lattix::compiler::AggClause>(&bi)) {
                        os << "agg " << agg->pat.raw_text << " = " << agg->aggregator_expr << "(";
                        for (std::size_t a = 0; a < agg->bound_args.size(); ++a) {
                            if (a > 0) os << ", ";
                            os << agg->bound_args[a];
                        }
                        os << ") in " << agg->rel << "(";
                        for (std::size_t a = 0; a < agg->rel_args.size(); ++a) {
                            if (a > 0) os << ", ";
                            os << agg->rel_args[a];
                        }
                        os << ")";
                    }
                    os << (i + 1 < rule.body.size() ? ",\n" : "");
                }
            }
            os << ";\n";
        }
        return os.str();
    }

    LowerResult finalize_program() {
        // Deduplicate & partition directives
        std::vector<Directive> input_dirs;
        std::vector<Directive> output_dirs;
        std::vector<Directive> printsize_dirs;
        std::vector<Directive> limitsize_dirs;
        for (const auto& d : prog_.directives) {
            switch (d.kind) {
                case DirectiveKind::Input: input_dirs.push_back(d); break;
                case DirectiveKind::Output: output_dirs.push_back(d); break;
                case DirectiveKind::PrintSize: printsize_dirs.push_back(d); break;
                case DirectiveKind::LimitSize: limitsize_dirs.push_back(d); break;
            }
        }

        LowerResult res;
        res.lattix_ast.source_file = prog_.source_file;
        res.lattix_ast.struct_decl = lattix::compiler::StructDecl{
            opts_.struct_name + "Core", {}, {}, "", SourceSpan{prog_.source_file, 1, 1, 1, 1}};
        res.lattix_ast.top_verbatim.push_back(
            lattix::compiler::VerbatimBlock{emit_runtime_support_verbatim(), SourceSpan{}});
        res.lattix_ast.relations = std::move(lattix_rels_);
        res.lattix_ast.rules = std::move(lattix_rules_);
        res.lattix_ast.bottom_verbatim.push_back(
            lattix::compiler::VerbatimBlock{
                emit_wrapper_and_main(input_dirs, output_dirs, printsize_dirs, limitsize_dirs),
                SourceSpan{}});

        for (const auto& rname : rel_order_) {
            const auto& rm = rels_.at(rname);
            if (!rm.is_internal) {
                res.relation_names.push_back(rname);
                res.rel_cpp_names[rname] = rm.cpp_name;
            }
        }
        for (const auto& d : input_dirs) res.input_relations.push_back(d.relation.str());
        for (const auto& d : output_dirs) res.output_relations.push_back(d.relation.str());
        for (const auto& d : printsize_dirs) res.printsize_relations.push_back(d.relation.str());

        if (opts_.emit_lattix_debug) {
            res.lattix_debug_text = build_lattix_debug_text(res.lattix_ast);
        }
        return res;
    }
};

} // namespace

LowerResult lower_souffle_to_lattix(const SouffleProgram& prog, const LowerOptions& opts) {
    SouffleLowerer lowerer(prog, opts);
    return lowerer.run();
}

} // namespace lattix::compiler::souffle
