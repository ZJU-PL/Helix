#include "hir.hpp"
#include "cpp_expr_scan.hpp"
#include "lexer.hpp"

#include <algorithm>
#include <sstream>
#include <unordered_set>

namespace lattix::compiler {

namespace {

std::string strip_prefix(const std::string& s, const std::string& prefix) {
    if (s.rfind(prefix, 0) == 0) {
        return s.substr(prefix.size());
    }
    return s;
}

DsSpec parse_ds_attribute(const Attribute& attr) {
    if (attr.args.empty()) {
        throw CompileError(attr.span, "`ds` attribute requires a data structure provider name");
    }
    DsSpec spec;
    spec.provider = normalize_ds_provider(attr.args[0]);
    for (std::size_t i = 1; i < attr.args.size(); ++i) {
        spec.args.push_back(attr.args[i]);
    }
    spec.span = attr.span;
    return spec;
}

// Expand disjunctions (a | b) into Disjunctive Normal Form (DNF).
std::vector<std::vector<BodyItem>> expand_body_dnf(const std::vector<BodyItem>& items);

std::vector<std::vector<BodyItem>> expand_item_dnf(const BodyItem& item) {
    if (const auto* disj = std::get_if<DisjunctionClause>(&item)) {
        std::vector<std::vector<BodyItem>> out;
        for (const auto& branch : disj->disjuncts) {
            auto sub = expand_body_dnf(branch);
            for (auto& conj : sub) {
                out.push_back(std::move(conj));
            }
        }
        return out;
    }
    return {{item}};
}

std::vector<std::vector<BodyItem>> expand_body_dnf(const std::vector<BodyItem>& items) {
    std::vector<std::vector<BodyItem>> acc = {{}};
    for (const auto& item : items) {
        auto expanded = expand_item_dnf(item);
        std::vector<std::vector<BodyItem>> next;
        next.reserve(acc.size() * expanded.size());
        for (const auto& prefix : acc) {
            for (const auto& suffix : expanded) {
                auto combined = prefix;
                combined.insert(combined.end(), suffix.begin(), suffix.end());
                next.push_back(std::move(combined));
            }
        }
        acc = std::move(next);
    }
    return acc;
}

struct FreshNameGen {
    int counter = 0;
    std::string next(const std::string& prefix) {
        return prefix + std::to_string(counter++);
    }
};

// Desugar ?pat args, `_` wildcards, `!rel(...)`, and repeated variables within the same clause.
std::vector<HirBodyItem> desugar_conjunction(
    const std::vector<BodyItem>& items,
    const std::unordered_map<std::string, RelationInfo>& relations,
    FreshNameGen& gensym) {
    // Pass 1: flatten BodyClause patterns, wildcards, negations into intermediate items.
    struct TempClause {
        std::string rel;
        std::vector<std::string> args;
        std::vector<CondClause> cond_clauses;
        SourceSpan span;
    };
    using TempItem = std::variant<TempClause, GeneratorClause, CondClause, AggClause>;

    std::vector<TempItem> temp;
    temp.reserve(items.size());

    for (const auto& bi : items) {
        if (const auto* bc = std::get_if<BodyClause>(&bi)) {
            TempClause tc;
            tc.rel = bc->rel;
            tc.span = bc->span;
            std::vector<CondClause> pat_conds;
            for (const auto& arg : bc->args) {
                if (arg.is_pattern) {
                    if (arg.pat.kind == PatternKind::Wildcard) {
                        tc.args.push_back(gensym.next("__wild_"));
                    } else if (arg.pat.kind == PatternKind::Var) {
                        tc.args.push_back(arg.pat.name);
                    } else {
                        std::string tmp = gensym.next("__pat_");
                        tc.args.push_back(tmp);
                        pat_conds.push_back(CondClause{CondClause::Kind::IfLet, arg.pat, tmp, arg.span});
                    }
                } else if (is_wildcard_expr(arg.expr)) {
                    tc.args.push_back(gensym.next("__wild_"));
                } else {
                    tc.args.push_back(arg.expr);
                }
            }
            for (auto& pc : pat_conds) tc.cond_clauses.push_back(std::move(pc));
            for (const auto& cc : bc->cond_clauses) tc.cond_clauses.push_back(cc);
            temp.push_back(std::move(tc));
        } else if (const auto* neg = std::get_if<NegationClause>(&bi)) {
            AggClause agg;
            agg.pat = Pattern{PatternKind::Tuple, "", {}, {}, false, neg->span, "()"};
            agg.aggregator_expr = "lattix::agg::not_agg";
            agg.bound_args = {};
            agg.rel = neg->rel;
            agg.rel_args = neg->args;
            agg.span = neg->span;
            temp.push_back(std::move(agg));
        } else if (const auto* gen = std::get_if<GeneratorClause>(&bi)) {
            temp.push_back(*gen);
        } else if (const auto* cond = std::get_if<CondClause>(&bi)) {
            temp.push_back(*cond);
        } else if (const auto* agg = std::get_if<AggClause>(&bi)) {
            temp.push_back(*agg);
        } else {
            throw CompileError(SourceSpan{}, "internal error: unexpected unexpanded body item in HIR");
        }
    }

    // Pass 2: Desugar repeated variables within the same BodyClause (e.g. edge(x, x) or r(x, x + 1)).
    std::unordered_map<std::string, std::size_t> bound_at_clause;
    for (std::size_t idx = 0; idx < temp.size(); ++idx) {
        if (auto* tc = std::get_if<TempClause>(&temp[idx])) {
            std::vector<CondClause> eq_conds;
            for (std::size_t a = 0; a < tc->args.size(); ++a) {
                const std::string& expr = tc->args[a];
                auto fvs = extract_free_vars(expr);
                bool refs_same_clause = false;
                for (const auto& v : fvs) {
                    auto it = bound_at_clause.find(v);
                    if (it != bound_at_clause.end() && it->second == idx) {
                        refs_same_clause = true;
                        break;
                    }
                }
                if (refs_same_clause) {
                    std::string fresh = gensym.next("__rep_");
                    eq_conds.push_back(CondClause{
                        CondClause::Kind::If,
                        Pattern{},
                        "(" + fresh + ") == (" + expr + ")",
                        tc->span});
                    tc->args[a] = fresh;
                } else if (auto id = expr_as_simple_ident(expr)) {
                    bound_at_clause.emplace(*id, idx);
                }
            }
            if (!eq_conds.empty()) {
                tc->cond_clauses.insert(tc->cond_clauses.begin(), eq_conds.begin(), eq_conds.end());
            }
            for (const auto& cc : tc->cond_clauses) {
                for (const auto& v : pattern_bound_vars(cc.pat)) {
                    bound_at_clause.emplace(v, idx);
                }
            }
        } else if (auto* gen = std::get_if<GeneratorClause>(&temp[idx])) {
            for (const auto& v : pattern_bound_vars(gen->pat)) {
                bound_at_clause.emplace(v, idx);
            }
        } else if (auto* cond = std::get_if<CondClause>(&temp[idx])) {
            for (const auto& v : pattern_bound_vars(cond->pat)) {
                bound_at_clause.emplace(v, idx);
            }
        } else if (auto* agg = std::get_if<AggClause>(&temp[idx])) {
            for (const auto& v : pattern_bound_vars(agg->pat)) {
                bound_at_clause.emplace(v, idx);
            }
        }
    }

    // Pass 3: Convert TempItem -> HirBodyItem with relation/arity validation and index inference.
    std::vector<HirBodyItem> hir_items;
    hir_items.reserve(temp.size());
    std::unordered_set<std::string> grounded;

    for (auto& ti : temp) {
        if (auto* tc = std::get_if<TempClause>(&ti)) {
            auto rit = relations.find(tc->rel);
            if (rit == relations.end()) {
                throw CompileError(tc->span, "relation `" + tc->rel + "` is not defined");
            }
            const auto& rinfo = rit->second;
            if (rinfo.arity() != tc->args.size()) {
                throw CompileError(
                    tc->span,
                    "wrong arity for relation `" + tc->rel + "` (expected " +
                        std::to_string(rinfo.arity()) + ", found " + std::to_string(tc->args.size()) + ")");
            }
            std::vector<std::size_t> key_cols;
            for (std::size_t c = 0; c < tc->args.size(); ++c) {
                if (auto id = expr_as_simple_ident(tc->args[c])) {
                    if (grounded.contains(*id)) {
                        key_cols.push_back(c);
                    } else {
                        grounded.insert(*id);
                    }
                } else {
                    key_cols.push_back(c);
                }
            }
            for (const auto& cc : tc->cond_clauses) {
                for (const auto& v : pattern_bound_vars(cc.pat)) {
                    grounded.insert(v);
                }
            }
            HirBodyClause hbc;
            hbc.rel = tc->rel;
            hbc.index = make_logical_index(tc->rel, rinfo.arity(), std::move(key_cols));
            hbc.args = std::move(tc->args);
            hbc.cond_clauses = std::move(tc->cond_clauses);
            hbc.span = tc->span;
            hir_items.push_back(std::move(hbc));
        } else if (auto* gen = std::get_if<GeneratorClause>(&ti)) {
            for (const auto& v : pattern_bound_vars(gen->pat)) {
                grounded.insert(v);
            }
            hir_items.push_back(std::move(*gen));
        } else if (auto* cond = std::get_if<CondClause>(&ti)) {
            for (const auto& v : pattern_bound_vars(cond->pat)) {
                grounded.insert(v);
            }
            hir_items.push_back(std::move(*cond));
        } else if (auto* agg = std::get_if<AggClause>(&ti)) {
            auto rit = relations.find(agg->rel);
            if (rit == relations.end()) {
                throw CompileError(agg->span, "relation `" + agg->rel + "` is not defined");
            }
            const auto& rinfo = rit->second;
            if (rinfo.arity() != agg->rel_args.size()) {
                throw CompileError(
                    agg->span,
                    "wrong arity for relation `" + agg->rel + "` in aggregation (expected " +
                        std::to_string(rinfo.arity()) + ", found " + std::to_string(agg->rel_args.size()) + ")");
            }

            std::unordered_set<std::string> agg_bound_set(agg->bound_args.begin(), agg->bound_args.end());
            std::vector<std::size_t> key_cols;
            for (std::size_t c = 0; c < agg->rel_args.size(); ++c) {
                if (is_wildcard_expr(agg->rel_args[c])) {
                    continue;
                }
                if (auto id = expr_as_simple_ident(agg->rel_args[c])) {
                    if (agg_bound_set.contains(*id)) {
                        continue;
                    }
                }
                key_cols.push_back(c);
            }

            std::vector<std::pair<std::size_t, std::string>> agg_col_indices;
            for (const auto& bvar : agg->bound_args) {
                bool found = false;
                for (std::size_t c = 0; c < agg->rel_args.size(); ++c) {
                    if (auto id = expr_as_simple_ident(agg->rel_args[c]); id && *id == bvar) {
                        agg_col_indices.emplace_back(c, bvar);
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    throw CompileError(
                        agg->span,
                        "aggregation variable `" + bvar + "` is not bound in `" + agg->rel + "(...)`");
                }
            }

            for (const auto& v : pattern_bound_vars(agg->pat)) {
                grounded.insert(v);
            }

            bool is_neg = (agg->aggregator_expr == "lattix::agg::not_agg" && agg->bound_args.empty());
            HirAggClause hag;
            hag.pat = std::move(agg->pat);
            hag.aggregator_expr = std::move(agg->aggregator_expr);
            hag.bound_args = std::move(agg->bound_args);
            hag.rel = agg->rel;
            hag.index = make_logical_index(agg->rel, rinfo.arity(), std::move(key_cols));
            hag.rel_args = std::move(agg->rel_args);
            hag.agg_col_indices = std::move(agg_col_indices);
            hag.is_negation = is_neg;
            hag.span = agg->span;
            hir_items.push_back(std::move(hag));
        }
    }

    return hir_items;
}

} // namespace

std::string LogicalIndex::ir_name() const {
    std::ostringstream os;
    os << rel_name << "_idx_";
    if (key_cols.empty()) {
        os << "none";
    } else {
        for (std::size_t i = 0; i < key_cols.size(); ++i) {
            if (i > 0) os << "_";
            os << key_cols[i];
        }
    }
    return os.str();
}

LogicalIndex make_logical_index(
    std::string rel_name,
    std::size_t arity,
    std::vector<std::size_t> key_cols) {
    LogicalIndex idx;
    idx.rel_name = std::move(rel_name);
    idx.key_cols = std::move(key_cols);
    for (std::size_t c = 0; c < arity; ++c) {
        if (std::find(idx.key_cols.begin(), idx.key_cols.end(), c) == idx.key_cols.end()) {
            idx.val_cols.push_back(c);
        }
    }
    return idx;
}

std::string normalize_ds_provider(const std::string& raw) {
    std::string s = trim_ws(raw);
    if (s.rfind("::", 0) == 0) {
        s = s.substr(2);
    }
    s = strip_prefix(s, "lattix_byods_rels::");
    s = strip_prefix(s, "ascent_byods_rels::"); // Rust Ascent compat
    if (s == "default_ds" || s == "rel" || s == "lattix::rel") {
        return "lattix::byods::default_ds";
    }
    static const std::unordered_set<std::string> kKnownByods = {
        "eqrel", "eqrel_ternary", "ceqrel",
        "trrel", "trrel_ternary", "trrel_uf", "trrel_roaring",
        "btree_rel"
    };
    if (kKnownByods.contains(s)) {
        return "lattix::byods::" + s;
    }
    return s;
}

void recompute_hir_indices(HirProgram& prog) {
    prog.relation_indices.clear();

    // Always include full index for every relation (and lattice key index 0..arity-2 for lattices).
    for (const auto& name : prog.relation_order) {
        const auto& rinfo = prog.relations.at(name);
        std::vector<std::size_t> full_cols;
        full_cols.reserve(rinfo.arity());
        for (std::size_t c = 0; c < rinfo.arity(); ++c) {
            full_cols.push_back(c);
        }
        prog.relation_indices[name].insert(make_logical_index(name, rinfo.arity(), std::move(full_cols)));
        if (rinfo.is_lattice && rinfo.arity() >= 1) {
            std::vector<std::size_t> lat_key;
            for (std::size_t c = 0; c + 1 < rinfo.arity(); ++c) {
                lat_key.push_back(c);
            }
            prog.relation_indices[name].insert(make_logical_index(name, rinfo.arity(), std::move(lat_key)));
        }
    }

    for (auto& rule : prog.rules) {
        std::unordered_set<std::string> grounded;
        for (auto& bi : rule.body) {
            if (auto* bc = std::get_if<HirBodyClause>(&bi)) {
                const auto& rinfo = prog.relations.at(bc->rel);
                std::vector<std::size_t> key_cols;
                for (std::size_t c = 0; c < bc->args.size(); ++c) {
                    if (auto id = expr_as_simple_ident(bc->args[c])) {
                        if (grounded.contains(*id)) {
                            key_cols.push_back(c);
                        } else {
                            grounded.insert(*id);
                        }
                    } else {
                        key_cols.push_back(c);
                    }
                }
                for (const auto& cc : bc->cond_clauses) {
                    for (const auto& v : pattern_bound_vars(cc.pat)) {
                        grounded.insert(v);
                    }
                }
                bc->index = make_logical_index(bc->rel, rinfo.arity(), std::move(key_cols));
                prog.relation_indices[bc->rel].insert(bc->index);
            } else if (auto* gen = std::get_if<GeneratorClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(gen->pat)) {
                    grounded.insert(v);
                }
            } else if (auto* cond = std::get_if<CondClause>(&bi)) {
                for (const auto& v : pattern_bound_vars(cond->pat)) {
                    grounded.insert(v);
                }
            } else if (auto* agg = std::get_if<HirAggClause>(&bi)) {
                const auto& rinfo = prog.relations.at(agg->rel);
                std::unordered_set<std::string> bound_set(agg->bound_args.begin(), agg->bound_args.end());
                std::vector<std::size_t> key_cols;
                for (std::size_t c = 0; c < agg->rel_args.size(); ++c) {
                    if (is_wildcard_expr(agg->rel_args[c])) continue;
                    if (auto id = expr_as_simple_ident(agg->rel_args[c]); id && bound_set.contains(*id)) continue;
                    key_cols.push_back(c);
                }
                agg->index = make_logical_index(agg->rel, rinfo.arity(), std::move(key_cols));
                prog.relation_indices[agg->rel].insert(agg->index);
                for (const auto& v : pattern_bound_vars(agg->pat)) {
                    grounded.insert(v);
                }
            }
        }
    }
}

HirProgram compile_to_hir(const ProgramAst& ast, const CompilerOptions& opts) {
    HirProgram hir;
    hir.source_file = ast.source_file;
    hir.top_verbatim = ast.top_verbatim;
    hir.bottom_verbatim = ast.bottom_verbatim;
    hir.struct_decl = ast.struct_decl.value_or(StructDecl{});

    // Populate config from CLI options first, then merge inner attributes #![...]
    hir.config.parallel = opts.parallel;
    hir.config.inter_rule_parallelism = opts.inter_rule_parallelism;
    hir.config.wcoj = opts.wcoj;
    hir.config.covering_indices = opts.covering_indices;
    hir.config.magic_sets = opts.magic_sets;
    hir.config.measure_rule_times = opts.measure_rule_times;
    hir.config.generate_run_timeout = opts.generate_run_timeout;
    hir.config.emit_line_directives = opts.emit_line_directives;
    hir.config.target_namespace = opts.target_namespace;
    if (!opts.default_ds.empty()) {
        hir.config.default_ds = DsSpec{normalize_ds_provider(opts.default_ds), {}, {}};
    }

    bool has_explicit_default_ds = !opts.default_ds.empty();
    for (const auto& attr : ast.inner_attrs) {
        if (attr.name == "measure_rule_times") {
            hir.config.measure_rule_times = true;
        } else if (attr.name == "generate_run_timeout") {
            hir.config.generate_run_timeout = true;
        } else if (attr.name == "parallel") {
            hir.config.parallel = true;
        } else if (attr.name == "inter_rule_parallelism") {
            hir.config.inter_rule_parallelism = true;
            hir.config.parallel = true;
        } else if (attr.name == "wcoj") {
            hir.config.wcoj = true;
        } else if (attr.name == "covering_indices") {
            hir.config.covering_indices = true;
        } else if (attr.name == "magic_sets") {
            hir.config.magic_sets = true;
        } else if (attr.name == "ds") {
            hir.config.default_ds = parse_ds_attribute(attr);
            has_explicit_default_ds = true;
        } else {
            throw CompileError(attr.span, "unrecognized inner attribute `#![" + attr.name + "]`");
        }
    }

    // When --covering or --wcoj is active and no non-btree default DS was explicitly specified,
    // upgrade default relations to lattix::byods::btree_rel.
    if ((hir.config.covering_indices || hir.config.wcoj) && !has_explicit_default_ds) {
        hir.config.default_ds = DsSpec{"lattix::byods::btree_rel", {}, {}};
    }

    // Register relations & lattices
    for (const auto& rdecl : ast.relations) {
        std::optional<DsSpec> rel_ds;
        for (const auto& attr : rdecl.attrs) {
            if (attr.name == "ds") {
                if (rel_ds.has_value()) {
                    throw CompileError(attr.span, "multiple `#[ds(...)]` attributes on relation `" + rdecl.name + "`");
                }
                if (rdecl.is_lattice) {
                    throw CompileError(attr.span, "lattice `" + rdecl.name + "` cannot have a custom `#[ds(...)]` provider");
                }
                rel_ds = parse_ds_attribute(attr);
            } else {
                throw CompileError(attr.span, "unrecognized relation attribute `#[" + attr.name + "]`");
            }
        }

        if (rdecl.is_lattice && rdecl.field_types.empty()) {
            throw CompileError(rdecl.span, "lattice `" + rdecl.name + "` must have at least one column");
        }

        RelationInfo info;
        info.name = rdecl.name;
        info.field_types = rdecl.field_types;
        info.is_lattice = rdecl.is_lattice;
        info.init_expr = rdecl.init_expr;
        info.span = rdecl.span;
        if (!rdecl.is_lattice) {
            if (rel_ds.has_value()) {
                info.ds = *rel_ds;
                info.explicit_ds = true;
            } else {
                info.ds = hir.config.default_ds;
                info.explicit_ds = false;
            }
        }

        if (!hir.relations.contains(info.name)) {
            hir.relation_order.push_back(info.name);
        }
        hir.relations[info.name] = std::move(info);
    }

    // Validate query declarations
    for (const auto& q : ast.queries) {
        auto it = hir.relations.find(q.rel);
        if (it == hir.relations.end()) {
            throw CompileError(q.span, "query references undefined relation `" + q.rel + "`");
        }
        if (!q.args.empty() && q.args.size() != it->second.arity()) {
            throw CompileError(
                q.span,
                "wrong arity in `query " + q.rel + "(...)` (expected " +
                    std::to_string(it->second.arity()) + ", found " + std::to_string(q.args.size()) + ")");
        }
        hir.queries.push_back(q);
    }

    // Lower rules: DNF expansion -> desugaring -> validation
    FreshNameGen gensym;
    for (const auto& rule : ast.rules) {
        std::vector<HirHeadClause> hir_heads;
        hir_heads.reserve(rule.heads.size());
        for (const auto& hi : rule.heads) {
            const auto* hc = std::get_if<HeadClause>(&hi);
            if (!hc) {
                throw CompileError(rule.span, "internal error: unexpanded macro in rule head");
            }
            auto rit = hir.relations.find(hc->rel);
            if (rit == hir.relations.end()) {
                throw CompileError(hc->span, "head relation `" + hc->rel + "` is not defined");
            }
            if (rit->second.arity() != hc->args.size()) {
                throw CompileError(
                    hc->span,
                    "wrong arity for head relation `" + hc->rel + "` (expected " +
                        std::to_string(rit->second.arity()) + ", found " + std::to_string(hc->args.size()) + ")");
            }
            hir_heads.push_back(HirHeadClause{hc->rel, hc->args, hc->span});
        }

        if (rule.body.empty()) {
            HirRule hr;
            hr.heads = std::move(hir_heads);
            hr.span = rule.span;
            hir.rules.push_back(std::move(hr));
            continue;
        }

        auto dnf_branches = expand_body_dnf(rule.body);
        for (const auto& branch : dnf_branches) {
            HirRule hr;
            hr.heads = hir_heads;
            hr.body = desugar_conjunction(branch, hir.relations, gensym);
            hr.span = rule.span;
            hir.rules.push_back(std::move(hr));
        }
    }

    recompute_hir_indices(hir);
    return hir;
}

} // namespace lattix::compiler
