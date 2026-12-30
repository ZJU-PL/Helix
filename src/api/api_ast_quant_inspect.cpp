#include "api/api_ast_internal.hpp"
#include "logic/term_utils.hpp"

#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

static void collect_term_symbol_names(Term* root, std::unordered_set<std::string_view>& out,
                                      std::unordered_set<Term*>& visited) {
    if (!root || !visited.insert(root).second) return;
    switch (root->kind()) {
        case TermKind::Constant:
            break;
        case TermKind::Variable:
            out.insert(root->as_var()->name());
            break;
        case TermKind::Application: {
            auto* app = root->as_app();
            if (app->num_params() == 0 && !app->function()->is_intern()) {
                out.insert(app->function()->name());
            }
            for (Term* p : app->parameters()) collect_term_symbol_names(p, out, visited);
            break;
        }
        case TermKind::Let: {
            auto* lt = root->as_let();
            for (Term* v : lt->values()) collect_term_symbol_names(v, out, visited);
            collect_term_symbol_names(lt->subterm(), out, visited);
            break;
        }
        case TermKind::Quantified:
            collect_term_symbol_names(root->as_quant()->subformula(), out, visited);
            break;
        case TermKind::Annotated:
            collect_term_symbol_names(root->as_annot()->subterm(), out, visited);
            break;
        case TermKind::Lambda:
            collect_term_symbol_names(root->as_lambda()->subterm(), out, visited);
            break;
        case TermKind::Match: {
            auto* mt = root->as_match();
            collect_term_symbol_names(mt->data_term(), out, visited);
            for (const auto& mc : mt->cases()) collect_term_symbol_names(mc.body, out, visited);
            break;
        }
    }
}

static std::vector<TermVariable*> prepare_binder_subst(
    Theory& th,
    std::span<TermVariable* const> bound_vars,
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& inner_map,
    bool& renamed) {
    renamed = false;
    for (TermVariable* v : bound_vars) inner_map.erase(v);
    std::vector<TermVariable*> nvars(bound_vars.begin(), bound_vars.end());
    if (inner_map.empty()) return nvars;

    std::unordered_set<std::string_view> rhs_names;
    std::unordered_set<Term*> visited;
    for (const auto& [k, val] : inner_map) {
        (void)k;
        collect_term_symbol_names(val, rhs_names, visited);
    }
    if (rhs_names.empty()) return nvars;

    std::unordered_set<std::string> taken;
    for (std::string_view nm : rhs_names) taken.emplace(nm);
    for (TermVariable* v : bound_vars) taken.emplace(v->name());

    for (size_t i = 0; i < nvars.size(); ++i) {
        TermVariable* v = nvars[i];
        if (rhs_names.count(v->name())) {
            std::string base(v->name());
            unsigned idx = 0;
            std::string cand;
            do {
                cand = base + "!" + std::to_string(idx++);
            } while (taken.count(cand));
            taken.insert(cand);
            TermVariable* nv = th.create_term_variable(cand, v->sort());
            nvars[i] = nv;
            inner_map[v] = nv;
            renamed = true;
        }
    }
    return nvars;
}

Term* subst_term_map(Theory& th, Term* root,
                     const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& smap,
                     std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo) {
    if (!root) return nullptr;
    if (auto it = smap.find(root); it != smap.end()) return it->second;
    if (auto it = memo.find(root); it != memo.end()) return it->second;
    Term* res = root;
    switch (root->kind()) {
        case TermKind::Constant:
        case TermKind::Variable:
            break;
        case TermKind::Application: {
            auto* app = root->as_app();
            bool ch = false;
            std::vector<Term*> args;
            args.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = subst_term_map(th, p, smap, memo);
                if (np != p) ch = true;
                args.push_back(np);
            }
            if (ch) res = th.term(app->function(), args);
            break;
        }
        case TermKind::Let: {
            auto* lt = root->as_let();
            bool ch = false;
            std::vector<Term*> nvals;
            nvals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                Term* nv = subst_term_map(th, v, smap, memo);
                if (nv != v) ch = true;
                nvals.push_back(nv);
            }
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_map = smap;
            bool renamed = false;
            auto nvars = prepare_binder_subst(th, lt->variables(), inner_map, renamed);
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_memo;
            Term* nsub = subst_term_map(th, lt->subterm(), inner_map, inner_memo);
            if (nsub != lt->subterm() || renamed) ch = true;
            if (ch) res = th.let(nvars, nvals, nsub);
            break;
        }
        case TermKind::Quantified: {
            auto* q = root->as_quant();
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_map = smap;
            bool renamed = false;
            auto nvars = prepare_binder_subst(th, q->variables(), inner_map, renamed);
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_memo;
            Term* nsub = subst_term_map(th, q->subformula(), inner_map, inner_memo);
            if (nsub != q->subformula() || renamed) {
                res = th.quantified_formula(q->quantifier(), nvars, nsub);
            }
            break;
        }
        case TermKind::Annotated: {
            auto* at = root->as_annot();
            bool ch = false;
            std::vector<Annotation> nanns;
            nanns.reserve(at->annotations().size());
            for (const auto& ann : at->annotations()) {
                Annotation na = ann;
                if (std::holds_alternative<std::vector<Term*>>(ann.value)) {
                    const auto& pts = std::get<std::vector<Term*>>(ann.value);
                    std::vector<Term*> npts;
                    npts.reserve(pts.size());
                    bool pch = false;
                    for (Term* pt : pts) {
                        Term* npt = subst_term_map(th, pt, smap, memo);
                        if (npt != pt) pch = true;
                        npts.push_back(npt);
                    }
                    if (pch) ch = true;
                    na.value = std::move(npts);
                } else if (std::holds_alternative<Term*>(ann.value)) {
                    Term* old_t = std::get<Term*>(ann.value);
                    Term* new_t = subst_term_map(th, old_t, smap, memo);
                    if (new_t != old_t) ch = true;
                    na.value = new_t;
                }
                nanns.push_back(std::move(na));
            }
            Term* nsub = subst_term_map(th, at->subterm(), smap, memo);
            if (nsub != at->subterm()) ch = true;
            if (ch) res = th.annotated_term(nanns, nsub);
            break;
        }
        case TermKind::Lambda: {
            auto* lm = root->as_lambda();
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_map = smap;
            bool renamed = false;
            auto nvars = prepare_binder_subst(th, lm->variables(), inner_map, renamed);
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_memo;
            Term* nsub = subst_term_map(th, lm->subterm(), inner_map, inner_memo);
            if (nsub != lm->subterm() || renamed) res = th.lambda(nvars, nsub);
            break;
        }
        case TermKind::Match: {
            auto* mt = root->as_match();
            bool ch = false;
            Term* ndata = subst_term_map(th, mt->data_term(), smap, memo);
            if (ndata != mt->data_term()) ch = true;
            std::vector<MatchTerm::Case> ncases;
            ncases.reserve(mt->cases().size());
            for (const auto& mc : mt->cases()) {
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_map = smap;
                bool renamed = false;
                auto nvars = prepare_binder_subst(th, mc.vars, inner_map, renamed);
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> inner_memo;
                Term* nbody = subst_term_map(th, mc.body, inner_map, inner_memo);
                if (nbody != mc.body || renamed) ch = true;
                ncases.push_back(MatchTerm::Case{mc.constructor, std::move(nvars), nbody});
            }
            if (ch) res = th.match(ndata, ncases);
            break;
        }
    }
    memo[root] = res;
    return res;
}

Term* build_quant_debruijn(context* ctx, int quant_kind,
                           unsigned num_patterns, Helix_pattern const patterns[],
                           unsigned num_decls, Helix_sort const sorts[],
                           Helix_symbol const decl_names[], Helix_ast body_ast) {
    Theory& th = ctx->theory();
    Term* body = get_term(of_ctx(ctx), body_ast);
    if (!body) return nullptr;
    if (!body->sort()->is_bool_sort()) {
        ctx->set_error(HELIX_SORT_ERROR, "quantifier body must have sort Bool");
        return nullptr;
    }
    if (num_patterns > 0 && !patterns) {
        ctx->set_error(HELIX_INVALID_PATTERN, "null patterns array");
        return nullptr;
    }
    if (num_decls == 0) return body;
    std::vector<TermVariable*> bvars;
    bvars.reserve(num_decls);
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> smap;
    for (unsigned i = 0; i < num_decls; ++i) {
        if (!decl_names[i]) {
            ctx->set_error(HELIX_INVALID_ARG, "null quantifier bound variable name");
            return nullptr;
        }
        Sort* s = get_sort(of_ctx(ctx), sorts[i]);
        if (!s) return nullptr;
        std::string nm = ctx->symbol_name_str(to_sym(decl_names[i]));
        TermVariable* tv = th.create_term_variable(nm, s);
        bvars.push_back(tv);
        unsigned db_idx = num_decls - 1 - i;
        TermVariable* sentinel = ctx->mk_bound_var(db_idx, s);
        smap[sentinel] = tv;
    }
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    Term* nbody = smap.empty() ? body : subst_term_map(th, body, smap, memo);
    if (num_patterns > 0) {
        std::vector<Annotation> anns;
        anns.reserve(num_patterns);
        for (unsigned pi = 0; pi < num_patterns; ++pi) {
            ast_ref* pr = to_ast_ref(patterns[pi]);
            if (!pr || pr->kind != ast_kind_tag::Pattern) {
                ctx->set_error(HELIX_INVALID_PATTERN, "invalid pattern handle");
                return nullptr;
            }
            std::vector<Term*> pterms;
            pterms.reserve(pr->pattern_terms.size());
            for (Term* pt : pr->pattern_terms) {
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> pmemo;
                pterms.push_back(subst_term_map(th, pt, smap, pmemo));
            }
            Annotation a;
            a.key = th.intern_string(smtlib::PATTERN);
            a.value = std::move(pterms);
            anns.push_back(std::move(a));
        }
        nbody = th.annotated_term(anns, nbody);
    }
    return th.quantified_formula(quant_kind, bvars, nbody);
}

Term* build_quant_const(context* ctx, int quant_kind,
                        unsigned num_bound, Helix_app const bound[],
                        unsigned num_patterns, Helix_pattern const patterns[],
                        Helix_ast body_ast) {
    Theory& th = ctx->theory();
    Term* body = get_term(of_ctx(ctx), body_ast);
    if (!body) return nullptr;
    if (!body->sort()->is_bool_sort()) {
        ctx->set_error(HELIX_SORT_ERROR, "quantifier body must have sort Bool");
        return nullptr;
    }
    if (num_patterns > 0 && !patterns) {
        ctx->set_error(HELIX_INVALID_PATTERN, "null patterns array");
        return nullptr;
    }
    if (num_bound == 0) return body;
    std::vector<TermVariable*> bvars;
    bvars.reserve(num_bound);
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> smap;
    for (unsigned i = 0; i < num_bound; ++i) {
        Term* bt = get_term(of_ctx(ctx), Helix_app_to_ast(of_ctx(ctx), bound[i]));
        if (!bt) return nullptr;
        if (smap.count(bt)) {
            ctx->set_error(HELIX_INVALID_ARG, "duplicate bound variable in quantifier");
            return nullptr;
        }
        std::string nm;
        if (bt->is_variable()) {
            nm = std::string(bt->as_var()->name());
        } else if (bt->is_application() && bt->as_app()->num_params() == 0) {
            nm = std::string(bt->as_app()->function()->name());
        } else {
            ctx->set_error(HELIX_INVALID_ARG, "bound variable in quantifier must be a constant or variable");
            return nullptr;
        }
        TermVariable* tv = th.create_term_variable(nm, bt->sort());
        bvars.push_back(tv);
        smap[bt] = tv;
    }
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    Term* nbody = smap.empty() ? body : subst_term_map(th, body, smap, memo);
    if (num_patterns > 0) {
        std::vector<Annotation> anns;
        anns.reserve(num_patterns);
        for (unsigned pi = 0; pi < num_patterns; ++pi) {
            ast_ref* pr = to_ast_ref(patterns[pi]);
            if (!pr || pr->kind != ast_kind_tag::Pattern) {
                ctx->set_error(HELIX_INVALID_PATTERN, "invalid pattern handle");
                return nullptr;
            }
            std::vector<Term*> pterms;
            pterms.reserve(pr->pattern_terms.size());
            for (Term* pt : pr->pattern_terms) {
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> pmemo;
                pterms.push_back(subst_term_map(th, pt, smap, pmemo));
            }
            Annotation a;
            a.key = th.intern_string(smtlib::PATTERN);
            a.value = std::move(pterms);
            anns.push_back(std::move(a));
        }
        nbody = th.annotated_term(anns, nbody);
    }
    return th.quantified_formula(quant_kind, bvars, nbody);
}

} // namespace

extern "C" {

// =========================================================================
// Quantifiers, Patterns & Bound Variables
// =========================================================================

Helix_ast HELIX_API Helix_mk_bound(Helix_context c, unsigned index, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* s = get_sort(c, ty);
        if (!s) return nullptr;
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->mk_bound_var(index, s)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_pattern HELIX_API Helix_mk_pattern(Helix_context c, unsigned num_patterns,
                                         Helix_ast const terms[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_patterns == 0 || !terms) {
        to_ctx(c)->set_error(HELIX_INVALID_PATTERN, "pattern must have at least one term");
        return nullptr;
    }
    HELIX_API_TRY
        std::vector<Term*> pts;
        pts.reserve(num_patterns);
        for (unsigned i = 0; i < num_patterns; ++i) {
            Term* t = get_term(c, terms[i]);
            if (!t) return nullptr;
            pts.push_back(t);
        }
        return of_pat_ref(to_ctx(c)->wrap_pattern(std::move(pts)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_forall(Helix_context c, unsigned /*weight*/,
                                    unsigned num_patterns, Helix_pattern const patterns[],
                                    unsigned num_decls, Helix_sort const sorts[],
                                    Helix_symbol const decl_names[], Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_decls > 0 && (!sorts || !decl_names)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sorts or decl_names");
        return nullptr;
    }
    HELIX_API_TRY
        Term* q = build_quant_debruijn(to_ctx(c), QuantifiedFormula::FORALL,
                                       num_patterns, patterns, num_decls, sorts, decl_names, body);
        return q ? of_ast_ref(to_ctx(c)->wrap_term(q)) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_exists(Helix_context c, unsigned /*weight*/,
                                    unsigned num_patterns, Helix_pattern const patterns[],
                                    unsigned num_decls, Helix_sort const sorts[],
                                    Helix_symbol const decl_names[], Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_decls > 0 && (!sorts || !decl_names)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null sorts or decl_names");
        return nullptr;
    }
    HELIX_API_TRY
        Term* q = build_quant_debruijn(to_ctx(c), QuantifiedFormula::EXISTS,
                                       num_patterns, patterns, num_decls, sorts, decl_names, body);
        return q ? of_ast_ref(to_ctx(c)->wrap_term(q)) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_forall_const(Helix_context c, unsigned /*weight*/,
                                          unsigned num_bound, Helix_app const bound[],
                                          unsigned num_patterns, Helix_pattern const patterns[],
                                          Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_bound > 0 && !bound) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null bound"); return nullptr; }
    HELIX_API_TRY
        Term* q = build_quant_const(to_ctx(c), QuantifiedFormula::FORALL,
                                    num_bound, bound, num_patterns, patterns, body);
        return q ? of_ast_ref(to_ctx(c)->wrap_term(q)) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_exists_const(Helix_context c, unsigned /*weight*/,
                                          unsigned num_bound, Helix_app const bound[],
                                          unsigned num_patterns, Helix_pattern const patterns[],
                                          Helix_ast body) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_bound > 0 && !bound) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null bound"); return nullptr; }
    HELIX_API_TRY
        Term* q = build_quant_const(to_ctx(c), QuantifiedFormula::EXISTS,
                                    num_bound, bound, num_patterns, patterns, body);
        return q ? of_ast_ref(to_ctx(c)->wrap_term(q)) : nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_pattern_to_ast(Helix_context c, Helix_pattern p) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p || to_ast_ref(p)->kind != ast_kind_tag::Pattern) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid pattern");
        return nullptr;
    }
    return of_ast_ref(to_ast_ref(p));
}

// =========================================================================
// AST Inspection, Substitution, Simplification & Printing
// =========================================================================

Helix_ast_kind HELIX_API Helix_get_ast_kind(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, HELIX_UNKNOWN_AST);
    if (!a) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null ast"); return HELIX_UNKNOWN_AST; }
    ast_ref* r = to_ast_ref(a);
    if (r->kind == ast_kind_tag::Sort) return HELIX_SORT_AST;
    if (r->kind == ast_kind_tag::FuncDecl) return HELIX_FUNC_DECL_AST;
    if (r->kind != ast_kind_tag::Term || !r->term) return HELIX_UNKNOWN_AST;
    switch (r->term->kind()) {
        case TermKind::Constant:
            return r->term->as_const()->is_string() ? HELIX_UNKNOWN_AST : HELIX_NUMERAL_AST;
        case TermKind::Application: return HELIX_APP_AST;
        case TermKind::Variable: return HELIX_VAR_AST;
        case TermKind::Quantified: return HELIX_QUANTIFIER_AST;
        case TermKind::Lambda: return HELIX_QUANTIFIER_AST;
        case TermKind::Let: return HELIX_LET_AST;
        case TermKind::Annotated: return HELIX_ANNOTATED_AST;
        default: return HELIX_UNKNOWN_AST;
    }
}

unsigned HELIX_API Helix_get_ast_id(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!a) return 0;
    ast_ref* r = to_ast_ref(a);
    if (r->kind == ast_kind_tag::Term && r->term) return r->term->id();
    if (r->kind == ast_kind_tag::Sort && r->sort) return r->sort->id();
    if (r->kind == ast_kind_tag::FuncDecl && r->fun) return r->fun->id();
    return 0;
}

unsigned HELIX_API Helix_get_ast_hash(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!a) return 0;
    ast_ref* r = to_ast_ref(a);
    if (r->kind == ast_kind_tag::Term && r->term) return r->term->hash_code();
    if (r->kind == ast_kind_tag::Sort && r->sort) return r->sort->hash_code();
    if (r->kind == ast_kind_tag::FuncDecl && r->fun) return r->fun->hash_code();
    return 0;
}

Helix_sort HELIX_API Helix_get_sort(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        return of_sort_ref(to_ctx(c)->wrap_sort(t->sort()));
    HELIX_API_CATCH(c, nullptr)
}

bool HELIX_API Helix_is_well_sorted(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    if (!t || to_ast_ref(t)->kind != ast_kind_tag::Term) return false;
    return to_ast_ref(t)->term && to_ast_ref(t)->term->sort() != nullptr;
}

Helix_app HELIX_API Helix_to_app(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Term* t = get_term(c, a);
    if (!t || !(t->is_application() || (t->is_constant() && !t->as_const()->is_string()))) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not an application");
        return nullptr;
    }
    return of_app_ref(to_ast_ref(a));
}

Helix_ast HELIX_API Helix_app_to_ast(Helix_context c, Helix_app a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!a) return nullptr;
    return of_ast_ref(to_ast_ref(a));
}

Helix_func_decl HELIX_API Helix_get_app_decl(Helix_context c, Helix_app a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, Helix_app_to_ast(c, a));
        if (!t) return nullptr;
        if (t->is_application()) {
            return of_fun_ref(to_ctx(c)->wrap_fun(t->as_app()->function()));
        }
        if (t->is_constant() && !t->as_const()->is_string()) {
            Theory& th = to_ctx(c)->theory();
            Sort* s = t->sort();
            std::string_view nm = s->is_bitvec_sort() ? "bv"
                                : (s->is_fp_sort() ? "fp"
                                : (s->is_finite_field_sort() ? "ff"
                                : (s->is_real_sort() ? "Real" : "Int")));
            std::string wbuf;
            std::vector<std::string_view> idxs;
            if (s->is_bitvec_sort()) {
                wbuf = std::to_string(s->bitvec_width());
                idxs.push_back(wbuf);
            }
            FunctionSymbol* nf = th.get_or_create_instantiated_fun(
                nm, idxs, {}, s, FunctionSymbol::INTERNAL | FunctionSymbol::NUMERALDECL);
            return of_fun_ref(to_ctx(c)->wrap_fun(nf));
        }
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not an application");
        return nullptr;
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_get_app_num_args(Helix_context c, Helix_app a) {
    HELIX_RESET_ERR_RET(c, 0);
    Term* t = get_term(c, Helix_app_to_ast(c, a));
    if (!t || !t->is_application()) return 0;
    return t->as_app()->num_params();
}

Helix_ast HELIX_API Helix_get_app_arg(Helix_context c, Helix_app a, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, Helix_app_to_ast(c, a));
        if (!t) return nullptr;
        if (!t->is_application()) {
            if (t->is_constant() && !t->as_const()->is_string()) {
                to_ctx(c)->set_error(HELIX_IOB, "app arg index out of bounds");
            }
            return nullptr;
        }
        if (i >= t->as_app()->num_params()) {
            to_ctx(c)->set_error(HELIX_IOB, "app arg index out of bounds");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(t->as_app()->param(i)));
    HELIX_API_CATCH(c, nullptr)
}

bool HELIX_API Helix_is_quantifier_forall(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::Term) return false;
    Term* t = to_ast_ref(a)->term;
    return t && t->is_quantified() && t->as_quant()->is_forall();
}

bool HELIX_API Helix_is_quantifier_exists(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::Term) return false;
    Term* t = to_ast_ref(a)->term;
    return t && t->is_quantified() && t->as_quant()->is_exists();
}

bool HELIX_API Helix_is_lambda(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::Term) return false;
    Term* t = to_ast_ref(a)->term;
    return t && t->is_lambda();
}

static std::span<TermVariable* const> binder_vars(Term* t) {
    if (t->is_lambda()) return t->as_lambda()->variables();
    return t->as_quant()->variables();
}

unsigned HELIX_API Helix_get_quantifier_num_bound(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, 0);
    Term* t = get_term(c, a);
    if (!t || (!t->is_quantified() && !t->is_lambda())) return 0;
    return static_cast<unsigned>(binder_vars(t).size());
}

Helix_symbol HELIX_API Helix_get_quantifier_bound_name(Helix_context c, Helix_ast a, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t || (!t->is_quantified() && !t->is_lambda())) return nullptr;
        auto vs = binder_vars(t);
        if (i >= vs.size()) { to_ctx(c)->set_error(HELIX_IOB, "bound var index out of bounds"); return nullptr; }
        return of_sym(to_ctx(c)->mk_string_symbol(vs[i]->name()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_get_quantifier_bound_sort(Helix_context c, Helix_ast a, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t || (!t->is_quantified() && !t->is_lambda())) return nullptr;
        auto vs = binder_vars(t);
        if (i >= vs.size()) { to_ctx(c)->set_error(HELIX_IOB, "bound var index out of bounds"); return nullptr; }
        return of_sort_ref(to_ctx(c)->wrap_sort(vs[i]->sort()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_get_quantifier_body(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t || (!t->is_quantified() && !t->is_lambda())) return nullptr;
        return of_ast_ref(to_ctx(c)->wrap_term(t->is_lambda() ? t->as_lambda()->subterm()
                                                               : t->as_quant()->subformula()));
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_get_quantifier_num_patterns(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, 0);
    Term* t = get_term(c, a);
    if (!t || !t->is_quantified()) return 0;
    Term* body = t->as_quant()->subformula();
    unsigned cnt = 0;
    while (body && body->is_annotated()) {
        for (const auto& ann : body->as_annot()->annotations()) {
            if (ann.key == smtlib::PATTERN && std::holds_alternative<std::vector<Term*>>(ann.value)) {
                ++cnt;
            }
        }
        body = body->as_annot()->subterm();
    }
    return cnt;
}

Helix_pattern HELIX_API Helix_get_quantifier_pattern_ast(Helix_context c, Helix_ast a, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t || !t->is_quantified()) return nullptr;
        Term* body = t->as_quant()->subformula();
        unsigned idx = 0;
        while (body && body->is_annotated()) {
            for (const auto& ann : body->as_annot()->annotations()) {
                if (ann.key == smtlib::PATTERN && std::holds_alternative<std::vector<Term*>>(ann.value)) {
                    if (idx == i) {
                        return of_pat_ref(to_ctx(c)->wrap_pattern(std::get<std::vector<Term*>>(ann.value)));
                    }
                    ++idx;
                }
            }
            body = body->as_annot()->subterm();
        }
        to_ctx(c)->set_error(HELIX_IOB, "quantifier pattern index out of bounds");
        return nullptr;
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_get_index_value(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, 0);
    Term* t = get_term(c, a);
    if (!t) return 0;
    unsigned idx = 0;
    if (!to_ctx(c)->is_bound_var(t, idx)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a bound variable");
        return 0;
    }
    return idx;
}

Helix_ast HELIX_API Helix_update_term(Helix_context c, Helix_ast a,
                                      unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args > 0 && !args) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        if (t->is_constant() && !t->as_const()->is_string()) {
            if (num_args != 0) {
                ctx->set_error(HELIX_INVALID_ARG, "update_term arg count mismatch");
                return nullptr;
            }
            return a;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            if (num_args != app->num_params()) {
                ctx->set_error(HELIX_INVALID_ARG, "update_term arg count mismatch");
                return nullptr;
            }
            std::vector<Term*> ts;
            ts.reserve(num_args);
            for (unsigned i = 0; i < num_args; ++i) {
                Term* nt = get_term(c, args[i]);
                if (!nt) return nullptr;
                ts.push_back(nt);
            }
            FunctionSymbol* fn = app->function();
            std::string_view fname = fn->name();
            if (fname == smtlib::EQUALS || fname == smtlib::DISTINCT || fname == smtlib::ITE ||
                fname == smtlib::SELECT || fname == smtlib::STORE) {
                return of_ast_ref(ctx->wrap_term(th.term(fname, ts)));
            }
            for (unsigned i = 0; i < num_args; ++i) {
                if (!ts[i]->sort()->real_sort()->equals_sort(fn->param_sorts()[i]->real_sort())) {
                    ctx->set_error(HELIX_SORT_ERROR, "update_term argument sort mismatch");
                    return nullptr;
                }
            }
            return of_ast_ref(ctx->wrap_term(th.term(fn, ts)));
        }
        if (t->is_quantified()) {
            if (num_args != 1) {
                ctx->set_error(HELIX_INVALID_ARG, "quantifier update_term expects 1 body arg");
                return nullptr;
            }
            Term* nb = get_term(c, args[0]);
            if (!nb) return nullptr;
            if (!nb->sort()->is_bool_sort()) {
                ctx->set_error(HELIX_SORT_ERROR, "quantifier body must have sort Bool");
                return nullptr;
            }
            auto* q = t->as_quant();
            return of_ast_ref(ctx->wrap_term(th.quantified_formula(q->quantifier(), q->variables(), nb)));
        }
        if (t->is_lambda()) {
            if (num_args != 1) {
                ctx->set_error(HELIX_INVALID_ARG, "lambda update_term expects 1 body arg");
                return nullptr;
            }
            Term* nb = get_term(c, args[0]);
            if (!nb) return nullptr;
            return of_ast_ref(ctx->wrap_term(th.lambda(t->as_lambda()->variables(), nb)));
        }
        if (t->is_annotated()) {
            if (num_args != 1) {
                ctx->set_error(HELIX_INVALID_ARG, "annotated update_term expects 1 subterm arg");
                return nullptr;
            }
            Term* ns = get_term(c, args[0]);
            if (!ns) return nullptr;
            return of_ast_ref(ctx->wrap_term(th.annotated_term(t->as_annot()->annotations(), ns)));
        }
        ctx->set_error(HELIX_INVALID_ARG, "AST kind does not support update_term");
        return nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_datatype_update_field(Helix_context c,
                                                Helix_func_decl field_access,
                                                Helix_ast t,
                                                Helix_ast value) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        FunctionSymbol* sel = get_fun(c, field_access);
        Term* dt = get_term(c, t);
        Term* val = get_term(c, value);
        if (!sel || !dt || !val) return nullptr;
        if (!sel->is_selector() || sel->num_params() != 1) {
            ctx->set_error(HELIX_INVALID_ARG, "datatype_update_field requires a selector func_decl");
            return nullptr;
        }
        Sort* rs = dt->sort()->real_sort();
        if (!rs->is_datatype_sort() || !rs->equals_sort(sel->param_sorts()[0]->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "term sort does not match selector domain sort");
            return nullptr;
        }
        if (!val->sort()->real_sort()->equals_sort(sel->return_sort()->real_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "value sort does not match selector return sort");
            return nullptr;
        }
        SortSymbol* dsym = rs->symbol();
        const DataTypeConstructor* owner = nullptr;
        size_t field_idx = 0;
        for (const auto& dc : dsym->dt_constructors()) {
            for (size_t k = 0; k < dc.selectors.size(); ++k) {
                if (dc.selectors[k] == sel->name()) {
                    owner = &dc;
                    field_idx = k;
                    break;
                }
            }
            if (owner) break;
        }
        if (!owner) {
            ctx->set_error(HELIX_INVALID_ARG, "selector does not belong to datatype sort");
            return nullptr;
        }
        std::vector<Sort*> sel_sorts;
        sel_sorts.reserve(owner->selector_sorts.size());
        for (Sort* ss : owner->selector_sorts) sel_sorts.push_back(ss->map_sort(rs->args())->real_sort());
        FunctionSymbol* ctor_fn = th.get_function_with_result(owner->name, {}, rs, sel_sorts);
        // Fold directly when `dt` is already an application of a constructor.
        if (dt->is_application() && dt->as_app()->function()->is_constructor()) {
            auto* app = dt->as_app();
            if (app->function()->name() != owner->name) {
                return of_ast_ref(ctx->wrap_term(dt));
            }
            std::vector<Term*> args(app->parameters().begin(), app->parameters().end());
            args[field_idx] = val;
            return of_ast_ref(ctx->wrap_term(th.term(ctor_fn, args)));
        }
        // Symbolic update: (ite ((_ is C) dt) (C (s0 dt) ... value ... (sn dt)) dt)
        std::vector<Term*> args;
        args.reserve(owner->selectors.size());
        for (size_t k = 0; k < owner->selectors.size(); ++k) {
            if (k == field_idx) {
                args.push_back(val);
            } else {
                Sort* p1[1] = {rs};
                FunctionSymbol* sf = th.get_function_with_result(owner->selectors[k], {}, sel_sorts[k], p1);
                args.push_back(th.term(sf, dt));
            }
        }
        Term* rebuilt = th.term(ctor_fn, args);
        std::string_view idx[1] = {owner->name};
        Sort* p1[1] = {rs};
        FunctionSymbol* tester = th.get_function_with_result(smtlib::IS, idx, th.bool_sort(), p1);
        Term* cond = th.term(tester, dt);
        return of_ast_ref(ctx->wrap_term(th.mk_ite(cond, rebuilt, dt)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_substitute(Helix_context c, Helix_ast a,
                                     unsigned num_exprs,
                                     Helix_ast const from[],
                                     Helix_ast const to[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* root = get_term(c, a);
        if (!root) return nullptr;
        if (num_exprs == 0) return a;
        if (!from || !to) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null from/to"); return nullptr; }
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> smap;
        for (unsigned i = 0; i < num_exprs; ++i) {
            Term* ft = get_term(c, from[i]);
            Term* tt = get_term(c, to[i]);
            if (!ft || !tt) return nullptr;
            if (!ft->sort()->real_sort()->equals_sort(tt->sort()->real_sort())) {
                to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort mismatch in substitute");
                return nullptr;
            }
            smap[ft] = tt;
        }
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        return of_ast_ref(to_ctx(c)->wrap_term(subst_term_map(to_ctx(c)->theory(), root, smap, memo)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_substitute_vars(Helix_context c, Helix_ast a,
                                          unsigned num_exprs,
                                          Helix_ast const to[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* root = get_term(c, a);
        if (!root) return nullptr;
        if (num_exprs == 0) return a;
        if (!to) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null to"); return nullptr; }
        auto* ctx = to_ctx(c);
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> smap;
        for (unsigned i = 0; i < num_exprs; ++i) {
            Term* tt = get_term(c, to[i]);
            if (!tt) return nullptr;
            smap[ctx->mk_bound_var(i, tt->sort())] = tt;
        }
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        return of_ast_ref(ctx->wrap_term(subst_term_map(ctx->theory(), root, smap, memo)));
    HELIX_API_CATCH(c, nullptr)
}

static Term* subst_funs_rec(context* ctx, Term* root,
                            const std::unordered_map<FunctionSymbol*, Term*>& rep,
                            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo) {
    if (!root) return nullptr;
    if (auto it = memo.find(root); it != memo.end()) return it->second;
    Theory& th = ctx->theory();
    Term* res = root;
    switch (root->kind()) {
        case TermKind::Constant:
        case TermKind::Variable:
            break;
        case TermKind::Application: {
            auto* app = root->as_app();
            std::vector<Term*> args;
            args.reserve(app->num_params());
            bool ch = false;
            for (Term* p : app->parameters()) {
                Term* np = subst_funs_rec(ctx, p, rep, memo);
                if (np != p) ch = true;
                args.push_back(np);
            }
            if (auto rit = rep.find(app->function()); rit != rep.end()) {
                Term* body = rit->second;
                if (args.empty()) {
                    res = body;
                } else {
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> vmap;
                    for (size_t i = 0; i < args.size(); ++i) {
                        vmap[ctx->mk_bound_var(static_cast<unsigned>(i), args[i]->sort())] = args[i];
                    }
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> vmemo;
                    res = subst_term_map(th, body, vmap, vmemo);
                }
            } else if (ch) {
                res = th.term(app->function(), args);
            }
            break;
        }
        case TermKind::Let: {
            auto* lt = root->as_let();
            bool ch = false;
            std::vector<Term*> nvals;
            nvals.reserve(lt->values().size());
            for (Term* v : lt->values()) {
                Term* nv = subst_funs_rec(ctx, v, rep, memo);
                if (nv != v) ch = true;
                nvals.push_back(nv);
            }
            Term* nsub = subst_funs_rec(ctx, lt->subterm(), rep, memo);
            if (nsub != lt->subterm()) ch = true;
            if (ch) res = th.let(lt->variables(), nvals, nsub);
            break;
        }
        case TermKind::Quantified: {
            auto* q = root->as_quant();
            Term* nsub = subst_funs_rec(ctx, q->subformula(), rep, memo);
            if (nsub != q->subformula()) res = th.quantified_formula(q->quantifier(), q->variables(), nsub);
            break;
        }
        case TermKind::Annotated: {
            auto* at = root->as_annot();
            bool ch = false;
            std::vector<Annotation> nanns;
            nanns.reserve(at->annotations().size());
            for (const auto& ann : at->annotations()) {
                Annotation na = ann;
                if (std::holds_alternative<std::vector<Term*>>(ann.value)) {
                    const auto& pts = std::get<std::vector<Term*>>(ann.value);
                    std::vector<Term*> npts;
                    npts.reserve(pts.size());
                    bool pch = false;
                    for (Term* pt : pts) {
                        Term* npt = subst_funs_rec(ctx, pt, rep, memo);
                        if (npt != pt) pch = true;
                        npts.push_back(npt);
                    }
                    if (pch) ch = true;
                    na.value = std::move(npts);
                } else if (std::holds_alternative<Term*>(ann.value)) {
                    Term* old_t = std::get<Term*>(ann.value);
                    Term* new_t = subst_funs_rec(ctx, old_t, rep, memo);
                    if (new_t != old_t) ch = true;
                    na.value = new_t;
                }
                nanns.push_back(std::move(na));
            }
            Term* nsub = subst_funs_rec(ctx, at->subterm(), rep, memo);
            if (nsub != at->subterm()) ch = true;
            if (ch) res = th.annotated_term(nanns, nsub);
            break;
        }
        case TermKind::Lambda: {
            auto* lm = root->as_lambda();
            Term* nsub = subst_funs_rec(ctx, lm->subterm(), rep, memo);
            if (nsub != lm->subterm()) res = th.lambda(lm->variables(), nsub);
            break;
        }
        case TermKind::Match: {
            auto* mt = root->as_match();
            bool ch = false;
            Term* ndata = subst_funs_rec(ctx, mt->data_term(), rep, memo);
            if (ndata != mt->data_term()) ch = true;
            std::vector<MatchTerm::Case> ncases;
            ncases.reserve(mt->cases().size());
            for (const auto& mc : mt->cases()) {
                Term* nbody = subst_funs_rec(ctx, mc.body, rep, memo);
                if (nbody != mc.body) ch = true;
                ncases.push_back(MatchTerm::Case{mc.constructor, mc.vars, nbody});
            }
            if (ch) res = th.match(ndata, ncases);
            break;
        }
    }
    memo[root] = res;
    return res;
}

Helix_ast HELIX_API Helix_substitute_funs(Helix_context c, Helix_ast a,
                                          unsigned num_funs,
                                          Helix_func_decl const from[],
                                          Helix_ast const to[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* root = get_term(c, a);
        if (!root) return nullptr;
        if (num_funs == 0) return a;
        if (!from || !to) { ctx->set_error(HELIX_INVALID_ARG, "null from/to"); return nullptr; }
        std::unordered_map<FunctionSymbol*, Term*> rep;
        for (unsigned i = 0; i < num_funs; ++i) {
            FunctionSymbol* f = get_fun(c, from[i]);
            Term* tt = get_term(c, to[i]);
            if (!f || !tt) return nullptr;
            if (!f->return_sort()->real_sort()->equals_sort(tt->sort()->real_sort())) {
                ctx->set_error(HELIX_SORT_ERROR, "substitute_funs body sort mismatch");
                return nullptr;
            }
            rep[f] = tt;
        }
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        return of_ast_ref(ctx->wrap_term(subst_funs_rec(ctx, root, rep, memo)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_simplify(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        auto* ctx = to_ctx(c);
        Term* simplified = ctx->primary_solver().simplify(t);
        bv::BvRewriter bv_rw(ctx->theory());
        simplified = bv_rw.rewrite(simplified);
        return of_ast_ref(ctx->wrap_term(simplified));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_simplify_ex(Helix_context c, Helix_ast a, Helix_params p) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!p) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null params"); return nullptr; }
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        auto* ctx = to_ctx(c);
        Term* simplified = ctx->primary_solver().simplify(t);
        bool run_bv_rw = true;
        for (const auto& [k, v] : to_params(p)->entries) {
            if ((k == "bv_rewriting" || k == "bv_rewrite" || k == "flat") &&
                std::holds_alternative<bool>(v) && !std::get<bool>(v)) {
                run_bv_rw = false;
            }
        }
        if (run_bv_rw) {
            bv::BvRewriter bv_rw(ctx->theory());
            simplified = bv_rw.rewrite(simplified);
        }
        return of_ast_ref(ctx->wrap_term(simplified));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast_vector HELIX_API Helix_ast_vector_translate(Helix_context source,
                                                      Helix_ast_vector v,
                                                      Helix_context target) {
    HELIX_RESET_ERR_RET(target, nullptr);
    if (!source || !v) {
        to_ctx(target)->set_error(HELIX_INVALID_ARG, "null source context or ast_vector");
        return nullptr;
    }
    HELIX_API_TRY
        auto* src_ctx = to_ctx(source);
        auto* dst_ctx = to_ctx(target);
        auto* src_v = to_ast_vec(v);
        translator tr(src_ctx->theory(), dst_ctx->theory());
        if (source != target && src_ctx->has_rec_defs()) {
            src_ctx->copy_rec_defs_to(*dst_ctx, tr);
        }
        auto* dst_v = new ast_vector_ref(*dst_ctx);
        dst_v->items.reserve(src_v->items.size());
        for (ast_ref* ar : src_v->items) {
            if (!ar) { dst_v->items.push_back(nullptr); continue; }
            ast_ref* out = nullptr;
            if (source == target) {
                out = ar;
            } else if (ar->kind == ast_kind_tag::Term) {
                out = dst_ctx->wrap_term(tr.translate_term(ar->term));
            } else if (ar->kind == ast_kind_tag::Sort) {
                out = dst_ctx->wrap_sort(tr.translate_sort(ar->sort));
            } else if (ar->kind == ast_kind_tag::FuncDecl) {
                out = dst_ctx->wrap_fun(tr.translate_fun(ar->fun));
            } else {
                std::vector<Term*> pts;
                pts.reserve(ar->pattern_terms.size());
                for (Term* pt : ar->pattern_terms) pts.push_back(tr.translate_term(pt));
                out = dst_ctx->wrap_pattern(std::move(pts));
            }
            if (out && dst_ctx->user_ref_count()) out->inc_ref();
            dst_v->items.push_back(out);
        }
        return of_ast_vec(dst_v);
    HELIX_API_CATCH(target, nullptr)
}

Helix_ast HELIX_API Helix_translate(Helix_context source, Helix_ast a, Helix_context target) {
    HELIX_RESET_ERR_RET(target, nullptr);
    if (!source || !a) {
        to_ctx(target)->set_error(HELIX_INVALID_ARG, "null source context or ast");
        return nullptr;
    }
    if (source == target) return a;
    HELIX_API_TRY
        auto* src_ctx = to_ctx(source);
        auto* dst_ctx = to_ctx(target);
        translator tr(src_ctx->theory(), dst_ctx->theory());
        if (src_ctx->has_rec_defs()) {
            src_ctx->copy_rec_defs_to(*dst_ctx, tr);
        }
        ast_ref* ar = to_ast_ref(a);
        if (ar->kind == ast_kind_tag::Term) return of_ast_ref(dst_ctx->wrap_term(tr.translate_term(ar->term)));
        if (ar->kind == ast_kind_tag::Sort) return of_ast_ref(dst_ctx->wrap_sort(tr.translate_sort(ar->sort)));
        if (ar->kind == ast_kind_tag::FuncDecl) return of_ast_ref(dst_ctx->wrap_fun(tr.translate_fun(ar->fun)));
        std::vector<Term*> pts;
        for (Term* pt : ar->pattern_terms) pts.push_back(tr.translate_term(pt));
        return of_ast_ref(dst_ctx->wrap_pattern(std::move(pts)));
    HELIX_API_CATCH(target, nullptr)
}

Helix_string HELIX_API Helix_ast_to_string(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, "");
    if (!a) return "";
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        ast_ref* r = to_ast_ref(a);
        if (r->kind == ast_kind_tag::Sort && r->sort) return ctx->mk_external_string(r->sort->to_string());
        if (r->kind == ast_kind_tag::FuncDecl && r->fun) return ctx->mk_external_string(r->fun->to_string());
        if (r->kind == ast_kind_tag::Pattern) {
            std::ostringstream os;
            os << "(:pattern";
            for (Term* pt : r->pattern_terms) os << " " << ctx->format_term(pt);
            os << ")";
            return ctx->mk_external_string(os.str());
        }
        return ctx->mk_external_string(ctx->format_term(r->term));
    HELIX_API_CATCH(c, "")
}

// =========================================================================
// AST Vectors & AST Maps
// =========================================================================

Helix_ast_vector HELIX_API Helix_mk_ast_vector(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_vec(new ast_vector_ref(*to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_ast_vector_inc_ref(Helix_context, Helix_ast_vector v) {
    if (v) to_ast_vec(v)->inc_ref();
}

void HELIX_API Helix_ast_vector_dec_ref(Helix_context, Helix_ast_vector v) {
    if (v) to_ast_vec(v)->dec_ref();
}

unsigned HELIX_API Helix_ast_vector_size(Helix_context c, Helix_ast_vector v) {
    HELIX_RESET_ERR_RET(c, 0);
    if (!v) return 0;
    return static_cast<unsigned>(to_ast_vec(v)->items.size());
}

Helix_ast HELIX_API Helix_ast_vector_get(Helix_context c, Helix_ast_vector v, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!v || i >= to_ast_vec(v)->items.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "ast_vector index out of bounds");
        return nullptr;
    }
    return of_ast_ref(to_ast_vec(v)->items[i]);
}

void HELIX_API Helix_ast_vector_set(Helix_context c, Helix_ast_vector v, unsigned i, Helix_ast a) {
    HELIX_RESET_ERR(c);
    if (!v || i >= to_ast_vec(v)->items.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "ast_vector index out of bounds");
        return;
    }
    auto* vec = to_ast_vec(v);
    ast_ref* nv = to_ast_ref(a);
    ast_ref* ov = vec->items[i];
    if (to_ctx(c)->user_ref_count()) {
        if (nv) nv->inc_ref();
        if (ov) ov->dec_ref();
    }
    vec->items[i] = nv;
}

void HELIX_API Helix_ast_vector_resize(Helix_context c, Helix_ast_vector v, unsigned n) {
    HELIX_RESET_ERR(c);
    if (!v) return;
    HELIX_API_TRY
        auto* vec = to_ast_vec(v);
        if (n < vec->items.size() && to_ctx(c)->user_ref_count()) {
            for (size_t i = n; i < vec->items.size(); ++i) {
                if (vec->items[i]) vec->items[i]->dec_ref();
            }
        }
        vec->items.resize(n, nullptr);
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_ast_vector_push(Helix_context c, Helix_ast_vector v, Helix_ast a) {
    HELIX_RESET_ERR(c);
    if (!v) return;
    HELIX_API_TRY
        ast_ref* ar = to_ast_ref(a);
        if (ar && to_ctx(c)->user_ref_count()) ar->inc_ref();
        to_ast_vec(v)->items.push_back(ar);
    HELIX_API_CATCH_VOID(c)
}

Helix_string HELIX_API Helix_ast_vector_to_string(Helix_context c, Helix_ast_vector v) {
    HELIX_RESET_ERR_RET(c, "");
    if (!v) return "";
    HELIX_API_TRY
        std::ostringstream os;
        os << "(ast-vector";
        for (ast_ref* ar : to_ast_vec(v)->items) {
            os << "\n  " << (ar ? Helix_ast_to_string(c, of_ast_ref(ar)) : "null");
        }
        os << ")";
        return to_ctx(c)->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

Helix_ast_map HELIX_API Helix_mk_ast_map(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_map(new ast_map_ref(*to_ctx(c)));
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_ast_map_inc_ref(Helix_context, Helix_ast_map m) {
    if (m) to_ast_map(m)->inc_ref();
}

void HELIX_API Helix_ast_map_dec_ref(Helix_context, Helix_ast_map m) {
    if (m) to_ast_map(m)->dec_ref();
}

bool HELIX_API Helix_ast_map_contains(Helix_context c, Helix_ast_map m, Helix_ast k) {
    HELIX_RESET_ERR_RET(c, false);
    if (!m || !k) return false;
    return to_ast_map(m)->map.count(to_ast_ref(k)) != 0;
}

Helix_ast HELIX_API Helix_ast_map_find(Helix_context c, Helix_ast_map m, Helix_ast k) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m || !k) return nullptr;
    auto it = to_ast_map(m)->map.find(to_ast_ref(k));
    if (it == to_ast_map(m)->map.end()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "key not found in ast_map");
        return nullptr;
    }
    return of_ast_ref(it->second);
}

void HELIX_API Helix_ast_map_insert(Helix_context c, Helix_ast_map m, Helix_ast k, Helix_ast v) {
    HELIX_RESET_ERR(c);
    if (!m || !k) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null ast_map or key"); return; }
    HELIX_API_TRY
        auto* mp = to_ast_map(m);
        ast_ref* kr = to_ast_ref(k);
        ast_ref* vr = to_ast_ref(v);
        auto it = mp->map.find(kr);
        if (it == mp->map.end()) {
            if (to_ctx(c)->user_ref_count()) {
                kr->inc_ref();
                if (vr) vr->inc_ref();
            }
            mp->map.emplace(kr, vr);
            mp->order.push_back(kr);
        } else {
            ast_ref* ov = it->second;
            if (to_ctx(c)->user_ref_count()) {
                if (vr) vr->inc_ref();
                if (ov) ov->dec_ref();
            }
            it->second = vr;
        }
    HELIX_API_CATCH_VOID(c)
}

void HELIX_API Helix_ast_map_erase(Helix_context c, Helix_ast_map m, Helix_ast k) {
    HELIX_RESET_ERR(c);
    if (!m || !k) return;
    auto* mp = to_ast_map(m);
    ast_ref* kr = to_ast_ref(k);
    auto it = mp->map.find(kr);
    if (it == mp->map.end()) return;
    ast_ref* ov = it->second;
    mp->map.erase(it);
    mp->order.erase(std::remove(mp->order.begin(), mp->order.end(), kr), mp->order.end());
    if (to_ctx(c)->user_ref_count()) {
        kr->dec_ref();
        if (ov) ov->dec_ref();
    }
}

void HELIX_API Helix_ast_map_reset(Helix_context c, Helix_ast_map m) {
    HELIX_RESET_ERR(c);
    if (!m) return;
    auto* mp = to_ast_map(m);
    if (to_ctx(c)->user_ref_count()) {
        for (auto& [k, v] : mp->map) {
            if (k) k->dec_ref();
            if (v) v->dec_ref();
        }
    }
    mp->map.clear();
    mp->order.clear();
}

unsigned HELIX_API Helix_ast_map_size(Helix_context c, Helix_ast_map m) {
    HELIX_RESET_ERR_RET(c, 0);
    return m ? static_cast<unsigned>(to_ast_map(m)->map.size()) : 0;
}

Helix_ast_vector HELIX_API Helix_ast_map_keys(Helix_context c, Helix_ast_map m) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!m) return nullptr;
    HELIX_API_TRY
        auto* vec = new ast_vector_ref(*to_ctx(c));
        for (ast_ref* k : to_ast_map(m)->order) {
            if (k && to_ctx(c)->user_ref_count()) k->inc_ref();
            vec->items.push_back(k);
        }
        return of_ast_vec(vec);
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_ast_map_to_string(Helix_context c, Helix_ast_map m) {
    HELIX_RESET_ERR_RET(c, "");
    if (!m) return "";
    HELIX_API_TRY
        auto* mp = to_ast_map(m);
        std::ostringstream os;
        os << "(ast-map";
        for (ast_ref* k : mp->order) {
            ast_ref* v = mp->map.at(k);
            std::string ks = Helix_ast_to_string(c, of_ast_ref(k));
            std::string vs = v ? Helix_ast_to_string(c, of_ast_ref(v)) : "null";
            os << "\n  (" << ks << " -> " << vs << ")";
        }
        os << ")";
        return to_ctx(c)->mk_external_string(os.str());
    HELIX_API_CATCH(c, "")
}

} // extern "C"
