#include "api/api_context.hpp"
#include "logic/term_utils.hpp"
#include "theory/bv/bv_rewriter.hpp"
#include "theory/fp/fp_value.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <array>
#include <cctype>
#include <cerrno>
#include <climits>
#include <cstdlib>
#include <cstring>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

Helix_ast mk_unary_term(Helix_context c, const char* op, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Term* args[1] = {t};
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast mk_binary_term(Helix_context c, const char* op, Helix_ast a, Helix_ast b) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* ta = get_term(c, a);
        Term* tb = get_term(c, b);
        if (!ta || !tb) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Term* args[2] = {ta, tb};
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast mk_nary_term(Helix_context c, const char* op, unsigned n, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (n > 0 && !args) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array");
        return nullptr;
    }
    HELIX_API_TRY
        std::vector<Term*> ts;
        ts.reserve(n);
        for (unsigned i = 0; i < n; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            ts.push_back(t);
        }
        Theory& th = to_ctx(c)->theory();
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, ts)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast mk_indexed_unary_bv(Helix_context c, const char* op, unsigned idx0, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        Theory& th = to_ctx(c)->theory();
        std::string s0 = std::to_string(idx0);
        std::string_view idxs[1] = {s0};
        Term* args[1] = {t};
        Sort* ps[1] = {t->sort()};
        FunctionSymbol* fs = th.get_function_with_result(op, idxs, nullptr, ps);
        if (!fs) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, std::string("invalid operands for ") + op);
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(fs, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_decl_kind classify_decl(FunctionSymbol* f) {
    if (!f) return HELIX_OP_INTERNAL;
    if ((f->flags() & FunctionSymbol::NUMERALDECL) != 0) {
        if (f->return_sort()->is_fp_sort()) return HELIX_OP_FPA_NUM;
        if (f->return_sort()->is_finite_field_sort()) return HELIX_OP_FF_NUM;
        return f->return_sort()->is_bitvec_sort() ? HELIX_OP_BNUM : HELIX_OP_ANUM;
    }
    if (f->is_constructor()) return HELIX_OP_DT_CONSTRUCTOR;
    if (f->is_tester()) return HELIX_OP_DT_RECOGNISER;
    if (f->is_selector()) return HELIX_OP_DT_ACCESSOR;
    if (f->is_uninterpreted()) return HELIX_OP_UNINTERPRETED;
    std::string_view n = f->name();
    if (n == smtlib::TRUE_SYM) return HELIX_OP_TRUE;
    if (n == smtlib::FALSE_SYM) return HELIX_OP_FALSE;
    if (n == smtlib::EQUALS) return HELIX_OP_EQ;
    if (n == smtlib::DISTINCT) return HELIX_OP_DISTINCT;
    if (n == smtlib::ITE) return HELIX_OP_ITE;
    if (n == smtlib::AND) return HELIX_OP_AND;
    if (n == smtlib::OR) return HELIX_OP_OR;
    if (n == smtlib::XOR) return HELIX_OP_XOR;
    if (n == smtlib::NOT) return HELIX_OP_NOT;
    if (n == smtlib::IMPLIES) return HELIX_OP_IMPLIES;
    if (n == smtlib::LEQ) return HELIX_OP_LE;
    if (n == smtlib::GEQ) return HELIX_OP_GE;
    if (n == smtlib::LT) return HELIX_OP_LT;
    if (n == smtlib::GT) return HELIX_OP_GT;
    if (n == smtlib::PLUS) return HELIX_OP_ADD;
    if (n == smtlib::MINUS) return f->num_params() == 1 ? HELIX_OP_UMINUS : HELIX_OP_SUB;
    if (n == smtlib::MUL) return HELIX_OP_MUL;
    if (n == smtlib::DIVIDE) return HELIX_OP_DIV;
    if (n == smtlib::DIV) return HELIX_OP_IDIV;
    if (n == smtlib::MOD) return HELIX_OP_MOD;
    if (n == smtlib::ABS) return HELIX_OP_ABS;
    if (n == smtlib::DIVISIBLE) return HELIX_OP_DIVISIBLE;
    if (n == smtlib::TO_REAL) return HELIX_OP_TO_REAL;
    if (n == smtlib::TO_INT) return HELIX_OP_TO_INT;
    if (n == smtlib::IS_INT) return HELIX_OP_IS_INT;
    if (n == smtlib::STORE) return HELIX_OP_STORE;
    if (n == smtlib::SELECT) return HELIX_OP_SELECT;
    if (n == smtlib::CONST_SYM) return HELIX_OP_CONST_ARRAY;
    if (n == smtlib::DIFF) return HELIX_OP_ARRAY_EXT;
    if (n == smtlib::BVNEG) return HELIX_OP_BNEG;
    if (n == smtlib::BVADD) return HELIX_OP_BADD;
    if (n == smtlib::BVSUB) return HELIX_OP_BSUB;
    if (n == smtlib::BVMUL) return HELIX_OP_BMUL;
    if (n == smtlib::BVSDIV) return HELIX_OP_BSDIV;
    if (n == smtlib::BVUDIV) return HELIX_OP_BUDIV;
    if (n == smtlib::BVSREM) return HELIX_OP_BSREM;
    if (n == smtlib::BVUREM) return HELIX_OP_BUREM;
    if (n == smtlib::BVSMOD) return HELIX_OP_BSMOD;
    if (n == smtlib::BVULE) return HELIX_OP_ULEQ;
    if (n == smtlib::BVSLE) return HELIX_OP_SLEQ;
    if (n == smtlib::BVUGE) return HELIX_OP_UGEQ;
    if (n == smtlib::BVSGE) return HELIX_OP_SGEQ;
    if (n == smtlib::BVULT) return HELIX_OP_ULT;
    if (n == smtlib::BVSLT) return HELIX_OP_SLT;
    if (n == smtlib::BVUGT) return HELIX_OP_UGT;
    if (n == smtlib::BVSGT) return HELIX_OP_SGT;
    if (n == smtlib::BVAND) return HELIX_OP_BAND;
    if (n == smtlib::BVOR) return HELIX_OP_BOR;
    if (n == smtlib::BVNOT) return HELIX_OP_BNOT;
    if (n == smtlib::BVXOR) return HELIX_OP_BXOR;
    if (n == smtlib::BVNAND) return HELIX_OP_BNAND;
    if (n == smtlib::BVNOR) return HELIX_OP_BNOR;
    if (n == smtlib::BVXNOR) return HELIX_OP_BXNOR;
    if (n == smtlib::CONCAT) return HELIX_OP_CONCAT;
    if (n == smtlib::SIGN_EXTEND) return HELIX_OP_SIGN_EXT;
    if (n == smtlib::ZERO_EXTEND) return HELIX_OP_ZERO_EXT;
    if (n == smtlib::EXTRACT) return HELIX_OP_EXTRACT;
    if (n == smtlib::REPEAT) return HELIX_OP_REPEAT;
    if (n == smtlib::BVSHL) return HELIX_OP_BSHL;
    if (n == smtlib::BVLSHR) return HELIX_OP_BLSHR;
    if (n == smtlib::BVASHR) return HELIX_OP_BASHR;
    if (n == smtlib::ROTATE_LEFT) return HELIX_OP_ROTATE_LEFT;
    if (n == smtlib::ROTATE_RIGHT) return HELIX_OP_ROTATE_RIGHT;
    if (n == smtlib::BVCOMP) return HELIX_OP_BCOMP;
    if (n == smtlib::UBV_TO_INT || n == smtlib::BV2NAT) return HELIX_OP_BV2INT;
    if (n == smtlib::SBV_TO_INT) return HELIX_OP_SBV2INT;
    if (n == smtlib::INT_TO_BV || n == smtlib::NAT2BV) return HELIX_OP_INT2BV;
    if (n == smtlib::BVNEGO) return HELIX_OP_BNEGO;
    if (n == smtlib::BVUADDO) return HELIX_OP_BUADDO;
    if (n == smtlib::BVSADDO) return HELIX_OP_BSADDO;
    if (n == smtlib::BVUSUBO) return HELIX_OP_BUSUBO;
    if (n == smtlib::BVSSUBO) return HELIX_OP_BSSUBO;
    if (n == smtlib::BVUMULO) return HELIX_OP_BUMULO;
    if (n == smtlib::BVSMULO) return HELIX_OP_BSMULO;
    if (n == smtlib::BVSDIVO) return HELIX_OP_BSDIVO;
    // Floating-point
    if (n == smtlib::RNE || n == smtlib::ROUND_NEAREST_TIES_TO_EVEN) return HELIX_OP_FPA_RM_NEAREST_TIES_TO_EVEN;
    if (n == smtlib::RNA || n == smtlib::ROUND_NEAREST_TIES_TO_AWAY) return HELIX_OP_FPA_RM_NEAREST_TIES_TO_AWAY;
    if (n == smtlib::RTP || n == smtlib::ROUND_TOWARD_POSITIVE) return HELIX_OP_FPA_RM_TOWARD_POSITIVE;
    if (n == smtlib::RTN || n == smtlib::ROUND_TOWARD_NEGATIVE) return HELIX_OP_FPA_RM_TOWARD_NEGATIVE;
    if (n == smtlib::RTZ || n == smtlib::ROUND_TOWARD_ZERO) return HELIX_OP_FPA_RM_TOWARD_ZERO;
    if (n == smtlib::FP_POS_INF) return HELIX_OP_FPA_PLUS_INF;
    if (n == smtlib::FP_NEG_INF) return HELIX_OP_FPA_MINUS_INF;
    if (n == smtlib::FP_LIT_NAN) return HELIX_OP_FPA_NAN;
    if (n == smtlib::FP_POS_ZERO) return HELIX_OP_FPA_PLUS_ZERO;
    if (n == smtlib::FP_NEG_ZERO) return HELIX_OP_FPA_MINUS_ZERO;
    if (n == smtlib::FP_ADD) return HELIX_OP_FPA_ADD;
    if (n == smtlib::FP_SUB) return HELIX_OP_FPA_SUB;
    if (n == smtlib::FP_NEG) return HELIX_OP_FPA_NEG;
    if (n == smtlib::FP_MUL) return HELIX_OP_FPA_MUL;
    if (n == smtlib::FP_DIV) return HELIX_OP_FPA_DIV;
    if (n == smtlib::FP_REM) return HELIX_OP_FPA_REM;
    if (n == smtlib::FP_ABS) return HELIX_OP_FPA_ABS;
    if (n == smtlib::FP_MIN) return HELIX_OP_FPA_MIN;
    if (n == smtlib::FP_MAX) return HELIX_OP_FPA_MAX;
    if (n == smtlib::FP_FMA) return HELIX_OP_FPA_FMA;
    if (n == smtlib::FP_SQRT) return HELIX_OP_FPA_SQRT;
    if (n == smtlib::FP_RTI) return HELIX_OP_FPA_ROUND_TO_INTEGRAL;
    if (n == smtlib::FP_EQ) return HELIX_OP_FPA_EQ;
    if (n == smtlib::FP_LT) return HELIX_OP_FPA_LT;
    if (n == smtlib::FP_GT) return HELIX_OP_FPA_GT;
    if (n == smtlib::FP_LEQ) return HELIX_OP_FPA_LE;
    if (n == smtlib::FP_GEQ) return HELIX_OP_FPA_GE;
    if (n == smtlib::FP_IS_NAN) return HELIX_OP_FPA_IS_NAN;
    if (n == smtlib::FP_IS_INFINITE) return HELIX_OP_FPA_IS_INF;
    if (n == smtlib::FP_IS_ZERO) return HELIX_OP_FPA_IS_ZERO;
    if (n == smtlib::FP_IS_NORMAL) return HELIX_OP_FPA_IS_NORMAL;
    if (n == smtlib::FP_IS_SUBNORMAL) return HELIX_OP_FPA_IS_SUBNORMAL;
    if (n == smtlib::FP_IS_NEGATIVE) return HELIX_OP_FPA_IS_NEGATIVE;
    if (n == smtlib::FP_IS_POSITIVE) return HELIX_OP_FPA_IS_POSITIVE;
    if (n == smtlib::FP) return HELIX_OP_FPA_FP;
    if (n == smtlib::TO_FP) return HELIX_OP_FPA_TO_FP;
    if (n == smtlib::TO_FP_UNSIGNED) return HELIX_OP_FPA_TO_FP_UNSIGNED;
    if (n == smtlib::FP_TO_UBV) return HELIX_OP_FPA_TO_UBV;
    if (n == smtlib::FP_TO_SBV) return HELIX_OP_FPA_TO_SBV;
    if (n == smtlib::FP_TO_REAL) return HELIX_OP_FPA_TO_REAL;
    // Finite fields
    if (n == smtlib::FF_ADD) return HELIX_OP_FF_ADD;
    if (n == smtlib::FF_SUB) return HELIX_OP_FF_SUB;
    if (n == smtlib::FF_NEG) return HELIX_OP_FF_NEG;
    if (n == smtlib::FF_MUL) return HELIX_OP_FF_MUL;
    if (n == smtlib::FF_BITSUM) return HELIX_OP_FF_BITSUM;
    return HELIX_OP_INTERNAL;
}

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

bool extract_u64(Helix_context c, Helix_ast a, uint64_t& out) {
    Term* t = get_term(c, a);
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (!t->is_constant()) return false;
    const auto* ct = t->as_const();
    if (ct->is_string() || (!(ct->is_bitvec() || ct->is_finite_field()) && !ct->rational().is_integral())) return false;
    BigInt bi = ct->as_bigint();
    if (bi.signum() < 0 || !bi.fits_u64()) return false;
    out = bi.to_u64();
    return true;
}

bool extract_i64(Helix_context c, Helix_ast a, int64_t& out) {
    Term* t = get_term(c, a);
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (!t->is_constant()) return false;
    const auto* ct = t->as_const();
    if (ct->is_string() || (!(ct->is_bitvec() || ct->is_finite_field()) && !ct->rational().is_integral())) return false;
    BigInt bi = ct->as_bigint();
    if (!bi.fits_i64()) return false;
    out = bi.to_i64();
    return true;
}

} // namespace

extern "C" {

// =========================================================================
// Sorts & Algebraic Datatypes
// =========================================================================

Helix_sort HELIX_API Helix_mk_uninterpreted_sort(Helix_context c, Helix_symbol s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null symbol"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::string nm = ctx->symbol_name_str(to_sym(s));
        if (!th.lookup_sort_symbol(nm)) th.declare_sort(nm, 0);
        return of_sort_ref(ctx->wrap_sort(th.get_sort(nm)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_bool_sort(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().bool_sort()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_int_sort(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().int_sort()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_real_sort(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().real_sort()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_bv_sort(Helix_context c, unsigned sz) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (sz == 0) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "bit-vector width must be > 0"); return nullptr; }
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().get_bitvec_sort(sz)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_array_sort(Helix_context c, Helix_sort domain, Helix_sort range) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* ds = get_sort(c, domain);
        Sort* rs = get_sort(c, range);
        if (!ds || !rs) return nullptr;
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().get_array_sort(ds, rs)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_sort_var(Helix_context c, Helix_symbol name, unsigned pos) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!name) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null symbol"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return of_sort_ref(ctx->wrap_sort(ctx->theory().create_sort_variable(ctx->symbol_name_str(to_sym(name)), pos)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_tuple_sort(Helix_context c,
                                         Helix_symbol mk_tuple_name,
                                         unsigned num_fields,
                                         Helix_symbol const field_names[],
                                         Helix_sort const field_sorts[],
                                         Helix_func_decl* mk_tuple_decl,
                                         Helix_func_decl proj_decls[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!mk_tuple_name || (num_fields > 0 && (!field_names || !field_sorts))) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid tuple sort arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::string nm = ctx->symbol_name_str(to_sym(mk_tuple_name));
        Theory::RawCtorDecl cd;
        cd.name = nm;
        for (unsigned i = 0; i < num_fields; ++i) {
            if (!field_names[i]) {
                to_ctx(c)->set_error(HELIX_INVALID_ARG, "null tuple field name");
                return nullptr;
            }
            Sort* fs = get_sort(c, field_sorts[i]);
            if (!fs) return nullptr;
            cd.selectors.push_back(ctx->symbol_name_str(to_sym(field_names[i])));
            cd.selector_sorts.push_back(fs);
        }
        Theory::RawDatatypeDecl dd;
        dd.name = nm;
        dd.ctors.push_back(std::move(cd));
        th.declare_datatypes({dd});
        Sort* tuple_s = th.get_sort(nm);
        SortSymbol* ss = tuple_s->symbol();
        if (mk_tuple_decl) *mk_tuple_decl = of_fun_ref(ctx->wrap_fun(ss->dt_constructors()[0].ctor_sym));
        if (proj_decls) {
            for (unsigned i = 0; i < num_fields; ++i) {
                proj_decls[i] = of_fun_ref(ctx->wrap_fun(ss->dt_constructors()[0].sel_syms[i]));
            }
        }
        return of_sort_ref(ctx->wrap_sort(tuple_s));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_enumeration_sort(Helix_context c,
                                               Helix_symbol name,
                                               unsigned n,
                                               Helix_symbol const enum_names[],
                                               Helix_func_decl enum_consts[],
                                               Helix_func_decl enum_testers[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!name || (n > 0 && !enum_names)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid enumeration sort arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::string nm = ctx->symbol_name_str(to_sym(name));
        Theory::RawDatatypeDecl dd;
        dd.name = nm;
        for (unsigned i = 0; i < n; ++i) {
            if (!enum_names[i]) {
                to_ctx(c)->set_error(HELIX_INVALID_ARG, "null enum element name");
                return nullptr;
            }
            Theory::RawCtorDecl cd;
            cd.name = ctx->symbol_name_str(to_sym(enum_names[i]));
            dd.ctors.push_back(std::move(cd));
        }
        th.declare_datatypes({dd});
        Sort* es = th.get_sort(nm);
        SortSymbol* ss = es->symbol();
        for (unsigned i = 0; i < n; ++i) {
            if (enum_consts) enum_consts[i] = of_fun_ref(ctx->wrap_fun(ss->dt_constructors()[i].ctor_sym));
            if (enum_testers) enum_testers[i] = of_fun_ref(ctx->wrap_fun(ss->dt_constructors()[i].tester_sym));
        }
        return of_sort_ref(ctx->wrap_sort(es));
    HELIX_API_CATCH(c, nullptr)
}

Helix_constructor HELIX_API Helix_mk_constructor(Helix_context c,
                                                 Helix_symbol name,
                                                 Helix_symbol recognizer,
                                                 unsigned num_fields,
                                                 Helix_symbol const field_names[],
                                                 Helix_sort const sorts[],
                                                 unsigned const sort_refs[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!name || !recognizer || (num_fields > 0 && !field_names)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid constructor arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        auto cr = std::make_unique<ctor_ref>();
        cr->name = ctx->symbol_name_str(to_sym(name));
        cr->recognizer = ctx->symbol_name_str(to_sym(recognizer));
        cr->field_names.reserve(num_fields);
        cr->field_sorts.reserve(num_fields);
        cr->sort_refs.reserve(num_fields);
        for (unsigned i = 0; i < num_fields; ++i) {
            if (!field_names[i]) {
                ctx->set_error(HELIX_INVALID_ARG, "null constructor field name");
                return nullptr;
            }
            cr->field_names.push_back(ctx->symbol_name_str(to_sym(field_names[i])));
            Sort* fs = nullptr;
            if (sorts && sorts[i]) {
                fs = get_sort(c, sorts[i]);
                if (!fs) return nullptr;
            }
            cr->field_sorts.push_back(fs);
            cr->sort_refs.push_back(sort_refs ? sort_refs[i] : 0);
        }
        return of_ctor(cr.release());
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_del_constructor(Helix_context, Helix_constructor constr) {
    delete to_ctor(constr);
}

Helix_constructor_list HELIX_API Helix_mk_constructor_list(Helix_context c,
                                                           unsigned num_constructors,
                                                           Helix_constructor const constructors[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_constructors > 0 && !constructors) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null constructors array");
        return nullptr;
    }
    HELIX_API_TRY
        auto* cl = new ctor_list_ref();
        cl->ctors.reserve(num_constructors);
        for (unsigned i = 0; i < num_constructors; ++i) cl->ctors.push_back(to_ctor(constructors[i]));
        return of_ctor_list(cl);
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_del_constructor_list(Helix_context, Helix_constructor_list clist) {
    delete to_ctor_list(clist);
}

void HELIX_API Helix_mk_datatypes(Helix_context c,
                                  unsigned num_sorts,
                                  Helix_symbol const sort_names[],
                                  Helix_sort sorts[],
                                  Helix_constructor_list constructor_lists[]) {
    HELIX_RESET_ERR(c);
    if (num_sorts == 0) return;
    if (!sort_names || !sorts || !constructor_lists) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null datatypes argument");
        return;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        // Validate everything before declaring any datatype symbols in Theory.
        for (unsigned si = 0; si < num_sorts; ++si) {
            if (!sort_names[si] || !constructor_lists[si]) {
                ctx->set_error(HELIX_INVALID_ARG, "null datatype sort name or constructor list");
                return;
            }
            ctor_list_ref* cl = to_ctor_list(constructor_lists[si]);
            for (ctor_ref* cr : cl->ctors) {
                if (!cr) {
                    ctx->set_error(HELIX_INVALID_ARG, "null constructor in constructor list");
                    return;
                }
                for (size_t fi = 0; fi < cr->field_names.size(); ++fi) {
                    if (!cr->field_sorts[fi] && cr->sort_refs[fi] >= num_sorts) {
                        ctx->set_error(HELIX_INVALID_ARG, "datatype sort_ref out of bounds");
                        return;
                    }
                }
            }
        }
        std::vector<SortSymbol*> dt_syms;
        std::vector<std::string> names;
        dt_syms.reserve(num_sorts);
        names.reserve(num_sorts);
        for (unsigned si = 0; si < num_sorts; ++si) {
            std::string nm = ctx->symbol_name_str(to_sym(sort_names[si]));
            names.push_back(nm);
            dt_syms.push_back(th.declare_datatype_symbol(nm, 0));
        }
        std::vector<Sort*> dt_sorts;
        dt_sorts.reserve(num_sorts);
        for (unsigned si = 0; si < num_sorts; ++si) {
            dt_sorts.push_back(th.get_sort(names[si]));
        }
        for (unsigned si = 0; si < num_sorts; ++si) {
            ctor_list_ref* cl = to_ctor_list(constructor_lists[si]);
            std::vector<DataTypeConstructor> ctors;
            ctors.reserve(cl->ctors.size());
            for (ctor_ref* cr : cl->ctors) {
                DataTypeConstructor dc;
                dc.name = th.intern_string(cr->name);
                for (size_t fi = 0; fi < cr->field_names.size(); ++fi) {
                    dc.selectors.push_back(th.intern_string(cr->field_names[fi]));
                    Sort* fs = cr->field_sorts[fi];
                    if (!fs) {
                        unsigned ref = cr->sort_refs[fi];
                        if (ref >= num_sorts) {
                            ctx->set_error(HELIX_INVALID_ARG, "datatype sort_ref out of bounds");
                            return;
                        }
                        fs = dt_sorts[ref];
                    }
                    dc.selector_sorts.push_back(fs);
                }
                ctors.push_back(std::move(dc));
            }
            th.register_datatype_constructors(dt_syms[si], {}, ctors);
            const auto& registered = dt_syms[si]->dt_constructors();
            for (size_t ci = 0; ci < cl->ctors.size(); ++ci) {
                cl->ctors[ci]->ctor_sym = registered[ci].ctor_sym;
                cl->ctors[ci]->tester_sym = registered[ci].tester_sym;
                cl->ctors[ci]->sel_syms = registered[ci].sel_syms;
            }
            sorts[si] = of_sort_ref(ctx->wrap_sort(dt_sorts[si]));
        }
    HELIX_API_CATCH_VOID(c)
}

Helix_sort HELIX_API Helix_mk_datatype(Helix_context c,
                                       Helix_symbol name,
                                       unsigned num_constructors,
                                       Helix_constructor constructors[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Helix_constructor_list cl = Helix_mk_constructor_list(c, num_constructors, constructors);
        if (!cl) return nullptr;
        Helix_sort out_sort = nullptr;
        Helix_mk_datatypes(c, 1, &name, &out_sort, &cl);
        Helix_del_constructor_list(c, cl);
        return out_sort;
    HELIX_API_CATCH(c, nullptr)
}

void HELIX_API Helix_query_constructor(Helix_context c,
                                       Helix_constructor constr,
                                       unsigned num_fields,
                                       Helix_func_decl* constructor,
                                       Helix_func_decl* tester,
                                       Helix_func_decl accessors[]) {
    HELIX_RESET_ERR(c);
    ctor_ref* cr = to_ctor(constr);
    if (!cr || !cr->ctor_sym) {
        to_ctx(c)->set_error(HELIX_INVALID_USAGE, "constructor has not been registered via mk_datatype(s)");
        return;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        if (constructor) *constructor = of_fun_ref(ctx->wrap_fun(cr->ctor_sym));
        if (tester) *tester = of_fun_ref(ctx->wrap_fun(cr->tester_sym));
        if (accessors) {
            for (unsigned i = 0; i < num_fields && i < cr->sel_syms.size(); ++i) {
                accessors[i] = of_fun_ref(ctx->wrap_fun(cr->sel_syms[i]));
            }
        }
    HELIX_API_CATCH_VOID(c)
}

unsigned HELIX_API Helix_get_datatype_sort_num_constructors(Helix_context c, Helix_sort t) {
    HELIX_RESET_ERR_RET(c, 0);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_datatype_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a datatype sort");
        return 0;
    }
    return static_cast<unsigned>(s->real_sort()->symbol()->dt_constructors().size());
}

Helix_func_decl HELIX_API Helix_get_datatype_sort_constructor(Helix_context c, Helix_sort t, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_datatype_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a datatype sort");
        return nullptr;
    }
    const auto& ctors = s->real_sort()->symbol()->dt_constructors();
    if (idx >= ctors.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "datatype constructor index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_fun_ref(to_ctx(c)->wrap_fun(ctors[idx].ctor_sym));
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_get_datatype_sort_recognizer(Helix_context c, Helix_sort t, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_datatype_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a datatype sort");
        return nullptr;
    }
    const auto& ctors = s->real_sort()->symbol()->dt_constructors();
    if (idx >= ctors.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "datatype recognizer index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_fun_ref(to_ctx(c)->wrap_fun(ctors[idx].tester_sym));
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_get_datatype_sort_constructor_accessor(Helix_context c, Helix_sort t,
                                                                       unsigned idx_c, unsigned idx_a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_datatype_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a datatype sort");
        return nullptr;
    }
    const auto& ctors = s->real_sort()->symbol()->dt_constructors();
    if (idx_c >= ctors.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "datatype constructor index out of bounds");
        return nullptr;
    }
    if (idx_a >= ctors[idx_c].sel_syms.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "datatype accessor index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_fun_ref(to_ctx(c)->wrap_fun(ctors[idx_c].sel_syms[idx_a]));
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_get_sort_id(Helix_context c, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, 0);
    Sort* sr = get_sort(c, s);
    return sr ? sr->id() : 0;
}

Helix_sort_kind HELIX_API Helix_get_sort_kind(Helix_context c, Helix_sort t) {
    HELIX_RESET_ERR_RET(c, HELIX_UNKNOWN_SORT);
    Sort* s = get_sort(c, t);
    if (!s) return HELIX_UNKNOWN_SORT;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return HELIX_BOOL_SORT;
    if (rs->is_int_sort()) return HELIX_INT_SORT;
    if (rs->is_real_sort()) return HELIX_REAL_SORT;
    if (rs->is_bitvec_sort()) return HELIX_BV_SORT;
    if (rs->is_fp_sort()) return HELIX_FLOATING_POINT_SORT;
    if (rs->is_rm_sort()) return HELIX_ROUNDING_MODE_SORT;
    if (rs->is_array_sort()) return HELIX_ARRAY_SORT;
    if (rs->is_datatype_sort()) return HELIX_DATATYPE_SORT;
    if (rs->is_finite_field_sort()) return HELIX_FINITE_FIELD_SORT;
    if (rs->symbol()->is_sort_variable()) return HELIX_TYPE_VAR;
    return HELIX_UNINTERPRETED_SORT;
}

Helix_symbol HELIX_API Helix_get_sort_name(Helix_context c, Helix_sort d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, d);
    if (!s) return nullptr;
    HELIX_API_TRY
        return of_sym(to_ctx(c)->mk_string_symbol(s->name()));
    HELIX_API_CATCH(c, nullptr)
}

unsigned HELIX_API Helix_get_bv_sort_size(Helix_context c, Helix_sort t) {
    HELIX_RESET_ERR_RET(c, 0);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_bitvec_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a BitVec sort");
        return 0;
    }
    return s->bitvec_width();
}

Helix_sort HELIX_API Helix_get_array_sort_domain(Helix_context c, Helix_sort t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_array_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not an Array sort");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(s->real_sort()->args()[0]));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_get_array_sort_range(Helix_context c, Helix_sort t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, t);
    if (!s || !s->is_array_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not an Array sort");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(s->real_sort()->args()[1]));
    HELIX_API_CATCH(c, nullptr)
}

bool HELIX_API Helix_is_eq_sort(Helix_context c, Helix_sort s1, Helix_sort s2) {
    HELIX_RESET_ERR_RET(c, false);
    Sort* a = get_sort(c, s1);
    Sort* b = get_sort(c, s2);
    if (!a || !b) return false;
    return a->equals_sort(b);
}

Helix_string HELIX_API Helix_sort_to_string(Helix_context c, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, "");
    Sort* sr = get_sort(c, s);
    if (!sr) return "";
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(sr->to_string());
    HELIX_API_CATCH(c, "")
}

Helix_ast HELIX_API Helix_sort_to_ast(Helix_context c, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!get_sort(c, s)) return nullptr;
    return of_ast_ref(to_ast_ref(s));
}

Helix_sort HELIX_API Helix_to_sort(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::Sort) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a sort");
        return nullptr;
    }
    return of_sort_ref(to_ast_ref(a));
}

// =========================================================================
// Declarations, Constants & Applications
// =========================================================================

Helix_func_decl HELIX_API Helix_mk_func_decl(Helix_context c, Helix_symbol s,
                                             unsigned domain_size,
                                             Helix_sort const domain[],
                                             Helix_sort range) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!s || (domain_size > 0 && !domain)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid func_decl arguments");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::vector<Sort*> ps;
        ps.reserve(domain_size);
        for (unsigned i = 0; i < domain_size; ++i) {
            Sort* ds = get_sort(c, domain[i]);
            if (!ds) return nullptr;
            ps.push_back(ds);
        }
        Sort* rs = get_sort(c, range);
        if (!rs) return nullptr;
        std::string nm = ctx->symbol_name_str(to_sym(s));
        FunctionSymbol* existing = th.lookup_declared_fun(nm);
        if (existing && existing->matches_signature(nm, {}, ps, rs)) {
            return of_fun_ref(ctx->wrap_fun(existing));
        }
        if (existing) {
            if (FunctionSymbol* ov = ctx->find_fun_overload(nm, ps, rs)) {
                return of_fun_ref(ctx->wrap_fun(ov));
            }
            std::string mangled;
            do {
                mangled = nm + "!" + std::to_string(ctx->next_fresh_id());
            } while (th.lookup_declared_fun(mangled));
            FunctionSymbol* f = th.declare_fun(mangled, ps, rs);
            ctx->register_fun_overload(nm, f, true);
            return of_fun_ref(ctx->wrap_fun(f));
        }
        FunctionSymbol* f = th.declare_fun(nm, ps, rs);
        ctx->register_fun_overload(nm, f, false);
        return of_fun_ref(ctx->wrap_fun(f));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_app(Helix_context c, Helix_func_decl d,
                                 unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args > 0 && !args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        FunctionSymbol* f = get_fun(c, d);
        if (!f) return nullptr;
        Theory& th = ctx->theory();
        if (!f->is_left_assoc() && !f->is_right_assoc() && !f->is_chainable() &&
            !f->is_pairwise() && num_args != f->num_params()) {
            ctx->set_error(HELIX_INVALID_ARG, "wrong number of arguments in mk_app");
            return nullptr;
        }
        std::vector<Term*> ts;
        ts.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            if (i < f->num_params()) {
                Sort* ps = f->param_sorts()[i]->real_sort();
                Sort* ts_s = t->sort()->real_sort();
                if (!ts_s->equals_sort(ps) &&
                    !(th.is_ira() && ps->is_numeric_sort() && ts_s->is_numeric_sort())) {
                    ctx->set_error(HELIX_SORT_ERROR, "argument sort mismatch in mk_app");
                    return nullptr;
                }
            }
            ts.push_back(t);
        }
        return of_ast_ref(ctx->wrap_term(th.term(f, ts)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_const(Helix_context c, Helix_symbol s, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Helix_func_decl f = Helix_mk_func_decl(c, s, 0, nullptr, ty);
        if (!f) return nullptr;
        return Helix_mk_app(c, f, 0, nullptr);
    HELIX_API_CATCH(c, nullptr)
}

Helix_func_decl HELIX_API Helix_mk_fresh_func_decl(Helix_context c, Helix_string prefix,
                                                   unsigned domain_size,
                                                   Helix_sort const domain[],
                                                   Helix_sort range) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (domain_size > 0 && !domain) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null domain"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::string nm = std::string(prefix ? prefix : "k") + "!" + std::to_string(ctx->next_fresh_id());
        while (th.lookup_declared_fun(nm)) {
            nm = std::string(prefix ? prefix : "k") + "!" + std::to_string(ctx->next_fresh_id());
        }
        std::vector<Sort*> ps;
        ps.reserve(domain_size);
        for (unsigned i = 0; i < domain_size; ++i) {
            Sort* ds = get_sort(c, domain[i]);
            if (!ds) return nullptr;
            ps.push_back(ds);
        }
        Sort* rs = get_sort(c, range);
        if (!rs) return nullptr;
        return of_fun_ref(ctx->wrap_fun(th.declare_fun(nm, ps, rs)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fresh_const(Helix_context c, Helix_string prefix, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Helix_func_decl f = Helix_mk_fresh_func_decl(c, prefix, 0, nullptr, ty);
        if (!f) return nullptr;
        return Helix_mk_app(c, f, 0, nullptr);
    HELIX_API_CATCH(c, nullptr)
}

Helix_symbol HELIX_API Helix_get_decl_name(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return nullptr;
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        return of_sym(ctx->mk_string_symbol(ctx->decl_display_name(f)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_decl_kind HELIX_API Helix_get_decl_kind(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, HELIX_OP_INTERNAL);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return HELIX_OP_INTERNAL;
    return classify_decl(f);
}

unsigned HELIX_API Helix_get_arity(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, 0);
    FunctionSymbol* f = get_fun(c, d);
    return f ? f->num_params() : 0;
}

unsigned HELIX_API Helix_get_decl_num_parameters(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, 0);
    FunctionSymbol* f = get_fun(c, d);
    return f ? static_cast<unsigned>(f->indices().size()) : 0;
}

Helix_parameter_kind HELIX_API Helix_get_decl_parameter_kind(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, HELIX_PARAMETER_SYMBOL);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return HELIX_PARAMETER_SYMBOL;
    auto idxs = f->indices();
    if (idx >= idxs.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "declaration parameter index out of bounds");
        return HELIX_PARAMETER_SYMBOL;
    }
    std::string_view sv = idxs[idx];
    if (!sv.empty() && !std::isspace(static_cast<unsigned char>(sv.front()))) {
        std::string s(sv);
        char* endp = nullptr;
        errno = 0;
        long v = std::strtol(s.c_str(), &endp, 10);
        if (errno == 0 && endp && *endp == '\0' && v >= INT_MIN && v <= INT_MAX) {
            return HELIX_PARAMETER_INT;
        }
    }
    return HELIX_PARAMETER_SYMBOL;
}

int HELIX_API Helix_get_decl_int_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, 0);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return 0;
    auto idxs = f->indices();
    if (idx >= idxs.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "declaration parameter index out of bounds");
        return 0;
    }
    std::string_view sv = idxs[idx];
    if (sv.empty() || std::isspace(static_cast<unsigned char>(sv.front()))) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "declaration parameter is not an integer");
        return 0;
    }
    std::string s(sv);
    char* endp = nullptr;
    errno = 0;
    long v = std::strtol(s.c_str(), &endp, 10);
    if (errno != 0 || !endp || *endp != '\0' || v < INT_MIN || v > INT_MAX) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "declaration parameter is not an integer");
        return 0;
    }
    return static_cast<int>(v);
}

Helix_symbol HELIX_API Helix_get_decl_symbol_parameter(Helix_context c, Helix_func_decl d, unsigned idx) {
    HELIX_RESET_ERR_RET(c, nullptr);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return nullptr;
    auto idxs = f->indices();
    if (idx >= idxs.size()) {
        to_ctx(c)->set_error(HELIX_IOB, "declaration parameter index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sym(to_ctx(c)->mk_string_symbol(idxs[idx]));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_get_domain(Helix_context c, Helix_func_decl d, unsigned i) {
    HELIX_RESET_ERR_RET(c, nullptr);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return nullptr;
    if (i >= f->num_params()) {
        to_ctx(c)->set_error(HELIX_IOB, "domain index out of bounds");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(f->param_sorts()[i]));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_get_range(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return nullptr;
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(f->return_sort()));
    HELIX_API_CATCH(c, nullptr)
}

bool HELIX_API Helix_is_eq_func_decl(Helix_context c, Helix_func_decl f1, Helix_func_decl f2) {
    HELIX_RESET_ERR_RET(c, false);
    FunctionSymbol* a = get_fun(c, f1);
    FunctionSymbol* b = get_fun(c, f2);
    return a && b && a == b;
}

Helix_string HELIX_API Helix_func_decl_to_string(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, "");
    FunctionSymbol* f = get_fun(c, d);
    if (!f) return "";
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(f->to_string());
    HELIX_API_CATCH(c, "")
}

Helix_ast HELIX_API Helix_func_decl_to_ast(Helix_context c, Helix_func_decl d) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!get_fun(c, d)) return nullptr;
    return of_ast_ref(to_ast_ref(d));
}

Helix_func_decl HELIX_API Helix_to_func_decl(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::FuncDecl) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a func_decl");
        return nullptr;
    }
    return of_fun_ref(to_ast_ref(a));
}

// =========================================================================
// Propositional Logic & Equality
// =========================================================================

Helix_ast HELIX_API Helix_mk_true(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().true_term()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_false(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().false_term()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_eq(Helix_context c, Helix_ast l, Helix_ast r) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, l);
        Term* b = get_term(c, r);
        if (!a || !b) return nullptr;
        Theory& th = ctx->theory();
        Sort* sa = a->sort()->real_sort();
        Sort* sb = b->sort()->real_sort();
        if (!sa->equals_sort(sb) &&
            !(th.is_ira() && sa->is_numeric_sort() && sb->is_numeric_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "sort mismatch in eq");
            return nullptr;
        }
        return of_ast_ref(ctx->wrap_term(th.mk_eq(a, b)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_distinct(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0) return Helix_mk_true(c);
    if (!args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array"); return nullptr; }
    if (num_args == 1) {
        return get_term(c, args[0]) ? Helix_mk_true(c) : nullptr;
    }
    return mk_nary_term(c, smtlib::DISTINCT, num_args, args);
}

static Helix_ast mk_pb_card_term(Helix_context c, std::string_view op,
                                 unsigned num_args, Helix_ast const args[], unsigned k) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args > 0 && !args) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::vector<Term*> ts;
        ts.reserve(num_args);
        std::vector<Sort*> ps;
        ps.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            if (!t->sort()->real_sort()->is_bool_sort()) {
                ctx->set_error(HELIX_SORT_ERROR, "cardinality constraint expects Bool arguments");
                return nullptr;
            }
            ts.push_back(t);
            ps.push_back(t->sort());
        }
        std::string ks = std::to_string(k);
        std::string_view idx[1] = {ks};
        FunctionSymbol* fn = th.get_function_with_result(op, idx, th.bool_sort(), ps);
        return of_ast_ref(ctx->wrap_term(th.term(fn, ts)));
    HELIX_API_CATCH(c, nullptr)
}

static Helix_ast mk_pb_weighted_term(Helix_context c, std::string_view op,
                                     unsigned num_args, Helix_ast const args[],
                                     int const coeffs[], int k) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args > 0 && (!args || !coeffs)) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args or coeffs array");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        std::vector<Term*> ts;
        ts.reserve(num_args);
        std::vector<Sort*> ps;
        ps.reserve(num_args);
        std::vector<std::string> idx_strs;
        idx_strs.reserve(1 + num_args);
        idx_strs.push_back(std::to_string(static_cast<long long>(k)));
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            if (!t->sort()->real_sort()->is_bool_sort()) {
                ctx->set_error(HELIX_SORT_ERROR, "pseudo-Boolean constraint expects Bool arguments");
                return nullptr;
            }
            ts.push_back(t);
            ps.push_back(t->sort());
            idx_strs.push_back(std::to_string(static_cast<long long>(coeffs[i])));
        }
        std::vector<std::string_view> idxs;
        idxs.reserve(idx_strs.size());
        for (const auto& s : idx_strs) idxs.push_back(s);
        FunctionSymbol* fn = th.get_function_with_result(op, idxs, th.bool_sort(), ps);
        return of_ast_ref(ctx->wrap_term(th.term(fn, ts)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_atmost(Helix_context c, unsigned num_args, Helix_ast const args[], unsigned k) {
    return mk_pb_card_term(c, smtlib::AT_MOST, num_args, args, k);
}

Helix_ast HELIX_API Helix_mk_atleast(Helix_context c, unsigned num_args, Helix_ast const args[], unsigned k) {
    return mk_pb_card_term(c, smtlib::AT_LEAST, num_args, args, k);
}

Helix_ast HELIX_API Helix_mk_pble(Helix_context c, unsigned num_args, Helix_ast const args[], int const coeffs[], int k) {
    return mk_pb_weighted_term(c, smtlib::PBLE, num_args, args, coeffs, k);
}

Helix_ast HELIX_API Helix_mk_pbge(Helix_context c, unsigned num_args, Helix_ast const args[], int const coeffs[], int k) {
    return mk_pb_weighted_term(c, smtlib::PBGE, num_args, args, coeffs, k);
}

Helix_ast HELIX_API Helix_mk_pbeq(Helix_context c, unsigned num_args, Helix_ast const args[], int const coeffs[], int k) {
    return mk_pb_weighted_term(c, smtlib::PBEQ, num_args, args, coeffs, k);
}

Helix_ast HELIX_API Helix_mk_not(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        if (!t->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "not expects a Bool argument");
            return nullptr;
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().mk_not(t)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_ite(Helix_context c, Helix_ast t1, Helix_ast t2, Helix_ast t3) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, t1);
        Term* b = get_term(c, t2);
        Term* d = get_term(c, t3);
        if (!a || !b || !d) return nullptr;
        Theory& th = ctx->theory();
        if (!a->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "ite condition must be Bool");
            return nullptr;
        }
        Sort* sb = b->sort()->real_sort();
        Sort* sd = d->sort()->real_sort();
        if (!sb->equals_sort(sd) &&
            !(th.is_ira() && sb->is_numeric_sort() && sd->is_numeric_sort())) {
            ctx->set_error(HELIX_SORT_ERROR, "ite branches have mismatched sorts");
            return nullptr;
        }
        return of_ast_ref(ctx->wrap_term(th.mk_ite(a, b, d)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_iff(Helix_context c, Helix_ast t1, Helix_ast t2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, t1);
        Term* b = get_term(c, t2);
        if (!a || !b) return nullptr;
        if (!a->sort()->real_sort()->is_bool_sort() || !b->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "iff expects Bool arguments");
            return nullptr;
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().mk_eq(a, b)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_implies(Helix_context c, Helix_ast t1, Helix_ast t2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, t1);
        Term* b = get_term(c, t2);
        if (!a || !b) return nullptr;
        if (!a->sort()->real_sort()->is_bool_sort() || !b->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "implies expects Bool arguments");
            return nullptr;
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().mk_implies(a, b)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_xor(Helix_context c, Helix_ast t1, Helix_ast t2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, t1);
        Term* b = get_term(c, t2);
        if (!a || !b) return nullptr;
        if (!a->sort()->real_sort()->is_bool_sort() || !b->sort()->real_sort()->is_bool_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "xor expects Bool arguments");
            return nullptr;
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().mk_xor(a, b)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_and(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0) return Helix_mk_true(c);
    if (!args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::vector<Term*> ts;
        ts.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            if (!t->sort()->real_sort()->is_bool_sort()) {
                ctx->set_error(HELIX_SORT_ERROR, "and expects Bool arguments");
                return nullptr;
            }
            ts.push_back(t);
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().mk_and(ts)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_or(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0) return Helix_mk_false(c);
    if (!args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::vector<Term*> ts;
        ts.reserve(num_args);
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            if (!t->sort()->real_sort()->is_bool_sort()) {
                ctx->set_error(HELIX_SORT_ERROR, "or expects Bool arguments");
                return nullptr;
            }
            ts.push_back(t);
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().mk_or(ts)));
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Arithmetic
// =========================================================================

Helix_ast HELIX_API Helix_mk_add(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0) return Helix_mk_int(c, 0, Helix_mk_int_sort(c));
    if (num_args == 1) {
        if (!args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array"); return nullptr; }
        Term* t = get_term(c, args[0]);
        if (!t) return nullptr;
        if (!t->sort()->real_sort()->is_numeric_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "add expects numeric arguments");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(t));
    }
    return mk_nary_term(c, smtlib::PLUS, num_args, args);
}

Helix_ast HELIX_API Helix_mk_mul(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0) return Helix_mk_int(c, 1, Helix_mk_int_sort(c));
    if (num_args == 1) {
        if (!args) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null args array"); return nullptr; }
        Term* t = get_term(c, args[0]);
        if (!t) return nullptr;
        if (!t->sort()->real_sort()->is_numeric_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "mul expects numeric arguments");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(t));
    }
    return mk_nary_term(c, smtlib::MUL, num_args, args);
}

Helix_ast HELIX_API Helix_mk_sub(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0 || !args) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sub requires at least one argument");
        return nullptr;
    }
    if (num_args == 1) {
        Term* t = get_term(c, args[0]);
        if (!t) return nullptr;
        if (!t->sort()->real_sort()->is_numeric_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sub expects numeric arguments");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(t));
    }
    return mk_nary_term(c, smtlib::MINUS, num_args, args);
}

Helix_ast HELIX_API Helix_mk_unary_minus(Helix_context c, Helix_ast arg) {
    return mk_unary_term(c, smtlib::MINUS, arg);
}

Helix_ast HELIX_API Helix_mk_div(Helix_context c, Helix_ast arg1, Helix_ast arg2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* a = get_term(c, arg1);
        Term* b = get_term(c, arg2);
        if (!a || !b) return nullptr;
        const char* op = (a->sort()->is_real_sort() || b->sort()->is_real_sort())
                             ? smtlib::DIVIDE
                             : smtlib::DIV;
        Term* args[2] = {a, b};
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_mod(Helix_context c, Helix_ast arg1, Helix_ast arg2) {
    return mk_binary_term(c, smtlib::MOD, arg1, arg2);
}

Helix_ast HELIX_API Helix_mk_rem(Helix_context c, Helix_ast arg1, Helix_ast arg2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, arg1);
        Term* b = get_term(c, arg2);
        if (!a || !b) return nullptr;
        if (!a->sort()->is_int_sort() || !b->sort()->is_int_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "rem expects Int arguments");
            return nullptr;
        }
        Theory& th = ctx->theory();
        Term* margs[2] = {a, b};
        Term* m = th.term(smtlib::MOD, margs);
        Term* largs[2] = {b, th.numeral(0, th.int_sort())};
        Term* cond = th.term(smtlib::LT, largs);
        Term* neg_m = th.term(smtlib::MINUS, std::span<Term* const>{&m, 1});
        return of_ast_ref(ctx->wrap_term(th.mk_ite(cond, neg_m, m)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_abs(Helix_context c, Helix_ast arg) {
    return mk_unary_term(c, smtlib::ABS, arg);
}

Helix_ast HELIX_API Helix_mk_divisible(Helix_context c, Helix_ast arg, unsigned k) {
    return mk_indexed_unary_bv(c, smtlib::DIVISIBLE, k, arg);
}

Helix_ast HELIX_API Helix_mk_lt(Helix_context c, Helix_ast t1, Helix_ast t2) {
    return mk_binary_term(c, smtlib::LT, t1, t2);
}

Helix_ast HELIX_API Helix_mk_le(Helix_context c, Helix_ast t1, Helix_ast t2) {
    return mk_binary_term(c, smtlib::LEQ, t1, t2);
}

Helix_ast HELIX_API Helix_mk_gt(Helix_context c, Helix_ast t1, Helix_ast t2) {
    return mk_binary_term(c, smtlib::GT, t1, t2);
}

Helix_ast HELIX_API Helix_mk_ge(Helix_context c, Helix_ast t1, Helix_ast t2) {
    return mk_binary_term(c, smtlib::GEQ, t1, t2);
}

Helix_ast HELIX_API Helix_mk_int2real(Helix_context c, Helix_ast t1) {
    return mk_unary_term(c, smtlib::TO_REAL, t1);
}

Helix_ast HELIX_API Helix_mk_real2int(Helix_context c, Helix_ast t1) {
    return mk_unary_term(c, smtlib::TO_INT, t1);
}

Helix_ast HELIX_API Helix_mk_is_int(Helix_context c, Helix_ast t1) {
    return mk_unary_term(c, smtlib::IS_INT, t1);
}

// =========================================================================
// Bit-Vectors
// =========================================================================

Helix_ast HELIX_API Helix_mk_bvnot(Helix_context c, Helix_ast t1) { return mk_unary_term(c, smtlib::BVNOT, t1); }
Helix_ast HELIX_API Helix_mk_bvand(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVAND, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvor(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVOR, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvxor(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVXOR, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvnand(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVNAND, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvnor(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVNOR, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvxnor(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVXNOR, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvneg(Helix_context c, Helix_ast t1) { return mk_unary_term(c, smtlib::BVNEG, t1); }
Helix_ast HELIX_API Helix_mk_bvadd(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVADD, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsub(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSUB, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvmul(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVMUL, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvudiv(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUDIV, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsdiv(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSDIV, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvurem(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUREM, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsrem(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSREM, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsmod(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSMOD, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvult(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVULT, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvslt(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSLT, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvule(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVULE, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsle(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSLE, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvuge(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUGE, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsge(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSGE, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvugt(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUGT, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsgt(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSGT, t1, t2); }
Helix_ast HELIX_API Helix_mk_concat(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::CONCAT, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvshl(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSHL, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvlshr(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVLSHR, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvashr(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVASHR, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvcomp(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVCOMP, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvnego(Helix_context c, Helix_ast t1) { return mk_unary_term(c, smtlib::BVNEGO, t1); }
Helix_ast HELIX_API Helix_mk_bvuaddo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUADDO, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsaddo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSADDO, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvusubo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUSUBO, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvssubo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSSUBO, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvumulo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVUMULO, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsmulo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSMULO, t1, t2); }
Helix_ast HELIX_API Helix_mk_bvsdivo(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::BVSDIVO, t1, t2); }

Helix_ast HELIX_API Helix_mk_extract(Helix_context c, unsigned high, unsigned low, Helix_ast t1) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, t1);
        if (!t) return nullptr;
        Theory& th = to_ctx(c)->theory();
        std::string sh = std::to_string(high);
        std::string sl = std::to_string(low);
        std::string_view idxs[2] = {sh, sl};
        Term* args[1] = {t};
        Sort* ps[1] = {t->sort()};
        FunctionSymbol* fs = th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, ps);
        if (!fs) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "invalid extract bounds or sort");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(fs, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_sign_ext(Helix_context c, unsigned i, Helix_ast t1) {
    return mk_indexed_unary_bv(c, smtlib::SIGN_EXTEND, i, t1);
}

Helix_ast HELIX_API Helix_mk_zero_ext(Helix_context c, unsigned i, Helix_ast t1) {
    return mk_indexed_unary_bv(c, smtlib::ZERO_EXTEND, i, t1);
}

Helix_ast HELIX_API Helix_mk_repeat(Helix_context c, unsigned i, Helix_ast t1) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (i == 0) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "repeat count must be positive");
        return nullptr;
    }
    return mk_indexed_unary_bv(c, smtlib::REPEAT, i, t1);
}

Helix_ast HELIX_API Helix_mk_rotate_left(Helix_context c, unsigned i, Helix_ast t1) {
    return mk_indexed_unary_bv(c, smtlib::ROTATE_LEFT, i, t1);
}

Helix_ast HELIX_API Helix_mk_rotate_right(Helix_context c, unsigned i, Helix_ast t1) {
    return mk_indexed_unary_bv(c, smtlib::ROTATE_RIGHT, i, t1);
}

Helix_ast HELIX_API Helix_mk_bv2int(Helix_context c, Helix_ast t1, bool is_signed) {
    return mk_unary_term(c, is_signed ? smtlib::SBV_TO_INT : smtlib::UBV_TO_INT, t1);
}

Helix_ast HELIX_API Helix_mk_int2bv(Helix_context c, unsigned n, Helix_ast t1) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (n == 0) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "int2bv bit-width must be positive");
        return nullptr;
    }
    return mk_indexed_unary_bv(c, smtlib::INT_TO_BV, n, t1);
}

// =========================================================================
// Floating-Point Arithmetic (IEEE-754 / SMT-LIB 2.6)
// =========================================================================

namespace {

bool extract_fp_numeral(Helix_context c, Helix_ast a, fp::FpValue& out) {
    Term* t = get_term(c, a);
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (!t->is_constant() || !t->as_const()->is_fp()) return false;
    const Sort* s = t->sort()->real_sort();
    out = fp::FpValue(s->fp_exp_width(), s->fp_sig_width(), t->as_const()->as_bigint());
    return true;
}

Helix_ast mk_fp_ternary_term(Helix_context c, const char* op, Helix_ast a1, Helix_ast a2, Helix_ast a3) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t1 = get_term(c, a1);
        Term* t2 = get_term(c, a2);
        Term* t3 = get_term(c, a3);
        if (!t1 || !t2 || !t3) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Term* args[3] = {t1, t2, t3};
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast mk_fp_quaternary_term(Helix_context c, const char* op,
                                Helix_ast a1, Helix_ast a2, Helix_ast a3, Helix_ast a4) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t1 = get_term(c, a1);
        Term* t2 = get_term(c, a2);
        Term* t3 = get_term(c, a3);
        Term* t4 = get_term(c, a4);
        if (!t1 || !t2 || !t3 || !t4) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Term* args[4] = {t1, t2, t3, t4};
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(op, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast mk_to_fp_indexed(Helix_context c, const char* op, Helix_sort s,
                           std::span<Term* const> args) {
    auto* ctx = to_ctx(c);
    Sort* sr = get_sort(c, s);
    if (!sr || !sr->real_sort()->is_fp_sort()) {
        ctx->set_error(HELIX_SORT_ERROR, "target sort must be a FloatingPoint sort");
        return nullptr;
    }
    const Sort* rs = sr->real_sort();
    std::string eb_s = std::to_string(rs->fp_exp_width());
    std::string sb_s = std::to_string(rs->fp_sig_width());
    std::string_view idx[2] = {eb_s, sb_s};
    return of_ast_ref(ctx->wrap_term(ctx->theory().term(op, idx, nullptr, args)));
}

} // namespace

Helix_sort HELIX_API Helix_mk_fpa_rounding_mode_sort(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().get_rm_sort()));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_fpa_sort(Helix_context c, unsigned ebits, unsigned sbits) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (ebits < 2 || sbits < 2) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "FloatingPoint exponent and significand widths must be >= 2");
        return nullptr;
    }
    HELIX_API_TRY
        return of_sort_ref(to_ctx(c)->wrap_sort(to_ctx(c)->theory().get_fp_sort(ebits, sbits)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_sort HELIX_API Helix_mk_fpa_sort_half(Helix_context c) { return Helix_mk_fpa_sort(c, 5, 11); }
Helix_sort HELIX_API Helix_mk_fpa_sort_16(Helix_context c) { return Helix_mk_fpa_sort(c, 5, 11); }
Helix_sort HELIX_API Helix_mk_fpa_sort_single(Helix_context c) { return Helix_mk_fpa_sort(c, 8, 24); }
Helix_sort HELIX_API Helix_mk_fpa_sort_32(Helix_context c) { return Helix_mk_fpa_sort(c, 8, 24); }
Helix_sort HELIX_API Helix_mk_fpa_sort_double(Helix_context c) { return Helix_mk_fpa_sort(c, 11, 53); }
Helix_sort HELIX_API Helix_mk_fpa_sort_64(Helix_context c) { return Helix_mk_fpa_sort(c, 11, 53); }
Helix_sort HELIX_API Helix_mk_fpa_sort_quadruple(Helix_context c) { return Helix_mk_fpa_sort(c, 15, 113); }
Helix_sort HELIX_API Helix_mk_fpa_sort_128(Helix_context c) { return Helix_mk_fpa_sort(c, 15, 113); }

unsigned HELIX_API Helix_fpa_get_ebits(Helix_context c, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, 0);
    Sort* sr = get_sort(c, s);
    if (!sr || !sr->real_sort()->is_fp_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a FloatingPoint sort");
        return 0;
    }
    return sr->real_sort()->fp_exp_width();
}

unsigned HELIX_API Helix_fpa_get_sbits(Helix_context c, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, 0);
    Sort* sr = get_sort(c, s);
    if (!sr || !sr->real_sort()->is_fp_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a FloatingPoint sort");
        return 0;
    }
    return sr->real_sort()->fp_sig_width();
}

Helix_ast HELIX_API Helix_mk_fpa_round_nearest_ties_to_even(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().rm_const(fp::RoundingMode::RNE)));
    HELIX_API_CATCH(c, nullptr)
}
Helix_ast HELIX_API Helix_mk_fpa_rne(Helix_context c) { return Helix_mk_fpa_round_nearest_ties_to_even(c); }

Helix_ast HELIX_API Helix_mk_fpa_round_nearest_ties_to_away(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().rm_const(fp::RoundingMode::RNA)));
    HELIX_API_CATCH(c, nullptr)
}
Helix_ast HELIX_API Helix_mk_fpa_rna(Helix_context c) { return Helix_mk_fpa_round_nearest_ties_to_away(c); }

Helix_ast HELIX_API Helix_mk_fpa_round_toward_positive(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().rm_const(fp::RoundingMode::RTP)));
    HELIX_API_CATCH(c, nullptr)
}
Helix_ast HELIX_API Helix_mk_fpa_rtp(Helix_context c) { return Helix_mk_fpa_round_toward_positive(c); }

Helix_ast HELIX_API Helix_mk_fpa_round_toward_negative(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().rm_const(fp::RoundingMode::RTN)));
    HELIX_API_CATCH(c, nullptr)
}
Helix_ast HELIX_API Helix_mk_fpa_rtn(Helix_context c) { return Helix_mk_fpa_round_toward_negative(c); }

Helix_ast HELIX_API Helix_mk_fpa_round_toward_zero(Helix_context c) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().rm_const(fp::RoundingMode::RTZ)));
    HELIX_API_CATCH(c, nullptr)
}
Helix_ast HELIX_API Helix_mk_fpa_rtz(Helix_context c) { return Helix_mk_fpa_round_toward_zero(c); }

Helix_ast HELIX_API Helix_mk_fpa_nan(Helix_context c, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, s);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().fp_nan(rs->fp_exp_width(), rs->fp_sig_width())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_inf(Helix_context c, Helix_sort s, bool negative) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, s);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        Theory& th = to_ctx(c)->theory();
        Term* t = negative ? th.fp_neg_inf(rs->fp_exp_width(), rs->fp_sig_width())
                           : th.fp_pos_inf(rs->fp_exp_width(), rs->fp_sig_width());
        return of_ast_ref(to_ctx(c)->wrap_term(t));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_zero(Helix_context c, Helix_sort s, bool negative) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, s);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        Theory& th = to_ctx(c)->theory();
        Term* t = negative ? th.fp_neg_zero(rs->fp_exp_width(), rs->fp_sig_width())
                           : th.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
        return of_ast_ref(to_ctx(c)->wrap_term(t));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_fp(Helix_context c, Helix_ast sgn, Helix_ast exp, Helix_ast sig) {
    return mk_fp_ternary_term(c, smtlib::FP, sgn, exp, sig);
}

Helix_ast HELIX_API Helix_mk_fpa_numeral_float(Helix_context c, float v, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, ty);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        uint32_t bits = 0;
        std::memcpy(&bits, &v, sizeof(bits));
        fp::FpValue src(8, 24, BigInt(static_cast<uint64_t>(bits)));
        fp::FpValue dst = fp::FpValue::from_fp(rs->fp_exp_width(), rs->fp_sig_width(),
                                               fp::RoundingMode::RNE, src);
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().fp_const(dst.as_ieee_bv(), dst.eb(), dst.sb())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_numeral_double(Helix_context c, double v, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, ty);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        uint64_t bits = 0;
        std::memcpy(&bits, &v, sizeof(bits));
        fp::FpValue src(11, 53, BigInt(bits));
        fp::FpValue dst = fp::FpValue::from_fp(rs->fp_exp_width(), rs->fp_sig_width(),
                                               fp::RoundingMode::RNE, src);
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().fp_const(dst.as_ieee_bv(), dst.eb(), dst.sb())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_numeral_int(Helix_context c, int v, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, ty);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        fp::FpValue dst = fp::FpValue::from_rational(
            rs->fp_exp_width(), rs->fp_sig_width(), fp::RoundingMode::RNE, Rational::value_of(v, 1));
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().fp_const(dst.as_ieee_bv(), dst.eb(), dst.sb())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_numeral_int_uint(Helix_context c, bool sgn, int exp, unsigned sig, Helix_sort ty) {
    return Helix_mk_fpa_numeral_int64_uint64(c, sgn, static_cast<int64_t>(exp), static_cast<uint64_t>(sig), ty);
}

Helix_ast HELIX_API Helix_mk_fpa_numeral_int64_uint64(Helix_context c, bool sgn, int64_t exp, uint64_t sig, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* sr = get_sort(c, ty);
        if (!sr || !sr->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FloatingPoint sort");
            return nullptr;
        }
        const Sort* rs = sr->real_sort();
        uint32_t eb = rs->fp_exp_width();
        uint32_t sb = rs->fp_sig_width();
        BigInt bias = BigInt::pow2(eb - 1) - BigInt::one();
        BigInt biased = BigInt(exp) + bias;
        if (biased.signum() < 0 || biased >= BigInt::pow2(eb)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "FloatingPoint exponent out of range for format");
            return nullptr;
        }
        if (BigInt(sig) >= BigInt::pow2(sb - 1)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "FloatingPoint significand out of range for format");
            return nullptr;
        }
        fp::FpValue dst = fp::FpValue::from_components(sgn, eb, biased, sb - 1, BigInt(sig));
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().fp_const(dst.as_ieee_bv(), dst.eb(), dst.sb())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_abs(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_ABS, t); }
Helix_ast HELIX_API Helix_mk_fpa_neg(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_NEG, t); }
Helix_ast HELIX_API Helix_mk_fpa_add(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2) { return mk_fp_ternary_term(c, smtlib::FP_ADD, rm, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_sub(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2) { return mk_fp_ternary_term(c, smtlib::FP_SUB, rm, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_mul(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2) { return mk_fp_ternary_term(c, smtlib::FP_MUL, rm, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_div(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2) { return mk_fp_ternary_term(c, smtlib::FP_DIV, rm, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_fma(Helix_context c, Helix_ast rm, Helix_ast t1, Helix_ast t2, Helix_ast t3) { return mk_fp_quaternary_term(c, smtlib::FP_FMA, rm, t1, t2, t3); }
Helix_ast HELIX_API Helix_mk_fpa_sqrt(Helix_context c, Helix_ast rm, Helix_ast t) { return mk_binary_term(c, smtlib::FP_SQRT, rm, t); }
Helix_ast HELIX_API Helix_mk_fpa_rem(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_REM, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_round_to_integral(Helix_context c, Helix_ast rm, Helix_ast t) { return mk_binary_term(c, smtlib::FP_RTI, rm, t); }
Helix_ast HELIX_API Helix_mk_fpa_min(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_MIN, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_max(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_MAX, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_leq(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_LEQ, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_lt(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_LT, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_geq(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_GEQ, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_gt(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_GT, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_eq(Helix_context c, Helix_ast t1, Helix_ast t2) { return mk_binary_term(c, smtlib::FP_EQ, t1, t2); }
Helix_ast HELIX_API Helix_mk_fpa_is_normal(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_NORMAL, t); }
Helix_ast HELIX_API Helix_mk_fpa_is_subnormal(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_SUBNORMAL, t); }
Helix_ast HELIX_API Helix_mk_fpa_is_zero(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_ZERO, t); }
Helix_ast HELIX_API Helix_mk_fpa_is_infinite(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_INFINITE, t); }
Helix_ast HELIX_API Helix_mk_fpa_is_nan(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_NAN, t); }
Helix_ast HELIX_API Helix_mk_fpa_is_negative(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_NEGATIVE, t); }
Helix_ast HELIX_API Helix_mk_fpa_is_positive(Helix_context c, Helix_ast t) { return mk_unary_term(c, smtlib::FP_IS_POSITIVE, t); }

Helix_ast HELIX_API Helix_mk_fpa_to_fp_bv(Helix_context c, Helix_ast bv, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* tbv = get_term(c, bv);
        if (!tbv) return nullptr;
        if (!tbv->sort()->real_sort()->is_bitvec_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "to_fp_bv expects a BitVec operand");
            return nullptr;
        }
        Term* args[1] = {tbv};
        return mk_to_fp_indexed(c, smtlib::TO_FP, s, args);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_fp_float(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* trm = get_term(c, rm);
        Term* tt = get_term(c, t);
        if (!trm || !tt) return nullptr;
        if (!trm->sort()->real_sort()->is_rm_sort() || !tt->sort()->real_sort()->is_fp_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "to_fp_float expects (RoundingMode, FloatingPoint) operands");
            return nullptr;
        }
        Term* args[2] = {trm, tt};
        return mk_to_fp_indexed(c, smtlib::TO_FP, s, args);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_fp_real(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* trm = get_term(c, rm);
        Term* tt = get_term(c, t);
        if (!trm || !tt) return nullptr;
        if (!trm->sort()->real_sort()->is_rm_sort() || !tt->sort()->real_sort()->is_numeric_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "to_fp_real expects (RoundingMode, Real/Int) operands");
            return nullptr;
        }
        Term* args[2] = {trm, tt};
        return mk_to_fp_indexed(c, smtlib::TO_FP, s, args);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_fp_signed(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* trm = get_term(c, rm);
        Term* tt = get_term(c, t);
        if (!trm || !tt) return nullptr;
        if (!trm->sort()->real_sort()->is_rm_sort() || !tt->sort()->real_sort()->is_bitvec_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "to_fp_signed expects (RoundingMode, BitVec) operands");
            return nullptr;
        }
        Term* args[2] = {trm, tt};
        return mk_to_fp_indexed(c, smtlib::TO_FP, s, args);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_fp_unsigned(Helix_context c, Helix_ast rm, Helix_ast t, Helix_sort s) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* trm = get_term(c, rm);
        Term* tt = get_term(c, t);
        if (!trm || !tt) return nullptr;
        if (!trm->sort()->real_sort()->is_rm_sort() || !tt->sort()->real_sort()->is_bitvec_sort()) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "to_fp_unsigned expects (RoundingMode, BitVec) operands");
            return nullptr;
        }
        Term* args[2] = {trm, tt};
        return mk_to_fp_indexed(c, smtlib::TO_FP_UNSIGNED, s, args);
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_ubv(Helix_context c, Helix_ast rm, Helix_ast t, unsigned sz) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (sz == 0) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "target bit-vector size must be positive");
        return nullptr;
    }
    HELIX_API_TRY
        Term* trm = get_term(c, rm);
        Term* tt = get_term(c, t);
        if (!trm || !tt) return nullptr;
        std::string sz_s = std::to_string(sz);
        std::string_view idx[1] = {sz_s};
        Term* args[2] = {trm, tt};
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().term(smtlib::FP_TO_UBV, idx, nullptr, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_sbv(Helix_context c, Helix_ast rm, Helix_ast t, unsigned sz) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (sz == 0) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "target bit-vector size must be positive");
        return nullptr;
    }
    HELIX_API_TRY
        Term* trm = get_term(c, rm);
        Term* tt = get_term(c, t);
        if (!trm || !tt) return nullptr;
        std::string sz_s = std::to_string(sz);
        std::string_view idx[1] = {sz_s};
        Term* args[2] = {trm, tt};
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().term(smtlib::FP_TO_SBV, idx, nullptr, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_fpa_to_real(Helix_context c, Helix_ast t) {
    return mk_unary_term(c, smtlib::FP_TO_REAL, t);
}

bool HELIX_API Helix_fpa_is_numeral_nan(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_nan();
}

bool HELIX_API Helix_fpa_is_numeral_inf(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_inf();
}

bool HELIX_API Helix_fpa_is_numeral_zero(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_zero();
}

bool HELIX_API Helix_fpa_is_numeral_normal(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_normal();
}

bool HELIX_API Helix_fpa_is_numeral_subnormal(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_subnormal();
}

bool HELIX_API Helix_fpa_is_numeral_positive(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_pos();
}

bool HELIX_API Helix_fpa_is_numeral_negative(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, false);
    fp::FpValue v(2, 2, BigInt::zero());
    return extract_fp_numeral(c, t, v) && v.is_neg();
}

bool HELIX_API Helix_fpa_get_numeral_sign(Helix_context c, Helix_ast t, int* sgn) {
    HELIX_RESET_ERR_RET(c, false);
    if (!sgn) return false;
    fp::FpValue v(2, 2, BigInt::zero());
    if (!extract_fp_numeral(c, t, v) || v.is_nan()) return false;
    *sgn = v.sign_bit() ? 1 : 0;
    return true;
}

Helix_ast HELIX_API Helix_fpa_get_numeral_sign_bv(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        fp::FpValue v(2, 2, BigInt::zero());
        if (!extract_fp_numeral(c, t, v)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a FloatingPoint numeral");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().bitvec_const(v.sign_bit() ? BigInt::one() : BigInt::zero(), 1)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_fpa_get_numeral_significand_bv(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        fp::FpValue v(2, 2, BigInt::zero());
        if (!extract_fp_numeral(c, t, v)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a FloatingPoint numeral");
            return nullptr;
        }
        bool sgn = false;
        BigInt exp, sig;
        fp::FpValue::split_ieee_bv(v.eb(), v.sb(), v.as_ieee_bv(), sgn, exp, sig);
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().bitvec_const(sig, v.sb() - 1)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_fpa_get_numeral_exponent_bv(Helix_context c, Helix_ast t, bool biased) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        fp::FpValue v(2, 2, BigInt::zero());
        if (!extract_fp_numeral(c, t, v)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a FloatingPoint numeral");
            return nullptr;
        }
        bool sgn = false;
        BigInt exp, sig;
        fp::FpValue::split_ieee_bv(v.eb(), v.sb(), v.as_ieee_bv(), sgn, exp, sig);
        if (!biased) {
            if (v.is_nan() || v.is_inf()) {
                to_ctx(c)->set_error(HELIX_INVALID_ARG, "NaN and Inf do not have an unbiased exponent");
                return nullptr;
            }
            if (v.is_zero()) {
                exp = BigInt::zero();
            } else {
                BigInt bias = BigInt::pow2(v.eb() - 1) - BigInt::one();
                exp = v.is_subnormal() ? (BigInt::one() - bias) : (exp - bias);
            }
        }
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().bitvec_const(exp, v.eb())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_fpa_get_numeral_significand_string(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, "");
    HELIX_API_TRY
        fp::FpValue v(2, 2, BigInt::zero());
        if (!extract_fp_numeral(c, t, v)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a FloatingPoint numeral");
            return "";
        }
        bool sgn = false;
        BigInt exp, sig;
        fp::FpValue::split_ieee_bv(v.eb(), v.sb(), v.as_ieee_bv(), sgn, exp, sig);
        return to_ctx(c)->mk_external_string(sig.to_string());
    HELIX_API_CATCH(c, "")
}

Helix_string HELIX_API Helix_fpa_get_numeral_exponent_string(Helix_context c, Helix_ast t, bool biased) {
    HELIX_RESET_ERR_RET(c, "");
    HELIX_API_TRY
        fp::FpValue v(2, 2, BigInt::zero());
        if (!extract_fp_numeral(c, t, v)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a FloatingPoint numeral");
            return "";
        }
        bool sgn = false;
        BigInt exp, sig;
        fp::FpValue::split_ieee_bv(v.eb(), v.sb(), v.as_ieee_bv(), sgn, exp, sig);
        if (!biased) {
            if (v.is_nan() || v.is_inf()) {
                return to_ctx(c)->mk_external_string("");
            }
            if (v.is_zero()) {
                exp = BigInt::zero();
            } else {
                BigInt bias = BigInt::pow2(v.eb() - 1) - BigInt::one();
                exp = v.is_subnormal() ? (BigInt::one() - bias) : (exp - bias);
            }
        }
        return to_ctx(c)->mk_external_string(exp.to_string());
    HELIX_API_CATCH(c, "")
}

bool HELIX_API Helix_fpa_get_numeral_exponent_int64(Helix_context c, Helix_ast t, int64_t* n, bool biased) {
    HELIX_RESET_ERR_RET(c, false);
    if (!n) return false;
    fp::FpValue v(2, 2, BigInt::zero());
    if (!extract_fp_numeral(c, t, v)) return false;
    bool sgn = false;
    BigInt exp, sig;
    fp::FpValue::split_ieee_bv(v.eb(), v.sb(), v.as_ieee_bv(), sgn, exp, sig);
    if (!biased) {
        if (v.is_nan() || v.is_inf()) return false;
        if (v.is_zero()) {
            exp = BigInt::zero();
        } else {
            BigInt bias = BigInt::pow2(v.eb() - 1) - BigInt::one();
            exp = v.is_subnormal() ? (BigInt::one() - bias) : (exp - bias);
        }
    }
    if (!exp.fits_i64()) return false;
    *n = exp.to_i64();
    return true;
}

bool HELIX_API Helix_fpa_get_numeral_significand_uint64(Helix_context c, Helix_ast t, uint64_t* n) {
    HELIX_RESET_ERR_RET(c, false);
    if (!n) return false;
    fp::FpValue v(2, 2, BigInt::zero());
    if (!extract_fp_numeral(c, t, v)) return false;
    bool sgn = false;
    BigInt exp, sig;
    fp::FpValue::split_ieee_bv(v.eb(), v.sb(), v.as_ieee_bv(), sgn, exp, sig);
    if (!sig.fits_u64()) return false;
    *n = sig.to_u64();
    return true;
}

Helix_ast HELIX_API Helix_fpa_get_numeral_ieee_bv(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        fp::FpValue v(2, 2, BigInt::zero());
        if (!extract_fp_numeral(c, t, v)) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a FloatingPoint numeral");
            return nullptr;
        }
        return of_ast_ref(to_ctx(c)->wrap_term(
            to_ctx(c)->theory().bitvec_const(v.as_ieee_bv(), v.ieee_bv_width())));
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Finite Fields
// =========================================================================

Helix_sort HELIX_API Helix_mk_finite_field_sort(Helix_context c, Helix_string size) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!size || size[0] == '\0') {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "empty finite-field size string");
        return nullptr;
    }
    for (const char* p = size; *p; ++p) {
        if (*p < '0' || *p > '9') {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "finite-field size must be a positive decimal prime");
            return nullptr;
        }
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::string_view sv(size);
        BigInt order(sv);
        if (order < BigInt(2) || mpz_probab_prime_p(order.raw(), 25) == 0) {
            ctx->set_error(HELIX_INVALID_ARG, "finite-field size must be prime");
            return nullptr;
        }
        return of_sort_ref(ctx->wrap_sort(ctx->theory().get_finite_field_sort(order)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_get_finite_field_sort_size(Helix_context c, Helix_sort t) {
    HELIX_RESET_ERR_RET(c, "");
    Sort* s = get_sort(c, t);
    if (!s || !s->is_finite_field_sort()) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, "sort is not a FiniteField sort");
        return "";
    }
    HELIX_API_TRY
        return to_ctx(c)->mk_external_string(s->real_sort()->ff_order().to_string());
    HELIX_API_CATCH(c, "")
}

Helix_ast HELIX_API Helix_mk_ff_numeral(Helix_context c, Helix_string val, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    Sort* s = get_sort(c, ty);
    if (!s || !s->is_finite_field_sort()) {
        to_ctx(c)->set_error(HELIX_SORT_ERROR, "sort is not a FiniteField sort");
        return nullptr;
    }
    return Helix_mk_numeral(c, val, ty);
}

Helix_ast HELIX_API Helix_mk_ff_neg(Helix_context c, Helix_ast t) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Term* a = get_term(c, t);
        if (!a) return nullptr;
        if (!a->sort()->real_sort()->is_finite_field_sort()) {
            ctx->set_error(HELIX_SORT_ERROR, "ff.neg expects a FiniteField argument");
            return nullptr;
        }
        Term* args[1] = {a};
        return of_ast_ref(ctx->wrap_term(ctx->theory().term(smtlib::FF_NEG, args)));
    HELIX_API_CATCH(c, nullptr)
}

static Helix_ast mk_nary_ff_term(Helix_context c, const char* op, bool allow_unary_identity,
                                 unsigned num_args, Helix_ast const args[]) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (num_args == 0 || !args) {
        to_ctx(c)->set_error(HELIX_INVALID_ARG, std::string(op) + " requires at least one argument");
        return nullptr;
    }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        std::vector<Term*> ts;
        ts.reserve(num_args);
        Sort* ff_sort = nullptr;
        for (unsigned i = 0; i < num_args; ++i) {
            Term* t = get_term(c, args[i]);
            if (!t) return nullptr;
            Sort* rs = t->sort()->real_sort();
            if (!rs->is_finite_field_sort()) {
                ctx->set_error(HELIX_SORT_ERROR, std::string(op) + " expects FiniteField arguments");
                return nullptr;
            }
            if (!ff_sort) {
                ff_sort = rs;
            } else if (!rs->equals_sort(ff_sort)) {
                ctx->set_error(HELIX_SORT_ERROR, std::string(op) + " arguments must have the same FiniteField sort");
                return nullptr;
            }
            ts.push_back(t);
        }
        if (allow_unary_identity && num_args == 1) {
            return of_ast_ref(ctx->wrap_term(ts[0]));
        }
        return of_ast_ref(ctx->wrap_term(ctx->theory().term(op, ts)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_ff_add(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    return mk_nary_ff_term(c, smtlib::FF_ADD, true, num_args, args);
}

Helix_ast HELIX_API Helix_mk_ff_sub(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    return mk_nary_ff_term(c, smtlib::FF_SUB, true, num_args, args);
}

Helix_ast HELIX_API Helix_mk_ff_mul(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    return mk_nary_ff_term(c, smtlib::FF_MUL, true, num_args, args);
}

Helix_ast HELIX_API Helix_mk_ff_bitsum(Helix_context c, unsigned num_args, Helix_ast const args[]) {
    return mk_nary_ff_term(c, smtlib::FF_BITSUM, false, num_args, args);
}

// =========================================================================
// Arrays
// =========================================================================

Helix_ast HELIX_API Helix_mk_select(Helix_context c, Helix_ast a, Helix_ast i) {
    return mk_binary_term(c, smtlib::SELECT, a, i);
}

Helix_ast HELIX_API Helix_mk_store(Helix_context c, Helix_ast a, Helix_ast i, Helix_ast v) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* ta = get_term(c, a);
        Term* ti = get_term(c, i);
        Term* tv = get_term(c, v);
        if (!ta || !ti || !tv) return nullptr;
        Term* args[3] = {ta, ti, tv};
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().term(smtlib::STORE, args)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_const_array(Helix_context c, Helix_sort domain, Helix_ast v) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Sort* dom = get_sort(c, domain);
        Term* val = get_term(c, v);
        if (!dom || !val) return nullptr;
        Theory& th = to_ctx(c)->theory();
        Sort* arr_s = th.get_array_sort(dom, val->sort());
        FunctionSymbol* fs = th.get_const_array_fun(arr_s);
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(fs, val)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_array_ext(Helix_context c, Helix_ast t1, Helix_ast t2) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* a = get_term(c, t1);
        Term* b = get_term(c, t2);
        if (!a || !b) return nullptr;
        Theory& th = to_ctx(c)->theory();
        if (!a->sort()->real_sort()->is_array_sort() || !a->sort()->equals_sort(b->sort())) {
            to_ctx(c)->set_error(HELIX_SORT_ERROR, "array_ext expects two arrays of identical sort");
            return nullptr;
        }
        FunctionSymbol* df = th.get_diff_fun(a->sort());
        return of_ast_ref(to_ctx(c)->wrap_term(th.term(df, a, b)));
    HELIX_API_CATCH(c, nullptr)
}

// =========================================================================
// Numerals & Value Inspection
// =========================================================================

static bool is_valid_uint_digits(std::string_view sv) noexcept {
    if (sv.empty()) return false;
    for (char ch : sv) {
        if (ch < '0' || ch > '9') return false;
    }
    return true;
}

static bool is_valid_int_numeral(std::string_view sv) noexcept {
    if (sv.empty()) return false;
    if (sv[0] == '-') sv.remove_prefix(1);
    return is_valid_uint_digits(sv);
}

static bool is_valid_real_numeral(std::string_view sv) noexcept {
    if (sv.empty()) return false;
    size_t slash = sv.find('/');
    if (slash != std::string_view::npos) {
        if (sv.find('/', slash + 1) != std::string_view::npos) return false;
        return is_valid_int_numeral(sv.substr(0, slash)) &&
               is_valid_int_numeral(sv.substr(slash + 1));
    }
    if (sv[0] == '-') sv.remove_prefix(1);
    size_t dot = sv.find('.');
    if (dot == std::string_view::npos) return is_valid_uint_digits(sv);
    if (sv.find('.', dot + 1) != std::string_view::npos) return false;
    return is_valid_uint_digits(sv.substr(0, dot)) &&
           is_valid_uint_digits(sv.substr(dot + 1));
}

Helix_ast HELIX_API Helix_mk_numeral(Helix_context c, Helix_string numeral, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (!numeral) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "null numeral string"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        Sort* s = get_sort(c, ty);
        if (!s) return nullptr;
        std::string_view sv(numeral);
        if (sv.empty()) {
            ctx->set_error(HELIX_INVALID_ARG, "empty numeral string");
            return nullptr;
        }
        if (s->is_bitvec_sort()) {
            if (!is_valid_int_numeral(sv)) {
                ctx->set_error(HELIX_INVALID_ARG, "invalid bit-vector numeral string");
                return nullptr;
            }
            bool neg = sv[0] == '-';
            BigInt bi(neg ? sv.substr(1) : sv);
            if (neg) bi = -bi;
            return of_ast_ref(ctx->wrap_term(th.bitvec_const(bi, s->bitvec_width())));
        }
        if (s->is_real_sort()) {
            if (!is_valid_real_numeral(sv)) {
                ctx->set_error(HELIX_INVALID_ARG, "invalid real numeral string");
                return nullptr;
            }
            Rational r = Rational::from_string(sv);
            if (!r.is_rational()) {
                ctx->set_error(HELIX_INVALID_ARG, "non-finite real numeral is not allowed");
                return nullptr;
            }
            return of_ast_ref(ctx->wrap_term(th.constant(r, s)));
        }
        if (s->is_fp_sort()) {
            const Sort* rs = s->real_sort();
            uint32_t eb = rs->fp_exp_width();
            uint32_t sb = rs->fp_sig_width();
            if (sv == "NaN" || sv == "nan") return of_ast_ref(ctx->wrap_term(th.fp_nan(eb, sb)));
            if (sv == "+oo" || sv == "+inf" || sv == "+Inf" || sv == "inf" || sv == "Inf") {
                return of_ast_ref(ctx->wrap_term(th.fp_pos_inf(eb, sb)));
            }
            if (sv == "-oo" || sv == "-inf" || sv == "-Inf") {
                return of_ast_ref(ctx->wrap_term(th.fp_neg_inf(eb, sb)));
            }
            if (sv == "+zero") return of_ast_ref(ctx->wrap_term(th.fp_pos_zero(eb, sb)));
            if (sv == "-zero") return of_ast_ref(ctx->wrap_term(th.fp_neg_zero(eb, sb)));
            std::string_view work = sv;
            bool leading_neg = false;
            if (!work.empty() && work[0] == '+') {
                work.remove_prefix(1);
            } else if (!work.empty() && work[0] == '-') {
                leading_neg = true;
            }
            // Support binary exponent notation "<mantissa>p<exp>" (e.g. "1.5p2", "20p-2")
            // as well as decimal scientific notation "<mantissa>e<exp>" (e.g. "1.5e-3").
            size_t p_pos = work.find_first_of("pP");
            size_t e_pos = (p_pos == std::string_view::npos) ? work.find_first_of("eE") : std::string_view::npos;
            Rational r;
            if (p_pos != std::string_view::npos || e_pos != std::string_view::npos) {
                size_t sep = (p_pos != std::string_view::npos) ? p_pos : e_pos;
                bool is_pow2 = (p_pos != std::string_view::npos);
                std::string_view mant = work.substr(0, sep);
                std::string_view exp_sv = work.substr(sep + 1);
                if (!exp_sv.empty() && exp_sv[0] == '+') exp_sv.remove_prefix(1);
                if (!is_valid_real_numeral(mant) || !is_valid_int_numeral(exp_sv)) {
                    ctx->set_error(HELIX_INVALID_ARG, "invalid floating-point numeral string");
                    return nullptr;
                }
                int64_t exp_val = 0;
                try {
                    exp_val = std::stoll(std::string(exp_sv));
                } catch (...) {
                    ctx->set_error(HELIX_INVALID_ARG, "floating-point numeral exponent out of range");
                    return nullptr;
                }
                r = Rational::from_string(mant);
                if (!r.is_rational()) {
                    ctx->set_error(HELIX_INVALID_ARG, "non-finite floating-point numeral string");
                    return nullptr;
                }
                if (r.is_zero()) {
                    return of_ast_ref(ctx->wrap_term(leading_neg ? th.fp_neg_zero(eb, sb) : th.fp_pos_zero(eb, sb)));
                }
                if (is_pow2) {
                    fp::FpValue fv = fp::FpValue::from_rational_pow2(
                        eb, sb, fp::RoundingMode::RNE, r, exp_val);
                    return of_ast_ref(ctx->wrap_term(th.fp_const(fv.as_ieee_bv(), eb, sb)));
                }
                // Decimal scientific notation "<mant>e<exp_val>": avoid signed overflow on INT64_MIN
                // and fast-path format-aware overflow/underflow before constructing 10^|exp_val|.
                uint64_t abs_exp = (exp_val < 0)
                    ? (uint64_t{0} - static_cast<uint64_t>(exp_val))
                    : static_cast<uint64_t>(exp_val);
                int64_t r_log2 = static_cast<int64_t>(mpz_sizeinbase(r.numerator().abs().raw(), 2)) -
                                 static_cast<int64_t>(mpz_sizeinbase(r.denominator().raw(), 2));
                double max_norm_exp = static_cast<double>((eb <= 62) ? ((uint64_t{1} << (eb - 1)) - 1ULL) : UINT64_MAX);
                double min_sub_exp = max_norm_exp + static_cast<double>(sb);
                double approx_log2 = static_cast<double>(exp_val) * 3.321928094887362 + static_cast<double>(r_log2);
                bool neg = r.numerator().signum() < 0;
                if (approx_log2 > max_norm_exp + 16.0 || (exp_val > 0 && abs_exp > 100000)) {
                    return of_ast_ref(ctx->wrap_term(neg ? th.fp_neg_inf(eb, sb) : th.fp_pos_inf(eb, sb)));
                }
                if (approx_log2 < -min_sub_exp - 16.0 || (exp_val < 0 && abs_exp > 100000)) {
                    return of_ast_ref(ctx->wrap_term(neg ? th.fp_neg_zero(eb, sb) : th.fp_pos_zero(eb, sb)));
                }
                BigInt scale = BigInt::pow(BigInt(10), static_cast<uint32_t>(abs_exp));
                if (exp_val > 0) {
                    r = r * Rational::value_of(scale);
                } else if (exp_val < 0) {
                    r = r / Rational::value_of(scale);
                }
            } else {
                if (!is_valid_real_numeral(work)) {
                    ctx->set_error(HELIX_INVALID_ARG, "invalid floating-point numeral string");
                    return nullptr;
                }
                r = Rational::from_string(work);
                if (!r.is_rational()) {
                    ctx->set_error(HELIX_INVALID_ARG, "non-finite floating-point numeral string");
                    return nullptr;
                }
            }
            if (r.is_zero() && leading_neg) {
                return of_ast_ref(ctx->wrap_term(th.fp_neg_zero(eb, sb)));
            }
            fp::FpValue fv = fp::FpValue::from_rational(eb, sb, fp::RoundingMode::RNE, r);
            return of_ast_ref(ctx->wrap_term(th.fp_const(fv.as_ieee_bv(), eb, sb)));
        }
        if (s->is_finite_field_sort()) {
            if (!is_valid_int_numeral(sv)) {
                ctx->set_error(HELIX_INVALID_ARG, "invalid finite-field numeral string");
                return nullptr;
            }
            bool neg = sv[0] == '-';
            BigInt bi(neg ? sv.substr(1) : sv);
            if (neg) bi = -bi;
            return of_ast_ref(ctx->wrap_term(th.ff_const(bi, s->real_sort()->ff_order())));
        }
        if (s->is_int_sort()) {
            if (!is_valid_int_numeral(sv)) {
                ctx->set_error(HELIX_INVALID_ARG, "invalid integer numeral string");
                return nullptr;
            }
            bool neg = sv[0] == '-';
            BigInt bi(neg ? sv.substr(1) : sv);
            if (neg) bi = -bi;
            return of_ast_ref(ctx->wrap_term(th.numeral(bi, s)));
        }
        ctx->set_error(HELIX_SORT_ERROR, "unsupported sort for numeral");
        return nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_real(Helix_context c, int num, int den) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (den == 0) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "zero denominator"); return nullptr; }
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        return of_ast_ref(ctx->wrap_term(th.constant(Rational::value_of(num, den), th.real_sort())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_int(Helix_context c, int v, Helix_sort ty) {
    return Helix_mk_int64(c, static_cast<int64_t>(v), ty);
}

Helix_ast HELIX_API Helix_mk_unsigned_int(Helix_context c, unsigned v, Helix_sort ty) {
    return Helix_mk_unsigned_int64(c, static_cast<uint64_t>(v), ty);
}

Helix_ast HELIX_API Helix_mk_int64(Helix_context c, int64_t v, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        Sort* s = get_sort(c, ty);
        if (!s) return nullptr;
        if (s->is_bitvec_sort()) {
            return of_ast_ref(ctx->wrap_term(th.bitvec_const(BigInt(v), s->bitvec_width())));
        }
        if (s->is_finite_field_sort()) {
            return of_ast_ref(ctx->wrap_term(th.ff_const(BigInt(v), s->real_sort()->ff_order())));
        }
        if (s->is_int_sort()) {
            return of_ast_ref(ctx->wrap_term(th.numeral(v, s)));
        }
        if (s->is_real_sort()) {
            return of_ast_ref(ctx->wrap_term(th.constant(Rational::value_of(v, 1), s)));
        }
        if (s->is_fp_sort()) {
            const Sort* rs = s->real_sort();
            fp::FpValue fv = fp::FpValue::from_rational(
                rs->fp_exp_width(), rs->fp_sig_width(), fp::RoundingMode::RNE, Rational::value_of(v, 1));
            return of_ast_ref(ctx->wrap_term(th.fp_const(fv.as_ieee_bv(), fv.eb(), fv.sb())));
        }
        ctx->set_error(HELIX_SORT_ERROR, "unsupported sort for int64 numeral");
        return nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_unsigned_int64(Helix_context c, uint64_t v, Helix_sort ty) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        auto* ctx = to_ctx(c);
        Theory& th = ctx->theory();
        Sort* s = get_sort(c, ty);
        if (!s) return nullptr;
        BigInt bi(v);
        if (s->is_bitvec_sort()) {
            return of_ast_ref(ctx->wrap_term(th.bitvec_const(bi, s->bitvec_width())));
        }
        if (s->is_finite_field_sort()) {
            return of_ast_ref(ctx->wrap_term(th.ff_const(bi, s->real_sort()->ff_order())));
        }
        if (s->is_int_sort()) {
            return of_ast_ref(ctx->wrap_term(th.numeral(bi, s)));
        }
        if (s->is_real_sort()) {
            return of_ast_ref(ctx->wrap_term(th.constant(Rational::value_of(bi), s)));
        }
        if (s->is_fp_sort()) {
            const Sort* rs = s->real_sort();
            fp::FpValue fv = fp::FpValue::from_rational(
                rs->fp_exp_width(), rs->fp_sig_width(), fp::RoundingMode::RNE, Rational::value_of(bi));
            return of_ast_ref(ctx->wrap_term(th.fp_const(fv.as_ieee_bv(), fv.eb(), fv.sb())));
        }
        ctx->set_error(HELIX_SORT_ERROR, "unsupported sort for uint64 numeral");
        return nullptr;
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_mk_bv_numeral(Helix_context c, unsigned sz, bool const* bits) {
    HELIX_RESET_ERR_RET(c, nullptr);
    if (sz == 0 || !bits) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "invalid bv numeral bits"); return nullptr; }
    HELIX_API_TRY
        BigInt val(0);
        // Z3 convention: bits[0] is least significant bit.
        for (unsigned i = sz; i > 0; --i) {
            val = val << 1;
            if (bits[i - 1]) val += BigInt(1);
        }
        return of_ast_ref(to_ctx(c)->wrap_term(to_ctx(c)->theory().bitvec_const(val, sz)));
    HELIX_API_CATCH(c, nullptr)
}

Helix_string HELIX_API Helix_get_numeral_string(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, "");
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return "";
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t->is_constant()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a numeral");
            return "";
        }
        auto* ct = t->as_const();
        if (ct->is_string()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a numeral");
            return "";
        }
        if (ct->is_bitvec() || ct->is_finite_field()) return to_ctx(c)->mk_external_string(ct->as_bigint().to_string());
        if (ct->is_fp()) return to_ctx(c)->mk_external_string(ct->to_string());
        return to_ctx(c)->mk_external_string(ct->rational().to_string());
    HELIX_API_CATCH(c, "")
}

Helix_string HELIX_API Helix_get_numeral_decimal_string(Helix_context c, Helix_ast a,
                                                      unsigned precision) {
    HELIX_RESET_ERR_RET(c, "");
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return "";
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t->is_constant() || t->as_const()->is_string()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a numeral");
            return "";
        }
        auto* ct = t->as_const();
        if (ct->is_bitvec() || ct->is_finite_field()) {
            return to_ctx(c)->mk_external_string(ct->as_bigint().to_string());
        }
        if (ct->is_fp()) {
            return to_ctx(c)->mk_external_string(ct->to_string());
        }
        Rational r = ct->rational();
        if (r.is_integral()) {
            return to_ctx(c)->mk_external_string(r.numerator().to_string());
        }
        bool neg = r.numerator().signum() < 0;
        BigInt num = neg ? -r.numerator() : r.numerator();
        BigInt den = r.denominator();
        BigInt int_part = BigInt::smt_div(num, den);
        BigInt rem = BigInt::smt_mod(num, den);
        std::string out;
        if (neg) out.push_back('-');
        out += int_part.to_string();
        if (!rem.is_zero()) {
            if (precision == 0) {
                out.push_back('?');
            } else {
                out.push_back('.');
                BigInt ten(10);
                for (unsigned i = 0; i < precision && !rem.is_zero(); ++i) {
                    rem = rem * ten;
                    BigInt dig = BigInt::smt_div(rem, den);
                    rem = BigInt::smt_mod(rem, den);
                    out += dig.to_string();
                }
                if (!rem.is_zero()) out.push_back('?');
            }
        }
        return to_ctx(c)->mk_external_string(std::move(out));
    HELIX_API_CATCH(c, "")
}

Helix_string HELIX_API Helix_get_numeral_binary_string(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, "");
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return "";
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t->is_constant() || t->as_const()->is_string() ||
            (!(t->as_const()->is_bitvec() || t->as_const()->is_finite_field()) &&
             !t->as_const()->rational().is_integral())) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not an integral numeral");
            return "";
        }
        BigInt bi = t->as_const()->as_bigint();
        if (bi.signum() < 0) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "negative numeral has no unsigned binary representation");
            return "";
        }
        return to_ctx(c)->mk_external_string(bi.to_string(2));
    HELIX_API_CATCH(c, "")
}

double HELIX_API Helix_get_numeral_double(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, 0.0);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return 0.0;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t->is_constant() || t->as_const()->is_string()) {
            to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a numeral");
            return 0.0;
        }
        if (t->as_const()->is_fp()) {
            const Sort* s = t->sort()->real_sort();
            fp::FpValue src(s->fp_exp_width(), s->fp_sig_width(), t->as_const()->as_bigint());
            fp::FpValue d = fp::FpValue::from_fp(11, 53, fp::RoundingMode::RNE, src);
            uint64_t bits = d.as_ieee_bv().to_u64();
            double out = 0.0;
            std::memcpy(&out, &bits, sizeof(out));
            return out;
        }
        if (t->as_const()->is_finite_field()) {
            return Rational::value_of(t->as_const()->as_bigint()).to_double();
        }
        return t->as_const()->rational().to_double();
    HELIX_API_CATCH(c, 0.0)
}

bool HELIX_API Helix_get_numeral_int(Helix_context c, Helix_ast a, int* i) {
    HELIX_RESET_ERR_RET(c, false);
    if (!i) return false;
    int64_t v = 0;
    if (!extract_i64(c, a, v)) return false;
    if (v < INT_MIN || v > INT_MAX) return false;
    *i = static_cast<int>(v);
    return true;
}

bool HELIX_API Helix_get_numeral_uint(Helix_context c, Helix_ast a, unsigned* u) {
    HELIX_RESET_ERR_RET(c, false);
    if (!u) return false;
    uint64_t v = 0;
    if (!extract_u64(c, a, v)) return false;
    if (v > UINT_MAX) return false;
    *u = static_cast<unsigned>(v);
    return true;
}

bool HELIX_API Helix_get_numeral_int64(Helix_context c, Helix_ast a, int64_t* i) {
    HELIX_RESET_ERR_RET(c, false);
    if (!i) return false;
    return extract_i64(c, a, *i);
}

bool HELIX_API Helix_get_numeral_uint64(Helix_context c, Helix_ast a, uint64_t* u) {
    HELIX_RESET_ERR_RET(c, false);
    if (!u) return false;
    return extract_u64(c, a, *u);
}

Helix_ast HELIX_API Helix_get_numerator(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t->is_constant() || t->as_const()->is_string()) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a numeral"); return nullptr; }
        Theory& th = to_ctx(c)->theory();
        return of_ast_ref(to_ctx(c)->wrap_term(th.numeral(t->as_const()->rational().numerator(), th.int_sort())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_ast HELIX_API Helix_get_denominator(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, nullptr);
    HELIX_API_TRY
        Term* t = get_term(c, a);
        if (!t) return nullptr;
        while (t->is_annotated()) t = t->as_annot()->subterm();
        if (!t->is_constant() || t->as_const()->is_string()) { to_ctx(c)->set_error(HELIX_INVALID_ARG, "AST is not a numeral"); return nullptr; }
        Theory& th = to_ctx(c)->theory();
        return of_ast_ref(to_ctx(c)->wrap_term(th.numeral(t->as_const()->rational().denominator(), th.int_sort())));
    HELIX_API_CATCH(c, nullptr)
}

Helix_lbool HELIX_API Helix_get_bool_value(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, HELIX_L_UNDEF);
    Term* t = get_term(c, a);
    if (!t) return HELIX_L_UNDEF;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    Theory& th = to_ctx(c)->theory();
    if (t == th.true_term()) return HELIX_L_TRUE;
    if (t == th.false_term()) return HELIX_L_FALSE;
    return HELIX_L_UNDEF;
}

bool HELIX_API Helix_is_numeral_ast(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::Term) return false;
    Term* t = to_ast_ref(a)->term;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t && t->is_constant() && !t->as_const()->is_string();
}

bool is_numeral_term(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t && t->is_constant() && !t->as_const()->is_string();
}

bool HELIX_API Helix_is_app(Helix_context c, Helix_ast a) {
    HELIX_RESET_ERR_RET(c, false);
    if (!a || to_ast_ref(a)->kind != ast_kind_tag::Term) return false;
    Term* t = to_ast_ref(a)->term;
    return t && (t->is_application() || is_numeral_term(t));
}

bool HELIX_API Helix_is_eq_ast(Helix_context c, Helix_ast t1, Helix_ast t2) {
    HELIX_RESET_ERR_RET(c, false);
    if (t1 == t2) return true;
    if (!t1 || !t2) return false;
    ast_ref* r1 = to_ast_ref(t1);
    ast_ref* r2 = to_ast_ref(t2);
    if (r1->kind != r2->kind) return false;
    if (r1->kind == ast_kind_tag::Term) return r1->term == r2->term;
    if (r1->kind == ast_kind_tag::Sort) return r1->sort == r2->sort;
    if (r1->kind == ast_kind_tag::FuncDecl) return r1->fun == r2->fun;
    return r1->pattern_terms == r2->pattern_terms;
}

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
        case TermKind::Constant: return HELIX_NUMERAL_AST;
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
                                : (s->is_real_sort() ? "Real" : "Int"));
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
