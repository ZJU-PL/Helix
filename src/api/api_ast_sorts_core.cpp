#include "api/api_ast_internal.hpp"
#include "logic/term_utils.hpp"

#include <string>
#include <unordered_map>
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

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
    if (n == smtlib::UBV_TO_INT || n == smtlib::BV2NAT || n == "bv2int") return HELIX_OP_BV2INT;
    if (n == smtlib::SBV_TO_INT) return HELIX_OP_SBV2INT;
    if (n == smtlib::INT_TO_BV || n == smtlib::NAT2BV || n == "int2bv") return HELIX_OP_INT2BV;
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
    // Special relations
    if (f->is_special_relation()) {
        switch (Theory::special_relation_kind(f)) {
            case Theory::SpecialRelationKind::LinearOrder: return HELIX_OP_SPECIAL_RELATION_LO;
            case Theory::SpecialRelationKind::PartialOrder: return HELIX_OP_SPECIAL_RELATION_PO;
            case Theory::SpecialRelationKind::PiecewiseLinearOrder: return HELIX_OP_SPECIAL_RELATION_PLO;
            case Theory::SpecialRelationKind::TreeOrder: return HELIX_OP_SPECIAL_RELATION_TO;
            case Theory::SpecialRelationKind::TransitiveClosure: return HELIX_OP_SPECIAL_RELATION_TC;
            default: break;
        }
    }
    return HELIX_OP_INTERNAL;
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

} // extern "C"
