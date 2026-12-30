#include "api/api_ast_internal.hpp"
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
#include <vector>

namespace {

using namespace helix;
using namespace helix::api;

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
    return t && (t->is_application() || (t->is_constant() && !t->as_const()->is_string()));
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

} // extern "C"
