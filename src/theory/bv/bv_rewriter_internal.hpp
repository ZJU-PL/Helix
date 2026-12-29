#pragma once

#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"

#include <cstdint>
#include <string_view>
#include <vector>

namespace helix::bv::rewriter_detail {

// Defined in bv_rewriter.cpp
const BigInt& cached_pow2(uint32_t w);
const BigInt& cached_all1(uint32_t w);
int check_bv_ring_eq(Term* a, Term* b, uint32_t w);
Term* try_merge_disjoint_concat(Theory& th, const std::vector<Term*>& flat, uint32_t w);
bool are_bv_provably_distinct(Term* a, Term* b);

inline BigInt bv_mask(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt res;
    mpz_fdiv_r_2exp(res.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return res;
}

inline BigInt bv_signed(const BigInt& u, uint32_t w) {
    if (w == 0) return BigInt(0);
    if (mpz_tstbit(u.raw(), static_cast<mp_bitcnt_t>(w - 1)) == 0) return u;
    return u - cached_pow2(w);
}

inline bool is_bv_zero(const Term* t) {
    return t->is_constant() && t->sort()->is_bitvec_sort() &&
           t->as_const()->rational().numerator().is_zero();
}

inline bool is_bv_one(const Term* t) {
    return t->is_constant() && t->sort()->is_bitvec_sort() &&
           mpz_cmp_ui(t->as_const()->rational().numerator().raw(), 1) == 0;
}

inline bool is_bv_all1(const Term* t) {
    if (!t->is_constant() || !t->sort()->is_bitvec_sort()) return false;
    uint32_t w = t->sort()->bitvec_width();
    const BigInt num = t->as_const()->rational().numerator();
    const mpz_t& v = num.raw();
    return mpz_sgn(v) > 0 && mpz_popcount(v) == static_cast<mp_bitcnt_t>(w) &&
           mpz_sizeinbase(v, 2) == w;
}

inline bool is_bv_pow2(const Term* t, uint32_t& out_k) {
    if (!t->is_constant() || !t->sort()->is_bitvec_sort()) return false;
    const BigInt num = t->as_const()->rational().numerator();
    const mpz_t& v = num.raw();
    if (mpz_sgn(v) <= 0 || mpz_popcount(v) != 1) return false;
    mp_bitcnt_t k = mpz_scan1(v, 0);
    if (k >= t->sort()->bitvec_width()) return false;
    out_k = static_cast<uint32_t>(k);
    return true;
}

inline bool is_bv_not_of(const Term* a, const Term* b) {
    if (a->is_application() && a->as_app()->function()->name() == smtlib::BVNOT &&
        a->as_app()->num_params() == 1 && a->as_app()->param(0) == b) return true;
    if (b->is_application() && b->as_app()->function()->name() == smtlib::BVNOT &&
        b->as_app()->num_params() == 1 && b->as_app()->param(0) == a) return true;
    return false;
}

inline bool is_bool_not_of(const Term* a, const Term* b) {
    if (a->is_application() && a->as_app()->function()->name() == smtlib::NOT &&
        a->as_app()->num_params() == 1 && a->as_app()->param(0) == b) return true;
    if (b->is_application() && b->as_app()->function()->name() == smtlib::NOT &&
        b->as_app()->num_params() == 1 && b->as_app()->param(0) == a) return true;
    return false;
}

inline bool is_const_var(const Term* t) {
    return t->is_application() && t->as_app()->num_params() == 0 &&
           t->as_app()->function()->is_uninterpreted() && !t->as_app()->function()->is_defined();
}

inline bool constants_equal(const Term* a, const Term* b) {
    if (a == b) return true;
    if (!a || !b) return false;
    fp::RoundingMode r1, r2;
    if (Theory::is_rm_const(a, &r1) && Theory::is_rm_const(b, &r2)) {
        return r1 == r2;
    }
    if (!a->is_constant() || !b->is_constant()) return false;
    const auto* ca = a->as_const();
    const auto* cb = b->as_const();
    if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
        return ca->rational() == cb->rational();
    }
    if (a->sort()->is_bitvec_sort() && b->sort()->is_bitvec_sort() &&
        a->sort()->bitvec_width() == b->sort()->bitvec_width()) {
        return ca->rational() == cb->rational();
    }
    if (a->sort()->is_fp_sort() && b->sort()->is_fp_sort() &&
        a->sort()->equals_sort(b->sort())) {
        return ca->rational() == cb->rational();
    }
    return false;
}

inline Term* mk_bvneg_term(Theory& th, Sort* rs, uint32_t w, Term* x) {
    const BigInt& mod = cached_pow2(w);
    auto bv_val = [](Term* t) { return t->as_const()->rational().numerator(); };
    if (x->is_constant()) return th.bitvec_const(bv_mask(mod - bv_val(x), w), w);
    if (x->is_application() && x->as_app()->num_params() == 1) {
        std::string_view xn = x->as_app()->function()->name();
        if (xn == smtlib::BVNEG) return x->as_app()->param(0);
        if (xn == smtlib::BVNOT && w >= 2) {
            Term* inner = x->as_app()->param(0);
            if (inner->is_constant()) return th.bitvec_const(bv_mask(bv_val(inner) + BigInt(1), w), w);
            Sort* s2[2] = {rs, rs};
            return th.term(th.get_function(smtlib::BVADD, s2), th.bitvec_const(BigInt(1), w), inner);
        }
    }
    Sort* s1[1] = {rs};
    return th.term(th.get_function(smtlib::BVNEG, s1), x);
}

} // namespace helix::bv::rewriter_detail
