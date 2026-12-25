#include "chc/chc_bv_encoding.hpp"

#include "chc/chc_verifier.hpp"
#include "convert/bv_to_int.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cmath>
#include <unordered_set>

namespace helix::chc {

namespace {

uint32_t bigint_bit_length(const BigInt& v) {
    BigInt x = v.is_negative() ? -v : v;
    if (x.is_zero()) return 1;
    uint32_t bits = 0;
    BigInt p(1);
    while (p <= x) {
        p = p + p;
        ++bits;
        if (bits >= 1024) break;
    }
    return bits;
}

BigInt to_signed_bigint(const BigInt& u, uint32_t w) {
    BigInt half = BigInt::pow2(w - 1);
    BigInt mod = BigInt::pow2(w);
    BigInt r = BigInt::smt_mod(u, mod);
    return (r >= half) ? (r - mod) : r;
}

BigInt bitwise_big(const BigInt& a, const BigInt& b, uint32_t w, int mode) {
    // mode: 0 = AND, 1 = OR, 2 = XOR
    BigInt res(0);
    for (uint32_t i = 0; i < w; ++i) {
        bool ba = a.test_bit(i);
        bool bb = b.test_bit(i);
        bool r = (mode == 0) ? (ba && bb) : ((mode == 1) ? (ba || bb) : (ba != bb));
        if (r) res = res + BigInt::pow2(i);
    }
    return res;
}

// Per-clause word-level BV -> Int translator
class ClauseBvEncoder {
public:
    ClauseBvEncoder(Theory& th, uint32_t cid, std::vector<BvOpSite>& sites, bool& has_uf)
        : th_(th), int_s_(th.int_sort()), cid_(cid), sites_(sites), has_uf_(has_uf) {}

    Sort* lift_sort(Sort* s) {
        Sort* rs = s->real_sort();
        if (rs->is_bitvec_sort()) return int_s_;
        if (rs->is_array_sort()) {
            return th_.get_array_sort(lift_sort(rs->args()[0]), lift_sort(rs->args()[1]));
        }
        return rs;
    }

    Term* mk_pow2(uint32_t w) { return th_.numeral(BigInt::pow2(w), int_s_); }

    void add_range(Term* x, uint32_t w) {
        if (!x || x->is_constant()) return;
        if (!bounded_.insert(x).second) return;
        Sort* i2[2] = {int_s_, int_s_};
        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), x));
        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), x, mk_pow2(w)));
    }

    // Introduce a fresh Int variable equal to (ite cond then_t else_t) without term-level ITEs,
    // which keeps all generated Int formulas flat QF_LIA for clean proof-based interpolation.
    Term* mk_ite_var(Term* cond, Term* then_t, Term* else_t, std::optional<uint32_t> range_w = std::nullopt) {
        if (cond == th_.true_term()) return then_t;
        if (cond == th_.false_term()) return else_t;
        if (then_t == else_t) return then_t;
        TermVariable* v = th_.create_fresh_term_variable("bvt", int_s_);
        if (range_w.has_value()) add_range(v, *range_w);
        axioms_.push_back(th_.mk_implies(cond, th_.mk_eq(v, then_t)));
        axioms_.push_back(th_.mk_implies(th_.mk_not(cond), th_.mk_eq(v, else_t)));
        return v;
    }

    Term* to_sint(Term* u, uint32_t w) {
        if (u->is_constant()) {
            return th_.numeral(to_signed_bigint(u->as_const()->as_bigint(), w), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        Term* half = mk_pow2(w - 1);
        Term* mod = mk_pow2(w);
        return mk_ite_var(
            th_.term(th_.get_function(smtlib::LT, i2), u, half),
            u,
            th_.term(th_.get_function(smtlib::MINUS, i2), u, mod));
    }

    Term* encode_signed_cmp(std::string_view cmp, Term* a, Term* b, uint32_t w) {
        Sort* i2[2] = {int_s_, int_s_};
        FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* gt_f = th_.get_function(smtlib::GT, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);
        BigInt half_v = BigInt::pow2(w - 1);
        Term* half = th_.numeral(half_v, int_s_);

        // Fast direct QF_LIA encoding when RHS is a constant (no fresh vars, minimal branches)
        if (b->is_constant() && !a->is_constant()) {
            BigInt ku = b->as_const()->as_bigint();
            bool k_nonneg = (ku < half_v);
            if (cmp == smtlib::BVSLE) {
                return k_nonneg
                           ? th_.mk_or(th_.term(leq_f, a, b), th_.term(geq_f, a, half))
                           : th_.mk_and(th_.term(geq_f, a, half), th_.term(leq_f, a, b));
            }
            if (cmp == smtlib::BVSLT) {
                return k_nonneg
                           ? th_.mk_or(th_.term(lt_f, a, b), th_.term(geq_f, a, half))
                           : th_.mk_and(th_.term(geq_f, a, half), th_.term(lt_f, a, b));
            }
            if (cmp == smtlib::BVSGT) {
                return k_nonneg
                           ? th_.mk_and(th_.term(gt_f, a, b), th_.term(lt_f, a, half))
                           : th_.mk_or(th_.term(lt_f, a, half), th_.term(gt_f, a, b));
            }
            if (cmp == smtlib::BVSGE) {
                return k_nonneg
                           ? th_.mk_and(th_.term(geq_f, a, b), th_.term(lt_f, a, half))
                           : th_.mk_or(th_.term(lt_f, a, half), th_.term(geq_f, a, b));
            }
        }
        // Symmetric case when LHS is a constant
        if (a->is_constant() && !b->is_constant()) {
            if (cmp == smtlib::BVSLE) return encode_signed_cmp(smtlib::BVSGE, b, a, w);
            if (cmp == smtlib::BVSLT) return encode_signed_cmp(smtlib::BVSGT, b, a, w);
            if (cmp == smtlib::BVSGT) return encode_signed_cmp(smtlib::BVSLT, b, a, w);
            if (cmp == smtlib::BVSGE) return encode_signed_cmp(smtlib::BVSLE, b, a, w);
        }
        Term* sa = to_sint(a, w);
        Term* sb = to_sint(b, w);
        if (cmp == smtlib::BVSLT) return th_.term(lt_f, sa, sb);
        if (cmp == smtlib::BVSLE) return th_.term(leq_f, sa, sb);
        if (cmp == smtlib::BVSGT) return th_.term(gt_f, sa, sb);
        return th_.term(geq_f, sa, sb);
    }

    Term* linear_mod_pow2(Term* expr, uint32_t w) {
        if (w == 0) return th_.numeral(0, int_s_);
        if (expr->is_constant()) {
            return th_.numeral(BigInt::smt_mod(expr->as_const()->as_bigint(), BigInt::pow2(w)), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        TermVariable* r = th_.create_fresh_term_variable("bmr", int_s_);
        TermVariable* q = th_.create_fresh_term_variable("bmq", int_s_);
        add_range(r, w);
        Term* qm = th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(w));
        axioms_.push_back(th_.mk_eq(expr, th_.term(th_.get_function(smtlib::PLUS, i2), qm, r)));
        return r;
    }

    Term* mk_uf_bv_op(std::string_view op, uint32_t w, Term* a, Term* b, Term* orig_bv) {
        // Constant fold if both args are constants!
        if (a->is_constant() && b->is_constant()) {
            BigInt rv;
            if (ChcBvEncoding::eval_concrete_bv_op(
                    op, w, a->as_const()->as_bigint(), b->as_const()->as_bigint(), rv)) {
                return th_.numeral(rv, int_s_);
            }
        }
        // Exact QF_LIA lowering for common `bvand` constant masks (zero UF abstraction!):
        //  - mask == 2^k - 1  => bvand(x, mask) == x mod 2^k
        //  - mask == 2^w - 2^k => bvand(x, mask) == 2^k * (x div 2^k)
        if (op == smtlib::BVAND && (a->is_constant() || b->is_constant())) {
            Term* var_arg = b->is_constant() ? a : b;
            BigInt mask = (b->is_constant() ? b : a)->as_const()->as_bigint();
            BigInt full = BigInt::pow2(w) - BigInt(1);
            if (mask.is_zero()) return th_.numeral(0, int_s_);
            if (mask == full) return var_arg;
            // Check low-k-ones mask: mask == 2^k - 1
            for (uint32_t k = 1; k < w; ++k) {
                if (mask == BigInt::pow2(k) - BigInt(1)) {
                    return linear_mod_pow2(var_arg, k);
                }
            }
            // Check high-(w-k)-ones alignment mask: mask == 2^w - 2^k
            for (uint32_t k = 1; k < w; ++k) {
                if (mask == BigInt::pow2(w) - BigInt::pow2(k)) {
                    Sort* i2_loc[2] = {int_s_, int_s_};
                    TermVariable* r = th_.create_fresh_term_variable("bamr", int_s_);
                    TermVariable* q = th_.create_fresh_term_variable("bamq", int_s_);
                    add_range(r, k);
                    Term* hi = th_.term(th_.get_function(smtlib::MUL, i2_loc), q, mk_pow2(k));
                    axioms_.push_back(th_.mk_eq(var_arg, th_.term(th_.get_function(smtlib::PLUS, i2_loc), hi, r)));
                    add_range(hi, w);
                    return hi;
                }
            }
            // Exact low-bit QF_LIA lowering for any small constant mask (e.g. mask = 5 on 32/64-bit BV!):
            // only the low `mbits` (<= 8) bits of `var_arg` affect `bvand(var_arg, mask)`.
            uint32_t mbits = bigint_bit_length(mask);
            if (mbits <= 8 && mbits <= w) {
                Sort* i2_loc[2] = {int_s_, int_s_};
                Term* lo = (mbits == w) ? var_arg : linear_mod_pow2(var_arg, mbits);
                Term* zero_t = th_.numeral(0, int_s_);
                Term* lo_sum = zero_t;
                Term* res_sum = zero_t;
                bool any_res = false;
                for (uint32_t bi = 0; bi < mbits; ++bi) {
                    TermVariable* bv = th_.create_fresh_term_variable("bmb", th_.bool_sort());
                    Term* term_b = mk_ite_var(bv, mk_pow2(bi), zero_t);
                    lo_sum = (bi == 0) ? term_b : th_.term(th_.get_function(smtlib::PLUS, i2_loc), lo_sum, term_b);
                    if (mask.test_bit(bi)) {
                        res_sum = !any_res ? term_b : th_.term(th_.get_function(smtlib::PLUS, i2_loc), res_sum, term_b);
                        any_res = true;
                    }
                }
                axioms_.push_back(th_.mk_eq(lo, lo_sum));
                return res_sum;
            }
        }
        has_uf_ = true;
        Sort* i2[2] = {int_s_, int_s_};
        std::string uname = "@chc_bv_" + std::string(op) + "_" + std::to_string(w);
        FunctionSymbol* uf = th_.get_or_create_instantiated_fun(
            uname, {}, i2, int_s_,
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        Term* res = th_.term(uf, a, b);
        add_range(res, w);

        // Emit sound linear base axioms to sharpen abstraction immediately!
        Term* zero = th_.numeral(0, int_s_);
        Term* one = th_.numeral(1, int_s_);
        Term* maxv = th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);

        if (op == smtlib::BVAND) {
            axioms_.push_back(th_.term(leq_f, res, a));
            axioms_.push_back(th_.term(leq_f, res, b));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, maxv), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, maxv), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, b), th_.mk_eq(res, a)));
            // Constant mask low-zero-bits divisibility axiom (e.g. bvand(x, 14) is always even!)
            auto add_mask_axioms = [&](const BigInt& mask) {
                if (mask.is_zero()) {
                    axioms_.push_back(th_.mk_eq(res, zero));
                    return;
                }
                uint32_t tz = 0;
                while (tz < w && !mask.test_bit(tz)) ++tz;
                if (tz > 0) {
                    TermVariable* k = th_.create_fresh_term_variable("mk", int_s_);
                    axioms_.push_back(th_.mk_eq(
                        res, th_.term(th_.get_function(smtlib::MUL, i2), k, mk_pow2(tz))));
                }
            };
            if (b->is_constant()) add_mask_axioms(b->as_const()->as_bigint());
            else if (a->is_constant()) add_mask_axioms(a->as_const()->as_bigint());
        } else if (op == smtlib::BVOR) {
            axioms_.push_back(th_.term(leq_f, a, res));
            axioms_.push_back(th_.term(leq_f, b, res));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, b), th_.mk_eq(res, a)));
        } else if (op == smtlib::BVXOR) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, b), th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVMUL) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, one), th_.mk_eq(res, b)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, one), th_.mk_eq(res, a)));
        } else if (op == smtlib::BVSHL) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.mk_implies(th_.term(geq_f, b, th_.numeral(static_cast<int64_t>(w), int_s_)),
                                             th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVLSHR) {
            axioms_.push_back(th_.term(leq_f, res, a));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.term(geq_f, b, th_.numeral(static_cast<int64_t>(w), int_s_)),
                                             th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVASHR) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(a, zero), th_.mk_eq(res, zero)));
        } else if (op == smtlib::BVUDIV) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, maxv)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, one), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.term(geq_f, b, one), th_.term(leq_f, res, a)));
        } else if (op == smtlib::BVUREM) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, zero), th_.mk_eq(res, a)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(b, one), th_.mk_eq(res, zero)));
            axioms_.push_back(th_.term(leq_f, res, a));
        }

        sites_.push_back(BvOpSite{cid_, std::string(op), w, a, b, res, orig_bv, 0});
        return res;
    }

    Term* encode_var(TermVariable* v) {
        if (auto it = var_map_.find(v); it != var_map_.end()) return it->second;
        Sort* rs = v->sort()->real_sort();
        if (rs->is_bitvec_sort()) {
            TermVariable* iv = th_.create_fresh_term_variable("bvi", int_s_);
            var_map_[v] = iv;
            add_range(iv, rs->bitvec_width());
            return iv;
        }
        if (sort_has_bv_rec(rs)) {
            TermVariable* lv = th_.create_fresh_term_variable("bva", lift_sort(rs));
            var_map_[v] = lv;
            return lv;
        }
        var_map_[v] = v;
        return v;
    }

    Term* encode_bv_to_uint(Term* t) {
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;
        const uint32_t w = t->sort()->real_sort()->bitvec_width();
        Sort* i2[2] = {int_s_, int_s_};
        Term* res = nullptr;

        if (t->is_constant() && t->as_const()->is_bitvec()) {
            res = th_.numeral(t->as_const()->as_bigint(), int_s_);
        } else if (t->is_variable()) {
            res = encode_var(t->as_var());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            auto ps = app->parameters();

            if (fn == smtlib::ITE && ps.size() == 3) {
                res = mk_ite_var(encode_term(ps[0]), encode_bv_to_uint(ps[1]), encode_bv_to_uint(ps[2]), w);
            } else if ((fn == smtlib::INT_TO_BV || fn == smtlib::NAT2BV || fn == "int2bv") && ps.size() == 1) {
                res = linear_mod_pow2(encode_term(ps[0]), w);
            } else if (fn == smtlib::BVADD && ps.size() >= 2) {
                Term* acc = encode_bv_to_uint(ps[0]);
                Term* mod = mk_pow2(w);
                for (size_t i = 1; i < ps.size(); ++i) {
                    Term* b = encode_bv_to_uint(ps[i]);
                    if (acc->is_constant() && b->is_constant()) {
                        acc = th_.numeral(BigInt::smt_mod(acc->as_const()->as_bigint() + b->as_const()->as_bigint(),
                                                          BigInt::pow2(w)), int_s_);
                    } else {
                        Term* sum = th_.term(th_.get_function(smtlib::PLUS, i2), acc, b);
                        acc = mk_ite_var(
                            th_.term(th_.get_function(smtlib::LT, i2), sum, mod),
                            sum,
                            th_.term(th_.get_function(smtlib::MINUS, i2), sum, mod), w);
                    }
                }
                res = acc;
            } else if (fn == smtlib::BVSUB && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (a->is_constant() && b->is_constant()) {
                    res = th_.numeral(BigInt::smt_mod(a->as_const()->as_bigint() - b->as_const()->as_bigint(),
                                                      BigInt::pow2(w)), int_s_);
                } else {
                    Term* diff = th_.term(th_.get_function(smtlib::MINUS, i2), a, b);
                    Term* mod = mk_pow2(w);
                    res = mk_ite_var(
                        th_.term(th_.get_function(smtlib::GEQ, i2), a, b),
                        diff,
                        th_.term(th_.get_function(smtlib::PLUS, i2), diff, mod), w);
                }
            } else if (fn == smtlib::BVNEG && ps.size() == 1) {
                Term* a = encode_bv_to_uint(ps[0]);
                if (a->is_constant()) {
                    res = th_.numeral(BigInt::smt_mod(-a->as_const()->as_bigint(), BigInt::pow2(w)), int_s_);
                } else {
                    Term* zero = th_.numeral(0, int_s_);
                    res = mk_ite_var(th_.mk_eq(a, zero), zero,
                                     th_.term(th_.get_function(smtlib::MINUS, i2), mk_pow2(w), a), w);
                }
            } else if (fn == smtlib::BVNOT && ps.size() == 1) {
                Term* a = encode_bv_to_uint(ps[0]);
                BigInt maxv = BigInt::pow2(w) - BigInt(1);
                if (a->is_constant()) {
                    res = th_.numeral(maxv - a->as_const()->as_bigint(), int_s_);
                } else {
                    res = th_.term(th_.get_function(smtlib::MINUS, i2), th_.numeral(maxv, int_s_), a);
                }
            } else if (fn == smtlib::BVMUL && ps.size() >= 2) {
                Term* acc = encode_bv_to_uint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    Term* b = encode_bv_to_uint(ps[i]);
                    if (acc->is_constant() && b->is_constant()) {
                        acc = th_.numeral(BigInt::smt_mod(acc->as_const()->as_bigint() * b->as_const()->as_bigint(),
                                                          BigInt::pow2(w)), int_s_);
                    } else if (acc->is_constant() || b->is_constant()) {
                        acc = linear_mod_pow2(th_.term(th_.get_function(smtlib::MUL, i2), acc, b), w);
                    } else {
                        acc = mk_uf_bv_op(smtlib::BVMUL, w, acc, b, t);
                    }
                }
                res = acc;
            } else if (fn == smtlib::ZERO_EXTEND && ps.size() == 1) {
                res = encode_bv_to_uint(ps[0]);
            } else if (fn == smtlib::SIGN_EXTEND && ps.size() == 1) {
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_uint(ps[0]);
                if (w == ow) {
                    res = a;
                } else if (a->is_constant()) {
                    BigInt v = a->as_const()->as_bigint();
                    if (v >= BigInt::pow2(ow - 1)) v = v + (BigInt::pow2(w) - BigInt::pow2(ow));
                    res = th_.numeral(v, int_s_);
                } else {
                    BigInt delta = BigInt::pow2(w) - BigInt::pow2(ow);
                    res = mk_ite_var(
                        th_.term(th_.get_function(smtlib::LT, i2), a, mk_pow2(ow - 1)),
                        a,
                        th_.term(th_.get_function(smtlib::PLUS, i2), a, th_.numeral(delta, int_s_)), w);
                }
            } else if (fn == smtlib::CONCAT && ps.size() >= 2) {
                Term* acc = encode_bv_to_uint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    uint32_t bw = ps[i]->sort()->real_sort()->bitvec_width();
                    Term* b = encode_bv_to_uint(ps[i]);
                    Term* shifted = th_.term(th_.get_function(smtlib::MUL, i2), acc, mk_pow2(bw));
                    acc = simplify_chc_term(th_, th_.term(th_.get_function(smtlib::PLUS, i2), shifted, b));
                }
                res = acc;
            } else if (fn == smtlib::EXTRACT && ps.size() == 1 && app->function()->indices().size() == 2) {
                uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
                uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[1])));
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_uint(ps[0]);
                if (lo == 0 && hi == ow - 1) {
                    res = a;
                } else if (a->is_constant()) {
                    BigInt v = a->as_const()->as_bigint();
                    BigInt out(0);
                    for (uint32_t b = lo; b <= hi; ++b) {
                        if (v.test_bit(b)) out = out + BigInt::pow2(b - lo);
                    }
                    res = th_.numeral(out, int_s_);
                } else {
                    uint32_t rw = hi - lo + 1;
                    TermVariable* mid = th_.create_fresh_term_variable("exm", int_s_);
                    add_range(mid, rw);
                    Term* rhs = th_.term(th_.get_function(smtlib::MUL, i2), mid, mk_pow2(lo));
                    if (lo > 0) {
                        TermVariable* lor = th_.create_fresh_term_variable("exl", int_s_);
                        add_range(lor, lo);
                        rhs = th_.term(th_.get_function(smtlib::PLUS, i2), rhs, lor);
                    }
                    if (hi + 1 < ow) {
                        TermVariable* hiq = th_.create_fresh_term_variable("exh", int_s_);
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2),
                                                   th_.numeral(0, int_s_), hiq));
                        rhs = th_.term(th_.get_function(smtlib::PLUS, i2),
                                       th_.term(th_.get_function(smtlib::MUL, i2), hiq, mk_pow2(hi + 1)),
                                       rhs);
                    }
                    axioms_.push_back(th_.mk_eq(a, rhs));
                    res = mid;
                }
            } else if (fn == smtlib::BVSHL && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt k = b->as_const()->as_bigint();
                    if (k >= BigInt(w)) res = th_.numeral(0, int_s_);
                    else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        res = linear_mod_pow2(th_.term(th_.get_function(smtlib::MUL, i2), a, mk_pow2(ku)), w);
                    }
                } else {
                    res = mk_uf_bv_op(smtlib::BVSHL, w, a, b, t);
                }
            } else if (fn == smtlib::BVLSHR && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt k = b->as_const()->as_bigint();
                    if (k >= BigInt(w)) res = th_.numeral(0, int_s_);
                    else if (k.is_zero()) res = a;
                    else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        TermVariable* q = th_.create_fresh_term_variable("srq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("srr", int_s_);
                        add_range(r, ku);
                        add_range(q, w - ku);
                        axioms_.push_back(th_.mk_eq(
                            a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                        th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(ku)), r)));
                        res = q;
                    }
                } else {
                    res = mk_uf_bv_op(smtlib::BVLSHR, w, a, b, t);
                }
            } else if ((fn == smtlib::BVUDIV || fn == smtlib::BVUREM) && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant() && !b->as_const()->as_bigint().is_zero()) {
                    BigInt c = b->as_const()->as_bigint();
                    TermVariable* q = th_.create_fresh_term_variable("dvq", int_s_);
                    TermVariable* r = th_.create_fresh_term_variable("dvr", int_s_);
                    axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), r));
                    axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), r, th_.numeral(c, int_s_)));
                    axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), q));
                    axioms_.push_back(th_.mk_eq(
                        a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                    th_.term(th_.get_function(smtlib::MUL, i2), q, th_.numeral(c, int_s_)), r)));
                    res = (fn == smtlib::BVUDIV) ? static_cast<Term*>(q) : static_cast<Term*>(r);
                } else {
                    res = mk_uf_bv_op(fn, w, a, b, t);
                }
            } else if (fn == smtlib::BVASHR && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt k = b->as_const()->as_bigint();
                    Term* half = mk_pow2(w - 1);
                    Term* is_nonneg = th_.term(th_.get_function(smtlib::LT, i2), a, half);
                    if (k.is_zero()) {
                        res = a;
                    } else if (k >= BigInt(w)) {
                        res = mk_ite_var(is_nonneg, th_.numeral(0, int_s_),
                                         th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), w);
                    } else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        TermVariable* q = th_.create_fresh_term_variable("arq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("arr", int_s_);
                        add_range(r, ku);
                        add_range(q, w - ku);
                        axioms_.push_back(th_.mk_eq(
                            a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                        th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(ku)), r)));
                        BigInt fill = BigInt::pow2(w) - BigInt::pow2(w - ku);
                        Term* q_neg = th_.term(th_.get_function(smtlib::PLUS, i2), q, th_.numeral(fill, int_s_));
                        res = mk_ite_var(is_nonneg, q, q_neg, w);
                    }
                } else {
                    res = mk_uf_bv_op(smtlib::BVASHR, w, a, b, t);
                }
            } else if ((fn == smtlib::BVSDIV || fn == smtlib::BVSREM || fn == smtlib::BVSMOD) && ps.size() == 2) {
                Term* a = encode_bv_to_uint(ps[0]);
                Term* b = encode_bv_to_uint(ps[1]);
                if (b->is_constant()) {
                    BigInt bu = b->as_const()->as_bigint();
                    BigInt sb = to_signed_bigint(bu, w);
                    Term* mod = mk_pow2(w);
                    Term* zero = th_.numeral(0, int_s_);
                    if (sb.is_zero()) {
                        if (fn == smtlib::BVSDIV) {
                            Term* is_nonneg = th_.term(th_.get_function(smtlib::LT, i2), a, mk_pow2(w - 1));
                            res = mk_ite_var(is_nonneg,
                                             th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_),
                                             th_.numeral(1, int_s_), w);
                        } else {
                            res = a;
                        }
                    } else {
                        BigInt ab = sb.is_negative() ? -sb : sb;
                        Term* sa = to_sint(a, w);
                        Term* sa_nonneg = th_.term(th_.get_function(smtlib::GEQ, i2), sa, zero);
                        Term* neg_sa = th_.term(th_.get_function(smtlib::MINUS, i2), zero, sa);
                        Term* aa = mk_ite_var(sa_nonneg, sa, neg_sa);
                        TermVariable* q = th_.create_fresh_term_variable("sdq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("sdr", int_s_);
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), zero, r));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), r, th_.numeral(ab, int_s_)));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), zero, q));
                        axioms_.push_back(th_.mk_eq(
                            aa, th_.term(th_.get_function(smtlib::PLUS, i2),
                                         th_.term(th_.get_function(smtlib::MUL, i2), q, th_.numeral(ab, int_s_)), r)));
                        if (fn == smtlib::BVSDIV) {
                            Term* neg_q = th_.term(th_.get_function(smtlib::MINUS, i2), zero, q);
                            Term* same_sign = sb.is_negative() ? th_.mk_not(sa_nonneg) : sa_nonneg;
                            Term* sq = mk_ite_var(same_sign, q, neg_q);
                            res = linear_mod_pow2(sq, w);
                        } else if (fn == smtlib::BVSREM) {
                            Term* neg_r = th_.term(th_.get_function(smtlib::MINUS, i2), zero, r);
                            Term* sr = mk_ite_var(sa_nonneg, r, neg_r);
                            res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sr, zero),
                                             sr, th_.term(th_.get_function(smtlib::PLUS, i2), sr, mod), w);
                        } else {
                            // bvsmod
                            Term* r_zero = th_.mk_eq(r, zero);
                            Term* ab_t = th_.numeral(ab, int_s_);
                            Term* non_zero_sm = nullptr;
                            if (!sb.is_negative()) {
                                non_zero_sm = mk_ite_var(sa_nonneg, r,
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), ab_t, r));
                            } else {
                                non_zero_sm = mk_ite_var(sa_nonneg,
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), r, ab_t),
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), zero, r));
                            }
                            Term* sm = mk_ite_var(r_zero, zero, non_zero_sm);
                            res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sm, zero),
                                             sm, th_.term(th_.get_function(smtlib::PLUS, i2), sm, mod), w);
                        }
                    }
                } else {
                    res = mk_uf_bv_op(fn, w, a, b, t);
                }
            } else if ((fn == smtlib::ROTATE_LEFT || fn == smtlib::ROTATE_RIGHT) &&
                       ps.size() == 1 && app->function()->indices().size() == 1) {
                uint32_t k = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
                uint32_t rl = (w > 0) ? (k % w) : 0;
                if (fn == smtlib::ROTATE_RIGHT && rl > 0) rl = w - rl;
                Term* a = encode_bv_to_uint(ps[0]);
                if (rl == 0) {
                    res = a;
                } else {
                    uint32_t lo_w = w - rl;
                    TermVariable* hi = th_.create_fresh_term_variable("rth", int_s_);
                    TermVariable* lo = th_.create_fresh_term_variable("rtl", int_s_);
                    add_range(hi, rl);
                    add_range(lo, lo_w);
                    axioms_.push_back(th_.mk_eq(
                        a, th_.term(th_.get_function(smtlib::PLUS, i2),
                                    th_.term(th_.get_function(smtlib::MUL, i2), hi, mk_pow2(lo_w)), lo)));
                    res = th_.term(th_.get_function(smtlib::PLUS, i2),
                                   th_.term(th_.get_function(smtlib::MUL, i2), lo, mk_pow2(rl)), hi);
                    add_range(res, w);
                }
            } else if (fn == smtlib::REPEAT && ps.size() == 1 && app->function()->indices().size() == 1) {
                uint32_t rep = static_cast<uint32_t>(std::stoul(std::string(app->function()->indices()[0])));
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_uint(ps[0]);
                if (rep <= 1) {
                    res = a;
                } else {
                    BigInt mult(0);
                    for (uint32_t ri = 0; ri < rep; ++ri) mult = mult + BigInt::pow2(ri * ow);
                    res = th_.term(th_.get_function(smtlib::MUL, i2), a, th_.numeral(mult, int_s_));
                    add_range(res, w);
                }
            } else if (fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR) {
                Term* acc = encode_bv_to_uint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = mk_uf_bv_op(fn, w, acc, encode_bv_to_uint(ps[i]), t);
                }
                res = acc;
            } else if (fn == smtlib::BVNAND && ps.size() == 2) {
                Term* a = mk_uf_bv_op(smtlib::BVAND, w, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2),
                               th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), a);
            } else if (fn == smtlib::BVNOR && ps.size() == 2) {
                Term* a = mk_uf_bv_op(smtlib::BVOR, w, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2),
                               th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), a);
            } else if (fn == smtlib::BVXNOR && ps.size() == 2) {
                Term* a = mk_uf_bv_op(smtlib::BVXOR, w, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2),
                               th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_), a);
            } else if (fn == smtlib::BVCOMP && ps.size() == 2) {
                res = mk_ite_var(th_.mk_eq(encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1])),
                                 th_.numeral(1, int_s_), th_.numeral(0, int_s_), 1);
            } else if (fn == smtlib::SELECT && ps.size() == 2) {
                Term* la = encode_term(ps[0]);
                Term* li = encode_term(ps[1]);
                res = th_.term(th_.get_select_fun(la->sort()), la, li);
                add_range(res, w);
            } else {
                // Fallback: uninterpreted function / unknown BV op -> fresh lifted UF
                std::vector<Sort*> lps;
                std::vector<Term*> largs;
                for (Term* p : ps) {
                    lps.push_back(lift_sort(p->sort()));
                    largs.push_back(encode_term(p));
                }
                FunctionSymbol* lf = th_.get_or_create_instantiated_fun(
                    "@chc_bvu_" + std::string(fn) + "_" + std::to_string(w), {}, lps, int_s_,
                    FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                res = th_.term(lf, largs);
                add_range(res, w);
                if (!app->function()->is_uninterpreted()) has_uf_ = true;
            }
        }
        if (!res) {
            TermVariable* fv = th_.create_fresh_term_variable("bvf", int_s_);
            add_range(fv, w);
            res = fv;
            has_uf_ = true;
        }
        cache_[t] = res;
        return res;
    }

    Term* encode_term(Term* t) {
        if (!t) return nullptr;
        if (t->sort()->real_sort()->is_bitvec_sort()) return encode_bv_to_uint(t);
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;

        Sort* i2[2] = {int_s_, int_s_};
        Term* res = t;

        if (t->is_variable()) {
            res = encode_var(t->as_var());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view fn = app->function()->name();
            auto ps = app->parameters();

            if ((fn == smtlib::BV2NAT || fn == smtlib::UBV_TO_INT) && ps.size() == 1) {
                res = encode_bv_to_uint(ps[0]);
            } else if ((fn == smtlib::SBV_TO_INT || fn == "bv2int") && ps.size() == 1) {
                res = to_sint(encode_bv_to_uint(ps[0]), ps[0]->sort()->real_sort()->bitvec_width());
            } else if (fn == smtlib::BVULT && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::LT, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVULE && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::LEQ, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVUGT && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::GT, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVUGE && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::GEQ, i2), encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]));
            } else if (fn == smtlib::BVSLT && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSLT, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::BVSLE && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSLE, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::BVSGT && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSGT, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::BVSGE && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_signed_cmp(smtlib::BVSGE, encode_bv_to_uint(ps[0]), encode_bv_to_uint(ps[1]), w);
            } else if (fn == smtlib::EQUALS && ps.size() >= 2 && sort_has_bv_rec(ps[0]->sort())) {
                if (ps.size() == 2) {
                    res = th_.mk_eq(encode_term(ps[0]), encode_term(ps[1]));
                } else {
                    std::vector<Term*> eqs;
                    eqs.reserve(ps.size() - 1);
                    Term* prev = encode_term(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        Term* cur_e = encode_term(ps[i]);
                        eqs.push_back(th_.mk_eq(prev, cur_e));
                        prev = cur_e;
                    }
                    res = mk_conj(th_, eqs);
                }
            } else if (fn == smtlib::DISTINCT && ps.size() >= 2 && sort_has_bv_rec(ps[0]->sort())) {
                std::vector<Term*> args;
                for (Term* p : ps) args.push_back(encode_term(p));
                res = th_.mk_distinct(args);
            } else if (fn == smtlib::STORE && ps.size() == 3 && sort_has_bv_rec(t->sort())) {
                Term* la = encode_term(ps[0]);
                res = th_.term(th_.get_store_fun(la->sort()), la, encode_term(ps[1]), encode_term(ps[2]));
            } else if (fn == smtlib::SELECT && ps.size() == 2 && sort_has_bv_rec(ps[0]->sort())) {
                Term* la = encode_term(ps[0]);
                res = th_.term(th_.get_select_fun(la->sort()), la, encode_term(ps[1]));
            } else if (fn == smtlib::CONST_SYM && ps.size() == 1 && sort_has_bv_rec(t->sort())) {
                Sort* ls = lift_sort(t->sort());
                res = th_.term(th_.get_const_array_fun(ls), encode_term(ps[0]));
            } else if (fn == smtlib::ITE && ps.size() == 3) {
                res = th_.mk_ite(encode_term(ps[0]), encode_term(ps[1]), encode_term(ps[2]));
            } else {
                bool changed = false;
                std::vector<Term*> args;
                args.reserve(ps.size());
                for (Term* p : ps) {
                    Term* np = encode_term(p);
                    if (np != p) changed = true;
                    args.push_back(np);
                }
                if (changed) {
                    if (app->function()->is_uninterpreted()) {
                        std::vector<Sort*> lps;
                        for (Term* a : args) lps.push_back(a->sort());
                        FunctionSymbol* lf = th_.get_or_create_instantiated_fun(
                            "@chc_bvf_" + std::string(fn), {}, lps, lift_sort(t->sort()),
                            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                        res = th_.term(lf, args);
                    } else {
                        res = th_.term(app->function(), args);
                    }
                }
            }
        }
        cache_[t] = res;
        return res;
    }

    const std::vector<Term*>& axioms() const noexcept { return axioms_; }

private:
    Theory& th_;
    Sort* int_s_;
    uint32_t cid_;
    std::vector<BvOpSite>& sites_;
    bool& has_uf_;
    std::vector<Term*> axioms_;
    std::unordered_map<TermVariable*, Term*> var_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> bounded_;
};

// Translate a linear Int atom `lhs op rhs` over ONLY lifted BV variables into a pure BitVec formula!
Term* translate_pure_bv_arith_atom(
    Theory& th,
    std::string_view op,
    Term* lhs,
    Term* rhs,
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& int_to_bv) {
    // Check that every free var in lhs and rhs is in `int_to_bv`, and both are pure affine terms.
    for (TermVariable* fv : lhs->free_vars()) {
        if (!int_to_bv.count(fv)) return nullptr;
    }
    for (TermVariable* fv : rhs->free_vars()) {
        if (!int_to_bv.count(fv)) return nullptr;
    }
    // Check no div/mod/ite inside lhs/rhs
    auto is_pure_affine_node = [](const Term* root) -> bool {
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t) continue;
            if (t->is_variable() || t->is_constant()) continue;
            if (t->is_application()) {
                std::string_view fn = t->as_app()->function()->name();
                if (fn != smtlib::PLUS && fn != smtlib::MINUS && fn != smtlib::MUL) return false;
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                continue;
            }
            return false;
        }
        return true;
    };
    if (!is_pure_affine_node(lhs) || !is_pure_affine_node(rhs)) return nullptr;

    Sort* int_s = th.int_sort();
    Sort* i2[2] = {int_s, int_s};
    Term* diff_t = th.term(th.get_function(smtlib::MINUS, i2), lhs, rhs);
    SMTAffineTerm aff = SMTAffineTerm::from_term(diff_t);

    // Ensure all coefficients & constant are integral and summands are TermVariables in int_to_bv
    if (!aff.constant().is_integral()) return nullptr;
    std::vector<std::pair<TermVariable*, BigInt>> pos_terms, neg_terms;
    uint32_t max_orig_w = 1;
    BigInt pos_max(0), neg_max(0);

    for (const auto& entry : aff.summands()) {
        Term* st = entry.key;
        const Rational& coeff = entry.value;
        if (!st || !st->is_variable() || !coeff.is_integral()) return nullptr;
        auto it = int_to_bv.find(st->as_var());
        if (it == int_to_bv.end()) return nullptr;
        BigInt c = coeff.numerator();
        if (c.is_zero()) continue;
        uint32_t w = it->second.second;
        max_orig_w = std::max(max_orig_w, w);
        BigInt vmax = BigInt::pow2(w) - BigInt(1);
        if (!c.is_negative()) {
            pos_terms.emplace_back(it->second.first, c);
            pos_max = pos_max + c * vmax;
        } else {
            BigInt ac = -c;
            neg_terms.emplace_back(it->second.first, ac);
            neg_max = neg_max + ac * vmax;
        }
    }

    BigInt cnst = aff.constant().numerator();
    // Inequality is: (sum pos_terms + max(cnst, 0)) <op> (sum neg_terms + max(-cnst, 0))
    BigInt pos_c = (!cnst.is_zero() && !cnst.is_negative()) ? cnst : BigInt(0);
    BigInt neg_c = cnst.is_negative() ? -cnst : BigInt(0);
    pos_max = pos_max + pos_c;
    neg_max = neg_max + neg_c;

    // Normalize op: swap sides if >= or >
    bool swap_sides = (op == smtlib::GEQ || op == smtlib::GT);
    if (swap_sides) {
        std::swap(pos_terms, neg_terms);
        std::swap(pos_c, neg_c);
        std::swap(pos_max, neg_max);
        op = (op == smtlib::GEQ) ? smtlib::LEQ : smtlib::LT;
    }

    // Fast native-width clean forms:
    // 1. Single variable vs constant: v <= k, v < k, v = k
    if (pos_terms.size() == 1 && pos_terms[0].second == BigInt(1) && pos_c.is_zero() && neg_terms.empty()) {
        TermVariable* bv = pos_terms[0].first;
        uint32_t w = bv->sort()->bitvec_width();
        BigInt mod = BigInt::pow2(w);
        if (op == smtlib::EQUALS) {
            if (neg_c.is_negative() || neg_c >= mod) return th.false_term();
            return th.mk_eq(bv, th.bitvec_const(neg_c, w));
        }
        if (op == smtlib::LEQ) {
            if (neg_c >= mod - BigInt(1)) return th.true_term();
            Term* args[2] = {bv, th.bitvec_const(neg_c, w)};
            return th.term(smtlib::BVULE, args);
        }
        if (op == smtlib::LT) {
            if (neg_c.is_zero()) return th.false_term();
            if (neg_c >= mod) return th.true_term();
            Term* args[2] = {bv, th.bitvec_const(neg_c, w)};
            return th.term(smtlib::BVULT, args);
        }
    }
    if (neg_terms.size() == 1 && neg_terms[0].second == BigInt(1) && neg_c.is_zero() && pos_terms.empty()) {
        TermVariable* bv = neg_terms[0].first;
        uint32_t w = bv->sort()->bitvec_width();
        BigInt mod = BigInt::pow2(w);
        if (op == smtlib::EQUALS) {
            if (pos_c.is_negative() || pos_c >= mod) return th.false_term();
            return th.mk_eq(bv, th.bitvec_const(pos_c, w));
        }
        if (op == smtlib::LEQ) { // pos_c <= bv
            if (pos_c.is_zero()) return th.true_term();
            if (pos_c >= mod) return th.false_term();
            Term* args[2] = {bv, th.bitvec_const(pos_c, w)};
            return th.term(smtlib::BVUGE, args);
        }
        if (op == smtlib::LT) { // pos_c < bv
            if (pos_c >= mod - BigInt(1)) return th.false_term();
            Term* args[2] = {bv, th.bitvec_const(pos_c, w)};
            return th.term(smtlib::BVUGT, args);
        }
    }
    // 2. Direct two-variable same-width comparison: x <= y, x < y, x = y
    if (pos_terms.size() == 1 && neg_terms.size() == 1 &&
        pos_terms[0].second == BigInt(1) && neg_terms[0].second == BigInt(1) &&
        pos_c.is_zero() && neg_c.is_zero() &&
        pos_terms[0].first->sort()->equals_sort(neg_terms[0].first->sort())) {
        Term* args[2] = {pos_terms[0].first, neg_terms[0].first};
        if (op == smtlib::EQUALS) return th.mk_eq(args[0], args[1]);
        if (op == smtlib::LEQ) return th.term(smtlib::BVULE, args);
        if (op == smtlib::LT) return th.term(smtlib::BVULT, args);
    }

    // 3. General exact overflow-free unsigned widening to width W!
    BigInt peak = (pos_max > neg_max) ? pos_max : neg_max;
    uint32_t W = std::max(max_orig_w, bigint_bit_length(peak + BigInt(1)));
    if (W > 256) return nullptr; // Fall back to ubv_to_int if huge coefficients

    auto zext_to = [&](TermVariable* bv, uint32_t target_w) -> Term* {
        uint32_t bw = bv->sort()->bitvec_width();
        if (bw == target_w) return bv;
        std::string ks = std::to_string(target_w - bw);
        std::string_view idx[1] = {ks};
        Term* a[1] = {bv};
        return th.term(smtlib::ZERO_EXTEND, idx, nullptr, a);
    };

    auto build_side = [&](const std::vector<std::pair<TermVariable*, BigInt>>& terms,
                          const BigInt& c) -> Term* {
        std::vector<Term*> parts;
        for (const auto& [bv, k] : terms) {
            Term* z = zext_to(bv, W);
            if (k == BigInt(1)) {
                parts.push_back(z);
            } else {
                Term* mul_args[2] = {th.bitvec_const(k, W), z};
                parts.push_back(th.term(smtlib::BVMUL, mul_args));
            }
        }
        if (!c.is_zero() || parts.empty()) {
            parts.push_back(th.bitvec_const(c, W));
        }
        Term* acc = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) {
            Term* add_args[2] = {acc, parts[i]};
            acc = th.term(smtlib::BVADD, add_args);
        }
        return acc;
    };

    Term* bv_lhs = build_side(pos_terms, pos_c);
    Term* bv_rhs = build_side(neg_terms, neg_c);
    Term* cmp_args[2] = {bv_lhs, bv_rhs};
    if (op == smtlib::EQUALS) return th.mk_eq(bv_lhs, bv_rhs);
    if (op == smtlib::LEQ) return th.term(smtlib::BVULE, cmp_args);
    if (op == smtlib::LT) return th.term(smtlib::BVULT, cmp_args);
    return nullptr;
}

} // namespace

bool ChcBvEncoding::eval_concrete_bv_op(std::string_view op, uint32_t width,
                                        const BigInt& a_in, const BigInt& b_in, BigInt& out) {
    if (width == 0 || width > 256) return false;
    BigInt mod = BigInt::pow2(width);
    BigInt a = BigInt::smt_mod(a_in, mod);
    BigInt b = BigInt::smt_mod(b_in, mod);

    if (op == smtlib::BVAND) { out = bitwise_big(a, b, width, 0); return true; }
    if (op == smtlib::BVOR)  { out = bitwise_big(a, b, width, 1); return true; }
    if (op == smtlib::BVXOR) { out = bitwise_big(a, b, width, 2); return true; }
    if (op == smtlib::BVMUL) { out = BigInt::smt_mod(a * b, mod); return true; }
    if (op == smtlib::BVSHL) {
        if (b >= BigInt(width)) { out = BigInt(0); return true; }
        out = BigInt::smt_mod(a * BigInt::pow2(static_cast<uint32_t>(b.to_i64())), mod);
        return true;
    }
    if (op == smtlib::BVLSHR) {
        if (b >= BigInt(width)) { out = BigInt(0); return true; }
        uint32_t sh = static_cast<uint32_t>(b.to_i64());
        BigInt res(0);
        for (uint32_t i = sh; i < width; ++i) {
            if (a.test_bit(i)) res = res + BigInt::pow2(i - sh);
        }
        out = res;
        return true;
    }
    if (op == smtlib::BVASHR) {
        bool sign = a.test_bit(width - 1);
        if (b >= BigInt(width)) {
            out = sign ? (mod - BigInt(1)) : BigInt(0);
            return true;
        }
        uint32_t sh = static_cast<uint32_t>(b.to_i64());
        BigInt res(0);
        for (uint32_t i = sh; i < width; ++i) {
            if (a.test_bit(i)) res = res + BigInt::pow2(i - sh);
        }
        if (sign) {
            for (uint32_t i = width - sh; i < width; ++i) res = res + BigInt::pow2(i);
        }
        out = res;
        return true;
    }
    if (op == smtlib::BVUDIV) {
        out = b.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(a, b);
        return true;
    }
    if (op == smtlib::BVUREM) {
        out = b.is_zero() ? a : BigInt::smt_mod(a, b);
        return true;
    }
    if (op == smtlib::BVSDIV || op == smtlib::BVSREM || op == smtlib::BVSMOD) {
        BigInt sa = to_signed_bigint(a, width);
        BigInt sb = to_signed_bigint(b, width);
        if (sb.is_zero()) {
            if (op == smtlib::BVSDIV) out = sa.is_negative() ? BigInt(1) : (mod - BigInt(1));
            else out = a;
            return true;
        }
        // Truncating signed division
        BigInt aa = sa.is_negative() ? -sa : sa;
        BigInt ab = sb.is_negative() ? -sb : sb;
        BigInt q = BigInt::smt_div(aa, ab);
        BigInt r = BigInt::smt_mod(aa, ab);
        if (op == smtlib::BVSDIV) {
            if (sa.is_negative() != sb.is_negative()) q = -q;
            out = BigInt::smt_mod(q, mod);
            return true;
        }
        if (op == smtlib::BVSREM) {
            if (sa.is_negative()) r = -r;
            out = BigInt::smt_mod(r, mod);
            return true;
        }
        // bvsmod
        if (r.is_zero()) { out = BigInt(0); return true; }
        if (!sa.is_negative() && !sb.is_negative()) out = r;
        else if (sa.is_negative() && !sb.is_negative()) out = BigInt::smt_mod(ab - r, mod);
        else if (!sa.is_negative() && sb.is_negative()) out = BigInt::smt_mod(r - ab, mod);
        else out = BigInt::smt_mod(-r, mod);
        return true;
    }
    return false;
}

Term* ChcBvEncoding::translate_int_formula_to_bv(
    Theory& th,
    Term* int_formula,
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& int_to_bv_var) {
    if (!int_formula || int_to_bv_var.empty()) return int_formula;
    int_formula = simplify_chc_term(th, int_formula);

    // Phase 1: rewrite pure BV linear arithmetic atoms (and `mod 2^k` atoms!) into native QF_BV atoms!
    Term* rewritten = transform_term(th, int_formula, [&](Term* cur) -> Term* {
        if (!cur || !cur->is_application()) return cur;
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() == 2 && ps[0]->sort()->is_int_sort() &&
            (fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
             fn == smtlib::GT || fn == smtlib::EQUALS)) {
            // Recognize `(= (mod v 2^k) r)` -> `(= ((_ extract (k-1) 0) bv) (_ bv<r> k))`!
            if (fn == smtlib::EQUALS) {
                Term* mod_side = nullptr;
                Term* rem_side = nullptr;
                if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::MOD &&
                    ps[0]->as_app()->num_params() == 2 && ps[1]->is_constant()) {
                    mod_side = ps[0]; rem_side = ps[1];
                } else if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::MOD &&
                           ps[1]->as_app()->num_params() == 2 && ps[0]->is_constant()) {
                    mod_side = ps[1]; rem_side = ps[0];
                }
                if (mod_side && mod_side->as_app()->param(0)->is_variable() &&
                    mod_side->as_app()->param(1)->is_constant()) {
                    auto it = int_to_bv_var.find(mod_side->as_app()->param(0)->as_var());
                    if (it != int_to_bv_var.end()) {
                        BigInt m = mod_side->as_app()->param(1)->as_const()->as_bigint();
                        BigInt rv = rem_side->as_const()->as_bigint();
                        uint32_t bw = it->second.second;
                        for (uint32_t k = 1; k <= bw; ++k) {
                            if (m == BigInt::pow2(k)) {
                                if (rv.is_negative() || rv >= m) return th.false_term();
                                if (k == bw) return th.mk_eq(it->second.first, th.bitvec_const(rv, bw));
                                std::string hi_s = std::to_string(k - 1);
                                std::string_view idxs[2] = {hi_s, "0"};
                                Term* ea[1] = {it->second.first};
                                Term* ex = th.term(smtlib::EXTRACT, idxs, nullptr, ea);
                                return th.mk_eq(ex, th.bitvec_const(rv, k));
                            }
                        }
                    }
                }
            }
            if (Term* bv_atom = translate_pure_bv_arith_atom(th, fn, ps[0], ps[1], int_to_bv_var)) {
                return bv_atom;
            }
        }
        return cur;
    });

    // Phase 2: any remaining occurrences of lifted BV vars (e.g. mixed with Int vars or mod/div)
    // are replaced by `(ubv_to_int orig_bv_var)`.
    std::unordered_map<TermVariable*, Term*> fallback_subst;
    for (const auto& [iv, pair] : int_to_bv_var) {
        Term* a[1] = {pair.first};
        fallback_subst[iv] = th.term(smtlib::UBV_TO_INT, a);
    }
    return simplify_chc_term(th, substitute_term(th, rewritten, fallback_subst));
}

BvEncodeResult ChcBvEncoding::encode(const ChcProblem& orig) {
    BvEncodeResult res;
    Theory& th = *orig.th;
    res.int_problem = std::make_unique<ChcProblem>(th);
    ChcProblem& ip = *res.int_problem;

    struct RelBvMap {
        uint32_t rel_id = 0;
        FunctionSymbol* orig_fn = nullptr;
        std::vector<TermVariable*> orig_params;
        std::vector<TermVariable*> int_params;
        // (int_param_var, (orig_bv_param_var, bit_width))
        std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>> bv_param_map;
        // Non-BV params mapping
        std::unordered_map<TermVariable*, Term*> other_param_map;
    };
    std::vector<RelBvMap> rel_maps;
    rel_maps.reserve(orig.rels.size());

    Sort* int_s = th.int_sort();
    auto lift_sort = [&](auto&& self, Sort* s) -> Sort* {
        Sort* rs = s->real_sort();
        if (rs->is_bitvec_sort()) return int_s;
        if (rs->is_array_sort()) return th.get_array_sort(self(self, rs->args()[0]), self(self, rs->args()[1]));
        return rs;
    };

    for (const RelSym& r : orig.rels) {
        std::vector<Sort*> lsorts;
        lsorts.reserve(r.arity());
        for (Sort* s : r.arg_sorts) lsorts.push_back(lift_sort(lift_sort, s));

        uint32_t nid = ip.add_fresh_rel("@bvi_" + r.name, lsorts);
        RelBvMap rm;
        rm.rel_id = nid;
        rm.orig_fn = r.fn;
        rm.orig_params = r.canonical_params;
        rm.int_params = ip.rels[nid].canonical_params;
        for (size_t i = 0; i < r.arity(); ++i) {
            Sort* rs = r.arg_sorts[i]->real_sort();
            if (rs->is_bitvec_sort()) {
                rm.bv_param_map[rm.int_params[i]] = {rm.orig_params[i], rs->bitvec_width()};
            } else if (!sort_has_bv_rec(rs)) {
                rm.other_param_map[rm.int_params[i]] = rm.orig_params[i];
            } else {
                // BV-indexed/valued array relation parameter: cannot cleanly back-translate yet
                res.supported = false;
                res.error = "Array-over-BitVec relation parameters not supported by word-level BV encoder";
                return res;
            }
        }
        rel_maps.push_back(std::move(rm));
    }

    // Guard: reject clauses containing datatype terms with embedded BitVec fields
    // (lifting BV fields inside multi-ctor datatypes requires datatype rewriting).
    for (const HornClause& oc : orig.clauses) {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk;
        if (oc.constraint) stk.push_back(oc.constraint);
        if (oc.head.has_value()) for (Term* a : oc.head->args) stk.push_back(a);
        for (const RelApp& b : oc.body) for (Term* a : b.args) stk.push_back(a);
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            const Sort* rs = t->sort()->real_sort();
            if (rs->is_datatype_sort() && sort_has_bv_rec(rs)) {
                res.supported = false;
                res.error = "Datatypes with embedded BitVec fields not supported by word-level BV encoder";
                return res;
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
    }

    // Encode each Horn clause
    for (uint32_t ci = 0; ci < orig.clauses.size(); ++ci) {
        const HornClause& oc = orig.clauses[ci];
        ClauseBvEncoder enc(th, ci, res.uf_sites, res.has_uf_abstractions);

        HornClause ic;
        ic.name = oc.name;
        if (oc.head.has_value()) {
            RelApp nh;
            nh.rel_id = oc.head->rel_id;
            nh.args.reserve(oc.head->args.size());
            for (Term* a : oc.head->args) nh.args.push_back(enc.encode_term(a));
            ic.head = std::move(nh);
        }
        ic.body.reserve(oc.body.size());
        for (const RelApp& ob : oc.body) {
            RelApp nb;
            nb.rel_id = ob.rel_id;
            nb.args.reserve(ob.args.size());
            for (Term* a : ob.args) nb.args.push_back(enc.encode_term(a));
            ic.body.push_back(std::move(nb));
        }

        std::vector<Term*> cparts;
        if (oc.constraint && oc.constraint != th.true_term()) {
            cparts.push_back(enc.encode_term(oc.constraint));
        }
        for (Term* ax : enc.axioms()) cparts.push_back(ax);
        ic.constraint = simplify_chc_term(th, mk_conj(th, cparts));
        ip.add_clause(std::move(ic));
    }

    res.back_translator = std::make_unique<LambdaBackTranslator>(
        [maps = std::move(rel_maps)](Theory& th_bt, const ChcSolution& int_sol) {
            ChcSolution bv_sol;
            for (const auto& rm : maps) {
                const RelInvariant* inv = int_sol.find(rm.rel_id);
                Term* body = th_bt.false_term();
                if (inv && inv->body) {
                    // Rename inv->params to rm.int_params first
                    std::unordered_map<TermVariable*, Term*> rename;
                    for (size_t i = 0; i < inv->params.size() && i < rm.int_params.size(); ++i) {
                        rename[inv->params[i]] = rm.int_params[i];
                    }
                    Term* aligned = substitute_term(th_bt, inv->body, rename);
                    // Replace non-BV params directly
                    if (!rm.other_param_map.empty()) {
                        aligned = substitute_term(th_bt, aligned, rm.other_param_map);
                    }
                    // Translate BV-origin Int predicates to pure BitVec formulas!
                    body = ChcBvEncoding::translate_int_formula_to_bv(th_bt, aligned, rm.bv_param_map);
                }
                bv_sol.set(rm.rel_id, rm.orig_fn, rm.orig_params, body);
            }
            return bv_sol;
        },
        [](Theory&, const ChcCounterexample& cex) {
            // Clause IDs are 1-to-1 with orig!
            return cex;
        });

    return res;
}

std::tuple<LBool, ChcSolution, ChcCounterexample> ChcBvEncoding::solve_with_refinement(
    const ChcProblem& orig,
    const IntSolverFn& int_solver,
    const TimeoutHandler* timeout,
    const std::string& sat_solver,
    uint32_t max_uf_refinements) {
    Theory& th = *orig.th;
    BvEncodeResult enc = encode(orig);
    if (!enc.supported || !enc.int_problem) {
        return {LBool::UNKNOWN, {}, {}};
    }

    ChcProblem& int_prob = *enc.int_problem;

    for (uint32_t round = 0; round <= max_uf_refinements; ++round) {
        if (timeout && timeout->is_termination_requested()) {
            return {LBool::UNKNOWN, {}, {}};
        }

        auto [status, int_sol, int_cex] = int_solver(int_prob);

        if (status == LBool::SAT) {
            ChcSolution bv_sol = enc.back_translator->translate_solution(th, int_sol);
            return {LBool::SAT, std::move(bv_sol), {}};
        }
        if (status == LBool::UNKNOWN) {
            return {LBool::UNKNOWN, {}, {}};
        }

        // UNSAT in Int abstraction: verify counterexample natively on ORIGINAL BV clauses using CaDiCaL!
        ChcCounterexample bv_cex = enc.back_translator->translate_cex(th, int_cex);
        std::string verr;
        if (ChcVerifier::verify_counterexample(orig, bv_cex, verr, timeout, sat_solver)) {
            return {LBool::UNSAT, {}, std::move(bv_cex)};
        }

        // If there were NO UF abstractions, the Int encoding was bit-exact, so verification shouldn't fail
        if (!enc.has_uf_abstractions || enc.uf_sites.empty() || round == max_uf_refinements) {
            return {LBool::UNKNOWN, {}, {}};
        }

        // Spurious CEX caused by UF abstraction of bitwise / nonlinear BV op!
        // Evaluate the Int CEX on participating clauses to find violated UF sites and add exact axioms!
        std::unordered_set<uint32_t> cex_clauses;
        for (const CexNode& n : int_cex.nodes) cex_clauses.insert(n.clause_id);

        uint32_t axioms_added = 0;
        for (BvOpSite& site : enc.uf_sites) {
            if (!cex_clauses.count(site.clause_id)) continue;

            // Find a CexNode matching site.clause_id with model_subst
            for (const CexNode& n : int_cex.nodes) {
                if (n.clause_id != site.clause_id) continue;
                if (n.model_subst.empty()) continue;

                Term* va = simplify_chc_term(th, substitute_term(th, site.arg0_int, n.model_subst));
                Term* vb = simplify_chc_term(th, substitute_term(th, site.arg1_int, n.model_subst));
                Term* vr = simplify_chc_term(th, substitute_term(th, site.uf_app, n.model_subst));
                if (!va || !vb || !vr || !va->is_constant() || !vb->is_constant() || !vr->is_constant()) {
                    continue;
                }
                BigInt exact;
                if (!eval_concrete_bv_op(site.op_name, site.width,
                                         va->as_const()->as_bigint(), vb->as_const()->as_bigint(),
                                         exact)) {
                    continue;
                }
                if (vr->as_const()->as_bigint() != exact) {
                    Term* guard = th.mk_and(th.mk_eq(site.arg0_int, va), th.mk_eq(site.arg1_int, vb));
                    Term* concl = th.mk_eq(site.uf_app, th.numeral(exact, th.int_sort()));
                    Term* ax = th.mk_implies(guard, concl);
                    HornClause& ic = int_prob.clauses[site.clause_id];
                    ic.constraint = simplify_chc_term(th, th.mk_and(ic.constraint, ax));
                    int_prob.refresh_clause_vars(ic);
                    ++site.refine_count;
                    ++axioms_added;
                    break;
                }
            }
        }

        // If model_subst didn't expose concrete mismatch directly, re-solve the Int CEX tree
        // and evaluate all UF sites at each node!
        if (axioms_added == 0) {
            ChcWorkerSolver w(th, WorkerMode::Standard, 200, timeout, sat_solver);
            std::vector<std::pair<uint32_t, std::unordered_map<TermVariable*, Term*>>> node_renames;
            std::function<std::vector<Term*>(uint32_t)> unfold = [&](uint32_t nid) -> std::vector<Term*> {
                const CexNode& n = int_cex.nodes[nid];
                const HornClause& c = int_prob.clauses[n.clause_id];
                std::unordered_map<TermVariable*, Term*> ren;
                for (TermVariable* v : c.vars) ren[v] = th.create_fresh_term_variable("ur", v->sort());
                w.assert_formula(substitute_term(th, c.constraint, ren));
                for (size_t k = 0; k < c.body.size(); ++k) {
                    auto ch = unfold(n.children[k]);
                    for (size_t j = 0; j < ch.size(); ++j) {
                        w.assert_formula(th.mk_eq(substitute_term(th, c.body[k].args[j], ren), ch[j]));
                    }
                }
                node_renames.emplace_back(n.clause_id, ren);
                std::vector<Term*> ha;
                if (c.head.has_value()) {
                    for (Term* a : c.head->args) ha.push_back(substitute_term(th, a, ren));
                }
                return ha;
            };
            unfold(int_cex.root);
            if (w.check_sat() == LBool::SAT) {
                for (const auto& [cid, ren] : node_renames) {
                    for (BvOpSite& site : enc.uf_sites) {
                        if (site.clause_id != cid) continue;
                        Term* va = w.eval(substitute_term(th, site.arg0_int, ren));
                        Term* vb = w.eval(substitute_term(th, site.arg1_int, ren));
                        Term* vr = w.eval(substitute_term(th, site.uf_app, ren));
                        if (!va || !vb || !vr || !va->is_constant() || !vb->is_constant() || !vr->is_constant()) {
                            continue;
                        }
                        BigInt exact;
                        if (eval_concrete_bv_op(site.op_name, site.width,
                                                va->as_const()->as_bigint(), vb->as_const()->as_bigint(),
                                                exact) &&
                            vr->as_const()->as_bigint() != exact) {
                            Term* guard = th.mk_and(th.mk_eq(site.arg0_int, va), th.mk_eq(site.arg1_int, vb));
                            Term* concl = th.mk_eq(site.uf_app, th.numeral(exact, th.int_sort()));
                            HornClause& ic = int_prob.clauses[site.clause_id];
                            ic.constraint = simplify_chc_term(
                                th, th.mk_and(ic.constraint, th.mk_implies(guard, concl)));
                            int_prob.refresh_clause_vars(ic);
                            ++site.refine_count;
                            ++axioms_added;
                        }
                    }
                }
            }
        }

        // Trigger exact bit-level Int decomposition if pointwise axioms didn't fire OR
        // if any bitwise UF site in the CEX has been pointwise-refined >= 3 times!
        bool need_bit_decomp = (axioms_added == 0);
        if (!need_bit_decomp) {
            for (const BvOpSite& site : enc.uf_sites) {
                if (cex_clauses.count(site.clause_id) && site.refine_count >= 3 &&
                    site.width <= 32 &&
                    (site.op_name == smtlib::BVAND || site.op_name == smtlib::BVOR ||
                     site.op_name == smtlib::BVXOR)) {
                    need_bit_decomp = true;
                    break;
                }
            }
        }
        if (need_bit_decomp) {
            bool any_bit_expanded = false;
            for (BvOpSite& site : enc.uf_sites) {
                if (!cex_clauses.count(site.clause_id) || !site.orig_bv_term || site.width > 32) continue;
                if (axioms_added > 0 && site.refine_count < 3) continue;
                Sort* int_s = th.int_sort();
                Sort* i2[2] = {int_s, int_s};
                auto mk_bit_val = [&](Term* bit_b, uint32_t bi, std::vector<Term*>& ax) -> Term* {
                    TermVariable* iv = th.create_fresh_term_variable("bdv", int_s);
                    Term* zero = th.numeral(0, int_s);
                    Term* p2 = th.numeral(BigInt::pow2(bi), int_s);
                    ax.push_back(th.mk_implies(bit_b, th.mk_eq(iv, p2)));
                    ax.push_back(th.mk_implies(th.mk_not(bit_b), th.mk_eq(iv, zero)));
                    return iv;
                };
                auto decompose_bits = [&](Term* x, std::vector<Term*>& axioms) -> std::vector<Term*> {
                    std::vector<Term*> bits(site.width);
                    Term* zero = th.numeral(0, int_s);
                    Term* sum = zero;
                    for (uint32_t bi = 0; bi < site.width; ++bi) {
                        TermVariable* bv = th.create_fresh_term_variable("bt", th.bool_sort());
                        bits[bi] = bv;
                        Term* term_b = mk_bit_val(bv, bi, axioms);
                        sum = (bi == 0) ? term_b : th.term(th.get_function(smtlib::PLUS, i2), sum, term_b);
                    }
                    axioms.push_back(th.mk_eq(x, sum));
                    return bits;
                };
                if (site.op_name == smtlib::BVAND || site.op_name == smtlib::BVOR ||
                    site.op_name == smtlib::BVXOR) {
                    std::vector<Term*> bit_axioms;
                    auto ba = decompose_bits(site.arg0_int, bit_axioms);
                    auto bb = decompose_bits(site.arg1_int, bit_axioms);
                    Term* zero = th.numeral(0, int_s);
                    Term* rsum = zero;
                    for (uint32_t bi = 0; bi < site.width; ++bi) {
                        Term* rb = (site.op_name == smtlib::BVAND)
                                       ? th.mk_and(ba[bi], bb[bi])
                                       : ((site.op_name == smtlib::BVOR)
                                              ? th.mk_or(ba[bi], bb[bi])
                                              : th.mk_xor(ba[bi], bb[bi]));
                        Term* term_b = mk_bit_val(rb, bi, bit_axioms);
                        rsum = (bi == 0) ? term_b : th.term(th.get_function(smtlib::PLUS, i2), rsum, term_b);
                    }
                    bit_axioms.push_back(th.mk_eq(site.uf_app, rsum));
                    HornClause& ic = int_prob.clauses[site.clause_id];
                    bit_axioms.push_back(ic.constraint);
                    ic.constraint = simplify_chc_term(th, mk_conj(th, bit_axioms));
                    int_prob.refresh_clause_vars(ic);
                    site.orig_bv_term = nullptr; // Mark as already bit-decomposed
                    any_bit_expanded = true;
                }
            }
            if (axioms_added == 0 && !any_bit_expanded) {
                return {LBool::UNKNOWN, {}, {}};
            }
        }
    }

    return {LBool::UNKNOWN, {}, {}};
}

} // namespace helix::chc
