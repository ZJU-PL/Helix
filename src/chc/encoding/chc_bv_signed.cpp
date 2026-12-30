#include "chc/encoding/chc_bv_signed.hpp"

#include "chc/chc_preprocessor.hpp"
#include "chc/chc_verifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <functional>
#include <optional>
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
    if (w == 0) return BigInt(0);
    BigInt half = BigInt::pow2(w - 1);
    BigInt mod = BigInt::pow2(w);
    BigInt r = BigInt::smt_mod(u, mod);
    return (r >= half) ? (r - mod) : r;
}

// Exact floor(x / 2^w) toward -infinity (valid for arbitrary negative or positive x).
BigInt floor_div_pow2(const BigInt& x, uint32_t w) {
    return BigInt::smt_div(x, BigInt::pow2(w));
}

bool extract_bv_const_val(const Term* t, BigInt& out) {
    if (t && t->is_constant() && t->as_const()->is_bitvec()) {
        out = t->as_const()->as_bigint();
        return true;
    }
    return false;
}

bool extract_int_const_val(const Term* t, BigInt& out) {
    if (!t) return false;
    if (t->is_constant() && !t->as_const()->is_bitvec() && !t->as_const()->is_fp() &&
        !t->as_const()->is_string() && !t->as_const()->is_finite_field()) {
        const Rational& r = t->as_const()->rational();
        if (r.is_integral()) {
            out = r.numerator();
            return true;
        }
        return false;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        if (extract_int_const_val(t->as_app()->param(0), out)) {
            out = -out;
            return true;
        }
    }
    return false;
}

bool is_compound_bv_sort(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bitvec_sort()) return false;
    return sort_has_bv_rec(rs);
}

class LocalSliceTimeout final : public TimeoutHandler {
public:
    LocalSliceTimeout(const TimeoutHandler* parent, int64_t slice_ms) : parent_(parent) {
        int64_t eff_ms = slice_ms;
        if (parent_ && parent_->has_timeout()) {
            int64_t rem = parent_->remaining_ms();
            eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
        }
        if (eff_ms > 0) set_timeout_ms(eff_ms);
    }

    bool is_cancelled() const noexcept override {
        return TimeoutHandler::is_cancelled() || (parent_ && parent_->is_cancelled());
    }

    bool is_termination_requested() const override {
        return TimeoutHandler::is_termination_requested() ||
               (parent_ && parent_->is_termination_requested());
    }

private:
    const TimeoutHandler* parent_ = nullptr;
};

// =========================================================================
// Per-Clause Signed Word-Level BV -> Int Encoder
// =========================================================================

class SignedClauseBvEncoder {
public:
    SignedClauseBvEncoder(Theory& th,
                          uint32_t cid,
                          BvSignedMode mode,
                          std::vector<BvOpSite>& sites,
                          bool& has_uf)
        : th_(th), int_s_(th.int_sort()), cid_(cid), mode_(mode), sites_(sites), has_uf_(has_uf) {}

    Term* mk_pow2(uint32_t w) { return th_.numeral(BigInt::pow2(w), int_s_); }

    void add_signed_range(Term* x, uint32_t w) {
        if (mode_ == BvSignedMode::NoOverflow) return;
        if (!x || x->is_constant() || w == 0) return;
        if (!bounded_.insert(x).second) return;
        Sort* i2[2] = {int_s_, int_s_};
        BigInt half = BigInt::pow2(w - 1);
        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(-half, int_s_), x));
        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), x, th_.numeral(half, int_s_)));
    }

    void add_unsigned_range(Term* x, uint32_t w) {
        if (!x || x->is_constant() || w == 0) return;
        Sort* i2[2] = {int_s_, int_s_};
        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), x));
        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), x, mk_pow2(w)));
    }

    Term* mk_ite_var(Term* cond, Term* then_t, Term* else_t,
                     std::optional<uint32_t> signed_w = std::nullopt,
                     std::optional<uint32_t> unsigned_w = std::nullopt) {
        if (cond == th_.true_term()) return then_t;
        if (cond == th_.false_term()) return else_t;
        if (then_t == else_t) return then_t;
        TermVariable* v = th_.create_fresh_term_variable("sbvt", int_s_);
        if (signed_w.has_value()) add_signed_range(v, *signed_w);
        if (unsigned_w.has_value()) add_unsigned_range(v, *unsigned_w);
        axioms_.push_back(th_.mk_implies(cond, th_.mk_eq(v, then_t)));
        axioms_.push_back(th_.mk_implies(th_.mk_not(cond), th_.mk_eq(v, else_t)));
        ++ite_count_;
        return v;
    }

    // Convert signed Int term in [-2^(w-1), 2^(w-1)-1] -> unsigned Int term in [0, 2^w-1].
    Term* to_uint(Term* s, uint32_t w) {
        if (w == 0) return th_.numeral(0, int_s_);
        BigInt cv;
        if (extract_int_const_val(s, cv)) {
            return th_.numeral(BigInt::smt_mod(cv, BigInt::pow2(w)), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        Term* zero = th_.numeral(0, int_s_);
        return mk_ite_var(
            th_.term(th_.get_function(smtlib::GEQ, i2), s, zero),
            s,
            th_.term(th_.get_function(smtlib::PLUS, i2), s, mk_pow2(w)),
            std::nullopt, w);
    }

    // Convert unsigned Int term in [0, 2^w-1] -> signed Int term in [-2^(w-1), 2^(w-1)-1].
    Term* from_uint(Term* u, uint32_t w) {
        if (w == 0) return th_.numeral(0, int_s_);
        BigInt cv;
        if (extract_int_const_val(u, cv)) {
            return th_.numeral(to_signed_bigint(cv, w), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        Term* half = mk_pow2(w - 1);
        return mk_ite_var(
            th_.term(th_.get_function(smtlib::LT, i2), u, half),
            u,
            th_.term(th_.get_function(smtlib::MINUS, i2), u, mk_pow2(w)),
            w);
    }

    // Exact signed modular reduction of `expr` into [-2^(w-1), 2^(w-1)-1] via fresh (q, r).
    Term* linear_smod_pow2(Term* expr, uint32_t w,
                           std::optional<BigInt> lo_q = std::nullopt,
                           std::optional<BigInt> hi_q = std::nullopt) {
        if (w == 0) return th_.numeral(0, int_s_);
        BigInt cv;
        if (extract_int_const_val(expr, cv)) {
            return th_.numeral(to_signed_bigint(cv, w), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        TermVariable* r = th_.create_fresh_term_variable("sbmr", int_s_);
        TermVariable* q = th_.create_fresh_term_variable("sbmq", int_s_);
        add_signed_range(r, w);
        if (lo_q.has_value()) {
            axioms_.push_back(th_.term(th_.get_function(smtlib::GEQ, i2), q, th_.numeral(*lo_q, int_s_)));
        }
        if (hi_q.has_value()) {
            axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), q, th_.numeral(*hi_q, int_s_)));
        }
        Term* qm = th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(w));
        axioms_.push_back(th_.mk_eq(expr, th_.term(th_.get_function(smtlib::PLUS, i2), qm, r)));
        return r;
    }

    // Exact unsigned modular reduction into [0, 2^w-1] (used for bitwise masks / extract / shifts).
    Term* linear_umod_pow2(Term* expr, uint32_t w,
                           std::optional<BigInt> lo_q = std::nullopt,
                           std::optional<BigInt> hi_q = std::nullopt) {
        if (w == 0) return th_.numeral(0, int_s_);
        BigInt cv;
        if (extract_int_const_val(expr, cv)) {
            return th_.numeral(BigInt::smt_mod(cv, BigInt::pow2(w)), int_s_);
        }
        Sort* i2[2] = {int_s_, int_s_};
        TermVariable* r = th_.create_fresh_term_variable("ubmr", int_s_);
        TermVariable* q = th_.create_fresh_term_variable("ubmq", int_s_);
        add_unsigned_range(r, w);
        if (lo_q.has_value()) {
            axioms_.push_back(th_.term(th_.get_function(smtlib::GEQ, i2), q, th_.numeral(*lo_q, int_s_)));
        }
        if (hi_q.has_value()) {
            axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), q, th_.numeral(*hi_q, int_s_)));
        }
        Term* qm = th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(w));
        axioms_.push_back(th_.mk_eq(expr, th_.term(th_.get_function(smtlib::PLUS, i2), qm, r)));
        return r;
    }

    // Encode unsigned comparison (bvult/bvule/bvugt/bvuge) on signed-domain Int terms.
    Term* encode_unsigned_cmp(std::string_view cmp, Term* a, Term* b, uint32_t w) {
        Sort* i2[2] = {int_s_, int_s_};
        FunctionSymbol* lt_f = th_.get_function(smtlib::LT, i2);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        FunctionSymbol* gt_f = th_.get_function(smtlib::GT, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);
        Term* zero = th_.numeral(0, int_s_);

        // Zero-ITE fast path when RHS is a constant
        BigInt kb;
        if (extract_int_const_val(b, kb) && !extract_int_const_val(a, kb)) {
            extract_int_const_val(b, kb);
            bool k_nonneg = !kb.is_negative();
            if (cmp == smtlib::BVULE) {
                return k_nonneg
                           ? th_.mk_and(th_.term(geq_f, a, zero), th_.term(leq_f, a, b))
                           : th_.mk_or(th_.term(geq_f, a, zero), th_.term(leq_f, a, b));
            }
            if (cmp == smtlib::BVULT) {
                return k_nonneg
                           ? th_.mk_and(th_.term(geq_f, a, zero), th_.term(lt_f, a, b))
                           : th_.mk_or(th_.term(geq_f, a, zero), th_.term(lt_f, a, b));
            }
            if (cmp == smtlib::BVUGE) {
                return k_nonneg
                           ? th_.mk_or(th_.term(geq_f, a, b), th_.term(lt_f, a, zero))
                           : th_.mk_and(th_.term(lt_f, a, zero), th_.term(geq_f, a, b));
            }
            if (cmp == smtlib::BVUGT) {
                return k_nonneg
                           ? th_.mk_or(th_.term(gt_f, a, b), th_.term(lt_f, a, zero))
                           : th_.mk_and(th_.term(lt_f, a, zero), th_.term(gt_f, a, b));
            }
        }
        BigInt ka;
        if (extract_int_const_val(a, ka) && !extract_int_const_val(b, ka)) {
            if (cmp == smtlib::BVULE) return encode_unsigned_cmp(smtlib::BVUGE, b, a, w);
            if (cmp == smtlib::BVULT) return encode_unsigned_cmp(smtlib::BVUGT, b, a, w);
            if (cmp == smtlib::BVUGE) return encode_unsigned_cmp(smtlib::BVULE, b, a, w);
            if (cmp == smtlib::BVUGT) return encode_unsigned_cmp(smtlib::BVULT, b, a, w);
        }
        Term* ua = to_uint(a, w);
        Term* ub = to_uint(b, w);
        if (cmp == smtlib::BVULT) return th_.term(lt_f, ua, ub);
        if (cmp == smtlib::BVULE) return th_.term(leq_f, ua, ub);
        if (cmp == smtlib::BVUGT) return th_.term(gt_f, ua, ub);
        return th_.term(geq_f, ua, ub);
    }

    // Flatten modular signed linear sums (bvadd, bvsub, bvneg, constant bvmul) into a clean
    // small-coefficient signed affine expression.
    Term* encode_signed_affine_sum(Term* root, uint32_t w) {
        BigInt mod = BigInt::pow2(w);
        BigInt half = BigInt::pow2(w - 1);
        BigInt cnst(0);
        std::vector<std::pair<Term*, BigInt>> raw_terms;

        std::function<void(Term*, const BigInt&)> collect = [&](Term* node, const BigInt& mult) {
            if (mult.is_zero()) return;
            BigInt cv;
            if (extract_bv_const_val(node, cv)) {
                BigInt scv = to_signed_bigint(cv, w);
                cnst = cnst + mult * scv;
                return;
            }
            if (node->is_application()) {
                auto* app = node->as_app();
                std::string_view fn = app->function()->name();
                auto ps = app->parameters();
                if (fn == smtlib::BVADD && ps.size() >= 2) {
                    for (Term* p : ps) collect(p, mult);
                    return;
                }
                if (fn == smtlib::BVSUB && ps.size() == 2) {
                    collect(ps[0], mult);
                    collect(ps[1], -mult);
                    return;
                }
                if (fn == smtlib::BVNEG && ps.size() == 1) {
                    collect(ps[0], -mult);
                    return;
                }
                if (fn == smtlib::BVMUL && ps.size() == 2) {
                    BigInt k;
                    Term* other = nullptr;
                    if (extract_bv_const_val(ps[0], k)) other = ps[1];
                    else if (extract_bv_const_val(ps[1], k)) other = ps[0];
                    if (other) {
                        BigInt sk = to_signed_bigint(k, w);
                        BigInt abs_sk = sk.is_negative() ? -sk : sk;
                        if (mode_ == BvSignedMode::NoOverflow || abs_sk <= BigInt(16)) {
                            collect(other, mult * sk);
                            return;
                        }
                    }
                }
            }
            Term* enc = encode_bv_to_sint(node);
            BigInt ecv;
            if (extract_int_const_val(enc, ecv)) {
                cnst = cnst + mult * ecv;
            } else {
                raw_terms.emplace_back(enc, mult);
            }
        };

        collect(root, BigInt(1));

        std::vector<std::pair<Term*, BigInt>> terms;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> pos_map;
        for (const auto& [tm, k] : raw_terms) {
            auto it = pos_map.find(tm);
            if (it == pos_map.end()) {
                pos_map[tm] = terms.size();
                terms.emplace_back(tm, k);
            } else {
                terms[it->second].second = terms[it->second].second + k;
            }
        }

        std::vector<std::pair<Term*, BigInt>> compact;
        compact.reserve(terms.size());
        for (auto& [tm, k] : terms) {
            BigInt sk = (mode_ == BvSignedMode::NoOverflow) ? k : to_signed_bigint(k, w);
            if (!sk.is_zero()) compact.emplace_back(tm, sk);
        }
        BigInt sc = (mode_ == BvSignedMode::NoOverflow) ? cnst : to_signed_bigint(cnst, w);

        if (compact.empty()) {
            return th_.numeral(sc, int_s_);
        }
        if (compact.size() == 1 && compact[0].second == BigInt(1) && sc.is_zero()) {
            return compact[0].first;
        }

        Sort* i2[2] = {int_s_, int_s_};
        FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
        FunctionSymbol* minus_f = th_.get_function(smtlib::MINUS, i2);
        FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, i2);
        FunctionSymbol* geq_f = th_.get_function(smtlib::GEQ, i2);

        auto build_shifted_sum = [&](const BigInt& q) -> Term* {
            BigInt adj_c = sc - q * mod;
            Term* acc = nullptr;
            auto add_part = [&](Term* p) {
                acc = acc ? th_.term(plus_f, acc, p) : p;
            };
            for (const auto& [tm, k] : compact) {
                if (k == BigInt(1)) {
                    add_part(tm);
                } else if (k == BigInt(-1)) {
                    if (acc) {
                        acc = th_.term(minus_f, acc, tm);
                    } else {
                        acc = th_.term(mul_f, th_.numeral(-1, int_s_), tm);
                    }
                } else {
                    add_part(th_.term(mul_f, th_.numeral(k, int_s_), tm));
                }
            }
            if (!adj_c.is_zero() || !acc) {
                if (acc && adj_c.is_negative()) {
                    acc = th_.term(minus_f, acc, th_.numeral(-adj_c, int_s_));
                } else {
                    add_part(th_.numeral(adj_c, int_s_));
                }
            }
            return acc;
        };

        // Phase 1A Fast Path: zero modulo, zero ITEs, zero fresh variables!
        if (mode_ == BvSignedMode::NoOverflow) {
            return build_shifted_sum(BigInt(0));
        }

        // Phase 1B Exact Signed Modulo over x_i in [-half, half - 1]:
        BigInt smin_x = -half;
        BigInt smax_x = half - BigInt(1);
        BigInt smin = sc;
        BigInt smax = sc;
        for (const auto& [tm, k] : compact) {
            (void)tm;
            if (!k.is_negative()) {
                smin = smin + k * smin_x;
                smax = smax + k * smax_x;
            } else {
                smin = smin + k * smax_x;
                smax = smax + k * smin_x;
            }
        }
        BigInt lo_q = floor_div_pow2(smin + half, w);
        BigInt hi_q = floor_div_pow2(smax + half, w);
        BigInt span = hi_q - lo_q;

        if (span.is_zero()) {
            Term* r = build_shifted_sum(lo_q);
            add_signed_range(r, w);
            return r;
        }
        Term* base_sum = build_shifted_sum(BigInt(0));
        if (span == BigInt(1) && ite_count_ < 12) {
            BigInt cut = hi_q * mod - half;
            Term* cond = th_.term(geq_f, base_sum, th_.numeral(cut, int_s_));
            return mk_ite_var(cond, build_shifted_sum(hi_q), build_shifted_sum(lo_q), w);
        }
        if (span == BigInt(2) && ite_count_ < 8) {
            BigInt mid_q = lo_q + BigInt(1);
            BigInt cut1 = mid_q * mod - half;
            BigInt cut2 = hi_q * mod - half;
            Term* cond2 = th_.term(geq_f, base_sum, th_.numeral(cut2, int_s_));
            Term* hi_branch = mk_ite_var(cond2, build_shifted_sum(hi_q), build_shifted_sum(mid_q), w);
            Term* cond1 = th_.term(geq_f, base_sum, th_.numeral(cut1, int_s_));
            return mk_ite_var(cond1, hi_branch, build_shifted_sum(lo_q), w);
        }
        return linear_smod_pow2(base_sum, w, lo_q, hi_q);
    }

    // Create a UF site in unsigned domain [0, 2^w-1] and convert result back to signed domain.
    Term* mk_uf_bv_op_signed(std::string_view op, uint32_t w, Term* sa, Term* sb, Term* orig_bv) {
        Term* ua = to_uint(sa, w);
        Term* ub = to_uint(sb, w);
        BigInt va, vb;
        if (extract_int_const_val(ua, va) && extract_int_const_val(ub, vb)) {
            BigInt rv;
            if (ChcBvEncoding::eval_concrete_bv_op(op, w, va, vb, rv)) {
                return th_.numeral(to_signed_bigint(rv, w), int_s_);
            }
        }
        // Exact QF_LIA lowering for common bvand constant masks (zero UF abstraction)
        if (op == smtlib::BVAND && (extract_int_const_val(ua, va) || extract_int_const_val(ub, vb))) {
            bool b_const = extract_int_const_val(ub, vb);
            Term* var_u = b_const ? ua : ub;
            BigInt mask = b_const ? vb : va;
            BigInt full = BigInt::pow2(w) - BigInt(1);
            if (mask.is_zero()) return th_.numeral(0, int_s_);
            if (mask == full) return b_const ? sa : sb;
            for (uint32_t k = 1; k < w; ++k) {
                if (mask == BigInt::pow2(k) - BigInt(1)) {
                    Term* ures = linear_umod_pow2(var_u, k, BigInt(0), BigInt::pow2(w - k) - BigInt(1));
                    // Result fits in [0, 2^k - 1] <= [0, 2^(w-1) - 1]: already signed non-negative!
                    return ures;
                }
            }
            for (uint32_t k = 1; k < w; ++k) {
                if (mask == BigInt::pow2(w) - BigInt::pow2(k)) {
                    Sort* i2_loc[2] = {int_s_, int_s_};
                    TermVariable* r = th_.create_fresh_term_variable("sbamr", int_s_);
                    TermVariable* q = th_.create_fresh_term_variable("sbamq", int_s_);
                    add_unsigned_range(r, k);
                    add_unsigned_range(q, w - k);
                    Term* hi = th_.term(th_.get_function(smtlib::MUL, i2_loc), q, mk_pow2(k));
                    axioms_.push_back(
                        th_.mk_eq(var_u, th_.term(th_.get_function(smtlib::PLUS, i2_loc), hi, r)));
                    return from_uint(hi, w);
                }
            }
        }

        has_uf_ = true;
        Sort* i2[2] = {int_s_, int_s_};
        std::string uf_name = "@chc_sbv_" + std::string(op) + "_" + std::to_string(w);
        FunctionSymbol* ufs = th_.get_or_create_instantiated_fun(
            uf_name, {}, i2, int_s_,
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        Term* ures = th_.term(ufs, ua, ub);
        add_unsigned_range(ures, w);

        // Sound basic algebraic axioms in unsigned domain [0, 2^w-1]
        Term* zero = th_.numeral(0, int_s_);
        Term* full = th_.numeral(BigInt::pow2(w) - BigInt(1), int_s_);
        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
        if (op == smtlib::BVAND) {
            axioms_.push_back(th_.term(leq_f, ures, ua));
            axioms_.push_back(th_.term(leq_f, ures, ub));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, ub), th_.mk_eq(ures, ua)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, zero), th_.mk_eq(ures, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, zero), th_.mk_eq(ures, zero)));
        } else if (op == smtlib::BVOR) {
            axioms_.push_back(th_.term(leq_f, ua, ures));
            axioms_.push_back(th_.term(leq_f, ub, ures));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, ub), th_.mk_eq(ures, ua)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, zero), th_.mk_eq(ures, ub)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, zero), th_.mk_eq(ures, ua)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, full), th_.mk_eq(ures, full)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, full), th_.mk_eq(ures, full)));
        } else if (op == smtlib::BVXOR) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, ub), th_.mk_eq(ures, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, zero), th_.mk_eq(ures, ub)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, zero), th_.mk_eq(ures, ua)));
        } else if (op == smtlib::BVMUL) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, zero), th_.mk_eq(ures, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, zero), th_.mk_eq(ures, zero)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, th_.numeral(1, int_s_)), th_.mk_eq(ures, ub)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, th_.numeral(1, int_s_)), th_.mk_eq(ures, ua)));
        } else if (op == smtlib::BVSHL || op == smtlib::BVLSHR || op == smtlib::BVASHR) {
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ub, zero), th_.mk_eq(ures, ua)));
            axioms_.push_back(th_.mk_implies(th_.mk_eq(ua, zero), th_.mk_eq(ures, zero)));
        }

        sites_.push_back(BvOpSite{cid_, std::string(op), w, ua, ub, ures, orig_bv, 0});
        return from_uint(ures, w);
    }

    Term* encode_var(TermVariable* v) {
        if (auto it = var_map_.find(v); it != var_map_.end()) return it->second;
        Sort* rs = v->sort()->real_sort();
        if (rs->is_bitvec_sort()) {
            TermVariable* iv = th_.create_fresh_term_variable("sbvi", int_s_);
            var_map_[v] = iv;
            add_signed_range(iv, rs->bitvec_width());
            return iv;
        }
        var_map_[v] = v;
        return v;
    }

    Term* encode_bv_to_sint(Term* t) {
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;
        const uint32_t w = t->sort()->real_sort()->bitvec_width();
        Sort* i2[2] = {int_s_, int_s_};
        Term* res = nullptr;

        if (t->is_constant() && t->as_const()->is_bitvec()) {
            res = th_.numeral(to_signed_bigint(t->as_const()->as_bigint(), w), int_s_);
        } else if (t->is_variable()) {
            res = encode_var(t->as_var());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();

            if (fn == smtlib::ITE && ps.size() == 3) {
                res = mk_ite_var(encode_term(ps[0]), encode_bv_to_sint(ps[1]), encode_bv_to_sint(ps[2]), w);
            } else if ((fn == smtlib::INT_TO_BV || fn == smtlib::NAT2BV || fn == "int2bv") && ps.size() == 1) {
                Term* iv = encode_term(ps[0]);
                res = (mode_ == BvSignedMode::NoOverflow) ? iv : linear_smod_pow2(iv, w);
            } else if ((fn == smtlib::BVADD && ps.size() >= 2) ||
                       (fn == smtlib::BVSUB && ps.size() == 2) ||
                       (fn == smtlib::BVNEG && ps.size() == 1)) {
                res = encode_signed_affine_sum(t, w);
            } else if (fn == smtlib::BVNOT && ps.size() == 1) {
                // Exact two's complement identity for all bitwidths w >= 1: ~a == -1 - a!
                Term* a = encode_bv_to_sint(ps[0]);
                BigInt av;
                if (extract_int_const_val(a, av)) {
                    res = th_.numeral(BigInt(-1) - av, int_s_);
                } else {
                    res = th_.term(th_.get_function(smtlib::MINUS, i2), th_.numeral(-1, int_s_), a);
                }
            } else if (fn == smtlib::BVMUL && ps.size() >= 2) {
                Term* acc = encode_bv_to_sint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    Term* b = encode_bv_to_sint(ps[i]);
                    BigInt va, vb;
                    bool ca = extract_int_const_val(acc, va);
                    bool cb = extract_int_const_val(b, vb);
                    if (ca && cb) {
                        BigInt prod = va * vb;
                        acc = th_.numeral(
                            (mode_ == BvSignedMode::NoOverflow) ? prod : to_signed_bigint(prod, w), int_s_);
                    } else if (ca || cb) {
                        Term* varg = ca ? b : acc;
                        BigInt sk = ca ? va : vb;
                        if (sk.is_zero()) {
                            acc = th_.numeral(0, int_s_);
                        } else if (sk == BigInt(1)) {
                            acc = varg;
                        } else {
                            Term* prod = th_.term(th_.get_function(smtlib::MUL, i2),
                                                  th_.numeral(sk, int_s_), varg);
                            if (mode_ == BvSignedMode::NoOverflow) {
                                acc = prod;
                            } else {
                                BigInt half = BigInt::pow2(w - 1);
                                BigInt smin = sk.is_negative() ? (sk * (half - BigInt(1))) : (sk * (-half));
                                BigInt smax = sk.is_negative() ? (sk * (-half)) : (sk * (half - BigInt(1)));
                                acc = linear_smod_pow2(prod, w,
                                                       floor_div_pow2(smin + half, w),
                                                       floor_div_pow2(smax + half, w));
                            }
                        }
                    } else {
                        acc = mk_uf_bv_op_signed(smtlib::BVMUL, w, acc, b, t);
                    }
                }
                res = acc;
            } else if (fn == smtlib::SIGN_EXTEND && ps.size() == 1) {
                // Identity in signed domain! Zero ITEs!
                res = encode_bv_to_sint(ps[0]);
            } else if (fn == smtlib::ZERO_EXTEND && ps.size() == 1) {
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* a = encode_bv_to_sint(ps[0]);
                if (w == ow) {
                    res = a;
                } else {
                    // Unsigned value in [0, 2^ow - 1] strictly fits inside signed [0, 2^(w-1) - 1]!
                    res = to_uint(a, ow);
                }
            } else if (fn == smtlib::CONCAT && ps.size() >= 2) {
                std::vector<Term*> pieces;
                std::function<void(Term*)> collect_concat = [&](Term* node) {
                    if (node->is_application() && node->as_app()->function()->name() == smtlib::CONCAT &&
                        node->as_app()->num_params() >= 2) {
                        for (Term* p : node->as_app()->parameters()) collect_concat(p);
                    } else {
                        pieces.push_back(node);
                    }
                };
                collect_concat(t);

                // Detect sign-extension encoded as repeated concat of sign-bit extract
                bool is_sext = false;
                if (pieces.size() >= 2) {
                    Term* base = pieces.back();
                    uint32_t ow = base->sort()->real_sort()->bitvec_width();
                    if (ow >= 1) {
                        std::string msb_s = std::to_string(ow - 1);
                        is_sext = true;
                        for (size_t pi = 0; pi + 1 < pieces.size(); ++pi) {
                            Term* p = pieces[pi];
                            if (!p->is_application() ||
                                p->as_app()->function()->name() != smtlib::EXTRACT ||
                                p->as_app()->num_params() != 1 ||
                                p->as_app()->param(0) != base ||
                                p->as_app()->function()->indices().size() != 2 ||
                                p->as_app()->function()->indices()[0] != msb_s ||
                                p->as_app()->function()->indices()[1] != msb_s) {
                                is_sext = false;
                                break;
                            }
                        }
                    }
                }
                if (is_sext) {
                    res = encode_bv_to_sint(pieces.back());
                } else {
                    BigInt c_acc(0);
                    Term* uacc = nullptr;
                    uint32_t shift = 0;
                    FunctionSymbol* plus_f = th_.get_function(smtlib::PLUS, i2);
                    FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, i2);
                    for (size_t pi = pieces.size(); pi-- > 0;) {
                        Term* p = pieces[pi];
                        uint32_t pw = p->sort()->real_sort()->bitvec_width();
                        Term* up = to_uint(encode_bv_to_sint(p), pw);
                        BigInt wt = BigInt::pow2(shift);
                        BigInt pv;
                        if (extract_int_const_val(up, pv)) {
                            c_acc = c_acc + pv * wt;
                        } else {
                            Term* part = (wt == BigInt(1)) ? up : th_.term(mul_f, up, th_.numeral(wt, int_s_));
                            uacc = uacc ? th_.term(plus_f, uacc, part) : part;
                        }
                        shift += pw;
                    }
                    if (!c_acc.is_zero() || !uacc) {
                        Term* ct = th_.numeral(c_acc, int_s_);
                        uacc = uacc ? th_.term(plus_f, uacc, ct) : ct;
                    }
                    res = from_uint(uacc, w);
                }
            } else if (fn == smtlib::EXTRACT && ps.size() == 1 && fs->indices().size() == 2) {
                uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[0])));
                uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[1])));
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* sa = encode_bv_to_sint(ps[0]);
                BigInt sav;
                if (lo == 0 && hi == ow - 1) {
                    res = sa;
                } else if (extract_int_const_val(sa, sav)) {
                    BigInt uv = BigInt::smt_mod(sav, BigInt::pow2(ow));
                    BigInt out(0);
                    for (uint32_t b = lo; b <= hi; ++b) {
                        if (uv.test_bit(b)) out = out + BigInt::pow2(b - lo);
                    }
                    res = th_.numeral(to_signed_bigint(out, hi - lo + 1), int_s_);
                } else if (lo == ow - 1 && hi == ow - 1) {
                    // Sign-bit extraction into signed 1-bit domain [-1, 0]: negative -> -1 (#b1), else 0 (#b0)
                    res = mk_ite_var(
                        th_.term(th_.get_function(smtlib::LT, i2), sa, th_.numeral(0, int_s_)),
                        th_.numeral(-1, int_s_),
                        th_.numeral(0, int_s_), 1);
                } else {
                    uint32_t rw = hi - lo + 1;
                    Term* ua = to_uint(sa, ow);
                    TermVariable* mid = th_.create_fresh_term_variable("sexm", int_s_);
                    add_unsigned_range(mid, rw);
                    Term* rhs = th_.term(th_.get_function(smtlib::MUL, i2), mid, mk_pow2(lo));
                    if (lo > 0) {
                        TermVariable* lor = th_.create_fresh_term_variable("sexl", int_s_);
                        add_unsigned_range(lor, lo);
                        rhs = th_.term(th_.get_function(smtlib::PLUS, i2), rhs, lor);
                    }
                    if (hi + 1 < ow) {
                        TermVariable* hiq = th_.create_fresh_term_variable("sexh", int_s_);
                        add_unsigned_range(hiq, ow - (hi + 1));
                        rhs = th_.term(th_.get_function(smtlib::PLUS, i2),
                                       th_.term(th_.get_function(smtlib::MUL, i2), hiq, mk_pow2(hi + 1)),
                                       rhs);
                    }
                    axioms_.push_back(th_.mk_eq(ua, rhs));
                    res = from_uint(mid, rw);
                }
            } else if (fn == smtlib::BVSHL && ps.size() == 2) {
                Term* sa = encode_bv_to_sint(ps[0]);
                Term* sb = encode_bv_to_sint(ps[1]);
                BigInt sbv;
                if (extract_int_const_val(sb, sbv)) {
                    BigInt k = BigInt::smt_mod(sbv, BigInt::pow2(w));
                    if (k >= BigInt(w)) {
                        res = th_.numeral(0, int_s_);
                    } else if (k.is_zero()) {
                        res = sa;
                    } else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        Term* prod = th_.term(th_.get_function(smtlib::MUL, i2), sa, mk_pow2(ku));
                        BigInt half = BigInt::pow2(w - 1);
                        BigInt scale = BigInt::pow2(ku);
                        res = linear_smod_pow2(prod, w,
                                               floor_div_pow2(-scale * half + half, w),
                                               floor_div_pow2(scale * (half - BigInt(1)) + half, w));
                    }
                } else {
                    res = mk_uf_bv_op_signed(smtlib::BVSHL, w, sa, sb, t);
                }
            } else if (fn == smtlib::BVLSHR && ps.size() == 2) {
                Term* sa = encode_bv_to_sint(ps[0]);
                Term* sb = encode_bv_to_sint(ps[1]);
                BigInt sbv;
                if (extract_int_const_val(sb, sbv)) {
                    BigInt k = BigInt::smt_mod(sbv, BigInt::pow2(w));
                    if (k >= BigInt(w)) {
                        res = th_.numeral(0, int_s_);
                    } else if (k.is_zero()) {
                        res = sa;
                    } else {
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        Term* ua = to_uint(sa, w);
                        TermVariable* q = th_.create_fresh_term_variable("ssrq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("ssrr", int_s_);
                        add_unsigned_range(r, ku);
                        add_unsigned_range(q, w - ku);
                        axioms_.push_back(th_.mk_eq(
                            ua, th_.term(th_.get_function(smtlib::PLUS, i2),
                                         th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(ku)), r)));
                        // Since ku >= 1, q in [0, 2^(w-ku)-1] <= [0, 2^(w-1)-1]: already non-negative signed!
                        res = q;
                    }
                } else {
                    res = mk_uf_bv_op_signed(smtlib::BVLSHR, w, sa, sb, t);
                }
            } else if (fn == smtlib::BVASHR && ps.size() == 2) {
                Term* sa = encode_bv_to_sint(ps[0]);
                Term* sb = encode_bv_to_sint(ps[1]);
                BigInt sbv;
                if (extract_int_const_val(sb, sbv)) {
                    BigInt k = BigInt::smt_mod(sbv, BigInt::pow2(w));
                    Term* zero = th_.numeral(0, int_s_);
                    if (k.is_zero()) {
                        res = sa;
                    } else if (k >= BigInt(w)) {
                        res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sa, zero),
                                         zero, th_.numeral(-1, int_s_), w);
                    } else {
                        // Exact Euclidean division by 2^k on signed `sa` equals arithmetic right shift!
                        uint32_t ku = static_cast<uint32_t>(k.to_i64());
                        TermVariable* q = th_.create_fresh_term_variable("sarq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("sarr", int_s_);
                        add_unsigned_range(r, ku);
                        add_signed_range(q, w - ku);
                        axioms_.push_back(th_.mk_eq(
                            sa, th_.term(th_.get_function(smtlib::PLUS, i2),
                                         th_.term(th_.get_function(smtlib::MUL, i2), q, mk_pow2(ku)), r)));
                        res = q;
                    }
                } else {
                    res = mk_uf_bv_op_signed(smtlib::BVASHR, w, sa, sb, t);
                }
            } else if ((fn == smtlib::BVUDIV || fn == smtlib::BVUREM) && ps.size() == 2) {
                Term* sa = encode_bv_to_sint(ps[0]);
                Term* sb = encode_bv_to_sint(ps[1]);
                BigInt sbv;
                if (extract_int_const_val(sb, sbv)) {
                    BigInt c = BigInt::smt_mod(sbv, BigInt::pow2(w));
                    if (c.is_zero()) {
                        res = (fn == smtlib::BVUDIV) ? th_.numeral(-1, int_s_) : sa;
                    } else {
                        Term* ua = to_uint(sa, w);
                        TermVariable* q = th_.create_fresh_term_variable("sudq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("sudr", int_s_);
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), r));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), r, th_.numeral(c, int_s_)));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), th_.numeral(0, int_s_), q));
                        axioms_.push_back(th_.mk_eq(
                            ua, th_.term(th_.get_function(smtlib::PLUS, i2),
                                         th_.term(th_.get_function(smtlib::MUL, i2), q, th_.numeral(c, int_s_)), r)));
                        Term* ures = (fn == smtlib::BVUDIV) ? static_cast<Term*>(q) : static_cast<Term*>(r);
                        res = from_uint(ures, w);
                    }
                } else {
                    res = mk_uf_bv_op_signed(fn, w, sa, sb, t);
                }
            } else if ((fn == smtlib::BVSDIV || fn == smtlib::BVSREM || fn == smtlib::BVSMOD) && ps.size() == 2) {
                Term* sa = encode_bv_to_sint(ps[0]);
                Term* sb = encode_bv_to_sint(ps[1]);
                BigInt sc;
                if (extract_int_const_val(sb, sc)) {
                    Term* zero = th_.numeral(0, int_s_);
                    if (sc.is_zero()) {
                        if (fn == smtlib::BVSDIV) {
                            if (w == 1) {
                                res = th_.numeral(-1, int_s_);
                            } else {
                                res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2), sa, zero),
                                                 th_.numeral(-1, int_s_), th_.numeral(1, int_s_), w);
                            }
                        } else {
                            res = sa;
                        }
                    } else {
                        BigInt ab = sc.is_negative() ? -sc : sc;
                        Term* sa_nonneg = th_.term(th_.get_function(smtlib::GEQ, i2), sa, zero);
                        Term* neg_sa = th_.term(th_.get_function(smtlib::MINUS, i2), zero, sa);
                        Term* aa = mk_ite_var(sa_nonneg, sa, neg_sa);
                        TermVariable* q = th_.create_fresh_term_variable("ssdq", int_s_);
                        TermVariable* r = th_.create_fresh_term_variable("ssdr", int_s_);
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), zero, r));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LT, i2), r, th_.numeral(ab, int_s_)));
                        axioms_.push_back(th_.term(th_.get_function(smtlib::LEQ, i2), zero, q));
                        axioms_.push_back(th_.mk_eq(
                            aa, th_.term(th_.get_function(smtlib::PLUS, i2),
                                         th_.term(th_.get_function(smtlib::MUL, i2), q, th_.numeral(ab, int_s_)), r)));
                        if (fn == smtlib::BVSDIV) {
                            Term* neg_q = th_.term(th_.get_function(smtlib::MINUS, i2), zero, q);
                            Term* same_sign = sc.is_negative() ? th_.mk_not(sa_nonneg) : sa_nonneg;
                            Term* sq = mk_ite_var(same_sign, q, neg_q);
                            if (mode_ == BvSignedMode::ExactModulo && sc == BigInt(-1)) {
                                // INT_MIN / -1 wraps to INT_MIN in two's complement
                                BigInt half = BigInt::pow2(w - 1);
                                res = mk_ite_var(th_.term(th_.get_function(smtlib::GEQ, i2),
                                                          sq, th_.numeral(half, int_s_)),
                                                 th_.numeral(-half, int_s_), sq, w);
                            } else {
                                res = sq;
                            }
                        } else if (fn == smtlib::BVSREM) {
                            Term* neg_r = th_.term(th_.get_function(smtlib::MINUS, i2), zero, r);
                            res = mk_ite_var(sa_nonneg, r, neg_r, w);
                        } else {
                            Term* r_zero = th_.mk_eq(r, zero);
                            Term* ab_t = th_.numeral(ab, int_s_);
                            Term* non_zero_sm = nullptr;
                            if (!sc.is_negative()) {
                                non_zero_sm = mk_ite_var(sa_nonneg, r,
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), ab_t, r));
                            } else {
                                non_zero_sm = mk_ite_var(sa_nonneg,
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), r, ab_t),
                                                         th_.term(th_.get_function(smtlib::MINUS, i2), zero, r));
                            }
                            res = mk_ite_var(r_zero, zero, non_zero_sm, w);
                        }
                    }
                } else {
                    res = mk_uf_bv_op_signed(fn, w, sa, sb, t);
                }
            } else if ((fn == smtlib::ROTATE_LEFT || fn == smtlib::ROTATE_RIGHT) &&
                       ps.size() == 1 && fs->indices().size() == 1) {
                uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[0])));
                uint32_t rl = (w > 0) ? (k % w) : 0;
                if (fn == smtlib::ROTATE_RIGHT && rl > 0) rl = w - rl;
                Term* sa = encode_bv_to_sint(ps[0]);
                if (rl == 0) {
                    res = sa;
                } else {
                    uint32_t lo_w = w - rl;
                    Term* ua = to_uint(sa, w);
                    TermVariable* hi = th_.create_fresh_term_variable("srth", int_s_);
                    TermVariable* lo = th_.create_fresh_term_variable("srtl", int_s_);
                    add_unsigned_range(hi, rl);
                    add_unsigned_range(lo, lo_w);
                    axioms_.push_back(th_.mk_eq(
                        ua, th_.term(th_.get_function(smtlib::PLUS, i2),
                                     th_.term(th_.get_function(smtlib::MUL, i2), hi, mk_pow2(lo_w)), lo)));
                    Term* urot = th_.term(th_.get_function(smtlib::PLUS, i2),
                                          th_.term(th_.get_function(smtlib::MUL, i2), lo, mk_pow2(rl)), hi);
                    res = from_uint(urot, w);
                }
            } else if (fn == smtlib::REPEAT && ps.size() == 1 && fs->indices().size() == 1) {
                uint32_t rep = static_cast<uint32_t>(std::stoul(std::string(fs->indices()[0])));
                uint32_t ow = ps[0]->sort()->real_sort()->bitvec_width();
                Term* sa = encode_bv_to_sint(ps[0]);
                if (rep <= 1) {
                    res = sa;
                } else {
                    BigInt mult(0);
                    for (uint32_t ri = 0; ri < rep; ++ri) mult = mult + BigInt::pow2(ri * ow);
                    Term* ua = to_uint(sa, ow);
                    res = from_uint(th_.term(th_.get_function(smtlib::MUL, i2), ua, th_.numeral(mult, int_s_)), w);
                }
            } else if (fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR) {
                Term* acc = encode_bv_to_sint(ps[0]);
                for (size_t i = 1; i < ps.size(); ++i) {
                    acc = mk_uf_bv_op_signed(fn, w, acc, encode_bv_to_sint(ps[i]), t);
                }
                res = acc;
            } else if (fn == smtlib::BVNAND && ps.size() == 2) {
                Term* a = mk_uf_bv_op_signed(smtlib::BVAND, w, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2), th_.numeral(-1, int_s_), a);
            } else if (fn == smtlib::BVNOR && ps.size() == 2) {
                Term* a = mk_uf_bv_op_signed(smtlib::BVOR, w, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2), th_.numeral(-1, int_s_), a);
            } else if (fn == smtlib::BVXNOR && ps.size() == 2) {
                Term* a = mk_uf_bv_op_signed(smtlib::BVXOR, w, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), t);
                res = th_.term(th_.get_function(smtlib::MINUS, i2), th_.numeral(-1, int_s_), a);
            } else if (fn == smtlib::BVCOMP && ps.size() == 2) {
                // Signed 1-bit domain: #b1 == -1, #b0 == 0
                res = mk_ite_var(th_.mk_eq(encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1])),
                                 th_.numeral(-1, int_s_), th_.numeral(0, int_s_), 1);
            } else {
                std::vector<Sort*> lps;
                std::vector<Term*> largs;
                for (Term* p : ps) {
                    Sort* ps_r = p->sort()->real_sort();
                    lps.push_back(ps_r->is_bitvec_sort() ? int_s_ : p->sort());
                    largs.push_back(encode_term(p));
                }
                FunctionSymbol* lf = th_.get_or_create_instantiated_fun(
                    "@chc_sbvu_" + std::string(fn) + "_" + std::to_string(w), {}, lps, int_s_,
                    FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                res = th_.term(lf, largs);
                add_signed_range(res, w);
                if (!fs->is_uninterpreted()) has_uf_ = true;
            }
        }
        if (!res) {
            TermVariable* fv = th_.create_fresh_term_variable("sbvf", int_s_);
            add_signed_range(fv, w);
            res = fv;
            has_uf_ = true;
        }
        cache_[t] = res;
        return res;
    }

    Term* encode_term(Term* t) {
        if (!t) return nullptr;
        if (t->sort()->real_sort()->is_bitvec_sort()) return encode_bv_to_sint(t);
        if (auto it = cache_.find(t); it != cache_.end()) return it->second;

        Sort* i2[2] = {int_s_, int_s_};
        Term* res = t;

        if (t->is_variable()) {
            res = encode_var(t->as_var());
        } else if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();

            if (fn == smtlib::SBV_TO_INT && ps.size() == 1) {
                res = encode_bv_to_sint(ps[0]);
            } else if ((fn == smtlib::BV2NAT || fn == smtlib::UBV_TO_INT || fn == "bv2int") && ps.size() == 1) {
                res = to_uint(encode_bv_to_sint(ps[0]), ps[0]->sort()->real_sort()->bitvec_width());
            } else if (fn == smtlib::BVSLT && ps.size() == 2) {
                // Direct QF_LIA comparison: ZERO ITEs!
                res = th_.term(th_.get_function(smtlib::LT, i2), encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]));
            } else if (fn == smtlib::BVSLE && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::LEQ, i2), encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]));
            } else if (fn == smtlib::BVSGT && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::GT, i2), encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]));
            } else if (fn == smtlib::BVSGE && ps.size() == 2) {
                res = th_.term(th_.get_function(smtlib::GEQ, i2), encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]));
            } else if (fn == smtlib::BVULT && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_unsigned_cmp(smtlib::BVULT, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), w);
            } else if (fn == smtlib::BVULE && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_unsigned_cmp(smtlib::BVULE, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), w);
            } else if (fn == smtlib::BVUGT && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_unsigned_cmp(smtlib::BVUGT, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), w);
            } else if (fn == smtlib::BVUGE && ps.size() == 2) {
                uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                res = encode_unsigned_cmp(smtlib::BVUGE, encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]), w);
            } else if (fn == smtlib::EQUALS && ps.size() >= 2 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
                if (ps.size() == 2) {
                    res = th_.mk_eq(encode_bv_to_sint(ps[0]), encode_bv_to_sint(ps[1]));
                } else {
                    std::vector<Term*> eqs;
                    eqs.reserve(ps.size() - 1);
                    Term* prev = encode_bv_to_sint(ps[0]);
                    for (size_t i = 1; i < ps.size(); ++i) {
                        Term* cur_e = encode_bv_to_sint(ps[i]);
                        eqs.push_back(th_.mk_eq(prev, cur_e));
                        prev = cur_e;
                    }
                    res = mk_conj(th_, eqs);
                }
            } else if (fn == smtlib::DISTINCT && ps.size() >= 2 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
                std::vector<Term*> args;
                args.reserve(ps.size());
                for (Term* p : ps) args.push_back(encode_bv_to_sint(p));
                res = th_.mk_distinct(args);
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
                    if (fn == smtlib::AND) res = mk_conj(th_, args);
                    else if (fn == smtlib::OR) res = mk_disj(th_, args);
                    else if (fn == smtlib::NOT && args.size() == 1) res = th_.mk_not(args[0]);
                    else if (fn == smtlib::IMPLIES && args.size() == 2) res = th_.mk_implies(args[0], args[1]);
                    else if (fn == smtlib::EQUALS && args.size() == 2) res = th_.mk_eq(args[0], args[1]);
                    else if (fn == smtlib::DISTINCT) res = th_.mk_distinct(args);
                    else if (fs->is_uninterpreted()) {
                        std::vector<Sort*> lps;
                        for (Term* a : args) lps.push_back(a->sort());
                        Sort* lret = fs->return_sort()->real_sort()->is_bitvec_sort() ? int_s_ : fs->return_sort();
                        FunctionSymbol* lf = th_.get_or_create_instantiated_fun(
                            "@chc_sbvuf_" + std::string(fn), {}, lps, lret,
                            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
                        res = th_.term(lf, args);
                    } else {
                        res = th_.term(fs, args);
                    }
                }
            }
        } else if (t->is_let()) {
            res = encode_term(formula_unlet(t));
        } else if (t->is_annotated()) {
            res = encode_term(t->as_annot()->subterm());
        } else if (t->is_quantified()) {
            auto* q = t->as_quant();
            std::vector<TermVariable*> nvars;
            nvars.reserve(q->variables().size());
            for (TermVariable* v : q->variables()) {
                Term* ev = encode_var(v);
                nvars.push_back(ev->is_variable() ? ev->as_var() : v);
            }
            res = th_.quantified_formula(q->quantifier(), nvars, encode_term(q->subformula()));
        }

        cache_[t] = res;
        return res;
    }

    const std::vector<Term*>& axioms() const noexcept { return axioms_; }

private:
    Theory& th_;
    Sort* int_s_;
    uint32_t cid_;
    BvSignedMode mode_;
    std::vector<BvOpSite>& sites_;
    bool& has_uf_;
    std::unordered_map<TermVariable*, Term*> var_map_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache_;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> bounded_;
    std::vector<Term*> axioms_;
    uint32_t ite_count_ = 0;
};

// =========================================================================
// Signed Int-to-BV Back-Translator (Overflow-Free sign_extend Widening)
// =========================================================================

class SignedIntToBvBackTranslator {
public:
    SignedIntToBvBackTranslator(
        Theory& th,
        const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& bv_vars)
        : th_(th), bv_vars_(bv_vars) {}

    Term* translate_formula(Term* f) {
        if (!f) return th_.true_term();
        return simplify_chc_term(th_, translate_node(f));
    }

private:
    Term* resize_bv_signed(Term* bv_term, uint32_t target_w) {
        uint32_t cur_w = bv_term->sort()->real_sort()->bitvec_width();
        if (cur_w == target_w) return bv_term;
        if (cur_w < target_w) {
            std::string ext = std::to_string(target_w - cur_w);
            std::string_view idx[1] = {ext};
            Term* a[1] = {bv_term};
            return th_.term(smtlib::SIGN_EXTEND, idx, nullptr, a);
        }
        std::string hi = std::to_string(target_w - 1);
        std::string_view idxs[2] = {hi, "0"};
        Term* a[1] = {bv_term};
        return th_.term(smtlib::EXTRACT, idxs, nullptr, a);
    }

    Term* mk_signed_bv_const(const BigInt& signed_val, uint32_t w) {
        return th_.bitvec_const(BigInt::smt_mod(signed_val, BigInt::pow2(w)), w);
    }

    // Standard SMT-LIB 2.6 / Z3-compatible fallback for signed Int value of BV var
    Term* mk_signed_bv_to_int_fallback(Term* bv_term, uint32_t w) {
        Sort* int_s = th_.int_sort();
        Sort* i2[2] = {int_s, int_s};
        Term* a1[1] = {bv_term};
        Term* u_int = th_.term(smtlib::BV2NAT, a1);
        Term* zero_bv = th_.bitvec_const(BigInt(0), w);
        Term* cmp_a[2] = {bv_term, zero_bv};
        Term* is_neg = th_.term(smtlib::BVSLT, cmp_a);
        Term* sub = th_.term(th_.get_function(smtlib::MINUS, i2), u_int, th_.numeral(BigInt::pow2(w), int_s));
        return th_.mk_ite(is_neg, sub, u_int);
    }

    bool is_signed_bv_var(Term* t, TermVariable*& out_bv, uint32_t& out_w) const {
        if (!t || !t->is_variable()) return false;
        auto it = bv_vars_.find(t->as_var());
        if (it == bv_vars_.end()) return false;
        out_bv = it->second.first;
        out_w = it->second.second;
        return true;
    }

    bool is_pure_bv_affine(Term* root) const {
        std::vector<Term*> stk{root};
        while (!stk.empty()) {
            Term* t = stk.back();
            stk.pop_back();
            if (!t) continue;
            BigInt cv;
            if (extract_int_const_val(t, cv)) continue;
            TermVariable* bv = nullptr;
            uint32_t w = 0;
            if (is_signed_bv_var(t, bv, w)) continue;
            if (t->is_application()) {
                std::string_view fn = t->as_app()->function()->name();
                if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::MUL) {
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    continue;
                }
            }
            return false;
        }
        return true;
    }

    // Translate affine Int term modulo 2^k into pure k-bit BV (exact ring homomorphism).
    Term* try_translate_affine_mod_pow2(Term* expr, uint32_t k) {
        if (!is_pure_bv_affine(expr)) return nullptr;
        SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
        if (!aff.constant().is_integral()) return nullptr;
        BigInt mod = BigInt::pow2(k);
        std::vector<Term*> parts;
        for (const auto& entry : aff.summands()) {
            Term* st = entry.key;
            const Rational& coeff = entry.value;
            if (!st || !coeff.is_integral()) return nullptr;
            TermVariable* bv = nullptr;
            uint32_t lw = 0;
            if (!is_signed_bv_var(st, bv, lw)) return nullptr;
            BigInt cm = BigInt::smt_mod(coeff.numerator(), mod);
            if (cm.is_zero()) continue;
            Term* resized = resize_bv_signed(bv, k);
            if (cm == BigInt(1)) {
                parts.push_back(resized);
            } else {
                Term* ma[2] = {th_.bitvec_const(cm, k), resized};
                parts.push_back(th_.term(smtlib::BVMUL, ma));
            }
        }
        BigInt c = BigInt::smt_mod(aff.constant().numerator(), mod);
        if (!c.is_zero() || parts.empty()) {
            parts.push_back(th_.bitvec_const(c, k));
        }
        Term* acc = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) {
            Term* aa[2] = {acc, parts[i]};
            acc = th_.term(smtlib::BVADD, aa);
        }
        return acc;
    }

    // Translate signed linear Int atom `lhs op rhs` into exact overflow-free pure signed BitVec!
    Term* translate_pure_signed_arith_atom(std::string_view op, Term* lhs, Term* rhs) {
        if (!is_pure_bv_affine(lhs) || !is_pure_bv_affine(rhs)) return nullptr;

        Sort* int_s = th_.int_sort();
        Sort* i2[2] = {int_s, int_s};
        Term* diff_t = th_.term(th_.get_function(smtlib::MINUS, i2), lhs, rhs);
        SMTAffineTerm aff = SMTAffineTerm::from_term(diff_t);
        if (!aff.constant().is_integral()) return nullptr;

        // Normalize `diff op 0` so op in {=, <=, <}
        bool negate_all = (op == smtlib::GEQ || op == smtlib::GT);
        if (negate_all) {
            op = (op == smtlib::GEQ) ? smtlib::LEQ : smtlib::LT;
        }

        std::vector<std::pair<TermVariable*, std::pair<uint32_t, BigInt>>> terms;
        uint32_t max_orig_w = 1;
        BigInt abs_max(0);

        for (const auto& entry : aff.summands()) {
            Term* st = entry.key;
            const Rational& coeff = entry.value;
            if (!st || !coeff.is_integral()) return nullptr;
            TermVariable* bv = nullptr;
            uint32_t w = 0;
            if (!is_signed_bv_var(st, bv, w)) return nullptr;
            BigInt c = negate_all ? -coeff.numerator() : coeff.numerator();
            if (c.is_zero()) continue;
            terms.emplace_back(bv, std::make_pair(w, c));
            max_orig_w = std::max(max_orig_w, w);
            BigInt ac = c.is_negative() ? -c : c;
            abs_max = abs_max + ac * BigInt::pow2(w - 1);
        }

        BigInt cnst = negate_all ? -aff.constant().numerator() : aff.constant().numerator();
        BigInt abs_c = cnst.is_negative() ? -cnst : cnst;
        abs_max = abs_max + abs_c;

        // Constant-only atom: cnst op 0
        if (terms.empty()) {
            if (op == smtlib::EQUALS) return cnst.is_zero() ? th_.true_term() : th_.false_term();
            if (op == smtlib::LEQ) return (cnst <= BigInt(0)) ? th_.true_term() : th_.false_term();
            if (op == smtlib::LT) return cnst.is_negative() ? th_.true_term() : th_.false_term();
            return nullptr;
        }

        // Fast native-width clean forms:
        // 1) Single variable: (+1)*x + cnst op 0  <=>  x op (-cnst)
        //                     (-1)*x + cnst op 0  <=>  cnst op x
        if (terms.size() == 1 && (terms[0].second.second == BigInt(1) || terms[0].second.second == BigInt(-1))) {
            TermVariable* bv = terms[0].first;
            uint32_t w = terms[0].second.first;
            bool pos = (terms[0].second.second == BigInt(1));
            BigInt smin = -BigInt::pow2(w - 1);
            BigInt smax = BigInt::pow2(w - 1) - BigInt(1);

            if (op == smtlib::EQUALS) {
                BigInt target = pos ? -cnst : cnst;
                if (target < smin || target > smax) return th_.false_term();
                return th_.mk_eq(bv, mk_signed_bv_const(target, w));
            }
            if (pos) {
                // x <= bound  or  x < bound  (where bound = -cnst)
                BigInt bound = -cnst;
                if (op == smtlib::LT) bound = bound - BigInt(1); // x <= bound
                if (bound >= smax) return th_.true_term();
                if (bound < smin) return th_.false_term();
                Term* args[2] = {bv, mk_signed_bv_const(bound, w)};
                return th_.term(smtlib::BVSLE, args);
            } else {
                // -x + cnst <= 0  <=>  x >= cnst
                // -x + cnst <  0  <=>  x >= cnst + 1
                BigInt bound = (op == smtlib::LT) ? (cnst + BigInt(1)) : cnst;
                if (bound <= smin) return th_.true_term();
                if (bound > smax) return th_.false_term();
                Term* args[2] = {bv, mk_signed_bv_const(bound, w)};
                return th_.term(smtlib::BVSGE, args);
            }
        }

        // 2) Pure 2-variable comparison of matching width: x - y op 0
        if (terms.size() == 2 && cnst.is_zero() && terms[0].second.first == terms[1].second.first) {
            const BigInt& c0 = terms[0].second.second;
            const BigInt& c1 = terms[1].second.second;
            if ((c0 == BigInt(1) && c1 == BigInt(-1)) || (c0 == BigInt(-1) && c1 == BigInt(1))) {
                Term* x = (c0 == BigInt(1)) ? terms[0].first : terms[1].first;
                Term* y = (c0 == BigInt(1)) ? terms[1].first : terms[0].first;
                Term* args[2] = {x, y};
                if (op == smtlib::EQUALS) return th_.mk_eq(x, y);
                if (op == smtlib::LEQ) return th_.term(smtlib::BVSLE, args);
                if (op == smtlib::LT) return th_.term(smtlib::BVSLT, args);
            }
        }

        // 3) General overflow-free signed widening to width W:
        //    abs_max = |cnst| + sum |c_i| * 2^(w_i - 1)  <  2^(W - 1)
        //    so NO term or partial sum can ever overflow signed W-bit two's complement!
        uint32_t W = std::max(max_orig_w, bigint_bit_length(abs_max) + 2);
        if (W > 256) return nullptr;

        std::vector<Term*> parts;
        parts.reserve(terms.size() + 1);
        for (const auto& [bv, wc] : terms) {
            Term* sx = resize_bv_signed(bv, W);
            const BigInt& k = wc.second;
            if (k == BigInt(1)) {
                parts.push_back(sx);
            } else if (k == BigInt(-1)) {
                Term* na[1] = {sx};
                parts.push_back(th_.term(smtlib::BVNEG, na));
            } else {
                Term* ma[2] = {mk_signed_bv_const(k, W), sx};
                parts.push_back(th_.term(smtlib::BVMUL, ma));
            }
        }
        if (!cnst.is_zero() || parts.empty()) {
            parts.push_back(mk_signed_bv_const(cnst, W));
        }

        Term* bv_sum = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) {
            Term* aa[2] = {bv_sum, parts[i]};
            bv_sum = th_.term(smtlib::BVADD, aa);
        }
        Term* zero_w = th_.bitvec_const(BigInt(0), W);
        Term* cmp_a[2] = {bv_sum, zero_w};
        if (op == smtlib::EQUALS) return th_.mk_eq(bv_sum, zero_w);
        if (op == smtlib::LEQ) return th_.term(smtlib::BVSLE, cmp_a);
        if (op == smtlib::LT) return th_.term(smtlib::BVSLT, cmp_a);
        return nullptr;
    }

    // Translate `expr mod d == rem` over pure signed BV-origin affine expressions into pure QF_BV.
    Term* translate_pure_signed_divisible(const BigInt& d, Term* expr, const BigInt& rem) {
        if (d <= BigInt(0)) return nullptr;
        if (rem.is_negative() || rem >= d) return th_.false_term();
        if (d == BigInt(1)) return th_.true_term();
        if (!is_pure_bv_affine(expr)) return nullptr;

        // Exact power-of-two case: d == 2^k
        uint32_t k = bigint_bit_length(d) - 1;
        if (k >= 1 && k <= 256 && d == BigInt::pow2(k)) {
            if (Term* bv_mod = try_translate_affine_mod_pow2(expr, k)) {
                return th_.mk_eq(bv_mod, th_.bitvec_const(rem, k));
            }
        }

        // General exact shifted unsigned remainder in widened BV
        SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
        if (!aff.constant().is_integral()) return nullptr;
        std::vector<std::pair<TermVariable*, std::pair<uint32_t, BigInt>>> terms;
        uint32_t max_orig_w = 1;
        BigInt abs_max(0);
        for (const auto& entry : aff.summands()) {
            Term* st = entry.key;
            const Rational& coeff = entry.value;
            if (!st || !coeff.is_integral()) return nullptr;
            TermVariable* bv = nullptr;
            uint32_t lw = 0;
            if (!is_signed_bv_var(st, bv, lw)) return nullptr;
            BigInt c = coeff.numerator();
            if (c.is_zero()) continue;
            terms.emplace_back(bv, std::make_pair(lw, c));
            max_orig_w = std::max(max_orig_w, lw);
            BigInt ac = c.is_negative() ? -c : c;
            abs_max = abs_max + ac * BigInt::pow2(lw - 1);
        }
        BigInt cnst = aff.constant().numerator();
        abs_max = abs_max + (cnst.is_negative() ? -cnst : cnst);

        // Shift by positive multiple of d so shifted sum is strictly in [0, 2^(W-1)-1]
        BigInt shift = (BigInt::smt_div(abs_max, d) + BigInt(1)) * d;
        BigInt peak = abs_max + shift;
        if (d > peak) peak = d;
        uint32_t W = std::max(max_orig_w, bigint_bit_length(peak) + 2);
        if (W > 256) return nullptr;

        std::vector<Term*> parts;
        for (const auto& [bv, wc] : terms) {
            Term* sx = resize_bv_signed(bv, W);
            if (wc.second == BigInt(1)) parts.push_back(sx);
            else {
                Term* ma[2] = {mk_signed_bv_const(wc.second, W), sx};
                parts.push_back(th_.term(smtlib::BVMUL, ma));
            }
        }
        parts.push_back(mk_signed_bv_const(cnst + shift, W));
        Term* bv_u = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) {
            Term* aa[2] = {bv_u, parts[i]};
            bv_u = th_.term(smtlib::BVADD, aa);
        }
        Term* rem_a[2] = {bv_u, th_.bitvec_const(d, W)};
        return th_.mk_eq(th_.term(smtlib::BVUREM, rem_a), th_.bitvec_const(rem, W));
    }

    Term* translate_node(Term* cur) {
        if (!cur) return nullptr;
        if (auto it = memo_.find(cur); it != memo_.end()) return it->second;

        Term* res = cur;
        if (cur->is_variable()) {
            TermVariable* bv = nullptr;
            uint32_t w = 0;
            if (is_signed_bv_var(cur, bv, w)) {
                res = mk_signed_bv_to_int_fallback(bv, w);
            }
        } else if (cur->is_application()) {
            auto* app = cur->as_app();
            FunctionSymbol* fs = app->function();
            std::string_view fn = fs->name();
            auto ps = app->parameters();

            if (ps.size() >= 2 && ps[0]->sort()->real_sort()->is_int_sort() && fn == smtlib::DISTINCT) {
                std::vector<Term*> neqs;
                bool all_ok = true;
                for (size_t i = 0; i < ps.size() && all_ok; ++i) {
                    for (size_t j = i + 1; j < ps.size() && all_ok; ++j) {
                        Term* eq_bv = translate_pure_signed_arith_atom(smtlib::EQUALS, ps[i], ps[j]);
                        if (!eq_bv) {
                            all_ok = false;
                            break;
                        }
                        neqs.push_back(th_.mk_not(eq_bv));
                    }
                }
                if (all_ok && !neqs.empty()) {
                    res = mk_conj(th_, neqs);
                    memo_[cur] = res;
                    return res;
                }
            }
            if (fn == smtlib::DIVISIBLE && ps.size() == 1 && fs->indices().size() == 1 &&
                ps[0]->sort()->real_sort()->is_int_sort()) {
                std::string_view d_str = fs->indices()[0];
                bool all_digits = !d_str.empty();
                for (char ch : d_str) {
                    if (ch < '0' || ch > '9') { all_digits = false; break; }
                }
                if (all_digits) {
                    BigInt d{std::string(d_str)};
                    if (Term* bv_div = translate_pure_signed_divisible(d, ps[0], BigInt(0))) {
                        memo_[cur] = bv_div;
                        return bv_div;
                    }
                }
            }
            if (ps.size() == 2 && ps[0]->sort()->real_sort()->is_int_sort() &&
                (fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ ||
                 fn == smtlib::GT || fn == smtlib::EQUALS)) {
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
                    if (mod_side) {
                        BigInt m, rv;
                        if (extract_int_const_val(mod_side->as_app()->param(1), m) &&
                            extract_int_const_val(rem_side, rv)) {
                            if (Term* bv_div = translate_pure_signed_divisible(m, mod_side->as_app()->param(0), rv)) {
                                memo_[cur] = bv_div;
                                return bv_div;
                            }
                        }
                    }
                }
                if (Term* bv_atom = translate_pure_signed_arith_atom(fn, ps[0], ps[1])) {
                    memo_[cur] = bv_atom;
                    return bv_atom;
                }
            }

            bool changed = false;
            std::vector<Term*> nargs;
            nargs.reserve(ps.size());
            for (Term* p : ps) {
                Term* np = translate_node(p);
                if (np != p) changed = true;
                nargs.push_back(np);
            }
            if (changed) {
                if (fn == smtlib::AND) res = mk_conj(th_, nargs);
                else if (fn == smtlib::OR) res = mk_disj(th_, nargs);
                else if (fn == smtlib::NOT && nargs.size() == 1) res = th_.mk_not(nargs[0]);
                else if (fn == smtlib::IMPLIES && nargs.size() == 2) res = th_.mk_implies(nargs[0], nargs[1]);
                else if (fn == smtlib::ITE && nargs.size() == 3) res = th_.mk_ite(nargs[0], nargs[1], nargs[2]);
                else if (fn == smtlib::EQUALS && nargs.size() == 2) res = th_.mk_eq(nargs[0], nargs[1]);
                else if (fn == smtlib::DISTINCT) res = th_.mk_distinct(nargs);
                else res = th_.term(fs, nargs);
            }
        } else if (cur->is_quantified()) {
            auto* q = cur->as_quant();
            Term* nbody = translate_node(q->subformula());
            if (nbody != q->subformula()) {
                res = th_.quantified_formula(q->quantifier(), q->variables(), nbody);
            }
        } else if (cur->is_let()) {
            res = translate_node(formula_unlet(cur));
        } else if (cur->is_annotated()) {
            res = translate_node(cur->as_annot()->subterm());
        }

        memo_[cur] = res;
        return res;
    }

    Theory& th_;
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& bv_vars_;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo_;
};

} // namespace

BvSignedProfile ChcBvSigned::analyze_profile(const ChcProblem& orig) {
    BvSignedProfile pf;
    for (const RelSym& r : orig.rels) {
        uint32_t rbits = 0;
        for (Sort* s : r.arg_sorts) {
            if (!s) continue;
            Sort* rs = s->real_sort();
            if (rs->is_bitvec_sort()) {
                uint32_t w = rs->bitvec_width();
                pf.max_bv_width = std::max(pf.max_bv_width, w);
                rbits += w;
            } else if (is_compound_bv_sort(rs)) {
                pf.has_compound_bv = true;
            }
        }
        pf.max_rel_bv_bits = std::max(pf.max_rel_bv_bits, rbits);
    }

    std::unordered_set<const Term*> visited;
    auto scan = [&](const Term* root) {
        if (!root) return;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* cur = stk.back();
            stk.pop_back();
            if (!cur || !visited.insert(cur).second) continue;

            if (cur->sort() && is_compound_bv_sort(cur->sort())) {
                pf.has_compound_bv = true;
            }
            if (cur->is_constant() && cur->as_const()->is_bitvec()) {
                uint32_t w = cur->sort()->real_sort()->bitvec_width();
                pf.max_bv_width = std::max(pf.max_bv_width, w);
                if (w >= 2) {
                    BigInt v = cur->as_const()->as_bigint();
                    BigInt mod = BigInt::pow2(w);
                    BigInt thresh = (mod > BigInt(1024)) ? (mod - BigInt(1024)) : BigInt::pow2(w - 1);
                    if (v >= thresh) ++pf.signed_neg_consts;
                }
            } else if (cur->is_variable()) {
                Sort* rs = cur->sort()->real_sort();
                if (rs->is_bitvec_sort()) {
                    pf.max_bv_width = std::max(pf.max_bv_width, rs->bitvec_width());
                }
            } else if (cur->is_application()) {
                auto* app = cur->as_app();
                std::string_view fn = app->function()->name();
                auto ps = app->parameters();

                if (fn == smtlib::BVSLE || fn == smtlib::BVSLT || fn == smtlib::BVSGE ||
                    fn == smtlib::BVSGT || fn == smtlib::SIGN_EXTEND || fn == smtlib::BVASHR ||
                    fn == smtlib::SBV_TO_INT) {
                    ++pf.signed_ops;
                } else if (fn == smtlib::BVSDIV || fn == smtlib::BVSREM || fn == smtlib::BVSMOD) {
                    ++pf.signed_ops;
                    BigInt dv;
                    if (ps.size() != 2 || !extract_bv_const_val(ps[1], dv)) ++pf.nonconst_div;
                } else if (fn == smtlib::BVULE || fn == smtlib::BVULT || fn == smtlib::BVUGE ||
                           fn == smtlib::BVUGT || fn == smtlib::ZERO_EXTEND || fn == smtlib::BVLSHR ||
                           fn == smtlib::UBV_TO_INT || fn == smtlib::BV2NAT || fn == "bv2int") {
                    ++pf.unsigned_ops;
                } else if (fn == smtlib::BVUDIV || fn == smtlib::BVUREM) {
                    ++pf.unsigned_ops;
                    BigInt dv;
                    if (ps.size() != 2 || !extract_bv_const_val(ps[1], dv)) ++pf.nonconst_div;
                } else if (fn == smtlib::BVMUL) {
                    uint32_t nc = 0;
                    for (Term* p : ps) {
                        BigInt cv;
                        if (!extract_bv_const_val(p, cv)) ++nc;
                    }
                    if (nc >= 2) ++pf.nonconst_mul;
                } else if (fn == smtlib::BVAND || fn == smtlib::BVOR || fn == smtlib::BVXOR ||
                           fn == smtlib::BVNAND || fn == smtlib::BVNOR || fn == smtlib::BVXNOR ||
                           fn == smtlib::BVSHL || fn == smtlib::BVCOMP ||
                           fn == smtlib::ROTATE_LEFT || fn == smtlib::ROTATE_RIGHT ||
                           fn == smtlib::REPEAT) {
                    ++pf.bitwise_ops;
                } else if (fn == smtlib::EXTRACT || fn == smtlib::CONCAT) {
                    ++pf.extract_concat_ops;
                }

                for (Term* p : ps) stk.push_back(p);
            } else if (cur->is_let()) {
                for (Term* v : cur->as_let()->values()) stk.push_back(v);
                stk.push_back(cur->as_let()->subterm());
            } else if (cur->is_annotated()) {
                stk.push_back(cur->as_annot()->subterm());
            } else if (cur->is_quantified()) {
                stk.push_back(cur->as_quant()->subformula());
            }
        }
    };

    for (const HornClause& c : orig.clauses) {
        scan(c.constraint);
        if (c.head.has_value()) {
            for (Term* a : c.head->args) scan(a);
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) scan(a);
        }
    }

    pf.signed_dominant = !pf.has_compound_bv &&
                         ((pf.signed_ops > 0 && pf.signed_ops >= pf.unsigned_ops) ||
                          (pf.signed_neg_consts > 0 && pf.unsigned_ops == 0 && pf.bitwise_ops == 0));
    pf.no_overflow_eligible = pf.signed_dominant &&
                              pf.unsigned_ops == 0 &&
                              pf.bitwise_ops == 0 &&
                              pf.extract_concat_ops == 0 &&
                              pf.nonconst_mul == 0 &&
                              pf.nonconst_div == 0;
    return pf;
}

Term* ChcBvSigned::translate_signed_int_formula_to_bv(
    Theory& th,
    Term* int_formula,
    const std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>>& int_to_bv_var) {
    if (!int_formula || int_to_bv_var.empty()) return int_formula;
    SignedIntToBvBackTranslator bt(th, int_to_bv_var);
    return bt.translate_formula(int_formula);
}

BvEncodeResult ChcBvSigned::encode(const ChcProblem& orig, BvSignedMode mode) {
    BvEncodeResult res;
    Theory& th = *orig.th;
    Sort* int_s = th.int_sort();
    res.int_problem = std::make_unique<ChcProblem>(th);
    ChcProblem& ip = *res.int_problem;

    struct RelSignedMap {
        uint32_t rel_id = 0;
        FunctionSymbol* orig_fn = nullptr;
        std::vector<TermVariable*> orig_params;
        std::vector<TermVariable*> int_params;
        std::unordered_map<TermVariable*, std::pair<TermVariable*, uint32_t>> bv_param_map;
        std::unordered_map<TermVariable*, Term*> other_param_map;
    };
    std::vector<RelSignedMap> rel_maps;
    rel_maps.reserve(orig.rels.size());

    for (const RelSym& r : orig.rels) {
        std::vector<Sort*> lsorts;
        lsorts.reserve(r.arity());
        for (Sort* s : r.arg_sorts) {
            Sort* rs = s->real_sort();
            if (is_compound_bv_sort(rs)) {
                res.supported = false;
                res.error = "compound-bv-sort";
                return res;
            }
            lsorts.push_back(rs->is_bitvec_sort() ? int_s : s);
        }
        uint32_t nid = ip.add_fresh_rel("@sbvi_" + r.name, lsorts);
        RelSignedMap rm;
        rm.rel_id = nid;
        rm.orig_fn = r.fn;
        rm.orig_params = r.canonical_params;
        rm.int_params = ip.rels[nid].canonical_params;
        for (size_t i = 0; i < r.arity(); ++i) {
            Sort* rs = r.arg_sorts[i]->real_sort();
            if (rs->is_bitvec_sort()) {
                rm.bv_param_map[rm.int_params[i]] = {rm.orig_params[i], rs->bitvec_width()};
            } else {
                rm.other_param_map[rm.int_params[i]] = rm.orig_params[i];
            }
        }
        rel_maps.push_back(std::move(rm));
    }

    for (uint32_t ci = 0; ci < orig.clauses.size(); ++ci) {
        const HornClause& oc = orig.clauses[ci];
        SignedClauseBvEncoder enc(th, ci, mode, res.uf_sites, res.has_uf_abstractions);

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
                    std::unordered_map<TermVariable*, Term*> rename;
                    for (size_t i = 0; i < inv->params.size() && i < rm.int_params.size(); ++i) {
                        rename[inv->params[i]] = rm.int_params[i];
                    }
                    Term* aligned = substitute_term(th_bt, inv->body, rename);
                    if (!rm.other_param_map.empty()) {
                        aligned = substitute_term(th_bt, aligned, rm.other_param_map);
                    }
                    SignedIntToBvBackTranslator bt(th_bt, rm.bv_param_map);
                    body = bt.translate_formula(aligned);
                }
                bv_sol.set(rm.rel_id, rm.orig_fn, rm.orig_params, body);
            }
            return bv_sol;
        },
        [](Theory&, const ChcCounterexample& cex) {
            return cex;
        });

    return res;
}

std::tuple<LBool, ChcSolution, ChcCounterexample> ChcBvSigned::solve_with_refinement(
    const ChcProblem& orig,
    const BvSignedProfile& profile,
    const IntSolverFn& int_solver,
    bool preprocess_int,
    const TimeoutHandler* timeout,
    const std::string& sat_solver,
    uint32_t max_uf_refinements,
    BvSignedSession* ext_session) {
    Theory& th = *orig.th;
    BvSignedSession local_session;
    BvSignedSession& sess = ext_session ? *ext_session : local_session;

    auto verify_and_commit = [&](LBool st,
                                 ChcSolution&& raw_sol,
                                 ChcCounterexample&& raw_cex,
                                 const BackTranslator& bv_bt,
                                 const PreprocResult* pp_ptr,
                                 bool used_pp,
                                 const TimeoutHandler* eff_tmo,
                                 bool mandatory_sat_verify,
                                 bool* out_failed_verify)
        -> std::tuple<LBool, ChcSolution, ChcCounterexample> {
        if (st == LBool::SAT) {
            ChcSolution int_sol = (used_pp && pp_ptr)
                                      ? pp_ptr->back_translators.translate_solution(th, std::move(raw_sol))
                                      : std::move(raw_sol);
            ChcSolution bv_sol = bv_bt.translate_solution(th, int_sol);
            if (!mandatory_sat_verify) {
                return {LBool::SAT, std::move(bv_sol), {}};
            }
            std::string verr;
            if (ChcVerifier::verify_solution(orig, bv_sol, verr, eff_tmo, sat_solver)) {
                return {LBool::SAT, std::move(bv_sol), {}};
            }
            if (out_failed_verify) *out_failed_verify = true;
            return {LBool::UNKNOWN, {}, {}};
        }
        if (st == LBool::UNSAT) {
            ChcCounterexample int_cex = (used_pp && pp_ptr)
                                            ? pp_ptr->back_translators.translate_cex(th, std::move(raw_cex))
                                            : std::move(raw_cex);
            ChcCounterexample bv_cex = bv_bt.translate_cex(th, int_cex);
            std::string verr;
            if (ChcVerifier::verify_counterexample(orig, bv_cex, verr, eff_tmo, sat_solver, &bv_cex)) {
                return {LBool::UNSAT, {}, std::move(bv_cex)};
            }
            if (out_failed_verify) *out_failed_verify = true;
            return {LBool::UNKNOWN, {}, {}};
        }
        return {LBool::UNKNOWN, {}, {}};
    };

    // -----------------------------------------------------------------
    // Phase 1A: No-Overflow Signed LIA Fast Path (cached across rounds!)
    // -----------------------------------------------------------------
    if (profile.no_overflow_eligible && !sess.nof_failed_verify &&
        !(timeout && timeout->is_termination_requested())) {
        // Reserve ~15% of the slice for ExactModulo fallback if wrap-around is needed.
        int64_t fast_slice_ms = 0;
        if (timeout && timeout->has_timeout()) {
            int64_t rem = timeout->remaining_ms();
            if (rem > 200) fast_slice_ms = std::max<int64_t>(150, (rem * 85) / 100);
        }
        LocalSliceTimeout fast_tmo(timeout, fast_slice_ms);
        const TimeoutHandler* eff_fast = (fast_slice_ms > 0)
                                             ? static_cast<const TimeoutHandler*>(&fast_tmo)
                                             : timeout;

        if (!sess.nof_initialized) {
            sess.nof_initialized = true;
            sess.nof_enc = encode(orig, BvSignedMode::NoOverflow);
            if (sess.nof_enc.supported && sess.nof_enc.int_problem) {
                sess.nof_target = sess.nof_enc.int_problem.get();
                if (preprocess_int && !sess.nof_enc.int_problem->clauses.empty()) {
                    PreprocConfig pc;
                    pc.sat_solver = sat_solver;
                    sess.nof_pp = std::make_unique<PreprocResult>(
                        ChcPreprocessor::run(*sess.nof_enc.int_problem, pc, eff_fast));
                    if (sess.nof_pp->solved_trivially_sat) {
                        auto r = verify_and_commit(
                            LBool::SAT, ChcSolution(sess.nof_pp->trivial_solution), {},
                            *sess.nof_enc.back_translator, sess.nof_pp.get(), true,
                            eff_fast, true, &sess.nof_failed_verify);
                        if (std::get<0>(r) == LBool::SAT) return r;
                    } else if (sess.nof_pp->solved_trivially_unsat) {
                        auto r = verify_and_commit(
                            LBool::UNSAT, {}, ChcCounterexample(sess.nof_pp->trivial_cex),
                            *sess.nof_enc.back_translator, sess.nof_pp.get(), true,
                            eff_fast, true, &sess.nof_failed_verify);
                        if (std::get<0>(r) == LBool::UNSAT) return r;
                    } else if (sess.nof_pp->problem) {
                        sess.nof_target = sess.nof_pp->problem.get();
                        sess.nof_used_pp = true;
                    }
                }
            }
        }

        if (sess.nof_target && !sess.nof_failed_verify &&
            !(eff_fast && eff_fast->is_termination_requested())) {
            auto [st, sol, cex] = int_solver(
                *sess.nof_target, /*prefer_cegar=*/false, eff_fast,
                sess.nof_cegar_preds, sess.nof_spacer_lemmas);
            auto r = verify_and_commit(
                st, std::move(sol), std::move(cex),
                *sess.nof_enc.back_translator, sess.nof_pp.get(), sess.nof_used_pp,
                eff_fast, /*mandatory_sat_verify=*/true, &sess.nof_failed_verify);
            if (std::get<0>(r) == LBool::SAT || std::get<0>(r) == LBool::UNSAT) {
                return r;
            }
        }
    }

    if (timeout && timeout->is_termination_requested()) {
        return {LBool::UNKNOWN, {}, {}};
    }

    // -----------------------------------------------------------------
    // Phase 1B + Phase 2: Exact Signed Modulo Encoding (cached across rounds!)
    // -----------------------------------------------------------------
    if (!sess.exact_initialized) {
        sess.exact_initialized = true;
        sess.exact_enc = encode(orig, BvSignedMode::ExactModulo);
        if (sess.exact_enc.supported && sess.exact_enc.int_problem) {
            sess.exact_target = sess.exact_enc.int_problem.get();
            if (preprocess_int && (!sess.exact_enc.has_uf_abstractions || sess.exact_enc.uf_sites.empty()) &&
                !sess.exact_enc.int_problem->clauses.empty()) {
                PreprocConfig pc;
                pc.sat_solver = sat_solver;
                sess.exact_pp = std::make_unique<PreprocResult>(
                    ChcPreprocessor::run(*sess.exact_enc.int_problem, pc, timeout));
                if (sess.exact_pp->solved_trivially_sat) {
                    auto r = verify_and_commit(
                        LBool::SAT, ChcSolution(sess.exact_pp->trivial_solution), {},
                        *sess.exact_enc.back_translator, sess.exact_pp.get(), true,
                        timeout, false, nullptr);
                    if (std::get<0>(r) == LBool::SAT) return r;
                } else if (sess.exact_pp->solved_trivially_unsat) {
                    auto r = verify_and_commit(
                        LBool::UNSAT, {}, ChcCounterexample(sess.exact_pp->trivial_cex),
                        *sess.exact_enc.back_translator, sess.exact_pp.get(), true,
                        timeout, false, nullptr);
                    if (std::get<0>(r) == LBool::UNSAT) return r;
                } else if (sess.exact_pp->problem) {
                    sess.exact_target = sess.exact_pp->problem.get();
                    sess.exact_used_pp = true;
                }
            }
        }
    }

    BvEncodeResult& enc = sess.exact_enc;
    if (!enc.supported || !enc.int_problem || !sess.exact_target) {
        return {LBool::UNKNOWN, {}, {}};
    }

    // If there are NO UF abstractions, ExactModulo is bit-exact!
    if (!enc.has_uf_abstractions || enc.uf_sites.empty()) {
        if (timeout && timeout->is_termination_requested()) {
            return {LBool::UNKNOWN, {}, {}};
        }
        auto [st, sol, cex] = int_solver(
            *sess.exact_target, /*prefer_cegar=*/false, timeout,
            sess.exact_cegar_preds, sess.exact_spacer_lemmas);
        return verify_and_commit(
            st, std::move(sol), std::move(cex),
            *enc.back_translator, sess.exact_pp.get(), sess.exact_used_pp,
            timeout, /*mandatory_sat_verify=*/false, nullptr);
    }

    ChcProblem& int_prob = *enc.int_problem;
    for (uint32_t round = 0; round <= max_uf_refinements; ++round) {
        if (timeout && timeout->is_termination_requested()) {
            return {LBool::UNKNOWN, {}, {}};
        }

        auto [status, int_sol, int_cex] = int_solver(
            int_prob, /*prefer_cegar=*/true, timeout,
            sess.exact_cegar_preds, sess.exact_spacer_lemmas);
        if (status == LBool::SAT) {
            ChcSolution bv_sol = enc.back_translator->translate_solution(th, int_sol);
            return {LBool::SAT, std::move(bv_sol), {}};
        }
        if (status == LBool::UNKNOWN) {
            return {LBool::UNKNOWN, {}, {}};
        }

        ChcCounterexample bv_cex = enc.back_translator->translate_cex(th, int_cex);
        std::string verr;
        if (ChcVerifier::verify_counterexample(orig, bv_cex, verr, timeout, sat_solver, &bv_cex)) {
            return {LBool::UNSAT, {}, std::move(bv_cex)};
        }
        if (round == max_uf_refinements) {
            return {LBool::UNKNOWN, {}, {}};
        }

        std::unordered_set<uint32_t> cex_clauses;
        for (const CexNode& n : int_cex.nodes) cex_clauses.insert(n.clause_id);

        uint32_t axioms_added = 0;
        ChcWorkerSolver w(th, WorkerMode::Standard, 200, timeout, sat_solver);
        std::vector<std::pair<uint32_t, std::unordered_map<TermVariable*, Term*>>> node_renames;
        std::function<std::vector<Term*>(uint32_t)> unfold = [&](uint32_t nid) -> std::vector<Term*> {
            const CexNode& n = int_cex.nodes[nid];
            const HornClause& c = int_prob.clauses[n.clause_id];
            std::unordered_map<TermVariable*, Term*> ren;
            for (TermVariable* v : c.vars) ren[v] = th.create_fresh_term_variable("sur", v->sort());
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
                    Term* va_t = w.eval(substitute_term(th, site.arg0_int, ren));
                    Term* vb_t = w.eval(substitute_term(th, site.arg1_int, ren));
                    Term* vr_t = w.eval(substitute_term(th, site.uf_app, ren));
                    BigInt va, vb, vr;
                    if (!extract_int_const_val(va_t, va) || !extract_int_const_val(vb_t, vb) ||
                        !extract_int_const_val(vr_t, vr)) {
                        continue;
                    }
                    BigInt exact;
                    if (ChcBvEncoding::eval_concrete_bv_op(site.op_name, site.width, va, vb, exact) &&
                        vr != exact) {
                        Term* guard = th.mk_and(th.mk_eq(site.arg0_int, th.numeral(va, th.int_sort())),
                                                th.mk_eq(site.arg1_int, th.numeral(vb, th.int_sort())));
                        Term* concl = th.mk_eq(site.uf_app, th.numeral(exact, th.int_sort()));
                        HornClause& ic = int_prob.clauses[site.clause_id];
                        ic.constraint = simplify_chc_term(
                            th, mk_conj(th, std::array<Term*, 2>{ic.constraint, th.mk_implies(guard, concl)}));
                        int_prob.refresh_clause_vars(ic);
                        ++site.refine_count;
                        ++axioms_added;
                    }
                }
            }
        }

        // Trigger exact bit-level decomposition if pointwise refinement stalls
        bool need_bit_decomp = (axioms_added == 0);
        if (!need_bit_decomp) {
            for (const BvOpSite& site : enc.uf_sites) {
                if (cex_clauses.count(site.clause_id) && site.refine_count >= 3 && site.width <= 32 &&
                    (site.op_name == smtlib::BVAND || site.op_name == smtlib::BVOR ||
                     site.op_name == smtlib::BVXOR)) {
                    need_bit_decomp = true;
                    break;
                }
            }
        }
        if (need_bit_decomp) {
            bool any_expanded = false;
            for (BvOpSite& site : enc.uf_sites) {
                if (!cex_clauses.count(site.clause_id) || !site.orig_bv_term || site.width > 32) continue;
                if (axioms_added > 0 && site.refine_count < 3) continue;
                if (site.op_name != smtlib::BVAND && site.op_name != smtlib::BVOR &&
                    site.op_name != smtlib::BVXOR) continue;
                Sort* int_s = th.int_sort();
                Sort* i2[2] = {int_s, int_s};
                auto mk_bit_val = [&](Term* bit_b, uint32_t bi, std::vector<Term*>& ax) -> Term* {
                    TermVariable* iv = th.create_fresh_term_variable("sbdv", int_s);
                    ax.push_back(th.mk_implies(bit_b, th.mk_eq(iv, th.numeral(BigInt::pow2(bi), int_s))));
                    ax.push_back(th.mk_implies(th.mk_not(bit_b), th.mk_eq(iv, th.numeral(0, int_s))));
                    return iv;
                };
                auto decompose_bits = [&](Term* x, std::vector<Term*>& axioms) -> std::vector<Term*> {
                    std::vector<Term*> bits(site.width);
                    Term* sum = th.numeral(0, int_s);
                    for (uint32_t bi = 0; bi < site.width; ++bi) {
                        TermVariable* bv = th.create_fresh_term_variable("sbt", th.bool_sort());
                        bits[bi] = bv;
                        Term* tb = mk_bit_val(bv, bi, axioms);
                        sum = (bi == 0) ? tb : th.term(th.get_function(smtlib::PLUS, i2), sum, tb);
                    }
                    axioms.push_back(th.mk_eq(x, sum));
                    return bits;
                };
                std::vector<Term*> bit_axioms;
                auto ba = decompose_bits(site.arg0_int, bit_axioms);
                auto bb = decompose_bits(site.arg1_int, bit_axioms);
                Term* rsum = th.numeral(0, int_s);
                for (uint32_t bi = 0; bi < site.width; ++bi) {
                    Term* rb = (site.op_name == smtlib::BVAND)
                                   ? th.mk_and(ba[bi], bb[bi])
                                   : ((site.op_name == smtlib::BVOR)
                                          ? th.mk_or(ba[bi], bb[bi])
                                          : th.mk_xor(ba[bi], bb[bi]));
                    Term* tb = mk_bit_val(rb, bi, bit_axioms);
                    rsum = (bi == 0) ? tb : th.term(th.get_function(smtlib::PLUS, i2), rsum, tb);
                }
                bit_axioms.push_back(th.mk_eq(site.uf_app, rsum));
                HornClause& ic = int_prob.clauses[site.clause_id];
                bit_axioms.push_back(ic.constraint);
                ic.constraint = simplify_chc_term(th, mk_conj(th, bit_axioms));
                int_prob.refresh_clause_vars(ic);
                site.orig_bv_term = nullptr;
                any_expanded = true;
            }
            if (axioms_added == 0 && !any_expanded) {
                return {LBool::UNKNOWN, {}, {}};
            }
        }
    }

    return {LBool::UNKNOWN, {}, {}};
}

} // namespace helix::chc
