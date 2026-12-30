#include "sygus/sygus_eval.hpp"

#include "logic/smtlib_constants.hpp"
#include "model/model.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/strings/string_state.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <limits>
#include <map>
#include <sstream>

namespace helix::sygus {

namespace {

constexpr uint32_t kMaxEvalDepth = 256;

inline size_t hash_combine_u64(size_t h, uint64_t v) noexcept {
    v ^= v >> 33;
    v *= 0xff51afd7ed558ccdULL;
    v ^= v >> 33;
    v *= 0xc4ceb9fe1a85ec53ULL;
    v ^= v >> 33;
    return h ^ (static_cast<size_t>(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
}

inline uint64_t bv_mask_u64(uint32_t w) noexcept {
    if (w == 0) return 0;
    if (w >= 64) return ~uint64_t{0};
    return (uint64_t{1} << w) - 1u;
}

inline uint64_t bv_sign_bit_u64(uint32_t w) noexcept {
    return (w == 0) ? 0 : (uint64_t{1} << (w - 1u));
}

inline int64_t bv_to_signed_i64(uint64_t u, uint32_t w) noexcept {
    if (w == 0) return 0;
    if (w >= 64) return static_cast<int64_t>(u);
    uint64_t sb = bv_sign_bit_u64(w);
    if ((u & sb) != 0) {
        return static_cast<int64_t>(u | ~bv_mask_u64(w));
    }
    return static_cast<int64_t>(u);
}

inline BigInt bv_mask_big(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt::zero();
    BigInt out;
    mpz_fdiv_r_2exp(out.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return out;
}

inline BigInt bv_to_signed_big(const BigInt& u, uint32_t w) {
    if (w == 0) return BigInt::zero();
    if (!u.test_bit(w - 1u)) return u;
    return u - BigInt::pow2(w);
}

bool parse_u32_index(std::string_view sv, uint32_t& out) noexcept {
    if (sv.empty()) return false;
    uint64_t v = 0;
    for (unsigned char c : sv) {
        if (!std::isdigit(c)) return false;
        v = v * 10u + static_cast<uint64_t>(c - '0');
        if (v > UINT32_MAX) return false;
    }
    out = static_cast<uint32_t>(v);
    return true;
}

ConcreteValue int_from_i128(__int128 v) {
    if (v >= static_cast<__int128>(std::numeric_limits<int64_t>::min()) &&
        v <= static_cast<__int128>(std::numeric_limits<int64_t>::max())) {
        return ConcreteValue::from_int(static_cast<int64_t>(v));
    }
    bool neg = (v < 0);
    unsigned __int128 mag = neg ? (static_cast<unsigned __int128>(-(v + 1)) + 1u)
                                : static_cast<unsigned __int128>(v);
    uint64_t hi = static_cast<uint64_t>(mag >> 64);
    uint64_t lo = static_cast<uint64_t>(mag);
    BigInt res = (BigInt(hi) << 64) + BigInt(lo);
    if (neg) res = -res;
    return ConcreteValue::from_bigint(res);
}

ConcreteValue int_add(const ConcreteValue& a, const ConcreteValue& b) {
    if (a.is_int64() && b.is_int64()) {
        return int_from_i128(static_cast<__int128>(a.as_i64()) + static_cast<__int128>(b.as_i64()));
    }
    return ConcreteValue::from_bigint(a.as_bigint() + b.as_bigint());
}

ConcreteValue int_sub(const ConcreteValue& a, const ConcreteValue& b) {
    if (a.is_int64() && b.is_int64()) {
        return int_from_i128(static_cast<__int128>(a.as_i64()) - static_cast<__int128>(b.as_i64()));
    }
    return ConcreteValue::from_bigint(a.as_bigint() - b.as_bigint());
}

ConcreteValue int_neg(const ConcreteValue& a) {
    if (a.is_int64()) {
        int64_t v = a.as_i64();
        if (v != std::numeric_limits<int64_t>::min()) {
            return ConcreteValue::from_int(-v);
        }
        return int_from_i128(-static_cast<__int128>(v));
    }
    return ConcreteValue::from_bigint(-a.as_bigint());
}

ConcreteValue int_abs(const ConcreteValue& a) {
    if (a.is_int64()) {
        int64_t v = a.as_i64();
        if (v >= 0) return a;
        if (v != std::numeric_limits<int64_t>::min()) {
            return ConcreteValue::from_int(-v);
        }
        return int_from_i128(-static_cast<__int128>(v));
    }
    return ConcreteValue::from_bigint(a.as_bigint().abs());
}

ConcreteValue int_mul(const ConcreteValue& a, const ConcreteValue& b) {
    if (a.is_int64() && b.is_int64()) {
        return int_from_i128(static_cast<__int128>(a.as_i64()) * static_cast<__int128>(b.as_i64()));
    }
    return ConcreteValue::from_bigint(a.as_bigint() * b.as_bigint());
}

// SMT-LIB 2 Euclidean div and mod: a = b * q + r with 0 <= r < |b|.
// Returns Invalid when b == 0 (partiality).
ConcreteValue int_smt_div(const ConcreteValue& a, const ConcreteValue& b) {
    if (a.is_int64() && b.is_int64()) {
        int64_t bv = b.as_i64();
        if (bv == 0) return ConcreteValue::invalid();
        __int128 aa = a.as_i64();
        __int128 bb = bv;
        __int128 q = aa / bb;
        __int128 r = aa % bb;
        if (r < 0) {
            if (bb > 0) q -= 1;
            else q += 1;
        }
        return int_from_i128(q);
    }
    BigInt bb = b.as_bigint();
    if (bb.is_zero()) return ConcreteValue::invalid();
    return ConcreteValue::from_bigint(BigInt::smt_div(a.as_bigint(), bb));
}

ConcreteValue int_smt_mod(const ConcreteValue& a, const ConcreteValue& b) {
    if (a.is_int64() && b.is_int64()) {
        int64_t bv = b.as_i64();
        if (bv == 0) return ConcreteValue::invalid();
        __int128 aa = a.as_i64();
        __int128 bb = bv;
        __int128 r = aa % bb;
        if (r < 0) {
            if (bb > 0) r += bb;
            else r -= bb;
        }
        return int_from_i128(r);
    }
    BigInt bb = b.as_bigint();
    if (bb.is_zero()) return ConcreteValue::invalid();
    return ConcreteValue::from_bigint(BigInt::smt_mod(a.as_bigint(), bb));
}

int int_cmp(const ConcreteValue& a, const ConcreteValue& b) noexcept {
    if (a.is_int64() && b.is_int64()) {
        int64_t x = a.as_i64(), y = b.as_i64();
        return (x < y) ? -1 : ((x > y) ? 1 : 0);
    }
    return a.as_bigint().compare(b.as_bigint());
}

bool is_bv_op_name_eval(std::string_view name) noexcept {
    return name == smtlib::CONCAT || name == smtlib::EXTRACT ||
           name == smtlib::BVNOT || name == smtlib::BVAND || name == smtlib::BVOR ||
           name == smtlib::BVNEG || name == smtlib::BVADD || name == smtlib::BVMUL ||
           name == smtlib::BVUDIV || name == smtlib::BVUREM ||
           name == smtlib::BVSHL || name == smtlib::BVLSHR || name == smtlib::BVASHR ||
           name == smtlib::BVNAND || name == smtlib::BVNOR ||
           name == smtlib::BVXOR || name == smtlib::BVXNOR || name == smtlib::BVCOMP ||
           name == smtlib::BVSUB || name == smtlib::BVSDIV ||
           name == smtlib::BVSREM || name == smtlib::BVSMOD ||
           name == smtlib::REPEAT || name == smtlib::ZERO_EXTEND || name == smtlib::SIGN_EXTEND ||
           name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT ||
           name == smtlib::BVULT || name == smtlib::BVULE ||
           name == smtlib::BVUGT || name == smtlib::BVUGE ||
           name == smtlib::BVSLT || name == smtlib::BVSLE ||
           name == smtlib::BVSGT || name == smtlib::BVSGE ||
           name == smtlib::BVNEGO || name == smtlib::BVUADDO || name == smtlib::BVSADDO ||
           name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
           name == smtlib::BVUSUBO || name == smtlib::BVSSUBO || name == smtlib::BVSDIVO ||
           name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT || name == smtlib::SBV_TO_INT ||
           name == "bv2int" || name == smtlib::INT_TO_BV || name == smtlib::NAT2BV || name == "int2bv";
}

bool is_arith_op_name_eval(std::string_view name) noexcept {
    return name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL ||
           name == smtlib::DIVIDE || name == smtlib::DIV || name == smtlib::MOD ||
           name == smtlib::ABS || name == smtlib::DIVISIBLE ||
           name == smtlib::LT || name == smtlib::LEQ ||
           name == smtlib::GT || name == smtlib::GEQ ||
           name == smtlib::TO_REAL || name == smtlib::TO_INT || name == smtlib::IS_INT;
}

bool is_direct_string_op_eval(std::string_view op) noexcept {
    return op == smtlib::STR_CONCAT || op == smtlib::STR_LEN ||
           op == smtlib::STR_LT || op == smtlib::STR_LEQ ||
           op == smtlib::STR_AT || op == smtlib::STR_SUBSTR ||
           op == smtlib::STR_PREFIXOF || op == smtlib::STR_SUFFIXOF ||
           op == smtlib::STR_CONTAINS || op == smtlib::STR_INDEXOF ||
           op == smtlib::STR_REPLACE || op == smtlib::STR_REPLACE_ALL ||
           op == smtlib::STR_IS_DIGIT || op == smtlib::STR_TO_CODE ||
           op == smtlib::STR_FROM_CODE || op == smtlib::STR_TO_INT ||
           op == smtlib::STR_FROM_INT;
}

} // namespace

// =========================================================================
// ConcreteValue
// =========================================================================

ConcreteValue ConcreteValue::from_bigint(const BigInt& v) {
    if (v.fits_i64()) {
        return ConcreteValue(v.to_i64());
    }
    return ConcreteValue(v);
}

ConcreteValue ConcreteValue::from_real(const Rational& r) {
    if (!r.is_rational()) return invalid();
    return ConcreteValue(r);
}

ConcreteValue ConcreteValue::from_real(int64_t num, int64_t den) {
    if (den == 0) return invalid();
    return ConcreteValue(Rational::value_of(num, den));
}

ConcreteValue ConcreteValue::from_bv(uint64_t v, uint32_t width) {
    if (width == 0) return invalid();
    if (width <= 64) {
        return ConcreteValue(FastBV{v & bv_mask_u64(width), width});
    }
    return ConcreteValue(BigBV{bv_mask_big(BigInt(v), width), width});
}

ConcreteValue ConcreteValue::from_bv(const BigInt& v, uint32_t width) {
    if (width == 0) return invalid();
    BigInt norm = bv_mask_big(v, width);
    if (width <= 64) {
        return ConcreteValue(FastBV{norm.to_u64(), width});
    }
    return ConcreteValue(BigBV{std::move(norm), width});
}

ConcreteValue ConcreteValue::from_string(strings::UString u) {
    return ConcreteValue(std::move(u));
}

ConcreteValue ConcreteValue::from_utf8(std::string_view utf8) {
    return ConcreteValue(strings::from_utf8(utf8));
}

ConcreteValue ConcreteValue::from_ascii(std::string_view ascii) {
    return ConcreteValue(strings::UString::from_ascii(ascii));
}

ConcreteValue ConcreteValue::from_term_fallback(Term* t) noexcept {
    if (!t) return invalid();
    return ConcreteValue(t);
}

BigInt ConcreteValue::as_bigint() const {
    if (is_int64()) return BigInt(as_i64());
    return std::get<BigInt>(data_);
}

Rational ConcreteValue::to_rational() const {
    if (is_real()) return as_real();
    if (is_int64()) return Rational::value_of(as_i64(), 1);
    if (is_bigint()) return Rational::value_of(std::get<BigInt>(data_));
    return Rational::nan();
}

uint32_t ConcreteValue::bv_width() const noexcept {
    if (is_fast_bv()) return std::get<FastBV>(data_).width;
    if (is_big_bv()) return std::get<BigBV>(data_).width;
    return 0;
}

BigInt ConcreteValue::bv_bigint() const {
    if (is_fast_bv()) return BigInt(std::get<FastBV>(data_).val);
    return std::get<BigBV>(data_).val;
}

bool ConcreteValue::operator==(const ConcreteValue& o) const noexcept {
    if (data_.index() != o.data_.index()) return false;
    switch (kind()) {
        case Kind::Invalid:      return true;
        case Kind::Bool:         return as_bool() == o.as_bool();
        case Kind::Int64:        return as_i64() == o.as_i64();
        case Kind::BigIntVal:    return std::get<BigInt>(data_) == std::get<BigInt>(o.data_);
        case Kind::Real:         return as_real() == o.as_real();
        case Kind::FastBv:       return std::get<FastBV>(data_) == std::get<FastBV>(o.data_);
        case Kind::BigBv:        return std::get<BigBV>(data_) == std::get<BigBV>(o.data_);
        case Kind::String:       return as_string() == o.as_string();
        case Kind::TermFallback: return as_term_fallback() == o.as_term_fallback();
    }
    return false;
}

size_t ConcreteValue::hash() const noexcept {
    size_t h = static_cast<size_t>(kind()) * 0x9e3779b97f4a7c15ULL;
    switch (kind()) {
        case Kind::Invalid:
            return h;
        case Kind::Bool:
            return hash_combine_u64(h, as_bool() ? 1u : 0u);
        case Kind::Int64:
            return hash_combine_u64(h, static_cast<uint64_t>(as_i64()));
        case Kind::BigIntVal:
            return hash_combine_u64(h, std::get<BigInt>(data_).hash_code());
        case Kind::Real:
            return hash_combine_u64(h, as_real().hash_code());
        case Kind::FastBv: {
            const auto& bv = std::get<FastBV>(data_);
            h = hash_combine_u64(h, bv.width);
            return hash_combine_u64(h, bv.val);
        }
        case Kind::BigBv: {
            const auto& bv = std::get<BigBV>(data_);
            h = hash_combine_u64(h, bv.width);
            return hash_combine_u64(h, bv.val.hash_code());
        }
        case Kind::String:
            return hash_combine_u64(h, as_string().hash());
        case Kind::TermFallback: {
            Term* t = as_term_fallback();
            return hash_combine_u64(h, t ? static_cast<uint64_t>(t->hash_code()) : 0u);
        }
    }
    return h;
}

std::string ConcreteValue::to_string() const {
    switch (kind()) {
        case Kind::Invalid:   return "<invalid>";
        case Kind::Bool:      return as_bool() ? "true" : "false";
        case Kind::Int64:     return std::to_string(as_i64());
        case Kind::BigIntVal: return std::get<BigInt>(data_).to_string();
        case Kind::Real:      return as_real().to_string();
        case Kind::FastBv: {
            const auto& bv = std::get<FastBV>(data_);
            return "(_ bv" + std::to_string(bv.val) + " " + std::to_string(bv.width) + ")";
        }
        case Kind::BigBv: {
            const auto& bv = std::get<BigBV>(data_);
            return "(_ bv" + bv.val.to_string() + " " + std::to_string(bv.width) + ")";
        }
        case Kind::String:
            return strings::encode_smtlib_string(as_string());
        case Kind::TermFallback:
            return as_term_fallback() ? as_term_fallback()->to_string_direct() : "<null>";
    }
    return "<unknown>";
}

size_t EvalSignatureHash::operator()(const EvalSignature& sig) const noexcept {
    size_t h = sig.size() * 0x517cc1b727220a95ULL;
    for (const ConcreteValue& v : sig) {
        h = hash_combine_u64(h, static_cast<uint64_t>(v.hash()));
    }
    return h;
}

// =========================================================================
// SygusEvaluator: Term <-> ConcreteValue conversions
// =========================================================================

SygusEvaluator::SygusEvaluator(Theory& th, bool default_on_unspecified_fp)
    : th_(th), str_rewriter_(th), default_on_unspecified_fp_(default_on_unspecified_fp) {}

ConcreteValue SygusEvaluator::from_term_static(const Term* t) {
    if (!t) return ConcreteValue::invalid();
    while (t->is_annotated()) t = t->as_annot()->subterm();

    if (t->is_constant()) {
        const auto* ct = t->as_const();
        const Sort* rs = ct->sort()->real_sort();
        switch (ct->const_kind()) {
            case ConstantKind::BitVec:
                return ConcreteValue::from_bv(ct->as_bigint(), rs->bitvec_width());
            case ConstantKind::String:
                return ConcreteValue::from_utf8(ct->raw_string());
            case ConstantKind::Numeral:
            case ConstantKind::Decimal:
            case ConstantKind::RationalVal:
                if (rs->is_int_sort() && ct->rational().is_integral()) {
                    return ConcreteValue::from_bigint(ct->rational().numerator());
                }
                if (rs->is_real_sort() && ct->rational().is_rational()) {
                    return ConcreteValue::from_real(ct->rational());
                }
                return ConcreteValue::invalid();
            case ConstantKind::FloatingPoint:
            case ConstantKind::FiniteField:
                return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
        }
        return ConcreteValue::invalid();
    }

    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view name = fn->name();
        auto ps = app->parameters();

        if (fn->is_intern() && ps.empty()) {
            if (name == smtlib::TRUE_SYM) return ConcreteValue::from_bool(true);
            if (name == smtlib::FALSE_SYM) return ConcreteValue::from_bool(false);
            if (Theory::is_rm_const(t)) {
                return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
            }
            if (fn->is_model_value()) {
                return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
            }
            if (t->sort()->real_sort()->is_reglan_sort()) {
                return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
            }
        }

        // Negative numeric constant `(- c)` or rational `(/ a b)` or `(to_real c)`.
        if (fn->is_intern() && !fn->is_uninterpreted_internal()) {
            if (name == smtlib::MINUS && ps.size() == 1) {
                ConcreteValue inner = from_term_static(ps[0]);
                if (inner.is_int()) return int_neg(inner);
                if (inner.is_real()) return ConcreteValue::from_real(inner.as_real().negate());
            }
            if (name == smtlib::DIVIDE && ps.size() == 2 && t->sort()->real_sort()->is_real_sort()) {
                ConcreteValue a = from_term_static(ps[0]);
                ConcreteValue b = from_term_static(ps[1]);
                if ((a.is_real() || a.is_int()) && (b.is_real() || b.is_int())) {
                    Rational rb = b.to_rational();
                    if (!rb.is_zero()) {
                        return ConcreteValue::from_real(a.to_rational().div(rb));
                    }
                }
            }
            if (name == smtlib::TO_REAL && ps.size() == 1) {
                ConcreteValue inner = from_term_static(ps[0]);
                if (inner.is_int() || inner.is_real()) {
                    return ConcreteValue::from_real(inner.to_rational());
                }
            }
            if (name == smtlib::CONST_SYM || name == smtlib::STORE) {
                return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
            }
            if (t->sort()->real_sort()->is_reglan_sort()) {
                return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
            }
        }

        if (fn->is_constructor()) {
            return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
        }
    }

    if (t->is_lambda()) {
        return ConcreteValue::from_term_fallback(const_cast<Term*>(t));
    }

    return ConcreteValue::invalid();
}

ConcreteValue SygusEvaluator::from_term(const Term* t) const {
    return from_term_static(t);
}

Term* SygusEvaluator::to_term(Theory& th, const ConcreteValue& v, Sort* expected_sort) {
    switch (v.kind()) {
        case ConcreteValue::Kind::Invalid:
            return nullptr;
        case ConcreteValue::Kind::Bool:
            return v.as_bool() ? th.true_term() : th.false_term();
        case ConcreteValue::Kind::Int64: {
            Sort* s = (expected_sort && expected_sort->real_sort()->is_real_sort())
                          ? th.real_sort()
                          : th.int_sort();
            if (s && s->real_sort()->is_real_sort()) {
                return th.constant(Rational::value_of(v.as_i64(), 1), s);
            }
            return th.numeral(v.as_i64(), s);
        }
        case ConcreteValue::Kind::BigIntVal: {
            Sort* s = (expected_sort && expected_sort->real_sort()->is_real_sort())
                          ? th.real_sort()
                          : th.int_sort();
            if (s && s->real_sort()->is_real_sort()) {
                return th.constant(Rational::value_of(v.as_bigint()), s);
            }
            return th.numeral(v.as_bigint(), s);
        }
        case ConcreteValue::Kind::Real: {
            Sort* s = (expected_sort && expected_sort->real_sort()->is_numeric_sort())
                          ? expected_sort->real_sort()
                          : th.real_sort();
            if (s && s->is_int_sort() && v.as_real().is_integral()) {
                return th.numeral(v.as_real().numerator(), s);
            }
            return th.constant(v.as_real(), s);
        }
        case ConcreteValue::Kind::FastBv:
            return th.bitvec_const(BigInt(v.bv_u64()), v.bv_width());
        case ConcreteValue::Kind::BigBv:
            return th.bitvec_const(v.bv_bigint(), v.bv_width());
        case ConcreteValue::Kind::String:
            return th.string_lit(strings::to_utf8(v.as_string()));
        case ConcreteValue::Kind::TermFallback:
            return v.as_term_fallback();
    }
    return nullptr;
}

Term* SygusEvaluator::to_term(const ConcreteValue& v, Sort* expected_sort) const {
    return to_term(th_, v, expected_sort);
}

// =========================================================================
// SygusEvaluator: Core evaluation entry points
// =========================================================================

ConcreteValue SygusEvaluator::eval_ground(Term* t) {
    EvalFrame frame;
    return eval_rec(t, frame, 0);
}

ConcreteValue SygusEvaluator::eval_point(Term* t, const SamplePoint& pt,
                                         std::span<TermVariable* const> formal_params) {
    EvalFrame frame;
    frame.point = &pt;
    frame.formal_params = formal_params;
    return eval_rec(t, frame, 0);
}

ConcreteValue SygusEvaluator::eval_point(Term* t, const SampleTable& samples, size_t point_idx) {
    if (point_idx >= samples.size()) return ConcreteValue::invalid();
    return eval_point(t, samples.point(point_idx), samples.params());
}

ConcreteValue SygusEvaluator::eval_with_env(
    Term* t, const std::unordered_map<const TermVariable*, ConcreteValue>& env) {
    EvalFrame frame;
    frame.var_env = &env;
    return eval_rec(t, frame, 0);
}

bool SygusEvaluator::eval_all(Term* t, const SampleTable& samples, EvalSignature& out_sig) {
    return eval_all(t, samples, samples.params(), out_sig);
}

bool SygusEvaluator::eval_all(Term* t, const SampleTable& samples,
                              std::span<TermVariable* const> formal_params,
                              EvalSignature& out_sig) {
    const size_t n = samples.size();
    out_sig.resize(n);
    bool all_ok = true;
    EvalFrame frame;
    frame.formal_params = formal_params;
    for (size_t i = 0; i < n; ++i) {
        frame.point = &samples.point(i);
        frame.local_stack.clear();
        ConcreteValue v = eval_rec(t, frame, 0);
        if (!v.is_valid()) all_ok = false;
        out_sig[i] = std::move(v);
    }
    return all_ok;
}

// =========================================================================
// SygusEvaluator: Recursive arena-free evaluation
// =========================================================================

bool SygusEvaluator::values_equal(const ConcreteValue& a, const ConcreteValue& b) const {
    if (!a.is_valid() || !b.is_valid()) return false;
    if (a.kind() == b.kind()) {
        return a == b;
    }
    // Mixed Int / Real comparison.
    if ((a.is_int() && b.is_real()) || (a.is_real() && b.is_int())) {
        return a.to_rational() == b.to_rational();
    }
    return false;
}

Term* SygusEvaluator::canonical_store_term(Term* base, Term* idx, Term* val) const {
    // Unwrap store chain into (base_arr, map<idx_term, val_term>) sorted by idx->id().
    std::map<uint32_t, std::pair<Term*, Term*>> overrides;
    Term* root = base;
    std::vector<std::pair<Term*, Term*>> chain;
    while (root && root->is_application() && root->as_app()->function()->is_intern() &&
           root->as_app()->function()->name() == smtlib::STORE &&
           root->as_app()->num_params() == 3) {
        chain.emplace_back(root->as_app()->param(1), root->as_app()->param(2));
        root = root->as_app()->param(0);
    }
    for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
        overrides[it->first->id()] = *it;
    }
    overrides[idx->id()] = {idx, val};

    // Drop entries that equal the default value of `(as const ...)`.
    Term* default_val = nullptr;
    if (root && root->is_application() && root->as_app()->function()->is_intern() &&
        root->as_app()->function()->name() == smtlib::CONST_SYM &&
        root->as_app()->num_params() == 1) {
        default_val = root->as_app()->param(0);
    }
    Term* acc = root;
    FunctionSymbol* store_f = th_.get_store_fun(base->sort()->real_sort());
    for (const auto& [_, kv] : overrides) {
        if (default_val && kv.second == default_val) continue;
        acc = th_.term(store_f, acc, kv.first, kv.second);
    }
    return acc;
}

ConcreteValue SygusEvaluator::eval_rec(Term* t, EvalFrame& frame, uint32_t depth) {
    if (!t || depth >= kMaxEvalDepth) return ConcreteValue::invalid();
    while (t->is_annotated()) t = t->as_annot()->subterm();

    switch (t->kind()) {
        case TermKind::Constant:
            return from_term_static(t);

        case TermKind::Variable: {
            const TermVariable* tv = t->as_var();
            // 1. Check lexical binder stack (most recent first).
            for (size_t i = frame.local_stack.size(); i-- > 0;) {
                if (frame.local_stack[i].first == tv) {
                    return frame.local_stack[i].second;
                }
            }
            // 2. Check positional SamplePoint.
            if (frame.point) {
                const size_t n = std::min(frame.formal_params.size(), frame.point->size());
                for (size_t i = 0; i < n; ++i) {
                    if (frame.formal_params[i] == tv) {
                        return (*frame.point)[i];
                    }
                }
            }
            // 3. Check explicit env map.
            if (frame.var_env) {
                if (auto it = frame.var_env->find(tv); it != frame.var_env->end()) {
                    return it->second;
                }
            }
            return ConcreteValue::invalid();
        }

        case TermKind::Annotated:
            return eval_rec(t->as_annot()->subterm(), frame, depth + 1);

        case TermKind::Let: {
            auto* lt = t->as_let();
            auto vars = lt->variables();
            auto vals = lt->values();
            std::vector<ConcreteValue> evaled;
            evaled.reserve(vals.size());
            for (Term* v : vals) {
                evaled.push_back(eval_rec(v, frame, depth + 1));
            }
            const size_t mark = frame.local_stack.size();
            for (size_t i = 0; i < vars.size(); ++i) {
                frame.local_stack.emplace_back(vars[i], std::move(evaled[i]));
            }
            ConcreteValue res = eval_rec(lt->subterm(), frame, depth + 1);
            frame.local_stack.resize(mark);
            return res;
        }

        case TermKind::Lambda:
            return ConcreteValue::from_term_fallback(t);

        case TermKind::Match: {
            auto* m = t->as_match();
            ConcreteValue dv = eval_rec(m->data_term(), frame, depth + 1);
            if (!dv.is_term_fallback()) return ConcreteValue::invalid();
            Term* dt_term = dv.as_term_fallback();
            if (!dt_term || !dt_term->is_application() || !dt_term->as_app()->function()->is_constructor()) {
                return ConcreteValue::invalid();
            }
            auto* ctor_app = dt_term->as_app();
            std::string_view cname = ctor_app->function()->name();
            for (const auto& c : m->cases()) {
                if (c.constructor == nullptr) {
                    const size_t mark = frame.local_stack.size();
                    if (c.vars.size() == 1) {
                        frame.local_stack.emplace_back(c.vars[0], dv);
                    }
                    ConcreteValue res = eval_rec(c.body, frame, depth + 1);
                    frame.local_stack.resize(mark);
                    return res;
                }
                if (c.constructor->name() == cname && c.vars.size() == ctor_app->num_params()) {
                    const size_t mark = frame.local_stack.size();
                    for (size_t i = 0; i < c.vars.size(); ++i) {
                        frame.local_stack.emplace_back(c.vars[i], from_term_static(ctor_app->param(i)));
                    }
                    ConcreteValue res = eval_rec(c.body, frame, depth + 1);
                    frame.local_stack.resize(mark);
                    return res;
                }
            }
            return ConcreteValue::invalid();
        }

        case TermKind::Quantified:
            return ConcreteValue::invalid();

        case TermKind::Application:
            return eval_app(t->as_app(), frame, depth);
    }
    return ConcreteValue::invalid();
}

ConcreteValue SygusEvaluator::eval_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    // 1. Model values & 0-ary constants.
    if (fn->is_model_value()) {
        return ConcreteValue::from_term_fallback(app);
    }
    if (fn->is_intern() && ps.empty()) {
        if (name == smtlib::TRUE_SYM) return ConcreteValue::from_bool(true);
        if (name == smtlib::FALSE_SYM) return ConcreteValue::from_bool(false);
        if (Theory::is_rm_const(app)) return ConcreteValue::from_term_fallback(app);
        if (app->sort()->real_sort()->is_reglan_sort()) return ConcreteValue::from_term_fallback(app);
    }

    // 2. Datatype constructor / selector / tester.
    if (fn->is_selector() && ps.size() == 1) {
        ConcreteValue arg = eval_rec(ps[0], frame, depth + 1);
        if (!arg.is_term_fallback()) return ConcreteValue::invalid();
        Term* dt = arg.as_term_fallback();
        if (!dt || !dt->is_application() || !dt->as_app()->function()->is_constructor()) {
            return ConcreteValue::invalid();
        }
        auto* ctor_app = dt->as_app();
        Sort* dt_sort = dt->sort()->real_sort();
        if (!dt_sort->is_datatype_sort()) return ConcreteValue::invalid();
        std::string_view cname = ctor_app->function()->name();
        for (const auto& c : dt_sort->symbol()->dt_constructors()) {
            if (c.name == cname) {
                for (size_t si = 0; si < c.selectors.size() && si < ctor_app->num_params(); ++si) {
                    if (c.selectors[si] == name) {
                        return from_term_static(ctor_app->param(si));
                    }
                }
            }
        }
        // Selector applied to wrong constructor is unspecified (partial).
        return ConcreteValue::invalid();
    }
    if (fn->is_tester() && ps.size() == 1 && fn->indices().size() == 1) {
        ConcreteValue arg = eval_rec(ps[0], frame, depth + 1);
        if (!arg.is_term_fallback()) return ConcreteValue::invalid();
        Term* dt = arg.as_term_fallback();
        if (!dt || !dt->is_application() || !dt->as_app()->function()->is_constructor()) {
            return ConcreteValue::invalid();
        }
        return ConcreteValue::from_bool(fn->indices()[0] == dt->as_app()->function()->name());
    }
    if (fn->is_constructor()) {
        std::vector<Term*> cargs;
        cargs.reserve(ps.size());
        auto psorts = fn->param_sorts();
        for (size_t i = 0; i < ps.size(); ++i) {
            ConcreteValue v = eval_rec(ps[i], frame, depth + 1);
            if (!v.is_valid()) return ConcreteValue::invalid();
            Term* tv = to_term(v, i < psorts.size() ? psorts[i] : nullptr);
            if (!tv) return ConcreteValue::invalid();
            cargs.push_back(tv);
        }
        return ConcreteValue::from_term_fallback(th_.term(fn, cargs));
    }

    // 3. Defined functions (`define-fun`) — evaluate body in local binder stack (zero arena).
    if (fn->is_defined() && fn->definition_vars().size() == ps.size()) {
        std::vector<ConcreteValue> arg_vals;
        arg_vals.reserve(ps.size());
        for (Term* p : ps) {
            arg_vals.push_back(eval_rec(p, frame, depth + 1));
        }
        const size_t mark = frame.local_stack.size();
        auto dvars = fn->definition_vars();
        for (size_t i = 0; i < dvars.size(); ++i) {
            frame.local_stack.emplace_back(dvars[i], std::move(arg_vals[i]));
        }
        ConcreteValue res = eval_rec(fn->definition(), frame, depth + 1);
        frame.local_stack.resize(mark);
        return res;
    }

    // 4. Uninterpreted constants & functions.
    if (fn->is_uninterpreted()) {
        if (ps.empty()) {
            if (auto it = const_bindings_.find(fn); it != const_bindings_.end()) {
                return it->second;
            }
        }
        if (fun_eval_) {
            std::vector<ConcreteValue> arg_vals;
            arg_vals.reserve(ps.size());
            for (Term* p : ps) {
                ConcreteValue v = eval_rec(p, frame, depth + 1);
                if (!v.is_valid()) return ConcreteValue::invalid();
                arg_vals.push_back(std::move(v));
            }
            return fun_eval_(fn, arg_vals);
        }
        return ConcreteValue::invalid();
    }

    // 5. Core Boolean / ITE / = / distinct (short-circuiting & arena-free).
    if (name == smtlib::ITE && ps.size() == 3) {
        ConcreteValue cv = eval_rec(ps[0], frame, depth + 1);
        if (!cv.is_bool()) return ConcreteValue::invalid();
        return eval_rec(cv.as_bool() ? ps[1] : ps[2], frame, depth + 1);
    }
    if (name == smtlib::NOT && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        return a.is_bool() ? ConcreteValue::from_bool(!a.as_bool()) : ConcreteValue::invalid();
    }
    if (name == smtlib::AND && !ps.empty()) {
        bool saw_invalid = false;
        for (Term* p : ps) {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (v.is_bool()) {
                if (!v.as_bool()) return ConcreteValue::from_bool(false);
            } else {
                saw_invalid = true;
            }
        }
        return saw_invalid ? ConcreteValue::invalid() : ConcreteValue::from_bool(true);
    }
    if (name == smtlib::OR && !ps.empty()) {
        bool saw_invalid = false;
        for (Term* p : ps) {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (v.is_bool()) {
                if (v.as_bool()) return ConcreteValue::from_bool(true);
            } else {
                saw_invalid = true;
            }
        }
        return saw_invalid ? ConcreteValue::invalid() : ConcreteValue::from_bool(false);
    }
    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        // Right-associative: a_0 => (a_1 => ... => a_{k-1}) == (not a_0) \/ ... \/ (not a_{k-2}) \/ a_{k-1}.
        bool saw_invalid = false;
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            ConcreteValue v = eval_rec(ps[i], frame, depth + 1);
            if (v.is_bool()) {
                if (!v.as_bool()) return ConcreteValue::from_bool(true);
            } else {
                saw_invalid = true;
            }
        }
        ConcreteValue last = eval_rec(ps.back(), frame, depth + 1);
        if (last.is_bool() && last.as_bool()) return ConcreteValue::from_bool(true);
        if (saw_invalid || !last.is_bool()) return ConcreteValue::invalid();
        return ConcreteValue::from_bool(false);
    }
    if (name == smtlib::XOR && ps.size() >= 2) {
        bool acc = false;
        for (Term* p : ps) {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (!v.is_bool()) return ConcreteValue::invalid();
            acc ^= v.as_bool();
        }
        return ConcreteValue::from_bool(acc);
    }
    if (name == smtlib::EQUALS && ps.size() >= 2) {
        ConcreteValue prev = eval_rec(ps[0], frame, depth + 1);
        if (!prev.is_valid()) return ConcreteValue::invalid();
        for (size_t i = 1; i < ps.size(); ++i) {
            ConcreteValue cur = eval_rec(ps[i], frame, depth + 1);
            if (!cur.is_valid()) return ConcreteValue::invalid();
            if (!values_equal(prev, cur)) return ConcreteValue::from_bool(false);
            prev = std::move(cur);
        }
        return ConcreteValue::from_bool(true);
    }
    if (name == smtlib::DISTINCT && ps.size() >= 2) {
        std::vector<ConcreteValue> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (!v.is_valid()) return ConcreteValue::invalid();
            for (const ConcreteValue& prev : vals) {
                if (values_equal(prev, v)) return ConcreteValue::from_bool(false);
            }
            vals.push_back(std::move(v));
        }
        return ConcreteValue::from_bool(true);
    }

    // 6. Arithmetic (Int / Real) — arena-free.
    if (is_arith_op_name_eval(name)) {
        return eval_arith_app(app, frame, depth);
    }

    // 7. BitVectors — arena-free (64-bit fast path + BigInt > 64).
    if (is_bv_op_name_eval(name)) {
        return eval_bv_app(app, frame, depth);
    }

    // 8. Strings (native UString, arena-free) & RegLan.
    std::string_view canon_str_op = strings::StringRewriter::canonical_op_name(name);
    if (is_direct_string_op_eval(canon_str_op)) {
        return eval_string_app(app, frame, depth);
    }

    // 9. Arrays (`select` evaluated arena-free; `store`/`const` produce canonical TermFallback).
    if (name == smtlib::SELECT && ps.size() == 2) {
        ConcreteValue idx = eval_rec(ps[1], frame, depth + 1);
        if (!idx.is_valid()) return ConcreteValue::invalid();
        return eval_array_select(ps[0], idx, frame, depth + 1);
    }
    if (name == smtlib::CONST_SYM && ps.size() == 1 && app->sort()->real_sort()->is_array_sort()) {
        ConcreteValue v = eval_rec(ps[0], frame, depth + 1);
        if (!v.is_valid()) return ConcreteValue::invalid();
        Term* vt = to_term(v, app->sort()->real_sort()->args()[1]);
        if (!vt) return ConcreteValue::invalid();
        return ConcreteValue::from_term_fallback(th_.term(fn, vt));
    }
    if (name == smtlib::STORE && ps.size() == 3 && app->sort()->real_sort()->is_array_sort()) {
        ConcreteValue av = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue iv = eval_rec(ps[1], frame, depth + 1);
        ConcreteValue vv = eval_rec(ps[2], frame, depth + 1);
        if (!av.is_term_fallback() || !iv.is_valid() || !vv.is_valid()) {
            return ConcreteValue::invalid();
        }
        Sort* as = app->sort()->real_sort();
        Term* it = to_term(iv, as->args()[0]);
        Term* vt = to_term(vv, as->args()[1]);
        if (!it || !vt) return ConcreteValue::invalid();
        return ConcreteValue::from_term_fallback(canonical_store_term(av.as_term_fallback(), it, vt));
    }

    // 10. FP, FF, RegLan (`str.in_re`, `str.replace_re`, `re.*`, etc.).
    return eval_fallback_delegate(app, frame, depth);
}

ConcreteValue SygusEvaluator::eval_arith_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    Sort* ret_s = app->sort()->real_sort();

    if (name == smtlib::TO_REAL && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (a.is_int() || a.is_real()) return ConcreteValue::from_real(a.to_rational());
        return ConcreteValue::invalid();
    }
    if (name == smtlib::TO_INT && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (a.is_int()) return a;
        if (a.is_real()) return ConcreteValue::from_bigint(a.as_real().floor().numerator());
        return ConcreteValue::invalid();
    }
    if (name == smtlib::IS_INT && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (a.is_int()) return ConcreteValue::from_bool(true);
        if (a.is_real()) return ConcreteValue::from_bool(a.as_real().is_integral());
        return ConcreteValue::invalid();
    }
    if (name == smtlib::DIVISIBLE && ps.size() == 1 && fn->indices().size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_int()) return ConcreteValue::invalid();
        BigInt n(fn->indices()[0]);
        if (n.is_zero()) return ConcreteValue::from_bool(a.as_bigint().is_zero());
        return ConcreteValue::from_bool(BigInt::smt_mod(a.as_bigint(), n).is_zero());
    }

    // Comparisons (<, <=, >, >=).
    if (name == smtlib::LT || name == smtlib::LEQ || name == smtlib::GT || name == smtlib::GEQ) {
        if (ps.size() < 2) return ConcreteValue::invalid();
        ConcreteValue prev = eval_rec(ps[0], frame, depth + 1);
        if (!prev.is_int() && !prev.is_real()) return ConcreteValue::invalid();
        for (size_t i = 1; i < ps.size(); ++i) {
            ConcreteValue cur = eval_rec(ps[i], frame, depth + 1);
            if (!cur.is_int() && !cur.is_real()) return ConcreteValue::invalid();
            int c = (prev.is_int() && cur.is_int())
                        ? int_cmp(prev, cur)
                        : prev.to_rational().compare_to(cur.to_rational());
            bool ok = (name == smtlib::LT)  ? (c < 0) :
                      (name == smtlib::LEQ) ? (c <= 0) :
                      (name == smtlib::GT)  ? (c > 0) : (c >= 0);
            if (!ok) return ConcreteValue::from_bool(false);
            prev = std::move(cur);
        }
        return ConcreteValue::from_bool(true);
    }

    // Integer operations (fast int64 path + BigInt overflow).
    if (ret_s->is_int_sort()) {
        if (name == smtlib::ABS && ps.size() == 1) {
            ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
            return a.is_int() ? int_abs(a) : ConcreteValue::invalid();
        }
        if (name == smtlib::MINUS && ps.size() == 1) {
            ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
            return a.is_int() ? int_neg(a) : ConcreteValue::invalid();
        }
        if (name == smtlib::PLUS && !ps.empty()) {
            ConcreteValue acc = eval_rec(ps[0], frame, depth + 1);
            if (!acc.is_int()) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                ConcreteValue v = eval_rec(ps[i], frame, depth + 1);
                if (!v.is_int()) return ConcreteValue::invalid();
                acc = int_add(acc, v);
            }
            return acc;
        }
        if (name == smtlib::MINUS && ps.size() >= 2) {
            ConcreteValue acc = eval_rec(ps[0], frame, depth + 1);
            if (!acc.is_int()) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                ConcreteValue v = eval_rec(ps[i], frame, depth + 1);
                if (!v.is_int()) return ConcreteValue::invalid();
                acc = int_sub(acc, v);
            }
            return acc;
        }
        if (name == smtlib::MUL && !ps.empty()) {
            ConcreteValue acc = eval_rec(ps[0], frame, depth + 1);
            if (!acc.is_int()) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                ConcreteValue v = eval_rec(ps[i], frame, depth + 1);
                if (!v.is_int()) return ConcreteValue::invalid();
                acc = int_mul(acc, v);
            }
            return acc;
        }
        if (name == smtlib::DIV && ps.size() >= 2) {
            ConcreteValue acc = eval_rec(ps[0], frame, depth + 1);
            if (!acc.is_int()) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                ConcreteValue v = eval_rec(ps[i], frame, depth + 1);
                if (!v.is_int()) return ConcreteValue::invalid();
                acc = int_smt_div(acc, v);
                if (!acc.is_valid()) return ConcreteValue::invalid();
            }
            return acc;
        }
        if (name == smtlib::MOD && ps.size() == 2) {
            ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
            ConcreteValue b = eval_rec(ps[1], frame, depth + 1);
            if (!a.is_int() || !b.is_int()) return ConcreteValue::invalid();
            return int_smt_mod(a, b);
        }
        return ConcreteValue::invalid();
    }

    // Real operations.
    if (ret_s->is_real_sort()) {
        auto eval_rat = [&](Term* p, Rational& out) -> bool {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (!v.is_real() && !v.is_int()) return false;
            out = v.to_rational();
            return out.is_rational();
        };
        if (name == smtlib::ABS && ps.size() == 1) {
            Rational a;
            return eval_rat(ps[0], a) ? ConcreteValue::from_real(a.abs()) : ConcreteValue::invalid();
        }
        if (name == smtlib::MINUS && ps.size() == 1) {
            Rational a;
            return eval_rat(ps[0], a) ? ConcreteValue::from_real(a.negate()) : ConcreteValue::invalid();
        }
        if (name == smtlib::PLUS && !ps.empty()) {
            Rational acc;
            if (!eval_rat(ps[0], acc)) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational v;
                if (!eval_rat(ps[i], v)) return ConcreteValue::invalid();
                acc = acc.add(v);
            }
            return ConcreteValue::from_real(acc);
        }
        if (name == smtlib::MINUS && ps.size() >= 2) {
            Rational acc;
            if (!eval_rat(ps[0], acc)) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational v;
                if (!eval_rat(ps[i], v)) return ConcreteValue::invalid();
                acc = acc.sub(v);
            }
            return ConcreteValue::from_real(acc);
        }
        if (name == smtlib::MUL && !ps.empty()) {
            Rational acc;
            if (!eval_rat(ps[0], acc)) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational v;
                if (!eval_rat(ps[i], v)) return ConcreteValue::invalid();
                acc = acc.mul(v);
            }
            return ConcreteValue::from_real(acc);
        }
        if (name == smtlib::DIVIDE && ps.size() >= 2) {
            Rational acc;
            if (!eval_rat(ps[0], acc)) return ConcreteValue::invalid();
            for (size_t i = 1; i < ps.size(); ++i) {
                Rational v;
                if (!eval_rat(ps[i], v) || v.is_zero()) return ConcreteValue::invalid();
                acc = acc.div(v);
            }
            return ConcreteValue::from_real(acc);
        }
    }

    return ConcreteValue::invalid();
}

ConcreteValue SygusEvaluator::eval_bv_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();
    Sort* ret_s = app->sort()->real_sort();

    // BV <-> Int conversions.
    if ((name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT || name == "bv2int") && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        if (a.is_fast_bv() && a.bv_u64() <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
            return ConcreteValue::from_int(static_cast<int64_t>(a.bv_u64()));
        }
        return ConcreteValue::from_bigint(a.bv_bigint());
    }
    if (name == smtlib::SBV_TO_INT && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        if (a.is_fast_bv()) {
            return ConcreteValue::from_int(bv_to_signed_i64(a.bv_u64(), a.bv_width()));
        }
        return ConcreteValue::from_bigint(bv_to_signed_big(a.bv_bigint(), a.bv_width()));
    }
    if ((name == smtlib::INT_TO_BV || name == smtlib::NAT2BV || name == "int2bv") &&
        ps.size() == 1 && ret_s->is_bitvec_sort()) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_int()) return ConcreteValue::invalid();
        uint32_t w = ret_s->bitvec_width();
        if (w <= 64 && a.is_int64()) {
            return ConcreteValue::from_bv(static_cast<uint64_t>(a.as_i64()), w);
        }
        return ConcreteValue::from_bv(a.as_bigint(), w);
    }

    // Comparisons.
    if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
         name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE) &&
        ps.size() == 2) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue b = eval_rec(ps[1], frame, depth + 1);
        if (!a.is_bv() || !b.is_bv() || a.bv_width() != b.bv_width()) return ConcreteValue::invalid();
        uint32_t w = a.bv_width();
        if (a.is_fast_bv()) {
            uint64_t ua = a.bv_u64(), ub = b.bv_u64();
            int64_t sa = bv_to_signed_i64(ua, w), sb = bv_to_signed_i64(ub, w);
            bool r = (name == smtlib::BVULT) ? (ua < ub) :
                     (name == smtlib::BVULE) ? (ua <= ub) :
                     (name == smtlib::BVUGT) ? (ua > ub) :
                     (name == smtlib::BVUGE) ? (ua >= ub) :
                     (name == smtlib::BVSLT) ? (sa < sb) :
                     (name == smtlib::BVSLE) ? (sa <= sb) :
                     (name == smtlib::BVSGT) ? (sa > sb) : (sa >= sb);
            return ConcreteValue::from_bool(r);
        }
        BigInt ua = a.bv_bigint(), ub = b.bv_bigint();
        BigInt sa = bv_to_signed_big(ua, w), sb = bv_to_signed_big(ub, w);
        bool r = (name == smtlib::BVULT) ? (ua < ub) :
                 (name == smtlib::BVULE) ? (ua <= ub) :
                 (name == smtlib::BVUGT) ? (ua > ub) :
                 (name == smtlib::BVUGE) ? (ua >= ub) :
                 (name == smtlib::BVSLT) ? (sa < sb) :
                 (name == smtlib::BVSLE) ? (sa <= sb) :
                 (name == smtlib::BVSGT) ? (sa > sb) : (sa >= sb);
        return ConcreteValue::from_bool(r);
    }

    // Overflow predicates.
    if (name == smtlib::BVNEGO && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        uint32_t w = a.bv_width();
        if (a.is_fast_bv()) return ConcreteValue::from_bool(a.bv_u64() == bv_sign_bit_u64(w));
        return ConcreteValue::from_bool(a.bv_bigint() == BigInt::pow2(w - 1u));
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO || name == smtlib::BVUSUBO ||
         name == smtlib::BVSSUBO || name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
         name == smtlib::BVSDIVO) && ps.size() == 2) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue b = eval_rec(ps[1], frame, depth + 1);
        if (!a.is_bv() || !b.is_bv() || a.bv_width() != b.bv_width()) return ConcreteValue::invalid();
        uint32_t w = a.bv_width();
        if (a.is_fast_bv()) {
            uint64_t ua = a.bv_u64(), ub = b.bv_u64();
            int64_t sa = bv_to_signed_i64(ua, w), sb = bv_to_signed_i64(ub, w);
            __int128 smin = -(static_cast<__int128>(1) << (w - 1u));
            __int128 smax = (static_cast<__int128>(1) << (w - 1u)) - 1;
            bool r = false;
            if (name == smtlib::BVUADDO) {
                unsigned __int128 sum = static_cast<unsigned __int128>(ua) + ub;
                r = (w == 64) ? ((sum >> 64) != 0) : (sum >= (static_cast<unsigned __int128>(1) << w));
            } else if (name == smtlib::BVSADDO) {
                __int128 s = static_cast<__int128>(sa) + sb;
                r = (s < smin || s > smax);
            } else if (name == smtlib::BVUSUBO) {
                r = (ua < ub);
            } else if (name == smtlib::BVSSUBO) {
                __int128 s = static_cast<__int128>(sa) - sb;
                r = (s < smin || s > smax);
            } else if (name == smtlib::BVUMULO) {
                unsigned __int128 prod = static_cast<unsigned __int128>(ua) * ub;
                r = (w == 64) ? ((prod >> 64) != 0) : (prod >= (static_cast<unsigned __int128>(1) << w));
            } else if (name == smtlib::BVSMULO) {
                __int128 prod = static_cast<__int128>(sa) * sb;
                r = (prod < smin || prod > smax);
            } else {
                r = (ua == bv_sign_bit_u64(w) && ub == bv_mask_u64(w));
            }
            return ConcreteValue::from_bool(r);
        }
        BigInt ua = a.bv_bigint(), ub = b.bv_bigint();
        BigInt mod = BigInt::pow2(w);
        BigInt half = BigInt::pow2(w - 1u);
        BigInt max_s = half - BigInt(1);
        BigInt min_s = -half;
        BigInt sa = bv_to_signed_big(ua, w), sb = bv_to_signed_big(ub, w);
        bool r = false;
        if (name == smtlib::BVUADDO) r = (ua + ub) >= mod;
        else if (name == smtlib::BVSADDO) { BigInt s = sa + sb; r = (s > max_s || s < min_s); }
        else if (name == smtlib::BVUSUBO) r = (ua < ub);
        else if (name == smtlib::BVSSUBO) { BigInt s = sa - sb; r = (s > max_s || s < min_s); }
        else if (name == smtlib::BVUMULO) r = (ua * ub) >= mod;
        else if (name == smtlib::BVSMULO) { BigInt p = sa * sb; r = (p > max_s || p < min_s); }
        else r = (ua == half && ub == mod - BigInt(1));
        return ConcreteValue::from_bool(r);
    }

    if (!ret_s->is_bitvec_sort() || ps.empty()) return ConcreteValue::invalid();
    const uint32_t out_w = ret_s->bitvec_width();

    // Structural BV ops (concat, extract, zero_extend, sign_extend, repeat, rotate).
    if (name == smtlib::CONCAT) {
        if (out_w <= 64) {
            uint64_t acc = 0;
            for (Term* p : ps) {
                ConcreteValue v = eval_rec(p, frame, depth + 1);
                if (!v.is_fast_bv()) return ConcreteValue::invalid();
                uint32_t vw = v.bv_width();
                if (vw == 64) acc = v.bv_u64();
                else acc = (acc << vw) | v.bv_u64();
            }
            return ConcreteValue::from_bv(acc, out_w);
        }
        BigInt acc = BigInt::zero();
        for (Term* p : ps) {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (!v.is_bv()) return ConcreteValue::invalid();
            acc = (acc << v.bv_width()) | v.bv_bigint();
        }
        return ConcreteValue::from_bv(acc, out_w);
    }

    if (name == smtlib::EXTRACT && ps.size() == 1 && fn->indices().size() == 2) {
        uint32_t hi = 0, lo = 0;
        if (!parse_u32_index(fn->indices()[0], hi) || !parse_u32_index(fn->indices()[1], lo) || hi < lo) {
            return ConcreteValue::invalid();
        }
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv() || hi >= a.bv_width()) return ConcreteValue::invalid();
        uint32_t ew = hi - lo + 1u;
        if (a.is_fast_bv()) {
            return ConcreteValue::from_bv((a.bv_u64() >> lo) & bv_mask_u64(ew), ew);
        }
        return ConcreteValue::from_bv(a.bv_bigint() >> lo, ew);
    }

    if (name == smtlib::ZERO_EXTEND && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        if (out_w <= 64 && a.is_fast_bv()) return ConcreteValue::from_bv(a.bv_u64(), out_w);
        return ConcreteValue::from_bv(a.bv_bigint(), out_w);
    }

    if (name == smtlib::SIGN_EXTEND && ps.size() == 1) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        uint32_t pw = a.bv_width();
        if (out_w <= 64 && a.is_fast_bv()) {
            uint64_t u = a.bv_u64();
            if ((u & bv_sign_bit_u64(pw)) != 0) {
                u |= (bv_mask_u64(out_w) & ~bv_mask_u64(pw));
            }
            return ConcreteValue::from_bv(u, out_w);
        }
        return ConcreteValue::from_bv(bv_to_signed_big(a.bv_bigint(), pw), out_w);
    }

    if (name == smtlib::REPEAT && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = 0;
        if (!parse_u32_index(fn->indices()[0], k) || k == 0) return ConcreteValue::invalid();
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        uint32_t pw = a.bv_width();
        if (out_w <= 64 && a.is_fast_bv()) {
            uint64_t u = a.bv_u64();
            uint64_t acc = u;
            for (uint32_t i = 1; i < k; ++i) {
                acc = (pw == 64) ? u : ((acc << pw) | u);
            }
            return ConcreteValue::from_bv(acc, out_w);
        }
        BigInt u = a.bv_bigint();
        BigInt acc = u;
        for (uint32_t i = 1; i < k; ++i) acc = (acc << pw) | u;
        return ConcreteValue::from_bv(acc, out_w);
    }

    if ((name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) &&
        ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t idx = 0;
        if (!parse_u32_index(fn->indices()[0], idx)) return ConcreteValue::invalid();
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        if (!a.is_bv()) return ConcreteValue::invalid();
        uint32_t k = idx % out_w;
        if (name == smtlib::ROTATE_RIGHT) k = (out_w - k) % out_w;
        if (k == 0) return a;
        if (a.is_fast_bv()) {
            uint64_t u = a.bv_u64();
            uint64_t rot = ((u << k) | (u >> (out_w - k))) & bv_mask_u64(out_w);
            return ConcreteValue::from_bv(rot, out_w);
        }
        BigInt u = a.bv_bigint();
        BigInt rot = bv_mask_big((u << k) | (u >> (out_w - k)), out_w);
        return ConcreteValue::from_bv(rot, out_w);
    }

    if (name == smtlib::BVCOMP && ps.size() == 2) {
        ConcreteValue a = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue b = eval_rec(ps[1], frame, depth + 1);
        if (!a.is_bv() || !b.is_bv() || a.bv_width() != b.bv_width()) return ConcreteValue::invalid();
        return ConcreteValue::from_bv((a == b) ? uint64_t{1} : uint64_t{0}, 1);
    }

    // Same-width BV arithmetic/bitwise ops: fast 64-bit path!
    if (out_w <= 64) {
        const uint64_t mask = bv_mask_u64(out_w);
        const uint64_t sbit = bv_sign_bit_u64(out_w);
        auto eval_u = [&](Term* p, uint64_t& out) -> bool {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (!v.is_fast_bv() || v.bv_width() != out_w) return false;
            out = v.bv_u64();
            return true;
        };

        uint64_t a = 0, b = 0;
        if (name == smtlib::BVNOT && ps.size() == 1 && eval_u(ps[0], a)) {
            return ConcreteValue::from_bv((~a) & mask, out_w);
        }
        if (name == smtlib::BVNEG && ps.size() == 1 && eval_u(ps[0], a)) {
            return ConcreteValue::from_bv((~a + 1u) & mask, out_w);
        }
        if (name == smtlib::BVAND && eval_u(ps[0], a)) {
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!eval_u(ps[i], b)) return ConcreteValue::invalid();
                a &= b;
            }
            return ConcreteValue::from_bv(a, out_w);
        }
        if (name == smtlib::BVOR && eval_u(ps[0], a)) {
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!eval_u(ps[i], b)) return ConcreteValue::invalid();
                a |= b;
            }
            return ConcreteValue::from_bv(a, out_w);
        }
        if (name == smtlib::BVXOR && eval_u(ps[0], a)) {
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!eval_u(ps[i], b)) return ConcreteValue::invalid();
                a ^= b;
            }
            return ConcreteValue::from_bv(a, out_w);
        }
        if (name == smtlib::BVNAND && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            return ConcreteValue::from_bv((~(a & b)) & mask, out_w);
        }
        if (name == smtlib::BVNOR && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            return ConcreteValue::from_bv((~(a | b)) & mask, out_w);
        }
        if (name == smtlib::BVXNOR && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            return ConcreteValue::from_bv((~(a ^ b)) & mask, out_w);
        }
        if (name == smtlib::BVADD && eval_u(ps[0], a)) {
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!eval_u(ps[i], b)) return ConcreteValue::invalid();
                a = (a + b) & mask;
            }
            return ConcreteValue::from_bv(a, out_w);
        }
        if (name == smtlib::BVSUB && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            return ConcreteValue::from_bv((a - b) & mask, out_w);
        }
        if (name == smtlib::BVMUL && eval_u(ps[0], a)) {
            for (size_t i = 1; i < ps.size(); ++i) {
                if (!eval_u(ps[i], b)) return ConcreteValue::invalid();
                a = (a * b) & mask;
            }
            return ConcreteValue::from_bv(a, out_w);
        }
        if (name == smtlib::BVUDIV && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            return ConcreteValue::from_bv((b == 0) ? mask : (a / b), out_w);
        }
        if (name == smtlib::BVUREM && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            return ConcreteValue::from_bv((b == 0) ? a : (a % b), out_w);
        }
        if (name == smtlib::BVSDIV && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            bool sa = (a & sbit) != 0;
            bool sb = (b & sbit) != 0;
            uint64_t aa = sa ? ((~a + 1u) & mask) : a;
            uint64_t ab = sb ? ((~b + 1u) & mask) : b;
            uint64_t u = (ab == 0) ? mask : (aa / ab);
            uint64_t r = (sa == sb) ? u : ((~u + 1u) & mask);
            return ConcreteValue::from_bv(r, out_w);
        }
        if (name == smtlib::BVSREM && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            bool sa = (a & sbit) != 0;
            bool sb = (b & sbit) != 0;
            uint64_t aa = sa ? ((~a + 1u) & mask) : a;
            uint64_t ab = sb ? ((~b + 1u) & mask) : b;
            uint64_t u = (ab == 0) ? aa : (aa % ab);
            uint64_t r = sa ? ((~u + 1u) & mask) : u;
            return ConcreteValue::from_bv(r, out_w);
        }
        if (name == smtlib::BVSMOD && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            bool sa = (a & sbit) != 0;
            bool sb = (b & sbit) != 0;
            uint64_t aa = sa ? ((~a + 1u) & mask) : a;
            uint64_t ab = sb ? ((~b + 1u) & mask) : b;
            uint64_t u = (ab == 0) ? aa : (aa % ab);
            uint64_t r = 0;
            if (u == 0) r = 0;
            else if (!sa && !sb) r = u;
            else if (sa && !sb) r = ((~u + 1u) + b) & mask;
            else if (!sa && sb) r = (u + b) & mask;
            else r = (~u + 1u) & mask;
            return ConcreteValue::from_bv(r, out_w);
        }
        if (name == smtlib::BVSHL && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            if (b >= out_w) return ConcreteValue::from_bv(uint64_t{0}, out_w);
            return ConcreteValue::from_bv((a << b) & mask, out_w);
        }
        if (name == smtlib::BVLSHR && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            if (b >= out_w) return ConcreteValue::from_bv(uint64_t{0}, out_w);
            return ConcreteValue::from_bv(a >> b, out_w);
        }
        if (name == smtlib::BVASHR && ps.size() == 2 && eval_u(ps[0], a) && eval_u(ps[1], b)) {
            bool neg = (a & sbit) != 0;
            if (b >= out_w) return ConcreteValue::from_bv(neg ? mask : uint64_t{0}, out_w);
            if (b == 0) return ConcreteValue::from_bv(a, out_w);
            uint64_t q = a >> b;
            if (neg) q |= (mask & ~bv_mask_u64(out_w - static_cast<uint32_t>(b)));
            return ConcreteValue::from_bv(q, out_w);
        }
        return ConcreteValue::invalid();
    }

    // Wide BitVectors (> 64 bits) — arena-free via BigInt.
    const BigInt mod = BigInt::pow2(out_w);
    const BigInt all1 = mod - BigInt(1);
    const BigInt half = BigInt::pow2(out_w - 1u);
    auto eval_b = [&](Term* p, BigInt& out) -> bool {
        ConcreteValue v = eval_rec(p, frame, depth + 1);
        if (!v.is_bv() || v.bv_width() != out_w) return false;
        out = v.bv_bigint();
        return true;
    };

    BigInt a, b;
    if (name == smtlib::BVNOT && ps.size() == 1 && eval_b(ps[0], a)) {
        return ConcreteValue::from_bv(all1 - a, out_w);
    }
    if (name == smtlib::BVNEG && ps.size() == 1 && eval_b(ps[0], a)) {
        return ConcreteValue::from_bv(mod - a, out_w);
    }
    if (name == smtlib::BVAND && eval_b(ps[0], a)) {
        for (size_t i = 1; i < ps.size(); ++i) {
            if (!eval_b(ps[i], b)) return ConcreteValue::invalid();
            a = a & b;
        }
        return ConcreteValue::from_bv(a, out_w);
    }
    if (name == smtlib::BVOR && eval_b(ps[0], a)) {
        for (size_t i = 1; i < ps.size(); ++i) {
            if (!eval_b(ps[i], b)) return ConcreteValue::invalid();
            a = a | b;
        }
        return ConcreteValue::from_bv(a, out_w);
    }
    if (name == smtlib::BVXOR && eval_b(ps[0], a)) {
        for (size_t i = 1; i < ps.size(); ++i) {
            if (!eval_b(ps[i], b)) return ConcreteValue::invalid();
            a = a ^ b;
        }
        return ConcreteValue::from_bv(a, out_w);
    }
    if (name == smtlib::BVNAND && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        return ConcreteValue::from_bv(all1 - (a & b), out_w);
    }
    if (name == smtlib::BVNOR && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        return ConcreteValue::from_bv(all1 - (a | b), out_w);
    }
    if (name == smtlib::BVXNOR && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        return ConcreteValue::from_bv(all1 - (a ^ b), out_w);
    }
    if (name == smtlib::BVADD && eval_b(ps[0], a)) {
        for (size_t i = 1; i < ps.size(); ++i) {
            if (!eval_b(ps[i], b)) return ConcreteValue::invalid();
            a += b;
        }
        return ConcreteValue::from_bv(a, out_w);
    }
    if (name == smtlib::BVSUB && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        return ConcreteValue::from_bv(a - b, out_w);
    }
    if (name == smtlib::BVMUL && eval_b(ps[0], a)) {
        for (size_t i = 1; i < ps.size(); ++i) {
            if (!eval_b(ps[i], b)) return ConcreteValue::invalid();
            a = bv_mask_big(a * b, out_w);
        }
        return ConcreteValue::from_bv(a, out_w);
    }
    if (name == smtlib::BVUDIV && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        return ConcreteValue::from_bv(b.is_zero() ? all1 : BigInt::smt_div(a, b), out_w);
    }
    if (name == smtlib::BVUREM && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        return ConcreteValue::from_bv(b.is_zero() ? a : BigInt::smt_mod(a, b), out_w);
    }
    if (name == smtlib::BVSDIV && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        bool sa = a >= half, sb = b >= half;
        BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
        BigInt u = ab.is_zero() ? all1 : BigInt::smt_div(aa, ab);
        return ConcreteValue::from_bv((sa == sb) ? u : (mod - u), out_w);
    }
    if (name == smtlib::BVSREM && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        bool sa = a >= half, sb = b >= half;
        BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
        BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
        return ConcreteValue::from_bv(sa ? (mod - u) : u, out_w);
    }
    if (name == smtlib::BVSMOD && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        bool sa = a >= half, sb = b >= half;
        BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
        BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
        if (u.is_zero()) return ConcreteValue::from_bv(BigInt::zero(), out_w);
        if (!sa && !sb) return ConcreteValue::from_bv(u, out_w);
        if (sa && !sb) return ConcreteValue::from_bv((mod - u) + b, out_w);
        if (!sa && sb) return ConcreteValue::from_bv(u + b, out_w);
        return ConcreteValue::from_bv(mod - u, out_w);
    }
    if (name == smtlib::BVSHL && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        if (b >= BigInt(out_w)) return ConcreteValue::from_bv(BigInt::zero(), out_w);
        return ConcreteValue::from_bv(a << b.to_u64(), out_w);
    }
    if (name == smtlib::BVLSHR && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        if (b >= BigInt(out_w)) return ConcreteValue::from_bv(BigInt::zero(), out_w);
        return ConcreteValue::from_bv(a >> b.to_u64(), out_w);
    }
    if (name == smtlib::BVASHR && ps.size() == 2 && eval_b(ps[0], a) && eval_b(ps[1], b)) {
        bool neg = a >= half;
        if (b >= BigInt(out_w)) return ConcreteValue::from_bv(neg ? all1 : BigInt::zero(), out_w);
        uint64_t sh = b.to_u64();
        if (sh == 0) return ConcreteValue::from_bv(a, out_w);
        BigInt q = a >> sh;
        return ConcreteValue::from_bv(neg ? (mod - BigInt::pow2(out_w - sh) + q) : q, out_w);
    }
    return ConcreteValue::invalid();
}

ConcreteValue SygusEvaluator::eval_string_app(ApplicationTerm* app, EvalFrame& frame, uint32_t depth) {
    std::string_view op = strings::StringRewriter::canonical_op_name(app->function()->name());
    auto ps = app->parameters();

    if (op == smtlib::STR_CONCAT && ps.size() >= 2) {
        strings::UString acc;
        for (Term* p : ps) {
            ConcreteValue v = eval_rec(p, frame, depth + 1);
            if (!v.is_string()) return ConcreteValue::invalid();
            acc.append(v.as_string());
        }
        return ConcreteValue::from_string(std::move(acc));
    }
    if (op == smtlib::STR_LEN && ps.size() == 1) {
        ConcreteValue v = eval_rec(ps[0], frame, depth + 1);
        if (!v.is_string()) return ConcreteValue::invalid();
        return ConcreteValue::from_int(static_cast<int64_t>(v.as_string().size()));
    }
    if ((op == smtlib::STR_LT || op == smtlib::STR_LEQ) && ps.size() >= 2) {
        const bool strict = (op == smtlib::STR_LT);
        ConcreteValue prev = eval_rec(ps[0], frame, depth + 1);
        if (!prev.is_string()) return ConcreteValue::invalid();
        for (size_t i = 1; i < ps.size(); ++i) {
            ConcreteValue cur = eval_rec(ps[i], frame, depth + 1);
            if (!cur.is_string()) return ConcreteValue::invalid();
            bool ok = strict ? (prev.as_string() < cur.as_string())
                             : (prev.as_string() <= cur.as_string());
            if (!ok) return ConcreteValue::from_bool(false);
            prev = std::move(cur);
        }
        return ConcreteValue::from_bool(true);
    }
    if (op == smtlib::STR_AT && ps.size() == 2) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue iv = eval_rec(ps[1], frame, depth + 1);
        if (!sv.is_string() || !iv.is_int()) return ConcreteValue::invalid();
        const auto& s = sv.as_string();
        if (!iv.is_int64() || iv.as_i64() < 0 || static_cast<uint64_t>(iv.as_i64()) >= s.size()) {
            return ConcreteValue::from_string(strings::UString{});
        }
        return ConcreteValue::from_string(
            strings::UString::from_char(s[static_cast<size_t>(iv.as_i64())]));
    }
    if (op == smtlib::STR_SUBSTR && ps.size() == 3) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue iv = eval_rec(ps[1], frame, depth + 1);
        ConcreteValue lv = eval_rec(ps[2], frame, depth + 1);
        if (!sv.is_string() || !iv.is_int() || !lv.is_int()) return ConcreteValue::invalid();
        const auto& s = sv.as_string();
        if (!iv.is_int64() || iv.as_i64() < 0 || static_cast<uint64_t>(iv.as_i64()) >= s.size()) {
            return ConcreteValue::from_string(strings::UString{});
        }
        if ((lv.is_int64() && lv.as_i64() <= 0) || (!lv.is_int64() && lv.as_bigint().is_negative())) {
            return ConcreteValue::from_string(strings::UString{});
        }
        size_t start = static_cast<size_t>(iv.as_i64());
        size_t avail = s.size() - start;
        size_t count = avail;
        if (lv.is_int64() && static_cast<uint64_t>(lv.as_i64()) < avail) {
            count = static_cast<size_t>(lv.as_i64());
        }
        return ConcreteValue::from_string(s.substr(start, count));
    }
    if (op == smtlib::STR_PREFIXOF && ps.size() == 2) {
        ConcreteValue pv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue sv = eval_rec(ps[1], frame, depth + 1);
        if (!pv.is_string() || !sv.is_string()) return ConcreteValue::invalid();
        return ConcreteValue::from_bool(sv.as_string().starts_with(pv.as_string()));
    }
    if (op == smtlib::STR_SUFFIXOF && ps.size() == 2) {
        ConcreteValue pv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue sv = eval_rec(ps[1], frame, depth + 1);
        if (!pv.is_string() || !sv.is_string()) return ConcreteValue::invalid();
        return ConcreteValue::from_bool(sv.as_string().ends_with(pv.as_string()));
    }
    if (op == smtlib::STR_CONTAINS && ps.size() == 2) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue sub = eval_rec(ps[1], frame, depth + 1);
        if (!sv.is_string() || !sub.is_string()) return ConcreteValue::invalid();
        return ConcreteValue::from_bool(sv.as_string().contains(sub.as_string()));
    }
    if (op == smtlib::STR_INDEXOF && ps.size() == 3) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue sub = eval_rec(ps[1], frame, depth + 1);
        ConcreteValue iv = eval_rec(ps[2], frame, depth + 1);
        if (!sv.is_string() || !sub.is_string() || !iv.is_int()) return ConcreteValue::invalid();
        const auto& s = sv.as_string();
        if (!iv.is_int64() || iv.as_i64() < 0 || static_cast<uint64_t>(iv.as_i64()) > s.size()) {
            return ConcreteValue::from_int(-1);
        }
        auto pos = s.find(sub.as_string(), static_cast<size_t>(iv.as_i64()));
        return pos ? ConcreteValue::from_int(static_cast<int64_t>(*pos)) : ConcreteValue::from_int(-1);
    }
    if (op == smtlib::STR_REPLACE && ps.size() == 3) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue from = eval_rec(ps[1], frame, depth + 1);
        ConcreteValue to = eval_rec(ps[2], frame, depth + 1);
        if (!sv.is_string() || !from.is_string() || !to.is_string()) return ConcreteValue::invalid();
        return ConcreteValue::from_string(sv.as_string().replace_first(from.as_string(), to.as_string()));
    }
    if (op == smtlib::STR_REPLACE_ALL && ps.size() == 3) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        ConcreteValue from = eval_rec(ps[1], frame, depth + 1);
        ConcreteValue to = eval_rec(ps[2], frame, depth + 1);
        if (!sv.is_string() || !from.is_string() || !to.is_string()) return ConcreteValue::invalid();
        return ConcreteValue::from_string(sv.as_string().replace_all(from.as_string(), to.as_string()));
    }
    if (op == smtlib::STR_IS_DIGIT && ps.size() == 1) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        if (!sv.is_string()) return ConcreteValue::invalid();
        const auto& s = sv.as_string();
        return ConcreteValue::from_bool(s.size() == 1 && strings::is_ascii_digit(s[0]));
    }
    if (op == smtlib::STR_TO_CODE && ps.size() == 1) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        if (!sv.is_string()) return ConcreteValue::invalid();
        const auto& s = sv.as_string();
        return ConcreteValue::from_int(s.size() == 1 ? static_cast<int64_t>(s[0]) : -1);
    }
    if (op == smtlib::STR_FROM_CODE && ps.size() == 1) {
        ConcreteValue iv = eval_rec(ps[0], frame, depth + 1);
        if (!iv.is_int()) return ConcreteValue::invalid();
        if (!iv.is_int64() || iv.as_i64() < 0 ||
            static_cast<uint64_t>(iv.as_i64()) > strings::kMaxCodePoint) {
            return ConcreteValue::from_string(strings::UString{});
        }
        return ConcreteValue::from_string(
            strings::UString::from_char(static_cast<uint32_t>(iv.as_i64())));
    }
    if (op == smtlib::STR_TO_INT && ps.size() == 1) {
        ConcreteValue sv = eval_rec(ps[0], frame, depth + 1);
        if (!sv.is_string()) return ConcreteValue::invalid();
        const auto& s = sv.as_string();
        if (s.empty()) return ConcreteValue::from_int(-1);
        // Fast path for <= 18 digits (guaranteed to fit in int64_t).
        if (s.size() <= 18) {
            int64_t acc = 0;
            for (uint32_t cp : s) {
                if (!strings::is_ascii_digit(cp)) return ConcreteValue::from_int(-1);
                acc = acc * 10 + static_cast<int64_t>(cp - '0');
            }
            return ConcreteValue::from_int(acc);
        }
        std::string digits;
        digits.reserve(s.size());
        for (uint32_t cp : s) {
            if (!strings::is_ascii_digit(cp)) return ConcreteValue::from_int(-1);
            digits.push_back(static_cast<char>(cp));
        }
        return ConcreteValue::from_bigint(BigInt(digits, 10));
    }
    if (op == smtlib::STR_FROM_INT && ps.size() == 1) {
        ConcreteValue iv = eval_rec(ps[0], frame, depth + 1);
        if (!iv.is_int()) return ConcreteValue::invalid();
        if (iv.is_int64()) {
            int64_t v = iv.as_i64();
            if (v < 0) return ConcreteValue::from_string(strings::UString{});
            return ConcreteValue::from_ascii(std::to_string(v));
        }
        BigInt b = iv.as_bigint();
        if (b.is_negative()) return ConcreteValue::from_string(strings::UString{});
        return ConcreteValue::from_ascii(b.to_string(10));
    }
    return ConcreteValue::invalid();
}

ConcreteValue SygusEvaluator::eval_array_select(Term* arr_term, const ConcreteValue& idx,
                                                EvalFrame& frame, uint32_t depth) {
    if (!arr_term || depth >= kMaxEvalDepth) return ConcreteValue::invalid();
    while (arr_term->is_annotated()) arr_term = arr_term->as_annot()->subterm();

    // Direct AST fast path (avoids materializing intermediate store Terms!).
    if (arr_term->is_application() && arr_term->as_app()->function()->is_intern()) {
        auto* aa = arr_term->as_app();
        std::string_view an = aa->function()->name();
        if (an == smtlib::CONST_SYM && aa->num_params() == 1) {
            return eval_rec(aa->param(0), frame, depth + 1);
        }
        if (an == smtlib::STORE && aa->num_params() == 3) {
            ConcreteValue k = eval_rec(aa->param(1), frame, depth + 1);
            if (!k.is_valid()) return ConcreteValue::invalid();
            if (values_equal(k, idx)) {
                return eval_rec(aa->param(2), frame, depth + 1);
            }
            return eval_array_select(aa->param(0), idx, frame, depth + 1);
        }
        if (an == smtlib::ITE && aa->num_params() == 3) {
            ConcreteValue c = eval_rec(aa->param(0), frame, depth + 1);
            if (!c.is_bool()) return ConcreteValue::invalid();
            return eval_array_select(c.as_bool() ? aa->param(1) : aa->param(2), idx, frame, depth + 1);
        }
    }
    if (arr_term->is_lambda()) {
        auto* lm = arr_term->as_lambda();
        if (lm->variables().size() == 1) {
            const size_t mark = frame.local_stack.size();
            frame.local_stack.emplace_back(lm->variables()[0], idx);
            ConcreteValue res = eval_rec(lm->subterm(), frame, depth + 1);
            frame.local_stack.resize(mark);
            return res;
        }
    }

    // Evaluate `arr_term` to a ConcreteValue TermFallback and inspect the resulting value.
    ConcreteValue av = eval_rec(arr_term, frame, depth + 1);
    if (!av.is_term_fallback()) return ConcreteValue::invalid();
    Term* cur = av.as_term_fallback();
    uint32_t steps = 0;
    while (cur && steps++ < kMaxEvalDepth) {
        while (cur->is_annotated()) cur = cur->as_annot()->subterm();
        if (cur->is_lambda() && cur->as_lambda()->variables().size() == 1) {
            const size_t mark = frame.local_stack.size();
            frame.local_stack.emplace_back(cur->as_lambda()->variables()[0], idx);
            ConcreteValue res = eval_rec(cur->as_lambda()->subterm(), frame, depth + 1);
            frame.local_stack.resize(mark);
            return res;
        }
        if (!cur->is_application() || !cur->as_app()->function()->is_intern()) break;
        auto* ca = cur->as_app();
        std::string_view cn = ca->function()->name();
        if (cn == smtlib::CONST_SYM && ca->num_params() == 1) {
            return from_term_static(ca->param(0));
        }
        if (cn == smtlib::STORE && ca->num_params() == 3) {
            ConcreteValue k = from_term_static(ca->param(1));
            if (!k.is_valid()) return ConcreteValue::invalid();
            if (values_equal(k, idx)) {
                return from_term_static(ca->param(2));
            }
            cur = ca->param(0);
            continue;
        }
        break;
    }
    return ConcreteValue::invalid();
}

ConcreteValue SygusEvaluator::eval_fallback_delegate(ApplicationTerm* app, EvalFrame& frame, uint32_t depth) {
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();

    auto eval_child_to_term = [&](Term* p) -> Term* {
        ConcreteValue v = eval_rec(p, frame, depth + 1);
        if (!v.is_valid()) return nullptr;
        return to_term(v, p->sort()->real_sort());
    };

    // FloatingPoint delegation to ModelBuilder::eval_fp_app (preserves partiality by default).
    if (fp::is_fp_operator_name(name)) {
        if (Term* r = ModelBuilder::eval_fp_app(th_, app, eval_child_to_term, default_on_unspecified_fp_)) {
            return from_term_static(r);
        }
        return ConcreteValue::invalid();
    }

    // FiniteField delegation to ModelBuilder::eval_ff_app.
    if (name == smtlib::FF_ADD || name == smtlib::FF_SUB || name == smtlib::FF_NEG ||
        name == smtlib::FF_MUL || name == smtlib::FF_BITSUM) {
        if (Term* r = ModelBuilder::eval_ff_app(th_, app, eval_child_to_term)) {
            return from_term_static(r);
        }
        return ConcreteValue::invalid();
    }

    // RegLan & regex-involving string ops via reusable StringRewriter.
    if (strings::StringState::is_string_or_regex_op_name(name)) {
        std::string_view canon = strings::StringRewriter::canonical_op_name(name);

        // Helper to evaluate a RegLan term by substituting evaluated String subterms.
        std::function<Term*(Term*, uint32_t)> eval_reglan = [&](Term* r, uint32_t d) -> Term* {
            if (!r || d >= kMaxEvalDepth) return nullptr;
            if (!r->sort()->real_sort()->is_reglan_sort()) {
                return eval_child_to_term(r);
            }
            if (!r->is_application()) {
                ConcreteValue v = eval_rec(r, frame, d + 1);
                return v.is_term_fallback() ? v.as_term_fallback() : nullptr;
            }
            auto* ra = r->as_app();
            if (ra->function()->is_uninterpreted() ||
                !strings::StringState::is_string_or_regex_op_name(ra->function()->name())) {
                ConcreteValue v = eval_rec(r, frame, d + 1);
                return v.is_term_fallback() ? v.as_term_fallback() : nullptr;
            }
            std::vector<Term*> nps;
            nps.reserve(ra->num_params());
            bool changed = false;
            for (Term* p : ra->parameters()) {
                Term* np = eval_reglan(p, d + 1);
                if (!np) return nullptr;
                if (np != p) changed = true;
                nps.push_back(np);
            }
            return changed ? th_.term(ra->function(), nps) : r;
        };

        // Fast path for str.in_re when regex is ground: zero Term* allocation for string operand!
        if (canon == smtlib::STR_IN_RE && app->num_params() == 2) {
            ConcreteValue sv = eval_rec(app->param(0), frame, depth + 1);
            if (!sv.is_string()) return ConcreteValue::invalid();
            Term* rv = eval_reglan(app->param(1), depth + 1);
            if (!rv) return ConcreteValue::invalid();
            if (auto m = str_rewriter_.eval_in_re_ground(sv.as_string(), rv); m.has_value()) {
                return ConcreteValue::from_bool(*m);
            }
            return ConcreteValue::invalid();
        }

        if (app->sort()->real_sort()->is_reglan_sort()) {
            Term* rv = eval_reglan(app, depth);
            return rv ? ConcreteValue::from_term_fallback(rv) : ConcreteValue::invalid();
        }

        // str.replace_re / str.replace_re_all
        std::vector<Term*> eval_ps;
        eval_ps.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            Term* ep = eval_reglan(p, depth + 1);
            if (!ep) return ConcreteValue::invalid();
            eval_ps.push_back(ep);
        }
        Term* ground_app = th_.term(fn, eval_ps);
        if (Term* res = str_rewriter_.eval_ground(ground_app)) {
            return from_term_static(res);
        }
        return ConcreteValue::invalid();
    }

    return ConcreteValue::invalid();
}

// =========================================================================
// ExampleEvalCache (per-NtId path-compressed hash-trie)
// =========================================================================

ExampleEvalCache::NtTrie& ExampleEvalCache::get_or_create_trie(uint32_t nt_id) {
    return tries_[nt_id];
}

ExampleEvalCache::InsertResult ExampleEvalCache::insert(
    uint32_t nt_id, const EvalSignature& sig, Term* candidate) {
    if (!candidate) return {false, nullptr};

    // Never deduplicate or store candidates with partial/invalid outputs.
    for (const ConcreteValue& v : sig) {
        if (!v.is_valid()) return {true, candidate};
    }

    NtTrie& trie = get_or_create_trie(nt_id);
    uint32_t cur = 0;
    size_t depth = 0;
    const size_t total = sig.size();

    while (true) {
        // Case 1: empty node (fresh root) -> place leaf directly.
        if (trie.nodes[cur].term == nullptr && trie.nodes[cur].children.empty()) {
            trie.nodes[cur].term = candidate;
            trie.nodes[cur].cached_sig = sig;
            ++trie.num_entries;
            return {true, candidate};
        }

        // Case 2: leaf node holding an existing representative.
        if (trie.nodes[cur].term != nullptr) {
            Term* existing = trie.nodes[cur].term;
            if (depth >= total) {
                return {false, existing};
            }

            // If existing leaf has a shorter signature (e.g. mixed eager/lazy without extend),
            // we cannot reliably prove collision; keep candidate without corrupting trie.
            if (trie.nodes[cur].cached_sig.size() < total) {
                return {true, candidate};
            }

            // Scan for first differing sample point without allocating nodes on collision.
            size_t d = depth;
            while (d < total && trie.nodes[cur].cached_sig[d] == sig[d]) {
                ++d;
            }
            if (d == total) {
                return {false, existing};
            }

            // Diverged at `d`: expand chain from `depth` to `d` and split into two leaves.
            EvalSignature existing_sig = std::move(trie.nodes[cur].cached_sig);
            trie.nodes[cur].term = nullptr;
            trie.nodes[cur].cached_sig.clear();
            for (size_t k = depth; k < d; ++k) {
                uint32_t next_id = trie.alloc_leaf(nullptr, {});
                trie.nodes[cur].children.emplace(sig[k], next_id);
                cur = next_id;
            }
            ConcreteValue k_old = existing_sig[d];
            ConcreteValue k_new = sig[d];
            uint32_t old_child = trie.alloc_leaf(existing, std::move(existing_sig));
            uint32_t new_child = trie.alloc_leaf(candidate, sig);
            trie.nodes[cur].children.emplace(std::move(k_old), old_child);
            trie.nodes[cur].children.emplace(std::move(k_new), new_child);
            ++trie.num_entries;
            return {true, candidate};
        }

        // Case 3: internal branching node.
        if (depth >= total) {
            // Reached internal node with shorter signature than trie depth.
            return {true, candidate};
        }
        const ConcreteValue& key = sig[depth];
        auto it = trie.nodes[cur].children.find(key);
        if (it == trie.nodes[cur].children.end()) {
            uint32_t leaf = trie.alloc_leaf(candidate, sig);
            trie.nodes[cur].children.emplace(key, leaf);
            ++trie.num_entries;
            return {true, candidate};
        }
        cur = it->second;
        ++depth;
    }
}

Term* ExampleEvalCache::lookup(uint32_t nt_id, const EvalSignature& sig) const {
    for (const ConcreteValue& v : sig) {
        if (!v.is_valid()) return nullptr;
    }
    auto tit = tries_.find(nt_id);
    if (tit == tries_.end()) return nullptr;
    const NtTrie& trie = tit->second;
    if (trie.nodes.empty()) return nullptr;

    uint32_t cur = 0;
    size_t depth = 0;
    const size_t total = sig.size();

    while (true) {
        const TrieNode& node = trie.nodes[cur];
        if (node.term != nullptr) {
            if (node.cached_sig.size() != total) return nullptr;
            for (size_t i = depth; i < total; ++i) {
                if (node.cached_sig[i] != sig[i]) return nullptr;
            }
            return node.term;
        }
        if (node.children.empty() || depth >= total) return nullptr;
        auto it = node.children.find(sig[depth]);
        if (it == node.children.end()) return nullptr;
        cur = it->second;
        ++depth;
    }
}

ExampleEvalCache::InsertResult ExampleEvalCache::insert_lazy(
    uint32_t nt_id, Term* candidate, SygusEvaluator& evaluator, const SampleTable& samples) {
    return insert_lazy(nt_id, candidate, evaluator, samples, samples.params());
}

ExampleEvalCache::InsertResult ExampleEvalCache::insert_lazy(
    uint32_t nt_id, Term* candidate, SygusEvaluator& evaluator,
    const SampleTable& samples, std::span<TermVariable* const> formal_params) {
    if (!candidate) return {false, nullptr};

    NtTrie& trie = get_or_create_trie(nt_id);
    uint32_t cur = 0;
    size_t depth = 0;
    const size_t total = samples.size();
    EvalSignature cand_prefix;

    auto eval_cand_at = [&](size_t idx) -> ConcreteValue {
        while (cand_prefix.size() <= idx) {
            size_t p = cand_prefix.size();
            ConcreteValue v = evaluator.eval_point(candidate, samples.point(p), formal_params);
            if (!v.is_valid()) return ConcreteValue::invalid();
            cand_prefix.push_back(std::move(v));
        }
        return cand_prefix[idx];
    };

    auto eval_existing_at = [&](Term* existing, EvalSignature& esig, size_t idx) -> ConcreteValue {
        while (esig.size() <= idx) {
            size_t p = esig.size();
            ConcreteValue v = evaluator.eval_point(existing, samples.point(p), formal_params);
            if (!v.is_valid()) return ConcreteValue::invalid();
            esig.push_back(std::move(v));
        }
        return esig[idx];
    };

    while (true) {
        // Empty node (fresh root) -> insert immediately with 0 evaluations!
        if (trie.nodes[cur].term == nullptr && trie.nodes[cur].children.empty()) {
            trie.nodes[cur].term = candidate;
            trie.nodes[cur].cached_sig = std::move(cand_prefix);
            ++trie.num_entries;
            return {true, candidate};
        }

        // Leaf node holding an existing representative.
        if (trie.nodes[cur].term != nullptr) {
            Term* existing = trie.nodes[cur].term;
            EvalSignature existing_sig = std::move(trie.nodes[cur].cached_sig);

            size_t d = depth;
            while (d < total) {
                ConcreteValue v_new = eval_cand_at(d);
                if (!v_new.is_valid()) {
                    // Restore existing leaf; keep partial candidate without inserting.
                    trie.nodes[cur].term = existing;
                    trie.nodes[cur].cached_sig = std::move(existing_sig);
                    return {true, candidate};
                }
                ConcreteValue v_old = eval_existing_at(existing, existing_sig, d);
                if (!v_old.is_valid()) {
                    // Existing term turned out to be partial at this point:
                    // evict it from the dedup slot and let the valid candidate own this leaf.
                    trie.nodes[cur].term = candidate;
                    trie.nodes[cur].cached_sig = std::move(cand_prefix);
                    return {true, candidate};
                }
                if (v_old != v_new) {
                    trie.nodes[cur].term = nullptr;
                    trie.nodes[cur].cached_sig.clear();
                    for (size_t k = depth; k < d; ++k) {
                        uint32_t next_id = trie.alloc_leaf(nullptr, {});
                        trie.nodes[cur].children.emplace(cand_prefix[k], next_id);
                        cur = next_id;
                    }
                    uint32_t old_child = trie.alloc_leaf(existing, std::move(existing_sig));
                    uint32_t new_child = trie.alloc_leaf(candidate, std::move(cand_prefix));
                    trie.nodes[cur].children.emplace(std::move(v_old), old_child);
                    trie.nodes[cur].children.emplace(std::move(v_new), new_child);
                    ++trie.num_entries;
                    return {true, candidate};
                }
                ++d;
            }

            // Agreed on all `total` sample points -> observationally equivalent (no node split).
            trie.nodes[cur].term = existing;
            trie.nodes[cur].cached_sig = std::move(existing_sig);
            return {false, existing};
        }

        // Internal branching node.
        if (depth >= total) {
            return {true, candidate};
        }
        ConcreteValue v_new = eval_cand_at(depth);
        if (!v_new.is_valid()) {
            return {true, candidate};
        }
        auto it = trie.nodes[cur].children.find(v_new);
        if (it == trie.nodes[cur].children.end()) {
            uint32_t leaf = trie.alloc_leaf(candidate, std::move(cand_prefix));
            trie.nodes[cur].children.emplace(std::move(v_new), leaf);
            ++trie.num_entries;
            return {true, candidate};
        }
        cur = it->second;
        ++depth;
    }
}

void ExampleEvalCache::on_point_appended(SygusEvaluator& evaluator, const SampleTable& samples) {
    on_point_appended(evaluator, samples, samples.params());
}

void ExampleEvalCache::on_point_appended(SygusEvaluator& evaluator, const SampleTable& samples,
                                         std::span<TermVariable* const> formal_params) {
    const size_t total = samples.size();
    for (auto& [_, trie] : tries_) {
        for (TrieNode& node : trie.nodes) {
            if (node.term == nullptr) continue;
            bool ok = true;
            while (node.cached_sig.size() < total) {
                size_t p = node.cached_sig.size();
                ConcreteValue v = evaluator.eval_point(node.term, samples.point(p), formal_params);
                if (!v.is_valid()) {
                    ok = false;
                    break;
                }
                node.cached_sig.push_back(std::move(v));
            }
            if (!ok) {
                // Evict partial leaf so it cannot prune valid terms.
                node.term = nullptr;
                node.cached_sig.clear();
                if (trie.num_entries > 0) --trie.num_entries;
            }
        }
    }
}

size_t ExampleEvalCache::size(uint32_t nt_id) const noexcept {
    auto it = tries_.find(nt_id);
    return (it != tries_.end()) ? it->second.num_entries : 0;
}

size_t ExampleEvalCache::total_size() const noexcept {
    size_t sum = 0;
    for (const auto& [_, trie] : tries_) sum += trie.num_entries;
    return sum;
}

} // namespace helix::sygus
