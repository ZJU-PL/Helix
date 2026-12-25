#include "theory/fp/symfpu_wrapper.hpp"

#include "logic/smtlib_constants.hpp"

#include <cassert>
#include <sstream>

namespace helix::fp {

// ============================================================================
// Thread-local Theory scope
// ============================================================================

namespace {

thread_local Theory* tls_symfpu_theory = nullptr;

inline bool is_bv_const(const Term* t, BigInt& val, uint32_t& width) noexcept {
    if (t && t->kind() == TermKind::Constant) {
        auto* ct = static_cast<const ConstantTerm*>(t);
        if (ct->is_bitvec()) {
            val = ct->as_bigint();
            width = ct->sort()->bitvec_width();
            return true;
        }
    }
    return false;
}

inline bool is_bv1_const(const Term* t, bool& out) noexcept {
    if (t && t->kind() == TermKind::Constant) {
        auto* ct = static_cast<const ConstantTerm*>(t);
        if (ct->is_bitvec() && ct->sort()->bitvec_width() == 1) {
            out = !ct->as_bigint().is_zero();
            return true;
        }
    }
    return false;
}

inline Term* mk_bv1_const(Theory& th, bool v) {
    return th.bitvec_const(v ? BigInt::one() : BigInt::zero(), 1);
}

inline Term* mk_bv_const_u64(Theory& th, uint64_t w, uint64_t val, bool is_signed) {
    BigInt v = is_signed ? BigInt(static_cast<int64_t>(val)) : BigInt(val);
    return th.bitvec_const(v, static_cast<uint32_t>(w));
}

inline Term* mk_bool_to_bv1(Theory& th, Term* b) {
    if (b == th.true_term()) return mk_bv1_const(th, true);
    if (b == th.false_term()) return mk_bv1_const(th, false);
    return th.mk_ite(b, mk_bv1_const(th, true), mk_bv1_const(th, false));
}

inline Term* mk_bv1_to_bool(Theory& th, Term* bv1) {
    bool c = false;
    if (is_bv1_const(bv1, c)) {
        return c ? th.true_term() : th.false_term();
    }
    return th.mk_eq(bv1, mk_bv1_const(th, true));
}

inline Term* mk_bv_unop(Theory& th, std::string_view op, Term* a) {
    Term* args[1] = {a};
    return th.term(op, args);
}

inline Term* mk_bv_binop(Theory& th, std::string_view op, Term* a, Term* b) {
    Term* args[2] = {a, b};
    return th.term(op, args);
}

} // namespace

SymFpuTheoryScope::SymFpuTheoryScope(Theory& theory) noexcept
    : prev_(tls_symfpu_theory) {
    tls_symfpu_theory = &theory;
}

SymFpuTheoryScope::~SymFpuTheoryScope() noexcept {
    tls_symfpu_theory = prev_;
}

Theory& SymFpuTheoryScope::get() noexcept {
    assert(tls_symfpu_theory != nullptr);
    return *tls_symfpu_theory;
}

// ============================================================================
// Concrete SymFpuBv<is_signed>
// ============================================================================

template <bool is_signed>
BigInt SymFpuBv<is_signed>::mask_to_width(const BigInt& v, uint64_t bw) {
    assert(bw > 0);
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(bw));
    return r;
}

template <bool is_signed>
BigInt SymFpuBv<is_signed>::to_signed_bigint() const {
    if (val_.test_bit(width_ - 1)) {
        return val_ - BigInt::pow2(width_);
    }
    return val_;
}

template <bool is_signed>
SymFpuBv<is_signed>::SymFpuBv(uint64_t bw, uint64_t val)
    : width_(bw),
      val_(mask_to_width(is_signed ? BigInt(static_cast<int64_t>(val)) : BigInt(val), bw)) {}

template <bool is_signed>
SymFpuBv<is_signed>::SymFpuBv(uint64_t bw, const BigInt& val)
    : width_(bw), val_(mask_to_width(val, bw)) {}

template <bool is_signed>
SymFpuBv<is_signed>::SymFpuBv(bool val)
    : width_(1), val_(val ? BigInt::one() : BigInt::zero()) {}

template <bool is_signed>
std::string SymFpuBv<is_signed>::str() const {
    std::string bits(static_cast<size_t>(width_), '0');
    for (uint64_t i = 0; i < width_; ++i) {
        if (val_.test_bit(width_ - 1 - i)) {
            bits[static_cast<size_t>(i)] = '1';
        }
    }
    return bits;
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::one(const uint64_t& bw) {
    return SymFpuBv<is_signed>(bw, BigInt::one());
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::zero(const uint64_t& bw) {
    return SymFpuBv<is_signed>(bw, BigInt::zero());
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::allOnes(const uint64_t& bw) {
    return SymFpuBv<is_signed>(bw, BigInt::pow2(bw) - BigInt::one());
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::maxValue(const uint64_t& bw) {
    assert(bw > 0);
    if constexpr (is_signed) {
        return SymFpuBv<is_signed>(bw, BigInt::pow2(bw - 1) - BigInt::one());
    } else {
        return allOnes(bw);
    }
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::minValue(const uint64_t& bw) {
    assert(bw > 0);
    if constexpr (is_signed) {
        return SymFpuBv<is_signed>(bw, BigInt::pow2(bw - 1));
    } else {
        return zero(bw);
    }
}

template <bool is_signed>
bool SymFpuBv<is_signed>::isAllOnes() const {
    return mpz_scan0(val_.raw(), 0) == static_cast<mp_bitcnt_t>(width_);
}

template <bool is_signed>
bool SymFpuBv<is_signed>::isAllZeros() const {
    return val_.is_zero();
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator<<(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if (!op.val_.fits_u64() || op.val_.to_u64() >= width_) {
        return zero(width_);
    }
    return SymFpuBv<is_signed>(width_, val_ << op.val_.to_u64());
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator>>(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if constexpr (is_signed) {
        return signExtendRightShift(op);
    } else {
        if (!op.val_.fits_u64() || op.val_.to_u64() >= width_) {
            return zero(width_);
        }
        return SymFpuBv<is_signed>(width_, val_ >> op.val_.to_u64());
    }
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator|(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    return SymFpuBv<is_signed>(width_, val_ | op.val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator&(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    return SymFpuBv<is_signed>(width_, val_ & op.val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator+(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    return SymFpuBv<is_signed>(width_, val_ + op.val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator-(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    return SymFpuBv<is_signed>(width_, val_ - op.val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator*(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    return SymFpuBv<is_signed>(width_, val_ * op.val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator/(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if (op.isAllZeros()) {
        if constexpr (is_signed) {
            return val_.test_bit(width_ - 1) ? one(width_) : allOnes(width_);
        } else {
            return allOnes(width_);
        }
    }
    if constexpr (is_signed) {
        return SymFpuBv<is_signed>(width_, to_signed_bigint() / op.to_signed_bigint());
    } else {
        return SymFpuBv<is_signed>(width_, val_ / op.val_);
    }
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator%(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if (op.isAllZeros()) {
        return *this;
    }
    if constexpr (is_signed) {
        return SymFpuBv<is_signed>(width_, to_signed_bigint() % op.to_signed_bigint());
    } else {
        return SymFpuBv<is_signed>(width_, val_ % op.val_);
    }
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator-() const {
    return SymFpuBv<is_signed>(width_, -val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::operator~() const {
    BigInt r;
    mpz_com(r.raw(), val_.raw());
    return SymFpuBv<is_signed>(width_, r);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::increment() const {
    return SymFpuBv<is_signed>(width_, val_ + BigInt::one());
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::decrement() const {
    return SymFpuBv<is_signed>(width_, val_ - BigInt::one());
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::signExtendRightShift(
    const SymFpuBv<is_signed>& op) const {
    assert(op.width_ <= width_);
    BigInt shift_amt = (op.width_ < width_) ? op.extend(width_ - op.width_).val_ : op.val_;
    if (!shift_amt.fits_u64() || shift_amt.to_u64() >= width_) {
        return val_.test_bit(width_ - 1) ? allOnes(width_) : zero(width_);
    }
    return SymFpuBv<is_signed>(width_, to_signed_bigint() >> shift_amt.to_u64());
}

template <bool is_signed>
bool SymFpuBv<is_signed>::operator==(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    return val_ == op.val_;
}

template <bool is_signed>
bool SymFpuBv<is_signed>::operator<=(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if constexpr (is_signed) {
        return to_signed_bigint() <= op.to_signed_bigint();
    } else {
        return val_ <= op.val_;
    }
}

template <bool is_signed>
bool SymFpuBv<is_signed>::operator>=(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if constexpr (is_signed) {
        return to_signed_bigint() >= op.to_signed_bigint();
    } else {
        return val_ >= op.val_;
    }
}

template <bool is_signed>
bool SymFpuBv<is_signed>::operator<(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if constexpr (is_signed) {
        return to_signed_bigint() < op.to_signed_bigint();
    } else {
        return val_ < op.val_;
    }
}

template <bool is_signed>
bool SymFpuBv<is_signed>::operator>(const SymFpuBv<is_signed>& op) const {
    assert(width_ == op.width_);
    if constexpr (is_signed) {
        return to_signed_bigint() > op.to_signed_bigint();
    } else {
        return val_ > op.val_;
    }
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::extend(uint64_t extension) const {
    if (extension == 0) return *this;
    if constexpr (is_signed) {
        return SymFpuBv<is_signed>(width_ + extension, to_signed_bigint());
    } else {
        return SymFpuBv<is_signed>(width_ + extension, val_);
    }
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::contract(uint64_t reduction) const {
    assert(reduction < width_);
    if (reduction == 0) return *this;
    return SymFpuBv<is_signed>(width_ - reduction, val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::resize(uint64_t newSize) const {
    if (newSize > width_) return extend(newSize - width_);
    if (newSize < width_) return contract(width_ - newSize);
    return *this;
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::matchWidth(const SymFpuBv<is_signed>& op) const {
    assert(width_ <= op.width_);
    return extend(op.width_ - width_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::append(const SymFpuBv<is_signed>& op) const {
    return SymFpuBv<is_signed>(width_ + op.width_, (val_ << op.width_) | op.val_);
}

template <bool is_signed>
SymFpuBv<is_signed> SymFpuBv<is_signed>::extract(uint64_t upper, uint64_t lower) const {
    assert(upper >= lower && upper < width_);
    uint64_t new_w = upper - lower + 1;
    if (lower == 0 && new_w == width_) return *this;
    return SymFpuBv<is_signed>(new_w, val_ >> lower);
}

template class SymFpuBv<true>;
template class SymFpuBv<false>;

std::ostream& operator<<(std::ostream& out, const SymFpuBv<true>& bv) {
    return out << bv.str();
}

std::ostream& operator<<(std::ostream& out, const SymFpuBv<false>& bv) {
    return out << bv.str();
}

void SymFpuConcreteTraits::precondition(const bool& p) {
    assert(p);
    (void)p;
}

void SymFpuConcreteTraits::postcondition(const bool& p) {
    assert(p);
    (void)p;
}

void SymFpuConcreteTraits::invariant(const bool& p) {
    assert(p);
    (void)p;
}

// ============================================================================
// Symbolic SymFpuSymProp
// ============================================================================

SymFpuSymProp::SymFpuSymProp(Term* node) {
    assert(node != nullptr);
    if (node->sort()->is_bool_sort()) {
        term_ = mk_bool_to_bv1(SymFpuTheoryScope::get(), node);
    } else {
        assert(node->sort()->is_bitvec_sort() && node->sort()->bitvec_width() == 1);
        term_ = node;
    }
}

SymFpuSymProp::SymFpuSymProp(bool v)
    : term_(mk_bv1_const(SymFpuTheoryScope::get(), v)) {}

Term* SymFpuSymProp::to_bool_term() const {
    return mk_bv1_to_bool(SymFpuTheoryScope::get(), term_);
}

SymFpuSymProp SymFpuSymProp::operator!() const {
    bool c = false;
    if (is_bv1_const(term_, c)) {
        return SymFpuSymProp(!c);
    }
    return SymFpuSymProp(mk_bv_unop(SymFpuTheoryScope::get(), smtlib::BVNOT, term_));
}

SymFpuSymProp SymFpuSymProp::operator&&(const SymFpuSymProp& op) const {
    bool c1 = false, c2 = false;
    if (is_bv1_const(term_, c1)) return c1 ? op : SymFpuSymProp(false);
    if (is_bv1_const(op.term_, c2)) return c2 ? *this : SymFpuSymProp(false);
    if (term_ == op.term_) return *this;
    return SymFpuSymProp(mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVAND, term_, op.term_));
}

SymFpuSymProp SymFpuSymProp::operator||(const SymFpuSymProp& op) const {
    bool c1 = false, c2 = false;
    if (is_bv1_const(term_, c1)) return c1 ? SymFpuSymProp(true) : op;
    if (is_bv1_const(op.term_, c2)) return c2 ? SymFpuSymProp(true) : *this;
    if (term_ == op.term_) return *this;
    return SymFpuSymProp(mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVOR, term_, op.term_));
}

SymFpuSymProp SymFpuSymProp::operator==(const SymFpuSymProp& op) const {
    if (term_ == op.term_) return SymFpuSymProp(true);
    bool c1 = false, c2 = false;
    if (is_bv1_const(term_, c1)) {
        if (is_bv1_const(op.term_, c2)) return SymFpuSymProp(c1 == c2);
        return c1 ? op : !op;
    }
    if (is_bv1_const(op.term_, c2)) {
        return c2 ? *this : !(*this);
    }
    return SymFpuSymProp(mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVCOMP, term_, op.term_));
}

SymFpuSymProp SymFpuSymProp::operator^(const SymFpuSymProp& op) const {
    if (term_ == op.term_) return SymFpuSymProp(false);
    bool c1 = false, c2 = false;
    if (is_bv1_const(term_, c1)) {
        if (is_bv1_const(op.term_, c2)) return SymFpuSymProp(c1 != c2);
        return c1 ? !op : op;
    }
    if (is_bv1_const(op.term_, c2)) {
        return c2 ? !(*this) : *this;
    }
    return SymFpuSymProp(mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVXOR, term_, op.term_));
}

// ============================================================================
// Symbolic SymFpuSymBV<is_signed>
// ============================================================================

template <bool is_signed>
SymFpuSymBV<is_signed>::SymFpuSymBV(Term* node) : term_(node) {
    assert(node != nullptr && node->sort()->is_bitvec_sort());
}

template <bool is_signed>
SymFpuSymBV<is_signed>::SymFpuSymBV(uint64_t w, uint64_t val)
    : term_(mk_bv_const_u64(SymFpuTheoryScope::get(), w, val, is_signed)) {}

template <bool is_signed>
SymFpuSymBV<is_signed>::SymFpuSymBV(const SymFpuBv<is_signed>& bv)
    : term_(SymFpuTheoryScope::get().bitvec_const(bv.value(), static_cast<uint32_t>(bv.getWidth()))) {}

template <bool is_signed>
SymFpuSymBV<is_signed>::SymFpuSymBV(bool v)
    : term_(mk_bv1_const(SymFpuTheoryScope::get(), v)) {}

template <bool is_signed>
uint64_t SymFpuSymBV<is_signed>::getWidth() const noexcept {
    return term_->sort()->bitvec_width();
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::one(const uint64_t& w) {
    return SymFpuSymBV<is_signed>(
        SymFpuTheoryScope::get().bitvec_const(BigInt::one(), static_cast<uint32_t>(w)));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::zero(const uint64_t& w) {
    return SymFpuSymBV<is_signed>(
        SymFpuTheoryScope::get().bitvec_const(BigInt::zero(), static_cast<uint32_t>(w)));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::allOnes(const uint64_t& w) {
    return SymFpuSymBV<is_signed>(
        SymFpuTheoryScope::get().bitvec_const(BigInt::pow2(w) - BigInt::one(),
                                              static_cast<uint32_t>(w)));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::maxValue(const uint64_t& w) {
    assert(w > 0);
    if constexpr (is_signed) {
        return SymFpuSymBV<is_signed>(
            SymFpuTheoryScope::get().bitvec_const(BigInt::pow2(w - 1) - BigInt::one(),
                                                  static_cast<uint32_t>(w)));
    } else {
        return allOnes(w);
    }
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::minValue(const uint64_t& w) {
    assert(w > 0);
    if constexpr (is_signed) {
        return SymFpuSymBV<is_signed>(
            SymFpuTheoryScope::get().bitvec_const(BigInt::pow2(w - 1),
                                                  static_cast<uint32_t>(w)));
    } else {
        return zero(w);
    }
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::isAllOnes() const {
    return *this == allOnes(getWidth());
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::isAllZeros() const {
    return *this == zero(getWidth());
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator<<(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVSHL, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator>>(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(mk_bv_binop(
        SymFpuTheoryScope::get(), is_signed ? smtlib::BVASHR : smtlib::BVLSHR, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator|(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVOR, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator&(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVAND, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator+(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVADD, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator-(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVSUB, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator*(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVMUL, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator/(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(mk_bv_binop(
        SymFpuTheoryScope::get(), is_signed ? smtlib::BVSDIV : smtlib::BVUDIV, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator%(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymBV<is_signed>(mk_bv_binop(
        SymFpuTheoryScope::get(), is_signed ? smtlib::BVSREM : smtlib::BVUREM, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator-() const {
    return SymFpuSymBV<is_signed>(
        mk_bv_unop(SymFpuTheoryScope::get(), smtlib::BVNEG, term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::operator~() const {
    return SymFpuSymBV<is_signed>(
        mk_bv_unop(SymFpuTheoryScope::get(), smtlib::BVNOT, term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::increment() const {
    return *this + one(getWidth());
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::decrement() const {
    return *this - one(getWidth());
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::signExtendRightShift(
    const SymFpuSymBV<is_signed>& op) const {
    uint64_t bw = getWidth();
    uint64_t bwop = op.getWidth();
    assert(bwop <= bw);
    Term* rhs = (bwop < bw) ? op.extend(bw - bwop).term_ : op.term_;
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVASHR, term_, rhs));
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator!() const {
    return !SymFpuSymProp(term_);
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator&&(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymProp(term_) && SymFpuSymProp(op.term_);
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator||(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymProp(term_) || SymFpuSymProp(op.term_);
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator^(const SymFpuSymBV<is_signed>& op) const {
    return SymFpuSymProp(term_) ^ SymFpuSymProp(op.term_);
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator==(const SymFpuSymBV<is_signed>& op) const {
    if (term_ == op.term_) return SymFpuSymProp(true);
    BigInt v1, v2;
    uint32_t w1 = 0, w2 = 0;
    if (is_bv_const(term_, v1, w1) && is_bv_const(op.term_, v2, w2)) {
        return SymFpuSymProp(v1 == v2);
    }
    return SymFpuSymProp(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVCOMP, term_, op.term_));
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator<=(const SymFpuSymBV<is_signed>& op) const {
    if (term_ == op.term_) return SymFpuSymProp(true);
    Theory& th = SymFpuTheoryScope::get();
    Term* cmp = mk_bv_binop(th, is_signed ? smtlib::BVSLE : smtlib::BVULE, term_, op.term_);
    return SymFpuSymProp(mk_bool_to_bv1(th, cmp));
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator>=(const SymFpuSymBV<is_signed>& op) const {
    if (term_ == op.term_) return SymFpuSymProp(true);
    Theory& th = SymFpuTheoryScope::get();
    Term* cmp = mk_bv_binop(th, is_signed ? smtlib::BVSGE : smtlib::BVUGE, term_, op.term_);
    return SymFpuSymProp(mk_bool_to_bv1(th, cmp));
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator<(const SymFpuSymBV<is_signed>& op) const {
    if (term_ == op.term_) return SymFpuSymProp(false);
    Theory& th = SymFpuTheoryScope::get();
    Term* cmp = mk_bv_binop(th, is_signed ? smtlib::BVSLT : smtlib::BVULT, term_, op.term_);
    return SymFpuSymProp(mk_bool_to_bv1(th, cmp));
}

template <bool is_signed>
SymFpuSymProp SymFpuSymBV<is_signed>::operator>(const SymFpuSymBV<is_signed>& op) const {
    if (term_ == op.term_) return SymFpuSymProp(false);
    Theory& th = SymFpuTheoryScope::get();
    Term* cmp = mk_bv_binop(th, is_signed ? smtlib::BVSGT : smtlib::BVUGT, term_, op.term_);
    return SymFpuSymProp(mk_bool_to_bv1(th, cmp));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::extend(uint64_t extension) const {
    if (extension == 0) return *this;
    BigInt cval;
    uint32_t cw = 0;
    if (is_bv_const(term_, cval, cw)) {
        SymFpuBv<is_signed> cbv(cw, cval);
        return SymFpuSymBV<is_signed>(cbv.extend(extension));
    }
    std::string ext_s = std::to_string(extension);
    std::string_view idx[1] = {ext_s};
    Term* args[1] = {term_};
    return SymFpuSymBV<is_signed>(SymFpuTheoryScope::get().term(
        is_signed ? smtlib::SIGN_EXTEND : smtlib::ZERO_EXTEND, idx, nullptr, args));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::contract(uint64_t reduction) const {
    uint64_t bw = getWidth();
    assert(reduction < bw);
    if (reduction == 0) return *this;
    return extract(bw - 1 - reduction, 0);
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::resize(uint64_t newSize) const {
    uint64_t bw = getWidth();
    if (newSize > bw) return extend(newSize - bw);
    if (newSize < bw) return contract(bw - newSize);
    return *this;
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::matchWidth(const SymFpuSymBV<is_signed>& op) const {
    uint64_t bw = getWidth();
    assert(bw <= op.getWidth());
    return extend(op.getWidth() - bw);
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::append(const SymFpuSymBV<is_signed>& op) const {
    BigInt v1, v2;
    uint32_t w1 = 0, w2 = 0;
    if (is_bv_const(term_, v1, w1) && is_bv_const(op.term_, v2, w2)) {
        return SymFpuSymBV<is_signed>(
            SymFpuTheoryScope::get().bitvec_const((v1 << w2) | v2, w1 + w2));
    }
    return SymFpuSymBV<is_signed>(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::CONCAT, term_, op.term_));
}

template <bool is_signed>
SymFpuSymBV<is_signed> SymFpuSymBV<is_signed>::extract(uint64_t upper, uint64_t lower) const {
    uint64_t bw = getWidth();
    assert(upper >= lower && upper < bw);
    if (lower == 0 && upper == bw - 1) return *this;
    BigInt cval;
    uint32_t cw = 0;
    if (is_bv_const(term_, cval, cw)) {
        SymFpuBv<is_signed> cbv(cw, cval);
        return SymFpuSymBV<is_signed>(cbv.extract(upper, lower));
    }
    std::string hi_s = std::to_string(upper);
    std::string lo_s = std::to_string(lower);
    std::string_view idx[2] = {hi_s, lo_s};
    Term* args[1] = {term_};
    return SymFpuSymBV<is_signed>(
        SymFpuTheoryScope::get().term(smtlib::EXTRACT, idx, nullptr, args));
}

template class SymFpuSymBV<true>;
template class SymFpuSymBV<false>;

// ============================================================================
// Symbolic SymFpuSymRM
// ============================================================================

SymFpuSymRM::SymFpuSymRM(Term* bv3_term) : term_(bv3_term) {
    assert(bv3_term != nullptr && bv3_term->sort()->is_bitvec_sort()
           && bv3_term->sort()->bitvec_width() == RM_BV_SIZE);
}

SymFpuSymRM::SymFpuSymRM(RoundingMode rm)
    : term_(SymFpuTheoryScope::get().bitvec_const(
          BigInt(static_cast<uint64_t>(rm)), RM_BV_SIZE)) {
    assert(rm != RoundingMode::NUM_RM);
}

SymFpuSymProp SymFpuSymRM::valid() const {
    static_assert((1u << RM_BV_SIZE) >= SYMFPU_NUMBER_OF_ROUNDING_MODES);
    Theory& th = SymFpuTheoryScope::get();
    Term* bound = th.bitvec_const(BigInt(static_cast<uint64_t>(RoundingMode::NUM_RM)), RM_BV_SIZE);
    return SymFpuSymProp(mk_bool_to_bv1(th, mk_bv_binop(th, smtlib::BVULT, term_, bound)));
}

SymFpuSymProp SymFpuSymRM::operator==(const SymFpuSymRM& other) const {
    if (term_ == other.term_) return SymFpuSymProp(true);
    BigInt v1, v2;
    uint32_t w1 = 0, w2 = 0;
    if (is_bv_const(term_, v1, w1) && is_bv_const(other.term_, v2, w2)) {
        return SymFpuSymProp(v1 == v2);
    }
    return SymFpuSymProp(
        mk_bv_binop(SymFpuTheoryScope::get(), smtlib::BVCOMP, term_, other.term_));
}

void SymFpuSymTraits::precondition(bool b) {
    assert(b);
    (void)b;
}

void SymFpuSymTraits::postcondition(bool b) {
    assert(b);
    (void)b;
}

void SymFpuSymTraits::invariant(bool b) {
    assert(b);
    (void)b;
}

Term* symfpu_mk_ite_term(const SymFpuSymProp& cond, Term* t, Term* e) {
    assert(t != nullptr && e != nullptr);
    if (t == e) return t;
    bool c = false;
    if (is_bv1_const(cond.term(), c)) {
        return c ? t : e;
    }
    Theory& th = SymFpuTheoryScope::get();
    return th.mk_ite(cond.to_bool_term(), t, e);
}

} // namespace helix::fp
