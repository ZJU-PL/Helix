#pragma once

#include "logic/bigint.hpp"
#include "logic/sort.hpp"
#include "logic/term.hpp"
#include "logic/theory.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <symfpu/core/ite.h>
#include <symfpu/utils/numberOfRoundingModes.h>

#include <cstdint>
#include <ostream>
#include <string>

namespace helix::fp {

// ============================================================================
// Floating-point format descriptor required by SymFPU
// ============================================================================

class SymFpuTypeInfo {
public:
    SymFpuTypeInfo(uint64_t eb, uint64_t sb) noexcept : eb_(eb), sb_(sb) {}
    explicit SymFpuTypeInfo(const Sort* sort) noexcept
        : eb_(sort->fp_exp_width()), sb_(sort->fp_sig_width()) {}

    uint64_t exponentWidth() const noexcept { return eb_; }
    uint64_t significandWidth() const noexcept { return sb_; }
    uint64_t packedWidth() const noexcept { return eb_ + sb_; }
    uint64_t packedExponentWidth() const noexcept { return eb_; }
    uint64_t packedSignificandWidth() const noexcept { return sb_ - 1; }

    bool operator==(const SymFpuTypeInfo& o) const noexcept {
        return eb_ == o.eb_ && sb_ == o.sb_;
    }
    bool operator!=(const SymFpuTypeInfo& o) const noexcept { return !(*this == o); }

private:
    uint64_t eb_;
    uint64_t sb_;
};

// ============================================================================
// Thread-local Theory scope for symbolic SymFPU term construction
// ============================================================================

class SymFpuTheoryScope {
public:
    explicit SymFpuTheoryScope(Theory& theory) noexcept;
    ~SymFpuTheoryScope() noexcept;

    SymFpuTheoryScope(const SymFpuTheoryScope&) = delete;
    SymFpuTheoryScope& operator=(const SymFpuTheoryScope&) = delete;

    static Theory& get() noexcept;

private:
    Theory* prev_;
};

// ============================================================================
// Concrete SymFPU backend (arbitrary-precision BigInt)
// ============================================================================

template <bool is_signed>
class SymFpuBv {
    friend class SymFpuBv<!is_signed>;
    friend struct ::symfpu::ite<bool, SymFpuBv<is_signed>>;

public:
    SymFpuBv(uint64_t bw, uint64_t val);
    SymFpuBv(uint64_t bw, const BigInt& val);
    explicit SymFpuBv(bool val);
    SymFpuBv(const SymFpuBv<is_signed>& other) = default;
    SymFpuBv(const SymFpuBv<!is_signed>& other)
        : width_(other.width_), val_(other.val_) {}
    SymFpuBv(SymFpuBv<is_signed>&& other) noexcept = default;
    ~SymFpuBv() = default;

    SymFpuBv& operator=(const SymFpuBv& other) = default;
    SymFpuBv& operator=(SymFpuBv&& other) noexcept = default;

    uint64_t getWidth() const noexcept { return width_; }
    const BigInt& value() const noexcept { return val_; }
    std::string str() const;

    static SymFpuBv<is_signed> one(const uint64_t& bw);
    static SymFpuBv<is_signed> zero(const uint64_t& bw);
    static SymFpuBv<is_signed> allOnes(const uint64_t& bw);
    static SymFpuBv<is_signed> maxValue(const uint64_t& bw);
    static SymFpuBv<is_signed> minValue(const uint64_t& bw);

    bool isAllOnes() const;
    bool isAllZeros() const;

    SymFpuBv<is_signed> operator<<(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator>>(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator|(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator&(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator+(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator-(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator*(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator/(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator%(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> operator-() const;
    SymFpuBv<is_signed> operator~() const;

    SymFpuBv<is_signed> increment() const;
    SymFpuBv<is_signed> decrement() const;
    SymFpuBv<is_signed> signExtendRightShift(const SymFpuBv<is_signed>& op) const;

    // Modular operations (identical: no overflow traps)
    SymFpuBv<is_signed> modularLeftShift(const SymFpuBv<is_signed>& op) const { return *this << op; }
    SymFpuBv<is_signed> modularRightShift(const SymFpuBv<is_signed>& op) const { return *this >> op; }
    SymFpuBv<is_signed> modularIncrement() const { return increment(); }
    SymFpuBv<is_signed> modularDecrement() const { return decrement(); }
    SymFpuBv<is_signed> modularAdd(const SymFpuBv<is_signed>& op) const { return *this + op; }
    SymFpuBv<is_signed> modularSubtract(const SymFpuBv<is_signed>& op) const { return *this - op; }
    SymFpuBv<is_signed> modularNegate() const { return -(*this); }

    bool operator==(const SymFpuBv<is_signed>& op) const;
    bool operator<=(const SymFpuBv<is_signed>& op) const;
    bool operator>=(const SymFpuBv<is_signed>& op) const;
    bool operator<(const SymFpuBv<is_signed>& op) const;
    bool operator>(const SymFpuBv<is_signed>& op) const;

    SymFpuBv<true> toSigned() const { return SymFpuBv<true>(*this); }
    SymFpuBv<false> toUnsigned() const { return SymFpuBv<false>(*this); }

    SymFpuBv<is_signed> extend(uint64_t extension) const;
    SymFpuBv<is_signed> contract(uint64_t reduction) const;
    SymFpuBv<is_signed> resize(uint64_t newSize) const;
    SymFpuBv<is_signed> matchWidth(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> append(const SymFpuBv<is_signed>& op) const;
    SymFpuBv<is_signed> extract(uint64_t upper, uint64_t lower) const;

private:
    static BigInt mask_to_width(const BigInt& v, uint64_t bw);
    BigInt to_signed_bigint() const;

    uint64_t width_;
    BigInt val_; // always in [0, 2^width_ - 1]
};

std::ostream& operator<<(std::ostream& out, const SymFpuBv<true>& bv);
std::ostream& operator<<(std::ostream& out, const SymFpuBv<false>& bv);

class SymFpuConcreteTraits {
public:
    using bwt = uint64_t;
    using rm = RoundingMode;
    using fpt = SymFpuTypeInfo;
    using prop = bool;
    using sbv = SymFpuBv<true>;
    using ubv = SymFpuBv<false>;

    static RoundingMode RNE() noexcept { return RoundingMode::RNE; }
    static RoundingMode RNA() noexcept { return RoundingMode::RNA; }
    static RoundingMode RTP() noexcept { return RoundingMode::RTP; }
    static RoundingMode RTN() noexcept { return RoundingMode::RTN; }
    static RoundingMode RTZ() noexcept { return RoundingMode::RTZ; }

    static void precondition(const bool& p);
    static void postcondition(const bool& p);
    static void invariant(const bool& p);
};

// ============================================================================
// Symbolic SymFPU backend (Helix Theory BV terms)
// ============================================================================

class SymFpuSymRM;
template <bool is_signed>
class SymFpuSymBV;

class SymFpuSymProp {
    friend class SymFpuSymBV<true>;
    friend class SymFpuSymBV<false>;
    friend struct ::symfpu::ite<SymFpuSymProp, SymFpuSymProp>;

public:
    explicit SymFpuSymProp(Term* node);
    SymFpuSymProp(bool v);
    SymFpuSymProp(const SymFpuSymProp& other) = default;
    SymFpuSymProp(SymFpuSymProp&& other) noexcept = default;
    ~SymFpuSymProp() = default;

    SymFpuSymProp& operator=(const SymFpuSymProp& other) = default;
    SymFpuSymProp& operator=(SymFpuSymProp&& other) noexcept = default;

    Term* term() const noexcept { return term_; }
    Term* to_bool_term() const;

    SymFpuSymProp operator!() const;
    SymFpuSymProp operator&&(const SymFpuSymProp& op) const;
    SymFpuSymProp operator||(const SymFpuSymProp& op) const;
    SymFpuSymProp operator==(const SymFpuSymProp& op) const;
    SymFpuSymProp operator^(const SymFpuSymProp& op) const;

private:
    Term* term_; // always BitVec(1)
};

template <bool is_signed>
class SymFpuSymBV {
    friend class SymFpuSymBV<!is_signed>;
    friend struct ::symfpu::ite<SymFpuSymProp, SymFpuSymBV<is_signed>>;

public:
    SymFpuSymBV(Term* node);
    SymFpuSymBV(uint64_t w, uint64_t val);
    SymFpuSymBV(const SymFpuSymProp& p) : term_(p.term()) {}
    SymFpuSymBV(const SymFpuSymBV<is_signed>& other) = default;
    SymFpuSymBV(const SymFpuSymBV<!is_signed>& other) : term_(other.term_) {}
    SymFpuSymBV(const SymFpuBv<is_signed>& bv);
    explicit SymFpuSymBV(bool v);
    SymFpuSymBV(SymFpuSymBV<is_signed>&& other) noexcept = default;
    ~SymFpuSymBV() = default;

    SymFpuSymBV& operator=(const SymFpuSymBV& other) = default;
    SymFpuSymBV& operator=(SymFpuSymBV&& other) noexcept = default;

    uint64_t getWidth() const noexcept;
    Term* term() const noexcept { return term_; }

    static SymFpuSymBV<is_signed> one(const uint64_t& w);
    static SymFpuSymBV<is_signed> zero(const uint64_t& w);
    static SymFpuSymBV<is_signed> allOnes(const uint64_t& w);
    static SymFpuSymBV<is_signed> maxValue(const uint64_t& w);
    static SymFpuSymBV<is_signed> minValue(const uint64_t& w);

    SymFpuSymProp isAllOnes() const;
    SymFpuSymProp isAllZeros() const;

    SymFpuSymBV<is_signed> operator<<(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator>>(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator|(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator&(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator+(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator-(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator*(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator/(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator%(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> operator-() const;
    SymFpuSymBV<is_signed> operator~() const;
    SymFpuSymBV<is_signed> increment() const;
    SymFpuSymBV<is_signed> decrement() const;
    SymFpuSymBV<is_signed> signExtendRightShift(const SymFpuSymBV<is_signed>& op) const;

    SymFpuSymBV<is_signed> modularLeftShift(const SymFpuSymBV<is_signed>& op) const { return *this << op; }
    SymFpuSymBV<is_signed> modularRightShift(const SymFpuSymBV<is_signed>& op) const { return *this >> op; }
    SymFpuSymBV<is_signed> modularIncrement() const { return increment(); }
    SymFpuSymBV<is_signed> modularDecrement() const { return decrement(); }
    SymFpuSymBV<is_signed> modularAdd(const SymFpuSymBV<is_signed>& op) const { return *this + op; }
    SymFpuSymBV<is_signed> modularSubtract(const SymFpuSymBV<is_signed>& op) const { return *this - op; }
    SymFpuSymBV<is_signed> modularNegate() const { return -(*this); }

    // 1-bit BV boolean ops
    SymFpuSymProp operator!() const;
    SymFpuSymProp operator&&(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymProp operator||(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymProp operator^(const SymFpuSymBV<is_signed>& op) const;

    SymFpuSymProp operator==(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymProp operator<=(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymProp operator>=(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymProp operator<(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymProp operator>(const SymFpuSymBV<is_signed>& op) const;

    SymFpuSymBV<true> toSigned() const { return SymFpuSymBV<true>(*this); }
    SymFpuSymBV<false> toUnsigned() const { return SymFpuSymBV<false>(*this); }

    SymFpuSymBV<is_signed> extend(uint64_t extension) const;
    SymFpuSymBV<is_signed> contract(uint64_t reduction) const;
    SymFpuSymBV<is_signed> resize(uint64_t newSize) const;
    SymFpuSymBV<is_signed> matchWidth(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> append(const SymFpuSymBV<is_signed>& op) const;
    SymFpuSymBV<is_signed> extract(uint64_t upper, uint64_t lower) const;

private:
    Term* term_; // always BitVec(w)
};

class SymFpuSymRM {
    friend struct ::symfpu::ite<SymFpuSymProp, SymFpuSymRM>;

public:
    SymFpuSymRM(Term* bv3_term);
    SymFpuSymRM(RoundingMode rm);
    SymFpuSymRM(const SymFpuSymRM& other) = default;
    SymFpuSymRM(SymFpuSymRM&& other) noexcept = default;
    ~SymFpuSymRM() = default;

    SymFpuSymRM& operator=(const SymFpuSymRM& other) = default;
    SymFpuSymRM& operator=(SymFpuSymRM&& other) noexcept = default;

    Term* term() const noexcept { return term_; }

    SymFpuSymProp valid() const;
    SymFpuSymProp operator==(const SymFpuSymRM& other) const;

private:
    Term* term_; // always BitVec(3)
};

class SymFpuSymTraits {
public:
    using bwt = uint64_t;
    using rm = SymFpuSymRM;
    using fpt = SymFpuTypeInfo;
    using prop = SymFpuSymProp;
    using sbv = SymFpuSymBV<true>;
    using ubv = SymFpuSymBV<false>;

    static SymFpuSymRM RNE() { return SymFpuSymRM(RoundingMode::RNE); }
    static SymFpuSymRM RNA() { return SymFpuSymRM(RoundingMode::RNA); }
    static SymFpuSymRM RTP() { return SymFpuSymRM(RoundingMode::RTP); }
    static SymFpuSymRM RTN() { return SymFpuSymRM(RoundingMode::RTN); }
    static SymFpuSymRM RTZ() { return SymFpuSymRM(RoundingMode::RTZ); }

    static void precondition(bool b);
    static void postcondition(bool b);
    static void invariant(bool b);
    static void precondition(const prop& p) { (void)p; }
    static void postcondition(const prop& p) { (void)p; }
    static void invariant(const prop& p) { (void)p; }
};

// Internal helper for symfpu::ite<SymFpuSymProp, T>
Term* symfpu_mk_ite_term(const SymFpuSymProp& cond, Term* t, Term* e);

} // namespace helix::fp

// ============================================================================
// symfpu::ite specializations
// ============================================================================

namespace symfpu {

#define HELIX_FP_CONCRETE_ITE(T)                                            \
    template <>                                                             \
    struct ite<bool, T> {                                                   \
        static const T& iteOp(const bool& c, const T& t, const T& e) {      \
            return c ? t : e;                                               \
        }                                                                   \
    }

HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuConcreteTraits::rm);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuConcreteTraits::prop);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuConcreteTraits::sbv);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuConcreteTraits::ubv);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuSymTraits::rm);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuSymTraits::prop);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuSymTraits::sbv);
HELIX_FP_CONCRETE_ITE(helix::fp::SymFpuSymTraits::ubv);
#undef HELIX_FP_CONCRETE_ITE

#define HELIX_FP_SYM_ITE(T)                                                 \
    template <>                                                             \
    struct ite<helix::fp::SymFpuSymProp, T> {                               \
        static T iteOp(const helix::fp::SymFpuSymProp& c,                   \
                       const T& t,                                          \
                       const T& e) {                                        \
            return T(helix::fp::symfpu_mk_ite_term(c, t.term(), e.term())); \
        }                                                                   \
    }

HELIX_FP_SYM_ITE(helix::fp::SymFpuSymTraits::rm);
HELIX_FP_SYM_ITE(helix::fp::SymFpuSymTraits::prop);
HELIX_FP_SYM_ITE(helix::fp::SymFpuSymTraits::sbv);
HELIX_FP_SYM_ITE(helix::fp::SymFpuSymTraits::ubv);
#undef HELIX_FP_SYM_ITE

} // namespace symfpu
