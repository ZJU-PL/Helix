#pragma once

#include "logic/bigint.hpp"
#include "theory/fp/rounding_mode.hpp"

#include <symfpu/core/ite.h>

#include <cstdint>
#include <ostream>
#include <string>

namespace helix {
class Sort;
} // namespace helix

namespace helix::fp {

// ============================================================================
// Floating-point format descriptor required by SymFPU
// ============================================================================

class SymFpuTypeInfo {
public:
    constexpr SymFpuTypeInfo(uint64_t eb, uint64_t sb) noexcept : eb_(eb), sb_(sb) {}
    explicit SymFpuTypeInfo(const Sort* sort) noexcept;

    constexpr uint64_t exponentWidth() const noexcept { return eb_; }
    constexpr uint64_t significandWidth() const noexcept { return sb_; }
    constexpr uint64_t packedWidth() const noexcept { return eb_ + sb_; }
    constexpr uint64_t packedExponentWidth() const noexcept { return eb_; }
    constexpr uint64_t packedSignificandWidth() const noexcept { return sb_ - 1; }

    constexpr bool operator==(const SymFpuTypeInfo& o) const noexcept = default;

private:
    uint64_t eb_;
    uint64_t sb_;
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

    bool isAllOnes() const noexcept;
    bool isAllZeros() const noexcept;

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

    static constexpr RoundingMode RNE() noexcept { return RoundingMode::RNE; }
    static constexpr RoundingMode RNA() noexcept { return RoundingMode::RNA; }
    static constexpr RoundingMode RTP() noexcept { return RoundingMode::RTP; }
    static constexpr RoundingMode RTN() noexcept { return RoundingMode::RTN; }
    static constexpr RoundingMode RTZ() noexcept { return RoundingMode::RTZ; }

    static void precondition(const bool& p);
    static void postcondition(const bool& p);
    static void invariant(const bool& p);
};

} // namespace helix::fp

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
#undef HELIX_FP_CONCRETE_ITE

} // namespace symfpu
