#pragma once

#include "logic/bigint.hpp"
#include "logic/rational.hpp"

#include <poly/poly.h>
#include <poly/sign_condition.h>
#include <poly/value.h>

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace helix::mcsat {

// Signed term identifier: bit 0 is polarity (0 = positive, 1 = negated).
using TermId = int32_t;

inline constexpr TermId kNullTerm = -1;
inline constexpr TermId kTrueTerm = 0;
inline constexpr TermId kFalseTerm = 1;

inline constexpr TermId pos_term(uint32_t index) noexcept {
    return static_cast<TermId>(index << 1);
}
inline constexpr TermId negate_term(TermId t) noexcept {
    return t ^ 1;
}
inline constexpr TermId unsigned_term(TermId t) noexcept {
    return t & ~1;
}
inline constexpr bool is_neg_term(TermId t) noexcept {
    return (t & 1) != 0;
}
inline constexpr bool is_pos_term(TermId t) noexcept {
    return (t & 1) == 0;
}
inline constexpr uint32_t term_index(TermId t) noexcept {
    return static_cast<uint32_t>(t >> 1);
}

// MCSAT variable identifier (assigned to unsigned TermIds).
using VariableId = int32_t;
inline constexpr VariableId kNullVar = -1;

// Plugin / assertion source identifier.
inline constexpr uint32_t kAssertionSourceId = 0xFFFFFFFFu;

enum class VarType : uint8_t {
    BOOL = 0,
    INT = 1,
    REAL = 2,
    UNINTERP = 3,
    ARRAY = 4,
    FF = 5,
};

using McsatSortId = uint32_t;
inline constexpr McsatSortId kBoolSort = 0;
inline constexpr McsatSortId kIntSort = 1;
inline constexpr McsatSortId kRealSort = 2;
inline constexpr McsatSortId kNullSort = 0xFFFFFFFFu;

using FuncSymId = uint32_t;
inline constexpr FuncSymId kNullFuncSym = 0xFFFFFFFFu;

enum class AssignmentType : uint8_t {
    UNASSIGNED = 0,
    DECISION = 1,
    PROPAGATION = 2,
};

enum class SignCond : uint8_t {
    LT = 0, // < 0
    LE = 1, // <= 0
    EQ = 2, // == 0
    NE = 3, // != 0
    GE = 4, // >= 0
    GT = 5, // > 0
};

inline constexpr SignCond negate_sign_cond(SignCond s) noexcept {
    switch (s) {
        case SignCond::LT: return SignCond::GE;
        case SignCond::LE: return SignCond::GT;
        case SignCond::EQ: return SignCond::NE;
        case SignCond::NE: return SignCond::EQ;
        case SignCond::GE: return SignCond::LT;
        case SignCond::GT: return SignCond::LE;
    }
    return SignCond::EQ;
}

inline constexpr SignCond flip_sign_cond(SignCond s) noexcept {
    switch (s) {
        case SignCond::LT: return SignCond::GT;
        case SignCond::LE: return SignCond::GE;
        case SignCond::EQ: return SignCond::EQ;
        case SignCond::NE: return SignCond::NE;
        case SignCond::GE: return SignCond::LE;
        case SignCond::GT: return SignCond::LT;
    }
    return SignCond::EQ;
}

inline constexpr lp_sign_condition_t to_lp_sign_cond(SignCond s) noexcept {
    switch (s) {
        case SignCond::LT: return LP_SGN_LT_0;
        case SignCond::LE: return LP_SGN_LE_0;
        case SignCond::EQ: return LP_SGN_EQ_0;
        case SignCond::NE: return LP_SGN_NE_0;
        case SignCond::GE: return LP_SGN_GE_0;
        case SignCond::GT: return LP_SGN_GT_0;
    }
    return LP_SGN_EQ_0;
}

inline constexpr SignCond from_lp_sign_cond(lp_sign_condition_t s) noexcept {
    switch (s) {
        case LP_SGN_LT_0: return SignCond::LT;
        case LP_SGN_LE_0: return SignCond::LE;
        case LP_SGN_EQ_0: return SignCond::EQ;
        case LP_SGN_NE_0: return SignCond::NE;
        case LP_SGN_GE_0: return SignCond::GE;
        case LP_SGN_GT_0: return SignCond::GT;
    }
    return SignCond::EQ;
}

enum class McsatStatus : uint8_t {
    IDLE = 0,
    SAT = 1,
    UNSAT = 2,
    UNKNOWN = 3,
};

enum class McsatValueKind : uint8_t {
    NONE = 0,
    BOOL = 1,
    LIBPOLY = 2,
    ABSTRACT = 3, // Abstract domain element ID (UNINTERP / ARRAY sorts)
};

// RAII value stored on the MCSAT trail (Boolean, exact LibPoly algebraic/rational/int, or abstract ID).
class McsatValue {
public:
    McsatValue() noexcept : kind_(McsatValueKind::NONE) {}
    ~McsatValue() noexcept { clear(); }

    McsatValue(const McsatValue& o);
    McsatValue(McsatValue&& o) noexcept;
    McsatValue& operator=(const McsatValue& o);
    McsatValue& operator=(McsatValue&& o) noexcept;

    static McsatValue none() noexcept { return McsatValue(); }
    static McsatValue from_bool(bool b) noexcept;
    static McsatValue from_lp(const lp_value_t& v);
    static McsatValue from_int(int64_t z);
    static McsatValue from_bigint(const BigInt& z);
    static McsatValue from_rational(const Rational& r);
    static McsatValue from_abstract(int64_t id) noexcept;

    void clear() noexcept;

    McsatValueKind kind() const noexcept { return kind_; }
    bool is_none() const noexcept { return kind_ == McsatValueKind::NONE; }
    bool is_bool() const noexcept { return kind_ == McsatValueKind::BOOL; }
    bool is_lp() const noexcept { return kind_ == McsatValueKind::LIBPOLY; }
    bool is_abstract() const noexcept { return kind_ == McsatValueKind::ABSTRACT; }

    bool bool_value() const noexcept { return data_.bool_val; }
    int64_t abstract_value() const noexcept { return data_.abstract_val; }
    const lp_value_t& lp_value() const noexcept { return data_.lp_val; }
    lp_value_t& lp_value() noexcept { return data_.lp_val; }

    bool is_rational() const noexcept;
    bool is_integer() const noexcept;
    Rational to_rational() const;
    BigInt to_bigint() const;

    bool operator==(const McsatValue& o) const noexcept;
    bool operator!=(const McsatValue& o) const noexcept { return !(*this == o); }
    size_t hash() const noexcept;

    std::string to_string() const;

private:
    McsatValueKind kind_;
    union Storage {
        bool bool_val;
        int64_t abstract_val;
        lp_value_t lp_val;
        Storage() noexcept : abstract_val(0) {}
        ~Storage() noexcept {}
    } data_;
};

// Canonical integer multivariate polynomial over positive arithmetic TermIds.
struct Monomial {
    BigInt coeff;                                    // non-zero integer
    std::vector<std::pair<TermId, uint32_t>> vars;   // sorted ascending by TermId, exp >= 1

    uint32_t total_degree() const noexcept {
        uint32_t d = 0;
        for (const auto& [_, e] : vars) d += e;
        return d;
    }

    bool operator==(const Monomial& o) const noexcept {
        return coeff == o.coeff && vars == o.vars;
    }
};

// Canonical ordering on power products: higher total degree first, then lex on (TermId, exp).
int compare_power_products(const std::vector<std::pair<TermId, uint32_t>>& a,
                           const std::vector<std::pair<TermId, uint32_t>>& b) noexcept;

struct CanonicalPoly {
    // Sorted strictly ascending by compare_power_products; constant term (empty vars) is last.
    // All coefficients are non-zero.
    std::vector<Monomial> terms;

    static CanonicalPoly zero() { return {}; }
    static CanonicalPoly from_const(BigInt c);
    static CanonicalPoly from_var(TermId pos_var);

    bool is_zero() const noexcept { return terms.empty(); }
    bool is_constant() const noexcept {
        return terms.empty() || (terms.size() == 1 && terms[0].vars.empty());
    }
    BigInt const_value() const;
    bool is_linear() const noexcept;
    uint32_t total_degree() const noexcept;

    void canonicalize();
    void negate_inplace();
    BigInt content() const;
    // Divide by content > 0 (preserves sign of polynomial).
    void make_primitive();
    // Divide by content > 0 AND make leading coefficient positive (preserves zero set).
    void make_primitive_positive();

    CanonicalPoly operator-() const;
    static CanonicalPoly add(const CanonicalPoly& a, const CanonicalPoly& b);
    static CanonicalPoly sub(const CanonicalPoly& a, const CanonicalPoly& b);
    static CanonicalPoly mul(const CanonicalPoly& a, const CanonicalPoly& b);
    static CanonicalPoly scale(const CanonicalPoly& a, const BigInt& c);

    // Collects all distinct variables (sorted ascending) and optionally max degree per variable.
    void collect_vars(std::vector<TermId>& out) const;
    void collect_vars_with_max_deg(std::vector<std::pair<TermId, uint32_t>>& out) const;

    // Substitute pos_var -> num / den (den > 0). Returns (result_poly, result_den > 0).
    std::pair<CanonicalPoly, BigInt> substitute_rational(TermId pos_var,
                                                         const BigInt& num,
                                                         const BigInt& den) const;

    // Substitute pos_var -> new_var (both positive arithmetic TermIds).
    CanonicalPoly substitute_var(TermId pos_var, TermId new_var) const;

    bool operator==(const CanonicalPoly& o) const noexcept { return terms == o.terms; }
    bool operator!=(const CanonicalPoly& o) const noexcept { return terms != o.terms; }
    size_t hash() const noexcept;
};

// Rational-coefficient polynomial represented as num / den (den > 0).
struct RationalPoly {
    CanonicalPoly num;
    BigInt den{1};

    static RationalPoly zero() { return {CanonicalPoly::zero(), BigInt(1)}; }
    static RationalPoly from_rational(const Rational& r);
    static RationalPoly from_bigint(const BigInt& z);
    static RationalPoly from_var(TermId pos_var);

    void reduce();
    bool is_constant() const noexcept { return num.is_constant(); }
    Rational const_value() const;

    static RationalPoly add(const RationalPoly& a, const RationalPoly& b);
    static RationalPoly sub(const RationalPoly& a, const RationalPoly& b);
    static RationalPoly mul(const RationalPoly& a, const RationalPoly& b);
    static RationalPoly div_const(const RationalPoly& a, const Rational& c);
    static RationalPoly neg(const RationalPoly& a);

    bool operator==(const RationalPoly& o) const noexcept {
        return den == o.den && num == o.num;
    }
    size_t hash() const noexcept;
};

// LibPoly integer/rational conversion helpers.
// bigint_to_lp_integer constructs an uninitialized `out` (caller must destruct).
void bigint_to_lp_integer(const BigInt& z, lp_integer_t& out);
BigInt lp_integer_to_bigint(const lp_integer_t& z);
// rational_to_lp_rational assigns into an already-constructed `out`.
void rational_to_lp_rational(const Rational& r, lp_rational_t& out);
Rational lp_rational_to_rational(const lp_rational_t& q);
// Normalizes point-reduced LP_VALUE_ALGEBRAIC values into LP_VALUE_INTEGER / LP_VALUE_RATIONAL.
void normalize_lp_value(lp_value_t& v);

} // namespace helix::mcsat
