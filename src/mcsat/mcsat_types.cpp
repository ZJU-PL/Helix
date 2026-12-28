#include "mcsat/mcsat_types.hpp"

#include <poly/integer.h>
#include <poly/rational.h>

#include <algorithm>
#include <cstdlib>
#include <unordered_map>

namespace helix::mcsat {

namespace {

inline void hash_combine(size_t& seed, size_t v) noexcept {
    seed ^= v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2);
}

std::vector<std::pair<TermId, uint32_t>> multiply_power_products(
    const std::vector<std::pair<TermId, uint32_t>>& a,
    const std::vector<std::pair<TermId, uint32_t>>& b) {
    std::vector<std::pair<TermId, uint32_t>> res;
    res.reserve(a.size() + b.size());
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i].first < b[j].first) {
            res.push_back(a[i++]);
        } else if (b[j].first < a[i].first) {
            res.push_back(b[j++]);
        } else {
            res.emplace_back(a[i].first, a[i].second + b[j].second);
            ++i;
            ++j;
        }
    }
    while (i < a.size()) res.push_back(a[i++]);
    while (j < b.size()) res.push_back(b[j++]);
    return res;
}

} // namespace

// === LibPoly conversions ===

void bigint_to_lp_integer(const BigInt& z, lp_integer_t& out) {
    lp_integer_construct(&out);
    mpz_set(&out, z.raw());
}

BigInt lp_integer_to_bigint(const lp_integer_t& z) {
    return BigInt(&z);
}

void rational_to_lp_rational(const Rational& r, lp_rational_t& out) {
    BigInt n = r.numerator();
    BigInt d = r.denominator();
    mpq_set_num(&out, n.raw());
    mpq_set_den(&out, d.raw());
    mpq_canonicalize(&out);
}

Rational lp_rational_to_rational(const lp_rational_t& q) {
    BigInt n(mpq_numref(&q));
    BigInt d(mpq_denref(&q));
    return Rational::value_of(n, d);
}

void normalize_lp_value(lp_value_t& v) {
    if (v.type == LP_VALUE_ALGEBRAIC && lp_value_is_rational(&v)) {
        if (lp_value_is_integer(&v)) {
            lp_integer_t z;
            lp_integer_construct(&z);
            lp_value_floor(&v, &z);
            lp_value_assign_raw(&v, LP_VALUE_INTEGER, &z);
            lp_integer_destruct(&z);
        } else {
            lp_rational_t q;
            lp_rational_construct(&q);
            lp_value_get_rational(&v, &q);
            lp_value_assign_raw(&v, LP_VALUE_RATIONAL, &q);
            lp_rational_destruct(&q);
        }
    }
}

// === McsatValue ===

void McsatValue::clear() noexcept {
    if (kind_ == McsatValueKind::LIBPOLY) {
        lp_value_destruct(&data_.lp_val);
    }
    kind_ = McsatValueKind::NONE;
    data_.abstract_val = 0;
}

McsatValue::McsatValue(const McsatValue& o) : kind_(o.kind_) {
    switch (kind_) {
        case McsatValueKind::NONE:
            data_.abstract_val = 0;
            break;
        case McsatValueKind::BOOL:
            data_.bool_val = o.data_.bool_val;
            break;
        case McsatValueKind::ABSTRACT:
            data_.abstract_val = o.data_.abstract_val;
            break;
        case McsatValueKind::LIBPOLY:
            lp_value_construct_copy(&data_.lp_val, &o.data_.lp_val);
            break;
    }
}

McsatValue::McsatValue(McsatValue&& o) noexcept : kind_(o.kind_) {
    switch (kind_) {
        case McsatValueKind::NONE:
            data_.abstract_val = 0;
            break;
        case McsatValueKind::BOOL:
            data_.bool_val = o.data_.bool_val;
            break;
        case McsatValueKind::ABSTRACT:
            data_.abstract_val = o.data_.abstract_val;
            break;
        case McsatValueKind::LIBPOLY:
            lp_value_construct_none(&data_.lp_val);
            lp_value_swap(&data_.lp_val, &o.data_.lp_val);
            lp_value_destruct(&o.data_.lp_val);
            break;
    }
    o.kind_ = McsatValueKind::NONE;
    o.data_.abstract_val = 0;
}

McsatValue& McsatValue::operator=(const McsatValue& o) {
    if (this == &o) return *this;
    if (kind_ == McsatValueKind::LIBPOLY && o.kind_ == McsatValueKind::LIBPOLY) {
        lp_value_assign(&data_.lp_val, &o.data_.lp_val);
        return *this;
    }
    clear();
    kind_ = o.kind_;
    switch (kind_) {
        case McsatValueKind::NONE:
            data_.abstract_val = 0;
            break;
        case McsatValueKind::BOOL:
            data_.bool_val = o.data_.bool_val;
            break;
        case McsatValueKind::ABSTRACT:
            data_.abstract_val = o.data_.abstract_val;
            break;
        case McsatValueKind::LIBPOLY:
            lp_value_construct_copy(&data_.lp_val, &o.data_.lp_val);
            break;
    }
    return *this;
}

McsatValue& McsatValue::operator=(McsatValue&& o) noexcept {
    if (this == &o) return *this;
    if (kind_ == McsatValueKind::LIBPOLY && o.kind_ == McsatValueKind::LIBPOLY) {
        lp_value_swap(&data_.lp_val, &o.data_.lp_val);
        o.clear();
        return *this;
    }
    clear();
    kind_ = o.kind_;
    switch (kind_) {
        case McsatValueKind::NONE:
            data_.abstract_val = 0;
            break;
        case McsatValueKind::BOOL:
            data_.bool_val = o.data_.bool_val;
            break;
        case McsatValueKind::ABSTRACT:
            data_.abstract_val = o.data_.abstract_val;
            break;
        case McsatValueKind::LIBPOLY:
            lp_value_construct_none(&data_.lp_val);
            lp_value_swap(&data_.lp_val, &o.data_.lp_val);
            lp_value_destruct(&o.data_.lp_val);
            break;
    }
    o.kind_ = McsatValueKind::NONE;
    o.data_.abstract_val = 0;
    return *this;
}

McsatValue McsatValue::from_bool(bool b) noexcept {
    McsatValue v;
    v.kind_ = McsatValueKind::BOOL;
    v.data_.bool_val = b;
    return v;
}

McsatValue McsatValue::from_abstract(int64_t id) noexcept {
    McsatValue v;
    v.kind_ = McsatValueKind::ABSTRACT;
    v.data_.abstract_val = id;
    return v;
}

McsatValue McsatValue::from_lp(const lp_value_t& val) {
    McsatValue v;
    if (val.type == LP_VALUE_NONE) return v;
    v.kind_ = McsatValueKind::LIBPOLY;
    lp_value_construct_copy(&v.data_.lp_val, &val);
    normalize_lp_value(v.data_.lp_val);
    return v;
}

McsatValue McsatValue::from_int(int64_t z) {
    return from_bigint(BigInt(z));
}

McsatValue McsatValue::from_bigint(const BigInt& z) {
    McsatValue v;
    v.kind_ = McsatValueKind::LIBPOLY;
    lp_value_construct(&v.data_.lp_val, LP_VALUE_INTEGER, z.raw());
    return v;
}

McsatValue McsatValue::from_rational(const Rational& r) {
    if (r.is_integral()) {
        return from_bigint(r.numerator());
    }
    McsatValue v;
    v.kind_ = McsatValueKind::LIBPOLY;
    lp_rational_t q;
    lp_rational_construct(&q);
    rational_to_lp_rational(r, q);
    lp_value_construct(&v.data_.lp_val, LP_VALUE_RATIONAL, &q);
    lp_rational_destruct(&q);
    return v;
}

bool McsatValue::is_rational() const noexcept {
    return kind_ == McsatValueKind::LIBPOLY && lp_value_is_rational(&data_.lp_val) != 0;
}

bool McsatValue::is_integer() const noexcept {
    return kind_ == McsatValueKind::LIBPOLY && lp_value_is_integer(&data_.lp_val) != 0;
}

Rational McsatValue::to_rational() const {
    lp_rational_t q;
    lp_rational_construct(&q);
    lp_value_get_rational(&data_.lp_val, &q);
    Rational r = lp_rational_to_rational(q);
    lp_rational_destruct(&q);
    return r;
}

BigInt McsatValue::to_bigint() const {
    lp_integer_t z;
    lp_integer_construct(&z);
    lp_value_floor(&data_.lp_val, &z);
    BigInt res = lp_integer_to_bigint(z);
    lp_integer_destruct(&z);
    return res;
}

bool McsatValue::operator==(const McsatValue& o) const noexcept {
    if (kind_ != o.kind_) return false;
    switch (kind_) {
        case McsatValueKind::NONE: return true;
        case McsatValueKind::BOOL: return data_.bool_val == o.data_.bool_val;
        case McsatValueKind::LIBPOLY: return lp_value_cmp(&data_.lp_val, &o.data_.lp_val) == 0;
        case McsatValueKind::ABSTRACT: return data_.abstract_val == o.data_.abstract_val;
    }
    return false;
}

size_t McsatValue::hash() const noexcept {
    switch (kind_) {
        case McsatValueKind::NONE: return 0;
        case McsatValueKind::BOOL: return data_.bool_val ? 0x9e3779b97f4a7c15ULL : 0x517cc1b727220a95ULL;
        case McsatValueKind::LIBPOLY: {
            size_t h = 0x2545F4914F6CDD1DULL;
            hash_combine(h, lp_value_hash(&data_.lp_val));
            return h;
        }
        case McsatValueKind::ABSTRACT: {
            size_t h = 0xbf58476d1ce4e5b9ULL;
            hash_combine(h, static_cast<size_t>(data_.abstract_val));
            return h;
        }
    }
    return 0;
}

std::string McsatValue::to_string() const {
    switch (kind_) {
        case McsatValueKind::NONE: return "<none>";
        case McsatValueKind::BOOL: return data_.bool_val ? "true" : "false";
        case McsatValueKind::LIBPOLY: {
            char* s = lp_value_to_string(&data_.lp_val);
            std::string res = s ? std::string(s) : "<lp>";
            std::free(s);
            return res;
        }
        case McsatValueKind::ABSTRACT:
            return "@" + std::to_string(data_.abstract_val);
    }
    return "<none>";
}

// === CanonicalPoly ===

int compare_power_products(const std::vector<std::pair<TermId, uint32_t>>& a,
                           const std::vector<std::pair<TermId, uint32_t>>& b) noexcept {
    uint32_t da = 0, db = 0;
    for (const auto& [_, e] : a) da += e;
    for (const auto& [_, e] : b) db += e;
    if (da != db) return da > db ? -1 : 1; // higher degree first, constant (0) last
    const size_t n = std::min(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        if (a[i].first != b[i].first) return a[i].first < b[i].first ? -1 : 1;
        if (a[i].second != b[i].second) return a[i].second > b[i].second ? -1 : 1;
    }
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    return 0;
}

CanonicalPoly CanonicalPoly::from_const(BigInt c) {
    CanonicalPoly p;
    if (!c.is_zero()) {
        p.terms.push_back(Monomial{std::move(c), {}});
    }
    return p;
}

CanonicalPoly CanonicalPoly::from_var(TermId pos_var) {
    CanonicalPoly p;
    p.terms.push_back(Monomial{BigInt(1), {{unsigned_term(pos_var), 1u}}});
    return p;
}

BigInt CanonicalPoly::const_value() const {
    if (terms.empty()) return BigInt::zero();
    if (terms.back().vars.empty()) return terms.back().coeff;
    return BigInt::zero();
}

bool CanonicalPoly::is_linear() const noexcept {
    for (const auto& m : terms) {
        if (m.total_degree() > 1) return false;
    }
    return true;
}

uint32_t CanonicalPoly::total_degree() const noexcept {
    if (terms.empty()) return 0;
    return terms.front().total_degree();
}

void CanonicalPoly::canonicalize() {
    if (terms.empty()) return;
    std::sort(terms.begin(), terms.end(), [](const Monomial& a, const Monomial& b) {
        return compare_power_products(a.vars, b.vars) < 0;
    });
    size_t out = 0;
    for (size_t i = 0; i < terms.size(); ++i) {
        if (terms[i].coeff.is_zero()) continue;
        if (out > 0 && terms[out - 1].vars == terms[i].vars) {
            terms[out - 1].coeff += terms[i].coeff;
            if (terms[out - 1].coeff.is_zero()) --out;
        } else {
            if (out != i) terms[out] = std::move(terms[i]);
            ++out;
        }
    }
    terms.resize(out);
}

void CanonicalPoly::negate_inplace() {
    for (auto& m : terms) {
        mpz_neg(m.coeff.raw(), m.coeff.raw());
    }
}

BigInt CanonicalPoly::content() const {
    BigInt g = BigInt::zero();
    for (const auto& m : terms) {
        if (g.is_zero()) g = m.coeff.abs();
        else g = BigInt::gcd(g, m.coeff);
        if (g.is_one()) return g;
    }
    return g;
}

void CanonicalPoly::make_primitive() {
    if (terms.empty()) return;
    BigInt g = content();
    if (g > BigInt::one()) {
        for (auto& m : terms) {
            mpz_divexact(m.coeff.raw(), m.coeff.raw(), g.raw());
        }
    }
}

void CanonicalPoly::make_primitive_positive() {
    make_primitive();
    if (!terms.empty() && terms.front().coeff.is_negative()) {
        negate_inplace();
    }
}

CanonicalPoly CanonicalPoly::operator-() const {
    CanonicalPoly r = *this;
    r.negate_inplace();
    return r;
}

CanonicalPoly CanonicalPoly::add(const CanonicalPoly& a, const CanonicalPoly& b) {
    CanonicalPoly res;
    res.terms.reserve(a.terms.size() + b.terms.size());
    size_t i = 0, j = 0;
    while (i < a.terms.size() && j < b.terms.size()) {
        int cmp = compare_power_products(a.terms[i].vars, b.terms[j].vars);
        if (cmp < 0) {
            res.terms.push_back(a.terms[i++]);
        } else if (cmp > 0) {
            res.terms.push_back(b.terms[j++]);
        } else {
            BigInt c = a.terms[i].coeff + b.terms[j].coeff;
            if (!c.is_zero()) {
                res.terms.push_back(Monomial{std::move(c), a.terms[i].vars});
            }
            ++i;
            ++j;
        }
    }
    while (i < a.terms.size()) res.terms.push_back(a.terms[i++]);
    while (j < b.terms.size()) res.terms.push_back(b.terms[j++]);
    return res;
}

CanonicalPoly CanonicalPoly::sub(const CanonicalPoly& a, const CanonicalPoly& b) {
    CanonicalPoly res;
    res.terms.reserve(a.terms.size() + b.terms.size());
    size_t i = 0, j = 0;
    while (i < a.terms.size() && j < b.terms.size()) {
        int cmp = compare_power_products(a.terms[i].vars, b.terms[j].vars);
        if (cmp < 0) {
            res.terms.push_back(a.terms[i++]);
        } else if (cmp > 0) {
            res.terms.push_back(Monomial{-b.terms[j].coeff, b.terms[j].vars});
            ++j;
        } else {
            BigInt c = a.terms[i].coeff - b.terms[j].coeff;
            if (!c.is_zero()) {
                res.terms.push_back(Monomial{std::move(c), a.terms[i].vars});
            }
            ++i;
            ++j;
        }
    }
    while (i < a.terms.size()) res.terms.push_back(a.terms[i++]);
    while (j < b.terms.size()) {
        res.terms.push_back(Monomial{-b.terms[j].coeff, b.terms[j].vars});
        ++j;
    }
    return res;
}

CanonicalPoly CanonicalPoly::mul(const CanonicalPoly& a, const CanonicalPoly& b) {
    if (a.is_zero() || b.is_zero()) return zero();
    CanonicalPoly res;
    res.terms.reserve(a.terms.size() * b.terms.size());
    for (const auto& ma : a.terms) {
        for (const auto& mb : b.terms) {
            res.terms.push_back(Monomial{ma.coeff * mb.coeff, multiply_power_products(ma.vars, mb.vars)});
        }
    }
    res.canonicalize();
    return res;
}

CanonicalPoly CanonicalPoly::scale(const CanonicalPoly& a, const BigInt& c) {
    if (c.is_zero() || a.is_zero()) return zero();
    if (c.is_one()) return a;
    CanonicalPoly res = a;
    for (auto& m : res.terms) {
        m.coeff *= c;
    }
    return res;
}

void CanonicalPoly::collect_vars(std::vector<TermId>& out) const {
    for (const auto& m : terms) {
        for (const auto& [v, _] : m.vars) {
            out.push_back(v);
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
}

void CanonicalPoly::collect_vars_with_max_deg(std::vector<std::pair<TermId, uint32_t>>& out) const {
    std::unordered_map<TermId, uint32_t> deg_map;
    for (const auto& m : terms) {
        for (const auto& [v, e] : m.vars) {
            auto& d = deg_map[v];
            if (e > d) d = e;
        }
    }
    out.reserve(out.size() + deg_map.size());
    for (const auto& kv : deg_map) {
        out.push_back(kv);
    }
    std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) {
        return a.first < b.first;
    });
}

std::pair<CanonicalPoly, BigInt> CanonicalPoly::substitute_rational(
    TermId pos_var, const BigInt& num, const BigInt& den) const {
    uint32_t max_e = 0;
    for (const auto& m : terms) {
        for (const auto& [v, e] : m.vars) {
            if (v == pos_var && e > max_e) max_e = e;
        }
    }
    if (max_e == 0) {
        return {*this, BigInt(1)};
    }
    BigInt common_den = BigInt::pow(den, max_e);
    CanonicalPoly res;
    res.terms.reserve(terms.size());
    for (const auto& m : terms) {
        uint32_t e = 0;
        std::vector<std::pair<TermId, uint32_t>> new_vars;
        new_vars.reserve(m.vars.size());
        for (const auto& [v, ve] : m.vars) {
            if (v == pos_var) e = ve;
            else new_vars.emplace_back(v, ve);
        }
        BigInt c = m.coeff;
        if (e > 0) c *= BigInt::pow(num, e);
        if (max_e > e) c *= BigInt::pow(den, max_e - e);
        if (!c.is_zero()) {
            res.terms.push_back(Monomial{std::move(c), std::move(new_vars)});
        }
    }
    res.canonicalize();
    return {std::move(res), std::move(common_den)};
}

CanonicalPoly CanonicalPoly::substitute_var(TermId pos_var, TermId new_var) const {
    pos_var = unsigned_term(pos_var);
    new_var = unsigned_term(new_var);
    if (pos_var == new_var) return *this;

    bool found = false;
    for (const auto& m : terms) {
        for (const auto& [v, _] : m.vars) {
            if (v == pos_var) { found = true; break; }
        }
        if (found) break;
    }
    if (!found) return *this;

    CanonicalPoly res;
    res.terms.reserve(terms.size());
    for (const auto& m : terms) {
        Monomial nm;
        nm.coeff = m.coeff;
        nm.vars.reserve(m.vars.size());
        bool replaced = false;
        for (const auto& [v, e] : m.vars) {
            if (v == pos_var) {
                nm.vars.emplace_back(new_var, e);
                replaced = true;
            } else {
                nm.vars.emplace_back(v, e);
            }
        }
        if (replaced && nm.vars.size() > 1) {
            std::sort(nm.vars.begin(), nm.vars.end(), [](const auto& a, const auto& b) {
                return a.first < b.first;
            });
            size_t out = 0;
            for (size_t i = 0; i < nm.vars.size(); ++i) {
                if (out > 0 && nm.vars[out - 1].first == nm.vars[i].first) {
                    nm.vars[out - 1].second += nm.vars[i].second;
                } else {
                    nm.vars[out++] = nm.vars[i];
                }
            }
            nm.vars.resize(out);
        }
        res.terms.push_back(std::move(nm));
    }
    res.canonicalize();
    return res;
}

size_t CanonicalPoly::hash() const noexcept {
    size_t h = 0x517cc1b727220a95ULL ^ terms.size();
    for (const auto& m : terms) {
        hash_combine(h, static_cast<size_t>(m.coeff.hash_code()));
        hash_combine(h, m.vars.size());
        for (const auto& [v, e] : m.vars) {
            hash_combine(h, static_cast<size_t>(v));
            hash_combine(h, static_cast<size_t>(e));
        }
    }
    return h;
}

// === RationalPoly ===

RationalPoly RationalPoly::from_rational(const Rational& r) {
    RationalPoly rp;
    rp.num = CanonicalPoly::from_const(r.numerator());
    rp.den = r.denominator();
    return rp;
}

RationalPoly RationalPoly::from_bigint(const BigInt& z) {
    return {CanonicalPoly::from_const(z), BigInt(1)};
}

RationalPoly RationalPoly::from_var(TermId pos_var) {
    return {CanonicalPoly::from_var(pos_var), BigInt(1)};
}

void RationalPoly::reduce() {
    if (den.is_negative()) {
        den = -den;
        num.negate_inplace();
    }
    if (num.is_zero()) {
        den = BigInt(1);
        return;
    }
    if (!den.is_one()) {
        BigInt g = BigInt::gcd(den, num.content());
        if (g > BigInt::one()) {
            mpz_divexact(den.raw(), den.raw(), g.raw());
            for (auto& m : num.terms) {
                mpz_divexact(m.coeff.raw(), m.coeff.raw(), g.raw());
            }
        }
    }
}

Rational RationalPoly::const_value() const {
    return Rational::value_of(num.const_value(), den);
}

RationalPoly RationalPoly::add(const RationalPoly& a, const RationalPoly& b) {
    if (a.den == b.den) {
        RationalPoly r{CanonicalPoly::add(a.num, b.num), a.den};
        r.reduce();
        return r;
    }
    BigInt g = BigInt::gcd(a.den, b.den);
    BigInt ma = b.den / g;
    BigInt mb = a.den / g;
    RationalPoly r{
        CanonicalPoly::add(CanonicalPoly::scale(a.num, ma), CanonicalPoly::scale(b.num, mb)),
        a.den * ma
    };
    r.reduce();
    return r;
}

RationalPoly RationalPoly::sub(const RationalPoly& a, const RationalPoly& b) {
    if (a.den == b.den) {
        RationalPoly r{CanonicalPoly::sub(a.num, b.num), a.den};
        r.reduce();
        return r;
    }
    BigInt g = BigInt::gcd(a.den, b.den);
    BigInt ma = b.den / g;
    BigInt mb = a.den / g;
    RationalPoly r{
        CanonicalPoly::sub(CanonicalPoly::scale(a.num, ma), CanonicalPoly::scale(b.num, mb)),
        a.den * ma
    };
    r.reduce();
    return r;
}

RationalPoly RationalPoly::mul(const RationalPoly& a, const RationalPoly& b) {
    RationalPoly r{CanonicalPoly::mul(a.num, b.num), a.den * b.den};
    r.reduce();
    return r;
}

RationalPoly RationalPoly::div_const(const RationalPoly& a, const Rational& c) {
    // a / (cn / cd) = (a.num * cd) / (a.den * cn)
    BigInt cn = c.numerator();
    BigInt cd = c.denominator();
    if (cn.is_negative()) {
        cn = -cn;
        cd = -cd;
    }
    RationalPoly r{CanonicalPoly::scale(a.num, cd), a.den * cn};
    r.reduce();
    return r;
}

RationalPoly RationalPoly::neg(const RationalPoly& a) {
    return {-a.num, a.den};
}

size_t RationalPoly::hash() const noexcept {
    size_t h = num.hash();
    hash_combine(h, static_cast<size_t>(den.hash_code()));
    return h;
}

} // namespace helix::mcsat
