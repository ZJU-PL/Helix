#include "theory/ff/ff_poly.hpp"
#include "logic/exceptions.hpp"

#include <algorithm>
#include <limits>
#include <queue>
#include <sstream>

namespace helix::ff {

// === Modular arithmetic ===

BigInt ff_norm(const BigInt& a, const BigInt& p) {
    if (!a.is_negative() && a < p) return a;
    return BigInt::smt_mod(a, p);
}

BigInt ff_add(const BigInt& a, const BigInt& b, const BigInt& p) {
    BigInt r = a + b;
    if (r >= p) r -= p;
    else if (r.is_negative()) r += p;
    return r;
}

BigInt ff_sub(const BigInt& a, const BigInt& b, const BigInt& p) {
    BigInt r = a - b;
    if (r.is_negative()) r += p;
    else if (r >= p) r -= p;
    return r;
}

BigInt ff_mul(const BigInt& a, const BigInt& b, const BigInt& p) {
    BigInt r;
    mpz_mul(r.raw(), a.raw(), b.raw());
    mpz_mod(r.raw(), r.raw(), p.raw());
    return r;
}

BigInt ff_neg(const BigInt& a, const BigInt& p) {
    if (a.is_zero()) return BigInt::zero();
    BigInt na = ff_norm(a, p);
    if (na.is_zero()) return BigInt::zero();
    return p - na;
}

bool ff_try_inv(const BigInt& a, const BigInt& p, BigInt& out) {
    BigInt na = ff_norm(a, p);
    if (na.is_zero()) return false;
    return mpz_invert(out.raw(), na.raw(), p.raw()) != 0;
}

BigInt ff_pow(const BigInt& base, const BigInt& exp, const BigInt& p) {
    BigInt nb = ff_norm(base, p);
    BigInt r;
    mpz_powm(r.raw(), nb.raw(), exp.raw(), p.raw());
    return r;
}

// === Monomial ===

uint64_t Monomial::total_deg() const noexcept {
    uint64_t d = 0;
    for (const auto& [v, e] : exps) {
        (void)v;
        d += e;
    }
    return d;
}

uint64_t Monomial::deg_of(uint32_t var) const noexcept {
    for (const auto& [v, e] : exps) {
        if (v == var) return e;
        if (v > var) break;
    }
    return 0;
}

int Monomial::compare(const Monomial& a, const Monomial& b, MonomialOrder order) noexcept {
    if (order == MonomialOrder::Grevlex) {
        uint64_t da = a.total_deg();
        uint64_t db = b.total_deg();
        if (da != db) return (da > db) ? 1 : -1;
        // Scan from largest var_id downward; smaller exponent in the first differing var wins.
        size_t i = a.exps.size();
        size_t j = b.exps.size();
        while (i > 0 || j > 0) {
            if (i == 0) return 1;  // a has exp 0 < b's exp > 0
            if (j == 0) return -1; // b has exp 0 < a's exp > 0
            const auto& [va, ea] = a.exps[i - 1];
            const auto& [vb, eb] = b.exps[j - 1];
            if (va == vb) {
                if (ea != eb) return (ea < eb) ? 1 : -1;
                --i;
                --j;
            } else if (va > vb) {
                // b has exp 0 at va < ea
                return -1;
            } else {
                // a has exp 0 at vb < eb
                return 1;
            }
        }
        return 0;
    }
    // Lex: scan from smallest var_id upward; larger exponent wins.
    size_t i = 0;
    size_t j = 0;
    while (i < a.exps.size() || j < b.exps.size()) {
        if (i == a.exps.size()) return -1;
        if (j == b.exps.size()) return 1;
        const auto& [va, ea] = a.exps[i];
        const auto& [vb, eb] = b.exps[j];
        if (va == vb) {
            if (ea != eb) return (ea > eb) ? 1 : -1;
            ++i;
            ++j;
        } else if (va < vb) {
            return 1;
        } else {
            return -1;
        }
    }
    return 0;
}

bool Monomial::divides(const Monomial& divisor, const Monomial& dividend) noexcept {
    size_t j = 0;
    for (const auto& [vd, ed] : divisor.exps) {
        while (j < dividend.exps.size() && dividend.exps[j].first < vd) ++j;
        if (j == dividend.exps.size() || dividend.exps[j].first != vd ||
            dividend.exps[j].second < ed) {
            return false;
        }
        ++j;
    }
    return true;
}

Monomial Monomial::quotient(const Monomial& dividend, const Monomial& divisor) {
    Monomial r;
    r.exps.reserve(dividend.exps.size());
    size_t j = 0;
    for (const auto& [v, e] : dividend.exps) {
        if (j < divisor.exps.size() && divisor.exps[j].first == v) {
            uint64_t diff = e - divisor.exps[j].second;
            if (diff > 0) r.exps.emplace_back(v, diff);
            ++j;
        } else {
            r.exps.emplace_back(v, e);
        }
    }
    return r;
}

Monomial Monomial::mul(const Monomial& a, const Monomial& b) {
    Monomial r;
    r.exps.reserve(a.exps.size() + b.exps.size());
    size_t i = 0;
    size_t j = 0;
    while (i < a.exps.size() && j < b.exps.size()) {
        if (a.exps[i].first == b.exps[j].first) {
            r.exps.emplace_back(a.exps[i].first, a.exps[i].second + b.exps[j].second);
            ++i;
            ++j;
        } else if (a.exps[i].first < b.exps[j].first) {
            r.exps.push_back(a.exps[i++]);
        } else {
            r.exps.push_back(b.exps[j++]);
        }
    }
    while (i < a.exps.size()) r.exps.push_back(a.exps[i++]);
    while (j < b.exps.size()) r.exps.push_back(b.exps[j++]);
    return r;
}

Monomial Monomial::lcm(const Monomial& a, const Monomial& b) {
    Monomial r;
    r.exps.reserve(a.exps.size() + b.exps.size());
    size_t i = 0;
    size_t j = 0;
    while (i < a.exps.size() && j < b.exps.size()) {
        if (a.exps[i].first == b.exps[j].first) {
            r.exps.emplace_back(a.exps[i].first, std::max(a.exps[i].second, b.exps[j].second));
            ++i;
            ++j;
        } else if (a.exps[i].first < b.exps[j].first) {
            r.exps.push_back(a.exps[i++]);
        } else {
            r.exps.push_back(b.exps[j++]);
        }
    }
    while (i < a.exps.size()) r.exps.push_back(a.exps[i++]);
    while (j < b.exps.size()) r.exps.push_back(b.exps[j++]);
    return r;
}

bool Monomial::coprime(const Monomial& a, const Monomial& b) noexcept {
    size_t i = 0;
    size_t j = 0;
    while (i < a.exps.size() && j < b.exps.size()) {
        if (a.exps[i].first == b.exps[j].first) return false;
        if (a.exps[i].first < b.exps[j].first) ++i;
        else ++j;
    }
    return true;
}

std::string Monomial::to_string() const {
    if (exps.empty()) return "1";
    std::string out;
    for (size_t i = 0; i < exps.size(); ++i) {
        if (i > 0) out.push_back('*');
        out.push_back('x');
        out.append(std::to_string(exps[i].first));
        if (exps[i].second > 1) {
            out.push_back('^');
            out.append(std::to_string(exps[i].second));
        }
    }
    return out;
}

// === FfPoly ===

FfPoly FfPoly::constant(const BigInt& val, const BigInt& p, MonomialOrder order) {
    FfPoly r(order);
    BigInt c = ff_norm(val, p);
    if (!c.is_zero()) {
        r.terms_.push_back(PolyTerm{Monomial{}, std::move(c)});
    }
    return r;
}

FfPoly FfPoly::variable(uint32_t var, const BigInt& p, MonomialOrder order) {
    (void)p;
    FfPoly r(order);
    Monomial m;
    m.exps.emplace_back(var, 1);
    r.terms_.push_back(PolyTerm{std::move(m), BigInt::one()});
    return r;
}

FfPoly FfPoly::from_terms(std::vector<PolyTerm> terms, const BigInt& p, MonomialOrder order) {
    FfPoly r(order);
    if (terms.empty()) return r;
    std::sort(terms.begin(), terms.end(), [order](const PolyTerm& a, const PolyTerm& b) {
        return Monomial::compare(a.mono, b.mono, order) > 0;
    });
    r.terms_.reserve(terms.size());
    for (auto& t : terms) {
        BigInt c = ff_norm(t.coeff, p);
        if (c.is_zero()) continue;
        if (!r.terms_.empty() && r.terms_.back().mono == t.mono) {
            BigInt sum = ff_add(r.terms_.back().coeff, c, p);
            if (sum.is_zero()) r.terms_.pop_back();
            else r.terms_.back().coeff = std::move(sum);
        } else {
            r.terms_.push_back(PolyTerm{std::move(t.mono), std::move(c)});
        }
    }
    return r;
}

BigInt FfPoly::const_val() const {
    if (terms_.empty()) return BigInt::zero();
    if (terms_.size() == 1 && terms_[0].mono.is_one()) return terms_[0].coeff;
    throw SMTLIBException("Polynomial is not constant");
}

uint64_t FfPoly::total_deg() const noexcept {
    uint64_t d = 0;
    for (const auto& t : terms_) {
        d = std::max(d, t.mono.total_deg());
    }
    return d;
}

uint64_t FfPoly::max_deg_of(uint32_t var) const noexcept {
    uint64_t d = 0;
    for (const auto& t : terms_) {
        d = std::max(d, t.mono.deg_of(var));
    }
    return d;
}

void FfPoly::make_monic(const BigInt& p) {
    if (terms_.empty() || terms_[0].coeff.is_one()) return;
    BigInt inv;
    if (!ff_try_inv(terms_[0].coeff, p, inv)) {
        throw SMTLIBException("Cannot invert zero leading coefficient in finite field");
    }
    for (auto& t : terms_) {
        t.coeff = ff_mul(t.coeff, inv, p);
    }
}

FfPoly FfPoly::monic(const BigInt& p) const {
    FfPoly r = *this;
    r.make_monic(p);
    return r;
}

FfPoly FfPoly::reordered(MonomialOrder new_order, const BigInt& p) const {
    if (new_order == order_) return *this;
    return from_terms(terms_, p, new_order);
}

FfPoly FfPoly::neg(const BigInt& p) const {
    FfPoly r(order_);
    r.terms_.reserve(terms_.size());
    for (const auto& t : terms_) {
        r.terms_.push_back(PolyTerm{t.mono, ff_neg(t.coeff, p)});
    }
    return r;
}

FfPoly FfPoly::scale(const BigInt& factor, const BigInt& p) const {
    BigInt f = ff_norm(factor, p);
    if (f.is_zero() || terms_.empty()) return zero(order_);
    if (f.is_one()) return *this;
    FfPoly r(order_);
    r.terms_.reserve(terms_.size());
    for (const auto& t : terms_) {
        BigInt c = ff_mul(t.coeff, f, p);
        if (!c.is_zero()) r.terms_.push_back(PolyTerm{t.mono, std::move(c)});
    }
    return r;
}

FfPoly FfPoly::mul_monomial(const Monomial& m, const BigInt& factor, const BigInt& p) const {
    BigInt f = ff_norm(factor, p);
    if (f.is_zero() || terms_.empty()) return zero(order_);
    if (m.is_one()) return scale(f, p);
    FfPoly r(order_);
    r.terms_.reserve(terms_.size());
    for (const auto& t : terms_) {
        BigInt c = ff_mul(t.coeff, f, p);
        if (!c.is_zero()) r.terms_.push_back(PolyTerm{Monomial::mul(t.mono, m), std::move(c)});
    }
    return r;
}

FfPoly FfPoly::add(const FfPoly& o, const BigInt& p) const {
    FfPoly r(order_);
    r.terms_.reserve(terms_.size() + o.terms_.size());
    size_t i = 0;
    size_t j = 0;
    while (i < terms_.size() && j < o.terms_.size()) {
        int cmp = Monomial::compare(terms_[i].mono, o.terms_[j].mono, order_);
        if (cmp > 0) {
            r.terms_.push_back(terms_[i++]);
        } else if (cmp < 0) {
            r.terms_.push_back(o.terms_[j++]);
        } else {
            BigInt s = ff_add(terms_[i].coeff, o.terms_[j].coeff, p);
            if (!s.is_zero()) r.terms_.push_back(PolyTerm{terms_[i].mono, std::move(s)});
            ++i;
            ++j;
        }
    }
    while (i < terms_.size()) r.terms_.push_back(terms_[i++]);
    while (j < o.terms_.size()) r.terms_.push_back(o.terms_[j++]);
    return r;
}

FfPoly FfPoly::sub(const FfPoly& o, const BigInt& p) const {
    FfPoly r(order_);
    r.terms_.reserve(terms_.size() + o.terms_.size());
    size_t i = 0;
    size_t j = 0;
    while (i < terms_.size() && j < o.terms_.size()) {
        int cmp = Monomial::compare(terms_[i].mono, o.terms_[j].mono, order_);
        if (cmp > 0) {
            r.terms_.push_back(terms_[i++]);
        } else if (cmp < 0) {
            r.terms_.push_back(PolyTerm{o.terms_[j].mono, ff_neg(o.terms_[j].coeff, p)});
            ++j;
        } else {
            BigInt s = ff_sub(terms_[i].coeff, o.terms_[j].coeff, p);
            if (!s.is_zero()) r.terms_.push_back(PolyTerm{terms_[i].mono, std::move(s)});
            ++i;
            ++j;
        }
    }
    while (i < terms_.size()) r.terms_.push_back(terms_[i++]);
    while (j < o.terms_.size()) {
        r.terms_.push_back(PolyTerm{o.terms_[j].mono, ff_neg(o.terms_[j].coeff, p)});
        ++j;
    }
    return r;
}

std::optional<FfPoly> FfPoly::mul(const FfPoly& o, const BigInt& p, size_t max_terms) const {
    if (terms_.empty() || o.terms_.empty()) return zero(order_);
    if (is_const()) return o.scale(terms_[0].coeff, p);
    if (o.is_const()) return scale(o.terms_[0].coeff, p);
    if (max_terms > 0 && terms_.size() * o.terms_.size() > max_terms * 4) {
        return std::nullopt;
    }
    std::vector<PolyTerm> prod;
    prod.reserve(terms_.size() * o.terms_.size());
    for (const auto& a : terms_) {
        for (const auto& b : o.terms_) {
            BigInt c = ff_mul(a.coeff, b.coeff, p);
            if (!c.is_zero()) {
                prod.push_back(PolyTerm{Monomial::mul(a.mono, b.mono), std::move(c)});
            }
        }
    }
    FfPoly res = from_terms(std::move(prod), p, order_);
    if (max_terms > 0 && res.num_terms() > max_terms) return std::nullopt;
    return res;
}

void FfPoly::collect_vars(std::vector<uint32_t>& out) const {
    out.clear();
    for (const auto& t : terms_) {
        for (const auto& [v, e] : t.mono.exps) {
            (void)e;
            out.push_back(v);
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
}

std::optional<uint32_t> FfPoly::single_var() const noexcept {
    std::optional<uint32_t> found;
    for (const auto& t : terms_) {
        for (const auto& [v, e] : t.mono.exps) {
            (void)e;
            if (!found) found = v;
            else if (*found != v) return std::nullopt;
        }
    }
    return found;
}

bool FfPoly::is_linear_in_var(uint32_t var, BigInt& coeff_out, FfPoly& rest_out, const BigInt& p) const {
    bool seen = false;
    std::vector<PolyTerm> rest_terms;
    rest_terms.reserve(terms_.size());
    for (const auto& t : terms_) {
        uint64_t d = t.mono.deg_of(var);
        if (d == 0) {
            rest_terms.push_back(t);
        } else if (d == 1 && t.mono.exps.size() == 1) {
            if (seen) return false;
            seen = true;
            coeff_out = t.coeff;
        } else {
            return false;
        }
    }
    if (!seen || coeff_out.is_zero()) return false;
    rest_out = from_terms(std::move(rest_terms), p, order_);
    return true;
}

std::optional<BigInt> FfPoly::eval(const std::unordered_map<uint32_t, BigInt>& env, const BigInt& p) const {
    BigInt acc = BigInt::zero();
    for (const auto& t : terms_) {
        BigInt term_val = t.coeff;
        for (const auto& [v, e] : t.mono.exps) {
            auto it = env.find(v);
            if (it == env.end()) return std::nullopt;
            BigInt pw = ff_pow(it->second, BigInt(e), p);
            term_val = ff_mul(term_val, pw, p);
        }
        acc = ff_add(acc, term_val, p);
    }
    return acc;
}

FfPoly FfPoly::substitute_const(uint32_t var, const BigInt& val, const BigInt& p) const {
    BigInt nv = ff_norm(val, p);
    std::vector<PolyTerm> out;
    out.reserve(terms_.size());
    for (const auto& t : terms_) {
        uint64_t d = t.mono.deg_of(var);
        if (d == 0) {
            out.push_back(t);
            continue;
        }
        if (nv.is_zero()) continue;
        BigInt factor = ff_pow(nv, BigInt(d), p);
        BigInt c = ff_mul(t.coeff, factor, p);
        if (c.is_zero()) continue;
        Monomial m;
        m.exps.reserve(t.mono.exps.size() - 1);
        for (const auto& [v, e] : t.mono.exps) {
            if (v != var) m.exps.emplace_back(v, e);
        }
        out.push_back(PolyTerm{std::move(m), std::move(c)});
    }
    return from_terms(std::move(out), p, order_);
}

std::optional<FfPoly> FfPoly::substitute_poly(uint32_t var, const FfPoly& repl, const BigInt& p,
                                              size_t max_terms) const {
    if (max_deg_of(var) == 0) return *this;
    if (repl.is_const()) return substitute_const(var, repl.const_val(), p);

    FfPoly acc = zero(order_);
    for (const auto& t : terms_) {
        uint64_t d = t.mono.deg_of(var);
        if (d == 0) {
            FfPoly single(order_);
            single.terms_.push_back(t);
            acc = acc.add(single, p);
        } else {
            Monomial rest_m;
            rest_m.exps.reserve(t.mono.exps.size() - 1);
            for (const auto& [v, e] : t.mono.exps) {
                if (v != var) rest_m.exps.emplace_back(v, e);
            }
            // Binary exponentiation of repl^d
            FfPoly pw = constant(BigInt::one(), p, order_);
            FfPoly base = repl;
            uint64_t e = d;
            while (e > 0) {
                if (e & 1u) {
                    auto nxt = pw.mul(base, p, max_terms);
                    if (!nxt) return std::nullopt;
                    pw = std::move(*nxt);
                }
                e >>= 1u;
                if (e > 0) {
                    auto sq = base.mul(base, p, max_terms);
                    if (!sq) return std::nullopt;
                    base = std::move(*sq);
                }
            }
            acc = acc.add(pw.mul_monomial(rest_m, t.coeff, p), p);
        }
        if (max_terms > 0 && acc.num_terms() > max_terms) return std::nullopt;
    }
    return acc;
}

FfUniPoly FfPoly::to_univariate(uint32_t var) const {
    if (terms_.empty()) return FfUniPoly::zero();
    uint64_t max_d = 0;
    for (const auto& t : terms_) {
        uint64_t d = t.mono.deg_of(var);
        max_d = std::max(max_d, d);
    }
    if (max_d > static_cast<uint64_t>(std::numeric_limits<int>::max() / 4)) {
        throw SMTLIBException("Univariate degree too large for finite field solver");
    }
    std::vector<BigInt> coeffs(static_cast<size_t>(max_d) + 1, BigInt::zero());
    for (const auto& t : terms_) {
        uint64_t d = t.mono.deg_of(var);
        coeffs[static_cast<size_t>(d)] = t.coeff;
    }
    // Coefficients are already normalized mod p
    FfUniPoly u;
    u = FfUniPoly(std::move(coeffs), BigInt::zero());
    return u;
}

std::string FfPoly::canonical_key() const {
    if (terms_.empty()) return "0";
    std::string out;
    for (size_t i = 0; i < terms_.size(); ++i) {
        if (i > 0) out.push_back('+');
        out.append(terms_[i].coeff.to_string());
        if (!terms_[i].mono.is_one()) {
            out.push_back('*');
            out.append(terms_[i].mono.to_string());
        }
    }
    return out;
}

// === FfUniPoly ===

FfUniPoly::FfUniPoly(std::vector<BigInt> c, const BigInt& p) : coeffs_(std::move(c)) {
    if (!p.is_zero()) {
        for (BigInt& v : coeffs_) v = ff_norm(v, p);
    }
    trim();
}

void FfUniPoly::trim() noexcept {
    while (!coeffs_.empty() && coeffs_.back().is_zero()) coeffs_.pop_back();
}

FfUniPoly FfUniPoly::constant(const BigInt& c, const BigInt& p) {
    BigInt nc = ff_norm(c, p);
    if (nc.is_zero()) return zero();
    FfUniPoly u;
    u.coeffs_.push_back(std::move(nc));
    return u;
}

FfUniPoly FfUniPoly::x_poly(const BigInt& p) {
    (void)p;
    FfUniPoly u;
    u.coeffs_.push_back(BigInt::zero());
    u.coeffs_.push_back(BigInt::one());
    return u;
}

void FfUniPoly::make_monic(const BigInt& p) {
    if (coeffs_.empty() || coeffs_.back().is_one()) return;
    BigInt inv;
    if (!ff_try_inv(coeffs_.back(), p, inv)) {
        throw SMTLIBException("Cannot invert zero leading coefficient in univariate poly");
    }
    for (BigInt& c : coeffs_) c = ff_mul(c, inv, p);
}

BigInt FfUniPoly::eval(const BigInt& x, const BigInt& p) const {
    BigInt acc = BigInt::zero();
    BigInt nx = ff_norm(x, p);
    for (size_t i = coeffs_.size(); i > 0; --i) {
        acc = ff_add(ff_mul(acc, nx, p), coeffs_[i - 1], p);
    }
    return acc;
}

FfUniPoly FfUniPoly::add(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p) {
    size_t n = std::max(a.coeffs_.size(), b.coeffs_.size());
    std::vector<BigInt> r(n, BigInt::zero());
    for (size_t i = 0; i < n; ++i) {
        if (i < a.coeffs_.size() && i < b.coeffs_.size()) r[i] = ff_add(a.coeffs_[i], b.coeffs_[i], p);
        else if (i < a.coeffs_.size()) r[i] = a.coeffs_[i];
        else r[i] = b.coeffs_[i];
    }
    FfUniPoly out;
    out.coeffs_ = std::move(r);
    out.trim();
    return out;
}

FfUniPoly FfUniPoly::sub(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p) {
    size_t n = std::max(a.coeffs_.size(), b.coeffs_.size());
    std::vector<BigInt> r(n, BigInt::zero());
    for (size_t i = 0; i < n; ++i) {
        if (i < a.coeffs_.size() && i < b.coeffs_.size()) r[i] = ff_sub(a.coeffs_[i], b.coeffs_[i], p);
        else if (i < a.coeffs_.size()) r[i] = a.coeffs_[i];
        else r[i] = ff_neg(b.coeffs_[i], p);
    }
    FfUniPoly out;
    out.coeffs_ = std::move(r);
    out.trim();
    return out;
}

FfUniPoly FfUniPoly::mul(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p) {
    if (a.is_zero() || b.is_zero()) return zero();
    std::vector<BigInt> r(a.coeffs_.size() + b.coeffs_.size() - 1, BigInt::zero());
    for (size_t i = 0; i < a.coeffs_.size(); ++i) {
        if (a.coeffs_[i].is_zero()) continue;
        for (size_t j = 0; j < b.coeffs_.size(); ++j) {
            if (b.coeffs_[j].is_zero()) continue;
            r[i + j] = ff_add(r[i + j], ff_mul(a.coeffs_[i], b.coeffs_[j], p), p);
        }
    }
    FfUniPoly out;
    out.coeffs_ = std::move(r);
    out.trim();
    return out;
}

std::pair<FfUniPoly, FfUniPoly> FfUniPoly::divmod(const FfUniPoly& a, const FfUniPoly& b, const BigInt& p) {
    if (b.is_zero()) throw SMTLIBException("Division by zero polynomial in finite field");
    int da = a.deg();
    int db = b.deg();
    if (da < db) return {zero(), a};
    BigInt inv_lb;
    if (!ff_try_inv(b.coeffs_.back(), p, inv_lb)) {
        throw SMTLIBException("Non-invertible divisor leading coeff");
    }
    std::vector<BigInt> rem = a.coeffs_;
    std::vector<BigInt> quot(static_cast<size_t>(da - db + 1), BigInt::zero());
    for (int i = da; i >= db; --i) {
        if (rem[static_cast<size_t>(i)].is_zero()) continue;
        BigInt q = ff_mul(rem[static_cast<size_t>(i)], inv_lb, p);
        quot[static_cast<size_t>(i - db)] = q;
        for (int j = 0; j <= db; ++j) {
            size_t idx = static_cast<size_t>(i - db + j);
            rem[idx] = ff_sub(rem[idx], ff_mul(q, b.coeffs_[static_cast<size_t>(j)], p), p);
        }
    }
    FfUniPoly fq, fr;
    fq.coeffs_ = std::move(quot);
    fq.trim();
    fr.coeffs_ = std::move(rem);
    fr.trim();
    return {std::move(fq), std::move(fr)};
}

FfUniPoly FfUniPoly::gcd(FfUniPoly a, FfUniPoly b, const BigInt& p) {
    while (!b.is_zero()) {
        auto [q, r] = divmod(a, b, p);
        (void)q;
        a = std::move(b);
        b = std::move(r);
    }
    a.make_monic(p);
    return a;
}

FfUniPoly FfUniPoly::pow_mod(FfUniPoly base, const BigInt& exp, const FfUniPoly& mod, const BigInt& p) {
    FfUniPoly res = constant(BigInt::one(), p);
    base = divmod(base, mod, p).second;
    if (exp.is_zero()) return res;
    size_t nbits = mpz_sizeinbase(exp.raw(), 2);
    for (size_t i = 0; i < nbits; ++i) {
        if (exp.test_bit(i)) {
            res = divmod(mul(res, base, p), mod, p).second;
        }
        if (i + 1 < nbits) {
            base = divmod(mul(base, base, p), mod, p).second;
        }
    }
    return res;
}

namespace {

BigInt random_mod_p(const BigInt& p, std::mt19937_64& rng) {
    size_t nbits = mpz_sizeinbase(p.raw(), 2);
    size_t nlimbs = (nbits + 63) / 64;
    BigInt r = BigInt::zero();
    for (size_t i = 0; i < nlimbs; ++i) {
        uint64_t w = rng();
        r = (r << 64) + BigInt(w);
    }
    return ff_norm(r, p);
}

} // namespace

std::vector<BigInt> FfUniPoly::distinct_roots(const FfUniPoly& g_in,
                                              const BigInt& p,
                                              std::mt19937_64& rng,
                                              size_t max_roots,
                                              bool& truncated,
                                              TerminationRequest* term_req) {
    truncated = false;
    if (g_in.is_zero() || g_in.deg() <= 0) return {};

    FfUniPoly g = g_in;
    g.make_monic(p);

    if (g.deg() == 1) {
        return {ff_neg(g.coeffs_[0], p)};
    }

    // Small field direct enumeration (handles p == 2 cleanly as well as tiny odd primes).
    if (p <= BigInt(11)) {
        uint64_t pv = p.to_u64();
        std::vector<BigInt> roots;
        for (uint64_t v = 0; v < pv; ++v) {
            BigInt bv(v);
            if (g.eval(bv, p).is_zero()) roots.push_back(std::move(bv));
        }
        return roots;
    }

    // Step 1: r = gcd(g, x^p - x) is square-free and splits into all linear F_p factors.
    FfUniPoly xp = pow_mod(x_poly(p), p, g, p);
    FfUniPoly xpx = sub(xp, x_poly(p), p);
    FfUniPoly r = gcd(g, xpx, p);
    if (r.deg() <= 0) return {};
    if (static_cast<size_t>(r.deg()) > max_roots) {
        truncated = true;
        return {};
    }

    // Step 2: Cantor-Zassenhaus splitting over odd prime F_p.
    BigInt half_pm1;
    {
        BigInt pm1 = p - BigInt::one();
        mpz_fdiv_q_2exp(half_pm1.raw(), pm1.raw(), 1);
    }
    FfUniPoly one_poly = constant(BigInt::one(), p);

    std::vector<BigInt> roots;
    std::vector<FfUniPoly> stk;
    stk.push_back(std::move(r));

    while (!stk.empty()) {
        if (term_req && term_req->is_termination_requested()) {
            truncated = true;
            return {};
        }
        FfUniPoly cur = std::move(stk.back());
        stk.pop_back();
        if (cur.deg() <= 0) continue;
        if (cur.deg() == 1) {
            roots.push_back(ff_neg(cur.coeffs_[0], p));
            continue;
        }
        bool split = false;
        for (int attempt = 0; attempt < 256; ++attempt) {
            if (term_req && term_req->is_termination_requested()) {
                truncated = true;
                return {};
            }
            BigInt a = (attempt < 4) ? ff_norm(BigInt(attempt), p) : random_mod_p(p, rng);
            BigInt neg_a = ff_neg(a, p);
            if (cur.eval(neg_a, p).is_zero()) {
                std::vector<BigInt> lin_c = {a, BigInt::one()};
                FfUniPoly lin(std::move(lin_c), p);
                FfUniPoly q = divmod(cur, lin, p).first;
                roots.push_back(std::move(neg_a));
                stk.push_back(std::move(q));
                split = true;
                break;
            }
            std::vector<BigInt> shift_c = {a, BigInt::one()};
            FfUniPoly shift(std::move(shift_c), p);
            FfUniPoly h = sub(pow_mod(shift, half_pm1, cur, p), one_poly, p);
            FfUniPoly d = gcd(cur, h, p);
            if (d.deg() > 0 && d.deg() < cur.deg()) {
                FfUniPoly q = divmod(cur, d, p).first;
                stk.push_back(std::move(d));
                stk.push_back(std::move(q));
                split = true;
                break;
            }
        }
        if (!split) {
            truncated = true;
            return {};
        }
    }

    std::sort(roots.begin(), roots.end());
    roots.erase(std::unique(roots.begin(), roots.end()), roots.end());
    return roots;
}

// === ReasonSet ===

ReasonSet ReasonSet::merge(const ReasonSet& a, const ReasonSet& b, size_t max_entries) {
    if (a.all || b.all) return ReasonSet{{}, true};
    ReasonSet r;
    r.ids.reserve(a.ids.size() + b.ids.size());
    size_t i = 0;
    size_t j = 0;
    while (i < a.ids.size() && j < b.ids.size()) {
        if (a.ids[i] == b.ids[j]) {
            r.ids.push_back(a.ids[i]);
            ++i;
            ++j;
        } else if (a.ids[i] < b.ids[j]) {
            r.ids.push_back(a.ids[i++]);
        } else {
            r.ids.push_back(b.ids[j++]);
        }
        if (max_entries > 0 && r.ids.size() > max_entries) {
            return ReasonSet{{}, true};
        }
    }
    while (i < a.ids.size()) {
        r.ids.push_back(a.ids[i++]);
        if (max_entries > 0 && r.ids.size() > max_entries) return ReasonSet{{}, true};
    }
    while (j < b.ids.size()) {
        r.ids.push_back(b.ids[j++]);
        if (max_entries > 0 && r.ids.size() > max_entries) return ReasonSet{{}, true};
    }
    return r;
}

// === Bounded Buchberger Grobner Basis ===

namespace {

bool reduce_full(const FfPoly& input,
                 const ReasonSet& input_reasons,
                 const std::vector<TaggedPoly>& basis,
                 const std::vector<bool>& active,
                 const BigInt& p,
                 const GbConfig& cfg,
                 FfPoly& out_poly,
                 ReasonSet& out_reasons,
                 bool& hit_limit) {
    hit_limit = false;
    FfPoly rem = input;
    ReasonSet reasons = input_reasons;
    std::vector<PolyTerm> final_terms;
    MonomialOrder order = input.order();
    size_t steps = 0;
    const size_t max_steps = cfg.max_terms * 4 + 64;

    while (!rem.is_zero()) {
        if (++steps > max_steps || rem.num_terms() > cfg.max_terms) {
            hit_limit = true;
            return false;
        }
        const Monomial& lt_m = rem.lm();
        bool reduced = false;
        for (size_t i = 0; i < basis.size(); ++i) {
            if (!active[i] || basis[i].poly.is_zero()) continue;
            if (Monomial::divides(basis[i].poly.lm(), lt_m)) {
                Monomial qm = Monomial::quotient(lt_m, basis[i].poly.lm());
                BigInt q_coeff = rem.lc(); // basis[i] is monic
                FfPoly sub = basis[i].poly.mul_monomial(qm, q_coeff, p);
                rem = rem.sub(sub, p);
                reasons = ReasonSet::merge(reasons, basis[i].reasons, cfg.max_reason_entries);
                reduced = true;
                break;
            }
        }
        if (!reduced) {
            final_terms.push_back(rem.terms()[0]);
            FfPoly head(order);
            head = FfPoly::from_terms({rem.terms()[0]}, p, order);
            rem = rem.sub(head, p);
        }
    }

    out_poly = FfPoly::from_terms(std::move(final_terms), p, order);
    out_reasons = std::move(reasons);
    return !out_poly.is_zero();
}

struct CritPair {
    size_t i = 0;
    size_t j = 0;
    uint64_t sugar = 0;
    uint64_t lcm_deg = 0;
    Monomial lcm;

    bool operator>(const CritPair& o) const noexcept {
        if (sugar != o.sugar) return sugar > o.sugar;
        if (lcm_deg != o.lcm_deg) return lcm_deg > o.lcm_deg;
        if (i != o.i) return i > o.i;
        return j > o.j;
    }
};

} // namespace

GbResult compute_groebner_basis(const std::vector<TaggedPoly>& gens,
                                const BigInt& p,
                                MonomialOrder order,
                                const GbConfig& cfg,
                                TerminationRequest* term_req) {
    GbResult res;
    std::vector<TaggedPoly> basis;
    std::vector<bool> active;
    std::vector<std::vector<bool>> done;

    // Normalize generators into basis
    std::vector<TaggedPoly> ordered_gens;
    ordered_gens.reserve(gens.size());
    for (const auto& g : gens) {
        if (g.poly.is_zero()) continue;
        FfPoly np = g.poly.reordered(order, p);
        if (np.is_nonzero_const()) {
            res.status = GbStatus::UNSAT;
            res.unsat_reasons = g.reasons;
            return res;
        }
        np.make_monic(p);
        ordered_gens.push_back(TaggedPoly{std::move(np), g.reasons, g.poly.total_deg()});
    }
    std::sort(ordered_gens.begin(), ordered_gens.end(), [order](const TaggedPoly& a, const TaggedPoly& b) {
        return Monomial::compare(a.poly.lm(), b.poly.lm(), order) < 0;
    });

    std::priority_queue<CritPair, std::vector<CritPair>, std::greater<CritPair>> pq;

    auto add_basis_poly = [&](FfPoly np, ReasonSet nr, uint64_t sugar) -> bool {
        if (np.is_zero()) return false;
        if (np.is_nonzero_const()) {
            res.status = GbStatus::UNSAT;
            res.unsat_reasons = std::move(nr);
            return true;
        }
        np.make_monic(p);
        size_t idx = basis.size();
        basis.push_back(TaggedPoly{std::move(np), std::move(nr), sugar});
        active.push_back(true);
        done.emplace_back(idx, false);
        for (size_t i = 0; i < idx; ++i) {
            if (!active[i]) {
                done[idx][i] = true;
                continue;
            }
            // Buchberger product criterion: coprime leading monomials always reduce to 0.
            if (Monomial::coprime(basis[i].poly.lm(), basis[idx].poly.lm())) {
                done[idx][i] = true;
                continue;
            }
            Monomial l = Monomial::lcm(basis[i].poly.lm(), basis[idx].poly.lm());
            uint64_t ld = l.total_deg();
            uint64_t si = (basis[i].sugar >= basis[i].poly.lm().total_deg())
                              ? (basis[i].sugar - basis[i].poly.lm().total_deg())
                              : 0;
            uint64_t sj = (basis[idx].sugar >= basis[idx].poly.lm().total_deg())
                              ? (basis[idx].sugar - basis[idx].poly.lm().total_deg())
                              : 0;
            uint64_t psugar = std::max(si, sj) + ld;
            pq.push(CritPair{i, idx, psugar, ld, std::move(l)});
        }
        return false;
    };

    for (auto& g : ordered_gens) {
        if (term_req && term_req->is_termination_requested()) {
            res.status = GbStatus::LIMIT;
            return res;
        }
        FfPoly red;
        ReasonSet rreasons;
        bool hit_limit = false;
        if (reduce_full(g.poly, g.reasons, basis, active, p, cfg, red, rreasons, hit_limit)) {
            if (add_basis_poly(std::move(red), std::move(rreasons), g.sugar)) {
                return res;
            }
        } else if (hit_limit) {
            res.status = GbStatus::LIMIT;
            return res;
        }
        if (basis.size() > cfg.max_basis) {
            res.status = GbStatus::LIMIT;
            return res;
        }
    }

    auto pair_done = [&](size_t a, size_t b) -> bool {
        if (a == b) return true;
        if (a < b) std::swap(a, b);
        return done[a][b];
    };

    size_t iters = 0;
    while (!pq.empty()) {
        if (term_req && term_req->is_termination_requested()) {
            res.status = GbStatus::LIMIT;
            return res;
        }
        if (++iters > cfg.max_iterations || basis.size() > cfg.max_basis) {
            res.status = GbStatus::LIMIT;
            return res;
        }
        CritPair cp = std::move(const_cast<CritPair&>(pq.top()));
        pq.pop();
        done[cp.j][cp.i] = true;

        if (!active[cp.i] || !active[cp.j]) continue;

        // Buchberger chain (second) criterion.
        bool skip_chain = false;
        for (size_t k = 0; k < basis.size(); ++k) {
            if (k == cp.i || k == cp.j || !active[k]) continue;
            if (Monomial::divides(basis[k].poly.lm(), cp.lcm) &&
                pair_done(cp.i, k) && pair_done(cp.j, k)) {
                skip_chain = true;
                break;
            }
        }
        if (skip_chain) continue;

        if (cp.lcm_deg > cfg.max_degree) {
            res.status = GbStatus::LIMIT;
            return res;
        }

        // Compute S-polynomial S(f_i, f_j) (both monic).
        const auto& fi = basis[cp.i];
        const auto& fj = basis[cp.j];
        Monomial qi = Monomial::quotient(cp.lcm, fi.poly.lm());
        Monomial qj = Monomial::quotient(cp.lcm, fj.poly.lm());
        FfPoly sp = fi.poly.mul_monomial(qi, BigInt::one(), p)
                        .sub(fj.poly.mul_monomial(qj, BigInt::one(), p), p);
        if (sp.is_zero()) continue;
        ReasonSet sr = ReasonSet::merge(fi.reasons, fj.reasons, cfg.max_reason_entries);

        FfPoly red;
        ReasonSet rreasons;
        bool hit_limit = false;
        if (reduce_full(sp, sr, basis, active, p, cfg, red, rreasons, hit_limit)) {
            if (red.total_deg() > cfg.max_degree) {
                res.status = GbStatus::LIMIT;
                return res;
            }
            if (add_basis_poly(std::move(red), std::move(rreasons), cp.sugar)) {
                return res;
            }
        } else if (hit_limit) {
            res.status = GbStatus::LIMIT;
            return res;
        }
    }

    // Interreduce the finished basis (drop redundant leading monomials, then tail-reduce).
    std::vector<size_t> keep;
    for (size_t i = 0; i < basis.size(); ++i) {
        if (!active[i]) continue;
        bool redundant = false;
        for (size_t j = 0; j < basis.size(); ++j) {
            if (i == j || !active[j]) continue;
            if (Monomial::divides(basis[j].poly.lm(), basis[i].poly.lm())) {
                if (basis[j].poly.lm() == basis[i].poly.lm()) {
                    if (j < i) { redundant = true; break; }
                } else {
                    redundant = true;
                    break;
                }
            }
        }
        if (!redundant) keep.push_back(i);
    }

    std::vector<TaggedPoly> reduced_basis;
    reduced_basis.reserve(keep.size());
    std::vector<bool> keep_active(keep.size(), true);
    for (size_t i : keep) {
        reduced_basis.push_back(basis[i]);
    }
    for (size_t i = 0; i < reduced_basis.size(); ++i) {
        keep_active[i] = false;
        FfPoly red;
        ReasonSet rr;
        bool hit_limit = false;
        if (reduce_full(reduced_basis[i].poly, reduced_basis[i].reasons,
                        reduced_basis, keep_active, p, cfg, red, rr, hit_limit)) {
            if (red.is_nonzero_const()) {
                res.status = GbStatus::UNSAT;
                res.unsat_reasons = std::move(rr);
                return res;
            }
            red.make_monic(p);
            reduced_basis[i].poly = std::move(red);
            reduced_basis[i].reasons = std::move(rr);
            keep_active[i] = true;
        } else if (hit_limit) {
            keep_active[i] = true;
        }
    }

    for (size_t i = 0; i < reduced_basis.size(); ++i) {
        if (keep_active[i]) res.basis.push_back(std::move(reduced_basis[i]));
    }
    std::sort(res.basis.begin(), res.basis.end(), [order](const TaggedPoly& a, const TaggedPoly& b) {
        return Monomial::compare(a.poly.lm(), b.poly.lm(), order) < 0;
    });
    res.status = GbStatus::OK;
    return res;
}

} // namespace helix::ff
