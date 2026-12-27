#include "mcsat/ff_poly.hpp"

#include <gmp.h>

#include <algorithm>
#include <cassert>
#include <limits>
#include <unordered_set>

namespace helix::mcsat {

namespace {

inline uint64_t next_xorshift(uint64_t& state) noexcept {
    if (state == 0) state = 0x9e3779b97f4a7c15ULL;
    uint64_t x = state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

BigInt random_in_field(const BigInt& p, uint64_t& rng) {
    const size_t bits = mpz_sizeinbase(p.raw(), 2);
    const size_t words = (bits + 63) / 64 + 1;
    BigInt acc = BigInt::zero();
    for (size_t i = 0; i < words; ++i) {
        mpz_mul_2exp(acc.raw(), acc.raw(), 64);
        const uint64_t w = next_xorshift(rng);
        BigInt wb(w);
        acc += wb;
    }
    return ff_norm(acc, p);
}

// Recursive univariate polynomial in a distinguished variable `top_var`,
// with multivariate CanonicalPoly coefficients in the remaining variables (over F_p).
struct FfRecPoly {
    std::vector<CanonicalPoly> coeffs; // coeffs[k] is coeff of top_var^k

    bool is_zero() const noexcept { return coeffs.empty(); }
    size_t degree() const noexcept { return coeffs.empty() ? 0u : coeffs.size() - 1u; }
    const CanonicalPoly& lc() const noexcept { return coeffs.back(); }

    void trim() {
        while (!coeffs.empty() && coeffs.back().is_zero()) {
            coeffs.pop_back();
        }
    }

    size_t total_monomials() const noexcept {
        size_t n = 0;
        for (const auto& c : coeffs) n += c.terms.size();
        return n;
    }
};

FfRecPoly to_rec_poly(const CanonicalPoly& poly, TermId top_var, const BigInt& p) {
    top_var = unsigned_term(top_var);
    FfRecPoly r;
    for (const auto& m : poly.terms) {
        BigInt c = ff_norm(m.coeff, p);
        if (c.is_zero()) continue;
        uint32_t deg = 0;
        std::vector<std::pair<TermId, uint32_t>> rest;
        rest.reserve(m.vars.size());
        for (const auto& [v, e] : m.vars) {
            if (v == top_var) deg = e;
            else rest.emplace_back(v, e);
        }
        if (deg >= r.coeffs.size()) r.coeffs.resize(deg + 1);
        r.coeffs[deg].terms.push_back(Monomial{std::move(c), std::move(rest)});
    }
    for (auto& c : r.coeffs) ff_poly_canonicalize(c, p);
    r.trim();
    return r;
}

FfRecPoly rec_red(const FfRecPoly& a) {
    FfRecPoly r = a;
    if (!r.coeffs.empty()) {
        r.coeffs.pop_back();
        r.trim();
    }
    return r;
}

FfRecPoly rec_scale(const FfRecPoly& a, const CanonicalPoly& s, const BigInt& p) {
    if (a.is_zero() || s.is_zero()) return {};
    FfRecPoly r;
    r.coeffs.resize(a.coeffs.size());
    for (size_t i = 0; i < a.coeffs.size(); ++i) {
        if (!a.coeffs[i].is_zero()) {
            r.coeffs[i] = ff_poly_mul(a.coeffs[i], s, p);
        }
    }
    r.trim();
    return r;
}

FfRecPoly rec_mul(const FfRecPoly& a, const FfRecPoly& b, const BigInt& p) {
    if (a.is_zero() || b.is_zero()) return {};
    FfRecPoly r;
    r.coeffs.resize(a.coeffs.size() + b.coeffs.size() - 1);
    for (size_t i = 0; i < a.coeffs.size(); ++i) {
        if (a.coeffs[i].is_zero()) continue;
        for (size_t j = 0; j < b.coeffs.size(); ++j) {
            if (b.coeffs[j].is_zero()) continue;
            CanonicalPoly prod = ff_poly_mul(a.coeffs[i], b.coeffs[j], p);
            r.coeffs[i + j] = ff_poly_add(r.coeffs[i + j], prod, p);
        }
    }
    r.trim();
    return r;
}

// Sparse pseudo-division over F_p[other_vars][x]:
// Computes Q, R with deg(R) < deg(B) (or R == 0) such that:
//   lc(B)^k * A = Q * B + R  for some k <= deg(A) - deg(B) + 1.
// Returns false if intermediate monomial count exceeds `max_monos`.
bool rec_pdivrem(const FfRecPoly& a, const FfRecPoly& b, const BigInt& p,
                 size_t max_monos, FfRecPoly& out_q, FfRecPoly& out_r) {
    assert(!b.is_zero());
    out_q.coeffs.clear();
    out_r = a;
    if (a.is_zero() || a.degree() < b.degree()) return true;

    const size_t db = b.degree();
    const CanonicalPoly& lcb = b.lc();
    out_q.coeffs.resize(a.degree() - db + 1);

    while (!out_r.is_zero() && out_r.degree() >= db) {
        const size_t dr = out_r.degree();
        const size_t shift = dr - db;
        const CanonicalPoly lcr = out_r.lc();

        // Scale existing Q and R by lcb, then subtract lcr * x^shift * B.
        out_q = rec_scale(out_q, lcb, p);
        if (shift >= out_q.coeffs.size()) out_q.coeffs.resize(shift + 1);
        out_q.coeffs[shift] = ff_poly_add(out_q.coeffs[shift], lcr, p);

        // R := lcb * R - lcr * x^shift * B
        for (size_t i = 0; i < dr; ++i) {
            if (!out_r.coeffs[i].is_zero()) {
                out_r.coeffs[i] = ff_poly_mul(out_r.coeffs[i], lcb, p);
            }
        }
        out_r.coeffs[dr].terms.clear(); // leading term cancels identically!
        for (size_t j = 0; j < db; ++j) {
            if (b.coeffs[j].is_zero()) continue;
            CanonicalPoly sub_t = ff_poly_mul(lcr, b.coeffs[j], p);
            out_r.coeffs[j + shift] = ff_poly_sub(out_r.coeffs[j + shift], sub_t, p);
        }
        out_r.trim();
        if (out_r.total_monomials() > max_monos || out_q.total_monomials() > max_monos) {
            return false;
        }
    }
    out_q.trim();
    return true;
}

bool eval_poly_is_zero(const CanonicalPoly& poly, const BigInt& p, FfEvalVarFn get_var) {
    BigInt v;
    const bool ok = ff_poly_eval_full(poly, p, get_var, v);
    assert(ok);
    (void)ok;
    return v.is_zero();
}

void push_unique_poly(std::vector<CanonicalPoly>& vec,
                      std::unordered_set<size_t>& hashes,
                      CanonicalPoly poly,
                      const BigInt& p) {
    ff_poly_clean_zero(poly, p);
    if (poly.is_constant()) return;
    const size_t h = poly.hash();
    if (hashes.count(h) > 0) {
        for (const auto& existing : vec) {
            if (existing == poly) return;
        }
    }
    hashes.insert(h);
    vec.push_back(std::move(poly));
}

// Excludes the exact coefficient evaluation of `poly` (wrt `top_var`) under `get_var`:
// adds `(c_k - M(c_k)) == 0` for each non-constant coefficient `c_k` into `out_e_eq`.
void exclude_rec_coefficients(const FfRecPoly& rp, const BigInt& p, FfEvalVarFn get_var,
                              std::vector<CanonicalPoly>& out_e_eq,
                              std::unordered_set<size_t>& eq_hashes) {
    for (const CanonicalPoly& c : rp.coeffs) {
        if (c.is_constant()) continue;
        BigInt val;
        const bool ok = ff_poly_eval_full(c, p, get_var, val);
        assert(ok);
        (void)ok;
        CanonicalPoly diff = ff_poly_sub(c, ff_poly_from_const(val, p), p);
        push_unique_poly(out_e_eq, eq_hashes, std::move(diff), p);
    }
}

void exclude_point_assignment(TermId top_var, const BigInt& p,
                              const std::vector<CanonicalPoly>& eq_polys,
                              const std::vector<CanonicalPoly>& ne_polys,
                              FfEvalVarFn get_var,
                              std::vector<CanonicalPoly>& out_e_eq,
                              std::vector<CanonicalPoly>& out_e_ne) {
    out_e_eq.clear();
    out_e_ne.clear();
    std::vector<TermId> vars;
    for (const auto& fp : eq_polys) fp.collect_vars(vars);
    for (const auto& gp : ne_polys) gp.collect_vars(vars);
    std::sort(vars.begin(), vars.end());
    vars.erase(std::unique(vars.begin(), vars.end()), vars.end());

    std::unordered_set<size_t> eq_hashes;
    for (TermId v : vars) {
        if (v == top_var) continue;
        BigInt val;
        if (!get_var(v, val)) continue;
        CanonicalPoly lin = ff_poly_sub(CanonicalPoly::from_var(v), ff_poly_from_const(val, p), p);
        push_unique_poly(out_e_eq, eq_hashes, std::move(lin), p);
    }
}

} // namespace

// === Modular arithmetic over F_p ===

BigInt ff_norm(const BigInt& a, const BigInt& p) {
    BigInt r;
    mpz_mod(r.raw(), a.raw(), p.raw());
    return r;
}

BigInt ff_add(const BigInt& a, const BigInt& b, const BigInt& p) {
    BigInt r;
    mpz_add(r.raw(), a.raw(), b.raw());
    mpz_mod(r.raw(), r.raw(), p.raw());
    return r;
}

BigInt ff_sub(const BigInt& a, const BigInt& b, const BigInt& p) {
    BigInt r;
    mpz_sub(r.raw(), a.raw(), b.raw());
    mpz_mod(r.raw(), r.raw(), p.raw());
    return r;
}

BigInt ff_neg(const BigInt& a, const BigInt& p) {
    BigInt r = ff_norm(a, p);
    if (!r.is_zero()) {
        mpz_sub(r.raw(), p.raw(), r.raw());
    }
    return r;
}

BigInt ff_mul(const BigInt& a, const BigInt& b, const BigInt& p) {
    BigInt r;
    mpz_mul(r.raw(), a.raw(), b.raw());
    mpz_mod(r.raw(), r.raw(), p.raw());
    return r;
}

BigInt ff_inv(const BigInt& a, const BigInt& p) {
    BigInt r;
    const int ok = mpz_invert(r.raw(), a.raw(), p.raw());
    assert(ok != 0 && "ff_inv called on zero element modulo prime p");
    (void)ok;
    return r;
}

BigInt ff_pow(const BigInt& base, const BigInt& exp, const BigInt& p) {
    BigInt r;
    mpz_powm(r.raw(), base.raw(), exp.raw(), p.raw());
    return r;
}

// === Univariate FfUPoly over F_p[x] ===

FfUPoly FfUPoly::constant(const BigInt& c, const BigInt& p) {
    FfUPoly r;
    BigInt cn = ff_norm(c, p);
    if (!cn.is_zero()) r.coeffs.push_back(std::move(cn));
    return r;
}

FfUPoly FfUPoly::linear(const BigInt& a, const BigInt& b, const BigInt& p) {
    FfUPoly r;
    r.coeffs.push_back(ff_norm(b, p));
    r.coeffs.push_back(ff_norm(a, p));
    r.trim();
    return r;
}

void FfUPoly::trim() {
    while (!coeffs.empty() && coeffs.back().is_zero()) {
        coeffs.pop_back();
    }
}

void FfUPoly::make_monic(const BigInt& p) {
    trim();
    if (coeffs.empty()) return;
    if (coeffs.back().is_one()) return;
    const BigInt inv = ff_inv(coeffs.back(), p);
    for (auto& c : coeffs) {
        if (!c.is_zero()) c = ff_mul(c, inv, p);
    }
}

BigInt FfUPoly::eval(const BigInt& x, const BigInt& p) const {
    if (coeffs.empty()) return BigInt::zero();
    BigInt acc = coeffs.back();
    for (size_t i = coeffs.size() - 1; i-- > 0;) {
        mpz_mul(acc.raw(), acc.raw(), x.raw());
        mpz_add(acc.raw(), acc.raw(), coeffs[i].raw());
        mpz_mod(acc.raw(), acc.raw(), p.raw());
    }
    return acc;
}

FfUPoly FfUPoly::add(const FfUPoly& a, const FfUPoly& b, const BigInt& p) {
    FfUPoly r;
    const size_t n = std::max(a.coeffs.size(), b.coeffs.size());
    r.coeffs.resize(n, BigInt::zero());
    for (size_t i = 0; i < n; ++i) {
        if (i < a.coeffs.size() && i < b.coeffs.size()) {
            r.coeffs[i] = ff_add(a.coeffs[i], b.coeffs[i], p);
        } else if (i < a.coeffs.size()) {
            r.coeffs[i] = a.coeffs[i];
        } else {
            r.coeffs[i] = b.coeffs[i];
        }
    }
    r.trim();
    return r;
}

FfUPoly FfUPoly::sub(const FfUPoly& a, const FfUPoly& b, const BigInt& p) {
    FfUPoly r;
    const size_t n = std::max(a.coeffs.size(), b.coeffs.size());
    r.coeffs.resize(n, BigInt::zero());
    for (size_t i = 0; i < n; ++i) {
        if (i < a.coeffs.size() && i < b.coeffs.size()) {
            r.coeffs[i] = ff_sub(a.coeffs[i], b.coeffs[i], p);
        } else if (i < a.coeffs.size()) {
            r.coeffs[i] = a.coeffs[i];
        } else {
            r.coeffs[i] = ff_neg(b.coeffs[i], p);
        }
    }
    r.trim();
    return r;
}

FfUPoly FfUPoly::mul(const FfUPoly& a, const FfUPoly& b, const BigInt& p) {
    if (a.is_zero() || b.is_zero()) return zero();
    FfUPoly r;
    r.coeffs.resize(a.coeffs.size() + b.coeffs.size() - 1, BigInt::zero());
    BigInt tmp;
    for (size_t i = 0; i < a.coeffs.size(); ++i) {
        if (a.coeffs[i].is_zero()) continue;
        for (size_t j = 0; j < b.coeffs.size(); ++j) {
            if (b.coeffs[j].is_zero()) continue;
            mpz_mul(tmp.raw(), a.coeffs[i].raw(), b.coeffs[j].raw());
            mpz_add(r.coeffs[i + j].raw(), r.coeffs[i + j].raw(), tmp.raw());
        }
    }
    for (auto& c : r.coeffs) mpz_mod(c.raw(), c.raw(), p.raw());
    r.trim();
    return r;
}

FfUPoly FfUPoly::scale(const FfUPoly& a, const BigInt& c, const BigInt& p) {
    BigInt cn = ff_norm(c, p);
    if (cn.is_zero() || a.is_zero()) return zero();
    FfUPoly r = a;
    for (auto& x : r.coeffs) {
        if (!x.is_zero()) x = ff_mul(x, cn, p);
    }
    r.trim();
    return r;
}

void FfUPoly::div_rem(const FfUPoly& a, const FfUPoly& b, const BigInt& p,
                      FfUPoly& out_q, FfUPoly& out_r) {
    assert(!b.is_zero());
    out_q.coeffs.clear();
    out_r = a;
    if (a.is_zero() || a.degree() < b.degree()) return;

    const size_t db = b.degree();
    const BigInt inv_lcb = ff_inv(b.lc(), p);
    out_q.coeffs.assign(a.degree() - db + 1, BigInt::zero());
    BigInt tmp;

    while (!out_r.is_zero() && out_r.degree() >= db) {
        const size_t dr = out_r.degree();
        const size_t shift = dr - db;
        const BigInt factor = ff_mul(out_r.lc(), inv_lcb, p);
        out_q.coeffs[shift] = factor;
        out_r.coeffs[dr] = BigInt::zero();
        for (size_t j = 0; j < db; ++j) {
            if (b.coeffs[j].is_zero()) continue;
            mpz_mul(tmp.raw(), factor.raw(), b.coeffs[j].raw());
            mpz_sub(out_r.coeffs[j + shift].raw(), out_r.coeffs[j + shift].raw(), tmp.raw());
            mpz_mod(out_r.coeffs[j + shift].raw(), out_r.coeffs[j + shift].raw(), p.raw());
        }
        out_r.trim();
    }
    out_q.trim();
}

FfUPoly FfUPoly::mod(const FfUPoly& a, const FfUPoly& b, const BigInt& p) {
    FfUPoly q, r;
    div_rem(a, b, p, q, r);
    return r;
}

FfUPoly FfUPoly::gcd(FfUPoly a, FfUPoly b, const BigInt& p) {
    a.trim();
    b.trim();
    while (!b.is_zero()) {
        FfUPoly r = mod(a, b, p);
        a = std::move(b);
        b = std::move(r);
    }
    a.make_monic(p);
    return a;
}

FfUPoly FfUPoly::pow_mod(const FfUPoly& base, const BigInt& exp,
                         const FfUPoly& modulus, const BigInt& p) {
    assert(!modulus.is_zero());
    if (modulus.is_constant()) return zero();
    FfUPoly res = constant(BigInt::one(), p);
    FfUPoly cur = mod(base, modulus, p);
    const size_t nbits = mpz_sizeinbase(exp.raw(), 2);
    for (size_t bit = 0; bit < nbits; ++bit) {
        if (mpz_tstbit(exp.raw(), bit) != 0) {
            res = mod(mul(res, cur, p), modulus, p);
        }
        if (bit + 1 < nbits) {
            cur = mod(mul(cur, cur, p), modulus, p);
        }
    }
    return res;
}

void FfUPoly::find_roots(const FfUPoly& f_in, const BigInt& p,
                         std::vector<BigInt>& out_roots, uint64_t& rng_state) {
    out_roots.clear();
    if (f_in.is_zero() || f_in.is_constant()) return;

    // Fast path: degree 1 (a*x + b = 0 => x = -b * a^{-1} mod p).
    if (f_in.degree() == 1) {
        BigInt root = ff_mul(ff_neg(f_in.coeffs[0], p), ff_inv(f_in.coeffs[1], p), p);
        out_roots.push_back(std::move(root));
        return;
    }

    // Small prime fast path: direct evaluation for p <= 17.
    if (p <= BigInt(17)) {
        const int64_t pi = p.to_i64();
        for (int64_t v = 0; v < pi; ++v) {
            BigInt xv(v);
            if (f_in.eval(xv, p).is_zero()) {
                out_roots.push_back(std::move(xv));
            }
        }
        return;
    }

    FfUPoly f = f_in;
    f.make_monic(p);

    // Distinct-degree step: g = gcd(f, x^p - x) is the exact product of all distinct
    // linear factors (x - r) of f over F_p.
    FfUPoly x_poly = linear(BigInt::one(), BigInt::zero(), p);
    FfUPoly xp = pow_mod(x_poly, p, f, p);
    FfUPoly xp_minus_x = sub(xp, x_poly, p);
    FfUPoly g = gcd(f, xp_minus_x, p);
    if (g.degree() == 0) return;

    // Handle root 0 explicitly so Cantor-Zassenhaus only sees nonzero roots (or shifts).
    if (g.coeffs[0].is_zero()) {
        out_roots.push_back(BigInt::zero());
        g.coeffs.erase(g.coeffs.begin());
        g.trim();
        if (g.degree() == 0) return;
    }

    // Equal-degree splitting (Cantor-Zassenhaus) for p > 2.
    BigInt half_p_minus_1 = p - BigInt::one();
    mpz_tdiv_q_2exp(half_p_minus_1.raw(), half_p_minus_1.raw(), 1);
    const FfUPoly one_poly = constant(BigInt::one(), p);

    std::vector<FfUPoly> work;
    work.push_back(std::move(g));

    while (!work.empty()) {
        FfUPoly h = std::move(work.back());
        work.pop_back();
        if (h.degree() == 0) continue;
        if (h.degree() == 1) {
            out_roots.push_back(ff_neg(h.coeffs[0], p));
            continue;
        }

        // Split h using random a in F_p: d = gcd(h, (x + a)^{(p-1)/2} - 1).
        while (true) {
            BigInt a = random_in_field(p, rng_state);
            FfUPoly xa = linear(BigInt::one(), a, p);
            FfUPoly t = sub(pow_mod(xa, half_p_minus_1, h, p), one_poly, p);
            FfUPoly d = gcd(h, t, p);
            if (d.degree() > 0 && d.degree() < h.degree()) {
                FfUPoly q, rem;
                div_rem(h, d, p, q, rem);
                assert(rem.is_zero());
                q.make_monic(p);
                work.push_back(std::move(d));
                work.push_back(std::move(q));
                break;
            }
        }
    }

    std::sort(out_roots.begin(), out_roots.end());
    out_roots.erase(std::unique(out_roots.begin(), out_roots.end()), out_roots.end());
}

// === Multivariate CanonicalPoly over F_p ===

void ff_poly_canonicalize(CanonicalPoly& poly, const BigInt& p) {
    if (poly.terms.empty()) return;
    std::sort(poly.terms.begin(), poly.terms.end(), [](const Monomial& a, const Monomial& b) {
        return compare_power_products(a.vars, b.vars) < 0;
    });
    size_t out = 0;
    for (size_t i = 0; i < poly.terms.size(); ++i) {
        BigInt c = ff_norm(poly.terms[i].coeff, p);
        if (c.is_zero()) continue;
        if (out > 0 && poly.terms[out - 1].vars == poly.terms[i].vars) {
            poly.terms[out - 1].coeff = ff_add(poly.terms[out - 1].coeff, c, p);
            if (poly.terms[out - 1].coeff.is_zero()) --out;
        } else {
            if (out != i) poly.terms[out] = std::move(poly.terms[i]);
            poly.terms[out].coeff = std::move(c);
            ++out;
        }
    }
    poly.terms.resize(out);
}

void ff_poly_make_monic(CanonicalPoly& poly, const BigInt& p) {
    ff_poly_canonicalize(poly, p);
    if (poly.terms.empty() || poly.terms.front().coeff.is_one()) return;
    const BigInt inv = ff_inv(poly.terms.front().coeff, p);
    for (auto& m : poly.terms) {
        m.coeff = ff_mul(m.coeff, inv, p);
    }
}

void ff_poly_clean_zero(CanonicalPoly& poly, const BigInt& p) {
    ff_poly_canonicalize(poly, p);
    if (poly.terms.empty()) return;

    // Fermat's Little Theorem: x^p = x in F_p, so for e >= p, e -> 1 + (e - 1) % (p - 1).
    if (p <= BigInt(static_cast<uint64_t>(std::numeric_limits<uint32_t>::max()))) {
        const uint32_t pu = static_cast<uint32_t>(p.to_i64());
        if (pu >= 2) {
            bool changed = false;
            for (auto& m : poly.terms) {
                for (auto& [v, e] : m.vars) {
                    if (e >= pu) {
                        e = 1u + ((e - 1u) % (pu - 1u));
                        changed = true;
                    }
                }
            }
            if (changed) ff_poly_canonicalize(poly, p);
        }
    }

    // Single monomial c * prod x_i^{e_i} == 0 <=> prod x_i == 0 (in integral domain F_p).
    if (poly.terms.size() == 1 && !poly.terms[0].vars.empty()) {
        for (auto& [v, e] : poly.terms[0].vars) e = 1u;
    }

    ff_poly_make_monic(poly, p);
}

CanonicalPoly ff_poly_from_const(const BigInt& c, const BigInt& p) {
    CanonicalPoly r;
    BigInt cn = ff_norm(c, p);
    if (!cn.is_zero()) r.terms.push_back(Monomial{std::move(cn), {}});
    return r;
}

CanonicalPoly ff_poly_add(const CanonicalPoly& a, const CanonicalPoly& b, const BigInt& p) {
    CanonicalPoly r = CanonicalPoly::add(a, b);
    ff_poly_canonicalize(r, p);
    return r;
}

CanonicalPoly ff_poly_sub(const CanonicalPoly& a, const CanonicalPoly& b, const BigInt& p) {
    CanonicalPoly r = CanonicalPoly::sub(a, b);
    ff_poly_canonicalize(r, p);
    return r;
}

CanonicalPoly ff_poly_neg(const CanonicalPoly& a, const BigInt& p) {
    CanonicalPoly r = a;
    for (auto& m : r.terms) m.coeff = ff_neg(m.coeff, p);
    return r;
}

CanonicalPoly ff_poly_mul(const CanonicalPoly& a, const CanonicalPoly& b, const BigInt& p) {
    if (a.is_zero() || b.is_zero()) return CanonicalPoly::zero();
    CanonicalPoly r = CanonicalPoly::mul(a, b);
    ff_poly_canonicalize(r, p);
    return r;
}

CanonicalPoly ff_poly_scale(const CanonicalPoly& a, const BigInt& c, const BigInt& p) {
    BigInt cn = ff_norm(c, p);
    if (cn.is_zero() || a.is_zero()) return CanonicalPoly::zero();
    if (cn.is_one()) return a;
    CanonicalPoly r = a;
    for (auto& m : r.terms) m.coeff = ff_mul(m.coeff, cn, p);
    ff_poly_canonicalize(r, p);
    return r;
}

CanonicalPoly ff_poly_substitute_const(const CanonicalPoly& poly, TermId pos_var,
                                       const BigInt& const_val, const BigInt& p) {
    pos_var = unsigned_term(pos_var);
    const BigInt cv = ff_norm(const_val, p);
    CanonicalPoly res;
    res.terms.reserve(poly.terms.size());
    for (const auto& m : poly.terms) {
        BigInt c = ff_norm(m.coeff, p);
        std::vector<std::pair<TermId, uint32_t>> nvars;
        nvars.reserve(m.vars.size());
        bool vanished = false;
        for (const auto& [v, e] : m.vars) {
            if (v == pos_var) {
                if (cv.is_zero()) {
                    vanished = true;
                    break;
                }
                BigInt pw = ff_pow(cv, BigInt(static_cast<uint64_t>(e)), p);
                c = ff_mul(c, pw, p);
            } else {
                nvars.emplace_back(v, e);
            }
        }
        if (!vanished && !c.is_zero()) {
            res.terms.push_back(Monomial{std::move(c), std::move(nvars)});
        }
    }
    ff_poly_canonicalize(res, p);
    return res;
}

CanonicalPoly ff_poly_substitute_var(const CanonicalPoly& poly, TermId pos_var,
                                     TermId new_var, const BigInt& p) {
    CanonicalPoly res = poly.substitute_var(pos_var, new_var);
    ff_poly_canonicalize(res, p);
    return res;
}

bool ff_poly_eval_full(const CanonicalPoly& poly, const BigInt& p,
                       FfEvalVarFn get_var, BigInt& out_val) {
    BigInt sum = BigInt::zero();
    for (const auto& m : poly.terms) {
        BigInt term_v = ff_norm(m.coeff, p);
        if (term_v.is_zero()) continue;
        for (const auto& [v, e] : m.vars) {
            BigInt vv;
            if (!get_var(v, vv)) return false;
            if (vv.is_zero()) {
                term_v = BigInt::zero();
                break;
            }
            if (e == 1) {
                term_v = ff_mul(term_v, vv, p);
            } else {
                BigInt pw = ff_pow(vv, BigInt(static_cast<uint64_t>(e)), p);
                term_v = ff_mul(term_v, pw, p);
            }
        }
        sum = ff_add(sum, term_v, p);
    }
    out_val = std::move(sum);
    return true;
}

bool ff_poly_to_univariate(const CanonicalPoly& poly, TermId top_var, const BigInt& p,
                           FfEvalVarFn get_var, FfUPoly& out_upoly) {
    top_var = unsigned_term(top_var);
    out_upoly.coeffs.clear();
    for (const auto& m : poly.terms) {
        BigInt coeff = ff_norm(m.coeff, p);
        if (coeff.is_zero()) continue;
        uint32_t deg = 0;
        for (const auto& [v, e] : m.vars) {
            if (v == top_var) {
                deg = e;
            } else {
                BigInt vv;
                if (!get_var(v, vv)) return false;
                if (vv.is_zero()) {
                    coeff = BigInt::zero();
                    break;
                }
                if (e == 1) {
                    coeff = ff_mul(coeff, vv, p);
                } else {
                    BigInt pw = ff_pow(vv, BigInt(static_cast<uint64_t>(e)), p);
                    coeff = ff_mul(coeff, pw, p);
                }
            }
        }
        if (coeff.is_zero()) continue;
        if (deg >= out_upoly.coeffs.size()) {
            out_upoly.coeffs.resize(deg + 1, BigInt::zero());
        }
        out_upoly.coeffs[deg] = ff_add(out_upoly.coeffs[deg], coeff, p);
    }
    out_upoly.trim();
    return true;
}

// === Model-guided RegSer / Euclidean pseudo-division explanation over F_p ===

void ff_explain_conflict_polys(TermId top_var,
                               const BigInt& p,
                               const std::vector<CanonicalPoly>& eq_polys,
                               const std::vector<CanonicalPoly>& ne_polys,
                               FfEvalVarFn get_var,
                               std::vector<CanonicalPoly>& out_e_eq,
                               std::vector<CanonicalPoly>& out_e_ne) {
    out_e_eq.clear();
    out_e_ne.clear();
    top_var = unsigned_term(top_var);

    std::unordered_set<size_t> eq_hashes;
    std::unordered_set<size_t> ne_hashes;

    std::vector<FfRecPoly> F;
    std::vector<FfRecPoly> G;
    F.reserve(eq_polys.size());
    G.reserve(ne_polys.size());

    for (const auto& fp : eq_polys) {
        FfRecPoly rp = to_rec_poly(fp, top_var, p);
        if (rp.is_zero()) continue;
        if (rp.degree() == 0) {
            if (!eval_poly_is_zero(rp.coeffs[0], p, get_var)) {
                push_unique_poly(out_e_ne, ne_hashes, rp.coeffs[0], p);
                return;
            }
            continue;
        }
        F.push_back(std::move(rp));
    }
    for (const auto& gp : ne_polys) {
        FfRecPoly rp = to_rec_poly(gp, top_var, p);
        if (rp.is_zero()) return; // 0 != 0 is already contradictory!
        if (rp.degree() == 0) {
            if (eval_poly_is_zero(rp.coeffs[0], p, get_var)) {
                push_unique_poly(out_e_eq, eq_hashes, rp.coeffs[0], p);
                return;
            }
            continue;
        }
        G.push_back(std::move(rp));
    }

    static constexpr size_t kMaxSteps = 64;
    static constexpr size_t kMaxMonos = 256;
    bool resolved = false;

    for (size_t step = 0; step < kMaxSteps; ++step) {
        if (F.empty() && G.empty()) {
            break;
        }

        // 1. Reduce zero-in-M leading coefficients in F.
        bool reduced_lc = false;
        for (size_t i = 0; i < F.size(); ++i) {
            if (eval_poly_is_zero(F[i].lc(), p, get_var)) {
                push_unique_poly(out_e_eq, eq_hashes, F[i].lc(), p);
                FfRecPoly r = rec_red(F[i]);
                if (r.is_zero()) {
                    F.erase(F.begin() + static_cast<ptrdiff_t>(i));
                } else if (r.degree() == 0) {
                    if (!eval_poly_is_zero(r.coeffs[0], p, get_var)) {
                        push_unique_poly(out_e_ne, ne_hashes, r.coeffs[0], p);
                        resolved = true;
                        break;
                    }
                    F.erase(F.begin() + static_cast<ptrdiff_t>(i));
                } else {
                    F[i] = std::move(r);
                }
                reduced_lc = true;
                break;
            }
        }
        if (resolved) break;
        if (reduced_lc) continue;

        // 2. If |F| >= 2, eliminate top variable between two lowest-degree polynomials in F.
        if (F.size() >= 2) {
            std::sort(F.begin(), F.end(), [](const FfRecPoly& a, const FfRecPoly& b) {
                return a.degree() < b.degree();
            });
            // F[0] has smallest degree (p2), F[1] has next smallest (p1), deg(p1) >= deg(p2) >= 1.
            // Identity: lc(p2)^k * p1 = Q * p2 + R  =>  (p1 == 0 /\ p2 == 0) implies R == 0!
            FfRecPoly q_dummy, rem;
            if (!rec_pdivrem(F[1], F[0], p, kMaxMonos, q_dummy, rem)) {
                break;
            }
            F.erase(F.begin() + 1);
            if (rem.is_zero()) {
                continue;
            }
            if (rem.degree() == 0) {
                if (!eval_poly_is_zero(rem.coeffs[0], p, get_var)) {
                    push_unique_poly(out_e_ne, ne_hashes, rem.coeffs[0], p);
                    resolved = true;
                    break;
                }
                continue;
            }
            F.push_back(std::move(rem));
            continue;
        }

        // 3. Reduce zero-in-M leading coefficients in G.
        for (size_t i = 0; i < G.size(); ++i) {
            if (eval_poly_is_zero(G[i].lc(), p, get_var)) {
                push_unique_poly(out_e_eq, eq_hashes, G[i].lc(), p);
                FfRecPoly r = rec_red(G[i]);
                if (r.is_zero()) {
                    resolved = true; // g != 0 /\ lc(g) == 0 => 0 != 0
                    break;
                }
                if (r.degree() == 0) {
                    if (eval_poly_is_zero(r.coeffs[0], p, get_var)) {
                        push_unique_poly(out_e_eq, eq_hashes, r.coeffs[0], p);
                        resolved = true;
                        break;
                    }
                    // g(M, x) is a nonzero constant -> does not exclude any x in F_p.
                    G.erase(G.begin() + static_cast<ptrdiff_t>(i));
                } else {
                    G[i] = std::move(r);
                }
                reduced_lc = true;
                break;
            }
        }
        if (resolved) break;
        if (reduced_lc) continue;

        // 4. |F| == 1 and |G| >= 1: divide out model-guided GCD(F[0], G[0]) from F[0].
        if (F.size() == 1 && !G.empty()) {
            const FfRecPoly& fp = F[0];
            // Pick lowest-degree g in G.
            auto min_it = std::min_element(G.begin(), G.end(), [](const FfRecPoly& a, const FfRecPoly& b) {
                return a.degree() < b.degree();
            });
            const size_t g_idx = static_cast<size_t>(min_it - G.begin());
            const FfRecPoly gp = G[g_idx];

            // Compute model-guided polynomial H whose M-specialization equals gcd(fp(M, x), gp(M, x)).
            FfRecPoly a = fp;
            FfRecPoly b = gp;
            if (a.degree() < b.degree()) std::swap(a, b);
            bool gcd_ok = true;
            while (!b.is_zero() && b.degree() >= 1) {
                while (!b.is_zero() && eval_poly_is_zero(b.lc(), p, get_var)) {
                    b = rec_red(b);
                }
                if (b.is_zero()) break;
                if (b.degree() == 0) {
                    // Coprime under M!
                    a = b;
                    break;
                }
                if (a.degree() < b.degree()) std::swap(a, b);
                FfRecPoly qd, rem;
                if (!rec_pdivrem(a, b, p, kMaxMonos, qd, rem)) {
                    gcd_ok = false;
                    break;
                }
                a = std::move(b);
                b = std::move(rem);
            }
            if (!gcd_ok) {
                break;
            }
            while (!a.is_zero() && eval_poly_is_zero(a.lc(), p, get_var)) {
                a = rec_red(a);
            }
            if (a.is_zero() || a.degree() == 0) {
                // fp(M, x) and gp(M, x) are coprime: gp != 0 did not eliminate any root of fp == 0!
                G.erase(G.begin() + static_cast<ptrdiff_t>(g_idx));
                continue;
            }

            // Sound algebraic division verification:
            //   lc(H)^k1 * fp = p_quo * H + rem_p  (rem_p(M) == 0)
            //   lc(H)^k2 * gp = q_quo * H + rem_q  (rem_q(M) == 0)
            //   lc(H)(M) != 0
            // => (fp == 0 /\ gp != 0 /\ lc(H) != 0 /\ rem_p == 0 /\ rem_q == 0) implies p_quo == 0!
            FfRecPoly p_quo, rem_p, q_quo, rem_q;
            if (!rec_pdivrem(fp, a, p, kMaxMonos, p_quo, rem_p) ||
                !rec_pdivrem(gp, a, p, kMaxMonos, q_quo, rem_q)) {
                break;
            }

            bool rem_ok = !eval_poly_is_zero(a.lc(), p, get_var);
            for (const auto& c : rem_p.coeffs) {
                if (!eval_poly_is_zero(c, p, get_var)) { rem_ok = false; break; }
            }
            if (rem_ok) {
                for (const auto& c : rem_q.coeffs) {
                    if (!eval_poly_is_zero(c, p, get_var)) { rem_ok = false; break; }
                }
            }
            if (!rem_ok) {
                break;
            }

            // Record lc(H) != 0 and every non-constant coeff of rem_p, rem_q as == 0.
            push_unique_poly(out_e_ne, ne_hashes, a.lc(), p);
            for (const auto& c : rem_p.coeffs) {
                push_unique_poly(out_e_eq, eq_hashes, c, p);
            }
            for (const auto& c : rem_q.coeffs) {
                push_unique_poly(out_e_eq, eq_hashes, c, p);
            }

            if (p_quo.is_zero()) {
                break;
            }
            if (p_quo.degree() == 0) {
                if (eval_poly_is_zero(p_quo.coeffs[0], p, get_var)) {
                    break;
                }
                push_unique_poly(out_e_ne, ne_hashes, p_quo.coeffs[0], p);
                resolved = true;
                break;
            }
            // Keep gp in G in case fp had repeated factors of H (deg(F[0]) strictly decreases!).
            F[0] = std::move(p_quo);
            continue;
        }

        // 5. Base cases: only single F[0] remains (no roots in F_p), or only G remains (covers all F_p).
        if (F.size() == 1 && G.empty()) {
            exclude_rec_coefficients(F[0], p, get_var, out_e_eq, eq_hashes);
            resolved = true;
            break;
        }
        if (F.empty() && !G.empty()) {
            // Multiply G polynomials if small, otherwise exclude coefficients of each g in G.
            FfRecPoly prod = G[0];
            bool mul_ok = true;
            for (size_t i = 1; i < G.size(); ++i) {
                FfRecPoly next = rec_mul(prod, G[i], p);
                if (next.total_monomials() > kMaxMonos) {
                    mul_ok = false;
                    break;
                }
                prod = std::move(next);
            }
            if (mul_ok) {
                exclude_rec_coefficients(prod, p, get_var, out_e_eq, eq_hashes);
            } else {
                for (const auto& g : G) {
                    exclude_rec_coefficients(g, p, get_var, out_e_eq, eq_hashes);
                }
            }
            resolved = true;
            break;
        }
    }

    if (!resolved) {
        exclude_point_assignment(top_var, p, eq_polys, ne_polys, get_var, out_e_eq, out_e_ne);
    }
}

} // namespace helix::mcsat
