#include "theory/nl/nonlinear_solve.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/linar/linar_solve.hpp"
#include "theory/nl/nl_icp.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <map>
#include <sstream>
#include <unordered_map>

namespace helix {

namespace {

// ============================================================================
// Exact GMP univariate & multivariate polynomial helpers (Sturm / RRT / Mod)
// ============================================================================

using Poly = std::vector<Rational>; // c[0] + c[1]*x + ... + c[d]*x^d

void poly_norm(Poly& p) {
    while (!p.empty() && p.back().is_zero()) p.pop_back();
}

int poly_deg(const Poly& p) {
    return static_cast<int>(p.size()) - 1;
}

Poly poly_add(const Poly& a, const Poly& b) {
    Poly r(std::max(a.size(), b.size()), Rational::zero());
    for (size_t i = 0; i < a.size(); ++i) r[i] = r[i].add(a[i]);
    for (size_t i = 0; i < b.size(); ++i) r[i] = r[i].add(b[i]);
    poly_norm(r);
    return r;
}

Poly poly_sub(const Poly& a, const Poly& b) {
    Poly r(std::max(a.size(), b.size()), Rational::zero());
    for (size_t i = 0; i < a.size(); ++i) r[i] = r[i].add(a[i]);
    for (size_t i = 0; i < b.size(); ++i) r[i] = r[i].sub(b[i]);
    poly_norm(r);
    return r;
}

Poly poly_scale(const Poly& a, const Rational& s) {
    if (s.is_zero() || a.empty()) return {};
    Poly r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = a[i].mul(s);
    poly_norm(r);
    return r;
}

Poly poly_mul(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return {};
    Poly r(a.size() + b.size() - 1, Rational::zero());
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i].is_zero()) continue;
        for (size_t j = 0; j < b.size(); ++j) {
            if (b[j].is_zero()) continue;
            r[i + j] = r[i + j].add(a[i].mul(b[j]));
        }
    }
    poly_norm(r);
    return r;
}

// Positive-scaled primitive integer polynomial: preserves sign of P(x) for every real x!
Poly poly_primitive_pos(const Poly& p) {
    if (p.empty()) return {};
    BigInt lcm_d = BigInt::one();
    for (const auto& c : p) {
        if (!c.is_zero()) lcm_d = BigInt::lcm(lcm_d, c.denominator());
    }
    BigInt gcd_n = BigInt::zero();
    std::vector<BigInt> nums(p.size());
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i].is_zero()) { nums[i] = BigInt::zero(); continue; }
        BigInt n = p[i].numerator() * (lcm_d / p[i].denominator());
        nums[i] = n;
        gcd_n = BigInt::gcd(gcd_n, n.abs());
    }
    if (gcd_n.is_zero()) return {};
    Poly r(p.size());
    for (size_t i = 0; i < p.size(); ++i) {
        r[i] = Rational::value_of(nums[i] / gcd_n);
    }
    poly_norm(r);
    return r;
}

void poly_div_rem(const Poly& a, const Poly& b, Poly& q, Poly& rem) {
    q.clear();
    rem = a;
    poly_norm(rem);
    int db = poly_deg(b);
    if (db < 0) return;
    int da = poly_deg(rem);
    if (da < db) return;
    q.assign(static_cast<size_t>(da - db + 1), Rational::zero());
    Rational lc_b = b.back();
    for (int i = da - db; i >= 0; --i) {
        int top = i + db;
        if (top >= static_cast<int>(rem.size()) || rem[top].is_zero()) continue;
        Rational coeff = rem[top].div(lc_b);
        q[i] = coeff;
        for (int j = 0; j <= db; ++j) {
            rem[i + j] = rem[i + j].sub(coeff.mul(b[j]));
        }
    }
    poly_norm(q);
    poly_norm(rem);
}

Poly poly_deriv(const Poly& p) {
    if (p.size() <= 1) return {};
    Poly d(p.size() - 1);
    for (size_t i = 1; i < p.size(); ++i) {
        d[i - 1] = p[i].mul(Rational::value_of(static_cast<int64_t>(i), 1));
    }
    poly_norm(d);
    return d;
}

Poly poly_gcd(Poly a, Poly b) {
    a = poly_primitive_pos(a);
    b = poly_primitive_pos(b);
    int steps = 0;
    while (!b.empty() && steps < 32) {
        Poly q, rem;
        poly_div_rem(a, b, q, rem);
        a = std::move(b);
        b = poly_primitive_pos(rem);
        ++steps;
    }
    if (a.empty()) return {};
    if (a.back().signum() < 0) a = poly_scale(a, Rational::mone());
    return poly_primitive_pos(a);
}

Poly poly_square_free(const Poly& p) {
    Poly pp = poly_primitive_pos(p);
    if (poly_deg(pp) <= 1) return pp;
    Poly dp = poly_deriv(pp);
    Poly g = poly_gcd(pp, dp);
    if (poly_deg(g) <= 0) return pp;
    Poly q, rem;
    poly_div_rem(pp, g, q, rem);
    if (!rem.empty()) return pp;
    return poly_primitive_pos(q);
}

Rational poly_eval(const Poly& p, const Rational& x) {
    Rational acc = Rational::zero();
    for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i) {
        acc = acc.mul(x).add(p[i]);
    }
    return acc;
}

int poly_sign_at(const Poly& p, const Rational& x) {
    return poly_eval(p, x).signum();
}

int poly_sign_inf(const Poly& p, bool pos_inf) {
    if (p.empty()) return 0;
    int s = p.back().signum();
    if (!pos_inf && (poly_deg(p) % 2 != 0)) s = -s;
    return s;
}

std::vector<Poly> sturm_sequence(const Poly& p_sf) {
    std::vector<Poly> seq;
    Poly p0 = poly_primitive_pos(p_sf);
    if (p0.empty()) return seq;
    seq.push_back(p0);
    if (poly_deg(p0) <= 0) return seq;
    seq.push_back(poly_primitive_pos(poly_deriv(p0)));
    while (poly_deg(seq.back()) > 0) {
        if (seq.size() >= 24) return {};
        Poly q, rem;
        poly_div_rem(seq[seq.size() - 2], seq.back(), q, rem);
        if (rem.empty()) break;
        Poly neg = poly_primitive_pos(poly_scale(rem, Rational::mone()));
        // Guard against coefficient blowup
        bool huge = false;
        for (const auto& c : neg) {
            if (c.numerator().bit_length() > 512) { huge = true; break; }
        }
        if (huge) return {};
        seq.push_back(std::move(neg));
    }
    return seq;
}

int count_sign_changes(const std::vector<int>& signs) {
    int prev = 0;
    int changes = 0;
    for (int s : signs) {
        if (s == 0) continue;
        if (prev != 0 && s != prev) ++changes;
        prev = s;
    }
    return changes;
}

int sturm_var_inf(const std::vector<Poly>& seq, bool pos_inf) {
    std::vector<int> signs;
    signs.reserve(seq.size());
    for (const auto& p : seq) signs.push_back(poly_sign_inf(p, pos_inf));
    return count_sign_changes(signs);
}

int sturm_var_at(const std::vector<Poly>& seq, const Rational& x) {
    std::vector<int> signs;
    signs.reserve(seq.size());
    for (const auto& p : seq) signs.push_back(poly_sign_at(p, x));
    return count_sign_changes(signs);
}

int sturm_total_real_roots(const std::vector<Poly>& seq) {
    if (seq.empty()) return -1;
    return sturm_var_inf(seq, false) - sturm_var_inf(seq, true);
}

// Cauchy bound B > 0: all real roots satisfy |r| < B.
Rational cauchy_bound(const Poly& p) {
    int d = poly_deg(p);
    if (d <= 0) return Rational::one();
    Rational lc = p.back().abs();
    Rational mx = Rational::zero();
    for (int i = 0; i < d; ++i) {
        Rational v = p[i].abs().div(lc);
        if (v > mx) mx = v;
    }
    return mx.ceil().add(Rational::one());
}

bool get_small_divisors(int64_t n, std::vector<int64_t>& out, size_t max_pos = 16) {
    out.clear();
    int64_t an = n < 0 ? -n : n;
    if (an == 0) return false;
    for (int64_t d = 1; d * d <= an; ++d) {
        if (an % d == 0) {
            out.push_back(d);
            if (d * d != an) out.push_back(an / d);
            if (out.size() > max_pos) return false;
        }
    }
    std::sort(out.begin(), out.end());
    return true;
}

// Rational Root Theorem for primitive integer polynomial P(x)
bool find_rational_roots(const Poly& p_int, std::vector<Rational>& out_roots) {
    out_roots.clear();
    Poly p = poly_primitive_pos(p_int);
    if (poly_deg(p) <= 0) return false;
    // Strip x^k factor
    size_t shift = 0;
    while (shift < p.size() && p[shift].is_zero()) ++shift;
    if (shift > 0) {
        out_roots.push_back(Rational::zero());
        p.erase(p.begin(), p.begin() + static_cast<ptrdiff_t>(shift));
    }
    if (poly_deg(p) <= 0) return true;
    BigInt a0 = p.front().numerator();
    BigInt ad = p.back().numerator();
    if (!a0.fits_i64_abs_safe() || !ad.fits_i64_abs_safe()) return false;
    std::vector<int64_t> ps, qs;
    if (!get_small_divisors(a0.to_i64(), ps, 16) || !get_small_divisors(ad.to_i64(), qs, 16)) {
        return false;
    }
    for (int64_t num : ps) {
        for (int64_t den : qs) {
            Rational r1 = Rational::value_of(num, den);
            if (poly_eval(p, r1).is_zero()) {
                out_roots.push_back(r1);
            }
            Rational r2 = r1.negate();
            if (poly_eval(p, r2).is_zero()) {
                out_roots.push_back(r2);
            }
        }
    }
    std::sort(out_roots.begin(), out_roots.end());
    out_roots.erase(std::unique(out_roots.begin(), out_roots.end()), out_roots.end());
    return true;
}

// Isolate all real roots of square-free p_sf in (lo, hi] via Sturm bisection.
// Returns false if depth/interval cap hit.
struct RootIso {
    Rational lo;
    Rational hi;
    bool exact = false; // lo == hi is an exact rational root
};

bool isolate_roots_rec(const Poly& p_sf, const std::vector<Poly>& seq,
                       const Rational& lo, int v_lo, const Rational& hi, int v_hi,
                       int depth, std::vector<RootIso>& out) {
    int cnt = v_lo - v_hi;
    if (cnt <= 0) return true;
    if (out.size() > 32) return false;
    if (cnt == 1) {
        out.push_back({lo, hi, false});
        return true;
    }
    if (depth >= 36) return false;
    Rational mid = lo.add(hi).div(Rational::two());
    if (mid <= lo || mid >= hi) return false;
    if (poly_eval(p_sf, mid).is_zero()) {
        out.push_back({mid, mid, true});
        // Nudge away from mid to isolate remaining roots cleanly
        Rational eps = hi.sub(lo).div(Rational::value_of(1024, 1));
        Rational ml = mid.sub(eps), mr = mid.add(eps);
        int v_ml = sturm_var_at(seq, ml);
        int v_mr = sturm_var_at(seq, mr);
        for (int k = 0; k < 20 && (ml <= lo || poly_eval(p_sf, ml).is_zero() || v_ml - v_mr != 1); ++k) {
            eps = eps.div(Rational::two());
            ml = mid.sub(eps);
            mr = mid.add(eps);
            v_ml = sturm_var_at(seq, ml);
            v_mr = sturm_var_at(seq, mr);
        }
        if (ml <= lo || mr >= hi) return false;
        if (v_ml - v_mr != 1) return false;
        return isolate_roots_rec(p_sf, seq, lo, v_lo, ml, v_ml, depth + 1, out) &&
               isolate_roots_rec(p_sf, seq, mr, v_mr, hi, v_hi, depth + 1, out);
    }
    int v_mid = sturm_var_at(seq, mid);
    return isolate_roots_rec(p_sf, seq, lo, v_lo, mid, v_mid, depth + 1, out) &&
           isolate_roots_rec(p_sf, seq, mid, v_mid, hi, v_hi, depth + 1, out);
}

bool isolate_all_roots(const Poly& p_sf, const std::vector<Poly>& seq, std::vector<RootIso>& out) {
    out.clear();
    if (seq.empty()) return false;
    int total = sturm_total_real_roots(seq);
    if (total < 0) return false;
    if (total == 0) return true;
    Rational b = cauchy_bound(p_sf);
    Rational lo = b.negate(), hi = b;
    while (poly_eval(p_sf, lo).is_zero()) lo = lo.sub(Rational::one());
    while (poly_eval(p_sf, hi).is_zero()) hi = hi.add(Rational::one());
    return isolate_roots_rec(p_sf, seq, lo, sturm_var_at(seq, lo), hi, sturm_var_at(seq, hi), 0, out);
}

// Check whether P(x) >= 0 for ALL real x (and optionally strictly > 0 for all x).
bool sturm_check_always_nonneg(const Poly& p, bool require_strict) {
    if (p.empty()) return !require_strict;
    if (poly_deg(p) == 0) return require_strict ? (p[0].signum() > 0) : (p[0].signum() >= 0);
    if (poly_deg(p) % 2 != 0 || p.back().signum() < 0) return false;
    Poly sf = poly_square_free(p);
    std::vector<Poly> seq = sturm_sequence(sf);
    if (seq.empty()) return false;
    int total = sturm_total_real_roots(seq);
    if (total == 0) {
        return p.back().signum() > 0;
    }
    if (require_strict) return false; // has at least one real root where P(r) = 0
    std::vector<RootIso> isos;
    if (!isolate_all_roots(sf, seq, isos) || isos.empty()) return false;
    std::sort(isos.begin(), isos.end(), [](const RootIso& a, const RootIso& b) { return a.lo < b.lo; });
    // Verify non-overlapping and sample every gap between roots
    for (size_t i = 0; i + 1 < isos.size(); ++i) {
        if (isos[i].hi >= isos[i + 1].lo) return false;
        Rational mid = isos[i].hi.add(isos[i + 1].lo).div(Rational::two());
        if (poly_sign_at(p, mid) < 0) return false;
    }
    return true;
}

// Exact rational outer square root bounds using GMP mpz_sqrt
Rational floor_sqrt_rat(const Rational& r) {
    if (r.signum() <= 0) return Rational::zero();
    // floor(sqrt(p/q)) = floor(sqrt(p*q)/q) — actually exact: floor(sqrt(p/q)) = isqrt(floor(p/q))
    // For tighter Real bound, scale by 10^12: floor(sqrt(p * 10^12 / q)) / 10^6 <= sqrt(p/q)
    const BigInt scale("1000000");
    BigInt s2 = scale * scale;
    BigInt scaled = BigInt::floor_div(r.numerator() * s2, r.denominator());
    BigInt root;
    mpz_sqrt(root.raw(), scaled.raw());
    return Rational::value_of(root, scale);
}

Rational ceil_sqrt_rat(const Rational& r) {
    if (r.signum() <= 0) return Rational::zero();
    const BigInt scale("1000000");
    BigInt s2 = scale * scale;
    BigInt scaled = BigInt::ceil_div(r.numerator() * s2, r.denominator());
    BigInt root;
    mpz_sqrt(root.raw(), scaled.raw());
    if (root * root < scaled) root += BigInt::one();
    return Rational::value_of(root, scale);
}

// Multivariate polynomial representation for modular UNSAT & hyperbolic factoring
struct Monomial {
    std::vector<std::pair<uint32_t, int>> vars; // sorted (base LinVar id, positive exp)
    bool operator<(const Monomial& o) const noexcept { return vars < o.vars; }
    bool operator==(const Monomial& o) const noexcept { return vars == o.vars; }
    int total_deg() const noexcept {
        int d = 0;
        for (const auto& [v, e] : vars) d += e;
        return d;
    }
};

using MPoly = std::map<Monomial, Rational>;

MPoly mpoly_const(const Rational& c) {
    MPoly m;
    if (!c.is_zero()) m[Monomial{}] = c;
    return m;
}

MPoly mpoly_var(uint32_t vid) {
    MPoly m;
    Monomial mon;
    mon.vars.emplace_back(vid, 1);
    m[mon] = Rational::one();
    return m;
}

MPoly mpoly_add_scaled(const MPoly& a, const Rational& s, const MPoly& b) {
    MPoly r = a;
    if (s.is_zero()) return r;
    for (const auto& [mon, c] : b) {
        Rational nv = r[mon].add(s.mul(c));
        if (nv.is_zero()) r.erase(mon);
        else r[mon] = nv;
    }
    return r;
}

MPoly mpoly_mul(const MPoly& a, const MPoly& b, bool& ok, int max_deg = 6, size_t max_terms = 24) {
    ok = true;
    MPoly r;
    for (const auto& [m1, c1] : a) {
        for (const auto& [m2, c2] : b) {
            if (m1.total_deg() + m2.total_deg() > max_deg) { ok = false; return {}; }
            Monomial merged;
            size_t i = 0, j = 0;
            while (i < m1.vars.size() && j < m2.vars.size()) {
                if (m1.vars[i].first < m2.vars[j].first) merged.vars.push_back(m1.vars[i++]);
                else if (m2.vars[j].first < m1.vars[i].first) merged.vars.push_back(m2.vars[j++]);
                else {
                    merged.vars.emplace_back(m1.vars[i].first, m1.vars[i].second + m2.vars[j].second);
                    ++i; ++j;
                }
            }
            while (i < m1.vars.size()) merged.vars.push_back(m1.vars[i++]);
            while (j < m2.vars.size()) merged.vars.push_back(m2.vars[j++]);
            Rational nv = r[merged].add(c1.mul(c2));
            if (nv.is_zero()) r.erase(merged);
            else r[merged] = nv;
            if (r.size() > max_terms) { ok = false; return {}; }
        }
    }
    return r;
}

void push_unique_lit(std::vector<Literal>& vec, Literal l) {
    if (l.is_null()) return;
    for (Literal x : vec) if (x == l) return;
    vec.push_back(l);
}

bool is_exact_int_sqrt(const BigInt& n, BigInt& out_root) {
    if (n.signum() < 0) return false;
    mpz_sqrt(out_root.raw(), n.raw());
    BigInt sq = out_root * out_root;
    return sq == n;
}

bool is_exact_rat_sqrt(const Rational& r, Rational& out_root) {
    if (r.signum() < 0) return false;
    BigInt rn, rd;
    if (!is_exact_int_sqrt(r.numerator(), rn)) return false;
    if (!is_exact_int_sqrt(r.denominator(), rd)) return false;
    out_root = Rational::value_of(rn, rd);
    return true;
}

std::string key_lit(const char* tag, Term* a, Term* b = nullptr, const Rational* r1 = nullptr, const Rational* r2 = nullptr) {
    std::string s(tag);
    s.push_back(':');
    s += std::to_string(a->id());
    if (b) { s.push_back(','); s += std::to_string(b->id()); }
    if (r1) { s.push_back('|'); s += r1->to_string(); }
    if (r2) { s.push_back('|'); s += r2->to_string(); }
    return s;
}

} // namespace

NonlinearSolve::NonlinearSolve(DPLLEngine& engine, LinArSolve& linar)
    : engine_(engine), linar_(linar), th_(engine.smt_theory()) {}

void NonlinearSolve::register_mul(Term* prod_term, const std::vector<Term*>& factors) {
    if (!prod_term || factors.size() < 2) return;
    if (!prod_term->sort()->is_numeric_sort()) return;
    bool is_int = prod_term->sort()->is_int_sort();
    Sort* s = prod_term->sort()->real_sort();
    Sort* s2[2] = {s, s};
    FunctionSymbol* mul_f = th_.get_function(smtlib::MUL, s2);

    // Decompose k-ary products (k >= 3) into a binary chain so every Product is binary m = x * y.
    std::vector<Term*> sorted = factors;
    std::sort(sorted.begin(), sorted.end(), [](Term* a, Term* b) { return a->id() < b->id(); });
    Term* cur_rhs = sorted.back();
    for (int i = static_cast<int>(sorted.size()) - 2; i >= 0; --i) {
        Term* lhs = sorted[i];
        Term* m = (i == 0) ? prod_term : th_.term(mul_f, std::vector<Term*>(sorted.begin() + i, sorted.end()));
        if (seen_products_.insert(m).second) {
            products_.push_back({m, lhs, cur_rhs, is_int});
            nl_terms_dirty_ = true;
        }
        cur_rhs = m;
    }
}

void NonlinearSolve::register_divmod(Term* a, Term* b, Term* div_term, Term* mod_term) {
    if (!a || !b || !div_term) return;
    if (seen_divmods_.insert(div_term).second) {
        divmods_.push_back({a, b, div_term, mod_term});
        nl_terms_dirty_ = true;
    } else if (mod_term) {
        for (auto& dm : divmods_) {
            if (dm.div_t == div_term && !dm.mod_t) { dm.mod_t = mod_term; nl_terms_dirty_ = true; break; }
        }
    }
}

void NonlinearSolve::register_divide(Term* a, Term* b, Term* q_term) {
    if (!a || !b || !q_term) return;
    if (seen_divides_.insert(q_term).second) {
        divides_.push_back({a, b, q_term});
        nl_terms_dirty_ = true;
    }
}

Literal NonlinearSolve::mk_le(const SMTAffineTerm& lhs, const Rational& rhs, bool strict, bool is_int) {
    Rational r = rhs;
    bool st = strict;
    if (is_int) {
        if (!lhs.constant().is_integral()) return Literal();
        for (const auto& e : lhs.summands()) {
            if (!e.value.is_integral()) return Literal();
        }
        if (st) { r = r.ceil().sub(Rational::one()); st = false; }
        else if (!r.is_integral()) { r = r.floor(); }
    }
    SMTAffineTerm diff = lhs;
    diff.add(r.negate());
    Sort* s = is_int ? th_.int_sort() : th_.real_sort();
    Sort* s2[2] = {s, s};
    Term* t = th_.term(th_.get_function(st ? smtlib::LT : smtlib::LEQ, s2),
                       lhs.to_term(th_, s), th_.constant(r, s));
    return linar_.create_bound_lit(diff, st, is_int, t);
}

Literal NonlinearSolve::mk_ge(const SMTAffineTerm& lhs, const Rational& rhs, bool strict, bool is_int) {
    Rational r = rhs;
    bool st = strict;
    if (is_int) {
        if (!lhs.constant().is_integral()) return Literal();
        for (const auto& e : lhs.summands()) {
            if (!e.value.is_integral()) return Literal();
        }
        if (st) { r = r.floor().add(Rational::one()); st = false; }
        else if (!r.is_integral()) { r = r.ceil(); }
    }
    // lhs >= r <=> r - lhs <= 0
    SMTAffineTerm diff;
    diff.add(r);
    diff.add(Rational::mone(), lhs);
    Sort* s = is_int ? th_.int_sort() : th_.real_sort();
    Sort* s2[2] = {s, s};
    Term* t = th_.term(th_.get_function(st ? smtlib::GT : smtlib::GEQ, s2),
                       lhs.to_term(th_, s), th_.constant(r, s));
    return linar_.create_bound_lit(diff, st, is_int, t);
}

Literal NonlinearSolve::mk_eq(const SMTAffineTerm& lhs, const Rational& rhs, bool is_int) {
    if (is_int) {
        if (!rhs.is_integral() || !lhs.constant().is_integral()) return Literal();
        for (const auto& e : lhs.summands()) {
            if (!e.value.is_integral()) return Literal();
        }
    }
    SMTAffineTerm diff = lhs;
    diff.add(rhs.negate());
    Sort* s = is_int ? th_.int_sort() : th_.real_sort();
    if (diff.is_constant()) return Literal(); // callers check constant cases
    Term* t = th_.mk_eq(lhs.to_term(th_, s), th_.constant(rhs, s));
    LAEquality* eq = linar_.create_equality(diff, is_int, t);
    return eq ? eq->get_pos_lit() : Literal();
}

Literal NonlinearSolve::mk_var_le(Term* t, const Rational& rhs, bool strict, bool is_int) {
    return mk_le(SMTAffineTerm::from_term(t), rhs, strict, is_int);
}

Literal NonlinearSolve::mk_var_ge(Term* t, const Rational& rhs, bool strict, bool is_int) {
    return mk_ge(SMTAffineTerm::from_term(t), rhs, strict, is_int);
}

Literal NonlinearSolve::mk_var_eq(Term* t, const Rational& rhs, bool is_int) {
    return mk_eq(SMTAffineTerm::from_term(t), rhs, is_int);
}

bool NonlinearSolve::emit_clause(std::vector<Literal> lits, const std::string& dedup_key,
                                 int& budget, Clause*& out_conflict) {
    if (budget <= 0 || total_lemmas_ >= MAX_TOTAL_LEMMAS) return false;
    if (!dedup_key.empty() && emitted_keys_.count(dedup_key)) return false;
    for (Literal l : lits) {
        if (l.is_null()) return false;
    }
    // Check if already satisfied in current assignment (skip redundant lemmas)
    bool any_false = false;
    bool any_undef = false;
    for (Literal l : lits) {
        if (engine_.is_true(l)) return false;
        if (engine_.is_false(l)) any_false = true;
        else any_undef = true;
    }
    (void)any_false;
    if (!dedup_key.empty()) emitted_keys_.insert(dedup_key);
    const IAnnotation* ann = engine_.is_proof_generation_enabled()
        ? engine_.own_annotation<LAAnnotation>("Nonlinear")
        : nullptr;
    ++total_lemmas_;
    --budget;
    if (!any_undef) {
        out_conflict = engine_.make_theory_clause(std::move(lits), ann);
        return true;
    }
    Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
    if (cls && cls->empty()) out_conflict = cls;
    return true;
}

void NonlinearSolve::get_var_bounds(Term* t, bool& has_lo, Rational& lo, bool& lo_strict,
                                    bool& has_hi, Rational& hi, bool& hi_strict) {
    has_lo = has_hi = false;
    lo_strict = hi_strict = false;
    SMTAffineTerm aff = SMTAffineTerm::from_term(t);
    if (aff.is_constant()) {
        has_lo = has_hi = true;
        lo = hi = aff.constant();
        return;
    }
    Rational offset, scale;
    LinVar* v = linar_.find_existing_affine_var(aff, offset, scale);
    if (!v || scale.is_zero()) return;
    auto apply_bound = [&](const InfinitesimalNumber& b, bool is_lower) {
        if (!b.is_finite()) return;
        Rational val = offset.add(scale.mul(b.real()));
        bool strict = (b.eps() != 0);
        bool eff_lower = scale.signum() > 0 ? is_lower : !is_lower;
        if (eff_lower) {
            if (!has_lo || val > lo || (val == lo && strict && !lo_strict)) {
                has_lo = true; lo = val; lo_strict = strict;
            }
        } else {
            if (!has_hi || val < hi || (val == hi && strict && !hi_strict)) {
                has_hi = true; hi = val; hi_strict = strict;
            }
        }
    };
    apply_bound(v->lower, true);
    apply_bound(v->upper, false);
    if (t->sort()->is_int_sort()) {
        if (has_lo) {
            if (lo_strict) { lo = lo.floor().add(Rational::one()); lo_strict = false; }
            else if (!lo.is_integral()) { lo = lo.ceil(); }
        }
        if (has_hi) {
            if (hi_strict) { hi = hi.ceil().sub(Rational::one()); hi_strict = false; }
            else if (!hi.is_integral()) { hi = hi.floor(); }
        }
    }
}

bool NonlinearSolve::refine_product(const Product& p, int& budget, Clause*& out_conflict) {
    Rational mv = linar_.get_model_value(p.prod);
    Rational xv = linar_.get_model_value(p.x);
    Rational yv = linar_.get_model_value(p.y);
    Rational exact = xv.mul(yv);
    if (mv == exact) return false;

    bool added = false;
    bool is_int = p.is_int;
    bool is_sq = (p.x == p.y);
    SMTAffineTerm ma = SMTAffineTerm::from_term(p.prod);
    SMTAffineTerm xa = SMTAffineTerm::from_term(p.x);
    SMTAffineTerm ya = SMTAffineTerm::from_term(p.y);

    bool x_has_lo = false, x_has_hi = false, x_lo_s = false, x_hi_s = false;
    bool y_has_lo = false, y_has_hi = false, y_lo_s = false, y_hi_s = false;
    bool m_has_lo = false, m_has_hi = false, m_lo_s = false, m_hi_s = false;
    Rational x_lo, x_hi, y_lo, y_hi, m_lo, m_hi;
    get_var_bounds(p.x, x_has_lo, x_lo, x_lo_s, x_has_hi, x_hi, x_hi_s);
    get_var_bounds(p.y, y_has_lo, y_lo, y_lo_s, y_has_hi, y_hi, y_hi_s);
    get_var_bounds(p.prod, m_has_lo, m_lo, m_lo_s, m_has_hi, m_hi, m_hi_s);

    // 1. Exact point evaluation when one operand is pinned (e.g. x = c => m = c*y)
    if (x_has_lo && x_has_hi && !x_lo_s && !x_hi_s && x_lo == x_hi) {
        SMTAffineTerm diff = ma;
        diff.add(x_lo.negate(), ya);
        if (diff.is_constant()) {
            if (!diff.constant().is_zero()) {
                added |= emit_clause({mk_var_eq(p.x, x_lo, is_int).negate()}, key_lit("px_c", p.prod, p.x, &x_lo), budget, out_conflict);
                if (out_conflict) return true;
            }
        } else {
            added |= emit_clause({mk_var_eq(p.x, x_lo, is_int).negate(), mk_eq(diff, Rational::zero(), is_int)},
                                 key_lit("px", p.prod, p.x, &x_lo), budget, out_conflict);
            if (out_conflict) return true;
        }
    }
    if (!is_sq && y_has_lo && y_has_hi && !y_lo_s && !y_hi_s && y_lo == y_hi) {
        SMTAffineTerm diff = ma;
        diff.add(y_lo.negate(), xa);
        if (diff.is_constant()) {
            if (!diff.constant().is_zero()) {
                added |= emit_clause({mk_var_eq(p.y, y_lo, is_int).negate()}, key_lit("py_c", p.prod, p.y, &y_lo), budget, out_conflict);
                if (out_conflict) return true;
            }
        } else {
            added |= emit_clause({mk_var_eq(p.y, y_lo, is_int).negate(), mk_eq(diff, Rational::zero(), is_int)},
                                 key_lit("py", p.prod, p.y, &y_lo), budget, out_conflict);
            if (out_conflict) return true;
        }
    }

    // 2. Square lemmas (m = x * x): non-negativity, strict positivity, Int |x| <= x^2, tangent planes, exact roots!
    if (is_sq) {
        if (mv.signum() < 0) {
            added |= emit_clause({mk_var_ge(p.prod, Rational::zero(), false, is_int)},
                                 key_lit("sq_nn", p.prod), budget, out_conflict);
            if (out_conflict) return true;
        }
        if (mv.is_zero() && !xv.is_zero()) {
            added |= emit_clause({mk_var_eq(p.x, Rational::zero(), is_int),
                                  mk_var_ge(p.prod, is_int ? Rational::one() : Rational::zero(), !is_int, is_int)},
                                 key_lit("sq_pos", p.prod, p.x), budget, out_conflict);
            if (out_conflict) return true;
        }
        if (is_int) {
            if (mv < xv) {
                SMTAffineTerm d = ma; d.add(Rational::mone(), xa);
                added |= emit_clause({mk_ge(d, Rational::zero(), false, true)}, key_lit("sq_ge_x", p.prod, p.x), budget, out_conflict);
                if (out_conflict) return true;
            }
            if (mv < xv.negate()) {
                SMTAffineTerm d = ma; d.add(xa);
                added |= emit_clause({mk_ge(d, Rational::zero(), false, true)}, key_lit("sq_ge_nx", p.prod, p.x), budget, out_conflict);
                if (out_conflict) return true;
            }
        }
        // Exact Int/Real root & non-square refutation when m is pinned to constant c
        if (m_has_lo && m_has_hi && !m_lo_s && !m_hi_s && m_lo == m_hi && m_lo.signum() >= 0) {
            if (is_int && m_lo.is_integral()) {
                BigInt root;
                if (!is_exact_int_sqrt(m_lo.numerator(), root)) {
                    added |= emit_clause({mk_var_eq(p.prod, m_lo, true).negate()},
                                         key_lit("sq_nsq", p.prod, p.x, &m_lo), budget, out_conflict);
                    if (out_conflict) return true;
                } else {
                    Rational rr = Rational::value_of(root, BigInt::one());
                    std::vector<Literal> lits{mk_var_eq(p.prod, m_lo, true).negate(), mk_var_eq(p.x, rr, true)};
                    if (!root.is_zero()) lits.push_back(mk_var_eq(p.x, rr.negate(), true));
                    added |= emit_clause(std::move(lits), key_lit("sq_rt", p.prod, p.x, &m_lo), budget, out_conflict);
                    if (out_conflict) return true;
                }
            } else if (!is_int) {
                Rational rr;
                if (is_exact_rat_sqrt(m_lo, rr)) {
                    std::vector<Literal> lits{mk_var_eq(p.prod, m_lo, false).negate(), mk_var_eq(p.x, rr, false)};
                    if (!rr.is_zero()) lits.push_back(mk_var_eq(p.x, rr.negate(), false));
                    added |= emit_clause(std::move(lits), key_lit("sq_rrt", p.prod, p.x, &m_lo), budget, out_conflict);
                    if (out_conflict) return true;
                }
            }
        }
        // Int upper/lower square-root bounds from m <= c or m >= c
        if (is_int && m_has_hi && m_hi.signum() >= 0) {
            BigInt c_int = m_hi_s ? (m_hi.ceil().numerator() - BigInt(1)) : m_hi.floor().numerator();
            if (c_int.signum() >= 0) {
                BigInt s;
                mpz_sqrt(s.raw(), c_int.raw());
                Rational sr = Rational::value_of(s, BigInt::one());
                if (xv > sr || xv < sr.negate()) {
                    added |= emit_clause({mk_var_le(p.prod, m_hi, m_hi_s, true).negate(), mk_var_le(p.x, sr, false, true)},
                                         key_lit("sq_ub", p.prod, p.x, &m_hi), budget, out_conflict);
                    if (out_conflict) return true;
                    added |= emit_clause({mk_var_le(p.prod, m_hi, m_hi_s, true).negate(), mk_var_ge(p.x, sr.negate(), false, true)},
                                         key_lit("sq_lb", p.prod, p.x, &m_hi), budget, out_conflict);
                    if (out_conflict) return true;
                }
            }
        }
        if (is_int && m_has_lo && m_lo.signum() > 0) {
            BigInt c_int = m_lo_s ? (m_lo.floor().numerator() + BigInt(1)) : m_lo.ceil().numerator();
            BigInt s;
            bool exact_sq = is_exact_int_sqrt(c_int, s);
            BigInt r_int = exact_sq ? s : (s + BigInt(1));
            Rational rr = Rational::value_of(r_int, BigInt::one());
            if (xv > rr.negate() && xv < rr) {
                added |= emit_clause({mk_var_ge(p.prod, m_lo, m_lo_s, true).negate(),
                                      mk_var_le(p.x, rr.negate(), false, true),
                                      mk_var_ge(p.x, rr, false, true)},
                                     key_lit("sq_out", p.prod, p.x, &m_lo), budget, out_conflict);
                if (out_conflict) return true;
            }
        }
        // Global tangent plane: x^2 - 2*x0*x + x0^2 >= 0 (tight at x = x0!)
        if (mv < exact) {
            auto fits_tan = [](const Rational& r) {
                return r.numerator().bit_length() <= 32 && r.denominator().bit_length() <= 32;
            };
            Rational x0 = xv;
            if (is_int && !x0.is_integral()) x0 = x0.floor();
            if (!fits_tan(x0)) {
                Rational best;
                bool have_best = false;
                for (const Rational& cand : {xv.floor(), xv.ceil()}) {
                    if (fits_tan(cand) &&
                        mv.sub(Rational::two().mul(cand).mul(xv)).add(cand.mul(cand)).signum() < 0) {
                        best = cand;
                        have_best = true;
                        break;
                    }
                }
                x0 = have_best ? best : Rational::zero();
                if (!have_best) {
                    // Try a low-denominator dyadic rounding before skipping to avoid 2^k bit blowup.
                    Rational scale = Rational::value_of(1024, 1);
                    Rational approx = xv.mul(scale).floor().div(scale);
                    if (fits_tan(approx) &&
                        mv.sub(Rational::two().mul(approx).mul(xv)).add(approx.mul(approx)).signum() < 0) {
                        x0 = approx;
                        have_best = true;
                    }
                }
                if (have_best) {
                    SMTAffineTerm d = ma;
                    d.add(Rational::two().mul(x0).negate(), xa);
                    d.add(x0.mul(x0));
                    added |= emit_clause({mk_ge(d, Rational::zero(), false, is_int)},
                                         key_lit("sq_tan", p.prod, p.x, &x0), budget, out_conflict);
                    if (out_conflict) return true;
                }
            } else {
                SMTAffineTerm d = ma;
                d.add(Rational::two().mul(x0).negate(), xa);
                d.add(x0.mul(x0));
                added |= emit_clause({mk_ge(d, Rational::zero(), false, is_int)},
                                     key_lit("sq_tan", p.prod, p.x, &x0), budget, out_conflict);
                if (out_conflict) return true;
            }
            // Exact quadratic vertex tangent plane from any 2-var slack (a*m + b*x):
            // vertex is x0 = -b / (2*a), refuting a*x^2 + b*x + c < 0 (or <= 0 when disc < 0) in 1 step!
            Rational m_off, m_sc, x_off, x_sc;
            LinVar* mvar = linar_.find_existing_affine_var(ma, m_off, m_sc);
            LinVar* xvar = linar_.find_existing_affine_var(xa, x_off, x_sc);
            if (mvar && xvar && m_sc.is_one() && x_sc.is_one() && m_off.is_zero() && x_off.is_zero()) {
                std::vector<Rational> vtx_cands;
                if (mvar->id < var_two_slacks_.size()) {
                    const auto& lvars = linar_.vars();
                    for (uint32_t sid : var_two_slacks_[mvar->id]) {
                        const LinVar* sv = lvars[sid];
                        Rational ca, cb;
                        if (sv->def[0].first == mvar->id && sv->def[1].first == xvar->id) {
                            ca = sv->def[0].second; cb = sv->def[1].second;
                        } else if (sv->def[1].first == mvar->id && sv->def[0].first == xvar->id) {
                            ca = sv->def[1].second; cb = sv->def[0].second;
                        } else {
                            continue;
                        }
                        if (ca.is_zero() || cb.is_zero()) continue;
                        Rational vx = cb.negate().div(Rational::two().mul(ca));
                        if (is_int && !vx.is_integral()) {
                            vtx_cands.push_back(vx.floor());
                            vtx_cands.push_back(vx.ceil());
                        } else {
                            vtx_cands.push_back(std::move(vx));
                        }
                    }
                }
                for (const Rational& rvx : vtx_cands) {
                    SMTAffineTerm dv = ma;
                    dv.add(Rational::two().mul(rvx).negate(), xa);
                    dv.add(rvx.mul(rvx));
                    added |= emit_clause({mk_ge(dv, Rational::zero(), false, is_int)},
                                         key_lit("sq_vtx", p.prod, p.x, &rvx), budget, out_conflict);
                    if (out_conflict) return true;
                }
            }
        }
    }

    // 2b. AM-GM / sum-diff bound for 2-var slacks linking x and y (solves x+y=s0 /\ x*y>s0^2/4 in 1 step!)
    if (!is_sq) {
        Rational x_off, x_sc, y_off, y_sc;
        LinVar* xvar = linar_.find_existing_affine_var(xa, x_off, x_sc);
        LinVar* yvar = linar_.find_existing_affine_var(ya, y_off, y_sc);
        if (xvar && yvar && x_sc.is_one() && y_sc.is_one() && x_off.is_zero() && y_off.is_zero()) {
            bool has_sum = false, has_dif = false;
            if (xvar->id < var_two_slacks_.size()) {
                const auto& lvars = linar_.vars();
                for (uint32_t sid : var_two_slacks_[xvar->id]) {
                    const LinVar* sv = lvars[sid];
                    Rational cx, cy;
                    if (sv->def[0].first == xvar->id && sv->def[1].first == yvar->id) {
                        cx = sv->def[0].second; cy = sv->def[1].second;
                    } else if (sv->def[1].first == xvar->id && sv->def[0].first == yvar->id) {
                        cx = sv->def[1].second; cy = sv->def[0].second;
                    } else {
                        continue;
                    }
                    if (cx == cy && cx.is_one()) has_sum = true;
                    else if (cx == cy.negate() && (cx.is_one() || cx.negate().is_one())) has_dif = true;
                }
            }
            if (has_sum) {
                Rational s0 = xv.add(yv);
                if (s0.numerator().bit_length() <= 32 && s0.denominator().bit_length() <= 32) {
                    Rational cap = s0.mul(s0).div(Rational::value_of(4, 1));
                    if (is_int) cap = cap.floor();
                    if (mv > cap) {
                        SMTAffineTerm sum_xy = xa; sum_xy.add(ya);
                        added |= emit_clause({mk_eq(sum_xy, s0, is_int).negate(), mk_le(ma, cap, false, is_int)},
                                             key_lit("amgm_s", p.prod, p.x, &s0), budget, out_conflict);
                        if (out_conflict) return true;
                    }
                }
            }
            if (has_dif) {
                Rational d0 = xv.sub(yv);
                if (d0.numerator().bit_length() <= 32 && d0.denominator().bit_length() <= 32) {
                    Rational flr = d0.mul(d0).negate().div(Rational::value_of(4, 1));
                    if (is_int) flr = flr.ceil();
                    if (mv < flr) {
                        SMTAffineTerm dif_xy = xa; dif_xy.add(Rational::mone(), ya);
                        added |= emit_clause({mk_eq(dif_xy, d0, is_int).negate(), mk_ge(ma, flr, false, is_int)},
                                             key_lit("amgm_d", p.prod, p.x, &d0), budget, out_conflict);
                        if (out_conflict) return true;
                    }
                }
            }
        }
    }

    // 3. Zero-product & sign-table lemmas (exact for both Int and Real)
    if (xv.is_zero() && !mv.is_zero()) {
        added |= emit_clause({mk_var_eq(p.x, Rational::zero(), is_int).negate(),
                              mk_var_eq(p.prod, Rational::zero(), is_int)},
                             key_lit("zp_x", p.prod, p.x), budget, out_conflict);
        if (out_conflict) return true;
    }
    if (yv.is_zero() && !mv.is_zero()) {
        added |= emit_clause({mk_var_eq(p.y, Rational::zero(), is_int).negate(),
                              mk_var_eq(p.prod, Rational::zero(), is_int)},
                             key_lit("zp_y", p.prod, p.y), budget, out_conflict);
        if (out_conflict) return true;
    }
    if (mv.is_zero() && !xv.is_zero() && !yv.is_zero()) {
        added |= emit_clause({mk_var_eq(p.prod, Rational::zero(), is_int).negate(),
                              mk_var_eq(p.x, Rational::zero(), is_int),
                              mk_var_eq(p.y, Rational::zero(), is_int)},
                             key_lit("zp_m", p.prod, p.x), budget, out_conflict);
        if (out_conflict) return true;
    }
    int sx = xv.signum(), sy = yv.signum(), sm = mv.signum();
    if (sx > 0 && sy > 0 && sm <= 0) {
        added |= emit_clause({mk_var_le(p.x, Rational::zero(), false, is_int),
                              mk_var_le(p.y, Rational::zero(), false, is_int),
                              mk_var_ge(p.prod, is_int ? Rational::one() : Rational::zero(), !is_int, is_int)},
                             key_lit("sg_pp", p.prod, p.x), budget, out_conflict);
        if (out_conflict) return true;
    } else if (sx < 0 && sy < 0 && sm <= 0) {
        added |= emit_clause({mk_var_ge(p.x, Rational::zero(), false, is_int),
                              mk_var_ge(p.y, Rational::zero(), false, is_int),
                              mk_var_ge(p.prod, is_int ? Rational::one() : Rational::zero(), !is_int, is_int)},
                             key_lit("sg_nn", p.prod, p.x), budget, out_conflict);
        if (out_conflict) return true;
    } else if (sx > 0 && sy < 0 && sm >= 0) {
        added |= emit_clause({mk_var_le(p.x, Rational::zero(), false, is_int),
                              mk_var_ge(p.y, Rational::zero(), false, is_int),
                              mk_var_le(p.prod, is_int ? Rational::mone() : Rational::zero(), !is_int, is_int)},
                             key_lit("sg_pn", p.prod, p.x), budget, out_conflict);
        if (out_conflict) return true;
    } else if (sx < 0 && sy > 0 && sm >= 0) {
        added |= emit_clause({mk_var_ge(p.x, Rational::zero(), false, is_int),
                              mk_var_le(p.y, Rational::zero(), false, is_int),
                              mk_var_le(p.prod, is_int ? Rational::mone() : Rational::zero(), !is_int, is_int)},
                             key_lit("sg_np", p.prod, p.x), budget, out_conflict);
        if (out_conflict) return true;
    }

    // 4. Exact integer factorization split for m = x * y = k (|k| <= 10000, <= 24 pos divisors)
    if (!is_sq && is_int && m_has_lo && m_has_hi && !m_lo_s && !m_hi_s && m_lo == m_hi &&
        m_lo.is_integral() && !m_lo.is_zero() && m_lo.numerator().fits_i64_abs_safe()) {
        int64_t k = m_lo.numerator().to_i64();
        int64_t ak = k < 0 ? -k : k;
        if (ak <= 10000) {
            std::vector<int64_t> divs;
            for (int64_t d = 1; d * d <= ak; ++d) {
                if (ak % d == 0) {
                    divs.push_back(d);
                    if (d * d != ak) divs.push_back(ak / d);
                    if (divs.size() > 24) break;
                }
            }
            if (divs.size() <= 24) {
                std::vector<Literal> lits{mk_var_eq(p.prod, m_lo, true).negate()};
                for (int64_t d : divs) {
                    lits.push_back(mk_var_eq(p.x, Rational::value_of(d, 1), true));
                    lits.push_back(mk_var_eq(p.x, Rational::value_of(-d, 1), true));
                }
                added |= emit_clause(std::move(lits), key_lit("fac", p.prod, p.x, &m_lo), budget, out_conflict);
                if (out_conflict) return true;
            }
        }
    }

    // 5. Monotonicity lemmas using active bounds (and current values)
    auto try_mono = [&](Term* a, Term* b, const SMTAffineTerm& aa, const SMTAffineTerm& ba,
                        const Rational& av, const Rational& bv,
                        bool a_has_lo, const Rational& a_lo, bool a_has_hi, const Rational& a_hi, const char* tag) {
        if (bv.signum() >= 0 && a_has_lo && mv < a_lo.mul(bv)) {
            SMTAffineTerm d = ma; d.add(a_lo.negate(), ba);
            added |= emit_clause({mk_var_le(a, a_lo, true, is_int),
                                  mk_var_le(b, Rational::zero(), true, is_int),
                                  mk_ge(d, Rational::zero(), false, is_int)},
                                 key_lit(tag, p.prod, a, &a_lo), budget, out_conflict);
            (void)aa;
        }
        if (out_conflict) return;
        if (bv.signum() >= 0 && a_has_hi && mv > a_hi.mul(bv)) {
            SMTAffineTerm d = ma; d.add(a_hi.negate(), ba);
            added |= emit_clause({mk_var_ge(a, a_hi, true, is_int),
                                  mk_var_le(b, Rational::zero(), true, is_int),
                                  mk_le(d, Rational::zero(), false, is_int)},
                                 key_lit(tag, p.prod, a, &a_hi), budget, out_conflict);
        }
        if (out_conflict) return;
        if (bv.signum() <= 0 && a_has_lo && mv > a_lo.mul(bv)) {
            SMTAffineTerm d = ma; d.add(a_lo.negate(), ba);
            added |= emit_clause({mk_var_le(a, a_lo, true, is_int),
                                  mk_var_ge(b, Rational::zero(), true, is_int),
                                  mk_le(d, Rational::zero(), false, is_int)},
                                 key_lit(tag, p.prod, a, &a_lo), budget, out_conflict);
        }
        if (out_conflict) return;
        if (bv.signum() <= 0 && a_has_hi && mv < a_hi.mul(bv)) {
            SMTAffineTerm d = ma; d.add(a_hi.negate(), ba);
            added |= emit_clause({mk_var_ge(a, a_hi, true, is_int),
                                  mk_var_ge(b, Rational::zero(), true, is_int),
                                  mk_ge(d, Rational::zero(), false, is_int)},
                                 key_lit(tag, p.prod, a, &a_hi), budget, out_conflict);
        }
        (void)av;
    };
    try_mono(p.x, p.y, xa, ya, xv, yv, x_has_lo, x_lo, x_has_hi, x_hi, "mnx");
    if (out_conflict) return true;
    if (!is_sq) {
        try_mono(p.y, p.x, ya, xa, yv, xv, y_has_lo, y_lo, y_has_hi, y_hi, "mny");
        if (out_conflict) return true;
    }

    // 6. McCormick envelope lemmas on finite active boxes [x_lo, x_hi] x [y_lo, y_hi]
    if (x_has_lo && y_has_lo && mv < y_lo.mul(xv).add(x_lo.mul(yv)).sub(x_lo.mul(y_lo))) {
        SMTAffineTerm d = ma;
        d.add(y_lo.negate(), xa);
        d.add(x_lo.negate(), ya);
        d.add(x_lo.mul(y_lo));
        added |= emit_clause({mk_var_le(p.x, x_lo, true, is_int),
                              mk_var_le(p.y, y_lo, true, is_int),
                              mk_ge(d, Rational::zero(), false, is_int)},
                             key_lit("mc1", p.prod, p.x, &x_lo, &y_lo), budget, out_conflict);
        if (out_conflict) return true;
    }
    if (x_has_hi && y_has_hi && mv < y_hi.mul(xv).add(x_hi.mul(yv)).sub(x_hi.mul(y_hi))) {
        SMTAffineTerm d = ma;
        d.add(y_hi.negate(), xa);
        d.add(x_hi.negate(), ya);
        d.add(x_hi.mul(y_hi));
        added |= emit_clause({mk_var_ge(p.x, x_hi, true, is_int),
                              mk_var_ge(p.y, y_hi, true, is_int),
                              mk_ge(d, Rational::zero(), false, is_int)},
                             key_lit("mc2", p.prod, p.x, &x_hi, &y_hi), budget, out_conflict);
        if (out_conflict) return true;
    }
    if (x_has_lo && y_has_hi && mv > y_hi.mul(xv).add(x_lo.mul(yv)).sub(x_lo.mul(y_hi))) {
        SMTAffineTerm d = ma;
        d.add(y_hi.negate(), xa);
        d.add(x_lo.negate(), ya);
        d.add(x_lo.mul(y_hi));
        added |= emit_clause({mk_var_le(p.x, x_lo, true, is_int),
                              mk_var_ge(p.y, y_hi, true, is_int),
                              mk_le(d, Rational::zero(), false, is_int)},
                             key_lit("mc3", p.prod, p.x, &x_lo, &y_hi), budget, out_conflict);
        if (out_conflict) return true;
    }
    if (x_has_hi && y_has_lo && mv > y_lo.mul(xv).add(x_hi.mul(yv)).sub(x_hi.mul(y_lo))) {
        SMTAffineTerm d = ma;
        d.add(y_lo.negate(), xa);
        d.add(x_hi.negate(), ya);
        d.add(x_hi.mul(y_lo));
        added |= emit_clause({mk_var_ge(p.x, x_hi, true, is_int),
                              mk_var_le(p.y, y_lo, true, is_int),
                              mk_le(d, Rational::zero(), false, is_int)},
                             key_lit("mc4", p.prod, p.x, &x_hi, &y_lo), budget, out_conflict);
        if (out_conflict) return true;
    }

    // 7. Bounded integer midpoint split (complete on bounded NIA boxes!)
    if (!added && is_int) {
        auto try_split = [&](Term* v, bool hl, const Rational& lo, bool hh, const Rational& hi) {
            if (!hl || !hh) return;
            Rational width = hi.sub(lo);
            if (width.signum() > 0 && width <= Rational::value_of(32, 1)) {
                Rational mid = lo.add(hi).div(Rational::two()).floor();
                if (mid >= lo && mid < hi) {
                    added |= emit_clause({mk_var_le(v, mid, false, true),
                                          mk_var_ge(v, mid.add(Rational::one()), false, true)},
                                         key_lit("spl", v, nullptr, &mid), budget, out_conflict);
                }
            }
        };
        try_split(p.x, x_has_lo, x_lo, x_has_hi, x_hi);
        if (!added && !is_sq && !out_conflict) try_split(p.y, y_has_lo, y_lo, y_has_hi, y_hi);
    }

    // 8. If nothing else fired yet and x is small integer value, emit case split around xv?
    // (Wait: only if rounds_ >= 2 to avoid bloating unbounded Real queries!)
    if (!added && is_int && rounds_ >= 2 && xv.is_integral()) {
        Rational m1 = xv.sub(Rational::one());
        added |= emit_clause({mk_var_le(p.x, m1, false, true),
                              mk_var_eq(p.x, xv, true),
                              mk_var_ge(p.x, xv.add(Rational::one()), false, true)},
                             key_lit("pt3", p.x, nullptr, &xv), budget, out_conflict);
    }
    return added;
}

bool NonlinearSolve::refine_divmod(const DivMod& dm, int& budget, Clause*& out_conflict) {
    Rational av = linar_.get_model_value(dm.a);
    Rational bv = linar_.get_model_value(dm.b);
    Rational dv = linar_.get_model_value(dm.div_t);
    if (bv.is_zero()) return false; // SMT-LIB leaves div/mod by 0 uninterpreted
    if (!av.is_integral() || !bv.is_integral()) return false;
    BigInt q_ex = BigInt::smt_div(av.numerator(), bv.numerator());
    BigInt r_ex = BigInt::smt_mod(av.numerator(), bv.numerator());
    bool div_ok = (dv.is_integral() && dv.numerator() == q_ex);
    bool mod_ok = true;
    if (dm.mod_t) {
        Rational rv = linar_.get_model_value(dm.mod_t);
        mod_ok = (rv.is_integral() && rv.numerator() == r_ex);
    }
    if (div_ok && mod_ok) return false;

    bool added = false;
    Rational abs_b = bv.abs();
    SMTAffineTerm rem = SMTAffineTerm::from_term(dm.a);
    rem.add(bv.negate(), SMTAffineTerm::from_term(dm.div_t));
    // Exact linear lemma conditioned on b = bv:
    //   (b != bv) \/ (a - bv*div >= 0)
    //   (b != bv) \/ (a - bv*div <= |bv| - 1)
    Literal b_neq = mk_var_eq(dm.b, bv, true).negate();
    added |= emit_clause({b_neq, mk_ge(rem, Rational::zero(), false, true)},
                         key_lit("dml", dm.div_t, dm.b, &bv), budget, out_conflict);
    if (out_conflict) return true;
    added |= emit_clause({b_neq, mk_le(rem, abs_b.sub(Rational::one()), false, true)},
                         key_lit("dmh", dm.div_t, dm.b, &bv), budget, out_conflict);
    if (out_conflict) return true;
    if (dm.mod_t) {
        SMTAffineTerm md = rem;
        md.add(Rational::mone(), SMTAffineTerm::from_term(dm.mod_t));
        if (!md.is_constant()) {
            added |= emit_clause({b_neq, mk_eq(md, Rational::zero(), true)},
                                 key_lit("dmr", dm.mod_t, dm.b, &bv), budget, out_conflict);
            if (out_conflict) return true;
        }
    }
    return added;
}

bool NonlinearSolve::refine_divide(const Divide& dv, int& budget, Clause*& out_conflict) {
    Rational av = linar_.get_model_value(dv.a);
    Rational bv = linar_.get_model_value(dv.b);
    Rational qv = linar_.get_model_value(dv.q_t);
    if (bv.is_zero()) return false;
    if (bv.mul(qv) == av) return false;
    SMTAffineTerm d = SMTAffineTerm::from_term(dv.a);
    d.add(bv.negate(), SMTAffineTerm::from_term(dv.q_t));
    Literal b_eq = mk_var_eq(dv.b, bv, false);
    const bool had_b_phase = !b_eq.is_null() && b_eq.get_atom()->has_saved_phase;
    bool added = emit_clause({b_eq.negate(), mk_eq(d, Rational::zero(), false)},
                             key_lit("dvp", dv.q_t, dv.b, &bv), budget, out_conflict);
    if (added && !out_conflict && !had_b_phase && !b_eq.is_null() && b_eq.get_atom()->decide_status == 0) {
        // Test the current Simplex divisor value `b = bv` first instead of escaping via `b != bv`.
        engine_.set_preferred_sign(b_eq.get_atom(), false);
    }
    return added;
}

bool NonlinearSolve::check_common_factors(int& budget, Clause*& out_conflict) {
    bool added = false;
    const bool use_cache = (prod_vals_buf_.size() == products_.size());
    for (size_t i = 0; i < products_.size(); ++i) {
        const auto& p1 = products_[i];
        const Rational m1 = use_cache ? prod_vals_buf_[i].mv : linar_.get_model_value(p1.prod);
        const Rational x1 = use_cache ? prod_vals_buf_[i].xv : linar_.get_model_value(p1.x);
        const Rational y1 = use_cache ? prod_vals_buf_[i].yv : linar_.get_model_value(p1.y);
        for (size_t j = i + 1; j < products_.size(); ++j) {
            const auto& p2 = products_[j];
            if (p1.is_int != p2.is_int) continue;
            const Rational m2 = use_cache ? prod_vals_buf_[j].mv : linar_.get_model_value(p2.prod);
            const Rational x2 = use_cache ? prod_vals_buf_[j].xv : linar_.get_model_value(p2.x);
            const Rational y2 = use_cache ? prod_vals_buf_[j].yv : linar_.get_model_value(p2.y);

            // Match shared factor (a1 == a2) with distinct other factors (b1, b2)
            auto check_pair = [&](Term* a, Term* b1, Term* b2, const Rational& av,
                                  const Rational& b1v, const Rational& b2v) -> bool {
                (void)a;
                bool is_int = p1.is_int;
                SMTAffineTerm md = SMTAffineTerm::from_term(p1.prod);
                md.add(Rational::mone(), SMTAffineTerm::from_term(p2.prod));
                if (b1v == b2v && m1 != m2) {
                    SMTAffineTerm bd = SMTAffineTerm::from_term(b1);
                    bd.add(Rational::mone(), SMTAffineTerm::from_term(b2));
                    if (!bd.is_constant() && !md.is_constant()) {
                        added |= emit_clause({mk_eq(bd, Rational::zero(), is_int).negate(),
                                              mk_eq(md, Rational::zero(), is_int)},
                                             key_lit("cf_eq", p1.prod, p2.prod), budget, out_conflict);
                        if (out_conflict) return true;
                    }
                } else if (b1v == b2v.negate() && m1 != m2.negate()) {
                    SMTAffineTerm bs = SMTAffineTerm::from_term(b1);
                    bs.add(SMTAffineTerm::from_term(b2));
                    SMTAffineTerm ms = SMTAffineTerm::from_term(p1.prod);
                    ms.add(SMTAffineTerm::from_term(p2.prod));
                    if (!bs.is_constant() && !ms.is_constant()) {
                        added |= emit_clause({mk_eq(bs, Rational::zero(), is_int).negate(),
                                              mk_eq(ms, Rational::zero(), is_int)},
                                             key_lit("cf_neg", p1.prod, p2.prod), budget, out_conflict);
                        if (out_conflict) return true;
                    }
                } else if (av.signum() > 0 && b1v > b2v && m1 <= m2) {
                    SMTAffineTerm bd = SMTAffineTerm::from_term(b1);
                    bd.add(Rational::mone(), SMTAffineTerm::from_term(b2));
                    if (!bd.is_constant() && !md.is_constant()) {
                        added |= emit_clause({mk_var_le(a, Rational::zero(), false, is_int),
                                              mk_le(bd, Rational::zero(), false, is_int),
                                              mk_ge(md, is_int ? Rational::one() : Rational::zero(), !is_int, is_int)},
                                             key_lit("cf_mp", p1.prod, p2.prod), budget, out_conflict);
                        if (out_conflict) return true;
                    }
                } else if (av.signum() < 0 && b1v > b2v && m1 >= m2) {
                    SMTAffineTerm bd = SMTAffineTerm::from_term(b1);
                    bd.add(Rational::mone(), SMTAffineTerm::from_term(b2));
                    if (!bd.is_constant() && !md.is_constant()) {
                        added |= emit_clause({mk_var_ge(a, Rational::zero(), false, is_int),
                                              mk_le(bd, Rational::zero(), false, is_int),
                                              mk_le(md, is_int ? Rational::mone() : Rational::zero(), !is_int, is_int)},
                                             key_lit("cf_mn", p1.prod, p2.prod), budget, out_conflict);
                        if (out_conflict) return true;
                    }
                }
                return false;
            };
            if (p1.x == p2.x && check_pair(p1.x, p1.y, p2.y, x1, y1, y2)) return true;
            if (p1.x == p2.y && check_pair(p1.x, p1.y, p2.x, x1, y1, x2)) return true;
            if (p1.y == p2.x && check_pair(p1.y, p1.x, p2.y, y1, x1, y2)) return true;
            if (p1.y == p2.y && check_pair(p1.y, p1.x, p2.x, y1, x1, x2)) return true;
        }
    }
    return added;
}

bool NonlinearSolve::run_icp(int& budget, Clause*& out_conflict) {
    if (products_.empty()) return false;
    struct Iv {
        bool has_lo = false, lo_s = false;
        bool has_hi = false, hi_s = false;
        Rational lo, hi;
        std::vector<Literal> lo_deps;
        std::vector<Literal> hi_deps;
        bool is_int = false;
    };
    auto merge_deps = [](const std::vector<Literal>& a, const std::vector<Literal>& b,
                         std::vector<Literal>& out) -> bool {
        out = a;
        for (Literal l : b) push_unique_lit(out, l);
        return out.size() <= 10;
    };

    std::unordered_map<Term*, Iv, TermPtrHash, TermPtrEq> ivs;
    std::vector<Term*> iv_order;
    auto seed_term = [&](Term* t, bool is_int) {
        if (ivs.count(t)) return;
        Iv iv;
        iv.is_int = is_int;
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        if (aff.is_constant()) {
            iv.has_lo = iv.has_hi = true;
            iv.lo = iv.hi = aff.constant();
            ivs.emplace(t, std::move(iv));
            iv_order.push_back(t);
            return;
        }
        Rational off, sc;
        LinVar* v = linar_.find_existing_affine_var(aff, off, sc);
        if (v && !sc.is_zero()) {
            auto apply = [&](const InfinitesimalNumber& b, bool is_lo, Literal reason) {
                if (!b.is_finite() || reason.is_null()) return;
                Rational val = off.add(sc.mul(b.real()));
                bool strict = (b.eps() != 0);
                bool eff_lo = sc.signum() > 0 ? is_lo : !is_lo;
                if (is_int && strict) {
                    val = eff_lo ? val.floor().add(Rational::one()) : val.ceil().sub(Rational::one());
                    strict = false;
                }
                if (eff_lo) {
                    iv.has_lo = true; iv.lo = val; iv.lo_s = strict;
                    iv.lo_deps.clear(); iv.lo_deps.push_back(reason);
                } else {
                    iv.has_hi = true; iv.hi = val; iv.hi_s = strict;
                    iv.hi_deps.clear(); iv.hi_deps.push_back(reason);
                }
            };
            apply(v->lower, true, v->lower_reason);
            apply(v->upper, false, v->upper_reason);
        }
        ivs.emplace(t, std::move(iv));
        iv_order.push_back(t);
    };

    for (const auto& p : products_) {
        seed_term(p.prod, p.is_int);
        seed_term(p.x, p.is_int);
        seed_term(p.y, p.is_int);
    }

    auto check_empty = [&](Term* t, const Iv& iv) -> bool {
        if (!iv.has_lo || !iv.has_hi) return false;
        if (iv.lo > iv.hi || (iv.lo == iv.hi && (iv.lo_s || iv.hi_s))) {
            std::vector<Literal> clause;
            for (Literal l : iv.lo_deps) push_unique_lit(clause, l.negate());
            for (Literal l : iv.hi_deps) push_unique_lit(clause, l.negate());
            if (!clause.empty()) {
                emit_clause(std::move(clause), key_lit("icp_e", t, nullptr, &iv.lo, &iv.hi), budget, out_conflict);
                return out_conflict != nullptr;
            }
        }
        return false;
    };

    auto update_lo = [&](Term* t, Rational val, bool strict, const std::vector<Literal>& deps, bool& changed) -> bool {
        Iv& iv = ivs[t];
        if (iv.is_int) {
            if (strict) { val = val.floor().add(Rational::one()); strict = false; }
            else if (!val.is_integral()) { val = val.ceil(); }
        }
        bool better = !iv.has_lo || val > iv.lo || (val == iv.lo && strict && !iv.lo_s);
        if (!better) return false;
        if (deps.size() > 10) return false;
        iv.has_lo = true; iv.lo = val; iv.lo_s = strict; iv.lo_deps = deps;
        changed = true;
        return check_empty(t, iv);
    };
    auto update_hi = [&](Term* t, Rational val, bool strict, const std::vector<Literal>& deps, bool& changed) -> bool {
        Iv& iv = ivs[t];
        if (iv.is_int) {
            if (strict) { val = val.ceil().sub(Rational::one()); strict = false; }
            else if (!val.is_integral()) { val = val.floor(); }
        }
        bool better = !iv.has_hi || val < iv.hi || (val == iv.hi && strict && !iv.hi_s);
        if (!better) return false;
        if (deps.size() > 10) return false;
        iv.has_hi = true; iv.hi = val; iv.hi_s = strict; iv.hi_deps = deps;
        changed = true;
        return check_empty(t, iv);
    };

    bool added = false;
    for (int iter = 0; iter < 6 && !out_conflict; ++iter) {
        bool changed = false;
        for (const auto& p : products_) {
            const Iv ix = ivs[p.x];
            const Iv iy = ivs[p.y];
            const Iv im = ivs[p.prod];
            if (p.x == p.y) {
                // Forward square m = x^2
                if (ix.has_lo && ix.has_hi) {
                    std::vector<Literal> deps;
                    if (merge_deps(ix.lo_deps, ix.hi_deps, deps)) {
                        Rational l2 = ix.lo.mul(ix.lo), h2 = ix.hi.mul(ix.hi);
                        Rational nlo, nhi;
                        bool nlo_s = false, nhi_s = false;
                        if (ix.lo.signum() <= 0 && ix.hi.signum() >= 0) {
                            nlo = Rational::zero(); nlo_s = false;
                        } else if (l2 <= h2) {
                            nlo = l2; nlo_s = ix.lo_s;
                        } else {
                            nlo = h2; nlo_s = ix.hi_s;
                        }
                        if (l2 >= h2) { nhi = l2; nhi_s = ix.lo_s; }
                        else { nhi = h2; nhi_s = ix.hi_s; }
                        if (update_lo(p.prod, nlo, nlo_s, deps, changed) && out_conflict) return true;
                        if (update_hi(p.prod, nhi, nhi_s, deps, changed) && out_conflict) return true;
                    }
                } else if (ix.has_lo && ix.lo.signum() > 0) {
                    if (update_lo(p.prod, ix.lo.mul(ix.lo), ix.lo_s, ix.lo_deps, changed) && out_conflict) return true;
                } else if (ix.has_hi && ix.hi.signum() < 0) {
                    if (update_lo(p.prod, ix.hi.mul(ix.hi), ix.hi_s, ix.hi_deps, changed) && out_conflict) return true;
                }
                // Backward sqrt
                if (im.has_hi && im.hi.signum() >= 0) {
                    Rational r;
                    if (p.is_int) {
                        BigInt ci = im.hi_s ? (im.hi.ceil().numerator() - BigInt(1)) : im.hi.floor().numerator();
                        if (ci.signum() >= 0) {
                            BigInt s; mpz_sqrt(s.raw(), ci.raw());
                            r = Rational::value_of(s);
                        }
                    } else {
                        r = ceil_sqrt_rat(im.hi);
                    }
                    if (update_hi(p.x, r, false, im.hi_deps, changed) && out_conflict) return true;
                    if (update_lo(p.x, r.negate(), false, im.hi_deps, changed) && out_conflict) return true;
                }
                if (im.has_lo && im.lo.signum() > 0) {
                    Rational r = p.is_int ? [&]() {
                        BigInt ci = im.lo_s ? (im.lo.floor().numerator() + BigInt(1)) : im.lo.ceil().numerator();
                        BigInt s; bool ex = is_exact_int_sqrt(ci, s);
                        return Rational::value_of(ex ? s : (s + BigInt::one()));
                    }() : floor_sqrt_rat(im.lo);
                    if (ix.has_lo && ix.lo > r.negate()) {
                        std::vector<Literal> deps;
                        if (merge_deps(im.lo_deps, ix.lo_deps, deps)) {
                            if (update_lo(p.x, r, false, deps, changed) && out_conflict) return true;
                        }
                    } else if (ix.has_hi && ix.hi < r) {
                        std::vector<Literal> deps;
                        if (merge_deps(im.lo_deps, ix.hi_deps, deps)) {
                            if (update_hi(p.x, r.negate(), false, deps, changed) && out_conflict) return true;
                        }
                    }
                }
                continue;
            }
            // Forward mul m = x * y on finite boxes
            if (ix.has_lo && ix.has_hi && iy.has_lo && iy.has_hi) {
                std::vector<Literal> d1, deps;
                if (merge_deps(ix.lo_deps, ix.hi_deps, d1) && merge_deps(d1, iy.lo_deps, deps) &&
                    merge_deps(deps, iy.hi_deps, deps)) {
                    struct Corner { Rational v; bool s; };
                    auto corner_strict = [](const Rational& a, bool as,
                                            const Rational& b, bool bs) noexcept -> bool {
                        // A closed zero factor attains 0 regardless of the other factor's openness,
                        // e.g. (3, 3.5) * [0, 0] = [0, 0], never the empty interval (0, 0).
                        if ((a.is_zero() && !as) || (b.is_zero() && !bs)) return false;
                        return as || bs;
                    };
                    std::array<Corner, 4> cs = {{
                        {ix.lo.mul(iy.lo), corner_strict(ix.lo, ix.lo_s, iy.lo, iy.lo_s)},
                        {ix.lo.mul(iy.hi), corner_strict(ix.lo, ix.lo_s, iy.hi, iy.hi_s)},
                        {ix.hi.mul(iy.lo), corner_strict(ix.hi, ix.hi_s, iy.lo, iy.lo_s)},
                        {ix.hi.mul(iy.hi), corner_strict(ix.hi, ix.hi_s, iy.hi, iy.hi_s)},
                    }};
                    Corner mn = cs[0], mx = cs[0];
                    for (int k = 1; k < 4; ++k) {
                        if (cs[k].v < mn.v || (cs[k].v == mn.v && !cs[k].s && mn.s)) mn = cs[k];
                        if (cs[k].v > mx.v || (cs[k].v == mx.v && !cs[k].s && mx.s)) mx = cs[k];
                    }
                    if (update_lo(p.prod, mn.v, mn.s, deps, changed) && out_conflict) return true;
                    if (update_hi(p.prod, mx.v, mx.s, deps, changed) && out_conflict) return true;
                }
            }
            // Backward division x = m / y when 0 is outside [y_lo, y_hi]
            auto back_div = [&](Term* num_t, Term* den_t, const Iv& iden, Term* q_t) -> bool {
                bool pos = iden.has_lo && (iden.lo.signum() > 0 || (iden.lo.is_zero() && iden.lo_s));
                bool neg = iden.has_hi && (iden.hi.signum() < 0 || (iden.hi.is_zero() && iden.hi_s));
                if (!pos && !neg) return false;
                if (!im.has_lo || !im.has_hi || !iden.has_lo || !iden.has_hi) return false;
                if (iden.lo.is_zero() || iden.hi.is_zero()) return false;
                (void)num_t; (void)den_t;
                std::vector<Literal> d1, deps;
                if (!merge_deps(im.lo_deps, im.hi_deps, d1) || !merge_deps(d1, iden.lo_deps, deps) ||
                    !merge_deps(deps, iden.hi_deps, deps)) return false;
                std::array<Rational, 4> cs = {{
                    im.lo.div(iden.lo), im.lo.div(iden.hi),
                    im.hi.div(iden.lo), im.hi.div(iden.hi)
                }};
                Rational mn = cs[0], mx = cs[0];
                for (int k = 1; k < 4; ++k) { if (cs[k] < mn) mn = cs[k]; if (cs[k] > mx) mx = cs[k]; }
                if (update_lo(q_t, mn, false, deps, changed) && out_conflict) return true;
                if (update_hi(q_t, mx, false, deps, changed) && out_conflict) return true;
                return false;
            };
            if (back_div(p.prod, p.y, iy, p.x)) return true;
            if (back_div(p.prod, p.x, ix, p.y)) return true;
        }
        if (!changed) break;
    }

    // Emit any derived bounds that tighten violated variables in the current model
    for (Term* t : iv_order) {
        const Iv& iv = ivs.at(t);
        if (SMTAffineTerm::from_term(t).is_constant()) continue;
        Rational mv = linar_.get_model_value(t);
        if (iv.has_lo && !iv.lo_deps.empty() && (mv < iv.lo || (mv == iv.lo && iv.lo_s))) {
            std::vector<Literal> clause;
            for (Literal l : iv.lo_deps) push_unique_lit(clause, l.negate());
            clause.push_back(mk_var_ge(t, iv.lo, iv.lo_s, iv.is_int));
            added |= emit_clause(std::move(clause), key_lit("icp_lo", t, nullptr, &iv.lo), budget, out_conflict);
            if (out_conflict) return true;
        }
        if (iv.has_hi && !iv.hi_deps.empty() && (mv > iv.hi || (mv == iv.hi && iv.hi_s))) {
            std::vector<Literal> clause;
            for (Literal l : iv.hi_deps) push_unique_lit(clause, l.negate());
            clause.push_back(mk_var_le(t, iv.hi, iv.hi_s, iv.is_int));
            added |= emit_clause(std::move(clause), key_lit("icp_hi", t, nullptr, &iv.hi), budget, out_conflict);
            if (out_conflict) return true;
        }
    }
    return added;
}

bool NonlinearSolve::run_candidate_icp(int& budget, Clause*& out_conflict) {
#ifdef HELIX_HAS_LIBPOLY
    if (products_.empty()) return false;

    // 1. Expand products into multivariate polynomials over non-product LinVar IDs.
    std::unordered_map<Term*, MPoly, TermPtrHash, TermPtrEq> tpoly;
    auto resolve_term_mpoly = [&](Term* t, MPoly& out) -> bool {
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        if (aff.is_constant()) {
            out = mpoly_const(aff.constant());
            return true;
        }
        if (auto it = tpoly.find(t); it != tpoly.end()) {
            out = it->second;
            return true;
        }
        MPoly acc = mpoly_const(aff.constant());
        for (const auto& ent : aff.summands()) {
            Term* st = ent.key;
            const Rational& sc = ent.value;
            auto jt = tpoly.find(st);
            if (jt != tpoly.end()) {
                acc = mpoly_add_scaled(acc, sc, jt->second);
            } else {
                Rational o, s;
                LinVar* lv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(st), o, s);
                if (!lv || lv->is_slack) return false;
                // st = o + s * lv
                if (!o.is_zero()) acc = mpoly_add_scaled(acc, sc, mpoly_const(o));
                if (!s.is_zero()) acc = mpoly_add_scaled(acc, sc.mul(s), mpoly_var(lv->id));
            }
        }
        out = std::move(acc);
        return true;
    };

    for (const LinVar* v : linar_.vars()) {
        if (!v->is_slack && v->term) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(v->term);
            if (aff.is_constant()) tpoly[v->term] = mpoly_const(aff.constant());
        }
    }
    for (int pass = 0; pass < 4; ++pass) {
        bool prog = false;
        for (const auto& p : products_) {
            if (tpoly.count(p.prod)) continue;
            MPoly mx, my;
            if (!resolve_term_mpoly(p.x, mx) || !resolve_term_mpoly(p.y, my)) continue;
            bool ok = false;
            MPoly mp = mpoly_mul(mx, my, ok, 6, 48);
            if (ok) {
                tpoly.emplace(p.prod, std::move(mp));
                prog = true;
            }
        }
        if (!prog) break;
    }

    // 2. Map active LinVar IDs to dense CandidateIcp variables & Literal origins to dense IDs.
    nl_icp::CandidateIcp icp;
    std::unordered_map<uint32_t, uint32_t> lv_to_icp;
    std::vector<LinVar*> icp_to_lv;

    auto get_icp_var = [&](uint32_t lvid) -> uint32_t {
        if (auto it = lv_to_icp.find(lvid); it != lv_to_icp.end()) return it->second;
        LinVar* lv = linar_.vars()[lvid];
        const uint32_t iv = icp.add_var(lv->is_int);
        lv_to_icp.emplace(lvid, iv);
        icp_to_lv.push_back(lv);
        return iv;
    };

    std::vector<Literal> origin_lits;
    std::unordered_map<Literal, int32_t, LiteralHash> lit_to_origin;
    auto reg_origin = [&](Literal lit) -> int32_t {
        if (lit.is_null()) return -1;
        if (auto it = lit_to_origin.find(lit); it != lit_to_origin.end()) return it->second;
        const int32_t id = static_cast<int32_t>(origin_lits.size());
        origin_lits.push_back(lit);
        lit_to_origin.emplace(lit, id);
        return id;
    };

    auto mpoly_to_icp_poly = [&](const MPoly& mp, nl_icp::IcpPoly& out) -> bool {
        if (mp.size() > 64) return false;
        BigInt lcm_den = BigInt::one();
        for (const auto& [_, c] : mp) {
            if (!c.is_rational()) return false;
            if (!c.denominator().is_one()) {
                BigInt g = BigInt::gcd(lcm_den, c.denominator());
                lcm_den = (lcm_den / g) * c.denominator();
                if (lcm_den.bit_length() > 128) return false;
            }
        }
        out.terms.clear();
        out.terms.reserve(mp.size());
        for (const auto& [mon, c] : mp) {
            if (c.is_zero()) continue;
            BigInt scaled = c.numerator() * (lcm_den / c.denominator());
            if (scaled.is_zero()) continue;
            nl_icp::IcpMono im;
            im.coeff = std::move(scaled);
            im.vars.reserve(mon.vars.size());
            for (const auto& [lvid, exp] : mon.vars) {
                im.vars.emplace_back(get_icp_var(lvid), static_cast<uint32_t>(exp));
            }
            out.terms.push_back(std::move(im));
        }
        return true;
    };

    auto emit_icp_conflict = [&]() -> bool {
        std::vector<Literal> clause;
        for (int32_t oid : icp.conflict_origins()) {
            if (oid >= 0 && static_cast<size_t>(oid) < origin_lits.size()) {
                push_unique_lit(clause, origin_lits[static_cast<size_t>(oid)].negate());
            }
        }
        if (clause.empty()) return false;
        std::ostringstream ks;
        ks << "cicp_c";
        for (Literal l : clause) ks << "_" << l.raw();
        emit_clause(std::move(clause), ks.str(), budget, out_conflict);
        return out_conflict != nullptr;
    };

    // 3. Seed direct base variable bounds first so multi-var constraints start with tight boxes.
    const auto& lvars = linar_.vars();
    for (LinVar* v : lvars) {
        if (v->is_slack || !v->term) continue;
        if (tpoly.count(v->term)) continue; // expanded product var: handled as polynomial constraint below
        if (!v->lower.is_finite() && !v->upper.is_finite()) continue;
        const uint32_t iv = get_icp_var(v->id);
        if (v->lower.is_finite() && !v->lower_reason.is_null()) {
            const int32_t oid = reg_origin(v->lower_reason);
            if (!icp.set_initial_lower(iv, v->lower.real(), v->lower.eps() != 0, oid)) {
                return emit_icp_conflict();
            }
        }
        if (v->upper.is_finite() && !v->upper_reason.is_null()) {
            const int32_t oid = reg_origin(v->upper_reason);
            if (!icp.set_initial_upper(iv, v->upper.real(), v->upper.eps() != 0, oid)) {
                return emit_icp_conflict();
            }
        }
    }

    // 4. Add bounded slack vars and bounded expanded product vars as multivariate polynomial constraints.
    size_t added_cstrs = 0;
    for (LinVar* v : lvars) {
        if (added_cstrs >= 128) break;
        const bool has_lo = v->lower.is_finite() && !v->lower_reason.is_null();
        const bool has_hi = v->upper.is_finite() && !v->upper_reason.is_null();
        if (!has_lo && !has_hi) continue;

        MPoly vp;
        bool is_interesting = false;
        if (!v->is_slack && v->term) {
            auto it = tpoly.find(v->term);
            if (it == tpoly.end()) continue; // already seeded above
            vp = it->second;
            is_interesting = true;
        } else if (v->is_slack && !v->def.empty() && v->def.size() <= 16) {
            bool ok = true;
            for (const auto& [cid, coeff] : v->def) {
                LinVar* cv = lvars[cid];
                if (!cv->is_slack && cv->term) {
                    auto it = tpoly.find(cv->term);
                    if (it != tpoly.end()) {
                        vp = mpoly_add_scaled(vp, coeff, it->second);
                        is_interesting = true;
                        if (vp.size() > 64) { ok = false; break; }
                        continue;
                    }
                }
                vp = mpoly_add_scaled(vp, coeff, mpoly_var(cid));
                if (vp.size() > 64) { ok = false; break; }
            }
            if (!ok) continue;
        } else {
            continue;
        }
        if (!is_interesting && (!v->is_slack || v->def.size() < 2)) continue;

        // Equal lower & upper bound with same or two reasons: emit both inequalities (or EQ if same reason).
        if (has_lo && has_hi && v->lower.eps() == 0 && v->upper.eps() == 0 &&
            v->lower.real() == v->upper.real() && v->lower_reason == v->upper_reason) {
            MPoly diff = mpoly_add_scaled(vp, Rational::mone(), mpoly_const(v->lower.real()));
            nl_icp::IcpPoly ip;
            if (mpoly_to_icp_poly(diff, ip)) {
                ++added_cstrs;
                if (!icp.add_constraint(ip, nl_icp::IcpRel::EQ, reg_origin(v->lower_reason))) {
                    return emit_icp_conflict();
                }
            }
            continue;
        }

        if (has_lo) {
            MPoly diff = mpoly_add_scaled(vp, Rational::mone(), mpoly_const(v->lower.real()));
            nl_icp::IcpPoly ip;
            if (mpoly_to_icp_poly(diff, ip)) {
                ++added_cstrs;
                const nl_icp::IcpRel rel = (v->lower.eps() != 0) ? nl_icp::IcpRel::GT : nl_icp::IcpRel::GE;
                if (!icp.add_constraint(ip, rel, reg_origin(v->lower_reason))) {
                    return emit_icp_conflict();
                }
            }
        }
        if (has_hi) {
            MPoly diff = mpoly_add_scaled(vp, Rational::mone(), mpoly_const(v->upper.real()));
            nl_icp::IcpPoly ip;
            if (mpoly_to_icp_poly(diff, ip)) {
                ++added_cstrs;
                const nl_icp::IcpRel rel = (v->upper.eps() != 0) ? nl_icp::IcpRel::LT : nl_icp::IcpRel::LE;
                if (!icp.add_constraint(ip, rel, reg_origin(v->upper_reason))) {
                    return emit_icp_conflict();
                }
            }
        }
    }

    // 5. Run fixpoint contraction rounds.
    if (!icp.propagate()) return false;
    if (icp.has_conflict()) {
        return emit_icp_conflict();
    }

    // 6. Emit tightened bound lemmas that refute the current Simplex model value.
    bool added = false;
    std::vector<int32_t> orig_ids;
    for (uint32_t iv = 0; iv < icp.num_vars() && budget > 0 && !out_conflict; ++iv) {
        LinVar* lv = icp_to_lv[iv];
        if (!lv || lv->is_slack || !lv->term) continue;
        const auto& bound = icp.interval(iv);
        const Rational mv = linar_.get_model_value(lv->term);

        if (icp.lo_improved(iv) && bound.has_lo &&
            (mv < bound.lo || (mv == bound.lo && bound.lo_open))) {
            if (icp.collect_lo_origins(iv, orig_ids, 10) && !orig_ids.empty()) {
                std::vector<Literal> clause;
                for (int32_t oid : orig_ids) {
                    push_unique_lit(clause, origin_lits[static_cast<size_t>(oid)].negate());
                }
                clause.push_back(mk_var_ge(lv->term, bound.lo, bound.lo_open, lv->is_int));
                added |= emit_clause(std::move(clause), key_lit("cicp_lo", lv->term, nullptr, &bound.lo),
                                     budget, out_conflict);
                if (out_conflict) return true;
            }
        }
        if (icp.hi_improved(iv) && bound.has_hi &&
            (mv > bound.hi || (mv == bound.hi && bound.hi_open))) {
            if (icp.collect_hi_origins(iv, orig_ids, 10) && !orig_ids.empty()) {
                std::vector<Literal> clause;
                for (int32_t oid : orig_ids) {
                    push_unique_lit(clause, origin_lits[static_cast<size_t>(oid)].negate());
                }
                clause.push_back(mk_var_le(lv->term, bound.hi, bound.hi_open, lv->is_int));
                added |= emit_clause(std::move(clause), key_lit("cicp_hi", lv->term, nullptr, &bound.hi),
                                     budget, out_conflict);
                if (out_conflict) return true;
            }
        }
    }
    return added;
#else
    (void)budget;
    (void)out_conflict;
    return false;
#endif
}

bool NonlinearSolve::check_modular_unsat(int& budget, Clause*& out_conflict) {
    if (products_.empty()) return false;
    // Key polynomial maps by Term* so intermediate chain terms (e.g. x*x*x inside x*x*x*x)
    // propagate even when they have no standalone LinVar in LinArSolve!
    std::unordered_map<Term*, MPoly, TermPtrHash, TermPtrEq> tpoly;
    auto resolve_term_mpoly = [&](Term* t, MPoly& out) -> bool {
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        if (aff.is_constant()) {
            out = mpoly_const(aff.constant());
            return true;
        }
        if (auto it = tpoly.find(t); it != tpoly.end()) {
            out = it->second;
            return true;
        }
        MPoly acc = mpoly_const(aff.constant());
        for (const auto& ent : aff.summands()) {
            Term* st = ent.key;
            const Rational& sc = ent.value;
            auto jt = tpoly.find(st);
            if (jt != tpoly.end()) {
                acc = mpoly_add_scaled(acc, sc, jt->second);
            } else {
                Rational o, s;
                LinVar* lv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(st), o, s);
                if (!lv || lv->is_slack || !lv->is_int) return false;
                if (!o.is_zero()) acc = mpoly_add_scaled(acc, sc, mpoly_const(o));
                if (!s.is_zero()) acc = mpoly_add_scaled(acc, sc.mul(s), mpoly_var(lv->id));
            }
        }
        out = std::move(acc);
        return true;
    };
    for (const LinVar* v : linar_.vars()) {
        if (!v->is_int) continue;
        if (!v->is_slack && v->term) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(v->term);
            if (aff.is_constant()) tpoly[v->term] = mpoly_const(aff.constant());
            else tpoly[v->term] = mpoly_var(v->id);
        }
    }
    for (int pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (const auto& p : products_) {
            if (!p.is_int) continue;
            MPoly px, py;
            if (!resolve_term_mpoly(p.x, px) || !resolve_term_mpoly(p.y, py)) continue;
            bool ok = false;
            MPoly pm = mpoly_mul(px, py, ok, 6, 20);
            if (!ok) continue;
            auto it = tpoly.find(p.prod);
            if (it == tpoly.end()) {
                tpoly[p.prod] = std::move(pm);
                changed = true;
            } else {
                Rational mo, ms;
                LinVar* mv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(p.prod), mo, ms);
                bool is_self = (mv && mo.is_zero() && ms.is_one() && it->second.size() == 1 &&
                                it->second.begin()->first.vars.size() == 1 &&
                                it->second.begin()->first.vars[0].first == mv->id &&
                                it->second.begin()->first.vars[0].second == 1 &&
                                it->second.begin()->second.is_one());
                if (is_self) {
                    tpoly[p.prod] = std::move(pm);
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
    std::unordered_map<uint32_t, MPoly> vpoly;
    for (const LinVar* v : linar_.vars()) {
        if (!v->is_int || v->is_slack || !v->term) continue;
        auto it = tpoly.find(v->term);
        if (it != tpoly.end()) vpoly[v->id] = it->second;
    }

    // Collect active integer polynomial equalities P(x) = 0
    struct EqSys {
        MPoly poly;
        std::vector<Literal> guards;
        std::vector<uint32_t> vars;
    };
    std::vector<EqSys> eqs;
    std::unordered_set<uint32_t> all_vars_set;

    for (const LinVar* v : linar_.vars()) {
        if (!v->is_int) continue;
        if (!v->lower.is_finite() || !v->upper.is_finite()) continue;
        if (v->lower != v->upper || v->lower_is_strict || v->upper_is_strict) continue;
        if (v->lower.eps() != 0 || !v->lower.real().is_integral()) continue;
        if (v->lower_reason.is_null() || v->upper_reason.is_null()) continue;

        MPoly p;
        if (!v->is_slack) {
            auto it = vpoly.find(v->id);
            if (it == vpoly.end()) continue;
            p = it->second;
        } else {
            bool ok = true;
            for (const auto& [vid, coeff] : v->def) {
                auto it = vpoly.find(vid);
                if (it == vpoly.end()) { ok = false; break; }
                p = mpoly_add_scaled(p, coeff, it->second);
            }
            if (!ok) continue;
        }
        p = mpoly_add_scaled(p, Rational::mone(), mpoly_const(v->lower.real()));
        if (p.empty()) continue;

        // Require all coefficients integral (after positive LCM scaling)
        BigInt lcm_d = BigInt::one();
        for (const auto& [mon, c] : p) lcm_d = BigInt::lcm(lcm_d, c.denominator());
        if (!lcm_d.is_one()) {
            Rational sc = Rational::value_of(lcm_d);
            for (auto& [mon, c] : p) c = c.mul(sc);
        }

        EqSys es;
        es.poly = std::move(p);
        push_unique_lit(es.guards, v->lower_reason.negate());
        push_unique_lit(es.guards, v->upper_reason.negate());
        for (const auto& [mon, c] : es.poly) {
            for (const auto& [vid, exp] : mon.vars) {
                es.vars.push_back(vid);
            }
        }
        std::sort(es.vars.begin(), es.vars.end());
        es.vars.erase(std::unique(es.vars.begin(), es.vars.end()), es.vars.end());
        if (es.vars.empty() || es.vars.size() > 6) continue;
        // Skip trivial single-var linear equations already handled by LinArSolve
        if (es.vars.size() == 1 && es.poly.size() <= 2) {
            bool has_nl = false;
            for (const auto& [mon, c] : es.poly) if (mon.total_deg() >= 2) has_nl = true;
            if (!has_nl && v->lower.real().is_zero()) continue;
        }
        eqs.push_back(std::move(es));
        if (eqs.size() >= 12) break;
    }

    auto test_system_mod = [&](const std::vector<const EqSys*>& sys, int M, bool& refuted) -> bool {
        refuted = false;
        std::vector<uint32_t> vars;
        for (const EqSys* e : sys) {
            for (uint32_t vid : e->vars) vars.push_back(vid);
        }
        std::sort(vars.begin(), vars.end());
        vars.erase(std::unique(vars.begin(), vars.end()), vars.end());
        if (vars.empty() || vars.size() > 6) return false;
        uint64_t combos = 1;
        for (size_t i = 0; i < vars.size(); ++i) {
            combos *= static_cast<uint64_t>(M);
            if (combos > 4096) return false;
        }
        std::unordered_map<uint32_t, size_t> vidx;
        for (size_t i = 0; i < vars.size(); ++i) vidx[vars[i]] = i;

        struct FastTerm {
            int64_t coeff;
            std::vector<std::pair<size_t, int>> factors;
        };
        std::vector<std::vector<FastTerm>> fsys;
        fsys.reserve(sys.size());
        BigInt bm(M);
        for (const EqSys* e : sys) {
            std::vector<FastTerm> ft;
            for (const auto& [mon, c] : e->poly) {
                int64_t cm = BigInt::smt_mod(c.numerator(), bm).to_i64();
                if (cm == 0) continue;
                FastTerm t{cm, {}};
                for (const auto& [vid, exp] : mon.vars) {
                    t.factors.emplace_back(vidx[vid], exp);
                }
                ft.push_back(std::move(t));
            }
            if (ft.empty()) return false;
            fsys.push_back(std::move(ft));
        }

        std::vector<int64_t> assign(vars.size(), 0);
        for (uint64_t mask = 0; mask < combos; ++mask) {
            uint64_t tmp = mask;
            for (size_t i = 0; i < vars.size(); ++i) {
                assign[i] = static_cast<int64_t>(tmp % static_cast<uint64_t>(M));
                tmp /= static_cast<uint64_t>(M);
            }
            bool all_ok = true;
            for (const auto& eq : fsys) {
                int64_t sum = 0;
                for (const auto& t : eq) {
                    int64_t prod = t.coeff;
                    for (const auto& [idx, exp] : t.factors) {
                        for (int e = 0; e < exp; ++e) prod = (prod * assign[idx]) % M;
                    }
                    sum = (sum + prod) % M;
                }
                if (sum != 0) { all_ok = false; break; }
            }
            if (all_ok) return false; // found modular solution
        }
        refuted = true;
        return true;
    };

    static constexpr int MODS[] = {2, 3, 4, 5, 8, 9};
    // First test individual equations (smallest conflict clause!)
    for (const auto& e : eqs) {
        bool has_nl = false;
        for (const auto& [mon, c] : e.poly) if (mon.total_deg() >= 2) has_nl = true;
        if (!has_nl && e.vars.size() == 1) continue;
        std::vector<const EqSys*> one{&e};
        for (int M : MODS) {
            bool refuted = false;
            if (test_system_mod(one, M, refuted) && refuted) {
                std::string key = "mod1:" + std::to_string(M);
                for (Literal g : e.guards) key += ":" + std::to_string(g.raw());
                emit_clause(e.guards, key, budget, out_conflict);
                if (out_conflict) return true;
                break;
            }
        }
    }
    // Then test the combined nonlinear integer equation set (catches e.g. x^2 - 2*y = 1 /\ y = 2*z)
    if (eqs.size() >= 2) {
        std::vector<const EqSys*> all;
        std::vector<Literal> clause;
        bool any_nl = false;
        for (const auto& e : eqs) {
            for (const auto& [mon, c] : e.poly) if (mon.total_deg() >= 2) any_nl = true;
            all.push_back(&e);
            for (Literal g : e.guards) push_unique_lit(clause, g);
        }
        if (any_nl) {
            for (int M : MODS) {
                bool refuted = false;
                if (test_system_mod(all, M, refuted) && refuted) {
                    std::string key = "modA:" + std::to_string(M);
                    for (Literal g : clause) key += ":" + std::to_string(g.raw());
                    emit_clause(clause, key, budget, out_conflict);
                    if (out_conflict) return true;
                    break;
                }
            }
        }
    }
    return false;
}

bool NonlinearSolve::check_hyperbolic_factoring(int& budget, Clause*& out_conflict) {
    if (products_.empty()) return false;
    // Map each product m = x * y (distinct int base vars) -> linear variables containing it
    std::unordered_map<uint32_t, const Product*> prod_by_vid;
    for (const auto& p : products_) {
        if (!p.is_int || p.x == p.y) continue;
        Rational mo, ms, xo, xs, yo, ys;
        LinVar* mv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(p.prod), mo, ms);
        LinVar* xv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(p.x), xo, xs);
        LinVar* yv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(p.y), yo, ys);
        if (!mv || !ms.is_one() || !mo.is_zero()) continue;
        if (!xv || !yv || xv == yv || !xs.is_one() || !ys.is_one() || !xo.is_zero() || !yo.is_zero()) continue;
        prod_by_vid[mv->id] = &p;
    }
    if (prod_by_vid.empty()) return false;

    bool added = false;
    const size_t nvars = linar_.vars().size();
    for (size_t vi = 0; vi < nvars; ++vi) {
        const LinVar* sv = linar_.vars()[vi];
        if (!sv->is_int || !sv->is_slack) continue;
        if (!sv->lower.is_finite() || !sv->upper.is_finite()) continue;
        if (sv->lower != sv->upper || sv->lower_is_strict || sv->upper_is_strict) continue;
        if (sv->lower.eps() != 0 || !sv->lower.real().is_integral()) continue;
        if (sv->lower_reason.is_null() || sv->upper_reason.is_null()) continue;
        if (sv->def.size() < 2 || sv->def.size() > 3) continue;

        // Match a*m + b*x + c*y = target  =>  a*x*y + b*x + c*y + (-target) = 0
        const Product* matched_p = nullptr;
        uint32_t matched_mvid = UINT32_MAX;
        Rational ca, cb, cc;
        for (const auto& [vid, coeff] : sv->def) {
            auto it = prod_by_vid.find(vid);
            if (it != prod_by_vid.end()) {
                if (matched_p) { matched_p = nullptr; break; }
                matched_p = it->second;
                matched_mvid = vid;
                ca = coeff;
            }
        }
        if (!matched_p || ca.is_zero()) continue;
        Rational xo, xs, yo, ys;
        LinVar* xv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(matched_p->x), xo, xs);
        LinVar* yv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(matched_p->y), yo, ys);
        bool ok = true;
        for (const auto& [vid, coeff] : sv->def) {
            if (vid == matched_mvid) continue;
            if (vid == xv->id) cb = cb.add(coeff);
            else if (vid == yv->id) cc = cc.add(coeff);
            else { ok = false; break; }
        }
        if (!ok || (cb.is_zero() && cc.is_zero())) continue;
        Rational cd = sv->lower.real().negate();
        // Clear denominators with positive LCM
        BigInt lcm_d = BigInt::lcm(BigInt::lcm(ca.denominator(), cb.denominator()),
                                   BigInt::lcm(cc.denominator(), cd.denominator()));
        BigInt A = ca.numerator() * (lcm_d / ca.denominator());
        BigInt B = cb.numerator() * (lcm_d / cb.denominator());
        BigInt C = cc.numerator() * (lcm_d / cc.denominator());
        BigInt D = cd.numerator() * (lcm_d / cd.denominator());
        // (A*x + C) * (A*y + B) = B*C - A*D = K
        BigInt K = B * C - A * D;
        if (K.is_zero()) {
            std::vector<Literal> clause;
            push_unique_lit(clause, sv->lower_reason.negate());
            push_unique_lit(clause, sv->upper_reason.negate());
            SMTAffineTerm axc; axc.add(Rational::value_of(A), SMTAffineTerm::from_term(matched_p->x));
            axc.add(Rational::value_of(C));
            SMTAffineTerm ayb; ayb.add(Rational::value_of(A), SMTAffineTerm::from_term(matched_p->y));
            ayb.add(Rational::value_of(B));
            clause.push_back(mk_eq(axc, Rational::zero(), true));
            clause.push_back(mk_eq(ayb, Rational::zero(), true));
            added |= emit_clause(std::move(clause), key_lit("hyp0", matched_p->prod, matched_p->x, &cd), budget, out_conflict);
            if (out_conflict) return true;
            continue;
        }
        if (!K.fits_i64_abs_safe() || !A.fits_i64_abs_safe() || !B.fits_i64_abs_safe() || !C.fits_i64_abs_safe()) continue;
        int64_t kv = K.to_i64(), ak = kv < 0 ? -kv : kv;
        if (ak > 10000) continue;
        std::vector<int64_t> divs;
        if (!get_small_divisors(ak, divs, 24)) continue;
        int64_t av = A.to_i64(), bv = B.to_i64(), cv = C.to_i64();
        std::vector<std::pair<int64_t, int64_t>> sols;
        auto try_d1 = [&](int64_t d1) {
            int64_t d2 = kv / d1;
            if ((d1 - cv) % av == 0 && (d2 - bv) % av == 0) {
                sols.emplace_back((d1 - cv) / av, (d2 - bv) / av);
            }
        };
        for (int64_t d : divs) { try_d1(d); try_d1(-d); }
        std::vector<Literal> clause;
        push_unique_lit(clause, sv->lower_reason.negate());
        push_unique_lit(clause, sv->upper_reason.negate());
        if (sols.empty()) {
            // Instant UNSAT: (A*x+C)(A*y+B)=K has no integer factor pair yielding integer (x, y)!
            emit_clause(std::move(clause), key_lit("hyp_u", matched_p->prod, matched_p->x, &cd), budget, out_conflict);
            if (out_conflict) return true;
            continue;
        }
        if (sols.size() <= 16) {
            std::vector<Literal> x_disj = clause;
            for (const auto& [sx, sy] : sols) {
                x_disj.push_back(mk_var_eq(matched_p->x, Rational::value_of(sx, 1), true));
                (void)sy;
            }
            added |= emit_clause(std::move(x_disj), key_lit("hyp_x", matched_p->prod, matched_p->x, &cd), budget, out_conflict);
            if (out_conflict) return true;
        }
    }
    return added;
}

bool NonlinearSolve::check_univariate_sturm(int& budget, Clause*& out_conflict) {
    if (products_.empty()) return false;
    // Key univariate polynomial map by Term* so intermediate chain terms (e.g. x*x*x inside x*x*x*x)
    // propagate even when they have no standalone LinVar in LinArSolve!
    struct UPoly {
        uint32_t base = UINT32_MAX; // UINT32_MAX means constant
        Poly poly;
    };
    std::unordered_map<Term*, UPoly, TermPtrHash, TermPtrEq> tupoly;
    auto resolve_term_upoly = [&](Term* t, UPoly& out) -> bool {
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        if (aff.is_constant()) {
            out = {UINT32_MAX, aff.constant().is_zero() ? Poly{} : Poly{aff.constant()}};
            return true;
        }
        if (auto it = tupoly.find(t); it != tupoly.end()) {
            out = it->second;
            return true;
        }
        uint32_t base = UINT32_MAX;
        Poly acc = aff.constant().is_zero() ? Poly{} : Poly{aff.constant()};
        for (const auto& ent : aff.summands()) {
            Term* st = ent.key;
            const Rational& sc = ent.value;
            auto jt = tupoly.find(st);
            if (jt == tupoly.end()) return false;
            if (jt->second.base != UINT32_MAX) {
                if (base == UINT32_MAX) base = jt->second.base;
                else if (base != jt->second.base) return false;
            }
            acc = poly_add(acc, poly_scale(jt->second.poly, sc));
        }
        out = {base, std::move(acc)};
        return true;
    };
    for (const LinVar* v : linar_.vars()) {
        if (!v->is_slack && v->term) {
            SMTAffineTerm aff = SMTAffineTerm::from_term(v->term);
            if (aff.is_constant()) {
                tupoly[v->term] = {UINT32_MAX, aff.constant().is_zero() ? Poly{} : Poly{aff.constant()}};
            } else {
                tupoly[v->term] = {v->id, {Rational::zero(), Rational::one()}};
            }
        }
    }
    for (int pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (const auto& p : products_) {
            UPoly ux, uy;
            if (!resolve_term_upoly(p.x, ux) || !resolve_term_upoly(p.y, uy)) continue;
            if (ux.base != UINT32_MAX && uy.base != UINT32_MAX && ux.base != uy.base) continue;
            uint32_t base = (ux.base != UINT32_MAX) ? ux.base : uy.base;
            if (poly_deg(ux.poly) + poly_deg(uy.poly) > 8) continue;
            Poly pm = poly_mul(ux.poly, uy.poly);
            auto itm = tupoly.find(p.prod);
            if (itm == tupoly.end()) {
                tupoly[p.prod] = {base, std::move(pm)};
                changed = true;
            } else {
                Rational mo, ms;
                LinVar* mv = linar_.find_existing_affine_var(SMTAffineTerm::from_term(p.prod), mo, ms);
                bool is_self = (mv && itm->second.base == mv->id &&
                                poly_deg(itm->second.poly) == 1 && itm->second.poly[0].is_zero() &&
                                itm->second.poly[1].is_one());
                if (is_self) {
                    tupoly[p.prod] = {base, std::move(pm)};
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
    std::unordered_map<uint32_t, UPoly> upoly;
    for (const LinVar* v : linar_.vars()) {
        if (v->is_slack || !v->term) continue;
        auto it = tupoly.find(v->term);
        if (it != tupoly.end()) upoly[v->id] = it->second;
    }

    bool added = false;
    const size_t nvars = linar_.vars().size();
    for (size_t vi = 0; vi < nvars; ++vi) {
        const LinVar* v = linar_.vars()[vi];
        uint32_t base = UINT32_MAX;
        Poly P;
        if (!v->is_slack) {
            auto it = upoly.find(v->id);
            if (it == upoly.end() || it->second.base == UINT32_MAX) continue;
            base = it->second.base;
            P = it->second.poly;
        } else {
            bool ok = true;
            for (const auto& [vid, coeff] : v->def) {
                auto it = upoly.find(vid);
                if (it == upoly.end()) { ok = false; break; }
                if (it->second.base != UINT32_MAX) {
                    if (base == UINT32_MAX) base = it->second.base;
                    else if (base != it->second.base) { ok = false; break; }
                }
                P = poly_add(P, poly_scale(it->second.poly, coeff));
            }
            if (!ok || base == UINT32_MAX) continue;
        }
        if (poly_deg(P) < 2) continue;
        const LinVar* bv = linar_.vars()[base];
        if (!bv->term) continue;
        bool is_int = bv->is_int;
        Rational xv = linar_.get_model_value(bv->term);

        // Case 1: Equality P(x) = c
        if (v->lower.is_finite() && v->upper.is_finite() && v->lower == v->upper &&
            !v->lower_is_strict && !v->upper_is_strict && v->lower.eps() == 0 &&
            !v->lower_reason.is_null() && !v->upper_reason.is_null()) {
            Rational c = v->lower.real();
            Poly Q = poly_sub(P, {c});
            if (!poly_eval(Q, xv).is_zero()) {
                std::vector<Literal> guards;
                push_unique_lit(guards, v->lower_reason.negate());
                push_unique_lit(guards, v->upper_reason.negate());
                Poly sf = poly_square_free(Q);
                std::vector<Poly> seq = sturm_sequence(sf);
                int nroots = sturm_total_real_roots(seq);
                if (nroots == 0) {
                    emit_clause(std::move(guards), key_lit("stm_0", bv->term, nullptr, &c), budget, out_conflict);
                    if (out_conflict) return true;
                    continue;
                }
                if (nroots > 0) {
                    std::vector<Rational> rat_roots;
                    bool got_rrt = find_rational_roots(sf, rat_roots);
                    if (got_rrt && static_cast<int>(rat_roots.size()) == nroots) {
                        std::vector<Rational> valid;
                        for (const auto& r : rat_roots) {
                            if (!is_int || r.is_integral()) valid.push_back(r);
                        }
                        if (valid.empty()) {
                            emit_clause(std::move(guards), key_lit("stm_ni", bv->term, nullptr, &c), budget, out_conflict);
                            if (out_conflict) return true;
                            continue;
                        }
                        std::vector<Literal> clause = guards;
                        for (const auto& r : valid) clause.push_back(mk_var_eq(bv->term, r, is_int));
                        added |= emit_clause(std::move(clause), key_lit("stm_rr", bv->term, nullptr, &c), budget, out_conflict);
                        if (out_conflict) return true;
                        continue;
                    }
                    // For Int with irrational roots, isolate all real roots and check candidate integers!
                    if (is_int) {
                        std::vector<RootIso> isos;
                        if (isolate_all_roots(sf, seq, isos)) {
                            std::vector<Rational> int_roots;
                            bool all_resolved = true;
                            for (const auto& iso : isos) {
                                if (iso.exact) {
                                    if (iso.lo.is_integral()) int_roots.push_back(iso.lo);
                                    continue;
                                }
                                Rational lo = iso.lo, hi = iso.hi;
                                int v_lo = sturm_var_at(seq, lo);
                                for (int k = 0; k < 24 && lo.ceil() <= hi.floor() && hi.sub(lo) > Rational::one(); ++k) {
                                    Rational mid = lo.add(hi).div(Rational::two());
                                    if (poly_eval(sf, mid).is_zero()) {
                                        if (mid.is_integral()) int_roots.push_back(mid);
                                        lo = hi = mid;
                                        break;
                                    }
                                    int v_mid = sturm_var_at(seq, mid);
                                    if (v_lo - v_mid == 1) { hi = mid; }
                                    else { lo = mid; v_lo = v_mid; }
                                }
                                if (lo != hi) {
                                    Rational cl = lo.ceil(), fl = hi.floor();
                                    if (cl <= fl) {
                                        Rational span = fl.sub(cl);
                                        if (span <= Rational::value_of(4, 1)) {
                                            for (Rational n = cl; n <= fl; n = n.add(Rational::one())) {
                                                if (poly_eval(sf, n).is_zero()) int_roots.push_back(n);
                                            }
                                        } else {
                                            all_resolved = false;
                                        }
                                    }
                                }
                            }
                            if (all_resolved) {
                                if (int_roots.empty()) {
                                    emit_clause(std::move(guards), key_lit("stm_iso0", bv->term, nullptr, &c), budget, out_conflict);
                                    if (out_conflict) return true;
                                    continue;
                                }
                                std::sort(int_roots.begin(), int_roots.end());
                                int_roots.erase(std::unique(int_roots.begin(), int_roots.end()), int_roots.end());
                                std::vector<Literal> clause = guards;
                                for (const auto& r : int_roots) clause.push_back(mk_var_eq(bv->term, r, true));
                                added |= emit_clause(std::move(clause), key_lit("stm_isoi", bv->term, nullptr, &c), budget, out_conflict);
                                if (out_conflict) return true;
                                continue;
                            }
                        }
                    } else {
                        // Real root interval enclosure bounds [min_lo, max_hi]
                        std::vector<RootIso> isos;
                        if (isolate_all_roots(sf, seq, isos) && !isos.empty()) {
                            Rational min_l = isos.front().lo, max_h = isos.back().hi;
                            for (const auto& iso : isos) {
                                if (iso.lo < min_l) min_l = iso.lo;
                                if (iso.hi > max_h) max_h = iso.hi;
                            }
                            if (xv < min_l) {
                                std::vector<Literal> clause = guards;
                                clause.push_back(mk_var_ge(bv->term, min_l, false, false));
                                added |= emit_clause(std::move(clause), key_lit("stm_rl", bv->term, nullptr, &min_l), budget, out_conflict);
                                if (out_conflict) return true;
                            }
                            if (xv > max_h) {
                                std::vector<Literal> clause = guards;
                                clause.push_back(mk_var_le(bv->term, max_h, false, false));
                                added |= emit_clause(std::move(clause), key_lit("stm_rh", bv->term, nullptr, &max_h), budget, out_conflict);
                                if (out_conflict) return true;
                            }
                        }
                    }
                }
            }
        }

        // Case 2: Inequality P(x) <= hi or < hi (equivalently Q(x) = P(x) - hi <= 0 / < 0)
        // and P(x) >= lo or > lo (equivalently Q(x) = lo - P(x) <= 0 / < 0)
        auto check_ineq = [&](const Poly& Q, bool strict_cmp, Literal reason, const char* tag) {
            if (reason.is_null()) return;
            Rational qv = poly_eval(Q, xv);
            bool violated = strict_cmp ? (qv.signum() >= 0) : (qv.signum() > 0);
            if (!violated) return;
            // Q(x) <= 0 (or < 0) is UNSAT if Q(x) > 0 everywhere (or >= 0 everywhere for strict < 0)!
            if (sturm_check_always_nonneg(Q, !strict_cmp)) {
                emit_clause({reason.negate()}, key_lit(tag, bv->term, nullptr, &Q[0]), budget, out_conflict);
                return;
            }
            // Check interval positivity when base var has finite bounds [a, b]
            bool bhl = false, bhh = false, bls = false, bhs = false;
            Rational blo, bhi;
            get_var_bounds(bv->term, bhl, blo, bls, bhh, bhi, bhs);
            if (bhl && bhh && blo < bhi && !bv->lower_reason.is_null() && !bv->upper_reason.is_null()) {
                Poly sf = poly_square_free(Q);
                std::vector<Poly> seq = sturm_sequence(sf);
                if (!seq.empty() && !poly_eval(sf, blo).is_zero() && !poly_eval(sf, bhi).is_zero() &&
                    sturm_var_at(seq, blo) == sturm_var_at(seq, bhi)) {
                    Rational mid = blo.add(bhi).div(Rational::two());
                    int ms = poly_sign_at(Q, mid);
                    if (ms > 0) {
                        std::vector<Literal> clause;
                        push_unique_lit(clause, reason.negate());
                        push_unique_lit(clause, bv->lower_reason.negate());
                        push_unique_lit(clause, bv->upper_reason.negate());
                        emit_clause(std::move(clause), key_lit("stm_iv", bv->term, nullptr, &blo, &bhi), budget, out_conflict);
                        return;
                    }
                }
            }
            // Globally valid convex tangent for even-degree P(x) (when negQ'' >= 0 everywhere)
            if (!is_int && poly_deg(P) >= 4 && poly_deg(P) % 2 == 0 &&
                xv.numerator().bit_length() <= 32 && xv.denominator().bit_length() <= 32) {
                Poly p_dd = poly_deriv(poly_deriv(P));
                if (sturm_check_always_nonneg(p_dd, false)) {
                    Rational p0 = poly_eval(P, xv);
                    Rational slope = poly_eval(poly_deriv(P), xv);
                    // v >= p0 + slope * (x - xv)  =>  v - slope*x >= p0 - slope*xv
                    SMTAffineTerm lhs;
                    if (!v->is_slack && v->term) lhs = SMTAffineTerm::from_term(v->term);
                    else {
                        for (const auto& [vid, coeff] : v->def) {
                            if (linar_.vars()[vid]->term) lhs.add(coeff, SMTAffineTerm::from_term(linar_.vars()[vid]->term));
                            else { lhs = SMTAffineTerm(); break; }
                        }
                    }
                    if (!lhs.is_constant()) {
                        lhs.add(slope.negate(), SMTAffineTerm::from_term(bv->term));
                        Rational rhs = p0.sub(slope.mul(xv));
                        added |= emit_clause({mk_ge(lhs, rhs, false, false)},
                                             key_lit("stm_cvx", bv->term, nullptr, &xv), budget, out_conflict);
                    }
                }
            }
        };
        if (v->upper.is_finite() && v->upper.eps() == 0) {
            check_ineq(poly_sub(P, {v->upper.real()}), v->upper_is_strict, v->upper_reason, "stm_ub");
            if (out_conflict) return true;
        }
        if (v->lower.is_finite() && v->lower.eps() == 0) {
            check_ineq(poly_sub({v->lower.real()}, P), v->lower_is_strict, v->lower_reason, "stm_lb");
            if (out_conflict) return true;
        }
    }
    return added;
}

bool NonlinearSolve::try_patch_monomials() {
    if (products_.empty()) return false;

    std::unordered_set<uint32_t> protected_vars;
    auto protect_term = [&](Term* t) {
        if (!t) return;
        if (LinVar* v = linar_.find_base_var(t)) {
            protected_vars.insert(v->id);
        }
    };

    // Protect all divmod/divide operands so patching never breaks non-product constraints.
    for (const auto& dm : divmods_) {
        protect_term(dm.a);
        protect_term(dm.b);
        protect_term(dm.div_t);
        protect_term(dm.mod_t);
    }
    for (const auto& dv : divides_) {
        protect_term(dv.a);
        protect_term(dv.b);
        protect_term(dv.q_t);
    }
    // Protect variables of already-satisfied products.
    for (size_t i = 0; i < products_.size(); ++i) {
        if (!prod_vals_buf_[i].violated) {
            protect_term(products_[i].prod);
            protect_term(products_[i].x);
            protect_term(products_[i].y);
        }
    }

    bool any_patched = false;
    std::vector<size_t> patched_squares;
    std::vector<size_t> failed_indices;

    auto try_patch_one = [&](size_t i) -> bool {
        const auto& p = products_[i];
        LinVar* v_prod = linar_.find_base_var(p.prod);
        LinVar* v_x = linar_.find_base_var(p.x);
        LinVar* v_y = linar_.find_base_var(p.y);
        if (!v_prod || !v_x || !v_y) return false;

        const Rational mv = linar_.get_model_value(p.prod);
        const Rational xv = linar_.get_model_value(p.x);
        const Rational yv = linar_.get_model_value(p.y);
        if (mv == xv.mul(yv)) {
            protect_term(p.prod);
            protect_term(p.x);
            protect_term(p.y);
            return true;
        }

        auto try_with_extra_protect = [&](LinVar* target, const Rational& desired,
                                          LinVar* p1, LinVar* p2) -> bool {
            if (!target) return false;
            const bool had1 = p1 && protected_vars.count(p1->id) > 0;
            const bool had2 = p2 && protected_vars.count(p2->id) > 0;
            if (p1 && p1 != target) protected_vars.insert(p1->id);
            if (p2 && p2 != target) protected_vars.insert(p2->id);
            const bool ok = linar_.try_patch_var_value(target, desired, protected_vars);
            if (!had1 && p1 && p1 != target) protected_vars.erase(p1->id);
            if (!had2 && p2 && p2 != target) protected_vars.erase(p2->id);
            return ok;
        };

        bool patched = false;
        // 1. Try shifting `prod` directly to `xv * yv`.
        if (!protected_vars.count(v_prod->id)) {
            patched = try_with_extra_protect(v_prod, xv.mul(yv), v_x, v_y);
        }
        // 2. Try shifting `x` to `mv / yv` (when x != y and yv != 0).
        if (!patched && p.x != p.y && !yv.is_zero() && !protected_vars.count(v_x->id)) {
            Rational cand = mv.div(yv);
            if (!p.is_int || cand.is_integral()) {
                patched = try_with_extra_protect(v_x, cand, v_prod, v_y);
            }
        }
        // 3. Try shifting `y` to `mv / xv` (when x != y and xv != 0).
        if (!patched && p.x != p.y && !xv.is_zero() && !protected_vars.count(v_y->id)) {
            Rational cand = mv.div(xv);
            if (!p.is_int || cand.is_integral()) {
                patched = try_with_extra_protect(v_y, cand, v_prod, v_x);
            }
        }
        // 4. For square `prod = x * x`, if `mv` is an exact rational square `r^2`, try `x = +r` or `-r`.
        if (!patched && p.x == p.y && mv.signum() >= 0 && !protected_vars.count(v_x->id)) {
            BigInt sn, sd;
            if (is_exact_int_sqrt(mv.numerator(), sn) && is_exact_int_sqrt(mv.denominator(), sd)) {
                Rational r = Rational::value_of(sn, sd);
                if (!p.is_int || r.is_integral()) {
                    patched = try_with_extra_protect(v_x, r, v_prod, nullptr);
                    if (!patched && !r.is_zero()) {
                        patched = try_with_extra_protect(v_x, r.negate(), v_prod, nullptr);
                    }
                }
            }
        }
        // 5. Joint 2-step patch for non-basic square `(x, x*x)` when `x*x` exceeds a coupled bound
        //    (e.g. `x^2 + y^2 <= 4` after Simplex pushed `x` onto the boundary). Exact rollback if
        //    shifting `prod` fails because `!v_x->is_basic` makes `v_x -> old_x` an exact inverse.
        if (!patched && p.x == p.y && !v_x->is_basic && v_x->value.eps().is_zero() &&
            !protected_vars.count(v_x->id) && !protected_vars.count(v_prod->id)) {
            const Rational old_x = v_x->value.real();
            std::vector<Rational> cands;
            if (v_x->lower.is_finite() && v_x->lower.eps() == 0) {
                cands.push_back(v_x->lower.real());
                if (!p.is_int) cands.push_back(v_x->lower.real().add(old_x).div(Rational::two()));
            }
            if (v_x->upper.is_finite() && v_x->upper.eps() == 0) {
                cands.push_back(v_x->upper.real());
                if (!p.is_int) cands.push_back(v_x->upper.real().add(old_x).div(Rational::two()));
            }
            cands.push_back(Rational::zero());
            cands.push_back(Rational::one());
            cands.push_back(Rational::mone());
            cands.push_back(old_x.floor());
            for (const Rational& r : cands) {
                if (r == old_x) continue;
                if (p.is_int && !r.is_integral()) continue;
                if (try_with_extra_protect(v_x, r, v_prod, nullptr)) {
                    if (try_with_extra_protect(v_prod, r.mul(r), v_x, nullptr)) {
                        patched = true;
                        break;
                    }
                    try_with_extra_protect(v_x, old_x, v_prod, nullptr);
                }
            }
        }

        if (patched) {
            any_patched = true;
            protect_term(p.prod);
            protect_term(p.x);
            protect_term(p.y);
            if (p.x == p.y) patched_squares.push_back(i);
        }
        return patched;
    };

    for (size_t i = 0; i < products_.size(); ++i) {
        if (!prod_vals_buf_[i].violated) continue;
        if (!try_patch_one(i)) {
            failed_indices.push_back(i);
        }
    }

    // Pass 2: If an earlier square patch consumed shared slack (e.g. `x^2 = 4` leaving no room
    // for `y^2 = 1` in `x^2 + y^2 <= 4`), shrink independent non-basic squares strictly toward
    // smaller magnitude and retry the remaining violated products.
    if (!failed_indices.empty() && !patched_squares.empty()) {
        std::unordered_map<uint32_t, uint32_t> prod_ref_count;
        for (const auto& pr : products_) {
            if (LinVar* vp = linar_.find_base_var(pr.prod)) ++prod_ref_count[vp->id];
            if (LinVar* vx = linar_.find_base_var(pr.x)) ++prod_ref_count[vx->id];
            if (pr.y != pr.x) {
                if (LinVar* vy = linar_.find_base_var(pr.y)) ++prod_ref_count[vy->id];
            }
        }
        bool shrank_any = false;
        for (size_t si : patched_squares) {
            const auto& p = products_[si];
            LinVar* v_prod = linar_.find_base_var(p.prod);
            LinVar* v_x = linar_.find_base_var(p.x);
            if (!v_prod || !v_x || v_x->is_basic || !v_x->value.eps().is_zero()) continue;
            if (prod_ref_count[v_prod->id] != 1 || prod_ref_count[v_x->id] != 1) continue;
            const Rational old_x = v_x->value.real();
            const Rational old_sq = old_x.mul(old_x);
            std::vector<Rational> cands;
            cands.push_back(Rational::zero());
            if (v_x->lower.is_finite() && v_x->lower.eps() == 0) {
                cands.push_back(v_x->lower.real());
                if (!p.is_int) cands.push_back(v_x->lower.real().add(old_x).div(Rational::two()));
            }
            if (v_x->upper.is_finite() && v_x->upper.eps() == 0) {
                cands.push_back(v_x->upper.real());
                if (!p.is_int) cands.push_back(v_x->upper.real().add(old_x).div(Rational::two()));
            }
            for (const Rational& r : cands) {
                if (p.is_int && !r.is_integral()) continue;
                Rational r_sq = r.mul(r);
                if (r_sq >= old_sq) continue;
                protected_vars.erase(v_x->id);
                protected_vars.erase(v_prod->id);
                if (linar_.try_patch_var_value(v_x, r, protected_vars)) {
                    protected_vars.insert(v_x->id);
                    if (linar_.try_patch_var_value(v_prod, r_sq, protected_vars)) {
                        protected_vars.insert(v_prod->id);
                        shrank_any = true;
                        break;
                    }
                    protected_vars.erase(v_x->id);
                    linar_.try_patch_var_value(v_x, old_x, protected_vars);
                }
                protected_vars.insert(v_x->id);
                protected_vars.insert(v_prod->id);
            }
        }
        if (shrank_any) {
            for (size_t fi : failed_indices) {
                try_patch_one(fi);
            }
        }
    }
    return any_patched;
}

bool NonlinearSolve::try_patch_divides() {
    if (divides_.empty()) return false;

    std::unordered_set<uint32_t> protected_vars;
    auto protect_term = [&](Term* t) {
        if (!t) return;
        if (LinVar* v = linar_.find_base_var(t)) {
            protected_vars.insert(v->id);
            return;
        }
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        for (const auto& se : aff.summands()) {
            if (LinVar* v = linar_.find_base_var(se.key)) protected_vars.insert(v->id);
        }
    };

    std::vector<int> dv_prod_idx(divides_.size(), -1);
    std::vector<uint8_t> is_aux_prod(products_.size(), 0);
    for (size_t di = 0; di < divides_.size(); ++di) {
        const auto& dv = divides_[di];
        for (size_t pi = 0; pi < products_.size(); ++pi) {
            const auto& p = products_[pi];
            if ((p.x == dv.b && p.y == dv.q_t) || (p.x == dv.q_t && p.y == dv.b)) {
                dv_prod_idx[di] = static_cast<int>(pi);
                is_aux_prod[pi] = 1;
                break;
            }
        }
    }
    for (const auto& dm : divmods_) {
        protect_term(dm.a);
        protect_term(dm.b);
        protect_term(dm.div_t);
        protect_term(dm.mod_t);
    }
    for (size_t pi = 0; pi < products_.size(); ++pi) {
        if (!is_aux_prod[pi] && !prod_vals_buf_[pi].violated) {
            protect_term(products_[pi].prod);
            protect_term(products_[pi].x);
            protect_term(products_[pi].y);
        }
    }

    auto try_shift = [&](LinVar* target, const Rational& desired,
                         Term* extra1, Term* extra2, LinVar* extra3 = nullptr) -> bool {
        if (!target) return false;
        std::vector<uint32_t> added_ids;
        auto add_extra = [&](Term* t) {
            if (!t) return;
            if (LinVar* v = linar_.find_base_var(t)) {
                if (v != target && protected_vars.insert(v->id).second) added_ids.push_back(v->id);
                return;
            }
            SMTAffineTerm aff = SMTAffineTerm::from_term(t);
            for (const auto& se : aff.summands()) {
                if (LinVar* v = linar_.find_base_var(se.key)) {
                    if (v != target && protected_vars.insert(v->id).second) added_ids.push_back(v->id);
                }
            }
        };
        add_extra(extra1);
        add_extra(extra2);
        if (extra3 && extra3 != target && protected_vars.insert(extra3->id).second) {
            added_ids.push_back(extra3->id);
        }
        const bool ok = linar_.try_patch_var_value(target, desired, protected_vars);
        for (uint32_t id : added_ids) protected_vars.erase(id);
        return ok;
    };

    bool any_patched = false;
    for (size_t di = 0; di < divides_.size(); ++di) {
        const auto& dv = divides_[di];
        const int pi = dv_prod_idx[di];
        LinVar* v_q = linar_.find_base_var(dv.q_t);
        LinVar* v_bq = (pi >= 0) ? linar_.find_base_var(products_[static_cast<size_t>(pi)].prod) : nullptr;
        const Rational av = linar_.get_model_value(dv.a);
        const Rational bv = linar_.get_model_value(dv.b);
        if (bv.is_zero()) {
            if (v_bq && !linar_.get_model_value(products_[static_cast<size_t>(pi)].prod).is_zero() &&
                !protected_vars.count(v_bq->id)) {
                if (try_shift(v_bq, Rational::zero(), dv.a, dv.b, v_q)) any_patched = true;
            }
            protect_term(dv.a);
            protect_term(dv.b);
            protect_term(dv.q_t);
            if (pi >= 0) protect_term(products_[static_cast<size_t>(pi)].prod);
            continue;
        }
        const Rational q_ex = av.div(bv);
        const bool q_ok = (linar_.get_model_value(dv.q_t) == q_ex);
        const bool bq_ok = (pi < 0) || (linar_.get_model_value(products_[static_cast<size_t>(pi)].prod) == av);
        if (q_ok && bq_ok) {
            protect_term(dv.a);
            protect_term(dv.b);
            protect_term(dv.q_t);
            if (pi >= 0) protect_term(products_[static_cast<size_t>(pi)].prod);
            continue;
        }
        bool patched = false;
        if (!q_ok && bq_ok && v_q && !protected_vars.count(v_q->id)) {
            patched = try_shift(v_q, q_ex, dv.a, dv.b, v_bq);
        } else if (q_ok && !bq_ok && v_bq && !protected_vars.count(v_bq->id)) {
            patched = try_shift(v_bq, av, dv.a, dv.b, v_q);
        } else if (!q_ok && !bq_ok && v_q && v_bq && !protected_vars.count(v_q->id) &&
                   !protected_vars.count(v_bq->id)) {
            if (!v_q->is_basic && v_q->value.eps().is_zero()) {
                const Rational old_q = v_q->value.real();
                if (try_shift(v_q, q_ex, dv.a, dv.b, nullptr)) {
                    if (linar_.get_model_value(products_[static_cast<size_t>(pi)].prod) == av ||
                        try_shift(v_bq, av, dv.a, dv.b, v_q)) {
                        patched = true;
                    } else {
                        try_shift(v_q, old_q, dv.a, dv.b, nullptr);
                    }
                }
            } else if (!v_bq->is_basic && v_bq->value.eps().is_zero()) {
                const Rational old_bq = v_bq->value.real();
                if (try_shift(v_bq, av, dv.a, dv.b, nullptr)) {
                    if (linar_.get_model_value(dv.q_t) == q_ex ||
                        try_shift(v_q, q_ex, dv.a, dv.b, v_bq)) {
                        patched = true;
                    } else {
                        try_shift(v_bq, old_bq, dv.a, dv.b, nullptr);
                    }
                }
            }
        }
        if (patched) any_patched = true;
        if (linar_.get_model_value(dv.q_t) == q_ex &&
            (pi < 0 || linar_.get_model_value(products_[static_cast<size_t>(pi)].prod) == av)) {
            protect_term(dv.a);
            protect_term(dv.b);
            protect_term(dv.q_t);
            if (pi >= 0) protect_term(products_[static_cast<size_t>(pi)].prod);
        }
    }
    return any_patched;
}

Clause* NonlinearSolve::check_and_refine() {
    if (!has_constraints()) {
        all_satisfied_ = true;
        return nullptr;
    }
    if (engine_.is_termination_requested()) return nullptr;
    all_satisfied_ = true;
    int budget = MAX_LEMMAS_PER_CALL;
    Clause* conflict = nullptr;
    bool any_violated = false;
    bool any_added = false;

    prod_vals_buf_.resize(products_.size());
    for (size_t i = 0; i < products_.size(); ++i) {
        const auto& p = products_[i];
        Rational mv = linar_.get_model_value(p.prod);
        Rational xv = linar_.get_model_value(p.x);
        Rational yv = linar_.get_model_value(p.y);
        bool viol = (mv != xv.mul(yv));
        prod_vals_buf_[i] = {std::move(mv), std::move(xv), std::move(yv), viol};
        if (viol) any_violated = true;
    }
    if (!any_violated) {
        for (const auto& dm : divmods_) {
            Rational bv = linar_.get_model_value(dm.b);
            if (bv.is_zero()) continue;
            Rational av = linar_.get_model_value(dm.a);
            Rational dv = linar_.get_model_value(dm.div_t);
            bool ok = av.is_integral() && bv.is_integral() && dv.is_integral() &&
                      dv.numerator() == BigInt::smt_div(av.numerator(), bv.numerator());
            if (ok && dm.mod_t) {
                Rational rv = linar_.get_model_value(dm.mod_t);
                ok = rv.is_integral() && rv.numerator() == BigInt::smt_mod(av.numerator(), bv.numerator());
            }
            if (!ok) { any_violated = true; break; }
        }
    }
    if (!any_violated) {
        for (const auto& dv : divides_) {
            Rational bv = linar_.get_model_value(dv.b);
            if (bv.is_zero()) continue;
            Rational av = linar_.get_model_value(dv.a);
            Rational qv = linar_.get_model_value(dv.q_t);
            if (bv.mul(qv) != av) { any_violated = true; break; }
        }
    }

    if (!any_violated) {
        return nullptr;
    }

    // Fast SAT path: try local feasible Simplex patching to fix violated divides/products without lemmas.
    bool did_patch = try_patch_divides();
    if (did_patch) {
        for (size_t i = 0; i < products_.size(); ++i) {
            const auto& p = products_[i];
            Rational mv = linar_.get_model_value(p.prod);
            Rational xv = linar_.get_model_value(p.x);
            Rational yv = linar_.get_model_value(p.y);
            bool viol = (mv != xv.mul(yv));
            prod_vals_buf_[i] = {std::move(mv), std::move(xv), std::move(yv), viol};
        }
    }
    did_patch |= try_patch_monomials();
    if (did_patch) {
        any_violated = false;
        for (size_t i = 0; i < products_.size(); ++i) {
            const auto& p = products_[i];
            Rational mv = linar_.get_model_value(p.prod);
            Rational xv = linar_.get_model_value(p.x);
            Rational yv = linar_.get_model_value(p.y);
            bool viol = (mv != xv.mul(yv));
            prod_vals_buf_[i] = {std::move(mv), std::move(xv), std::move(yv), viol};
            if (viol) any_violated = true;
        }
        if (!any_violated) {
            for (const auto& dm : divmods_) {
                Rational bv = linar_.get_model_value(dm.b);
                if (bv.is_zero()) continue;
                Rational av = linar_.get_model_value(dm.a);
                Rational dv = linar_.get_model_value(dm.div_t);
                bool ok = av.is_integral() && bv.is_integral() && dv.is_integral() &&
                          dv.numerator() == BigInt::smt_div(av.numerator(), bv.numerator());
                if (ok && dm.mod_t) {
                    Rational rv = linar_.get_model_value(dm.mod_t);
                    ok = rv.is_integral() && rv.numerator() == BigInt::smt_mod(av.numerator(), bv.numerator());
                }
                if (!ok) { any_violated = true; break; }
            }
        }
        if (!any_violated) {
            for (const auto& dv : divides_) {
                Rational bv = linar_.get_model_value(dv.b);
                if (bv.is_zero()) continue;
                Rational av = linar_.get_model_value(dv.a);
                Rational qv = linar_.get_model_value(dv.q_t);
                if (bv.mul(qv) != av) { any_violated = true; break; }
            }
        }
        if (!any_violated) {
            all_satisfied_ = true;
            return nullptr;
        }
    }

    // Incrementally maintain var_id -> 2-var slack indices for O(deg) lookup in refine_product()
    const auto& lvars = linar_.vars();
    if (lvars.size() < slack_index_var_count_) {
        var_two_slacks_.clear();
        slack_index_var_count_ = 0;
    }
    if (lvars.size() > slack_index_var_count_) {
        var_two_slacks_.resize(lvars.size());
        for (size_t vid = slack_index_var_count_; vid < lvars.size(); ++vid) {
            const LinVar* sv = lvars[vid];
            if (!sv->is_slack || sv->def.size() != 2) continue;
            var_two_slacks_[sv->def[0].first].push_back(static_cast<uint32_t>(vid));
            var_two_slacks_[sv->def[1].first].push_back(static_cast<uint32_t>(vid));
        }
        slack_index_var_count_ = lvars.size();
    }

    all_satisfied_ = false;
    if (rounds_ < MAX_ROUNDS && total_lemmas_ < MAX_TOTAL_LEMMAS && budget > 0) {
        // Phase 1: Exact algebraic refutations & global propagation first (solves hard UNSAT in 1 round!)
        any_added |= check_modular_unsat(budget, conflict);
        if (conflict) return conflict;
        any_added |= check_hyperbolic_factoring(budget, conflict);
        if (conflict) return conflict;
        any_added |= check_univariate_sturm(budget, conflict);
        if (conflict) return conflict;
        any_added |= run_icp(budget, conflict);
        if (conflict) return conflict;
        any_added |= run_candidate_icp(budget, conflict);
        if (conflict) return conflict;
        any_added |= check_common_factors(budget, conflict);
        if (conflict) return conflict;
    }

    // Phase 2: Incremental linearization lemmas per violated constraint
    for (size_t i = 0; i < products_.size(); ++i) {
        if (prod_vals_buf_[i].violated) {
            if (rounds_ < MAX_ROUNDS && total_lemmas_ < MAX_TOTAL_LEMMAS && budget > 0) {
                any_added |= refine_product(products_[i], budget, conflict);
                if (conflict) return conflict;
            }
        }
    }
    for (const auto& dm : divmods_) {
        Rational bv = linar_.get_model_value(dm.b);
        if (bv.is_zero()) continue;
        Rational av = linar_.get_model_value(dm.a);
        Rational dv = linar_.get_model_value(dm.div_t);
        bool ok = av.is_integral() && bv.is_integral() && dv.is_integral() &&
                  dv.numerator() == BigInt::smt_div(av.numerator(), bv.numerator());
        if (ok && dm.mod_t) {
            Rational rv = linar_.get_model_value(dm.mod_t);
            ok = rv.is_integral() && rv.numerator() == BigInt::smt_mod(av.numerator(), bv.numerator());
        }
        if (!ok) {
            if (rounds_ < MAX_ROUNDS && total_lemmas_ < MAX_TOTAL_LEMMAS && budget > 0) {
                any_added |= refine_divmod(dm, budget, conflict);
                if (conflict) return conflict;
            }
        }
    }
    for (const auto& dv : divides_) {
        Rational bv = linar_.get_model_value(dv.b);
        if (bv.is_zero()) continue;
        Rational av = linar_.get_model_value(dv.a);
        Rational qv = linar_.get_model_value(dv.q_t);
        if (bv.mul(qv) != av) {
            if (rounds_ < MAX_ROUNDS && total_lemmas_ < MAX_TOTAL_LEMMAS && budget > 0) {
                any_added |= refine_divide(dv, budget, conflict);
                if (conflict) return conflict;
            }
        }
    }

    if (any_added) ++rounds_;
    return nullptr;
}

void NonlinearSolve::push() {
    prod_marks_.push_back(products_.size());
    divmod_marks_.push_back(divmods_.size());
    divide_marks_.push_back(divides_.size());
}

void NonlinearSolve::pop() {
    if (!prod_marks_.empty()) {
        size_t m = prod_marks_.back(); prod_marks_.pop_back();
        while (products_.size() > m) {
            seen_products_.erase(products_.back().prod);
            products_.pop_back();
        }
    }
    if (!divmod_marks_.empty()) {
        size_t m = divmod_marks_.back(); divmod_marks_.pop_back();
        while (divmods_.size() > m) {
            seen_divmods_.erase(divmods_.back().div_t);
            divmods_.pop_back();
        }
    }
    if (!divide_marks_.empty()) {
        size_t m = divide_marks_.back(); divide_marks_.pop_back();
        while (divides_.size() > m) {
            seen_divides_.erase(divides_.back().q_t);
            divides_.pop_back();
        }
    }
    clear_round_state();
    var_two_slacks_.clear();
    slack_index_var_count_ = 0;
    nl_terms_dirty_ = true;
}

void NonlinearSolve::clear_round_state() {
    emitted_keys_.clear();
    rounds_ = 0;
    total_lemmas_ = 0;
    all_satisfied_ = true;
}

const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& NonlinearSolve::cached_nl_terms() const {
    if (nl_terms_dirty_) {
        nl_terms_cache_.clear();
        collect_nl_terms(nl_terms_cache_);
        nl_terms_dirty_ = false;
    }
    return nl_terms_cache_;
}

void NonlinearSolve::collect_nl_terms(std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out) const {
    auto add_term = [&](Term* t) {
        if (!t) return;
        out.insert(t);
        SMTAffineTerm aff = SMTAffineTerm::from_term(t);
        for (const auto& e : aff.summands()) {
            out.insert(e.key);
        }
    };
    for (const auto& p : products_) {
        add_term(p.prod);
        add_term(p.x);
        add_term(p.y);
    }
    for (const auto& dm : divmods_) {
        add_term(dm.a);
        add_term(dm.b);
        add_term(dm.div_t);
        add_term(dm.mod_t);
    }
    for (const auto& dv : divides_) {
        add_term(dv.a);
        add_term(dv.b);
        add_term(dv.q_t);
    }
}

void NonlinearSolve::reset() {
    products_.clear();
    divmods_.clear();
    divides_.clear();
    seen_products_.clear();
    seen_divmods_.clear();
    seen_divides_.clear();
    prod_marks_.clear();
    divmod_marks_.clear();
    divide_marks_.clear();
    nl_terms_cache_.clear();
    nl_terms_dirty_ = true;
    var_two_slacks_.clear();
    slack_index_var_count_ = 0;
    clear_round_state();
}

} // namespace helix
