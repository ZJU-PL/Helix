#include "theory/linar/integrality_constraints.hpp"

namespace helix {

namespace {

// Positive rational GCD: gcd(a1/b1, a2/b2) = gcd(a1, a2) / lcm(b1, b2) (for reduced fractions).
Rational rational_gcd(const Rational& x, const Rational& y) {
    if (x.is_zero()) return y.abs();
    if (y.is_zero()) return x.abs();
    BigInt n = BigInt::gcd(x.numerator().abs(), y.numerator().abs());
    BigInt d = BigInt::lcm(x.denominator(), y.denominator());
    return Rational::value_of(n, d);
}

// Compute x mod p in [0, p) for rational x and positive rational p.
Rational rational_mod_pos(const Rational& x, const Rational& p) {
    Rational q = x.div(p).floor();
    Rational r = x.sub(q.mul(p));
    if (r.is_negative()) r = r.add(p);
    if (r >= p) r = r.sub(p);
    return r;
}

} // namespace

void IntegralityConstraint::clear() {
    nonfixed_.clear();
    fixed_.clear();
    constant_ = Rational::zero();
}

void IntegralityConstraint::add_nonfixed(uint32_t var_id, const Rational& coeff) {
    if (coeff.is_zero() || coeff.is_integral()) return;
    nonfixed_.push_back({var_id, coeff});
}

void IntegralityConstraint::add_fixed(uint32_t var_id, const Rational& coeff,
                                      const Rational& val, bool is_int) {
    if (coeff.is_zero()) return;
    if (is_int && coeff.is_integral()) return;
    fixed_.push_back({var_id, coeff, val, is_int});
}

void IntegralityConstraint::add_constant(const Rational& c) {
    constant_ = constant_.add(c);
}

bool IntegralityConstraint::is_feasible(std::vector<uint32_t>& out_expl_vars) const {
    out_expl_vars.clear();

    // Compute G = gcd(non-fixed coefficients) = D / L.
    Rational g = Rational::zero();
    for (const auto& nf : nonfixed_) {
        g = rational_gcd(g, nf.coeff);
    }

    Rational fixed_sum = constant_;
    for (const auto& fx : fixed_) {
        // If fx is integer and G divides fx.coeff, fx.coeff * fx.val is an integer multiple of G
        // and therefore absorbed into the non-fixed lattice.
        if (fx.is_int && !g.is_zero() && fx.coeff.div(g).is_integral()) {
            continue;
        }
        fixed_sum = fixed_sum.add(fx.coeff.mul(fx.val));
        out_expl_vars.push_back(fx.var_id);
    }

    if (nonfixed_.empty()) {
        return fixed_sum.is_integral();
    }
    // Check exists t in Z: (D/L)*t + A/B in Z  <=>  L mod B == 0.
    // Note: since g = D/L is reduced and fixed_sum = A/B is reduced,
    // fixed_sum / g * D = fixed_sum * L has denominator B / gcd(B, L).
    // Thus L % B == 0 iff (fixed_sum * g.denominator()) is integral!
    BigInt rem = BigInt::smt_mod(g.denominator(), fixed_sum.denominator());
    return rem.is_zero();
}

bool IntegralityConstraint::period_and_phase(size_t idx,
                                             Rational& out_period,
                                             Rational& out_phase,
                                             std::vector<uint32_t>& out_expl_vars) const {
    out_expl_vars.clear();
    if (idx >= nonfixed_.size()) return false;
    const Rational& ai = nonfixed_[idx].coeff;
    if (ai.is_zero() || ai.is_integral()) return false;

    // Rewrite: ai * x_i = k - sum_{j != i} aj * x_j - fixed_sum, k in Z.
    // Thus k - sum_{j != i} aj * x_j is an integer multiple of G = gcd(1, aj_{j!=i}) = 1 / lcm(bj_{j!=i}).
    Rational g = Rational::one();
    for (size_t j = 0; j < nonfixed_.size(); ++j) {
        if (j == idx) continue;
        g = rational_gcd(g, nonfixed_[j].coeff);
    }
    // Divide by ai: x_i = m * (G / ai) - (1 / ai) * fixed_sum.
    // Here period P = |G / ai|; if P is not an integer > 1, skip.
    // (When G = 1/L and ai = a/b, G/ai = b/(a*L). More generally if numerator(ai)==±1,
    //  x_i ≡ - (1/ai) * fixed_sum (mod |G/ai|). When |a| > 1, solve linear congruence
    //  a*L * x_i ≡ -b*L * fixed_sum (mod b) via modular inverse if gcd(a*L, b) == 1.)
    BigInt num_ai = ai.numerator().abs();
    BigInt den_ai = ai.denominator();
    BigInt L = g.denominator();
    // Scale congruence by L * den_ai:
    //   (ai * L * den_ai) * x_i ≡ -(fixed_sum * L * den_ai) (mod L * den_ai)
    //Wait: actually ai*x_i + fixed_sum in Z * (1/L), so multiply by L:
    //   (ai * L) * x_i + fixed_sum * L in Z.
    // If fixed_sum_int = fixed_sum * L * den_ai is not integer, infeasible!
    Rational fixed_sum = constant_;
    // Wait: period of x_i divides den_ai / gcd(den_ai, L). Let m = den_ai / gcd(den_ai, L).
    BigInt gd = BigInt::gcd(den_ai, L);
    BigInt period_bi = den_ai / gd;
    if (period_bi <= BigInt(1)) return false;

    Rational period = Rational::value_of(period_bi);
    // Fixed Int term fx can be dropped if (fx.coeff / ai) is an integer multiple of period.
    for (const auto& fx : fixed_) {
        if (fx.is_int && fx.coeff.div(ai).div(period).is_integral()) {
            continue;
        }
        fixed_sum = fixed_sum.add(fx.coeff.mul(fx.val));
        out_expl_vars.push_back(fx.var_id);
    }

    // Solve (ai * L) * x_i + (fixed_sum * L) in Z.
    // Multiply by period_bi: ai * L * period_bi = sign(ai)*num_ai * (L/gd) is an integer A!
    // Wait: we need x_i mod period_bi, so:
    //   (L * ai) * x_i ≡ -L * fixed_sum (mod 1)
    // Multiply both sides by period_bi = den_ai / gd:
    //   A * x_i ≡ C (mod period_bi)
    // where A = (ai * L * period_bi) in Z and C = (-fixed_sum * L * period_bi).
    Rational A_r = ai.mul(Rational::value_of(L * period_bi));
    Rational C_r = fixed_sum.negate().mul(Rational::value_of(L * period_bi));
    if (!A_r.is_integral() || !C_r.is_integral()) return false;
    BigInt A = A_r.numerator();
    BigInt C = C_r.numerator();
    BigInt g_ac = BigInt::gcd(A.abs(), period_bi);
    if (!BigInt::smt_mod(C, g_ac).is_zero()) return false;
    BigInt m = period_bi / g_ac;
    if (m <= BigInt(1)) return false;
    BigInt A_red = BigInt::smt_mod(A / g_ac, m);
    BigInt C_red = BigInt::smt_mod(C / g_ac, m);
    // Modular inverse of A_red mod m using extended gcd (via GMP mpz_invert).
    BigInt inv;
    if (mpz_invert(inv.raw(), A_red.raw(), m.raw()) == 0) return false;
    BigInt phase_bi = BigInt::smt_mod(C_red * inv, m);

    out_period = Rational::value_of(m);
    out_phase = rational_mod_pos(Rational::value_of(phase_bi), out_period);
    return true;
}

} // namespace helix
