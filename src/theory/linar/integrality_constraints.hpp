#pragma once

#include "logic/rational.hpp"

#include <cstdint>
#include <vector>

namespace helix {

// Generalized integrality constraint solver with period/phase propagation.
//
// Models the constraint:
//   sum_i (a_i / b_i) * x_i  +  sum_j (c_j / d_j) * f_j  +  const  in  Z
// where x_i are non-fixed integer variables and f_j are fixed variables (Int or Real).
//
// 1. Generalized GCD test:
//    G = gcd(a_i) / lcm(b_i) = D / L (reduced).
//    Drops fixed integer terms divisible by G.
//    Feasible iff denominator B of remaining reduced fixed sum A/B divides L.
//    Returns exact subset of contributing fixed variable IDs as explanation.
//
// 2. Period & phase inference (when feasible):
//    For non-fixed x_i with coeff a_i / b_i:
//      x_i ≡ Q (mod P)
//    allowing tightening of lower/upper bounds on x_i along its residue class.
class IntegralityConstraint {
public:
    struct Term {
        uint32_t var_id;
        Rational coeff;
    };
    struct FixedTerm {
        uint32_t var_id;
        Rational coeff;
        Rational val;
        bool is_int;
    };

    void clear();
    void add_nonfixed(uint32_t var_id, const Rational& coeff);
    void add_fixed(uint32_t var_id, const Rational& coeff, const Rational& val, bool is_int);
    void add_constant(const Rational& c);

    size_t num_nonfixed() const noexcept { return nonfixed_.size(); }
    const Term& nonfixed(size_t i) const noexcept { return nonfixed_[i]; }

    // Returns true if feasible; on false, `out_expl_vars` lists contributing fixed var_ids.
    bool is_feasible(std::vector<uint32_t>& out_expl_vars) const;

    // Computes positive integer period P and normalized phase Q in [0, P) such that
    //   x_i = P * k + Q  (k in Z).
    // Returns false if P <= 1 (no congruence tightening possible).
    bool period_and_phase(size_t idx,
                          Rational& out_period,
                          Rational& out_phase,
                          std::vector<uint32_t>& out_expl_vars) const;

private:
    std::vector<Term> nonfixed_;
    std::vector<FixedTerm> fixed_;
    Rational constant_ = Rational::zero();
};

} // namespace helix
