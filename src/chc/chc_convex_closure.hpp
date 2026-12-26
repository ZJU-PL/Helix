#pragma once

#include "logic/rational.hpp"

#include <cstdint>
#include <vector>

namespace helix::chc {

// =========================================================================
// ConvexClosure: Exact Rational Affine Hull + Polyhedral Envelope + Rays
// =========================================================================

struct LinearConstraint {
    std::vector<Rational> coeffs; // Length dim: sum_j coeffs[j] * v_j {<=, <, ==} rhs
    Rational rhs = Rational::zero();
    bool is_eq = false;
    bool is_strict = false;
};

struct ConvexClosureResult {
    bool valid = false;
    uint32_t dim = 0;        // Ambient dimension k
    uint32_t affine_dim = 0; // Direction-space rank r (0 <= r <= k)

    // Parametric representation of aff(P):
    //   v(t) = origin + sum_{q=0}^{r-1} t_q * basis[q]
    // where basis[q][pivot_cols[q]] == 1 and basis[q'][pivot_cols[q]] == 0 (q' != q).
    std::vector<Rational> origin;
    std::vector<uint32_t> pivot_cols;
    std::vector<std::vector<Rational>> basis;

    // Exact implicit affine equalities A * v = b (k - r equations, canonical integer coeffs)
    std::vector<LinearConstraint> affine_eqs;

    // Parameter coordinates t^{(i)} in Q^r for each deduplicated input point (chronological)
    std::vector<std::vector<Rational>> param_points;

    // Tight polyhedral envelope in parameter space Q^r: F * t <= g
    std::vector<LinearConstraint> param_hull_ineqs;

    // Ray-extrapolated cones in parameter space Q^r (ray-consistent subsets of hull facets)
    std::vector<std::vector<LinearConstraint>> param_ray_cones;

    // Bounding inequalities lifted back to ambient space Q^k: C * v <= d
    std::vector<LinearConstraint> ambient_ineqs;
};

class ConvexClosure {
public:
    // Compute exact rational affine hull (via RREF), polyhedral envelope (1D, 2D monotone chain,
    // 3D-6D Motzkin-Burger Double Description), and ray-extrapolated cones.
    static ConvexClosureResult compute(const std::vector<std::vector<Rational>>& points);

    // Filter hull inequalities by ray-consistency: n . dir <= 0.
    static std::vector<LinearConstraint> filter_ray_cone(
        const std::vector<LinearConstraint>& hull_ineqs,
        const std::vector<Rational>& dir);
};

} // namespace helix::chc
