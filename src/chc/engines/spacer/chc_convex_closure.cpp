#include "chc/engines/spacer/chc_convex_closure.hpp"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <utility>

namespace helix::chc {

namespace {

constexpr size_t MAX_RATIONAL_BITS = 160;
constexpr size_t MAX_DD_POINTS = 48;
constexpr size_t MAX_DD_FACETS = 96;

bool rational_too_large(const Rational& r) noexcept {
    if (!r.is_rational()) return true;
    if (r.is_small()) return false;
    return r.numerator().bit_length() > MAX_RATIONAL_BITS ||
           r.denominator().bit_length() > MAX_RATIONAL_BITS;
}

bool all_zero_vec(const std::vector<Rational>& v) noexcept {
    for (const Rational& r : v) {
        if (!r.is_zero()) return false;
    }
    return true;
}

// Canonical integer scaling of a rational vector + rhs (positive scale, gcd=1).
// If `canonical_sign` is true, also flips sign so the first non-zero coeff is positive.
bool canonicalize_linear_row(std::vector<Rational>& coeffs,
                             Rational& rhs,
                             bool canonical_sign) {
    BigInt lcm_den(1);
    bool any_nz = false;
    for (const Rational& c : coeffs) {
        if (rational_too_large(c)) return false;
        if (!c.is_zero()) {
            any_nz = true;
            if (!c.is_integral()) lcm_den = BigInt::lcm(lcm_den, c.denominator());
        }
    }
    if (!any_nz) return false;
    if (rational_too_large(rhs)) return false;
    if (!rhs.is_integral()) lcm_den = BigInt::lcm(lcm_den, rhs.denominator());

    Rational scale = Rational::value_of(lcm_den);
    if (!scale.is_one()) {
        for (Rational& c : coeffs) c = c.mul(scale);
        rhs = rhs.mul(scale);
    }

    BigInt g(0);
    for (const Rational& c : coeffs) {
        if (!c.is_zero()) {
            BigInt a = c.numerator().abs();
            g = g.is_zero() ? a : BigInt::gcd(g, a);
        }
    }
    if (!rhs.is_zero() && rhs.is_integral()) {
        BigInt ra = rhs.numerator().abs();
        g = g.is_zero() ? ra : BigInt::gcd(g, ra);
    }
    if (!g.is_zero() && !g.is_one()) {
        Rational inv_g = Rational::value_of(BigInt::one(), g);
        for (Rational& c : coeffs) c = c.mul(inv_g);
        rhs = rhs.mul(inv_g);
    }

    if (canonical_sign) {
        for (const Rational& c : coeffs) {
            if (!c.is_zero()) {
                if (c.is_negative()) {
                    for (Rational& x : coeffs) x = x.negate();
                    rhs = rhs.negate();
                }
                break;
            }
        }
    }

    for (const Rational& c : coeffs) {
        if (rational_too_large(c)) return false;
    }
    return !rational_too_large(rhs);
}

// Exact 2D point for monotone chain convex hull.
struct RatPt2 {
    Rational x;
    Rational y;
    bool operator<(const RatPt2& o) const noexcept {
        int cx = x.compare_to(o.x);
        if (cx != 0) return cx < 0;
        return y.compare_to(o.y) < 0;
    }
    bool operator==(const RatPt2& o) const noexcept {
        return x == o.x && y == o.y;
    }
};

// Cross product (b - a) x (c - a) > 0 means CCW turn.
int orient2d(const RatPt2& a, const RatPt2& b, const RatPt2& c) {
    Rational dx1 = b.x.sub(a.x);
    Rational dy1 = b.y.sub(a.y);
    Rational dx2 = c.x.sub(a.x);
    Rational dy2 = c.y.sub(a.y);
    Rational cross = dx1.mul(dy2).sub(dy1.mul(dx2));
    return cross.signum();
}

// Compute exact 2D convex hull edge inequalities a*u + b*v <= c (inward normal).
std::vector<LinearConstraint> compute_2d_hull_ineqs(const std::vector<RatPt2>& raw_pts,
                                                    uint32_t dim,
                                                    uint32_t col0,
                                                    uint32_t col1) {
    std::vector<LinearConstraint> out;
    if (raw_pts.size() < 2) return out;
    std::vector<RatPt2> pts = raw_pts;
    std::sort(pts.begin(), pts.end());
    pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
    if (pts.size() < 3) return out;

    // Andrew's monotone chain (CCW convex polygon vertices).
    std::vector<RatPt2> lower, upper;
    for (const RatPt2& p : pts) {
        while (lower.size() >= 2 && orient2d(lower[lower.size() - 2], lower.back(), p) <= 0) {
            lower.pop_back();
        }
        lower.push_back(p);
    }
    for (size_t i = pts.size(); i-- > 0;) {
        const RatPt2& p = pts[i];
        while (upper.size() >= 2 && orient2d(upper[upper.size() - 2], upper.back(), p) <= 0) {
            upper.pop_back();
        }
        upper.push_back(p);
    }
    lower.pop_back();
    upper.pop_back();
    std::vector<RatPt2> hull = std::move(lower);
    hull.insert(hull.end(), upper.begin(), upper.end());
    if (hull.size() < 3) return out;

    const size_t nh = hull.size();
    for (size_t i = 0; i < nh; ++i) {
        const RatPt2& a = hull[i];
        const RatPt2& b = hull[(i + 1) % nh];
        Rational dx = b.x.sub(a.x);
        Rational dy = b.y.sub(a.y);
        // For CCW edge a -> b, inward half-space is: dy * x - dx * y <= dy * a.x - dx * a.y
        std::vector<Rational> coeffs(dim, Rational::zero());
        coeffs[col0] = dy;
        coeffs[col1] = dx.negate();
        Rational rhs = dy.mul(a.x).sub(dx.mul(a.y));
        if (!canonicalize_linear_row(coeffs, rhs, /*canonical_sign=*/false)) continue;
        // Double-check orientation on all hull vertices (safety check).
        bool ok = true;
        for (const RatPt2& p : hull) {
            Rational val = coeffs[col0].mul(p.x).add(coeffs[col1].mul(p.y));
            if (val > rhs) { ok = false; break; }
        }
        if (ok) {
            out.push_back(LinearConstraint{std::move(coeffs), rhs, false, false});
        }
    }
    return out;
}

// Compute dot product of two equal-length rational vectors.
bool dot_product(const std::vector<Rational>& a,
                 const std::vector<Rational>& b,
                 Rational& out) {
    out = Rational::zero();
    for (size_t i = 0; i < a.size() && i < b.size(); ++i) {
        if (a[i].is_zero() || b[i].is_zero()) continue;
        out = out.add(a[i].mul(b[i]));
        if (rational_too_large(out)) return false;
    }
    return true;
}

// Positive-only integer canonicalization of a homogenized cone ray/facet vector.
bool canonicalize_cone_ray(std::vector<Rational>& h) {
    BigInt lcm_den(1);
    bool any_nz = false;
    for (const Rational& c : h) {
        if (rational_too_large(c)) return false;
        if (!c.is_zero()) {
            any_nz = true;
            if (!c.is_integral()) lcm_den = BigInt::lcm(lcm_den, c.denominator());
        }
    }
    if (!any_nz) return false;
    if (!lcm_den.is_one()) {
        Rational sc = Rational::value_of(lcm_den);
        for (Rational& c : h) c = c.mul(sc);
    }
    BigInt g(0);
    for (const Rational& c : h) {
        if (!c.is_zero()) {
            BigInt a = c.numerator().abs();
            g = g.is_zero() ? a : BigInt::gcd(g, a);
        }
    }
    if (!g.is_zero() && !g.is_one()) {
        Rational inv_g = Rational::value_of(BigInt::one(), g);
        for (Rational& c : h) c = c.mul(inv_g);
    }
    for (const Rational& c : h) {
        if (rational_too_large(c)) return false;
    }
    return true;
}

// Exact rational Double Description (Motzkin-Burger / Fukuda-Prodon) vertex-to-facet hull
// for full-dimensional point sets in Q^rank (3 <= rank <= 6).
// Returns false cleanly if caps (MAX_DD_POINTS, MAX_DD_FACETS, MAX_RATIONAL_BITS) are exceeded.
bool compute_dd_hull_ineqs(const std::vector<std::vector<Rational>>& param_pts,
                           uint32_t rank,
                           std::vector<LinearConstraint>& out_ineqs) {
    out_ineqs.clear();
    const uint32_t D = rank + 1;
    const size_t m = param_pts.size();
    if (rank < 3 || rank > 6 || m < D || m > MAX_DD_POINTS) return false;

    // 1. Homogenize points: v_i = (1, t^{(i)}_0, ..., t^{(i)}_{rank-1}) in Q^D.
    std::vector<std::vector<Rational>> V(m, std::vector<Rational>(D, Rational::zero()));
    for (size_t i = 0; i < m; ++i) {
        V[i][0] = Rational::one();
        for (uint32_t q = 0; q < rank; ++q) {
            if (rational_too_large(param_pts[i][q])) return false;
            V[i][q + 1] = param_pts[i][q];
        }
    }

    // 2. Select D affinely independent vertices via incremental row-echelon elimination.
    std::vector<std::vector<Rational>> echelon;
    std::vector<uint32_t> echelon_piv;
    std::vector<size_t> sel_idx;
    std::vector<bool> is_sel(m, false);
    echelon.reserve(D);
    echelon_piv.reserve(D);
    sel_idx.reserve(D);

    for (size_t i = 0; i < m && sel_idx.size() < D; ++i) {
        std::vector<Rational> row = V[i];
        for (size_t e = 0; e < echelon.size(); ++e) {
            uint32_t pc = echelon_piv[e];
            if (row[pc].is_zero()) continue;
            Rational f = row[pc];
            for (uint32_t c = pc; c < D; ++c) {
                if (!echelon[e][c].is_zero()) {
                    row[c] = row[c].sub(f.mul(echelon[e][c]));
                    if (rational_too_large(row[c])) return false;
                }
            }
        }
        uint32_t new_piv = D;
        for (uint32_t c = 0; c < D; ++c) {
            if (!row[c].is_zero()) { new_piv = c; break; }
        }
        if (new_piv == D) continue;
        if (!row[new_piv].is_one()) {
            Rational inv = row[new_piv].inverse();
            for (uint32_t c = new_piv; c < D; ++c) {
                if (!row[c].is_zero()) {
                    row[c] = row[c].mul(inv);
                    if (rational_too_large(row[c])) return false;
                }
            }
        }
        echelon.push_back(std::move(row));
        echelon_piv.push_back(new_piv);
        sel_idx.push_back(i);
        is_sel[i] = true;
    }
    if (sel_idx.size() != D) return false;

    std::vector<std::vector<Rational>> ordered_v;
    ordered_v.reserve(m);
    for (size_t idx : sel_idx) ordered_v.push_back(V[idx]);
    for (size_t i = 0; i < m; ++i) {
        if (!is_sel[i]) ordered_v.push_back(V[i]);
    }

    // 3. Exact rational Gauss-Jordan inversion of M (rows = ordered_v[0..D-1]).
    std::vector<std::vector<Rational>> aug(D, std::vector<Rational>(2 * D, Rational::zero()));
    for (uint32_t r = 0; r < D; ++r) {
        for (uint32_t c = 0; c < D; ++c) aug[r][c] = ordered_v[r][c];
        aug[r][D + r] = Rational::one();
    }
    for (uint32_t col = 0; col < D; ++col) {
        uint32_t piv = D;
        for (uint32_t r = col; r < D; ++r) {
            if (aug[r][col].is_zero()) continue;
            if (piv == D || aug[r][col].is_one() || aug[r][col].is_mone()) {
                piv = r;
                if (aug[r][col].is_one() || aug[r][col].is_mone()) break;
            }
        }
        if (piv == D) return false;
        if (piv != col) std::swap(aug[col], aug[piv]);
        if (!aug[col][col].is_one()) {
            Rational inv = aug[col][col].inverse();
            for (uint32_t c = col; c < 2 * D; ++c) {
                if (!aug[col][c].is_zero()) {
                    aug[col][c] = aug[col][c].mul(inv);
                    if (rational_too_large(aug[col][c])) return false;
                }
            }
        }
        for (uint32_t r = 0; r < D; ++r) {
            if (r == col || aug[r][col].is_zero()) continue;
            Rational f = aug[r][col];
            for (uint32_t c = col; c < 2 * D; ++c) {
                if (!aug[col][c].is_zero()) {
                    aug[r][c] = aug[r][c].sub(f.mul(aug[col][c]));
                    if (rational_too_large(aug[r][c])) return false;
                }
            }
        }
    }

    // Columns of M^{-1} form the initial exact simplex facets h_0 .. h_{D-1}.
    struct DdFacet {
        std::vector<Rational> h; // Length D: h . v >= 0
        uint64_t zmask = 0;      // Bit i set iff h . ordered_v[i] == 0
    };
    std::vector<DdFacet> facets;
    facets.reserve(MAX_DD_FACETS);
    const uint64_t init_all = (uint64_t(1) << D) - uint64_t(1);
    for (uint32_t a = 0; a < D; ++a) {
        std::vector<Rational> h(D, Rational::zero());
        for (uint32_t c = 0; c < D; ++c) h[c] = aug[c][D + a];
        if (!canonicalize_cone_ray(h)) return false;
        uint64_t zm = init_all ^ (uint64_t(1) << a);
        facets.push_back(DdFacet{std::move(h), zm});
    }

    // 4. Incremental Double Description: insert remaining vertices ordered_v[D..m-1].
    std::vector<Rational> evals;
    std::vector<size_t> pos_idx, zero_idx, neg_idx;
    for (size_t k = D; k < m; ++k) {
        const size_t nf = facets.size();
        evals.resize(nf);
        pos_idx.clear();
        zero_idx.clear();
        neg_idx.clear();
        for (size_t j = 0; j < nf; ++j) {
            if (!dot_product(facets[j].h, ordered_v[k], evals[j])) return false;
            int sg = evals[j].signum();
            if (sg > 0) pos_idx.push_back(j);
            else if (sg == 0) zero_idx.push_back(j);
            else neg_idx.push_back(j);
        }

        const uint64_t kbit = uint64_t(1) << k;
        if (neg_idx.empty()) {
            for (size_t z : zero_idx) facets[z].zmask |= kbit;
            continue;
        }

        std::vector<DdFacet> next_facets;
        next_facets.reserve(std::min<size_t>(MAX_DD_FACETS, pos_idx.size() + zero_idx.size() + 16));
        for (size_t p : pos_idx) next_facets.push_back(facets[p]);
        for (size_t z : zero_idx) {
            DdFacet f = facets[z];
            f.zmask |= kbit;
            next_facets.push_back(std::move(f));
        }
        if (next_facets.size() > MAX_DD_FACETS) return false;

        const int min_shared = static_cast<int>(rank - 1); // D - 2
        for (size_t p : pos_idx) {
            const uint64_t zp = facets[p].zmask;
            const Rational& sp = evals[p]; // > 0
            for (size_t n : neg_idx) {
                const uint64_t common = zp & facets[n].zmask;
                if (std::popcount(common) < min_shared) continue;

                // Combinatorial adjacency test (Fukuda-Prodon) on pointed full-dim cone:
                // adjacent iff no third existing facet's zero-set contains `common`.
                bool adjacent = true;
                for (size_t w = 0; w < nf; ++w) {
                    if (w == p || w == n) continue;
                    if ((common & facets[w].zmask) == common) {
                        adjacent = false;
                        break;
                    }
                }
                if (!adjacent) continue;

                const Rational wp = evals[n].negate(); // > 0
                std::vector<Rational> h_new(D, Rational::zero());
                for (uint32_t c = 0; c < D; ++c) {
                    h_new[c] = wp.mul(facets[p].h[c]).add(sp.mul(facets[n].h[c]));
                    if (rational_too_large(h_new[c])) return false;
                }
                if (!canonicalize_cone_ray(h_new)) return false;
                if (next_facets.size() >= MAX_DD_FACETS) return false;
                next_facets.push_back(DdFacet{std::move(h_new), common | kbit});
            }
        }
        facets = std::move(next_facets);
    }

    // 5. Convert dual extreme rays h = (h_0, h_1..h_r) into exact inequalities:
    //    (-h_1, ..., -h_r) . t <= h_0
    out_ineqs.reserve(facets.size());
    for (const auto& f : facets) {
        std::vector<Rational> coeffs(rank, Rational::zero());
        for (uint32_t q = 0; q < rank; ++q) coeffs[q] = f.h[q + 1].negate();
        if (all_zero_vec(coeffs)) continue;
        Rational rhs = f.h[0];
        if (!canonicalize_linear_row(coeffs, rhs, /*canonical_sign=*/false)) return false;

        // Soundness check: every input parameter point must satisfy coeffs . p <= rhs.
        for (const auto& pt : param_pts) {
            Rational val;
            if (!dot_product(coeffs, pt, val) || val > rhs) return false;
        }

        bool dup = false;
        for (const auto& ex : out_ineqs) {
            if (ex.rhs == rhs && ex.coeffs == coeffs) { dup = true; break; }
        }
        if (!dup) {
            out_ineqs.push_back(LinearConstraint{std::move(coeffs), rhs, false, false});
        }
    }
    return !out_ineqs.empty();
}

} // namespace

std::vector<LinearConstraint> ConvexClosure::filter_ray_cone(
    const std::vector<LinearConstraint>& hull_ineqs,
    const std::vector<Rational>& dir) {
    std::vector<LinearConstraint> cone;
    for (const auto& lc : hull_ineqs) {
        Rational dp;
        if (dot_product(lc.coeffs, dir, dp) && dp.signum() <= 0) {
            cone.push_back(lc);
        }
    }
    return cone;
}

ConvexClosureResult ConvexClosure::compute(const std::vector<std::vector<Rational>>& raw_points) {
    ConvexClosureResult res;
    if (raw_points.size() < 2 || raw_points[0].empty()) return res;
    const uint32_t dim = static_cast<uint32_t>(raw_points[0].size());

    // Deduplicate points while preserving chronological order.
    std::vector<std::vector<Rational>> pts;
    pts.reserve(raw_points.size());
    for (const auto& p : raw_points) {
        if (p.size() != dim) return res;
        for (const Rational& r : p) {
            if (rational_too_large(r)) return res;
        }
        bool dup = false;
        for (const auto& q : pts) {
            if (q == p) { dup = true; break; }
        }
        if (!dup) pts.push_back(p);
    }
    if (pts.size() < 2) return res;

    res.dim = dim;
    res.origin = pts[0];

    // Build difference matrix D[i-1] = pts[i] - pts[0] (size (m-1) x dim) and compute RREF.
    const size_t n_diff = pts.size() - 1;
    std::vector<std::vector<Rational>> mat(n_diff, std::vector<Rational>(dim, Rational::zero()));
    for (size_t i = 0; i < n_diff; ++i) {
        for (uint32_t j = 0; j < dim; ++j) {
            mat[i][j] = pts[i + 1][j].sub(res.origin[j]);
            if (rational_too_large(mat[i][j])) return ConvexClosureResult{};
        }
    }

    std::vector<uint32_t> piv_cols;
    piv_cols.reserve(std::min<size_t>(dim, n_diff));
    size_t cur = 0;
    for (uint32_t col = 0; col < dim && cur < n_diff; ++col) {
        size_t piv = n_diff;
        for (size_t r = cur; r < n_diff; ++r) {
            if (mat[r][col].is_zero()) continue;
            if (piv == n_diff || mat[r][col].is_one() || mat[r][col].is_mone()) {
                piv = r;
                if (mat[r][col].is_one() || mat[r][col].is_mone()) break;
            }
        }
        if (piv == n_diff) continue;
        if (piv != cur) std::swap(mat[cur], mat[piv]);

        if (!mat[cur][col].is_one()) {
            Rational inv = mat[cur][col].inverse();
            mat[cur][col] = Rational::one();
            for (uint32_t c = col + 1; c < dim; ++c) {
                if (!mat[cur][c].is_zero()) {
                    mat[cur][c] = mat[cur][c].mul(inv);
                    if (rational_too_large(mat[cur][c])) return ConvexClosureResult{};
                }
            }
        }
        for (size_t r = 0; r < n_diff; ++r) {
            if (r == cur || mat[r][col].is_zero()) continue;
            Rational factor = mat[r][col];
            mat[r][col] = Rational::zero();
            for (uint32_t c = col + 1; c < dim; ++c) {
                if (!mat[cur][c].is_zero()) {
                    mat[r][c] = mat[r][c].sub(factor.mul(mat[cur][c]));
                    if (rational_too_large(mat[r][c])) return ConvexClosureResult{};
                }
            }
        }
        piv_cols.push_back(col);
        ++cur;
    }

    const uint32_t rank = static_cast<uint32_t>(cur);
    if (rank == 0) return ConvexClosureResult{};

    res.affine_dim = rank;
    res.pivot_cols = piv_cols;
    res.basis.assign(mat.begin(), mat.begin() + static_cast<std::ptrdiff_t>(rank));

    // Exact orthogonal complement W^perp gives the (dim - rank) implicit affine equalities A*v = b.
    std::vector<bool> is_piv(dim, false);
    for (uint32_t pc : piv_cols) is_piv[pc] = true;

    for (uint32_t f = 0; f < dim; ++f) {
        if (is_piv[f]) continue;
        std::vector<Rational> alpha(dim, Rational::zero());
        alpha[f] = Rational::one();
        Rational rhs = res.origin[f];
        for (uint32_t q = 0; q < rank; ++q) {
            if (!res.basis[q][f].is_zero()) {
                Rational a = res.basis[q][f].negate();
                alpha[piv_cols[q]] = a;
                rhs = rhs.add(a.mul(res.origin[piv_cols[q]]));
                if (rational_too_large(rhs)) return ConvexClosureResult{};
            }
        }
        if (canonicalize_linear_row(alpha, rhs, /*canonical_sign=*/true)) {
            res.affine_eqs.push_back(LinearConstraint{std::move(alpha), rhs, true, false});
        }
    }

    // Parameter coordinates t^{(i)} in Q^rank: since basis is RREF, t_q = p[piv_cols[q]] - origin[piv_cols[q]].
    res.param_points.reserve(pts.size());
    for (const auto& p : pts) {
        std::vector<Rational> tp(rank, Rational::zero());
        for (uint32_t q = 0; q < rank; ++q) {
            tp[q] = p[piv_cols[q]].sub(res.origin[piv_cols[q]]);
        }
        res.param_points.push_back(std::move(tp));
    }

    // Compute polyhedral envelope + ray-extrapolated cones in parameter space Q^rank.
    const size_t n_pts = res.param_points.size();
    if (rank == 1) {
        Rational t_min = res.param_points[0][0];
        Rational t_max = res.param_points[0][0];
        for (size_t i = 1; i < n_pts; ++i) {
            if (res.param_points[i][0] < t_min) t_min = res.param_points[i][0];
            if (res.param_points[i][0] > t_max) t_max = res.param_points[i][0];
        }
        LinearConstraint lb{{Rational::mone()}, t_min.negate(), false, false}; // -t <= -t_min (t >= t_min)
        LinearConstraint ub{{Rational::one()}, t_max, false, false};           //  t <=  t_max
        res.param_hull_ineqs.push_back(lb);
        res.param_hull_ineqs.push_back(ub);

        bool mono_inc = true;
        bool mono_dec = true;
        for (size_t i = 1; i < n_pts; ++i) {
            int s = res.param_points[i][0].compare_to(res.param_points[i - 1][0]);
            if (s <= 0) mono_inc = false;
            if (s >= 0) mono_dec = false;
        }
        if (mono_inc) {
            res.param_ray_cones.push_back({lb});
        } else if (mono_dec) {
            res.param_ray_cones.push_back({ub});
        } else {
            // Non-monotone arrival order: probe the net drift direction first, then the reverse!
            int net = res.param_points.back()[0].compare_to(res.param_points.front()[0]);
            if (net >= 0) {
                res.param_ray_cones.push_back({lb});
                res.param_ray_cones.push_back({ub});
            } else {
                res.param_ray_cones.push_back({ub});
                res.param_ray_cones.push_back({lb});
            }
        }
    } else if (rank == 2) {
        std::vector<RatPt2> pts2;
        pts2.reserve(n_pts);
        for (const auto& tp : res.param_points) pts2.push_back(RatPt2{tp[0], tp[1]});
        res.param_hull_ineqs = compute_2d_hull_ineqs(pts2, 2, 0, 1);

        // Direction from first -> last (and second-to-last -> last if distinct).
        std::vector<Rational> dir_net = {
            res.param_points.back()[0].sub(res.param_points.front()[0]),
            res.param_points.back()[1].sub(res.param_points.front()[1]),
        };
        if (!all_zero_vec(dir_net)) {
            auto cone = filter_ray_cone(res.param_hull_ineqs, dir_net);
            if (!cone.empty()) res.param_ray_cones.push_back(std::move(cone));
        }
        std::vector<Rational> dir_step = {
            res.param_points[n_pts - 1][0].sub(res.param_points[n_pts - 2][0]),
            res.param_points[n_pts - 1][1].sub(res.param_points[n_pts - 2][1]),
        };
        if (!all_zero_vec(dir_step) && dir_step != dir_net) {
            auto cone = filter_ray_cone(res.param_hull_ineqs, dir_step);
            if (!cone.empty() && (res.param_ray_cones.empty() || cone.size() != res.param_ray_cones[0].size())) {
                res.param_ray_cones.push_back(std::move(cone));
            }
        }
    } else if (rank <= 8) {
        // Exact rational Double Description (Motzkin-Burger) hull for 3 <= rank <= 6,
        // with clean fallback to box + pairwise 2D projections if rank > 6 or caps exceeded.
        bool dd_ok = false;
        if (rank <= 6 && n_pts >= rank + 1 && n_pts <= MAX_DD_POINTS) {
            dd_ok = compute_dd_hull_ineqs(res.param_points, rank, res.param_hull_ineqs);
        }
        if (!dd_ok) {
            res.param_hull_ineqs.clear();
            for (uint32_t q = 0; q < rank; ++q) {
                Rational lo = res.param_points[0][q];
                Rational hi = res.param_points[0][q];
                for (size_t i = 1; i < n_pts; ++i) {
                    if (res.param_points[i][q] < lo) lo = res.param_points[i][q];
                    if (res.param_points[i][q] > hi) hi = res.param_points[i][q];
                }
                std::vector<Rational> c_lo(rank, Rational::zero()), c_hi(rank, Rational::zero());
                c_lo[q] = Rational::mone();
                c_hi[q] = Rational::one();
                res.param_hull_ineqs.push_back(LinearConstraint{std::move(c_lo), lo.negate(), false, false});
                res.param_hull_ineqs.push_back(LinearConstraint{std::move(c_hi), hi, false, false});
            }
            uint32_t pairs_done = 0;
            for (uint32_t p = 0; p < rank && pairs_done < 10; ++p) {
                for (uint32_t q = p + 1; q < rank && pairs_done < 10; ++q) {
                    ++pairs_done;
                    std::vector<RatPt2> proj;
                    proj.reserve(n_pts);
                    for (const auto& tp : res.param_points) proj.push_back(RatPt2{tp[p], tp[q]});
                    auto h2 = compute_2d_hull_ineqs(proj, rank, p, q);
                    for (auto& lc : h2) res.param_hull_ineqs.push_back(std::move(lc));
                }
            }
        }
        std::vector<Rational> dir_net(rank, Rational::zero());
        for (uint32_t q = 0; q < rank; ++q) {
            dir_net[q] = res.param_points.back()[q].sub(res.param_points.front()[q]);
        }
        if (!all_zero_vec(dir_net)) {
            auto cone = filter_ray_cone(res.param_hull_ineqs, dir_net);
            if (!cone.empty()) res.param_ray_cones.push_back(std::move(cone));
        }
        if (n_pts >= 3) {
            std::vector<Rational> dir_step(rank, Rational::zero());
            for (uint32_t q = 0; q < rank; ++q) {
                dir_step[q] = res.param_points[n_pts - 1][q].sub(res.param_points[n_pts - 2][q]);
            }
            if (!all_zero_vec(dir_step) && dir_step != dir_net) {
                auto cone = filter_ray_cone(res.param_hull_ineqs, dir_step);
                if (!cone.empty() &&
                    (res.param_ray_cones.empty() || cone.size() != res.param_ray_cones[0].size())) {
                    res.param_ray_cones.push_back(std::move(cone));
                }
            }
        }
    }

    // Lift parameter-space hull inequalities back to ambient space via t_q = v[piv_cols[q]] - origin[piv_cols[q]].
    for (const auto& pin : res.param_hull_ineqs) {
        std::vector<Rational> ac(dim, Rational::zero());
        Rational arhs = pin.rhs;
        bool ok = true;
        for (uint32_t q = 0; q < rank; ++q) {
            if (pin.coeffs[q].is_zero()) continue;
            ac[piv_cols[q]] = pin.coeffs[q];
            arhs = arhs.add(pin.coeffs[q].mul(res.origin[piv_cols[q]]));
            if (rational_too_large(arhs)) { ok = false; break; }
        }
        if (ok && canonicalize_linear_row(ac, arhs, /*canonical_sign=*/false)) {
            res.ambient_ineqs.push_back(LinearConstraint{std::move(ac), arhs, false, false});
        }
    }

    res.valid = true;
    return res;
}

} // namespace helix::chc
