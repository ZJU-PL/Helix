#include "chc/chc_global_guide.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbp.hpp"

#include <algorithm>
#include <bit>
#include <cmath>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <unordered_set>

namespace helix::chc {

namespace {

constexpr size_t MAX_RATIONAL_BITS = 160;
constexpr size_t MAX_FM_PAIRS = 64;
constexpr size_t MAX_SUBSUME_LITS = 12;
constexpr size_t MAX_DD_POINTS = 48;
constexpr size_t MAX_DD_FACETS = 96;

bool rational_too_large(const Rational& r) noexcept {
    if (!r.is_rational()) return true;
    if (r.is_small()) return false;
    return r.numerator().bit_length() > MAX_RATIONAL_BITS ||
           r.denominator().bit_length() > MAX_RATIONAL_BITS;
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

// Compute canonical sorted summand key & support key for an SMTAffineTerm.
void build_affine_keys(const SMTAffineTerm& aff,
                       GuideAtomKind kind,
                       bool is_int,
                       std::string& out_lhs_key,
                       std::string& out_support_key) {
    std::vector<std::pair<uint32_t, std::pair<const Term*, Rational>>> items;
    items.reserve(aff.num_summands());
    for (const auto& se : aff.summands()) {
        items.emplace_back(se.key->id(), std::make_pair(se.key, se.value));
    }
    std::sort(items.begin(), items.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });

    std::ostringstream lk, sk;
    lk << static_cast<int>(kind) << (is_int ? ":I:" : ":R:");
    sk << static_cast<int>(kind) << (is_int ? ":I:" : ":R:");
    for (const auto& [tid, kv] : items) {
        lk << tid << "*" << kv.second.to_string() << ";";
        sk << tid << ";";
    }
    out_lhs_key = lk.str();
    out_support_key = sk.str();
}

// Check whether the leading (smallest Term::id()) summand has negative coeff.
bool affine_leading_negative(const SMTAffineTerm& aff) {
    const Term* best = nullptr;
    Rational best_val = Rational::zero();
    for (const auto& se : aff.summands()) {
        if (!best || se.key->id() < best->id()) {
            best = se.key;
            best_val = se.value;
        }
    }
    return best != nullptr && best_val.is_negative();
}

// Evaluate a ground boolean formula after substituting canonical_params -> vals.
// Returns +1 if true, -1 if false, 0 if indeterminate.
int eval_lit_at_point(Theory& th,
                      const std::vector<TermVariable*>& params,
                      std::span<Term* const> vals,
                      Term* lit) {
    if (!lit || vals.size() < params.size()) return 0;
    std::unordered_map<TermVariable*, Term*> sub;
    sub.reserve(params.size() * 2 + 1);
    for (size_t i = 0; i < params.size(); ++i) {
        if (!vals[i]) continue;
        sub[params[i]] = vals[i];
    }
    Term* ev = simplify_chc_term(th, substitute_term(th, lit, sub));
    if (ev == th.true_term()) return 1;
    if (ev == th.false_term()) return -1;
    return 0;
}

// Deduplicate a list of candidate cubes by canonical string key.
std::string cube_lits_key(const std::vector<Term*>& lits) {
    std::vector<uint32_t> ids;
    ids.reserve(lits.size());
    for (Term* t : lits) {
        if (t) ids.push_back(t->id());
    }
    std::sort(ids.begin(), ids.end());
    ids.erase(std::unique(ids.begin(), ids.end()), ids.end());
    std::ostringstream oss;
    for (uint32_t id : ids) oss << id << ",";
    return oss.str();
}

struct ParamLinConstr {
    SMTAffineTerm x_part;         // Zero-constant linear combination over relation terms
    std::vector<Rational> t_part; // Coefficients on parameters t_0..t_{r-1}
    Rational rhs = Rational::zero();
    bool is_eq = false;
    bool is_strict = false;
    bool is_int = true;
};

bool param_constr_too_large(const ParamLinConstr& c) noexcept {
    if (rational_too_large(c.rhs)) return true;
    for (const Rational& r : c.t_part) {
        if (rational_too_large(r)) return true;
    }
    for (const auto& se : c.x_part.summands()) {
        if (rational_too_large(se.value)) return true;
    }
    return false;
}

bool all_zero_vec(const std::vector<Rational>& v) noexcept {
    for (const Rational& r : v) {
        if (!r.is_zero()) return false;
    }
    return true;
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

// Filter hull inequalities by ray-consistency: n . dir <= 0 for all active rays.
std::vector<LinearConstraint> filter_ray_cone(const std::vector<LinearConstraint>& hull_ineqs,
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

// Check if all free variables in `t` belong to `allowed`.
bool term_vars_in_set(const Term* t, const std::unordered_set<TermVariable*>& allowed) {
    if (!t) return false;
    for (TermVariable* fv : t->free_vars()) {
        if (!allowed.count(fv)) return false;
    }
    return true;
}

// Collect simple linear/atomic guard conditions from ITEs, OR-branches, and clause guards.
// For integer linear thresholds (e.g. `x >= 8000`, `x < 200`), also records the
// boundary-inclusive partner (`x <= 8000`, `x <= 200`) so phase-handoff invariants are exact.
void collect_branch_guards(Theory& th,
                           Term* root,
                           const std::unordered_set<TermVariable*>& allowed_vars,
                           std::vector<Term*>& out_guards,
                           std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen,
                           size_t limit) {
    if (!root || out_guards.size() >= limit) return;
    auto push_raw = [&](Term* g) {
        if (!g || out_guards.size() >= limit) return;
        g = strip_annotations(g);
        if (!g || !g->sort()->is_bool_sort() || g->free_vars().empty() ||
            dag_size(g) > 16 || term_has_leaked_aux_symbol(g) ||
            !term_vars_in_set(g, allowed_vars)) {
            return;
        }
        if (seen.insert(g).second) out_guards.push_back(g);
    };
    // Put all original clause/ITE guards first, then append boundary-inclusive partners
    // (`lhs >= rhs`, `lhs <= rhs + 1`, `lhs >= rhs + 1`) so original phase conditions always
    // have priority within fixed probe budgets (e.g. s_split_51, s_split_54).
    std::vector<Term*> extra_boundary;
    auto try_add_guard = [&](Term* g) {
        size_t before = out_guards.size();
        push_raw(g);
        if (!g || out_guards.size() == before) return;
        std::vector<NormAtom> nas;
        Term* one[1] = {g};
        if (decompose_cube_atoms(one, nas) && nas.size() == 1 &&
            nas[0].kind == GuideAtomKind::LinLeq && nas[0].is_int &&
            nas[0].lhs.num_summands() <= 2) {
            NormAtom opp = nas[0];
            opp.lhs.negate();
            opp.rhs = opp.rhs.negate(); // lhs >= rhs
            if (Term* ot = norm_atom_to_term(th, opp)) extra_boundary.push_back(ot);
            NormAtom inc = nas[0];
            inc.rhs = inc.rhs.add(Rational::one());
            if (Term* it = norm_atom_to_term(th, inc)) extra_boundary.push_back(it);
            NormAtom opp_inc = inc;
            opp_inc.lhs.negate();
            opp_inc.rhs = opp_inc.rhs.negate();
            if (Term* oit = norm_atom_to_term(th, opp_inc)) extra_boundary.push_back(oit);
        }
    };
    auto is_simple_cmp = [](const Term* t) -> bool {
        if (!t || !t->is_application()) return false;
        std::string_view nm = t->as_app()->function()->name();
        if (nm == smtlib::NOT && t->as_app()->num_params() == 1) {
            t = strip_annotations(t->as_app()->param(0));
            if (!t || !t->is_application()) return false;
            nm = t->as_app()->function()->name();
        }
        return (nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
               t->as_app()->num_params() == 2 && t->as_app()->param(0)->sort()->is_numeric_sort();
    };

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty() && out_guards.size() < limit) {
        Term* t = strip_annotations(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (!t->is_application()) continue;
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::ITE && app->num_params() == 3) {
            Term* cond = strip_annotations(app->param(0));
            try_add_guard(cond);
            // If ITE condition is a Boolean combination of comparisons (e.g. s_split_49),
            // also extract its atomic linear comparisons as phase guards!
            if (cond && cond->is_application() &&
                (cond->as_app()->function()->name() == smtlib::OR ||
                 cond->as_app()->function()->name() == smtlib::AND)) {
                std::vector<Term*> cstk{cond};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> cvis;
                while (!cstk.empty() && out_guards.size() < limit) {
                    Term* ct = strip_annotations(cstk.back());
                    cstk.pop_back();
                    if (!ct || !cvis.insert(ct).second) continue;
                    if (is_simple_cmp(ct)) {
                        try_add_guard(ct);
                    } else if (ct->is_application()) {
                        for (Term* cp : ct->as_app()->parameters()) cstk.push_back(cp);
                    }
                }
            }
        } else if (is_simple_cmp(t) && dag_size(t) <= 10) {
            try_add_guard(t);
        }
        for (Term* p : app->parameters()) stk.push_back(p);
    }
    for (Term* eb : extra_boundary) {
        if (out_guards.size() >= limit) break;
        push_raw(eb);
    }
}

} // namespace

// =========================================================================
// Exact Constant Extraction & Normalization Helpers
// =========================================================================

bool extract_rational_const(const Term* t, Rational& out) {
    if (!t) return false;
    t = strip_annotations(const_cast<Term*>(t));
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return out.is_rational();
        }
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::MINUS && app->num_params() == 1) {
            Rational sub;
            if (extract_rational_const(app->param(0), sub)) {
                out = sub.negate();
                return true;
            }
        } else if (nm == smtlib::DIVIDE && app->num_params() == 2) {
            Rational a, b;
            if (extract_rational_const(app->param(0), a) &&
                extract_rational_const(app->param(1), b) && !b.is_zero()) {
                out = a.div(b);
                return out.is_rational();
            }
        } else if (nm == smtlib::TO_REAL && app->num_params() == 1) {
            return extract_rational_const(app->param(0), out);
        }
    }
    return false;
}

Rational floor_rational_exact(const Rational& r) {
    if (r.is_integral()) return r;
    BigInt q = BigInt::smt_div(r.numerator(), r.denominator());
    return Rational::value_of(q);
}

namespace {

constexpr uint32_t MAX_CLOSED_EVAL_DEPTH = 48;

std::optional<bool> eval_closed_bool_rec(const Term* t, uint32_t depth);

bool eval_closed_rational_rec(const Term* t, Rational& out, uint32_t depth) {
    if (!t || depth > MAX_CLOSED_EVAL_DEPTH) return false;
    t = strip_annotations(const_cast<Term*>(t));
    if (!t || !t->free_vars().empty()) return false;
    if (t->is_constant()) {
        return extract_rational_const(t, out) && !rational_too_large(out);
    }
    if (!t->is_application()) return false;
    auto* app = t->as_app();
    auto* fn = app->function();
    if (!fn || fn->is_uninterpreted() || fn->is_defined()) return false;

    std::string_view nm = fn->name();
    auto ps = app->parameters();

    if (nm == smtlib::PLUS && !ps.empty()) {
        Rational acc = Rational::zero();
        for (Term* p : ps) {
            Rational v;
            if (!eval_closed_rational_rec(p, v, depth + 1)) return false;
            acc = acc.add(v);
            if (rational_too_large(acc)) return false;
        }
        out = acc;
        return true;
    }
    if (nm == smtlib::MINUS && !ps.empty()) {
        Rational acc;
        if (!eval_closed_rational_rec(ps[0], acc, depth + 1)) return false;
        if (ps.size() == 1) {
            acc = acc.negate();
            if (rational_too_large(acc)) return false;
            out = acc;
            return true;
        }
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational v;
            if (!eval_closed_rational_rec(ps[i], v, depth + 1)) return false;
            acc = acc.sub(v);
            if (rational_too_large(acc)) return false;
        }
        out = acc;
        return true;
    }
    if (nm == smtlib::MUL && !ps.empty()) {
        Rational acc = Rational::one();
        for (Term* p : ps) {
            Rational v;
            if (!eval_closed_rational_rec(p, v, depth + 1)) return false;
            acc = acc.mul(v);
            if (rational_too_large(acc)) return false;
        }
        out = acc;
        return true;
    }
    if (nm == smtlib::DIVIDE && ps.size() >= 2 && t->sort()->is_real_sort()) {
        Rational acc;
        if (!eval_closed_rational_rec(ps[0], acc, depth + 1)) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational v;
            if (!eval_closed_rational_rec(ps[i], v, depth + 1) || v.is_zero()) return false;
            acc = acc.div(v);
            if (rational_too_large(acc)) return false;
        }
        out = acc;
        return true;
    }
    if (nm == smtlib::DIV && ps.size() >= 2 && t->sort()->is_int_sort()) {
        Rational acc;
        if (!eval_closed_rational_rec(ps[0], acc, depth + 1) || !acc.is_integral()) return false;
        for (size_t i = 1; i < ps.size(); ++i) {
            Rational v;
            if (!eval_closed_rational_rec(ps[i], v, depth + 1) || !v.is_integral() || v.is_zero()) {
                return false;
            }
            BigInt q = BigInt::smt_div(acc.numerator(), v.numerator());
            acc = Rational::value_of(q);
            if (rational_too_large(acc)) return false;
        }
        out = acc;
        return true;
    }
    if (nm == smtlib::MOD && ps.size() == 2 && t->sort()->is_int_sort()) {
        Rational a, b;
        if (!eval_closed_rational_rec(ps[0], a, depth + 1) || !a.is_integral()) return false;
        if (!eval_closed_rational_rec(ps[1], b, depth + 1) || !b.is_integral() || b.is_zero()) {
            return false;
        }
        BigInt m = BigInt::smt_mod(a.numerator(), b.numerator());
        out = Rational::value_of(m);
        return !rational_too_large(out);
    }
    if (nm == smtlib::ABS && ps.size() == 1) {
        Rational v;
        if (!eval_closed_rational_rec(ps[0], v, depth + 1)) return false;
        out = v.abs();
        return !rational_too_large(out);
    }
    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return eval_closed_rational_rec(ps[0], out, depth + 1);
    }
    if (nm == smtlib::TO_INT && ps.size() == 1) {
        Rational v;
        if (!eval_closed_rational_rec(ps[0], v, depth + 1)) return false;
        out = floor_rational_exact(v);
        return !rational_too_large(out);
    }
    if (nm == smtlib::ITE && ps.size() == 3) {
        auto cv = eval_closed_bool_rec(ps[0], depth + 1);
        if (!cv) return false;
        return eval_closed_rational_rec(*cv ? ps[1] : ps[2], out, depth + 1);
    }
    return false;
}

std::optional<bool> eval_closed_bool_rec(const Term* t, uint32_t depth) {
    if (!t || depth > MAX_CLOSED_EVAL_DEPTH) return std::nullopt;
    t = strip_annotations(const_cast<Term*>(t));
    if (!t || !t->free_vars().empty() || !t->is_application()) return std::nullopt;
    auto* app = t->as_app();
    auto* fn = app->function();
    if (!fn || fn->is_uninterpreted() || fn->is_defined()) return std::nullopt;

    std::string_view nm = fn->name();
    auto ps = app->parameters();

    if (nm == smtlib::TRUE_SYM && ps.empty()) return true;
    if (nm == smtlib::FALSE_SYM && ps.empty()) return false;
    if (nm == smtlib::NOT && ps.size() == 1) {
        auto v = eval_closed_bool_rec(ps[0], depth + 1);
        return v ? std::optional<bool>(!*v) : std::nullopt;
    }
    if (nm == smtlib::AND && !ps.empty()) {
        bool any_unknown = false;
        for (Term* p : ps) {
            auto v = eval_closed_bool_rec(p, depth + 1);
            if (!v) any_unknown = true;
            else if (!*v) return false;
        }
        return any_unknown ? std::nullopt : std::optional<bool>(true);
    }
    if (nm == smtlib::OR && !ps.empty()) {
        bool any_unknown = false;
        for (Term* p : ps) {
            auto v = eval_closed_bool_rec(p, depth + 1);
            if (!v) any_unknown = true;
            else if (*v) return true;
        }
        return any_unknown ? std::nullopt : std::optional<bool>(false);
    }
    if (nm == smtlib::IMPLIES && ps.size() >= 2) {
        auto res = eval_closed_bool_rec(ps.back(), depth + 1);
        for (size_t i = ps.size() - 1; i > 0; --i) {
            auto lhs = eval_closed_bool_rec(ps[i - 1], depth + 1);
            if ((lhs && !*lhs) || (res && *res)) {
                res = true;
            } else if (lhs && *lhs && res && !*res) {
                res = false;
            } else {
                res = std::nullopt;
            }
        }
        return res;
    }
    if (nm == smtlib::XOR && ps.size() >= 2) {
        bool acc = false;
        for (Term* p : ps) {
            auto v = eval_closed_bool_rec(p, depth + 1);
            if (!v) return std::nullopt;
            acc = (acc != *v);
        }
        return acc;
    }
    if (nm == smtlib::ITE && ps.size() == 3) {
        auto cv = eval_closed_bool_rec(ps[0], depth + 1);
        if (!cv) return std::nullopt;
        return eval_closed_bool_rec(*cv ? ps[1] : ps[2], depth + 1);
    }
    if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && ps.size() >= 2) {
        bool is_eq = (nm == smtlib::EQUALS);
        if (!is_eq && ps.size() > 16) return std::nullopt;
        if (ps[0]->sort()->is_numeric_sort()) {
            std::vector<Rational> vals;
            vals.reserve(ps.size());
            for (Term* p : ps) {
                if (!p->sort()->is_numeric_sort()) return std::nullopt;
                Rational r;
                if (!eval_closed_rational_rec(p, r, depth + 1)) return std::nullopt;
                vals.push_back(std::move(r));
            }
            if (is_eq) {
                for (size_t i = 1; i < vals.size(); ++i) {
                    if (vals[i] != vals[0]) return false;
                }
                return true;
            }
            for (size_t i = 0; i < vals.size(); ++i) {
                for (size_t j = i + 1; j < vals.size(); ++j) {
                    if (vals[i] == vals[j]) return false;
                }
            }
            return true;
        }
        if (ps[0]->sort()->is_bool_sort()) {
            std::vector<bool> vals;
            vals.reserve(ps.size());
            for (Term* p : ps) {
                if (!p->sort()->is_bool_sort()) return std::nullopt;
                auto v = eval_closed_bool_rec(p, depth + 1);
                if (!v) return std::nullopt;
                vals.push_back(*v);
            }
            if (is_eq) {
                for (size_t i = 1; i < vals.size(); ++i) {
                    if (vals[i] != vals[0]) return false;
                }
                return true;
            }
            for (size_t i = 0; i < vals.size(); ++i) {
                for (size_t j = i + 1; j < vals.size(); ++j) {
                    if (vals[i] == vals[j]) return false;
                }
            }
            return true;
        }
        return std::nullopt;
    }
    if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
        ps.size() >= 2) {
        std::vector<Rational> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) {
            if (!p->sort()->is_numeric_sort()) return std::nullopt;
            Rational r;
            if (!eval_closed_rational_rec(p, r, depth + 1)) return std::nullopt;
            vals.push_back(std::move(r));
        }
        for (size_t i = 1; i < vals.size(); ++i) {
            bool ok = false;
            if (nm == smtlib::LEQ) ok = (vals[i - 1] <= vals[i]);
            else if (nm == smtlib::LT) ok = (vals[i - 1] < vals[i]);
            else if (nm == smtlib::GEQ) ok = (vals[i - 1] >= vals[i]);
            else ok = (vals[i - 1] > vals[i]);
            if (!ok) return false;
        }
        return true;
    }
    if (nm == smtlib::IS_INT && ps.size() == 1) {
        Rational v;
        if (!eval_closed_rational_rec(ps[0], v, depth + 1)) return std::nullopt;
        return v.is_integral();
    }
    if (nm == smtlib::DIVISIBLE && ps.size() == 1 && fn->indices().size() == 1) {
        std::string_view idx_sv = fn->indices()[0];
        if (idx_sv.empty() || idx_sv.size() > 40) return std::nullopt;
        for (char ch : idx_sv) {
            if (ch < '0' || ch > '9') return std::nullopt;
        }
        BigInt k(idx_sv);
        if (k.signum() <= 0) return std::nullopt;
        Rational v;
        if (!eval_closed_rational_rec(ps[0], v, depth + 1) || !v.is_integral()) {
            return std::nullopt;
        }
        return BigInt::smt_mod(v.numerator(), k).is_zero();
    }
    return std::nullopt;
}

} // namespace

std::optional<bool> eval_closed_bool(const Term* t) {
    return eval_closed_bool_rec(t, 0);
}

bool normalize_linear_atom(SMTAffineTerm aff,
                           GuideAtomKind kind,
                           bool is_int,
                           bool strict_int_lt,
                           NormAtom& out) {
    if (aff.is_constant()) return false;
    Rational rhs = aff.constant().negate();
    aff.set_constant(Rational::zero());

    if (rational_too_large(rhs)) return false;
    for (const auto& se : aff.summands()) {
        if (!se.key || se.key->free_vars().empty() || term_has_leaked_aux_symbol(se.key) ||
            rational_too_large(se.value)) {
            return false;
        }
        if (se.key->is_application() && se.key->as_app()->function()->name() == smtlib::ITE) {
            return false;
        }
    }

    // Clear rational denominators on LHS (positive LCM scale preserves inequality polarity!).
    Rational scale = aff.normalize_to_int();
    if (rational_too_large(scale)) return false;
    rhs = rhs.mul(scale);
    if (rational_too_large(rhs)) return false;

    if (is_int) {
        if (kind == GuideAtomKind::LinLt) {
            kind = GuideAtomKind::LinLeq;
            strict_int_lt = true;
        }
        if (kind == GuideAtomKind::LinLeq) {
            if (strict_int_lt) {
                if (rhs.is_integral()) rhs = rhs.sub(Rational::one());
                else rhs = floor_rational_exact(rhs);
            } else {
                rhs = floor_rational_exact(rhs);
            }
            Rational g = aff.gcd_coeffs();
            if (!g.is_zero() && !g.is_one()) {
                Rational inv_g = g.inverse();
                aff.mul(inv_g);
                rhs = floor_rational_exact(rhs.mul(inv_g));
            }
        } else {
            // LinEq / LinNeq over Int
            Rational g = aff.gcd_coeffs();
            if (!g.is_zero() && !g.is_one()) {
                Rational inv_g = g.inverse();
                aff.mul(inv_g);
                rhs = rhs.mul(inv_g);
            }
            if (!rhs.is_integral()) return false;
            if (affine_leading_negative(aff)) {
                aff.negate();
                rhs = rhs.negate();
            }
        }
    } else {
        // Real (LRA): preserve exact rational rhs and strict `<` vs non-strict `<=`.
        Rational g = aff.gcd_coeffs();
        if (!g.is_zero() && !g.is_one()) {
            Rational inv_g = g.inverse();
            aff.mul(inv_g);
            rhs = rhs.mul(inv_g);
        }
        if ((kind == GuideAtomKind::LinEq || kind == GuideAtomKind::LinNeq) && affine_leading_negative(aff)) {
            aff.negate();
            rhs = rhs.negate();
        }
    }

    if (rational_too_large(rhs)) return false;
    for (const auto& se : aff.summands()) {
        if (rational_too_large(se.value)) return false;
    }

    out.kind = kind;
    out.is_int = is_int;
    out.lhs = std::move(aff);
    out.rhs = rhs;
    build_affine_keys(out.lhs, out.kind, out.is_int, out.lhs_key, out.support_key);
    return true;
}

bool decompose_cube_atoms(std::span<Term* const> cube_lits, std::vector<NormAtom>& out) {
    out.clear();
    out.reserve(cube_lits.size());
    for (Term* raw : cube_lits) {
        if (!raw) continue;
        // Soundly evaluate only provably closed interpreted ground constants (zero free vars,
        // zero uninterpreted/defined symbols): drop proven tautologies, reject proven falsehoods.
        if (auto cv = eval_closed_bool(raw)) {
            if (!*cv) return false;
            continue;
        }
        Term* t = strip_annotations(raw);
        bool neg = false;
        while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
               t->as_app()->num_params() == 1) {
            neg = !neg;
            t = strip_annotations(t->as_app()->param(0));
        }
        if (!t) continue;

        bool parsed = false;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            auto ps = app->parameters();

            // Canonicalize modular congruence literals `(mod aff m) = r`, `(mod aff m) != r`,
            // and `((_ divisible m) aff)` for small positive integer `m` so shifting offsets like
            // `(mod (+ 1 (+ 1 x)) 2) != 0` vs `(mod x 2) != 0` produce identical cluster keys!
            auto try_parse_mod_atom = [&](Term* expr, const BigInt& mod_k, const BigInt& rem_val,
                                          bool is_eq_polarity) -> bool {
                if (!expr || !expr->sort()->is_int_sort() || mod_k < BigInt(2) || mod_k > BigInt(64)) {
                    return false;
                }
                SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
                if (!aff.constant().is_integral()) return false;
                std::vector<std::pair<uint32_t, BigInt>> red_terms;
                for (const auto& se : aff.summands()) {
                    if (!se.key || !se.key->is_variable() || !se.value.is_integral()) return false;
                    BigInt c = BigInt::smt_mod(se.value.numerator(), mod_k);
                    if (!c.is_zero()) red_terms.emplace_back(se.key->id(), std::move(c));
                }
                BigInt eff_rem = BigInt::smt_mod(rem_val - aff.constant().numerator(), mod_k);
                if (red_terms.empty()) {
                    bool holds = is_eq_polarity ? eff_rem.is_zero() : !eff_rem.is_zero();
                    if (!holds) return false;
                    // Tautological congruence -> handled by caller? Emit nothing by marking parsed!
                    return true;
                }
                std::sort(red_terms.begin(), red_terms.end(),
                          [](const auto& a, const auto& b) { return a.first < b.first; });
                std::string mkey = is_eq_polarity ? "MOD:" : "NMOD:";
                mkey += mod_k.to_string();
                mkey += ":";
                for (const auto& [vid, coeff] : red_terms) {
                    mkey += std::to_string(vid);
                    mkey += "*";
                    mkey += coeff.to_string();
                    mkey += "+";
                }
                mkey += "=";
                mkey += eff_rem.to_string();
                NormAtom ma;
                ma.kind = GuideAtomKind::Opaque;
                ma.orig_lit = raw;
                ma.lhs_key = mkey;
                ma.support_key = std::move(mkey);
                out.push_back(std::move(ma));
                return true;
            };

            if (nm == smtlib::DIVISIBLE && ps.size() == 1 && app->function()->indices().size() == 1) {
                std::string_view idx_sv = app->function()->indices()[0];
                bool all_dig = !idx_sv.empty() && idx_sv.size() <= 4;
                for (char ch : idx_sv) {
                    if (ch < '0' || ch > '9') { all_dig = false; break; }
                }
                if (all_dig) {
                    BigInt mk(idx_sv);
                    if (try_parse_mod_atom(ps[0], mk, BigInt(0), !neg)) {
                        parsed = true;
                    }
                }
            } else if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && ps.size() == 2 &&
                       ps[0]->sort()->is_int_sort() && ps[1]->sort()->is_int_sort()) {
                Term* mod_side = nullptr;
                Rational rem_r;
                if (ps[0]->is_application() && ps[0]->as_app()->function()->name() == smtlib::MOD &&
                    ps[0]->as_app()->num_params() == 2 && extract_rational_const(ps[1], rem_r) &&
                    rem_r.is_integral()) {
                    mod_side = ps[0];
                } else if (ps[1]->is_application() && ps[1]->as_app()->function()->name() == smtlib::MOD &&
                           ps[1]->as_app()->num_params() == 2 && extract_rational_const(ps[0], rem_r) &&
                           rem_r.is_integral()) {
                    mod_side = ps[1];
                }
                if (mod_side) {
                    Rational mod_r;
                    if (extract_rational_const(mod_side->as_app()->param(1), mod_r) &&
                        mod_r.is_integral() && mod_r.numerator() >= BigInt(2) &&
                        mod_r.numerator() <= BigInt(64)) {
                        bool is_eq = (nm == smtlib::EQUALS) ? !neg : neg;
                        if (rem_r.signum() < 0 || rem_r >= mod_r) {
                            // `(mod x m)` is always in `[0, m-1]`!
                            if (is_eq) return false;
                            parsed = true; // Tautological `!=` -> drop
                        } else if (try_parse_mod_atom(mod_side->as_app()->param(0),
                                                      mod_r.numerator(), rem_r.numerator(), is_eq)) {
                            parsed = true;
                        }
                    }
                }
            }

            if (!parsed && ps.size() == 2 && ps[0]->sort()->is_numeric_sort() &&
                ps[1]->sort()->is_numeric_sort()) {
                bool is_int = ps[0]->sort()->is_int_sort() && ps[1]->sort()->is_int_sort();
                SMTAffineTerm diff = SMTAffineTerm::from_term(ps[0]);
                diff.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));

                if (diff.is_constant()) {
                    Rational c = diff.constant();
                    bool sat_val = true;
                    if (nm == smtlib::EQUALS) sat_val = neg ? !c.is_zero() : c.is_zero();
                    else if (nm == smtlib::DISTINCT) sat_val = neg ? c.is_zero() : !c.is_zero();
                    else if (nm == smtlib::LEQ) sat_val = neg ? (c > Rational::zero()) : (c <= Rational::zero());
                    else if (nm == smtlib::LT) sat_val = neg ? (c >= Rational::zero()) : (c < Rational::zero());
                    else if (nm == smtlib::GEQ) sat_val = neg ? (c < Rational::zero()) : (c >= Rational::zero());
                    else if (nm == smtlib::GT) sat_val = neg ? (c <= Rational::zero()) : (c > Rational::zero());
                    if (!sat_val) return false;
                    continue; // Drop tautological constant literal
                }

                if (nm == smtlib::EQUALS || nm == smtlib::DISTINCT) {
                    bool is_eq = (nm == smtlib::EQUALS) ? !neg : neg;
                    GuideAtomKind k = is_eq ? GuideAtomKind::LinEq : GuideAtomKind::LinNeq;
                    NormAtom na;
                    if (normalize_linear_atom(std::move(diff), k, is_int, false, na)) {
                        na.orig_lit = raw;
                        out.push_back(std::move(na));
                        parsed = true;
                    } else if (is_int && is_eq) {
                        // Integral equation with non-integral normalized rhs is unsatisfiable over Z.
                        SMTAffineTerm chk = SMTAffineTerm::from_term(ps[0]);
                        chk.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));
                        bool all_int_summands = !chk.summands().empty();
                        for (const auto& se : chk.summands()) {
                            if (!se.key || !se.key->sort()->is_int_sort() || rational_too_large(se.value)) {
                                all_int_summands = false;
                                break;
                            }
                        }
                        if (all_int_summands && !rational_too_large(chk.constant())) {
                            Rational r = chk.constant().negate();
                            chk.set_constant(Rational::zero());
                            Rational sc = chk.normalize_to_int();
                            r = r.mul(sc);
                            Rational g = chk.gcd_coeffs();
                            if (!rational_too_large(r) && !g.is_zero() && !r.div(g).is_integral()) {
                                return false;
                            }
                        }
                    }
                } else if (nm == smtlib::LEQ || nm == smtlib::LT ||
                           nm == smtlib::GEQ || nm == smtlib::GT) {
                    bool strict = false;
                    if (nm == smtlib::LEQ) {
                        if (neg) { diff.negate(); strict = true; }
                    } else if (nm == smtlib::LT) {
                        if (!neg) { strict = true; }
                        else { diff.negate(); strict = false; }
                    } else if (nm == smtlib::GEQ) {
                        if (!neg) { diff.negate(); strict = false; }
                        else { strict = true; }
                    } else { // GT
                        if (!neg) { diff.negate(); strict = true; }
                        else { strict = false; }
                    }
                    GuideAtomKind k = (!is_int && strict) ? GuideAtomKind::LinLt : GuideAtomKind::LinLeq;
                    NormAtom na;
                    if (normalize_linear_atom(std::move(diff), k, is_int, strict, na)) {
                        na.orig_lit = raw;
                        out.push_back(std::move(na));
                        parsed = true;
                    }
                }
            }
        }
        if (!parsed) {
            // Never drop unparsed ground terms (e.g. 0-arity uninterpreted background constants,
            // ground UFs, or unsimplified non-linear terms); keep them faithfully as Opaque.
            NormAtom opaque;
            opaque.kind = GuideAtomKind::Opaque;
            opaque.orig_lit = raw;
            opaque.lhs_key = "O:" + std::to_string(raw->id());
            opaque.support_key = opaque.lhs_key;
            out.push_back(std::move(opaque));
        }
    }

    std::sort(out.begin(), out.end(), [](const NormAtom& a, const NormAtom& b) {
        if (a.lhs_key != b.lhs_key) return a.lhs_key < b.lhs_key;
        return a.rhs < b.rhs;
    });
    // Tighten redundant duplicate-LHS atoms:
    //  - `lhs <= c1 /\ lhs <= c2` (c1 <= c2) -> keep tightest `lhs <= c1`!
    //  - `lhs <  c1 /\ lhs <  c2` (c1 <= c2) -> keep tightest `lhs <  c1`!
    //  - `lhs =  c1 /\ lhs =  c2` (c1 != c2) -> contradictory (return false)!
    std::vector<NormAtom> tightened;
    tightened.reserve(out.size());
    for (auto& na : out) {
        if (!tightened.empty() && tightened.back().lhs_key == na.lhs_key) {
            if (na.kind == GuideAtomKind::LinLeq || na.kind == GuideAtomKind::LinLt) {
                // Sorted by rhs ascending, so `tightened.back()` is already <= `na.rhs` (tighter!).
                continue;
            }
            if (na.kind == GuideAtomKind::LinEq) {
                if (tightened.back().rhs != na.rhs) return false; // Contradictory equalities!
                continue;
            }
            if (tightened.back().rhs == na.rhs) continue;
        }
        tightened.push_back(std::move(na));
    }
    out = std::move(tightened);
    return true;
}

Term* norm_atom_to_term(Theory& th, const NormAtom& atom) {
    if (!atom.is_linear()) return atom.orig_lit;
    Sort* s = atom.is_int ? th.int_sort() : th.real_sort();
    Sort* s2[2] = {s, s};

    SMTAffineTerm lhs = atom.lhs;
    Rational rhs = atom.rhs;
    if (!atom.is_int && !rhs.is_integral()) {
        // Clear small rational denominators for cleaner Real terms when safe.
        const BigInt& den = rhs.denominator();
        if (den.bit_length() <= 32) {
            Rational sc = Rational::value_of(den);
            lhs.mul(sc);
            rhs = rhs.mul(sc);
        }
    }
    if (atom.is_int && !rhs.is_integral()) {
        if (atom.kind == GuideAtomKind::LinLeq) rhs = floor_rational_exact(rhs);
        else return nullptr;
    }

    Term* lhs_t = lhs.to_term(th, s);
    Term* rhs_t = th.constant(rhs, s);
    Term* res = nullptr;
    switch (atom.kind) {
        case GuideAtomKind::LinLeq:
            res = th.term(th.get_function(smtlib::LEQ, s2), lhs_t, rhs_t);
            break;
        case GuideAtomKind::LinLt:
            res = th.term(th.get_function(smtlib::LT, s2), lhs_t, rhs_t);
            break;
        case GuideAtomKind::LinEq:
            res = th.mk_eq(lhs_t, rhs_t);
            break;
        case GuideAtomKind::LinNeq:
            res = th.mk_not(th.mk_eq(lhs_t, rhs_t));
            break;
        case GuideAtomKind::Opaque:
            res = atom.orig_lit;
            break;
    }
    return res ? simplify_chc_term(th, res) : nullptr;
}

// =========================================================================
// General Recursive Structural Anti-Unification
// =========================================================================

AntiUnifyResult anti_unify_terms(Theory& th, Term* a, Term* b, uint32_t max_placeholders) {
    AntiUnifyResult res;
    if (!a || !b || !a->sort()->real_sort()->equals_sort(b->sort()->real_sort())) {
        return res;
    }

    struct PairKey {
        Sort* sort;
        Rational ra;
        Rational rb;
        bool operator==(const PairKey& o) const noexcept {
            return sort == o.sort && ra == o.ra && rb == o.rb;
        }
    };
    std::vector<std::pair<PairKey, TermVariable*>> ph_cache;

    std::function<Term*(Term*, Term*)> rec = [&](Term* x, Term* y) -> Term* {
        x = strip_annotations(x);
        y = strip_annotations(y);
        if (!x || !y) return nullptr;
        if (x == y) return x;
        if (!x->sort()->real_sort()->equals_sort(y->sort()->real_sort())) return nullptr;

        Rational rx, ry;
        if (x->sort()->is_numeric_sort() && extract_rational_const(x, rx) &&
            extract_rational_const(y, ry)) {
            Sort* s = x->sort()->real_sort();
            PairKey pk{s, rx, ry};
            for (const auto& [k, v] : ph_cache) {
                if (k == pk) return v;
            }
            if (res.placeholders.size() >= max_placeholders) return nullptr;
            TermVariable* v = th.create_fresh_term_variable(
                "gg_v_" + std::to_string(res.placeholders.size()), s);
            ph_cache.emplace_back(pk, v);
            res.placeholders.push_back(v);
            res.subst_a.push_back(rx);
            res.subst_b.push_back(ry);
            return v;
        }

        if (x->is_application() && y->is_application()) {
            auto* ax = x->as_app();
            auto* ay = y->as_app();
            if (ax->function() != ay->function() || ax->num_params() != ay->num_params()) {
                return nullptr;
            }
            std::vector<Term*> args;
            args.reserve(ax->num_params());
            for (size_t i = 0; i < ax->num_params(); ++i) {
                Term* sub = rec(ax->param(i), ay->param(i));
                if (!sub) return nullptr;
                args.push_back(sub);
            }
            return th.term(ax->function(), args);
        }
        return nullptr;
    };

    Term* pat = rec(a, b);
    if (!pat) return AntiUnifyResult{};
    res.ok = true;
    res.pattern = pat;
    return res;
}

// =========================================================================
// ConvexClosure: Exact Rational RREF Affine Hull + Polyhedral Envelope
// =========================================================================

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

// =========================================================================
// ChcGlobalGuide Implementation
// =========================================================================

ChcGlobalGuide::ChcGlobalGuide(const ChcProblem& prob, const GuidanceConfig& cfg)
    : prob_(prob),
      th_(*prob.th),
      cfg_(cfg),
      rel_info_(prob.rels.size()),
      clusters_(prob.rels.size()),
      support_clusters_(prob.rels.size()) {
    init_relation_metadata();
}

void ChcGlobalGuide::init_relation_metadata() {
    const uint32_t num_rels = static_cast<uint32_t>(prob_.rels.size());
    for (uint32_t r = 0; r < num_rels; ++r) {
        auto& info = rel_info_[r];
        const auto& params = prob_.rels[r].canonical_params;
        for (uint32_t i = 0; i < params.size(); ++i) {
            Sort* rs = params[i]->sort()->real_sort();
            if (rs->is_int_sort() || rs->is_real_sort()) {
                info.numeric_param_indices.push_back(i);
                info.numeric_param_is_int.push_back(rs->is_int_sort());
            }
        }
    }

    // Extract transition phase/ITE guards over canonical_params from each defining clause.
    for (const HornClause& c : prob_.clauses) {
        if (!c.head.has_value() || !c.constraint || c.body.empty()) continue;
        uint32_t hrel = c.head->rel_id;
        auto& info = rel_info_[hrel];
        if (info.phase_guards.size() >= 24) continue;

        const auto& cparams = prob_.rels[hrel].canonical_params;
        std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(
            info.phase_guards.begin(), info.phase_guards.end());

        // Map body-slot variables of self-loop occurrences back to canonical_params.
        for (const RelApp& b : c.body) {
            if (b.rel_id != hrel || b.args.size() != cparams.size()) continue;
            std::unordered_map<TermVariable*, Term*> var_to_param;
            bool ok = true;
            for (size_t i = 0; i < b.args.size(); ++i) {
                if (!b.args[i]->is_variable()) continue;
                TermVariable* bv = b.args[i]->as_var();
                if (var_to_param.count(bv)) { ok = false; break; }
                var_to_param[bv] = cparams[i];
            }
            if (!ok || var_to_param.empty()) continue;
            Term* mapped = substitute_term(th_, c.constraint, var_to_param);
            collect_branch_guards(th_, mapped, allowed, info.phase_guards, seen, 24);
        }
    }
}

uint32_t ChcGlobalGuide::num_clusters(uint32_t rel_id) const noexcept {
    if (rel_id >= clusters_.size()) return 0;
    return static_cast<uint32_t>(clusters_[rel_id].size());
}

std::vector<Rational> ChcGlobalGuide::extract_model_point(uint32_t rel_id,
                                                          std::span<Term* const> param_vals) const {
    if (rel_id >= rel_info_.size()) return {};
    const auto& info = rel_info_[rel_id];
    if (info.numeric_param_indices.empty() || param_vals.empty()) return {};
    std::vector<Rational> pt;
    pt.reserve(info.numeric_param_indices.size());
    for (uint32_t idx : info.numeric_param_indices) {
        if (idx >= param_vals.size() || !param_vals[idx]) return {};
        Rational r;
        if (!extract_rational_const(param_vals[idx], r) || rational_too_large(r)) return {};
        pt.push_back(std::move(r));
    }
    return pt;
}

void ChcGlobalGuide::mark_cluster_subsumed(uint32_t rel_id, const std::string& cluster_key) {
    if (rel_id >= clusters_.size() || cluster_key.empty()) return;
    auto it = clusters_[rel_id].find(cluster_key);
    if (it != clusters_[rel_id].end()) {
        // Keep the latest observation so a subsequent reverse/tighter drift (e.g. 4,6,7 -> 4,3,2)
        // can still cluster cleanly, and refund gas on a successful subsumption!
        if (it->second.obs.size() > 1) {
            ClusterObservation latest = std::move(it->second.obs.back());
            it->second.obs.clear();
            it->second.obs.push_back(std::move(latest));
        }
        it->second.last_triggered_size = 0;
        if (it->second.gas < cfg_.cluster_gas) ++it->second.gas;
        it->second.subsumed = true;
    }
}

// =========================================================================
// Exact Parameter Quantifier Elimination for `Subsume`
// =========================================================================

bool ChcGlobalGuide::eliminate_params_subsume(const LemmaCluster& cluster,
                                              const ConvexClosureResult& cc,
                                              const std::vector<LinearConstraint>& param_ineqs,
                                              std::vector<Term*>& out_cube_lits) const {
    out_cube_lits.clear();
    if (!cc.valid || cc.affine_dim == 0 || cc.affine_dim > 6) return false;
    const uint32_t rank = cc.affine_dim;

    std::vector<Term*> stationary;
    std::vector<ParamLinConstr> eqs;
    std::vector<ParamLinConstr> ineqs;
    std::vector<ParamLinConstr> neqs;

    // 1. Keep opaque/non-linear atoms and stationary linear atoms.
    std::vector<bool> lin_var_constant(cluster.linear_indices.size(), false);
    for (size_t li = 0; li < cluster.linear_indices.size(); ++li) {
        bool all_z = true;
        for (uint32_t q = 0; q < rank; ++q) {
            if (!cc.basis[q][li].is_zero()) { all_z = false; break; }
        }
        lin_var_constant[li] = all_z;
    }

    size_t li_cursor = 0;
    for (size_t ti = 0; ti < cluster.template_atoms.size(); ++ti) {
        const NormAtom& tpl = cluster.template_atoms[ti];
        if (!tpl.is_linear()) {
            if (tpl.orig_lit) stationary.push_back(tpl.orig_lit);
            continue;
        }
        const size_t li = li_cursor++;
        if (lin_var_constant[li]) {
            // Constant across the whole cluster -> stationary literal!
            NormAtom fixed = tpl;
            fixed.rhs = cc.origin[li];
            Term* ft = norm_atom_to_term(th_, fixed);
            if (!ft) return false;
            stationary.push_back(ft);
            continue;
        }

        // Substitute v_li = origin[li] + sum_q basis[q][li] * t_q into `lhs <op> v_li`:
        //   lhs - sum_q basis[q][li] * t_q <op> origin[li]
        ParamLinConstr pc;
        pc.x_part = tpl.lhs;
        pc.t_part.resize(rank, Rational::zero());
        for (uint32_t q = 0; q < rank; ++q) {
            pc.t_part[q] = cc.basis[q][li].negate();
        }
        pc.rhs = cc.origin[li];
        pc.is_eq = (tpl.kind == GuideAtomKind::LinEq);
        pc.is_strict = (tpl.kind == GuideAtomKind::LinLt);
        pc.is_int = tpl.is_int;
        if (param_constr_too_large(pc)) return false;
        if (tpl.kind == GuideAtomKind::LinNeq) neqs.push_back(std::move(pc));
        else if (pc.is_eq) eqs.push_back(std::move(pc));
        else ineqs.push_back(std::move(pc));
    }

    // Add parameter-space constraints F * t <= g (e.g. ray cone or convex hull).
    bool cluster_all_int = true;
    for (size_t idx : cluster.linear_indices) {
        if (!cluster.template_atoms[idx].is_int) { cluster_all_int = false; break; }
    }
    for (const auto& pi : param_ineqs) {
        if (pi.coeffs.size() != rank) continue;
        ParamLinConstr pc;
        pc.t_part = pi.coeffs;
        pc.rhs = pi.rhs;
        pc.is_eq = pi.is_eq;
        pc.is_strict = pi.is_strict;
        pc.is_int = cluster_all_int;
        if (param_constr_too_large(pc)) return false;
        if (pc.is_eq) eqs.push_back(std::move(pc));
        else ineqs.push_back(std::move(pc));
    }

    // 2. Eliminate t_0 .. t_{rank-1} by smart-ordered exact Gaussian substitution + Fourier-Motzkin.
    std::vector<bool> eliminated(rank, false);
    for (uint32_t step = 0; step < rank; ++step) {
        // 2a. Prefer any un-eliminated parameter that appears in an equality (smallest x_part & unit coeff).
        uint32_t chosen_q = rank;
        size_t piv_eq = eqs.size();
        for (uint32_t q = 0; q < rank; ++q) {
            if (eliminated[q]) continue;
            for (size_t i = 0; i < eqs.size(); ++i) {
                if (eqs[i].t_part[q].is_zero()) continue;
                if (piv_eq == eqs.size() ||
                    eqs[i].x_part.num_summands() < eqs[piv_eq].x_part.num_summands() ||
                    (eqs[i].x_part.num_summands() == eqs[piv_eq].x_part.num_summands() &&
                     (eqs[i].t_part[q].is_one() || eqs[i].t_part[q].is_mone()))) {
                    chosen_q = q;
                    piv_eq = i;
                }
            }
        }

        if (piv_eq < eqs.size() && chosen_q < rank) {
            eliminated[chosen_q] = true;
            ParamLinConstr pivot = std::move(eqs[piv_eq]);
            eqs.erase(eqs.begin() + static_cast<std::ptrdiff_t>(piv_eq));
            Rational inv_a = pivot.t_part[chosen_q].inverse();

            auto subst_into = [&](ParamLinConstr& c) -> bool {
                if (c.t_part[chosen_q].is_zero()) return true;
                Rational factor = c.t_part[chosen_q].mul(inv_a).negate();
                c.x_part.add(factor, pivot.x_part);
                for (uint32_t j = 0; j < rank; ++j) {
                    if (j == chosen_q) c.t_part[j] = Rational::zero();
                    else if (!pivot.t_part[j].is_zero()) {
                        c.t_part[j] = c.t_part[j].add(factor.mul(pivot.t_part[j]));
                    }
                }
                c.rhs = c.rhs.add(factor.mul(pivot.rhs));
                c.is_int = c.is_int && pivot.is_int;
                return !param_constr_too_large(c);
            };

            for (auto& e : eqs) {
                if (!subst_into(e)) return false;
            }
            for (auto& in : ineqs) {
                if (!subst_into(in)) return false;
            }
            for (auto& nq : neqs) {
                if (!subst_into(nq)) return false;
            }
            continue;
        }

        // 2b. Pick the un-eliminated parameter minimizing Fourier-Motzkin pair blowup |pos| * |neg|.
        size_t best_prod = SIZE_MAX;
        for (uint32_t q = 0; q < rank; ++q) {
            if (eliminated[q]) continue;
            size_t pc = 0, nc = 0;
            for (const auto& in : ineqs) {
                int s = in.t_part[q].signum();
                if (s > 0) ++pc;
                else if (s < 0) ++nc;
            }
            size_t prod = pc * nc;
            if (prod < best_prod) {
                best_prod = prod;
                chosen_q = q;
            }
        }
        if (chosen_q >= rank) break;
        eliminated[chosen_q] = true;

        std::vector<ParamLinConstr> pos, neg, rest;
        for (auto& in : ineqs) {
            int s = in.t_part[chosen_q].signum();
            if (s > 0) pos.push_back(std::move(in));
            else if (s < 0) neg.push_back(std::move(in));
            else rest.push_back(std::move(in));
        }

        size_t pairs = 0;
        for (const auto& p : pos) {
            for (const auto& n : neg) {
                if (++pairs > MAX_FM_PAIRS) return false;
                Rational wp = n.t_part[chosen_q].negate(); // > 0
                Rational wn = p.t_part[chosen_q];          // > 0
                ParamLinConstr comb;
                comb.x_part = p.x_part;
                comb.x_part.mul(wp);
                comb.x_part.add(wn, n.x_part);
                comb.t_part.resize(rank, Rational::zero());
                for (uint32_t j = 0; j < rank; ++j) {
                    if (j == chosen_q) continue;
                    comb.t_part[j] = wp.mul(p.t_part[j]).add(wn.mul(n.t_part[j]));
                }
                comb.rhs = wp.mul(p.rhs).add(wn.mul(n.rhs));
                comb.is_eq = false;
                comb.is_strict = p.is_strict || n.is_strict;
                comb.is_int = p.is_int && n.is_int;
                if (param_constr_too_large(comb)) return false;

                if (comb.x_part.is_constant() && all_zero_vec(comb.t_part)) {
                    // Constant constraint `0 <= rhs` (or `0 < rhs`)
                    bool ok = comb.is_strict ? (Rational::zero() < comb.rhs)
                                             : (Rational::zero() <= comb.rhs);
                    if (!ok) return false; // Existential is empty!
                    continue;
                }
                rest.push_back(std::move(comb));
            }
        }
        ineqs = std::move(rest);
    }

    // 3. Emit remaining pure-x constraints as canonical NormAtoms -> Terms.
    std::vector<Term*> result = std::move(stationary);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(result.begin(), result.end());

    auto emit_constr = [&](const ParamLinConstr& c) -> bool {
        if (c.x_part.is_constant()) {
            bool ok = c.is_eq ? c.rhs.is_zero()
                              : (c.is_strict ? (Rational::zero() < c.rhs)
                                             : (Rational::zero() <= c.rhs));
            return ok;
        }
        SMTAffineTerm aff = c.x_part;
        aff.set_constant(c.rhs.negate());
        GuideAtomKind k = c.is_eq ? GuideAtomKind::LinEq
                             : ((!c.is_int && c.is_strict) ? GuideAtomKind::LinLt : GuideAtomKind::LinLeq);
        // Check actual variable sorts in `aff` so pure-Int never produces Real or vice versa.
        bool eff_int = c.is_int;
        for (const auto& se : aff.summands()) {
            if (se.key && !se.key->sort()->is_int_sort()) {
                eff_int = false;
                break;
            }
        }
        if (eff_int && k == GuideAtomKind::LinLt) k = GuideAtomKind::LinLeq;
        NormAtom na;
        if (!normalize_linear_atom(std::move(aff), k, eff_int, c.is_strict, na)) {
            return false;
        }
        Term* t = norm_atom_to_term(th_, na);
        if (!t || t == th_.false_term()) return false;
        if (t != th_.true_term() && seen.insert(t).second) {
            result.push_back(t);
        }
        return true;
    };

    for (const auto& e : eqs) {
        if (!emit_constr(e)) return false;
    }
    for (const auto& in : ineqs) {
        if (!emit_constr(in)) return false;
    }
    for (const auto& nq : neqs) {
        // Keep a disequality only if all parameters t_q were eliminated by equalities!
        if (!all_zero_vec(nq.t_part) || nq.x_part.is_constant()) continue;
        SMTAffineTerm aff = nq.x_part;
        aff.set_constant(nq.rhs.negate());
        bool eff_int = nq.is_int;
        for (const auto& se : aff.summands()) {
            if (se.key && !se.key->sort()->is_int_sort()) {
                eff_int = false;
                break;
            }
        }
        NormAtom na;
        if (normalize_linear_atom(std::move(aff), GuideAtomKind::LinNeq, eff_int, false, na)) {
            if (Term* t = norm_atom_to_term(th_, na); t && t != th_.true_term() && seen.insert(t).second) {
                result.push_back(t);
            }
        }
    }

    if (result.empty() || result.size() > MAX_SUBSUME_LITS) return false;
    out_cube_lits = std::move(result);
    return true;
}

// =========================================================================
// Candidate Synthesis: Subsume, Conjecture, Support-Drift, Model Affine Hull
// =========================================================================

std::vector<GuidanceCandidate> ChcGlobalGuide::synthesize_subsume_candidates(
    const LemmaCluster& cluster) const {
    std::vector<GuidanceCandidate> out;
    if (cluster.obs.size() < 2 || cluster.linear_indices.empty()) return out;

    std::vector<std::vector<Rational>> pts;
    pts.reserve(cluster.obs.size());
    for (const auto& ob : cluster.obs) pts.push_back(ob.rhs_vec);

    ConvexClosureResult cc = ConvexClosure::compute(pts);
    if (!cc.valid) return out;

    std::unordered_set<std::string> seen_cubes;
    auto push_cand = [&](std::vector<Term*> lits, bool may_pob, uint8_t prio, const char* tag) {
        if (lits.empty() || lits.size() > MAX_SUBSUME_LITS) return;
        std::string k = cube_lits_key(lits);
        if (!seen_cubes.insert(k).second) return;
        std::vector<Term*> base_lits = lits;
        out.push_back(GuidanceCandidate{std::move(lits), may_pob, prio, tag});
        // Split any surviving linear disequality `lhs != rhs` (e.g. `p0 - p1 != 0` from a
        // `not(= a b)` query!) into its two convex half-spaces `lhs < rhs` and `lhs > rhs`
        // so Spacer can prove each side independently as an inductive inequality!
        if (base_lits.size() <= 4) {
            std::vector<NormAtom> nas;
            if (decompose_cube_atoms(base_lits, nas) && nas.size() == base_lits.size()) {
                for (size_t i = 0; i < nas.size(); ++i) {
                    if (nas[i].kind != GuideAtomKind::LinNeq) continue;
                    NormAtom lt_a, gt_a;
                    SMTAffineTerm aff_lt = nas[i].lhs;
                    aff_lt.set_constant(nas[i].rhs.negate());
                    SMTAffineTerm aff_gt = nas[i].lhs;
                    aff_gt.negate();
                    aff_gt.set_constant(nas[i].rhs);
                    GuideAtomKind hk = nas[i].is_int ? GuideAtomKind::LinLeq : GuideAtomKind::LinLt;
                    bool ok_lt = normalize_linear_atom(std::move(aff_lt), hk, nas[i].is_int, true, lt_a);
                    bool ok_gt = normalize_linear_atom(std::move(aff_gt), hk, nas[i].is_int, true, gt_a);
                    for (const auto& pair_ok : {std::make_pair(ok_lt, &lt_a), std::make_pair(ok_gt, &gt_a)}) {
                        if (!pair_ok.first) continue;
                        Term* ht = norm_atom_to_term(th_, *pair_ok.second);
                        if (!ht) continue;
                        std::vector<Term*> split_lits;
                        split_lits.reserve(nas.size());
                        for (size_t j = 0; j < nas.size(); ++j) {
                            split_lits.push_back(j == i ? ht : nas[j].orig_lit);
                        }
                        std::string sk = cube_lits_key(split_lits);
                        if (seen_cubes.insert(sk).second) {
                            out.push_back(GuidanceCandidate{std::move(split_lits), may_pob,
                                                            prio, "subsume-neq-split"});
                        }
                    }
                }
            }
        }
        // If a multi-literal subsuming cube contains a single-variable equality `x = c`,
        // also emit half-space relaxations (`x >= c` and `x <= c`) so drifting boundaries
        // like `(A = 50008 /\ B <= 50000)` can widen to `(A >= 50008 /\ B <= 50000)`!
        if (base_lits.size() >= 2 && base_lits.size() <= 4) {
            std::vector<NormAtom> nas;
            if (decompose_cube_atoms(base_lits, nas) && nas.size() == base_lits.size()) {
                for (size_t i = 0; i < nas.size(); ++i) {
                    if (nas[i].kind != GuideAtomKind::LinEq || nas[i].lhs.num_summands() != 1) continue;
                    NormAtom le_a = nas[i];
                    le_a.kind = GuideAtomKind::LinLeq;
                    NormAtom ge_a = nas[i];
                    ge_a.kind = GuideAtomKind::LinLeq;
                    ge_a.lhs.negate();
                    ge_a.rhs = ge_a.rhs.negate();
                    for (const NormAtom& ha : {ge_a, le_a}) {
                        Term* ht = norm_atom_to_term(th_, ha);
                        if (!ht) continue;
                        std::vector<Term*> relx;
                        relx.reserve(nas.size());
                        for (size_t j = 0; j < nas.size(); ++j) {
                            relx.push_back(j == i ? ht : nas[j].orig_lit);
                        }
                        std::string rk = cube_lits_key(relx);
                        if (seen_cubes.insert(rk).second) {
                            out.push_back(GuidanceCandidate{std::move(relx), may_pob,
                                                            prio, "subsume-eq-relax"});
                        }
                    }
                }
            }
        }
    };

    // 1. Strongest global Subsume: unbounded affine hull (t free in Q^r).
    //    Automatically drops single-sided drifting literals AND cancels opposite-drift parameters!
    {
        std::vector<Term*> lits;
        if (eliminate_params_subsume(cluster, cc, {}, lits)) {
            push_cand(std::move(lits), /*may_pob=*/true, /*prio=*/0, "subsume-affine");
        }
    }

    // 2. Ray-extrapolated polyhedral cone Subsume: conv(P) + cone(dir).
    //    Synthesizes phased invariants like `y <= 5000 \/ y <= x` or `A >= 0`.
    //    When the sliding window has > 3 observations, ALSO compute the tight recent 3-point ray
    //    (e.g. from `16, 17, 19` -> `B >= 16` when earlier `B >= 1` was too strong)!
    if (pts.size() > 3) {
        std::vector<std::vector<Rational>> recent3(pts.end() - 3, pts.end());
        ConvexClosureResult cc3 = ConvexClosure::compute(recent3);
        if (cc3.valid) {
            for (const auto& cone : cc3.param_ray_cones) {
                std::vector<Term*> lits;
                if (eliminate_params_subsume(cluster, cc3, cone, lits)) {
                    push_cand(std::move(lits), /*may_pob=*/true, /*prio=*/1, "subsume-ray-recent");
                }
            }
        }
    }
    for (const auto& cone : cc.param_ray_cones) {
        std::vector<Term*> lits;
        if (eliminate_params_subsume(cluster, cc, cone, lits)) {
            push_cand(std::move(lits), /*may_pob=*/true, /*prio=*/1, "subsume-ray");
        }
    }

    // 3. Zero-limit / shrinking-drift Subsume (critical for LRA geometric decay 1/2, 1/4, 1/8 -> 0!).
    if (cc.affine_dim == 1 && cc.param_points.size() >= 3) {
        const auto& p_prev = pts[pts.size() - 2];
        const auto& p_last = pts[pts.size() - 1];
        bool any_shrinking_to_zero = false;
        std::vector<Term*> zero_lits;
        size_t li = 0;
        for (const NormAtom& tpl : cluster.template_atoms) {
            if (!tpl.is_linear()) {
                if (tpl.orig_lit) zero_lits.push_back(tpl.orig_lit);
                continue;
            }
            Rational r_prev = p_prev[li];
            Rational r_last = p_last[li];
            NormAtom na = tpl;
            if (!r_last.is_zero() && r_prev.signum() == r_last.signum() &&
                r_last.abs() < r_prev.abs()) {
                na.rhs = Rational::zero();
                any_shrinking_to_zero = true;
            } else {
                na.rhs = r_last;
            }
            if (Term* t = norm_atom_to_term(th_, na)) zero_lits.push_back(t);
            ++li;
        }
        if (any_shrinking_to_zero) {
            push_cand(std::move(zero_lits), /*may_pob=*/true, /*prio=*/1, "subsume-zero-limit");
        }
    }

    // 3b. Exact integer lattice congruence extraction (step-GCD parity/modulus invariants):
    //     e.g., observations stepping by 2 (`x = 77, 75, 73` or `A - B = 1, -1, -3`) yield
    //     `(= (mod lhs 2) 1)`, directly capturing count_by_2 / phases_m / s_mutants_22!
    if (cc.affine_dim == 1 && pts.size() >= 3) {
        std::vector<Term*> stat_lits;
        {
            size_t li_s = 0;
            for (const NormAtom& tpl : cluster.template_atoms) {
                if (!tpl.is_linear()) {
                    if (tpl.orig_lit) stat_lits.push_back(tpl.orig_lit);
                    continue;
                }
                if (cc.basis[0][li_s].is_zero()) {
                    NormAtom fa = tpl;
                    fa.rhs = cc.origin[li_s];
                    if (Term* ft = norm_atom_to_term(th_, fa)) stat_lits.push_back(ft);
                }
                ++li_s;
            }
        }
        Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
        FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
        size_t li = 0;
        uint32_t mod_emitted = 0;
        for (const NormAtom& tpl : cluster.template_atoms) {
            if (!tpl.is_linear()) continue;
            const size_t cur_li = li++;
            if (mod_emitted >= 3) break;
            if (!tpl.is_int || tpl.lhs.num_summands() == 0 || tpl.lhs.num_summands() > 2) continue;
            if (tpl.kind != GuideAtomKind::LinEq && tpl.kind != GuideAtomKind::LinLeq) continue;
            if (cc.basis[0][cur_li].is_zero()) continue;
            bool all_int_keys = true;
            for (const auto& se : tpl.lhs.summands()) {
                if (!se.key || !se.key->sort()->is_int_sort()) { all_int_keys = false; break; }
            }
            if (!all_int_keys) continue;

            BigInt step_gcd(0);
            bool all_int_rhs = true;
            for (size_t i = 0; i < pts.size(); ++i) {
                if (!pts[i][cur_li].is_integral()) { all_int_rhs = false; break; }
                if (i > 0) {
                    BigInt d = (pts[i][cur_li].numerator() - pts[0][cur_li].numerator()).abs();
                    if (!d.is_zero()) {
                        step_gcd = step_gcd.is_zero() ? d : BigInt::gcd(step_gcd, d);
                    }
                }
            }
            if (!all_int_rhs || step_gcd < BigInt(2) || step_gcd > BigInt(16)) continue;
            BigInt rem = BigInt::smt_mod(pts[0][cur_li].numerator(), step_gcd);
            Term* lhs_t = tpl.lhs.to_term(th_, th_.int_sort());
            Term* mod_eq = simplify_chc_term(
                th_, th_.mk_eq(th_.term(mod_f, lhs_t, th_.constant(Rational::value_of(step_gcd), th_.int_sort())),
                               th_.constant(Rational::value_of(rem), th_.int_sort())));
            if (!mod_eq || mod_eq == th_.true_term() || mod_eq == th_.false_term()) continue;
            push_cand(std::vector<Term*>{mod_eq}, /*may_pob=*/false, /*prio=*/1, "subsume-mod-congruence");
            if (!stat_lits.empty() && stat_lits.size() <= 2) {
                std::vector<Term*> guarded = stat_lits;
                guarded.push_back(mod_eq);
                push_cand(std::move(guarded), /*may_pob=*/false, /*prio=*/1, "subsume-mod-guarded");
            }
            ++mod_emitted;
        }
    }

    // 4. Individual-literal drift drop fallback when 2..3 linear atoms drifted without cancellation.
    if (out.empty() && cluster.linear_indices.size() >= 2 && cluster.linear_indices.size() <= 4) {
        std::vector<size_t> drifting_lis;
        for (size_t li = 0; li < cluster.linear_indices.size(); ++li) {
            bool varies = false;
            for (uint32_t q = 0; q < cc.affine_dim; ++q) {
                if (!cc.basis[q][li].is_zero()) { varies = true; break; }
            }
            if (varies) drifting_lis.push_back(li);
        }
        if (drifting_lis.size() >= 2 && drifting_lis.size() <= 3) {
            const auto& v_first = pts.front();
            const auto& v_last = pts.back();
            for (size_t drop_li : drifting_lis) {
                std::vector<Term*> cand;
                size_t li = 0;
                for (const NormAtom& tpl : cluster.template_atoms) {
                    if (!tpl.is_linear()) {
                        if (tpl.orig_lit) cand.push_back(tpl.orig_lit);
                        continue;
                    }
                    if (li != drop_li) {
                        NormAtom na = tpl;
                        na.rhs = (v_first[li] > v_last[li]) ? v_first[li] : v_last[li];
                        if (Term* t = norm_atom_to_term(th_, na)) cand.push_back(t);
                    }
                    ++li;
                }
                push_cand(std::move(cand), /*may_pob=*/false, /*prio=*/2, "subsume-drop-one");
            }
        }
    }

    return out;
}

void ChcGlobalGuide::append_model_affine_candidates(
    uint32_t rel_id,
    const std::vector<std::vector<Rational>>& model_pts,
    std::span<Term* const> bad_cube_lits,
    std::vector<GuidanceCandidate>& out) const {
    if (rel_id >= rel_info_.size() || model_pts.size() < 3) return;
    const auto& info = rel_info_[rel_id];
    const auto& params = prob_.rels[rel_id].canonical_params;
    const uint32_t d = static_cast<uint32_t>(info.numeric_param_indices.size());
    if (d < 2 || d > 16) return;

    ConvexClosureResult cc = ConvexClosure::compute(model_pts);
    if (!cc.valid) return;

    std::unordered_set<std::string> seen;
    for (const auto& g : out) seen.insert(cube_lits_key(g.cube_lits));

    uint32_t emitted = 0;
    for (const auto& eq : cc.affine_eqs) {
        if (emitted >= 4) break;
        // Count non-zero variables & ensure all share compatible sort (Int or Real).
        uint32_t nz = 0;
        bool all_int = true;
        SMTAffineTerm lhs;
        for (uint32_t j = 0; j < d; ++j) {
            if (eq.coeffs[j].is_zero()) continue;
            ++nz;
            uint32_t pidx = info.numeric_param_indices[j];
            if (!info.numeric_param_is_int[j]) all_int = false;
            lhs.add(eq.coeffs[j], params[pidx]);
        }
        if (nz < 2 || nz > 4) continue;
        // Skip huge-coefficient affine relations.
        const Rational max_coeff = Rational::value_of(16);
        bool coeff_ok = true;
        for (const auto& se : lhs.summands()) {
            if (se.value.abs() > max_coeff) {
                coeff_ok = false;
                break;
            }
        }
        if (!coeff_ok) continue;

        // Emit equality cube `lhs = rhs` (conjectures `lhs != rhs`) and strict-side half-spaces
        // `lhs <= rhs - 1` / `lhs >= rhs + 1` (Int) or `lhs < rhs` / `lhs > rhs` (Real).
        NormAtom eq_atom;
        SMTAffineTerm eq_aff = lhs;
        eq_aff.set_constant(eq.rhs.negate());
        if (normalize_linear_atom(eq_aff, GuideAtomKind::LinEq, all_int, false, eq_atom)) {
            if (Term* eq_t = norm_atom_to_term(th_, eq_atom)) {
                std::vector<Term*> c_eq{eq_t};
                if (seen.insert(cube_lits_key(c_eq)).second) {
                    out.push_back(GuidanceCandidate{std::move(c_eq), false, 2, "conjecture-model-eq"});
                    ++emitted;
                }
            }
        }

        // Also check half-space conjectures `lhs < rhs` and `lhs > rhs` if bad_cube_lits is given.
        if (!bad_cube_lits.empty()) {
            NormAtom lt_atom, gt_atom;
            SMTAffineTerm lt_aff = lhs;
            lt_aff.set_constant(eq.rhs.negate());
            SMTAffineTerm gt_aff = lhs;
            gt_aff.negate();
            gt_aff.set_constant(eq.rhs);
            GuideAtomKind lk = all_int ? GuideAtomKind::LinLeq : GuideAtomKind::LinLt;
            if (normalize_linear_atom(std::move(lt_aff), lk, all_int, /*strict_int_lt=*/true, lt_atom)) {
                if (Term* t = norm_atom_to_term(th_, lt_atom)) {
                    std::vector<Term*> c_lt{t};
                    if (seen.insert(cube_lits_key(c_lt)).second) {
                        out.push_back(GuidanceCandidate{std::move(c_lt), false, 3, "conjecture-model-lt"});
                    }
                }
            }
            if (normalize_linear_atom(std::move(gt_aff), lk, all_int, /*strict_int_lt=*/true, gt_atom)) {
                if (Term* t = norm_atom_to_term(th_, gt_atom)) {
                    std::vector<Term*> c_gt{t};
                    if (seen.insert(cube_lits_key(c_gt)).second) {
                        out.push_back(GuidanceCandidate{std::move(c_gt), false, 3, "conjecture-model-gt"});
                    }
                }
            }
        }
    }

    // Exact 2D-6D polyhedral ambient facets (filtered by net model drift ray) capture coupled
    // multi-variable half-space invariants such as `a + b <= c + d` or `D + 2*A >= 3*C + 1`!
    if (cc.affine_dim >= 2 && cc.affine_dim <= 6 && !cc.ambient_ineqs.empty()) {
        std::vector<Rational> dir_net(d, Rational::zero());
        for (uint32_t j = 0; j < d; ++j) {
            dir_net[j] = model_pts.back()[j].sub(model_pts.front()[j]);
        }
        std::vector<LinearConstraint> ray_facets =
            all_zero_vec(dir_net) ? cc.ambient_ineqs : filter_ray_cone(cc.ambient_ineqs, dir_net);
        const Rational max_fc = Rational::value_of(8);
        const Rational max_rhs = Rational::value_of(10000);
        std::vector<Term*> poly_terms;
        for (const auto& fc : ray_facets) {
            if (poly_terms.size() >= 4) break;
            if (fc.rhs.abs() > max_rhs) continue;
            uint32_t nz = 0;
            bool all_int = true;
            bool coeff_ok = true;
            SMTAffineTerm lhs;
            for (uint32_t j = 0; j < d; ++j) {
                if (fc.coeffs[j].is_zero()) continue;
                if (fc.coeffs[j].abs() > max_fc) { coeff_ok = false; break; }
                ++nz;
                if (!info.numeric_param_is_int[j]) all_int = false;
                lhs.add(fc.coeffs[j], params[info.numeric_param_indices[j]]);
            }
            if (!coeff_ok || nz < 2 || nz > 5) continue;
            SMTAffineTerm aff = lhs;
            aff.set_constant(fc.rhs.negate());
            NormAtom na;
            if (!normalize_linear_atom(std::move(aff), GuideAtomKind::LinLeq, all_int, false, na)) {
                continue;
            }
            if (Term* t = norm_atom_to_term(th_, na)) {
                poly_terms.push_back(t);
                std::vector<Term*> c_one{t};
                if (seen.insert(cube_lits_key(c_one)).second) {
                    out.push_back(GuidanceCandidate{std::move(c_one), true, 2, "conjecture-model-poly"});
                }
            }
        }
        if (poly_terms.size() >= 2 && poly_terms.size() <= 3) {
            if (seen.insert(cube_lits_key(poly_terms)).second) {
                out.push_back(GuidanceCandidate{std::move(poly_terms), true, 2, "conjecture-model-poly-cone"});
            }
        }
    }
}

std::vector<GuidanceCandidate> ChcGlobalGuide::synthesize_conjecture_candidates(
    const LemmaCluster& cluster,
    std::span<Term* const> orig_pob_lits,
    std::span<Term* const> model_vals) const {
    std::vector<GuidanceCandidate> out;
    std::unordered_set<std::string> seen;

    auto push_cand = [&](std::vector<Term*> lits, bool may_pob, uint8_t prio, const char* tag) {
        if (lits.empty() || lits.size() > MAX_SUBSUME_LITS) return;
        std::string k = cube_lits_key(lits);
        if (seen.insert(k).second) {
            out.push_back(GuidanceCandidate{std::move(lits), may_pob, prio, tag});
        }
    };

    // Collect variables occurring in drifting linear atoms of the cluster.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> drifting_terms;
    if (cluster.obs.size() >= 2) {
        const auto& v0 = cluster.obs.front().rhs_vec;
        const auto& v1 = cluster.obs.back().rhs_vec;
        for (size_t li = 0; li < cluster.linear_indices.size() && li < v0.size() && li < v1.size(); ++li) {
            if (v0[li] == v1[li]) continue;
            const NormAtom& na = cluster.template_atoms[cluster.linear_indices[li]];
            for (const auto& se : na.lhs.summands()) {
                drifting_terms.insert(se.key);
            }
        }
    }

    // 1. Originating POB drift-drop & shared-constant relational weakening!
    //    Scan both the latest originating POB AND the earliest POB in the cluster (which often
    //    retains the clean query relational bounds before concrete-point projections!).
    std::vector<std::span<Term* const>> pob_sources;
    if (!orig_pob_lits.empty() && orig_pob_lits.size() <= 12) {
        pob_sources.push_back(orig_pob_lits);
    }
    if (!cluster.obs.empty() && !cluster.obs.front().orig_pob_lits.empty() &&
        cluster.obs.front().orig_pob_lits.size() <= 12) {
        pob_sources.push_back(cluster.obs.front().orig_pob_lits);
    }

    for (std::span<Term* const> src_pob : pob_sources) {
        std::vector<NormAtom> pob_atoms;
        if (!decompose_cube_atoms(src_pob, pob_atoms) || pob_atoms.empty()) continue;

        // 1a. Drop single-variable bounds on drifting variables (keeps multi-var relational lits!).
        std::vector<Term*> non_drift_lits;
        std::vector<Term*> relational_lits;
        for (const NormAtom& pa : pob_atoms) {
            if (pa.is_linear() && pa.lhs.num_summands() == 1) {
                Term* var_t = pa.lhs.summands().begin()->key;
                if (drifting_terms.count(var_t)) continue;
            }
            if (pa.orig_lit) {
                non_drift_lits.push_back(pa.orig_lit);
                if (pa.is_linear() && pa.lhs.num_summands() >= 2) {
                    relational_lits.push_back(pa.orig_lit);
                }
            }
        }
        if (!non_drift_lits.empty() && non_drift_lits.size() < pob_atoms.size()) {
            // Prioritize multi-variable relational drops above single-variable constant drops.
            uint8_t drop_prio = relational_lits.empty() ? 2 : 1;
            push_cand(non_drift_lits, /*may_pob=*/true, drop_prio, "conjecture-drop-drift");
        }
        // Try up to 3 simplest multi-variable relational literals standalone (avoids crowding out subsume!).
        // If a relational literal is a disequality `lhs != rhs` (e.g. `a != b`), split it into its
        // two convex half-spaces `lhs < rhs` and `lhs > rhs`!
        std::stable_sort(relational_lits.begin(), relational_lits.end(),
                         [](const Term* a, const Term* b) { return dag_size(a) < dag_size(b); });
        uint32_t rel_emitted = 0;
        for (Term* rl : relational_lits) {
            if (rel_emitted >= 3) break;
            std::vector<NormAtom> rna;
            Term* one_r[1] = {rl};
            if (decompose_cube_atoms(one_r, rna) && rna.size() == 1 &&
                rna[0].kind == GuideAtomKind::LinNeq) {
                NormAtom lt_a, gt_a;
                SMTAffineTerm aff_lt = rna[0].lhs;
                aff_lt.set_constant(rna[0].rhs.negate());
                SMTAffineTerm aff_gt = rna[0].lhs;
                aff_gt.negate();
                aff_gt.set_constant(rna[0].rhs);
                GuideAtomKind hk = rna[0].is_int ? GuideAtomKind::LinLeq : GuideAtomKind::LinLt;
                if (normalize_linear_atom(std::move(aff_lt), hk, rna[0].is_int, true, lt_a)) {
                    if (Term* t = norm_atom_to_term(th_, lt_a)) {
                        push_cand(std::vector<Term*>{t}, /*may_pob=*/true, /*prio=*/0, "conjecture-rel-neq-split");
                    }
                }
                if (normalize_linear_atom(std::move(aff_gt), hk, rna[0].is_int, true, gt_a)) {
                    if (Term* t = norm_atom_to_term(th_, gt_a)) {
                        push_cand(std::vector<Term*>{t}, /*may_pob=*/true, /*prio=*/0, "conjecture-rel-neq-split");
                    }
                }
                ++rel_emitted;
                continue;
            }
            push_cand(std::vector<Term*>{rl}, /*may_pob=*/true, /*prio=*/1, "conjecture-rel-lit");
            ++rel_emitted;
        }

        // 1b. Constant-cancellation across single-variable large-constant bounds in the POB!
        //     E.g. `A = 10000 /\ B <= 9999` -> `B - A <= -1` (B < A);
        //          `A = 2702470 /\ B <= 1351234` -> `2*B - A <= -2` and tightened `2*B - A <= -1`!
        struct VarBound {
            Term* var = nullptr;
            bool is_int = true;
            int dir = 0; // +1 for `var <= c`, -1 for `var >= c`, 0 for `var = c`, 2 for `var != c`
            bool strict = false;
            Rational val = Rational::zero();
        };
        std::vector<VarBound> vbs;
        std::vector<Term*> small_guards;
        for (const NormAtom& pa : pob_atoms) {
            if (pa.is_linear() && pa.lhs.num_summands() == 1) {
                const auto& se = *pa.lhs.summands().begin();
                if (se.value.is_one() || se.value.is_mone()) {
                    Rational val = se.value.is_one() ? pa.rhs : pa.rhs.negate();
                    int dir = (pa.kind == GuideAtomKind::LinEq)
                                  ? 0
                                  : (pa.kind == GuideAtomKind::LinNeq
                                         ? 2
                                         : (se.value.is_one() ? +1 : -1));
                    if (val.abs() >= Rational::value_of(10)) {
                        vbs.push_back(VarBound{se.key, pa.is_int, dir, pa.kind == GuideAtomKind::LinLt, val});
                    } else if (pa.orig_lit) {
                        small_guards.push_back(pa.orig_lit);
                    }
                }
            } else if (pa.orig_lit && (!pa.is_linear() || pa.lhs.num_summands() >= 2)) {
                small_guards.push_back(pa.orig_lit);
            }
        }

        constexpr int64_t RATIOS[7][2] = {{1, 1}, {1, 2}, {2, 1}, {1, 3}, {3, 1}, {2, 3}, {3, 2}};
        uint32_t synth_cnt = 0;
        for (size_t i = 0; i < vbs.size() && synth_cnt < 12; ++i) {
            for (size_t j = i + 1; j < vbs.size() && synth_cnt < 12; ++j) {
                const VarBound& a = vbs[i];
                const VarBound& b = vbs[j];
                if (a.var == b.var || a.is_int != b.is_int) continue;
                for (const auto& pq : RATIOS) {
                    Rational p = Rational::value_of(pq[0]);
                    Rational q = Rational::value_of(pq[1]);
                    for (int bsign : {-1, 1}) {
                        Rational comb_val = p.mul(a.val).add(Rational::value_of(bsign).mul(q).mul(b.val));
                        if (comb_val.abs() > Rational::value_of(4)) continue;

                        bool can_le = false;
                        bool can_ge = false;
                        if (a.dir == 2 || b.dir == 2) {
                            // Disequality `x != c` with `y = c`: test BOTH strict half-spaces!
                            can_le = true;
                            can_ge = true;
                        } else {
                            can_le = (a.dir >= 0) && ((bsign > 0 && b.dir >= 0) || (bsign < 0 && b.dir <= 0));
                            can_ge = (a.dir <= 0) && ((bsign > 0 && b.dir <= 0) || (bsign < 0 && b.dir >= 0));
                        }

                        auto emit_rel_rhs = [&](bool upper, const Rational& eff_rhs, bool force_strict) {
                            SMTAffineTerm aff;
                            if (upper) {
                                aff.add(p, a.var);
                                aff.add(Rational::value_of(bsign).mul(q), b.var);
                                aff.set_constant(eff_rhs.negate());
                            } else {
                                aff.add(p.negate(), a.var);
                                aff.add(Rational::value_of(-bsign).mul(q), b.var);
                                aff.set_constant(eff_rhs);
                            }
                            bool is_strict = force_strict || a.strict || b.strict;
                            GuideAtomKind k = (!a.is_int && is_strict) ? GuideAtomKind::LinLt : GuideAtomKind::LinLeq;
                            NormAtom na;
                            if (!normalize_linear_atom(std::move(aff), k, a.is_int, force_strict, na)) return;
                            Term* rt = norm_atom_to_term(th_, na);
                            if (!rt) return;
                            ++synth_cnt;
                            push_cand(std::vector<Term*>{rt}, /*may_pob=*/true, /*prio=*/0,
                                      "conjecture-const-cancel");
                            if (!small_guards.empty() && small_guards.size() <= 3) {
                                std::vector<Term*> guarded = small_guards;
                                guarded.push_back(rt);
                                push_cand(std::move(guarded), /*may_pob=*/true, /*prio=*/0,
                                          "conjecture-const-cancel-guarded");
                            }
                        };
                        if (a.dir == 2 || b.dir == 2) {
                            emit_rel_rhs(true, comb_val, /*force_strict=*/true);
                            emit_rel_rhs(false, comb_val, /*force_strict=*/true);
                        } else {
                            if (can_le) {
                                emit_rel_rhs(true, comb_val, false);
                                // Tightened stronger invariant boundary (e.g., `2*B - A <= -2` -> `2*B - A <= -1`)!
                                if (a.is_int && comb_val < Rational::mone()) {
                                    emit_rel_rhs(true, Rational::mone(), false);
                                }
                            }
                            if (can_ge) {
                                emit_rel_rhs(false, comb_val, false);
                                if (a.is_int && comb_val > Rational::one()) {
                                    emit_rel_rhs(false, Rational::one(), false);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. Model-point affine hull conjectures from cluster's collected model points!
    std::vector<std::vector<Rational>> model_pts;
    model_pts.reserve(cluster.obs.size() + 1);
    for (const auto& ob : cluster.obs) {
        if (!ob.model_point.empty()) model_pts.push_back(ob.model_point);
    }
    if (!model_vals.empty()) {
        auto mp = extract_model_point(cluster.rel_id, model_vals);
        if (!mp.empty()) model_pts.push_back(std::move(mp));
    }
    if (model_pts.size() >= 3) {
        append_model_affine_candidates(cluster.rel_id, model_pts, orig_pob_lits, out);
        // Check single-variable integer parity/step-GCD congruence on collected model points!
        const auto& info = rel_info_[cluster.rel_id];
        const auto& params = prob_.rels[cluster.rel_id].canonical_params;
        Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
        FunctionSymbol* mod_f = th_.get_function(smtlib::MOD, i2);
        uint32_t m_mod_cnt = 0;
        for (size_t j = 0; j < info.numeric_param_indices.size() && m_mod_cnt < 2; ++j) {
            if (!info.numeric_param_is_int[j]) continue;
            BigInt g(0);
            bool all_int_v = true;
            for (size_t i = 0; i < model_pts.size(); ++i) {
                if (!model_pts[i][j].is_integral()) { all_int_v = false; break; }
                if (i > 0) {
                    BigInt d = (model_pts[i][j].numerator() - model_pts[0][j].numerator()).abs();
                    if (!d.is_zero()) g = g.is_zero() ? d : BigInt::gcd(g, d);
                }
            }
            if (!all_int_v || g < BigInt(2) || g > BigInt(16)) continue;
            BigInt rem = BigInt::smt_mod(model_pts[0][j].numerator(), g);
            Term* pv = params[info.numeric_param_indices[j]];
            Term* mod_eq = simplify_chc_term(
                th_, th_.mk_eq(th_.term(mod_f, pv, th_.constant(Rational::value_of(g), th_.int_sort())),
                               th_.constant(Rational::value_of(rem), th_.int_sort())));
            if (mod_eq && mod_eq != th_.true_term() && mod_eq != th_.false_term()) {
                push_cand(std::vector<Term*>{mod_eq}, /*may_pob=*/false, /*prio=*/2, "conjecture-mod-parity");
                ++m_mod_cnt;
            }
        }
    }

    return out;
}

// =========================================================================
// GSpacer `Project` Rule: MBP + Phase-Guard Global POB Generalization
// =========================================================================

std::vector<GuidanceCandidate> ChcGlobalGuide::synthesize_project_pobs(
    uint32_t rel_id,
    std::span<Term* const> cube_lits,
    std::span<Term* const> model_vals,
    const std::string& cluster_key) const {
    std::vector<GuidanceCandidate> out;
    if (rel_id >= rel_info_.size() || cube_lits.empty() || cube_lits.size() > 12) return out;
    const auto& params = prob_.rels[rel_id].canonical_params;
    const auto& info = rel_info_[rel_id];
    if (params.empty()) return out;

    std::unordered_set<std::string> seen;
    seen.insert(cube_lits_key(std::vector<Term*>(cube_lits.begin(), cube_lits.end())));

    auto push_proj = [&](std::vector<Term*> lits, uint8_t prio, const char* tag) {
        if (lits.empty() || lits.size() > 8) return;
        std::unordered_set<TermVariable*> allowed(params.begin(), params.end());
        std::vector<Term*> clean;
        clean.reserve(lits.size());
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> lseen;
        for (Term* t : lits) {
            if (!t) continue;
            t = simplify_chc_term(th_, t);
            if (!t || t == th_.true_term()) continue;
            if (t == th_.false_term() || term_has_leaked_aux_symbol(t)) return;
            for (TermVariable* fv : t->free_vars()) {
                if (!allowed.count(fv)) return;
            }
            if (lseen.insert(t).second) clean.push_back(t);
        }
        if (clean.empty() || clean.size() > 8) return;
        std::string k = cube_lits_key(clean);
        if (seen.insert(k).second) {
            out.push_back(GuidanceCandidate{std::move(clean), /*allow_may_pob=*/true, prio, tag});
        }
    };

    // 1. Cluster ray-cone projection (if a triggering cluster has >= 3 observations).
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> drift_vars;
    if (!cluster_key.empty() && rel_id < clusters_.size()) {
        if (auto it = clusters_[rel_id].find(cluster_key); it != clusters_[rel_id].end()) {
            const LemmaCluster& cl = it->second;
            if (cl.obs.size() >= 2) {
                const auto& v0 = cl.obs.front().rhs_vec;
                const auto& v1 = cl.obs.back().rhs_vec;
                for (size_t li = 0; li < cl.linear_indices.size() && li < v0.size() && li < v1.size(); ++li) {
                    if (v0[li] == v1[li]) continue;
                    const NormAtom& na = cl.template_atoms[cl.linear_indices[li]];
                    for (const auto& se : na.lhs.summands()) {
                        if (se.key && se.key->is_variable()) drift_vars.insert(se.key);
                    }
                }
            }
            if (cl.obs.size() >= 3) {
                std::vector<std::vector<Rational>> pts;
                pts.reserve(cl.obs.size());
                for (const auto& ob : cl.obs) pts.push_back(ob.rhs_vec);
                ConvexClosureResult cc = ConvexClosure::compute(pts);
                if (cc.valid) {
                    for (const auto& cone : cc.param_ray_cones) {
                        std::vector<Term*> plits;
                        if (eliminate_params_subsume(cl, cc, cone, plits)) {
                            push_proj(std::move(plits), /*prio=*/1, "project-ray-cone");
                        }
                    }
                }
            }
        }
    }

    // 2. MBP variable projection over `cube_lits` guided by `model_vals`!
    //    Projecting out drifting/counter variables yields strictly more general Global POBs
    //    that preserve `M |= P_proj` and `C => P_proj` while leaping across loop iterations.
    if (model_vals.size() < params.size()) return out;

    std::unordered_map<TermVariable*, Term*> var_sub;
    var_sub.reserve(params.size() * 2 + 1);
    for (size_t i = 0; i < params.size(); ++i) {
        if (model_vals[i] && model_vals[i]->free_vars().empty() &&
            !term_has_leaked_aux_symbol(model_vals[i])) {
            var_sub[params[i]] = model_vals[i];
        }
    }
    if (var_sub.empty()) return out;

    // Verify all cube literals are satisfied under `model_vals` before running MBP.
    std::vector<Term*> raw_lits(cube_lits.begin(), cube_lits.end());
    for (Term* l : raw_lits) {
        if (eval_lit_at_point(th_, params, model_vals, l) != 1) return out;
    }

    // Build an exact closed evaluator for MBP over `canonical_params -> model_vals`.
    mbp::EvalFn eval_fn = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        Term* st = substitute_term(th_, t, var_sub);
        if (!st) return nullptr;
        if (st->sort()->is_bool_sort()) {
            if (auto bv = eval_closed_bool(st)) return *bv ? th_.true_term() : th_.false_term();
        } else if (st->sort()->is_numeric_sort()) {
            Rational rv;
            if (eval_closed_rational_rec(st, rv, 0)) {
                return th_.constant(rv, st->sort()->real_sort());
            }
        }
        return simplify_chc_term(th_, st);
    };

    // Collect active phase guards satisfied at `model_vals`.
    std::vector<Term*> active_guards;
    for (Term* g : info.phase_guards) {
        if (active_guards.size() >= 4) break;
        int ev = eval_lit_at_point(th_, params, model_vals, g);
        if (ev == 1) active_guards.push_back(g);
        else if (ev == -1) active_guards.push_back(simplify_chc_term(th_, th_.mk_not(g)));
    }

    // Gather prioritized numeric variables to project out:
    //  (a) variables in drifting cluster atoms
    //  (b) variables with large-constant single-variable bounds in `cube_lits`
    //  (c) variables occurring in phase guards
    std::vector<Term*> proj_vars;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_pv;
    auto add_pv = [&](Term* v) {
        if (!v || !v->is_variable()) return;
        Sort* rs = v->sort()->real_sort();
        if (!rs->is_int_sort() && !rs->is_real_sort()) return;
        if (!var_sub.count(v->as_var())) return;
        if (seen_pv.insert(v).second) proj_vars.push_back(v);
    };

    for (Term* dv : drift_vars) add_pv(dv);
    std::vector<NormAtom> natoms;
    if (decompose_cube_atoms(cube_lits, natoms)) {
        for (const NormAtom& na : natoms) {
            if (na.is_linear() && na.lhs.num_summands() == 1 && na.rhs.abs() >= Rational::value_of(8)) {
                add_pv(na.lhs.summands().begin()->key);
            }
        }
    }
    for (Term* g : info.phase_guards) {
        for (TermVariable* fv : g->free_vars()) add_pv(fv);
    }

    // Collect variables occurring in `cube_lits` so we only project variables actually present.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> cube_vars;
    for (Term* l : raw_lits) {
        for (TermVariable* fv : l->free_vars()) cube_vars.insert(fv);
    }
    proj_vars.erase(std::remove_if(proj_vars.begin(), proj_vars.end(),
                                   [&](Term* v) { return !cube_vars.count(v); }),
                    proj_vars.end());
    if (proj_vars.empty() || cube_vars.size() < 2) return out;
    if (proj_vars.size() > 4) proj_vars.resize(4);

    auto run_mbp_subset = [&](const std::vector<Term*>& elim) {
        if (elim.empty()) return;
        bool is_int = elim[0]->sort()->real_sort()->is_int_sort();
        for (Term* v : elim) {
            if (v->sort()->real_sort()->is_int_sort() != is_int) return;
        }
        std::vector<Term*> projected;
        bool ok = is_int ? mbp::project_lia_cube(th_, eval_fn, raw_lits, elim, projected)
                         : mbp::project_lra_cube(th_, eval_fn, raw_lits, elim, projected);
        if (!ok || projected.empty()) return;
        push_proj(projected, /*prio=*/1, "project-mbp");

        // Pair MBP projection with an active phase guard mentioning the eliminated counter
        // (scopes the global POB cleanly to the current loop phase!).
        for (Term* ag : active_guards) {
            bool touches_elim = false;
            auto ag_fvs = ag->free_vars();
            for (Term* ev : elim) {
                if (ev->is_variable() &&
                    std::find(ag_fvs.begin(), ag_fvs.end(), ev->as_var()) != ag_fvs.end()) {
                    touches_elim = true;
                    break;
                }
            }
            if (!touches_elim) continue;
            std::vector<Term*> scoped = projected;
            scoped.push_back(ag);
            push_proj(std::move(scoped), /*prio=*/1, "project-phase-mbp");
            break;
        }
    };

    // Single-variable projections (strongest & cleanest).
    for (Term* v : proj_vars) {
        run_mbp_subset({v});
    }
    // Pair projection when >= 3 variables are present in the cube (leaps coupled 2-counter phases).
    if (cube_vars.size() >= 3 && proj_vars.size() >= 2) {
        run_mbp_subset({proj_vars[0], proj_vars[1]});
    }

    return out;
}

std::vector<GuidanceCandidate> ChcGlobalGuide::synthesize_support_candidates(
    const SupportCluster& scluster) const {
    std::vector<GuidanceCandidate> out;
    if (scluster.obs.size() < 3 || scluster.support_terms.empty()) return out;

    std::vector<std::vector<Rational>> pts;
    pts.reserve(scluster.obs.size());
    for (const auto& ob : scluster.obs) pts.push_back(ob.coeff_rhs_vec);

    ConvexClosureResult cc = ConvexClosure::compute(pts);
    if (!cc.valid) return out;

    const size_t nvars = scluster.support_terms.size();
    std::unordered_set<std::string> seen;

    // Asymptotic ray direction in (coeffs..., rhs):
    // If a(t) = a_0 + t * d_a and c(t) = c_0 + t * d_c as t -> +inf,
    // dividing `a(t) . x <= c(t)` by t yields the asymptotic linear bound `d_a . x <= d_c`!
    std::vector<std::vector<Rational>> dirs;
    // Direction 1: net step p_last - p_first
    {
        std::vector<Rational> d(nvars + 1, Rational::zero());
        for (size_t j = 0; j <= nvars; ++j) d[j] = pts.back()[j].sub(pts.front()[j]);
        dirs.push_back(std::move(d));
    }
    // Direction 2: latest step p_last - p_{last-1}
    {
        std::vector<Rational> d(nvars + 1, Rational::zero());
        const auto& prev = pts[pts.size() - 2];
        for (size_t j = 0; j <= nvars; ++j) d[j] = pts.back()[j].sub(prev[j]);
        if (d != dirs[0]) dirs.push_back(std::move(d));
    }

    for (const auto& d : dirs) {
        SMTAffineTerm aff;
        bool any_var = false;
        for (size_t j = 0; j < nvars; ++j) {
            if (!d[j].is_zero()) {
                aff.add(d[j], scluster.support_terms[j]);
                any_var = true;
            }
        }
        if (!any_var) continue;
        aff.set_constant(d[nvars].negate());
        NormAtom na;
        if (!normalize_linear_atom(std::move(aff), scluster.kind, scluster.is_int, false, na)) {
            continue;
        }
        Term* t = norm_atom_to_term(th_, na);
        if (!t || t == th_.true_term() || t == th_.false_term()) continue;

        std::vector<Term*> c_alone{t};
        if (seen.insert(cube_lits_key(c_alone)).second) {
            out.push_back(GuidanceCandidate{std::move(c_alone), true, 1, "support-ray-alone"});
        }
        if (!scluster.guard_lits.empty() && scluster.guard_lits.size() <= 4) {
            std::vector<Term*> c_guard = scluster.guard_lits;
            c_guard.push_back(t);
            if (seen.insert(cube_lits_key(c_guard)).second) {
                out.push_back(GuidanceCandidate{std::move(c_guard), true, 1, "support-ray-guarded"});
            }
        }
    }

    // Also try model-point affine hull if enough model points were collected!
    std::vector<std::vector<Rational>> mpts;
    for (const auto& ob : scluster.obs) {
        if (!ob.model_point.empty()) mpts.push_back(ob.model_point);
    }
    if (mpts.size() >= 3) {
        append_model_affine_candidates(scluster.rel_id, mpts, {}, out);
    }

    return out;
}

// =========================================================================
// Observation Entry Points (Lemmas, POBs, Support Clusters)
// =========================================================================

void ChcGlobalGuide::observe_support_cluster(uint32_t rel_id,
                                             uint32_t level,
                                             const std::vector<NormAtom>& atoms,
                                             const std::vector<Rational>& model_point,
                                             std::vector<GuidanceCandidate>& out_candidates) {
    // Track single-linear-atom (+ optional opaque guards) cubes whose coefficients vary.
    size_t lin_count = 0;
    size_t lin_idx = 0;
    std::vector<Term*> guards;
    for (size_t i = 0; i < atoms.size(); ++i) {
        if (atoms[i].is_linear()) {
            ++lin_count;
            lin_idx = i;
        } else if (atoms[i].orig_lit) {
            guards.push_back(atoms[i].orig_lit);
        }
    }
    if (lin_count != 1 || guards.size() > 4) return;
    const NormAtom& la = atoms[lin_idx];
    if (la.kind == GuideAtomKind::LinNeq || la.lhs.num_summands() < 2 || la.lhs.num_summands() > 6) {
        return;
    }

    std::string skey = la.support_key;
    for (Term* g : guards) {
        skey += "|G:";
        skey += std::to_string(g->id());
    }

    auto& smap = support_clusters_[rel_id];
    if (!smap.count(skey) && smap.size() >= cfg_.max_support_clusters_per_rel) return;

    SupportCluster& sc = smap[skey];
    if (sc.support_terms.empty()) {
        sc.rel_id = rel_id;
        sc.kind = la.kind;
        sc.is_int = la.is_int;
        sc.guard_lits = guards;
        sc.gas = 4;
        std::vector<Term*> sterms;
        sterms.reserve(la.lhs.num_summands());
        for (const auto& se : la.lhs.summands()) sterms.push_back(se.key);
        std::sort(sterms.begin(), sterms.end(),
                  [](const Term* a, const Term* b) { return a->id() < b->id(); });
        sc.support_terms = std::move(sterms);
    }

    std::vector<Rational> vec;
    vec.reserve(sc.support_terms.size() + 1);
    for (Term* st : sc.support_terms) {
        const Rational* cp = la.lhs.summands().find_ptr(st);
        vec.push_back(cp ? *cp : Rational::zero());
    }
    vec.push_back(la.rhs);

    for (const auto& ob : sc.obs) {
        if (ob.coeff_rhs_vec == vec) return;
    }
    // Only interesting if coefficients actually vary from earlier observations!
    bool coeff_varies = false;
    if (!sc.obs.empty()) {
        for (size_t j = 0; j < sc.support_terms.size(); ++j) {
            if (sc.obs.back().coeff_rhs_vec[j] != vec[j]) {
                coeff_varies = true;
                break;
            }
        }
    }
    sc.obs.push_back(SupportObservation{level, std::move(vec), model_point});
    if (sc.obs.size() > cfg_.max_obs_per_cluster) sc.obs.pop_front();

    if (coeff_varies && sc.gas > 0 && sc.obs.size() >= cfg_.cluster_threshold &&
        sc.obs.size() != sc.last_triggered_size) {
        --sc.gas;
        sc.last_triggered_size = static_cast<uint32_t>(sc.obs.size());
        auto cands = synthesize_support_candidates(sc);
        for (auto& c : cands) out_candidates.push_back(std::move(c));
    }
}

void ChcGlobalGuide::observe_cluster_impl(uint32_t rel_id,
                                          ClusterSource source,
                                          uint32_t level,
                                          std::span<Term* const> cube_lits,
                                          std::span<Term* const> orig_pob_lits,
                                          std::span<Term* const> model_vals,
                                          std::vector<GuidanceCandidate>& out_candidates,
                                          std::string* out_triggered_cluster_key) {
    if (rel_id >= clusters_.size() || cube_lits.empty() || cube_lits.size() > cfg_.max_cube_lits) {
        return;
    }

    std::vector<NormAtom> atoms;
    if (!decompose_cube_atoms(cube_lits, atoms) || atoms.empty() || atoms.size() > cfg_.max_cube_lits) {
        return;
    }

    std::vector<size_t> lin_indices;
    std::vector<Rational> rhs_vec;
    std::string sig = (source == ClusterSource::Lemma) ? "L|" : "P|";
    for (size_t i = 0; i < atoms.size(); ++i) {
        sig += atoms[i].lhs_key;
        sig += "|";
        if (atoms[i].is_linear()) {
            lin_indices.push_back(i);
            rhs_vec.push_back(atoms[i].rhs);
        }
    }
    if (lin_indices.empty()) return;

    std::vector<Rational> mpt = extract_model_point(rel_id, model_vals);
    if (!mpt.empty()) {
        auto& rmp = rel_info_[rel_id].recent_model_points;
        bool dup = false;
        for (const auto& p : rmp) {
            if (p == mpt) { dup = true; break; }
        }
        if (!dup) {
            rmp.push_back(mpt);
            if (rmp.size() > 16) rmp.pop_front();
        }
    }

    // Also feed coefficient-varying support cluster for single-linear-atom cubes!
    observe_support_cluster(rel_id, level, atoms, mpt, out_candidates);

    auto& cmap = clusters_[rel_id];
    if (!cmap.count(sig) && cmap.size() >= cfg_.max_clusters_per_rel) return;

    LemmaCluster& cluster = cmap[sig];
    if (cluster.template_atoms.empty()) {
        cluster.rel_id = rel_id;
        cluster.source = source;
        cluster.pattern_sig = sig;
        cluster.template_atoms = std::move(atoms);
        cluster.linear_indices = std::move(lin_indices);
        cluster.gas = cfg_.cluster_gas;
    }

    for (const auto& ob : cluster.obs) {
        if (ob.rhs_vec == rhs_vec) return; // Identical constant tuple already recorded
    }

    ClusterObservation ob;
    ob.level = level;
    ob.rhs_vec = std::move(rhs_vec);
    ob.model_point = std::move(mpt);
    if (!orig_pob_lits.empty() && orig_pob_lits.size() <= 12) {
        ob.orig_pob_lits.assign(orig_pob_lits.begin(), orig_pob_lits.end());
    }
    cluster.obs.push_back(std::move(ob));
    if (cluster.obs.size() > cfg_.max_obs_per_cluster) {
        cluster.obs.pop_front();
    }

    if (cluster.gas == 0 || cluster.obs.size() < cfg_.cluster_threshold) return;
    if (cluster.obs.size() == cluster.last_triggered_size &&
        cluster.obs.size() < cfg_.max_obs_per_cluster) {
        return;
    }

    --cluster.gas;
    cluster.last_triggered_size = static_cast<uint32_t>(cluster.obs.size());
    if (out_triggered_cluster_key) *out_triggered_cluster_key = sig;

    auto sub_cands = synthesize_subsume_candidates(cluster);
    std::span<Term* const> eff_pob =
        !orig_pob_lits.empty() ? orig_pob_lits
                               : std::span<Term* const>(cluster.obs.back().orig_pob_lits);
    auto conj_cands = synthesize_conjecture_candidates(cluster, eff_pob, model_vals);
    auto proj_cands = synthesize_project_pobs(rel_id, eff_pob.empty() ? cube_lits : eff_pob,
                                              model_vals, sig);

    std::unordered_set<std::string> seen;
    for (const auto& c : out_candidates) seen.insert(cube_lits_key(c.cube_lits));
    for (auto& c : sub_cands) {
        if (seen.insert(cube_lits_key(c.cube_lits)).second) {
            out_candidates.push_back(std::move(c));
        }
    }
    for (auto& c : conj_cands) {
        if (seen.insert(cube_lits_key(c.cube_lits)).second) {
            out_candidates.push_back(std::move(c));
        }
    }
    for (auto& c : proj_cands) {
        if (seen.insert(cube_lits_key(c.cube_lits)).second) {
            out_candidates.push_back(std::move(c));
        }
    }

    // Sort by priority (lower first).
    std::stable_sort(out_candidates.begin(), out_candidates.end(),
                     [](const GuidanceCandidate& a, const GuidanceCandidate& b) {
                         return a.priority < b.priority;
                     });
}

void ChcGlobalGuide::observe_lemma(uint32_t rel_id,
                                   uint32_t level,
                                   std::span<Term* const> lemma_cube_lits,
                                   std::span<Term* const> orig_pob_lits,
                                   std::span<Term* const> model_vals,
                                   std::vector<GuidanceCandidate>& out_candidates,
                                   std::string* out_triggered_cluster_key) {
    observe_cluster_impl(rel_id, ClusterSource::Lemma, level, lemma_cube_lits,
                         orig_pob_lits, model_vals, out_candidates, out_triggered_cluster_key);
}

void ChcGlobalGuide::observe_pob(uint32_t rel_id,
                                 uint32_t level,
                                 std::span<Term* const> pob_cube_lits,
                                 std::span<Term* const> model_vals,
                                 std::vector<GuidanceCandidate>& out_candidates,
                                 std::string* out_triggered_cluster_key) {
    observe_cluster_impl(rel_id, ClusterSource::Pob, level, pob_cube_lits,
                         pob_cube_lits, model_vals, out_candidates, out_triggered_cluster_key);
}

// =========================================================================
// Counterexample-Guided Init Separation (Refinement for Base-Fact Refutations)
// =========================================================================

std::vector<Term*> ChcGlobalGuide::refine_against_init(uint32_t rel_id,
                                                       std::span<Term* const> cand_lits,
                                                       std::span<Term* const> init_vals,
                                                       std::span<Term* const> bad_model_vals,
                                                       std::span<Term* const> bad_cube_lits) const {
    std::vector<Term*> seps;
    if (rel_id >= rel_info_.size() || init_vals.empty()) return seps;
    const auto& params = prob_.rels[rel_id].canonical_params;
    if (params.empty() || init_vals.size() < params.size()) return seps;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> existing(cand_lits.begin(), cand_lits.end());
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    auto add_sep = [&](Term* s) {
        if (!s || s == th_.true_term() || s == th_.false_term()) return;
        s = simplify_chc_term(th_, s);
        if (!s || existing.count(s) || !seen.insert(s).second) return;
        seps.push_back(s);
    };

    // 0. Boundary-tightening for multi-variable linear inequalities/disequalities in `cand_lits`:
    //    If `cand_lits` has `lhs <= rhs` and `init_vals` sits on or inside `lhs(init) <= rhs`
    //    (e.g. `p_0 - p_1 <= -200` with `init=(0, 200)`), emit `lhs <= lhs(init) - 1` (Int) or
    //    `lhs < lhs(init)` (Real), which immediately yields globally self-inductive bounds!
    {
        std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> init_rat, bad_rat;
        for (size_t i = 0; i < params.size(); ++i) {
            Rational r;
            if (init_vals[i] && extract_rational_const(init_vals[i], r) && !rational_too_large(r)) {
                init_rat[params[i]] = r;
            }
            if (i < bad_model_vals.size() && bad_model_vals[i] &&
                extract_rational_const(bad_model_vals[i], r) && !rational_too_large(r)) {
                bad_rat[params[i]] = r;
            }
        }
        auto eval_aff_map = [](const SMTAffineTerm& aff,
                               const std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq>& mp,
                               Rational& out) -> bool {
            out = aff.constant();
            for (const auto& se : aff.summands()) {
                auto it = mp.find(se.key);
                if (it == mp.end()) return false;
                out = out.add(se.value.mul(it->second));
                if (rational_too_large(out)) return false;
            }
            return true;
        };
        std::vector<NormAtom> cnas;
        if (decompose_cube_atoms(cand_lits, cnas)) {
            for (const NormAtom& na : cnas) {
                if (seps.size() >= 3) break;
                if (!na.is_linear() || na.lhs.num_summands() < 2) continue;
                Rational vi;
                if (!eval_aff_map(na.lhs, init_rat, vi)) continue;
                Rational vb;
                bool has_vb = eval_aff_map(na.lhs, bad_rat, vb);
                if (na.kind == GuideAtomKind::LinLeq || na.kind == GuideAtomKind::LinLt) {
                    if (vi <= na.rhs && (!has_vb || vb < vi || vi == na.rhs)) {
                        NormAtom tight = na;
                        if (na.is_int) {
                            tight.kind = GuideAtomKind::LinLeq;
                            tight.rhs = floor_rational_exact(vi).sub(Rational::one());
                        } else {
                            tight.kind = GuideAtomKind::LinLt;
                            tight.rhs = vi;
                        }
                        if (!rational_too_large(tight.rhs)) {
                            if (Term* t = norm_atom_to_term(th_, tight)) add_sep(t);
                        }
                    }
                } else if (na.kind == GuideAtomKind::LinNeq && has_vb && vb != vi) {
                    NormAtom side;
                    SMTAffineTerm aff = na.lhs;
                    if (vb < vi) {
                        aff.set_constant(vi.negate());
                    } else {
                        aff.negate();
                        aff.set_constant(vi);
                    }
                    GuideAtomKind lk = na.is_int ? GuideAtomKind::LinLeq : GuideAtomKind::LinLt;
                    if (normalize_linear_atom(std::move(aff), lk, na.is_int, true, side)) {
                        if (Term* t = norm_atom_to_term(th_, side)) add_sep(t);
                    }
                }
            }
        }
    }

    // 1. Prefer extracted transition phase guards that are FALSE at `init_vals` and TRUE at `bad_model_vals`!
    for (Term* g : rel_info_[rel_id].phase_guards) {
        if (seps.size() >= 4) break;
        int ev_init = eval_lit_at_point(th_, params, init_vals, g);
        if (ev_init == -1) {
            int ev_bad = bad_model_vals.empty() ? 1 : eval_lit_at_point(th_, params, bad_model_vals, g);
            if (ev_bad >= 0) add_sep(g);
        } else if (ev_init == 1) {
            Term* ng = simplify_chc_term(th_, th_.mk_not(g));
            int ev_bad = bad_model_vals.empty() ? 1 : eval_lit_at_point(th_, params, bad_model_vals, ng);
            if (ev_bad >= 0) add_sep(ng);
        }
    }

    // 2. Single-variable bound separators from `init_vals` toward `bad_model_vals` (or `bad_cube_lits`)!
    //    E.g., in s_split_01: init=(0, 5000), bad=(10000, 10001) -> `y >= 5001` (for y) and `x >= 1` (for x).
    //    Prefer variables whose Init value is non-zero (often a phase threshold like 5000 or 400!) first.
    struct CandSep {
        Term* lit = nullptr;
        int score = 0; // Higher = better
    };
    std::vector<CandSep> var_seps;
    for (size_t i = 0; i < params.size(); ++i) {
        Term* iv = init_vals[i];
        Term* bv = (i < bad_model_vals.size()) ? bad_model_vals[i] : nullptr;
        if (!iv || !bv || iv == bv || term_has_leaked_aux_symbol(iv) || term_has_leaked_aux_symbol(bv)) {
            continue;
        }
        Sort* rs = params[i]->sort()->real_sort();
        if (rs->is_int_sort()) {
            Rational ir, br;
            if (extract_rational_const(iv, ir) && extract_rational_const(bv, br) && ir != br &&
                !rational_too_large(ir) && !rational_too_large(br)) {
                Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
                Term* s = nullptr;
                if (br > ir) {
                    s = th_.term(th_.get_function(smtlib::GEQ, i2), params[i],
                                 th_.constant(ir.add(Rational::one()), th_.int_sort()));
                } else {
                    s = th_.term(th_.get_function(smtlib::LEQ, i2), params[i],
                                 th_.constant(ir.sub(Rational::one()), th_.int_sort()));
                }
                int sc = ir.is_zero() ? 1 : 3; // Non-zero init constant (like 5000, 400) is often the phase threshold!
                var_seps.push_back(CandSep{s, sc});
            }
        } else if (rs->is_real_sort()) {
            Rational ir, br;
            if (extract_rational_const(iv, ir) && extract_rational_const(bv, br) && ir != br &&
                !rational_too_large(ir) && !rational_too_large(br)) {
                Sort* r2[2] = {th_.real_sort(), th_.real_sort()};
                Term* s = (br > ir) ? th_.term(th_.get_function(smtlib::GT, r2), params[i], th_.constant(ir, th_.real_sort()))
                                    : th_.term(th_.get_function(smtlib::LT, r2), params[i], th_.constant(ir, th_.real_sort()));
                int sc = ir.is_zero() ? 1 : 3;
                var_seps.push_back(CandSep{s, sc});
            }
        } else if (rs->is_bool_sort()) {
            Term* s = (bv == th_.true_term()) ? static_cast<Term*>(params[i]) : th_.mk_not(params[i]);
            var_seps.push_back(CandSep{s, 2});
        }
    }
    std::stable_sort(var_seps.begin(), var_seps.end(),
                     [](const CandSep& a, const CandSep& b) { return a.score > b.score; });
    for (const auto& vs : var_seps) {
        if (seps.size() >= 6) break;
        add_sep(vs.lit);
    }

    // 3. Fallback: any literal from `bad_cube_lits` that evaluates to FALSE on `init_vals`.
    for (Term* bl : bad_cube_lits) {
        if (seps.size() >= 8) break;
        if (eval_lit_at_point(th_, params, init_vals, bl) == -1) {
            add_sep(bl);
        }
    }

    return seps;
}

} // namespace helix::chc
