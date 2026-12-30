#include "chc/analysis/chc_karr.hpp"

#include "chc/analysis/chc_pred_store.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cmath>
#include <deque>
#include <map>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

bool rational_too_large(const Rational& r) noexcept {
    if (!r.is_rational()) return true;
    if (r.is_small()) return false;
    return r.numerator().bit_length() > 256 || r.denominator().bit_length() > 256;
}

struct AffineSubspace {
    bool is_bottom = true;
    uint32_t dim = 0;
    // Canonical RREF rows, each of length (dim + 1): [a_0, ..., a_{dim-1}, b]
    // representing sum_j a_j * x_j = b, with strictly increasing pivot_cols.
    std::vector<uint32_t> pivot_cols;
    std::vector<std::vector<Rational>> rows;

    static AffineSubspace bottom(uint32_t d) {
        AffineSubspace s;
        s.is_bottom = true;
        s.dim = d;
        return s;
    }

    static AffineSubspace top(uint32_t d) {
        AffineSubspace s;
        s.is_bottom = false;
        s.dim = d;
        return s;
    }

    bool operator==(const AffineSubspace& o) const noexcept {
        if (is_bottom != o.is_bottom || dim != o.dim) return false;
        if (is_bottom) return true;
        return pivot_cols == o.pivot_cols && rows == o.rows;
    }
    bool operator!=(const AffineSubspace& o) const noexcept { return !(*this == o); }
};

// Gauss-Jordan reduction of augmented linear system [A | b] (width dim + 1) into canonical RREF.
// Returns bottom if inconsistent; falls back soundly to top on bit-width overflow.
AffineSubspace rref_normalize(uint32_t dim, std::vector<std::vector<Rational>> mat) {
    if (mat.empty()) return AffineSubspace::top(dim);
    const size_t n_rows = mat.size();
    std::vector<uint32_t> piv_cols;
    piv_cols.reserve(std::min<size_t>(dim, n_rows));

    size_t cur = 0;
    for (uint32_t col = 0; col < dim && cur < n_rows; ++col) {
        // Choose pivot row (prefer small/unit entries for numerical hygiene)
        size_t piv = n_rows;
        for (size_t r = cur; r < n_rows; ++r) {
            if (mat[r][col].is_zero()) continue;
            if (piv == n_rows) {
                piv = r;
                if (mat[r][col].is_one() || mat[r][col].is_mone()) break;
            } else if (mat[r][col].is_one() || mat[r][col].is_mone()) {
                piv = r;
                break;
            }
        }
        if (piv == n_rows) continue;

        if (piv != cur) std::swap(mat[cur], mat[piv]);

        // Scale pivot row so mat[cur][col] == 1
        if (!mat[cur][col].is_one()) {
            Rational inv = mat[cur][col].inverse();
            mat[cur][col] = Rational::one();
            for (uint32_t c = col + 1; c <= dim; ++c) {
                if (!mat[cur][c].is_zero()) {
                    mat[cur][c] = mat[cur][c].mul(inv);
                    if (rational_too_large(mat[cur][c])) return AffineSubspace::top(dim);
                }
            }
        }

        // Eliminate column `col` from all other rows (above and below)
        for (size_t r = 0; r < n_rows; ++r) {
            if (r == cur || mat[r][col].is_zero()) continue;
            Rational factor = mat[r][col];
            mat[r][col] = Rational::zero();
            for (uint32_t c = col + 1; c <= dim; ++c) {
                if (!mat[cur][c].is_zero()) {
                    mat[r][c] = mat[r][c].sub(factor.mul(mat[cur][c]));
                    if (rational_too_large(mat[r][c])) return AffineSubspace::top(dim);
                }
            }
        }

        piv_cols.push_back(col);
        ++cur;
    }

    // Check remaining zero-LHS rows for inconsistency (0 = b with b != 0)
    for (size_t r = cur; r < n_rows; ++r) {
        if (!mat[r][dim].is_zero()) {
            return AffineSubspace::bottom(dim);
        }
    }

    AffineSubspace out;
    out.is_bottom = false;
    out.dim = dim;
    out.pivot_cols = std::move(piv_cols);
    mat.resize(cur);
    out.rows = std::move(mat);
    return out;
}

// Compute particular point `p` and homogeneous direction basis `dirs` (nullspace of A)
// for a non-bottom canonical RREF subspace `s`.
void subspace_to_parametric(const AffineSubspace& s,
                            std::vector<Rational>& p,
                            std::vector<std::vector<Rational>>& dirs) {
    const uint32_t d = s.dim;
    p.assign(d, Rational::zero());
    std::vector<bool> is_piv(d, false);
    for (size_t i = 0; i < s.pivot_cols.size(); ++i) {
        uint32_t pc = s.pivot_cols[i];
        is_piv[pc] = true;
        p[pc] = s.rows[i][d];
    }
    dirs.clear();
    dirs.reserve(d - s.pivot_cols.size());
    for (uint32_t f = 0; f < d; ++f) {
        if (is_piv[f]) continue;
        std::vector<Rational> v(d, Rational::zero());
        v[f] = Rational::one();
        for (size_t i = 0; i < s.pivot_cols.size(); ++i) {
            if (!s.rows[i][f].is_zero()) {
                v[s.pivot_cols[i]] = s.rows[i][f].negate();
            }
        }
        dirs.push_back(std::move(v));
    }
}

// Exact affine hull join: aff(s1 U s2) in Q^dim.
AffineSubspace affine_join(const AffineSubspace& s1, const AffineSubspace& s2) {
    if (s1.is_bottom) return s2;
    if (s2.is_bottom) return s1;
    const uint32_t d = s1.dim;
    if (s1.rows.empty() || s2.rows.empty()) return AffineSubspace::top(d);
    if (s1 == s2) return s1;

    std::vector<Rational> p1, p2;
    std::vector<std::vector<Rational>> v1, v2;
    subspace_to_parametric(s1, p1, v1);
    subspace_to_parametric(s2, p2, v2);

    // Direction space W = span(V1 U V2 U {p2 - p1})
    std::vector<std::vector<Rational>> w_mat;
    w_mat.reserve(v1.size() + v2.size() + 1);
    for (auto& v : v1) {
        v.push_back(Rational::zero());
        w_mat.push_back(std::move(v));
    }
    for (auto& v : v2) {
        v.push_back(Rational::zero());
        w_mat.push_back(std::move(v));
    }
    std::vector<Rational> diff(d + 1, Rational::zero());
    bool diff_nonzero = false;
    for (uint32_t j = 0; j < d; ++j) {
        diff[j] = p2[j].sub(p1[j]);
        if (rational_too_large(diff[j])) return AffineSubspace::top(d);
        if (!diff[j].is_zero()) diff_nonzero = true;
    }
    if (diff_nonzero) w_mat.push_back(std::move(diff));

    AffineSubspace w_rref = rref_normalize(d, std::move(w_mat));
    if (w_rref.is_bottom) return AffineSubspace::top(d); // Should never happen for homogeneous system
    const uint32_t rank_w = static_cast<uint32_t>(w_rref.pivot_cols.size());
    if (rank_w >= d) return AffineSubspace::top(d);

    // Orthogonal complement W^perp gives exact normal vectors `alpha` with alpha . x = alpha . p1
    std::vector<bool> w_is_piv(d, false);
    for (uint32_t pc : w_rref.pivot_cols) w_is_piv[pc] = true;

    std::vector<std::vector<Rational>> eq_rows;
    eq_rows.reserve(d - rank_w);
    for (uint32_t c = 0; c < d; ++c) {
        if (w_is_piv[c]) continue;
        std::vector<Rational> row(d + 1, Rational::zero());
        row[c] = Rational::one();
        Rational rhs = p1[c];
        for (size_t j = 0; j < w_rref.pivot_cols.size(); ++j) {
            if (!w_rref.rows[j][c].is_zero()) {
                uint32_t qj = w_rref.pivot_cols[j];
                Rational a = w_rref.rows[j][c].negate();
                row[qj] = a;
                rhs = rhs.add(a.mul(p1[qj]));
                if (rational_too_large(rhs)) return AffineSubspace::top(d);
            }
        }
        row[d] = rhs;
        eq_rows.push_back(std::move(row));
    }

    return rref_normalize(d, std::move(eq_rows));
}

Term* strip_double_not(Term* t) {
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        Term* inner = t->as_app()->param(0);
        if (inner && inner->is_application() && inner->as_app()->function()->name() == smtlib::NOT &&
            inner->as_app()->num_params() == 1) {
            t = inner->as_app()->param(0);
        } else {
            break;
        }
    }
    return t;
}

bool is_const_rational_term(const Term* t, Rational& out) {
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        Rational s;
        if (is_const_rational_term(t->as_app()->param(0), s)) {
            out = s.negate();
            return true;
        }
    }
    return false;
}

// Parse `t` (optionally after substituting known constant vars) as an exact affine combination
// purely over numeric TermVariables. Returns false if any nonlinear/opaque subterm occurs.
bool extract_pure_var_affine(Theory& th,
                             Term* t,
                             const std::unordered_map<TermVariable*, Term*>& const_subst,
                             SMTAffineTerm& out) {
    if (!t || !t->sort()->real_sort()->is_numeric_sort()) return false;
    Term* e = const_subst.empty() ? t : substitute_term(th, t, const_subst);
    out = SMTAffineTerm::from_term(e);
    if (rational_too_large(out.constant())) return false;
    for (const auto& entry : out.summands()) {
        if (!entry.key->is_variable() || !entry.key->sort()->real_sort()->is_numeric_sort()) {
            return false;
        }
        if (rational_too_large(entry.value)) return false;
    }
    return true;
}

// Convert a canonical RREF row over `num_args` of relation `rs` into an AffineEquality.
bool build_affine_equality(Theory& th,
                           const RelSym& rs,
                           const std::vector<uint32_t>& num_args,
                           const std::vector<Rational>& row,
                           AffineEquality& out) {
    const uint32_t d = static_cast<uint32_t>(num_args.size());
    std::vector<std::pair<uint32_t, Rational>> nz;
    bool has_real = false;
    for (uint32_t j = 0; j < d; ++j) {
        if (row[j].is_zero()) continue;
        uint32_t arg_idx = num_args[j];
        if (rs.arg_sorts[arg_idx]->real_sort()->is_real_sort()) has_real = true;
        nz.emplace_back(arg_idx, row[j]);
    }
    if (nz.empty()) return false;

    Rational rhs = row[d];
    // Clear denominators across all coefficients and RHS
    BigInt lcm_den(1);
    for (const auto& [idx, c] : nz) {
        if (!c.is_integral()) lcm_den = BigInt::lcm(lcm_den, c.denominator());
    }
    if (!rhs.is_integral()) lcm_den = BigInt::lcm(lcm_den, rhs.denominator());
    Rational scale = Rational::value_of(lcm_den);

    std::vector<std::pair<uint32_t, BigInt>> int_lhs;
    int_lhs.reserve(nz.size());
    BigInt g(0);
    for (const auto& [idx, c] : nz) {
        Rational sc = c.mul(scale);
        if (!sc.is_integral()) return false;
        BigInt n = sc.numerator();
        g = g.is_zero() ? n.abs() : BigInt::gcd(g, n.abs());
        int_lhs.emplace_back(idx, std::move(n));
    }
    Rational srhs = rhs.mul(scale);
    if (!srhs.is_integral()) return false;
    BigInt int_rhs = srhs.numerator();
    if (!int_rhs.is_zero()) g = BigInt::gcd(g, int_rhs.abs());
    if (g.is_zero()) return false;

    bool flip = int_lhs.front().second.is_negative();
    constexpr int64_t kMaxCoeff = 1000000000LL;
    for (auto& [idx, n] : int_lhs) {
        n = n / g;
        if (flip) n = -n;
        if (!n.fits_i64_abs_safe() || std::abs(n.to_i64()) > kMaxCoeff) return false;
    }
    int_rhs = int_rhs / g;
    if (flip) int_rhs = -int_rhs;
    if (!int_rhs.fits_i64_abs_safe() || std::abs(int_rhs.to_i64()) > kMaxCoeff) return false;

    Sort* target_sort = has_real ? th.real_sort() : th.int_sort();
    Sort* s2[2] = {target_sort, target_sort};
    auto param_term = [&](uint32_t idx) -> Term* {
        Term* p = rs.canonical_params[idx];
        if (has_real && rs.arg_sorts[idx]->real_sort()->is_int_sort()) {
            return th.promote_to_real(p);
        }
        return p;
    };

    out.arg_indices.clear();
    out.coeffs.clear();
    for (const auto& [idx, n] : int_lhs) {
        out.arg_indices.push_back(idx);
        out.coeffs.push_back(Rational::value_of(n));
    }
    out.rhs = Rational::value_of(int_rhs);

    // Build clean canonical formula & LHS expression
    if (int_lhs.size() == 1 && int_lhs[0].second.is_one()) {
        Term* p = param_term(int_lhs[0].first);
        out.lhs_expr = p;
        out.formula = simplify_chc_term(th, th.mk_eq(p, th.constant(out.rhs, target_sort)));
        return out.formula != nullptr;
    }
    if (int_lhs.size() == 2 && int_lhs[0].second.is_one() && int_lhs[1].second.to_i64() == -1 &&
        int_rhs.is_zero()) {
        Term* p0 = param_term(int_lhs[0].first);
        Term* p1 = param_term(int_lhs[1].first);
        out.lhs_expr = th.term(th.get_function(smtlib::MINUS, s2), p0, p1);
        out.formula = simplify_chc_term(th, th.mk_eq(p0, p1));
        return out.formula != nullptr;
    }

    SMTAffineTerm lhs_aff;
    for (const auto& [idx, n] : int_lhs) {
        lhs_aff.add(Rational::value_of(n), param_term(idx));
    }
    out.lhs_expr = simplify_chc_term(th, lhs_aff.to_term(th, target_sort));
    out.formula = simplify_chc_term(
        th, th.mk_eq(out.lhs_expr, th.constant(out.rhs, target_sort)));
    return out.lhs_expr != nullptr && out.formula != nullptr;
}


} // namespace

// Build canonical SMT-LIB2 Term* for an exact linear combination sum_i (c_i * params[idx_i])
// (with integer GCD normalization and positive leading coefficient).
// Returns nullptr if empty or coefficients exceed `max_abs_coeff`.
Term* KarrAffineAnalyzer::build_canonical_linear_expr(Theory& th,
                                  const RelSym& rs,
                                  std::vector<std::pair<uint32_t, Rational>> terms,
                                  int64_t max_abs_coeff) {
    // Merge duplicates and sort by parameter index
    std::map<uint32_t, Rational> merged;
    bool has_real = false;
    for (const auto& [idx, coeff] : terms) {
        if (idx >= rs.arity() || coeff.is_zero()) continue;
        Sort* s = rs.arg_sorts[idx]->real_sort();
        if (!s->is_numeric_sort()) return nullptr;
        if (s->is_real_sort()) has_real = true;
        auto it = merged.find(idx);
        if (it == merged.end()) {
            merged.emplace(idx, coeff);
        } else {
            it->second = it->second.add(coeff);
            if (it->second.is_zero()) merged.erase(it);
        }
    }
    if (merged.empty()) return nullptr;

    // Clear denominators to exact integers
    BigInt lcm_den(1);
    for (const auto& [idx, c] : merged) {
        if (!c.is_integral()) lcm_den = BigInt::lcm(lcm_den, c.denominator());
    }
    Rational scale = Rational::value_of(lcm_den);
    BigInt g(0);
    std::vector<std::pair<uint32_t, BigInt>> int_terms;
    int_terms.reserve(merged.size());
    for (const auto& [idx, c] : merged) {
        Rational sc = c.mul(scale);
        if (!sc.is_integral()) return nullptr;
        BigInt n = sc.numerator();
        g = g.is_zero() ? n.abs() : BigInt::gcd(g, n.abs());
        int_terms.emplace_back(idx, std::move(n));
    }
    if (g.is_zero()) return nullptr;
    // Canonical sign: leading term positive
    bool flip = int_terms.front().second.is_negative();
    for (auto& [idx, n] : int_terms) {
        n = n / g;
        if (flip) n = -n;
        if (!n.fits_i64_abs_safe() || std::abs(n.to_i64()) > max_abs_coeff) return nullptr;
    }

    Sort* target_sort = has_real ? th.real_sort() : th.int_sort();
    Sort* s2[2] = {target_sort, target_sort};
    auto param_term = [&](uint32_t idx) -> Term* {
        Term* p = rs.canonical_params[idx];
        if (has_real && rs.arg_sorts[idx]->real_sort()->is_int_sort()) {
            return th.promote_to_real(p);
        }
        return p;
    };

    // Clean binary forms for readability: p_i - p_j, p_i + p_j
    if (int_terms.size() == 1 && int_terms[0].second.is_one()) {
        return param_term(int_terms[0].first);
    }
    if (int_terms.size() == 2 && int_terms[0].second.is_one()) {
        int64_t c1 = int_terms[1].second.to_i64();
        if (c1 == -1) {
            return th.term(th.get_function(smtlib::MINUS, s2),
                           param_term(int_terms[0].first), param_term(int_terms[1].first));
        }
        if (c1 == 1) {
            return th.term(th.get_function(smtlib::PLUS, s2),
                           param_term(int_terms[0].first), param_term(int_terms[1].first));
        }
    }

    SMTAffineTerm aff;
    for (const auto& [idx, n] : int_terms) {
        aff.add(Rational::value_of(n), param_term(idx));
    }
    return simplify_chc_term(th, aff.to_term(th, target_sort));
}


AffineTransfer KarrAffineAnalyzer::extract_clause_affine_transfer(
    Theory& th,
    const ChcProblem& prob,
    const HornClause& c,
    const RelApp& b,
    const std::vector<RelAffineInvariant>* karr_invs) {
    AffineTransfer tf;
    if (!c.head.has_value()) return tf;
    const RelSym& brs = prob.rels[b.rel_id];
    const RelSym& hrs = prob.rels[c.head->rel_id];

    std::vector<uint32_t> b_nums, h_nums;
    for (uint32_t i = 0; i < brs.arity(); ++i) {
        if (brs.arg_sorts[i]->real_sort()->is_numeric_sort()) b_nums.push_back(i);
    }
    for (uint32_t i = 0; i < hrs.arity(); ++i) {
        if (hrs.arg_sorts[i]->real_sort()->is_numeric_sort()) h_nums.push_back(i);
    }
    if (h_nums.empty() || h_nums.size() > 48 || b_nums.size() > 48) return tf;

    // Collect clause constant substitutions
    std::vector<Term*> conjs;
    flatten_conjunction(c.constraint, conjs);
    std::unordered_map<TermVariable*, Term*> const_subst;
    for (Term* lit : conjs) {
        lit = strip_double_not(lit);
        if (!lit || !lit->is_application() || lit->as_app()->function()->name() != smtlib::EQUALS ||
            lit->as_app()->num_params() != 2) continue;
        Term* a = lit->as_app()->param(0);
        Term* d = lit->as_app()->param(1);
        Rational rv;
        if (a->is_variable() && is_const_rational_term(d, rv)) {
            if (!const_subst.count(a->as_var())) const_subst[a->as_var()] = d;
        } else if (d->is_variable() && is_const_rational_term(a, rv)) {
            if (!const_subst.count(d->as_var())) const_subst[d->as_var()] = a;
        }
    }

    // Collect numeric clause variables
    std::unordered_map<TermVariable*, uint32_t> var_col;
    auto get_var_col = [&](TermVariable* v) -> uint32_t {
        auto it = var_col.find(v);
        if (it != var_col.end()) return it->second;
        uint32_t id = static_cast<uint32_t>(var_col.size());
        var_col[v] = id;
        return id;
    };

    // First scan linear equalities and body/head args to register clause vars
    std::vector<SMTAffineTerm> linear_eqs;
    for (Term* lit : conjs) {
        lit = strip_double_not(lit);
        if (!lit || !lit->is_application() || lit->as_app()->function()->name() != smtlib::EQUALS ||
            lit->as_app()->num_params() != 2) continue;
        SMTAffineTerm la, lb;
        if (extract_pure_var_affine(th, lit->as_app()->param(0), const_subst, la) &&
            extract_pure_var_affine(th, lit->as_app()->param(1), const_subst, lb)) {
            la.add(Rational::mone(), lb);
            for (const auto& e : la.summands()) get_var_col(e.key->as_var());
            linear_eqs.push_back(std::move(la));
        }
    }

    std::vector<std::optional<SMTAffineTerm>> b_affs(b_nums.size());
    for (size_t k = 0; k < b_nums.size(); ++k) {
        SMTAffineTerm af;
        if (extract_pure_var_affine(th, b.args[b_nums[k]], const_subst, af)) {
            for (const auto& e : af.summands()) get_var_col(e.key->as_var());
            b_affs[k] = std::move(af);
        }
    }
    std::vector<std::optional<SMTAffineTerm>> h_affs(h_nums.size());
    for (size_t j = 0; j < h_nums.size(); ++j) {
        SMTAffineTerm af;
        if (extract_pure_var_affine(th, c.head->args[h_nums[j]], const_subst, af)) {
            for (const auto& e : af.summands()) get_var_col(e.key->as_var());
            h_affs[j] = std::move(af);
        }
    }

    const uint32_t q = static_cast<uint32_t>(var_col.size());
    const uint32_t mh = static_cast<uint32_t>(h_nums.size());
    const uint32_t mb = static_cast<uint32_t>(b_nums.size());
    const uint32_t D = q + mh + mb;
    if (D > 180) return tf;

    // Column ordering: [clause_vars (0..q-1), head_slots (q..q+mh-1), body_slots (q+mh..D-1)]
    std::vector<std::vector<Rational>> mat;
    auto push_aff_eq = [&](const SMTAffineTerm& aff, int extra_col, const Rational& extra_coeff,
                           const Rational& rhs) {
        std::vector<Rational> row(D + 1, Rational::zero());
        for (const auto& e : aff.summands()) {
            row[var_col[e.key->as_var()]] = row[var_col[e.key->as_var()]].add(e.value);
        }
        if (extra_col >= 0) row[static_cast<uint32_t>(extra_col)] =
            row[static_cast<uint32_t>(extra_col)].add(extra_coeff);
        row[D] = rhs.sub(aff.constant());
        mat.push_back(std::move(row));
    };

    for (const SMTAffineTerm& eq : linear_eqs) {
        push_aff_eq(eq, -1, Rational::zero(), Rational::zero());
    }
    for (uint32_t k = 0; k < mb; ++k) {
        if (b_affs[k].has_value()) {
            push_aff_eq(*b_affs[k], static_cast<int>(q + mh + k), Rational::mone(), Rational::zero());
        }
    }
    for (uint32_t j = 0; j < mh; ++j) {
        if (h_affs[j].has_value()) {
            push_aff_eq(*h_affs[j], static_cast<int>(q + j), Rational::mone(), Rational::zero());
        }
    }
    // Optional Karr equalities on body `b` help connect copied parameters (e.g. E=B, F=C in NTS)
    if (karr_invs && b.rel_id < karr_invs->size() && (*karr_invs)[b.rel_id].reachable) {
        std::unordered_map<uint32_t, uint32_t> arg_to_bslot;
        for (uint32_t k = 0; k < mb; ++k) arg_to_bslot[b_nums[k]] = k;
        for (const AffineEquality& ae : (*karr_invs)[b.rel_id].equalities) {
            // Only add 1-var and 2-var Karr equalities to keep transfer representations simple
            if (ae.arg_indices.size() > 2) continue;
            std::vector<Rational> row(D + 1, Rational::zero());
            bool ok = true;
            for (size_t i = 0; i < ae.arg_indices.size(); ++i) {
                auto it = arg_to_bslot.find(ae.arg_indices[i]);
                if (it == arg_to_bslot.end()) { ok = false; break; }
                row[q + mh + it->second] = ae.coeffs[i];
            }
            if (ok) {
                row[D] = ae.rhs;
                mat.push_back(std::move(row));
            }
        }
    }

    AffineSubspace rr = rref_normalize(D, std::move(mat));
    if (rr.is_bottom) return tf;

    // Extract rows whose pivot is a head slot [q .. q+mh-1] and zero on all other head slots
    for (size_t i = 0; i < rr.pivot_cols.size(); ++i) {
        uint32_t pc = rr.pivot_cols[i];
        if (pc < q || pc >= q + mh) continue;
        bool pure_head_of_body = true;
        for (uint32_t col = q; col < q + mh; ++col) {
            if (col != pc && !rr.rows[i][col].is_zero()) {
                pure_head_of_body = false;
                break;
            }
        }
        if (!pure_head_of_body) continue;
        // Row reads: h_j + sum_k r[q+mh+k] * b_k = r[D]  =>  h_j = sum_k (-r[q+mh+k]) * b_k + r[D]
        std::map<uint32_t, Rational> cmap;
        for (uint32_t k = 0; k < mb; ++k) {
            if (!rr.rows[i][q + mh + k].is_zero()) {
                cmap[b_nums[k]] = rr.rows[i][q + mh + k].negate();
            }
        }
        tf.head_exprs[h_nums[pc - q]] = {std::move(cmap), rr.rows[i][D]};
    }
    return tf;
}

// Compose transfer `t2` after `t1`: result(x) = t2(t1(x)).
AffineTransfer KarrAffineAnalyzer::compose_transfers(const AffineTransfer& t1, const AffineTransfer& t2) {
    AffineTransfer out;
    for (const auto& [h_idx, expr2] : t2.head_exprs) {
        std::map<uint32_t, Rational> cmap;
        Rational c_off = expr2.second;
        bool ok = true;
        for (const auto& [mid_idx, coeff2] : expr2.first) {
            auto it = t1.head_exprs.find(mid_idx);
            if (it == t1.head_exprs.end()) {
                ok = false;
                break;
            }
            c_off = c_off.add(coeff2.mul(it->second.second));
            if (rational_too_large(c_off)) { ok = false; break; }
            for (const auto& [in_idx, coeff1] : it->second.first) {
                Rational term = coeff2.mul(coeff1);
                auto cit = cmap.find(in_idx);
                if (cit == cmap.end()) {
                    cmap.emplace(in_idx, term);
                } else {
                    cit->second = cit->second.add(term);
                    if (cit->second.is_zero()) cmap.erase(cit);
                }
                if (rational_too_large(term)) { ok = false; break; }
            }
            if (!ok) break;
        }
        if (ok) out.head_exprs[h_idx] = {std::move(cmap), std::move(c_off)};
    }
    return out;
}

// Extract constant self-deltas `arg_idx -> delta` where `h[arg_idx] = 1 * b[arg_idx] + delta` (delta != 0).
std::vector<std::pair<uint32_t, Rational>> KarrAffineAnalyzer::extract_const_deltas(const AffineTransfer& tf) {
    std::vector<std::pair<uint32_t, Rational>> deltas;
    for (const auto& [idx, expr] : tf.head_exprs) {
        if (expr.first.size() == 1) {
            auto it = expr.first.begin();
            if (it->first == idx && it->second.is_one() && !expr.second.is_zero()) {
                deltas.emplace_back(idx, expr.second);
            }
        }
    }
    std::sort(deltas.begin(), deltas.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    return deltas;
}


// =========================================================================
// KarrAffineAnalyzer
// =========================================================================

std::vector<RelAffineInvariant> KarrAffineAnalyzer::analyze(const ChcProblem& prob,
                                                            const TimeoutHandler* timeout) {
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelAffineInvariant> out(num_rels);
    for (uint32_t r = 0; r < num_rels; ++r) {
        out[r].rel_id = r;
        out[r].reachable = true;
    }
    if (num_rels == 0 || (!prob.has_ints() && !prob.has_reals())) return out;

    // Collect numeric argument indices per relation
    constexpr uint32_t kMaxNumericArity = 64;
    std::vector<std::vector<uint32_t>> num_args(num_rels);
    std::vector<bool> over_cap(num_rels, false);
    for (uint32_t r = 0; r < num_rels; ++r) {
        for (uint32_t i = 0; i < prob.rels[r].arity(); ++i) {
            if (prob.rels[r].arg_sorts[i]->real_sort()->is_numeric_sort()) {
                num_args[r].push_back(i);
            }
        }
        if (num_args[r].size() > kMaxNumericArity) {
            over_cap[r] = true;
        }
    }

    // Precompute clause adjacency (body rel -> clause ids) & fact clauses
    std::vector<std::vector<uint32_t>> rel_uses(num_rels);
    std::vector<uint32_t> fact_clauses;
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        if (!c.head.has_value()) continue;
        if (c.body.empty()) {
            fact_clauses.push_back(ci);
        } else {
            std::unordered_set<uint32_t> seen_b;
            for (const RelApp& b : c.body) {
                if (seen_b.insert(b.rel_id).second) {
                    rel_uses[b.rel_id].push_back(ci);
                }
            }
        }
    }

    std::vector<AffineSubspace> state(num_rels);
    for (uint32_t r = 0; r < num_rels; ++r) {
        state[r] = AffineSubspace::bottom(over_cap[r] ? 0u : static_cast<uint32_t>(num_args[r].size()));
    }

    auto apply_clause = [&](uint32_t ci) -> AffineSubspace {
        const HornClause& c = prob.clauses[ci];
        const uint32_t h = c.head->rel_id;
        const uint32_t mh = over_cap[h] ? 0u : static_cast<uint32_t>(num_args[h].size());

        // Require all body relations to be reachable
        for (const RelApp& b : c.body) {
            if (state[b.rel_id].is_bottom) return AffineSubspace::bottom(mh);
        }
        if (c.constraint == th.false_term()) return AffineSubspace::bottom(mh);
        if (over_cap[h]) return AffineSubspace::top(0u);

        // Flatten constraint conjuncts & check obvious constant contradictions
        std::vector<Term*> conjs;
        flatten_conjunction(c.constraint, conjs);
        for (Term* lit : conjs) {
            if (lit == th.false_term()) return AffineSubspace::bottom(mh);
        }

        // Gather safe constant substitutions from body 1-var constant equalities and clause `(= v c)`
        // (we keep original equalities in the matrix too so contradictions are detected exactly).
        std::unordered_map<TermVariable*, Term*> const_subst;
        std::unordered_set<TermVariable*> conflicted_const;
        auto record_const = [&](TermVariable* v, Term* cval) {
            if (conflicted_const.count(v)) return;
            auto it = const_subst.find(v);
            if (it == const_subst.end()) {
                const_subst[v] = cval;
            } else if (it->second != cval) {
                const_subst.erase(it);
                conflicted_const.insert(v);
            }
        };
        for (const RelApp& b : c.body) {
            if (over_cap[b.rel_id]) continue;
            const AffineSubspace& bs = state[b.rel_id];
            const auto& b_na = num_args[b.rel_id];
            for (size_t ri = 0; ri < bs.rows.size(); ++ri) {
                uint32_t pc = bs.pivot_cols[ri];
                bool single = true;
                for (uint32_t col = pc + 1; col < bs.dim; ++col) {
                    if (!bs.rows[ri][col].is_zero()) { single = false; break; }
                }
                if (single && b.args[b_na[pc]]->is_variable()) {
                    Sort* s = b.args[b_na[pc]]->sort()->real_sort();
                    if (!s->is_int_sort() || bs.rows[ri][bs.dim].is_integral()) {
                        record_const(b.args[b_na[pc]]->as_var(),
                                     th.constant(bs.rows[ri][bs.dim], s));
                    }
                }
            }
        }
        for (Term* lit : conjs) {
            lit = strip_double_not(lit);
            if (!lit || !lit->is_application() ||
                lit->as_app()->function()->name() != smtlib::EQUALS ||
                lit->as_app()->num_params() != 2) continue;
            Term* a = lit->as_app()->param(0);
            Term* d = lit->as_app()->param(1);
            Rational rv;
            if (a->is_variable() && is_const_rational_term(d, rv)) record_const(a->as_var(), d);
            else if (d->is_variable() && is_const_rational_term(a, rv)) record_const(d->as_var(), a);
        }

        // Collect all linear equations over clause variables and head slots
        std::unordered_map<TermVariable*, uint32_t> var_col;
        auto get_col = [&](TermVariable* v) -> uint32_t {
            auto it = var_col.find(v);
            if (it != var_col.end()) return it->second;
            uint32_t id = static_cast<uint32_t>(var_col.size());
            var_col[v] = id;
            return id;
        };

        std::vector<SMTAffineTerm> var_eqs;

        // 1. Equations from body relations' current affine invariants
        for (const RelApp& b : c.body) {
            if (over_cap[b.rel_id]) continue;
            const AffineSubspace& bs = state[b.rel_id];
            const auto& b_na = num_args[b.rel_id];
            if (bs.rows.empty()) continue;

            std::vector<std::optional<SMTAffineTerm>> b_arg_aff(b_na.size());
            for (size_t k = 0; k < b_na.size(); ++k) {
                SMTAffineTerm af;
                if (extract_pure_var_affine(th, b.args[b_na[k]], const_subst, af)) {
                    b_arg_aff[k] = std::move(af);
                }
            }
            for (const auto& row : bs.rows) {
                SMTAffineTerm eq;
                bool ok = true;
                for (uint32_t k = 0; k < bs.dim; ++k) {
                    if (row[k].is_zero()) continue;
                    if (!b_arg_aff[k].has_value()) { ok = false; break; }
                    eq.add(row[k], *b_arg_aff[k]);
                }
                if (!ok) continue;
                eq.add(row[bs.dim].negate());
                for (const auto& e : eq.summands()) get_col(e.key->as_var());
                var_eqs.push_back(std::move(eq));
            }
        }

        // 2. Linear equalities from clause constraint (keeping original vars + const-simplified version)
        for (Term* lit : conjs) {
            lit = strip_double_not(lit);
            if (!lit || !lit->is_application() ||
                lit->as_app()->function()->name() != smtlib::EQUALS ||
                lit->as_app()->num_params() != 2) continue;
            Term* lhs = lit->as_app()->param(0);
            Term* rhs = lit->as_app()->param(1);
            if (!lhs->sort()->real_sort()->is_numeric_sort()) continue;
            // First try without const substitution (preserves exact var-to-const equations)
            static const std::unordered_map<TermVariable*, Term*> kEmptySubst;
            SMTAffineTerm la, lb;
            if (extract_pure_var_affine(th, lhs, kEmptySubst, la) &&
                extract_pure_var_affine(th, rhs, kEmptySubst, lb)) {
                la.add(Rational::mone(), lb);
                for (const auto& e : la.summands()) get_col(e.key->as_var());
                var_eqs.push_back(std::move(la));
            } else if (!const_subst.empty() &&
                       extract_pure_var_affine(th, lhs, const_subst, la) &&
                       extract_pure_var_affine(th, rhs, const_subst, lb)) {
                // E.g. `(= k24 (* c0 n))` becomes `(= k24 0)` once `c0 -> 0` is substituted!
                la.add(Rational::mone(), lb);
                for (const auto& e : la.summands()) get_col(e.key->as_var());
                var_eqs.push_back(std::move(la));
            }
        }

        // 3. Head argument bindings
        std::vector<std::optional<SMTAffineTerm>> h_affs(mh);
        const auto& h_na = num_args[h];
        for (uint32_t k = 0; k < mh; ++k) {
            SMTAffineTerm af;
            if (extract_pure_var_affine(th, c.head->args[h_na[k]], const_subst, af)) {
                for (const auto& e : af.summands()) get_col(e.key->as_var());
                h_affs[k] = std::move(af);
            }
        }

        const uint32_t q = static_cast<uint32_t>(var_col.size());
        const uint32_t D = q + mh;
        if (D > 192) return AffineSubspace::top(mh);

        // Build augmented matrix with clause vars FIRST [0..q-1] and head slots LAST [q..q+mh-1]
        std::vector<std::vector<Rational>> mat;
        mat.reserve(var_eqs.size() + mh);
        for (const SMTAffineTerm& eq : var_eqs) {
            std::vector<Rational> row(D + 1, Rational::zero());
            for (const auto& e : eq.summands()) {
                uint32_t col = var_col[e.key->as_var()];
                row[col] = row[col].add(e.value);
            }
            row[D] = eq.constant().negate();
            mat.push_back(std::move(row));
        }
        for (uint32_t k = 0; k < mh; ++k) {
            if (!h_affs[k].has_value()) continue;
            std::vector<Rational> row(D + 1, Rational::zero());
            for (const auto& e : h_affs[k]->summands()) {
                uint32_t col = var_col[e.key->as_var()];
                row[col] = row[col].add(e.value);
            }
            row[q + k] = Rational::mone();
            row[D] = h_affs[k]->constant().negate();
            mat.push_back(std::move(row));
        }

        AffineSubspace full = rref_normalize(D, std::move(mat));
        if (full.is_bottom) return AffineSubspace::bottom(mh);

        // Project onto head slots [q..q+mh-1]: keep only rows with pivot_col >= q!
        AffineSubspace proj;
        proj.is_bottom = false;
        proj.dim = mh;
        for (size_t i = 0; i < full.pivot_cols.size(); ++i) {
            if (full.pivot_cols[i] < q) continue;
            proj.pivot_cols.push_back(full.pivot_cols[i] - q);
            std::vector<Rational> prow(mh + 1, Rational::zero());
            for (uint32_t k = 0; k < mh; ++k) prow[k] = full.rows[i][q + k];
            prow[mh] = full.rows[i][D];
            proj.rows.push_back(std::move(prow));
        }
        return proj;
    };

    // Worklist least fixed point (strictly ascending in Q^m, height <= m + 1 per relation)
    std::deque<uint32_t> worklist;
    std::vector<bool> in_queue(num_rels, false);
    auto enqueue = [&](uint32_t r) {
        if (!in_queue[r]) {
            in_queue[r] = true;
            worklist.push_back(r);
        }
    };

    bool converged = true;
    for (uint32_t ci : fact_clauses) {
        if (timeout && timeout->is_termination_requested()) {
            converged = false;
            break;
        }
        uint32_t h = prob.clauses[ci].head->rel_id;
        AffineSubspace next = affine_join(state[h], apply_clause(ci));
        if (next != state[h]) {
            state[h] = std::move(next);
            enqueue(h);
        }
    }

    uint64_t steps = 0;
    const uint64_t max_steps = std::max<uint64_t>(4096, static_cast<uint64_t>(prob.clauses.size()) * 128);
    while (converged && !worklist.empty()) {
        if ((timeout && timeout->is_termination_requested()) || ++steps > max_steps) {
            converged = false;
            break;
        }
        uint32_t r = worklist.front();
        worklist.pop_front();
        in_queue[r] = false;

        for (uint32_t ci : rel_uses[r]) {
            if (timeout && timeout->is_termination_requested()) {
                converged = false;
                break;
            }
            uint32_t h = prob.clauses[ci].head->rel_id;
            AffineSubspace next = affine_join(state[h], apply_clause(ci));
            if (next != state[h]) {
                state[h] = std::move(next);
                enqueue(h);
            }
        }
    }

    // Critical soundness guard: never export unconverged partial affine states!
    if (!converged) return out;

    for (uint32_t r = 0; r < num_rels; ++r) {
        if (state[r].is_bottom) {
            out[r].reachable = false;
            continue;
        }
        out[r].reachable = true;
        if (over_cap[r] || state[r].rows.empty()) continue;

        for (const auto& row : state[r].rows) {
            AffineEquality eq;
            if (build_affine_equality(th, prob.rels[r], num_args[r], row, eq)) {
                out[r].equalities.push_back(std::move(eq));
            }
        }
        // Sort simpler equalities first (1-var, then 2-var, then 3-var, ...)
        std::sort(out[r].equalities.begin(), out[r].equalities.end(),
                  [](const AffineEquality& a, const AffineEquality& b) {
                      if (a.arg_indices.size() != b.arg_indices.size()) {
                          return a.arg_indices.size() < b.arg_indices.size();
                      }
                      return a.arg_indices < b.arg_indices;
                  });
    }
    return out;
}

std::unordered_map<uint32_t, std::vector<Term*>> KarrAffineAnalyzer::export_invariants(
    const ChcProblem& prob,
    const std::vector<RelAffineInvariant>& invariants,
    bool include_unreachable_false) {
    Theory& th = *prob.th;
    std::unordered_map<uint32_t, std::vector<Term*>> out;
    for (const RelAffineInvariant& inv : invariants) {
        if (inv.rel_id >= prob.rels.size()) continue;
        if (!inv.reachable) {
            if (include_unreachable_false) {
                out[inv.rel_id].push_back(th.false_term());
            }
            continue;
        }
        for (const AffineEquality& eq : inv.equalities) {
            if (eq.formula && eq.formula != th.true_term() && !term_has_leaked_aux_symbol(eq.formula)) {
                out[inv.rel_id].push_back(eq.formula);
            }
        }
    }
    return out;
}

uint32_t KarrAffineAnalyzer::mine_predicates(const ChcProblem& prob,
                                             PredStore& store,
                                             const TimeoutHandler* timeout) {
    auto invs = analyze(prob, timeout);
    uint32_t added = 0;
    const size_t max_per_rel = (prob.rels.size() > 48) ? 8u : 24u;
    for (const RelAffineInvariant& inv : invs) {
        if (!inv.reachable || inv.rel_id >= prob.rels.size()) continue;
        size_t count = 0;
        for (const AffineEquality& eq : inv.equalities) {
            if (count >= max_per_rel) break;
            if (eq.formula && store.add_predicate(inv.rel_id, eq.formula)) {
                ++added;
                ++count;
            }
        }
    }
    return added;
}


} // namespace helix::chc
