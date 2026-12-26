#include "chc/chc_abstraction.hpp"

#include "chc/chc_pred_store.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <deque>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

// =========================================================================
// Exact Rational Linear Algebra & Karr Affine Subspace Helpers
// =========================================================================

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

// Build canonical SMT-LIB2 Term* for an exact linear combination sum_i (c_i * params[idx_i])
// (with integer GCD normalization and positive leading coefficient).
// Returns nullptr if empty or coefficients exceed `max_abs_coeff`.
Term* build_canonical_linear_expr(Theory& th,
                                  const RelSym& rs,
                                  std::vector<std::pair<uint32_t, Rational>> terms,
                                  int64_t max_abs_coeff = 64) {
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

// Extract exact affine transfer map for head numeric args in terms of body `b` numeric args
// along clause `c` (optionally assuming Karr affine equalities on `b`).
// Entry `j` is present in `out_map` as `head_arg[j] = sum_k c_k * body_arg[k] + const`.
struct AffineTransfer {
    // For each head numeric arg index `j` (into prob.rels[head_rel].arg_sorts):
    // map from body numeric arg index `k` -> coeff, plus constant offset.
    std::unordered_map<uint32_t, std::pair<std::map<uint32_t, Rational>, Rational>> head_exprs;
};

AffineTransfer extract_clause_affine_transfer(
    Theory& th,
    const ChcProblem& prob,
    const HornClause& c,
    const RelApp& b,
    const std::vector<RelAffineInvariant>* karr_invs = nullptr) {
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
AffineTransfer compose_transfers(const AffineTransfer& t1, const AffineTransfer& t2) {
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
std::vector<std::pair<uint32_t, Rational>> extract_const_deltas(const AffineTransfer& tf) {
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

// Extract linear expression (clearing constant integer `div` denominators up to 8) from a term.
// Returns scaled affine term and scaling factor `scale >= 1`.
bool extract_div_cleared_affine(Term* t, SMTAffineTerm& out_aff, int64_t& out_scale) {
    out_scale = 1;
    if (!t || !t->sort()->real_sort()->is_numeric_sort()) return false;
    // Detect constant-divisor `(div expr k)` recursively and collect LCM of divisors
    int64_t div_lcm = 1;
    bool ok = true;
    std::function<void(Term*)> scan_divs = [&](Term* cur) {
        if (!cur || !ok) return;
        if (cur->is_variable() || cur->is_constant()) return;
        if (!cur->is_application()) { ok = false; return; }
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::TO_REAL) {
            for (Term* p : ps) scan_divs(p);
            return;
        }
        if (fn == smtlib::MUL) {
            int non_c = 0;
            for (Term* p : ps) {
                Rational r;
                if (!is_const_rational_term(p, r)) {
                    ++non_c;
                    scan_divs(p);
                }
            }
            if (non_c > 1) ok = false;
            return;
        }
        if (fn == smtlib::DIV && ps.size() == 2) {
            Rational kv;
            if (is_const_rational_term(ps[1], kv) && kv.is_integral() && kv.numerator().fits_i64_abs_safe()) {
                int64_t k = std::abs(kv.numerator().to_i64());
                if (k >= 2 && k <= 8) {
                    div_lcm = std::lcm(div_lcm, k);
                    if (div_lcm > 16) { ok = false; return; }
                    scan_divs(ps[0]);
                    return;
                }
            }
            ok = false;
            return;
        }
        if (fn == smtlib::DIVIDE && ps.size() == 2) {
            Rational kv;
            if (is_const_rational_term(ps[1], kv) && !kv.is_zero()) {
                scan_divs(ps[0]);
                return;
            }
            ok = false;
            return;
        }
        ok = false;
    };
    scan_divs(t);
    if (!ok) return false;

    std::function<SMTAffineTerm(Term*, Rational)> build = [&](Term* cur, Rational mult) -> SMTAffineTerm {
        SMTAffineTerm res;
        if (cur->is_constant()) {
            res.add(mult.mul(cur->as_const()->rational()));
            return res;
        }
        if (cur->is_variable()) {
            res.add(mult, cur);
            return res;
        }
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::TO_REAL && ps.size() == 1) return build(ps[0], mult);
        if (fn == smtlib::PLUS) {
            for (Term* p : ps) res.add(build(p, mult));
            return res;
        }
        if (fn == smtlib::MINUS) {
            if (ps.size() == 1) return build(ps[0], mult.negate());
            res.add(build(ps[0], mult));
            for (size_t i = 1; i < ps.size(); ++i) res.add(build(ps[i], mult.negate()));
            return res;
        }
        if (fn == smtlib::MUL) {
            Rational f = mult;
            Term* nc = nullptr;
            for (Term* p : ps) {
                Rational r;
                if (is_const_rational_term(p, r)) f = f.mul(r);
                else nc = p;
            }
            if (!nc) { res.add(f); return res; }
            return build(nc, f);
        }
        if (fn == smtlib::DIV && ps.size() == 2) {
            Rational kv;
            (void)is_const_rational_term(ps[1], kv);
            return build(ps[0], mult.div(kv));
        }
        if (fn == smtlib::DIVIDE && ps.size() == 2) {
            Rational kv;
            (void)is_const_rational_term(ps[1], kv);
            return build(ps[0], mult.div(kv));
        }
        res.add(mult, cur);
        return res;
    };

    out_scale = div_lcm;
    out_aff = build(t, Rational::value_of(div_lcm));
    for (const auto& e : out_aff.summands()) {
        if (!e.key->is_variable() || !e.key->sort()->real_sort()->is_numeric_sort()) return false;
    }
    return true;
}

} // namespace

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

// =========================================================================
// LoopDetector
// =========================================================================

std::vector<RelLoopInfo> LoopDetector::analyze(const ChcProblem& prob) {
    Theory& th = *prob.th;
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelLoopInfo> infos(n);
    for (uint32_t r = 0; r < n; ++r) {
        infos[r].rel_id = r;
        infos[r].arg_roles.resize(prob.rels[r].arity(), ArgRole::NonNumeric);
        for (uint32_t i = 0; i < prob.rels[r].arity(); ++i) {
            if (prob.rels[r].arg_sorts[i]->real_sort()->is_numeric_sort()) {
                infos[r].arg_roles[i] = ArgRole::Unchanged;
            }
        }
    }

    // 1. Build dependency graph and compute Tarjan SCCs
    std::vector<std::vector<uint32_t>> adj(n);
    std::vector<bool> has_self_loop(n, false);
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value()) continue;
        uint32_t h = c.head->rel_id;
        for (const RelApp& b : c.body) {
            if (b.rel_id == h) has_self_loop[h] = true;
            adj[b.rel_id].push_back(h);
        }
    }

    std::vector<int> disc(n, -1), low(n, -1);
    std::vector<bool> on_stk(n, false);
    std::vector<uint32_t> stk;
    int timer = 0;
    uint32_t cur_scc = 0;
    std::vector<std::vector<uint32_t>> scc_members;

    std::function<void(uint32_t)> dfs = [&](uint32_t u) {
        disc[u] = low[u] = timer++;
        stk.push_back(u);
        on_stk[u] = true;
        for (uint32_t v : adj[u]) {
            if (disc[v] == -1) {
                dfs(v);
                low[u] = std::min(low[u], low[v]);
            } else if (on_stk[v]) {
                low[u] = std::min(low[u], disc[v]);
            }
        }
        if (low[u] == disc[u]) {
            std::vector<uint32_t> comp;
            while (true) {
                uint32_t w = stk.back();
                stk.pop_back();
                on_stk[w] = false;
                comp.push_back(w);
                if (w == u) break;
            }
            bool cyc = (comp.size() > 1);
            for (uint32_t w : comp) {
                infos[w].scc_id = cur_scc;
                infos[w].is_cyclic = cyc || has_self_loop[w];
            }
            scc_members.push_back(std::move(comp));
            ++cur_scc;
        }
    };
    for (uint32_t i = 0; i < n; ++i) {
        if (disc[i] == -1) dfs(i);
    }

    // 2. Analyze modified vs unchanged arguments (resolving clause linear equalities!),
    //    coupled pairs, and coupled triples across all clauses.
    std::vector<std::set<std::pair<uint32_t, uint32_t>>> coupled(n);
    std::vector<std::set<std::array<uint32_t, 3>>> coupled_triples(n);

    // Precompute intra-SCC affine transitions for elementary cycle delta discovery
    struct SccEdge {
        uint32_t dst = 0;
        AffineTransfer tf;
    };
    std::vector<std::vector<SccEdge>> scc_edges(n);

    for (const HornClause& c : prob.clauses) {
        std::vector<Term*> lits;
        flatten_conjunction(c.constraint, lits);

        // Quick variable-equality union-find for indirect variable matching in `c.constraint`
        std::unordered_map<TermVariable*, TermVariable*> eq_parent;
        std::function<TermVariable*(TermVariable*)> uf_find = [&](TermVariable* v) -> TermVariable* {
            auto it = eq_parent.find(v);
            if (it == eq_parent.end() || it->second == v) return v;
            return it->second = uf_find(it->second);
        };
        for (Term* lit : lits) {
            lit = strip_double_not(lit);
            if (lit && lit->is_application() && lit->as_app()->function()->name() == smtlib::EQUALS &&
                lit->as_app()->num_params() == 2) {
                Term* a = lit->as_app()->param(0);
                Term* b = lit->as_app()->param(1);
                if (a->is_variable() && b->is_variable()) {
                    TermVariable* ra = uf_find(a->as_var());
                    TermVariable* rb = uf_find(b->as_var());
                    if (ra != rb) eq_parent[ra] = rb;
                }
            }
        }

        // Detect modified arguments & collect intra-SCC affine transitions
        if (c.head.has_value()) {
            uint32_t h = c.head->rel_id;
            for (const RelApp& b : c.body) {
                if (infos[b.rel_id].is_cyclic && infos[b.rel_id].scc_id == infos[h].scc_id) {
                    AffineTransfer tf = extract_clause_affine_transfer(th, prob, c, b, nullptr);
                    if (b.rel_id == h) {
                        for (uint32_t i = 0; i < prob.rels[h].arity(); ++i) {
                            if (infos[h].arg_roles[i] == ArgRole::NonNumeric) continue;
                            auto it = tf.head_exprs.find(i);
                            bool unchanged = (c.head->args[i] == b.args[i]);
                            if (!unchanged && it != tf.head_exprs.end() &&
                                it->second.second.is_zero() && it->second.first.size() == 1 &&
                                it->second.first.begin()->first == i &&
                                it->second.first.begin()->second.is_one()) {
                                unchanged = true;
                            }
                            if (!unchanged) infos[h].arg_roles[i] = ArgRole::Modified;
                        }
                        auto d = extract_const_deltas(tf);
                        if (!d.empty()) infos[h].cycle_deltas.push_back(std::move(d));
                    } else {
                        // Multi-relation SCC clause: mark arg `i` unchanged if it equals some body arg
                        // via exact equality or transfer `h_i = 1 * b_k + 0`.
                        std::unordered_set<TermVariable*> body_reps;
                        for (Term* a : b.args) {
                            for (TermVariable* v : a->free_vars()) body_reps.insert(uf_find(v));
                        }
                        for (uint32_t i = 0; i < prob.rels[h].arity(); ++i) {
                            if (infos[h].arg_roles[i] == ArgRole::NonNumeric) continue;
                            bool unchanged = false;
                            auto it = tf.head_exprs.find(i);
                            if (it != tf.head_exprs.end() && it->second.second.is_zero() &&
                                it->second.first.size() == 1 &&
                                it->second.first.begin()->second.is_one()) {
                                unchanged = true;
                            } else if (c.head->args[i]->is_variable() &&
                                       body_reps.count(uf_find(c.head->args[i]->as_var()))) {
                                unchanged = true;
                            }
                            if (!unchanged) infos[h].arg_roles[i] = ArgRole::Modified;
                        }
                    }
                    if (!tf.head_exprs.empty() && scc_edges[b.rel_id].size() < 16) {
                        scc_edges[b.rel_id].push_back(SccEdge{h, std::move(tf)});
                    }
                }
            }
        }

        // Detect coupled argument pairs & triples appearing together in constraints or head updates
        auto record_coupled_for_app = [&](const RelApp& app) {
            uint32_t r = app.rel_id;
            std::unordered_map<TermVariable*, std::vector<uint32_t>> rep_to_args;
            for (uint32_t i = 0; i < app.args.size(); ++i) {
                if (!prob.rels[r].arg_sorts[i]->real_sort()->is_numeric_sort()) continue;
                for (TermVariable* v : app.args[i]->free_vars()) {
                    rep_to_args[uf_find(v)].push_back(i);
                }
            }
            // Also check args directly sharing a variable / equality class across app.args
            for (const auto& [rep, idxs] : rep_to_args) {
                if (idxs.size() >= 2 && idxs.size() <= 6) {
                    for (size_t x = 0; x < idxs.size(); ++x) {
                        for (size_t y = x + 1; y < idxs.size(); ++y) {
                            uint32_t a = std::min(idxs[x], idxs[y]);
                            uint32_t bb = std::max(idxs[x], idxs[y]);
                            if (a != bb && prob.rels[r].arg_sorts[a]->real_sort()->equals_sort(
                                               prob.rels[r].arg_sorts[bb]->real_sort())) {
                                coupled[r].emplace(a, bb);
                            }
                        }
                    }
                }
            }
            for (Term* lit : lits) {
                std::vector<uint32_t> touched;
                for (TermVariable* fv : lit->free_vars()) {
                    auto it = rep_to_args.find(uf_find(fv));
                    if (it != rep_to_args.end()) {
                        for (uint32_t idx : it->second) touched.push_back(idx);
                    }
                }
                std::sort(touched.begin(), touched.end());
                touched.erase(std::unique(touched.begin(), touched.end()), touched.end());
                for (size_t x = 0; x < touched.size(); ++x) {
                    for (size_t y = x + 1; y < touched.size(); ++y) {
                        if (prob.rels[r].arg_sorts[touched[x]]->real_sort()->equals_sort(
                                prob.rels[r].arg_sorts[touched[y]]->real_sort())) {
                            coupled[r].emplace(touched[x], touched[y]);
                        }
                    }
                }
                if (touched.size() >= 3 && touched.size() <= 6) {
                    for (size_t x = 0; x < touched.size(); ++x) {
                        for (size_t y = x + 1; y < touched.size(); ++y) {
                            for (size_t z = y + 1; z < touched.size(); ++z) {
                                Sort* sx = prob.rels[r].arg_sorts[touched[x]]->real_sort();
                                Sort* sy = prob.rels[r].arg_sorts[touched[y]]->real_sort();
                                Sort* sz = prob.rels[r].arg_sorts[touched[z]]->real_sort();
                                if (sx->equals_sort(sy) && sy->equals_sort(sz)) {
                                    coupled_triples[r].insert({touched[x], touched[y], touched[z]});
                                }
                            }
                        }
                    }
                }
            }
        };
        for (const RelApp& b : c.body) record_coupled_for_app(b);
        if (c.head.has_value()) record_coupled_for_app(*c.head);
    }

    // 3. Discover short elementary cycles (length 2..8) in multi-relation SCCs
    //    to capture multi-step loop deltas (e.g. q0->q1->q0, q4->q2->q4, s5->...->s5).
    for (uint32_t r = 0; r < n; ++r) {
        if (!infos[r].is_cyclic) continue;
        const uint32_t sid = infos[r].scc_id;
        if (scc_members[sid].size() <= 1 || scc_members[sid].size() > 24) continue;

        std::vector<bool> vis(n, false);
        uint32_t found_cycles = 0;
        std::function<void(uint32_t, uint32_t, const AffineTransfer&)> dfs_cyc =
            [&](uint32_t u, uint32_t depth, const AffineTransfer& acc) {
                if (depth >= 8 || found_cycles >= 4) return;
                for (const SccEdge& e : scc_edges[u]) {
                    if (infos[e.dst].scc_id != sid) continue;
                    AffineTransfer nxt = (depth == 0) ? e.tf : compose_transfers(acc, e.tf);
                    if (nxt.head_exprs.empty()) continue;
                    if (e.dst == r && depth >= 1) {
                        auto d = extract_const_deltas(nxt);
                        if (!d.empty()) {
                            for (const auto& [idx, dv] : d) {
                                if (infos[r].arg_roles[idx] != ArgRole::NonNumeric) {
                                    infos[r].arg_roles[idx] = ArgRole::Modified;
                                }
                            }
                            infos[r].cycle_deltas.push_back(std::move(d));
                            ++found_cycles;
                        }
                        continue;
                    }
                    if (e.dst != r && !vis[e.dst]) {
                        vis[e.dst] = true;
                        dfs_cyc(e.dst, depth + 1, nxt);
                        vis[e.dst] = false;
                    }
                }
            };
        AffineTransfer empty_tf;
        dfs_cyc(r, 0, empty_tf);
    }

    for (uint32_t r = 0; r < n; ++r) {
        infos[r].coupled_pairs.assign(coupled[r].begin(), coupled[r].end());
        infos[r].coupled_triples.assign(coupled_triples[r].begin(), coupled_triples[r].end());
    }
    return infos;
}

// =========================================================================
// AbstractionBuilder
// =========================================================================

std::vector<RelTemplates> AbstractionBuilder::build(const ChcProblem& prob,
                                                    const std::vector<RelLoopInfo>& loop_info) {
    auto karr_invs = KarrAffineAnalyzer::analyze(prob);
    return build(prob, loop_info, karr_invs);
}

std::vector<RelTemplates> AbstractionBuilder::build(
    const ChcProblem& prob,
    const std::vector<RelLoopInfo>& loop_info,
    const std::vector<RelAffineInvariant>& karr_invs) {
    Theory& th = *prob.th;
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelTemplates> out(n);

    // ---------------------------------------------------------------------
    // Global Phase: Mine multi-variable linear expressions from queries &
    // constraints (clearing constant integer `div` denominators like 2*D-E+F)
    // and propagate them across inter-relation call edges!
    // ---------------------------------------------------------------------
    using LinComb = std::vector<std::pair<uint32_t, Rational>>;
    std::vector<std::vector<LinComb>> mined_exprs(n);
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> mined_seen(n);
    std::vector<std::vector<Term*>> mined_bool_guards(n);

    auto add_mined_expr = [&](uint32_t r, const LinComb& lc) -> bool {
        if (r >= n || lc.size() < 2 || lc.size() > 4) return false;
        Term* t = build_canonical_linear_expr(th, prob.rels[r], lc, 16);
        if (!t) return false;
        if (mined_seen[r].insert(t).second && mined_exprs[r].size() < 16) {
            mined_exprs[r].push_back(lc);
            return true;
        }
        return false;
    };

    for (const HornClause& c : prob.clauses) {
        std::vector<Term*> conjs;
        flatten_conjunction(c.constraint, conjs);

        // Quick local var-to-var equality map inside clause
        std::unordered_map<TermVariable*, TermVariable*> eq_parent;
        std::function<TermVariable*(TermVariable*)> uf_find = [&](TermVariable* v) -> TermVariable* {
            auto it = eq_parent.find(v);
            if (it == eq_parent.end() || it->second == v) return v;
            return it->second = uf_find(it->second);
        };
        for (Term* lit : conjs) {
            lit = strip_double_not(lit);
            if (lit && lit->is_application() && lit->as_app()->function()->name() == smtlib::EQUALS &&
                lit->as_app()->num_params() == 2) {
                Term* a = lit->as_app()->param(0);
                Term* b = lit->as_app()->param(1);
                if (a->is_variable() && b->is_variable()) {
                    TermVariable* ra = uf_find(a->as_var());
                    TermVariable* rb = uf_find(b->as_var());
                    if (ra != rb) eq_parent[ra] = rb;
                }
            }
        }

        auto mine_from_app = [&](const RelApp& app, bool is_query_body) {
            uint32_t r = app.rel_id;
            std::unordered_map<TermVariable*, uint32_t> rep_to_arg;
            for (uint32_t i = 0; i < app.args.size(); ++i) {
                if (app.args[i]->is_variable()) {
                    TermVariable* rep = uf_find(app.args[i]->as_var());
                    if (!rep_to_arg.count(rep)) rep_to_arg[rep] = i;
                }
            }
            for (Term* lit : conjs) {
                Term* inner = strip_double_not(lit);
                bool neg = false;
                if (inner && inner->is_application() &&
                    inner->as_app()->function()->name() == smtlib::NOT &&
                    inner->as_app()->num_params() == 1) {
                    inner = inner->as_app()->param(0);
                    neg = true;
                }
                if (!inner || !inner->is_application() || inner->as_app()->num_params() != 2) continue;
                std::string_view fn = inner->as_app()->function()->name();
                if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ &&
                    fn != smtlib::GT && fn != smtlib::EQUALS) continue;
                Term* a = inner->as_app()->param(0);
                Term* b = inner->as_app()->param(1);
                if (!a->sort()->real_sort()->is_numeric_sort()) continue;

                // Mine equality guards from query clauses (e.g. `(= n1 n2)` in eq.smt2!)
                if (is_query_body && fn == smtlib::EQUALS && !neg &&
                    a->is_variable() && b->is_variable()) {
                    auto ia = rep_to_arg.find(uf_find(a->as_var()));
                    auto ib = rep_to_arg.find(uf_find(b->as_var()));
                    if (ia != rep_to_arg.end() && ib != rep_to_arg.end() && ia->second != ib->second) {
                        mined_bool_guards[r].push_back(
                            th.mk_eq(prob.rels[r].canonical_params[ia->second],
                                     prob.rels[r].canonical_params[ib->second]));
                    }
                }

                // Extract div-cleared affine expression for `a - b`
                SMTAffineTerm aa, ab;
                int64_t sa = 1, sb = 1;
                if (!extract_div_cleared_affine(a, aa, sa) ||
                    !extract_div_cleared_affine(b, ab, sb)) continue;
                int64_t s_lcm = std::lcm(sa, sb);
                if (s_lcm > 16) continue;
                aa.mul(Rational::value_of(s_lcm / sa));
                ab.mul(Rational::value_of(s_lcm / sb));
                aa.add(Rational::mone(), ab);

                LinComb lc;
                bool all_mapped = true;
                for (const auto& e : aa.summands()) {
                    auto it = rep_to_arg.find(uf_find(e.key->as_var()));
                    if (it == rep_to_arg.end()) { all_mapped = false; break; }
                    lc.emplace_back(it->second, e.value);
                }
                if (all_mapped && lc.size() >= 2 && lc.size() <= 4) {
                    add_mined_expr(r, lc);
                }
            }
        };

        for (const RelApp& b : c.body) mine_from_app(b, c.is_query());
        if (c.head.has_value()) mine_from_app(*c.head, false);
    }

    // Precompute inter-relation affine transfers once for multi-hop backward propagation
    struct PropEdge {
        uint32_t head_rel = 0;
        uint32_t body_rel = 0;
        AffineTransfer tf;
    };
    std::vector<PropEdge> prop_edges;
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value()) continue;
        uint32_t h = c.head->rel_id;
        for (const RelApp& b : c.body) {
            if (b.rel_id == h) continue;
            AffineTransfer tf = extract_clause_affine_transfer(th, prob, c, b, &karr_invs);
            if (!tf.head_exprs.empty()) {
                prop_edges.push_back(PropEdge{h, b.rel_id, std::move(tf)});
            }
        }
    }

    // Backward propagation of mined multi-variable linear expressions across clauses (up to 4 hops)
    // e.g. `2*D - E + F` on `main_q2` -> `2*D - C + B` on `palindrome_q4` -> `2*H - B + C` on `palindrome_q2`!
    for (int hop = 0; hop < 4; ++hop) {
        bool changed = false;
        for (const PropEdge& pe : prop_edges) {
            if (mined_exprs[pe.head_rel].empty()) continue;
            for (const LinComb& hlc : mined_exprs[pe.head_rel]) {
                std::map<uint32_t, Rational> blc_map;
                bool ok = true;
                for (const auto& [hidx, coeff] : hlc) {
                    auto it = pe.tf.head_exprs.find(hidx);
                    if (it == pe.tf.head_exprs.end()) { ok = false; break; }
                    for (const auto& [bidx, bcoeff] : it->second.first) {
                        Rational term = coeff.mul(bcoeff);
                        auto bit = blc_map.find(bidx);
                        if (bit == blc_map.end()) blc_map.emplace(bidx, term);
                        else {
                            bit->second = bit->second.add(term);
                            if (bit->second.is_zero()) blc_map.erase(bit);
                        }
                    }
                }
                if (ok && blc_map.size() >= 2 && blc_map.size() <= 4) {
                    LinComb blc(blc_map.begin(), blc_map.end());
                    if (add_mined_expr(pe.body_rel, blc)) changed = true;
                }
            }
        }
        if (!changed) break;
    }

    // ---------------------------------------------------------------------
    // Per-Relation Template Construction & Loop-Invariant Scoring
    // ---------------------------------------------------------------------
    for (uint32_t r = 0; r < n; ++r) {
        const RelSym& rs = prob.rels[r];
        const RelLoopInfo& li = loop_info[r];
        RelTemplates& rt = out[r];

        std::vector<uint32_t> num_args;
        for (uint32_t i = 0; i < rs.arity(); ++i) {
            Sort* s = rs.arg_sorts[i]->real_sort();
            TermVariable* p = rs.canonical_params[i];
            if (s->is_numeric_sort()) {
                num_args.push_back(i);
            } else if (s->is_bool_sort()) {
                rt.boolean.push_back(BoolTemplate{p, 1u});
                rt.boolean.push_back(BoolTemplate{th.mk_not(p), 1u});
            } else if (s->is_datatype_sort()) {
                SortSymbol* dsym = s->symbol();
                if (dsym->dt_constructors().size() >= 2 && dsym->dt_constructors().size() <= 6) {
                    for (const auto& ctor : dsym->dt_constructors()) {
                        FunctionSymbol* tf = th.instantiate_dt_tester(dsym, ctor.name, s);
                        Term* tt = th.term(tf, p);
                        rt.boolean.push_back(BoolTemplate{tt, 1u});
                        rt.boolean.push_back(BoolTemplate{th.mk_not(tt), 1u});
                    }
                }
            }
        }

        // Collect self-loop clauses & extract positive/negative guard signs on loop variables
        struct SelfLoopRec {
            const HornClause* c = nullptr;
            const RelApp* b = nullptr;
            std::unordered_set<TermVariable*> pos_vars; // vars known > 0 in guard
            std::unordered_set<TermVariable*> neg_vars; // vars known < 0 in guard
        };
        std::vector<SelfLoopRec> self_loops;
        if (li.is_cyclic) {
            for (const HornClause& c : prob.clauses) {
                if (!c.head.has_value() || c.head->rel_id != r) continue;
                for (const RelApp& b : c.body) {
                    if (b.rel_id != r) continue;
                    SelfLoopRec rec;
                    rec.c = &c;
                    rec.b = &b;
                    std::vector<Term*> conjs;
                    flatten_conjunction(c.constraint, conjs);
                    for (Term* lit : conjs) {
                        lit = strip_double_not(lit);
                        if (!lit || !lit->is_application()) continue;
                        auto* app = lit->as_app();
                        std::string_view fn = app->function()->name();
                        auto ps = app->parameters();
                        if (fn == smtlib::NOT && ps.size() == 1 && ps[0]->is_application()) {
                            auto* iapp = ps[0]->as_app();
                            std::string_view ifn = iapp->function()->name();
                            auto ips = iapp->parameters();
                            if (ips.size() == 2) {
                                Rational rv;
                                if (ifn == smtlib::LEQ && ips[0]->is_variable() &&
                                    is_const_rational_term(ips[1], rv) && rv >= Rational::zero()) {
                                    rec.pos_vars.insert(ips[0]->as_var());
                                } else if (ifn == smtlib::GEQ && ips[0]->is_variable() &&
                                           is_const_rational_term(ips[1], rv) && rv <= Rational::zero()) {
                                    rec.neg_vars.insert(ips[0]->as_var());
                                }
                            }
                        } else if (ps.size() == 2) {
                            Rational rv;
                            if (fn == smtlib::GT && ps[0]->is_variable() &&
                                is_const_rational_term(ps[1], rv) && rv >= Rational::zero()) {
                                rec.pos_vars.insert(ps[0]->as_var());
                            } else if (fn == smtlib::GEQ && ps[0]->is_variable() &&
                                       is_const_rational_term(ps[1], rv) && rv > Rational::zero()) {
                                rec.pos_vars.insert(ps[0]->as_var());
                            } else if (fn == smtlib::LT && ps[0]->is_variable() &&
                                       is_const_rational_term(ps[1], rv) && rv <= Rational::zero()) {
                                rec.neg_vars.insert(ps[0]->as_var());
                            } else if (fn == smtlib::LEQ && ps[0]->is_variable() &&
                                       is_const_rational_term(ps[1], rv) && rv < Rational::zero()) {
                                rec.neg_vars.insert(ps[0]->as_var());
                            }
                        }
                    }
                    self_loops.push_back(std::move(rec));
                }
            }
        }

        // Map canonical_param -> arg index for cycle-delta evaluation
        std::unordered_map<TermVariable*, uint32_t> param_to_idx;
        for (uint32_t i = 0; i < rs.arity(); ++i) param_to_idx[rs.canonical_params[i]] = i;

        // Drift classification:
        //   0 = strictly invariant across all observed self-loops & elementary cycles
        //   1 = undetermined / conditionally invariant (e.g. delta = n1 - n2)
        //   2 = strictly drifting by a non-zero constant or strictly-signed guard variable
        auto classify_drift = [&](Term* expr) -> int {
            if (!li.is_cyclic || !expr) return 1;
            SMTAffineTerm ea = SMTAffineTerm::from_term(expr);
            bool saw_any_cycle = false;
            bool all_zero_delta = true;

            // Check elementary SCC cycle deltas
            for (const auto& dvec : li.cycle_deltas) {
                saw_any_cycle = true;
                std::unordered_map<uint32_t, Rational> dmap(dvec.begin(), dvec.end());
                Rational total_delta = Rational::zero();
                bool all_known = true;
                for (const auto& e : ea.summands()) {
                    if (!e.key->is_variable()) { all_known = false; break; }
                    auto pit = param_to_idx.find(e.key->as_var());
                    if (pit == param_to_idx.end()) { all_known = false; break; }
                    auto dit = dmap.find(pit->second);
                    if (dit != dmap.end()) {
                        total_delta = total_delta.add(e.value.mul(dit->second));
                    } else if (li.arg_roles[pit->second] == ArgRole::Modified) {
                        all_known = false;
                        break;
                    }
                }
                if (all_known) {
                    if (!total_delta.is_zero()) return 2;
                } else {
                    all_zero_delta = false;
                }
            }

            // Check direct self-loops (including guard-signed symbolic drift!)
            Sort* s = expr->sort()->real_sort();
            Sort* s2[2] = {s, s};
            for (const SelfLoopRec& sl : self_loops) {
                saw_any_cycle = true;
                std::unordered_map<TermVariable*, Term*> hsub, bsub;
                for (uint32_t k = 0; k < rs.arity(); ++k) {
                    hsub[rs.canonical_params[k]] = sl.c->head->args[k];
                    bsub[rs.canonical_params[k]] = sl.b->args[k];
                }
                Term* he = substitute_term(th, expr, hsub);
                Term* be = substitute_term(th, expr, bsub);
                Term* diff = th.term(th.get_function(smtlib::MINUS, s2), he, be);
                SMTAffineTerm aff = SMTAffineTerm::from_term(diff);
                if (aff.is_constant()) {
                    if (!aff.constant().is_zero()) return 2;
                    continue;
                }
                all_zero_delta = false;
                // Check single-variable strictly-signed drift (e.g. delta = +n1 with n1 > 0 -> drifts!)
                if (aff.num_summands() == 1 && aff.constant().is_zero()) {
                    const auto& only = *aff.summands().begin();
                    if (only.key->is_variable()) {
                        TermVariable* dv = only.key->as_var();
                        if (sl.pos_vars.count(dv) || sl.neg_vars.count(dv)) {
                            return 2;
                        }
                    }
                }
            }

            if (saw_any_cycle && all_zero_delta) return 0;
            return 1;
        };

        // Deduplicated numeric template insertion with priority-aware cost update
        constexpr size_t kMaxNumericTemplates = 48;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> seen_num_idx;
        auto add_num = [&](Term* expr, uint32_t cost, bool want_u = true, bool want_l = true) {
            if (!expr || !expr->sort()->real_sort()->is_numeric_sort()) return;
            expr = simplify_chc_term(th, expr);
            if (!expr || expr->is_constant()) return;
            if (auto it = seen_num_idx.find(expr); it != seen_num_idx.end()) {
                rt.numeric[it->second].cost = std::min(rt.numeric[it->second].cost, cost);
                rt.numeric[it->second].want_upper |= want_u;
                rt.numeric[it->second].want_lower |= want_l;
                return;
            }
            if (rt.numeric.size() >= kMaxNumericTemplates) return;
            seen_num_idx[expr] = rt.numeric.size();
            rt.numeric.push_back(NumericTemplate{expr, cost, want_u, want_l});
        };

        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_bool;
        auto add_bool = [&](Term* pred, uint32_t cost) {
            if (!pred) return;
            pred = simplify_chc_term(th, pred);
            if (!pred || pred == th.true_term() || pred == th.false_term()) return;
            if (seen_bool.insert(pred).second) {
                rt.boolean.push_back(BoolTemplate{pred, cost});
            }
        };

        // -----------------------------------------------------------------
        // Priority 1: Karr Affine Equality Invariants (cost 1!)
        // -----------------------------------------------------------------
        if (r < karr_invs.size() && karr_invs[r].reachable) {
            size_t karr_added = 0;
            for (const AffineEquality& eq : karr_invs[r].equalities) {
                if (karr_added >= 12) break;
                add_bool(eq.formula, 1u);
                if (eq.arg_indices.size() >= 2 && eq.lhs_expr) {
                    add_num(eq.lhs_expr, 1u, true, true);
                }
                ++karr_added;
            }
        }

        // -----------------------------------------------------------------
        // Priority 2: Mined & Propagated Multi-Variable Linear Expressions
        //             (e.g. `2*D - E + F` on palindrome, cost 1 if non-drifting!)
        // -----------------------------------------------------------------
        for (const LinComb& lc : mined_exprs[r]) {
            Term* expr = build_canonical_linear_expr(th, rs, lc, 16);
            if (!expr) continue;
            int drift = classify_drift(expr);
            uint32_t cost = (drift == 2) ? 3u : 1u;
            add_num(expr, cost, true, true);
        }
        for (Term* gb : mined_bool_guards[r]) {
            add_bool(gb, 1u);
        }

        // -----------------------------------------------------------------
        // Priority 3: Exact Step-Delta Kernel Templates (2-var AND 3-var!)
        //             from BOTH direct self-loops and multi-relation SCC cycles
        // -----------------------------------------------------------------
        if (li.is_cyclic) {
            // Combine cycle_deltas with direct self-loop constant deltas
            std::vector<std::vector<std::pair<uint32_t, Rational>>> all_deltas = li.cycle_deltas;
            for (const SelfLoopRec& sl : self_loops) {
                std::vector<std::pair<uint32_t, Rational>> ds;
                for (uint32_t idx : num_args) {
                    Sort* s = rs.arg_sorts[idx]->real_sort();
                    Sort* s2[2] = {s, s};
                    Term* dterm = th.term(th.get_function(smtlib::MINUS, s2),
                                          sl.c->head->args[idx], sl.b->args[idx]);
                    SMTAffineTerm aff = SMTAffineTerm::from_term(dterm);
                    if (aff.is_constant() && !aff.constant().is_zero()) {
                        ds.emplace_back(idx, aff.constant());
                    }
                }
                if (ds.size() >= 2) all_deltas.push_back(std::move(ds));
            }

            // 3a. 2-variable step-delta ratios (dy*x - dx*y = 0 along cycle)
            for (const auto& ds : all_deltas) {
                for (size_t a = 0; a < ds.size(); ++a) {
                    for (size_t b = a + 1; b < ds.size(); ++b) {
                        uint32_t i = ds[a].first, j = ds[b].first;
                        if (!rs.arg_sorts[i]->real_sort()->equals_sort(
                                rs.arg_sorts[j]->real_sort())) continue;
                        Rational dx = ds[a].second, dy = ds[b].second;
                        Term* expr = build_canonical_linear_expr(
                            th, rs, {{i, dy}, {j, dx.negate()}}, 64);
                        if (expr) {
                            uint32_t cost = (classify_drift(expr) == 2) ? 3u : 1u;
                            add_num(expr, cost, true, true);
                        }
                    }
                }

                // 3b. 3-variable exact step-delta kernel combinations:
                //     c_i * dx + c_j * dy + c_k * dz == 0 with |c| in {1, 2}
                //     (e.g. (-1, +1, +1) -> x - y + 2*z as in palindrome!)
                if (ds.size() >= 3 && ds.size() <= 8) {
                    constexpr int kCoeffs[] = {-2, -1, 1, 2};
                    for (size_t a = 0; a < ds.size(); ++a) {
                        for (size_t b = a + 1; b < ds.size(); ++b) {
                            for (size_t c = b + 1; c < ds.size(); ++c) {
                                uint32_t i = ds[a].first, j = ds[b].first, k = ds[c].first;
                                Sort* si = rs.arg_sorts[i]->real_sort();
                                if (!si->equals_sort(rs.arg_sorts[j]->real_sort()) ||
                                    !si->equals_sort(rs.arg_sorts[k]->real_sort())) continue;
                                const Rational& dx = ds[a].second;
                                const Rational& dy = ds[b].second;
                                const Rational& dz = ds[c].second;
                                for (int ci : {1, 2}) {
                                    for (int cj : kCoeffs) {
                                        for (int ck : kCoeffs) {
                                            if (std::gcd(std::gcd(ci, std::abs(cj)), std::abs(ck)) != 1) continue;
                                            Rational sum = dx.mul(Rational::value_of(ci))
                                                               .add(dy.mul(Rational::value_of(cj)))
                                                               .add(dz.mul(Rational::value_of(ck)));
                                            if (!sum.is_zero()) continue;
                                            Term* expr = build_canonical_linear_expr(
                                                th, rs,
                                                {{i, Rational::value_of(ci)},
                                                 {j, Rational::value_of(cj)},
                                                 {k, Rational::value_of(ck)}},
                                                4);
                                            if (expr) {
                                                uint32_t cost = (classify_drift(expr) == 2) ? 3u : 1u;
                                                add_num(expr, cost, true, true);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Identify active numeric arguments (Modified or coupled) so high-arity relations
        // (like 38-arg NTS benchmarks) never starve relational templates!
        std::vector<uint32_t> active_args;
        {
            std::unordered_set<uint32_t> act_set;
            for (uint32_t idx : num_args) {
                if (li.arg_roles[idx] == ArgRole::Modified) act_set.insert(idx);
            }
            for (const auto& [i, j] : li.coupled_pairs) {
                act_set.insert(i);
                act_set.insert(j);
            }
            for (const auto& t3 : li.coupled_triples) {
                act_set.insert(t3[0]);
                act_set.insert(t3[1]);
                act_set.insert(t3[2]);
            }
            if (act_set.empty() && num_args.size() <= 8) {
                active_args = num_args;
            } else {
                active_args.assign(act_set.begin(), act_set.end());
                std::sort(active_args.begin(), active_args.end());
            }
        }

        // -----------------------------------------------------------------
        // Priority 4: 2-Variable Octagons (`x - y`, `x + y`) over coupled
        //             and active cyclic pairs (prioritizing non-drifting!)
        // -----------------------------------------------------------------
        auto add_octagon = [&](uint32_t i, uint32_t j, uint32_t base_cost, bool include_sum) {
            if (i == j) return;
            if (i > j) std::swap(i, j);
            if (!rs.arg_sorts[i]->real_sort()->equals_sort(rs.arg_sorts[j]->real_sort())) return;
            add_bool(th.mk_eq(rs.canonical_params[i], rs.canonical_params[j]), base_cost);
            Term* diff = build_canonical_linear_expr(
                th, rs, {{i, Rational::one()}, {j, Rational::mone()}}, 4);
            if (diff) {
                int drift = classify_drift(diff);
                uint32_t c = (drift == 2) ? 3u : ((drift == 0) ? 1u : base_cost);
                add_num(diff, c, true, true);
            }
            if (include_sum) {
                Term* sum = build_canonical_linear_expr(
                    th, rs, {{i, Rational::one()}, {j, Rational::one()}}, 4);
                if (sum) {
                    int drift = classify_drift(sum);
                    uint32_t c = (drift == 2) ? 3u : ((drift == 0) ? 1u : (base_cost + 1u));
                    add_num(sum, c, true, true);
                }
            }
        };

        for (const auto& [i, j] : li.coupled_pairs) {
            add_octagon(i, j, 1u, true);
        }
        if (li.is_cyclic && active_args.size() <= 14) {
            for (size_t a = 0; a < active_args.size(); ++a) {
                for (size_t b = a + 1; b < active_args.size(); ++b) {
                    uint32_t i = active_args[a], j = active_args[b];
                    bool inv_mod = (li.arg_roles[i] == ArgRole::Modified ||
                                    li.arg_roles[j] == ArgRole::Modified);
                    add_octagon(i, j, inv_mod ? 1u : 2u, active_args.size() <= 6);
                }
            }
        }

        // -----------------------------------------------------------------
        // Priority 5: 3-Variable Relational Linear Templates
        //             (`x + y - z`, `x - y + z`, `x - y - z`, and `x + y + z`)
        //             over coupled triples & active cyclic triples!
        //             (Handles `r1 + s2 - r2` in eq.smt2, `x + y - z`, etc.!)
        // -----------------------------------------------------------------
        auto add_triple_templates = [&](uint32_t i, uint32_t j, uint32_t k, bool include_all_plus) {
            Sort* si = rs.arg_sorts[i]->real_sort();
            if (!si->equals_sort(rs.arg_sorts[j]->real_sort()) ||
                !si->equals_sort(rs.arg_sorts[k]->real_sort())) return;

            // Canonical sign triples with leading coeff +1:
            //   (1,  1, -1) -> x + y - z
            //   (1, -1,  1) -> x - y + z
            //   (1, -1, -1) -> x - y - z  (equivalent to y + z - x)
            //   (1,  1,  1) -> x + y + z  (optional)
            std::vector<std::array<int, 3>> patterns = {
                {1, 1, -1},
                {1, -1, 1},
                {1, -1, -1},
            };
            if (include_all_plus) patterns.push_back({1, 1, 1});

            for (const auto& pat : patterns) {
                Term* expr = build_canonical_linear_expr(
                    th, rs,
                    {{i, Rational::value_of(pat[0])},
                     {j, Rational::value_of(pat[1])},
                     {k, Rational::value_of(pat[2])}},
                    4);
                if (!expr) continue;
                int drift = classify_drift(expr);
                if (drift == 2) continue; // Skip strictly-drifting 3-var combinations to stay lean!
                uint32_t cost = (drift == 0) ? 1u : 2u;
                add_num(expr, cost, true, true);
            }
        };

        // 5a. Coupled triples (always prioritized!)
        size_t triples_tried = 0;
        for (const auto& t3 : li.coupled_triples) {
            if (triples_tried >= 10) break;
            add_triple_templates(t3[0], t3[1], t3[2], false);
            ++triples_tried;
        }

        // 5b. Active cyclic triples (e.g. `REC_g_g` in eq.smt2 has 5 numeric args -> active={0..4}!)
        if (li.is_cyclic) {
            const auto& cand_args = (active_args.size() >= 3 && active_args.size() <= 6)
                                        ? active_args
                                        : ((num_args.size() >= 3 && num_args.size() <= 6)
                                               ? num_args
                                               : std::vector<uint32_t>{});
            if (cand_args.size() >= 3) {
                for (size_t a = 0; a < cand_args.size() && rt.numeric.size() + 6 < kMaxNumericTemplates; ++a) {
                    for (size_t b = a + 1; b < cand_args.size() && rt.numeric.size() + 6 < kMaxNumericTemplates; ++b) {
                        for (size_t c = b + 1; c < cand_args.size() && rt.numeric.size() + 6 < kMaxNumericTemplates; ++c) {
                            uint32_t i = cand_args[a], j = cand_args[b], k = cand_args[c];
                            // Require at least one Modified arg in the triple
                            if (li.arg_roles[i] != ArgRole::Modified &&
                                li.arg_roles[j] != ArgRole::Modified &&
                                li.arg_roles[k] != ArgRole::Modified) continue;
                            add_triple_templates(i, j, k, cand_args.size() <= 4);
                        }
                    }
                }
            }
        }

        // -----------------------------------------------------------------
        // Priority 6: Single-Variable Numeric Templates
        //             (Unchanged = cost 1, Modified = cost 4, strictly-drifting = cost 5!)
        // -----------------------------------------------------------------
        // Always include active args first, then remaining unchanged args up to cap
        for (uint32_t idx : active_args) {
            TermVariable* p = rs.canonical_params[idx];
            uint32_t c = 1u;
            if (li.is_cyclic && li.arg_roles[idx] == ArgRole::Modified) {
                c = (classify_drift(p) == 2) ? 5u : 4u;
            }
            add_num(p, c, true, true);
        }
        for (uint32_t idx : num_args) {
            TermVariable* p = rs.canonical_params[idx];
            uint32_t c = 1u;
            if (li.is_cyclic && li.arg_roles[idx] == ArgRole::Modified) {
                c = (classify_drift(p) == 2) ? 5u : 4u;
            }
            add_num(p, c, true, true);
        }

        // -----------------------------------------------------------------
        // Priority 7: Modular / Parity & Scaling-Sign Boolean Templates
        //             for Numeric Self-Loops
        // -----------------------------------------------------------------
        if (!self_loops.empty()) {
            // 7a. Strict sign templates `(> p 0)`, `(< p 0)` for positive-scaling loops
            //     (e.g. `x' = x / 2` or `x' = 2 * x` over Real/Int)!
            for (uint32_t idx : num_args) {
                Sort* s = rs.arg_sorts[idx]->real_sort();
                Sort* s2[2] = {s, s};
                bool has_pos_scale = false;
                for (const SelfLoopRec& sl : self_loops) {
                    Term* ha = sl.c->head->args[idx];
                    Term* ba = sl.b->args[idx];
                    if (!ba->is_variable()) continue;
                    SMTAffineTerm haff = SMTAffineTerm::from_term(ha);
                    if (haff.constant().is_zero() && haff.num_summands() == 1) {
                        const auto& only = *haff.summands().begin();
                        if (only.key == ba && only.value > Rational::zero() && !only.value.is_one()) {
                            has_pos_scale = true;
                            break;
                        }
                    }
                }
                if (has_pos_scale) {
                    Term* p = rs.canonical_params[idx];
                    Term* z = th.constant(Rational::zero(), s);
                    add_bool(th.term(th.get_function(smtlib::GT, s2), p, z), 1u);
                    add_bool(th.term(th.get_function(smtlib::LT, s2), p, z), 1u);
                }
            }

            // 7b. Modular / parity templates for Int self-loops stepping by even/constant stride
            Sort* int_s = th.int_sort();
            Sort* i2[2] = {int_s, int_s};
            for (uint32_t idx : num_args) {
                if (!rs.arg_sorts[idx]->real_sort()->is_int_sort()) continue;
                int64_t step_gcd = 0;
                bool found_step = false;
                for (const SelfLoopRec& sl : self_loops) {
                    Term* ha = sl.c->head->args[idx];
                    Term* ba = sl.b->args[idx];
                    Term* dterm = th.term(th.get_function(smtlib::MINUS, i2), ha, ba);
                    SMTAffineTerm aff = SMTAffineTerm::from_term(dterm);
                    if (aff.is_constant() && aff.constant().is_integral() && !aff.constant().is_zero() &&
                        aff.constant().numerator().fits_i64_abs_safe()) {
                        int64_t d = std::abs(aff.constant().numerator().to_i64());
                        step_gcd = found_step ? std::gcd(step_gcd, d) : d;
                        found_step = true;
                        continue;
                    }
                    // BV-encoded flat ITE implication `(=> cond (= ha (+ ba k)))` in c->constraint
                    if (ha->is_variable() && ba->is_variable()) {
                        std::vector<Term*> conjs;
                        flatten_conjunction(sl.c->constraint, conjs);
                        for (Term* cj : conjs) {
                            Term* eq = cj;
                            if (cj->is_application() && cj->as_app()->function()->name() == smtlib::IMPLIES &&
                                cj->as_app()->num_params() == 2) {
                                eq = cj->as_app()->param(1);
                            }
                            if (eq->is_application() && eq->as_app()->function()->name() == smtlib::EQUALS &&
                                eq->as_app()->num_params() == 2 &&
                                (eq->as_app()->param(0) == ha || eq->as_app()->param(1) == ha)) {
                                Term* rhs = (eq->as_app()->param(0) == ha) ? eq->as_app()->param(1) : eq->as_app()->param(0);
                                Term* dt2 = th.term(th.get_function(smtlib::MINUS, i2), rhs, ba);
                                SMTAffineTerm aff2 = SMTAffineTerm::from_term(dt2);
                                if (aff2.is_constant() && aff2.constant().is_integral() &&
                                    !aff2.constant().is_zero() && aff2.constant().numerator().fits_i64_abs_safe()) {
                                    int64_t d = std::abs(aff2.constant().numerator().to_i64());
                                    step_gcd = found_step ? std::gcd(step_gcd, d) : d;
                                    found_step = true;
                                }
                            }
                        }
                    }
                }
                if (found_step && step_gcd >= 2) {
                    int64_t mod_k = (step_gcd <= 8) ? step_gcd : ((step_gcd % 2 == 0) ? 2 : 0);
                    if (mod_k >= 2) {
                        Term* mterm = th.term(th.get_function(smtlib::MOD, i2),
                                              rs.canonical_params[idx], th.numeral(mod_k, int_s));
                        for (int64_t rem = 0; rem < mod_k; ++rem) {
                            add_bool(th.mk_eq(mterm, th.numeral(rem, int_s)), 1u);
                        }
                    }
                }
            }
        }

        // -----------------------------------------------------------------
        // Priority 8: Pairwise Equality Boolean Templates (works for high arity
        //             via coupled/active pairs, not only arity <= 8!)
        // -----------------------------------------------------------------
        auto add_pair_eq = [&](uint32_t i, uint32_t j) {
            if (i == j) return;
            if (i > j) std::swap(i, j);
            if (!rs.arg_sorts[i]->real_sort()->equals_sort(rs.arg_sorts[j]->real_sort())) return;
            uint32_t eq_cost = 1u;
            if (li.is_cyclic && rs.arg_sorts[i]->real_sort()->is_numeric_sort()) {
                Term* d = build_canonical_linear_expr(
                    th, rs, {{i, Rational::one()}, {j, Rational::mone()}}, 4);
                if (d && classify_drift(d) == 2) eq_cost = 3u;
            }
            add_bool(th.mk_eq(rs.canonical_params[i], rs.canonical_params[j]), eq_cost);
        };

        for (const auto& [i, j] : li.coupled_pairs) add_pair_eq(i, j);
        if (rs.arity() <= 8) {
            for (uint32_t i = 0; i < rs.arity(); ++i) {
                for (uint32_t j = i + 1; j < rs.arity(); ++j) {
                    add_pair_eq(i, j);
                }
            }
        } else if (active_args.size() <= 10) {
            for (size_t a = 0; a < active_args.size(); ++a) {
                for (size_t b = a + 1; b < active_args.size(); ++b) {
                    add_pair_eq(active_args[a], active_args[b]);
                }
            }
        }

        // Sort numeric templates by ascending cost (so low-cost loop invariants come first)
        std::stable_sort(rt.numeric.begin(), rt.numeric.end(),
                         [](const NumericTemplate& a, const NumericTemplate& b) {
                             return a.cost < b.cost;
                         });
    }

    return out;
}

} // namespace helix::chc
