#include "proof/alethe_proof_internal.hpp"
#include "logic/bigint.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cctype>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace helix::alethe_detail {

Term* unwrap_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

Term* strip_neg(Term* t, bool& is_neg) {
    t = unwrap_annot(t);
    is_neg = false;
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        is_neg = !is_neg;
        t = unwrap_annot(t->as_app()->param(0));
    }
    return t;
}

Term* norm_lit(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.mk_eq(b, a);
    }
    return neg ? th.term(th.not_fun(), atom) : atom;
}

Term* neg_norm_lit(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.mk_eq(b, a);
    }
    return neg ? atom : th.term(th.not_fun(), atom);
}

std::vector<Term*> extract_raw_clause_lits(Theory& th, Term* ct) {
    ct = unwrap_annot(ct);
    if (!ct || ct == th.false_term()) return {};
    std::vector<Term*> out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) {
            out.push_back(unwrap_annot(p));
        }
        return out;
    }
    out.push_back(ct);
    return out;
}

std::vector<Term*> extract_clause_lits(Theory& th, Term* ct) {
    ct = unwrap_annot(ct);
    if (!ct || ct == th.false_term()) return {};
    std::vector<Term*> out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) {
            out.push_back(norm_lit(th, p));
        }
        return out;
    }
    out.push_back(norm_lit(th, ct));
    return out;
}

bool is_eq_pair(Term* t, Term*& a, Term*& b) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
        t->as_app()->num_params() == 2) {
        a = t->as_app()->param(0);
        b = t->as_app()->param(1);
        return true;
    }
    return false;
}

Term* raw_eq(Theory& th, Term* a, Term* b) {
    // Preserve explicit `(= a a)` without simplifying to `true` (required for `eq_reflexive`
    // and Carcara 1.1.0 `eq_congruent` / `eq_symm` premises).
    if (a == b) return th.term(th.get_equals_fun(a->sort()->real_sort()), a, b);
    return th.mk_eq(a, b);
}

bool is_app_named(Term* t, std::string_view name) {
    t = unwrap_annot(t);
    return t && t->is_application() && t->as_app()->function()->name() == name;
}

std::string fmt_alethe_rational(const Rational& r) {
    if (r.is_integral()) {
        BigInt n = r.numerator();
        if (n.is_negative()) return "(- " + (-n).to_string() + ")";
        return n.to_string();
    }
    BigInt n = r.numerator();
    BigInt d = r.denominator();
    if (d.is_negative()) { n = -n; d = -d; }
    if (n.is_negative()) return "(- (/ " + (-n).to_string() + " " + d.to_string() + "))";
    return "(/ " + n.to_string() + " " + d.to_string() + ")";
}

std::vector<Rational> parse_coeff_list(std::string_view s) {
    std::vector<Rational> out;
    size_t start = 0;
    while (start <= s.size()) {
        size_t comma = s.find(',', start);
        std::string_view tok = (comma == std::string_view::npos)
            ? s.substr(start) : s.substr(start, comma - start);
        if (!tok.empty()) out.push_back(Rational::from_string(tok));
        if (comma == std::string_view::npos) break;
        start = comma + 1;
    }
    return out;
}

bool negated_arith_lit_to_affine_ex(Term* lit_term, SMTAffineTerm& out_aff,
                                    bool& out_strict, bool& out_is_eq,
                                    bool allow_int_tighten) {
    bool is_neg = false;
    Term* atom = strip_neg(lit_term, is_neg);
    out_strict = false;
    out_is_eq = false;
    if (!atom || !atom->is_application()) return false;
    auto* a = atom->as_app();
    if (a->num_params() != 2) return false;
    Term* lhs = a->param(0);
    Term* rhs = a->param(1);
    if (!lhs->sort()->is_numeric_sort() || !rhs->sort()->is_numeric_sort()) return false;
    std::string_view fn = a->function()->name();
    bool eff_pos = is_neg;
    SMTAffineTerm la = SMTAffineTerm::from_term(lhs);
    SMTAffineTerm ra = SMTAffineTerm::from_term(rhs);
    auto is_int_affine = [](const SMTAffineTerm& t) -> bool {
        if (!t.constant().is_integral()) return false;
        for (const auto& ent : t.summands()) {
            if (!ent.key || !ent.key->sort()->real_sort()->is_int_sort() || !ent.value.is_integral()) {
                return false;
            }
        }
        return true;
    };
    bool is_int = allow_int_tighten &&
                  lhs->sort()->real_sort()->is_int_sort() && rhs->sort()->real_sort()->is_int_sort() &&
                  is_int_affine(la) && is_int_affine(ra);
    if (fn == smtlib::EQUALS) {
        if (!eff_pos) return false;
        out_is_eq = true;
        out_aff = la;
        out_aff.add(Rational::mone(), ra);
        return true;
    }
    if (fn == smtlib::LEQ) {
        if (eff_pos) { out_aff = la; out_aff.add(Rational::mone(), ra); }
        else {
            out_aff = ra; out_aff.add(Rational::mone(), la);
            if (is_int) out_aff.add(Rational::one());
            else out_strict = true;
        }
        return true;
    }
    if (fn == smtlib::LT) {
        if (eff_pos) {
            out_aff = la; out_aff.add(Rational::mone(), ra);
            if (is_int) out_aff.add(Rational::one());
            else out_strict = true;
        } else { out_aff = ra; out_aff.add(Rational::mone(), la); }
        return true;
    }
    if (fn == smtlib::GEQ) {
        if (eff_pos) { out_aff = ra; out_aff.add(Rational::mone(), la); }
        else {
            out_aff = la; out_aff.add(Rational::mone(), ra);
            if (is_int) out_aff.add(Rational::one());
            else out_strict = true;
        }
        return true;
    }
    if (fn == smtlib::GT) {
        if (eff_pos) {
            out_aff = ra; out_aff.add(Rational::mone(), la);
            if (is_int) out_aff.add(Rational::one());
            else out_strict = true;
        } else { out_aff = la; out_aff.add(Rational::mone(), ra); }
        return true;
    }
    return false;
}

bool negated_arith_lit_to_affine(Term* lit_term, SMTAffineTerm& out_aff,
                                 bool& out_strict, bool& out_is_eq) {
    return negated_arith_lit_to_affine_ex(lit_term, out_aff, out_strict, out_is_eq, true);
}

bool is_const_false_num_eq(Term* c) {
    c = unwrap_annot(c);
    Term *ea = nullptr, *eb = nullptr;
    if (!is_eq_pair(c, ea, eb)) return false;
    if (!ea->sort()->real_sort()->is_numeric_sort() || !eb->sort()->real_sort()->is_numeric_sort()) {
        return false;
    }
    SMTAffineTerm la = SMTAffineTerm::from_term(ea);
    SMTAffineTerm ra = SMTAffineTerm::from_term(eb);
    return la.is_constant() && ra.is_constant() && la.constant() != ra.constant();
}

bool is_exact_farkas_ex(const std::vector<Term*>& lits, const std::vector<Rational>& coeffs,
                        bool allow_int_tighten) {
    if (lits.empty() || coeffs.size() != lits.size()) return false;
    SMTAffineTerm sum;
    bool any_strict = false;
    for (size_t i = 0; i < lits.size(); ++i) {
        if (coeffs[i].is_zero()) continue;
        SMTAffineTerm a; bool st = false, ieq = false;
        if (!negated_arith_lit_to_affine_ex(lits[i], a, st, ieq, allow_int_tighten)) return false;
        if (!ieq && coeffs[i].signum() < 0) return false;
        sum.add(coeffs[i], a);
        if (!ieq && st) any_strict = true;
    }
    if (!sum.is_constant()) return false;
    int sg = sum.constant().signum();
    return sg > 0 || (sg == 0 && any_strict);
}

// Compute a canonical hash key for a linear inequality literal (normalized to `sum <= 0` or `sum < 0`).
// Used solely for O(N) candidate matching; every actual bridge step is still verified by Farkas.
uint64_t canon_ineq_hash(Theory& th, Term* lit, bool allow_int_tighten, bool& ok) {
    ok = false;
    if (!lit) return 0;
    Term* flipped = (is_app_named(lit, smtlib::NOT) && lit->as_app()->num_params() == 1)
        ? unwrap_annot(lit->as_app()->param(0))
        : th.term(th.not_fun(), unwrap_annot(lit));
    SMTAffineTerm a;
    bool strict = false, is_eq = false;
    if (!negated_arith_lit_to_affine_ex(flipped, a, strict, is_eq, allow_int_tighten) || is_eq) {
        return 0;
    }
    if (a.summands().empty()) return 0;
    // Scale by positive rational so the first variable coefficient has magnitude 1.
    std::vector<std::pair<uint64_t, Rational>> terms;
    terms.reserve(a.summands().size());
    for (const auto& ent : a.summands()) {
        if (!ent.key || ent.value.is_zero()) continue;
        terms.emplace_back(static_cast<uint64_t>(ent.key->id()), ent.value);
    }
    if (terms.empty()) return 0;
    std::sort(terms.begin(), terms.end(), [](const auto& x, const auto& y) { return x.first < y.first; });
    Rational scale = terms[0].second.abs();
    uint64_t h = 14695981039346656037ULL;
    auto mix = [&](uint64_t v) { h ^= v; h *= 1099511628211ULL; };
    mix(strict ? 2ULL : 1ULL);
    mix(terms.size());
    std::hash<std::string> sh;
    for (const auto& [tid, coeff] : terms) {
        mix(tid);
        mix(sh(coeff.div(scale).to_string()));
    }
    mix(sh(a.constant().div(scale).to_string()));
    ok = true;
    return h;
}

// Compute RREF of `mat` (rows x cols, where the first `num_solve_cols` columns are variables).
// Returns pivot column for each row (-1 if zero row).
std::vector<int> rref_rational(std::vector<std::vector<Rational>>& mat, size_t num_solve_cols) {
    size_t rows = mat.size();
    size_t total_cols = rows ? mat[0].size() : 0;
    std::vector<int> piv_col(rows, -1);
    size_t r = 0;
    for (size_t c = 0; c < num_solve_cols && r < rows; ++c) {
        size_t p = r;
        while (p < rows && mat[p][c].is_zero()) ++p;
        if (p == rows) continue;
        if (p != r) std::swap(mat[p], mat[r]);
        Rational pv = mat[r][c];
        for (size_t j = c; j < total_cols; ++j) {
            if (!mat[r][j].is_zero()) mat[r][j] = mat[r][j].div(pv);
        }
        for (size_t i = 0; i < rows; ++i) {
            if (i == r || mat[i][c].is_zero()) continue;
            Rational factor = mat[i][c];
            for (size_t j = c; j < total_cols; ++j) {
                if (!mat[r][j].is_zero()) mat[i][j] = mat[i][j].sub(factor.mul(mat[r][j]));
            }
        }
        piv_col[r] = static_cast<int>(c);
        ++r;
    }
    return piv_col;
}

bool solve_farkas_coeffs_mode(const std::vector<Term*>& lits,
                              bool allow_int_tighten,
                              std::vector<Rational>& out_coeffs) {
    if (lits.empty()) return false;
    struct ParsedLit {
        size_t lit_idx;
        SMTAffineTerm aff;
        bool strict;
        bool is_eq;
    };
    std::vector<ParsedLit> pls;
    pls.reserve(lits.size());
    for (size_t i = 0; i < lits.size(); ++i) {
        SMTAffineTerm a; bool st = false, ieq = false;
        if (negated_arith_lit_to_affine_ex(lits[i], a, st, ieq, allow_int_tighten)) {
            if (a.is_constant()) {
                int sg = a.constant().signum();
                if (ieq && sg != 0) {
                    out_coeffs.assign(lits.size(), Rational::zero());
                    out_coeffs[i] = (sg > 0) ? Rational::one() : Rational::mone();
                    if (is_exact_farkas_ex(lits, out_coeffs, allow_int_tighten)) return true;
                } else if (!ieq && (sg > 0 || (sg == 0 && st))) {
                    out_coeffs.assign(lits.size(), Rational::zero());
                    out_coeffs[i] = Rational::one();
                    if (is_exact_farkas_ex(lits, out_coeffs, allow_int_tighten)) return true;
                }
            }
            pls.push_back({i, std::move(a), st, ieq});
        }
    }
    if (pls.empty()) return false;
    if (pls.size() > 128) return false;

    // Map terms to row indices.
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> var_idx;
    std::vector<size_t> eq_pos, ineq_pos;
    for (size_t k = 0; k < pls.size(); ++k) {
        if (pls[k].is_eq) eq_pos.push_back(k);
        else ineq_pos.push_back(k);
        for (const auto& ent : pls[k].aff.summands()) {
            if (var_idx.find(ent.key) == var_idx.end()) {
                size_t nv = var_idx.size();
                if (nv >= 128) return false;
                var_idx.emplace(ent.key, nv);
            }
        }
    }
    size_t V = var_idx.size();
    auto check_and_commit = [&](const std::vector<Rational>& c_pls) -> bool {
        std::vector<Rational> full(lits.size(), Rational::zero());
        for (size_t k = 0; k < pls.size(); ++k) full[pls[k].lit_idx] = c_pls[k];
        if (is_exact_farkas_ex(lits, full, allow_int_tighten)) {
            out_coeffs = std::move(full);
            return true;
        }
        return false;
    };

    // Build [A_eq] matrix once for equality-only nullspace / solving A_eq * x = rhs.
    size_t E = eq_pos.size();
    std::vector<std::vector<Rational>> A_eq(V, std::vector<Rational>(E, Rational::zero()));
    for (size_t j = 0; j < E; ++j) {
        for (const auto& ent : pls[eq_pos[j]].aff.summands()) {
            A_eq[var_idx[ent.key]][j] = ent.value;
        }
    }

    // Helper: solve A_eq * c_eq = -sum_{k in active_ineq} c_ineq[k] * A_k
    auto solve_with_ineq = [&](const std::vector<std::pair<size_t, Rational>>& active_ineq) -> bool {
        std::vector<Rational> c_pls(pls.size(), Rational::zero());
        for (const auto& [k, w] : active_ineq) c_pls[k] = w;
        if (E == 0) return check_and_commit(c_pls);
        if (V == 0) return check_and_commit(c_pls);
        std::vector<std::vector<Rational>> aug(V, std::vector<Rational>(E + 1, Rational::zero()));
        for (size_t r = 0; r < V; ++r) {
            for (size_t j = 0; j < E; ++j) aug[r][j] = A_eq[r][j];
        }
        for (const auto& [k, w] : active_ineq) {
            for (const auto& ent : pls[k].aff.summands()) {
                size_t r = var_idx[ent.key];
                aug[r][E] = aug[r][E].sub(w.mul(ent.value));
            }
        }
        std::vector<int> piv = rref_rational(aug, E);
        std::vector<bool> is_piv(E, false);
        for (size_t r = 0; r < V; ++r) {
            if (piv[r] < 0) {
                if (!aug[r][E].is_zero()) return false; // inconsistent
            } else {
                is_piv[static_cast<size_t>(piv[r])] = true;
            }
        }
        std::vector<Rational> c_eq(E, Rational::zero());
        for (size_t r = 0; r < V; ++r) {
            if (piv[r] >= 0) c_eq[static_cast<size_t>(piv[r])] = aug[r][E];
        }
        for (size_t j = 0; j < E; ++j) c_pls[eq_pos[j]] = c_eq[j];
        if (check_and_commit(c_pls)) return true;
        // Also try flipping/adding nullspace basis vectors of A_eq.
        for (size_t f = 0; f < E; ++f) {
            if (is_piv[f]) continue;
            std::vector<Rational> null_eq(E, Rational::zero());
            null_eq[f] = Rational::one();
            for (size_t r = 0; r < V; ++r) {
                if (piv[r] >= 0) null_eq[static_cast<size_t>(piv[r])] = aug[r][f].negate();
            }
            std::vector<Rational> trial = c_pls;
            for (size_t j = 0; j < E; ++j) trial[eq_pos[j]] = trial[eq_pos[j]].add(null_eq[j]);
            if (check_and_commit(trial)) return true;
            trial = c_pls;
            for (size_t j = 0; j < E; ++j) trial[eq_pos[j]] = trial[eq_pos[j]].sub(null_eq[j]);
            if (check_and_commit(trial)) return true;
        }
        return false;
    };

    // Case 1: pure equalities (or an equality subset alone is contradictory).
    if (E > 0 && V > 0) {
        std::vector<std::vector<Rational>> mat = A_eq;
        std::vector<int> piv = rref_rational(mat, E);
        std::vector<bool> is_piv(E, false);
        for (size_t r = 0; r < V; ++r) {
            if (piv[r] >= 0) is_piv[static_cast<size_t>(piv[r])] = true;
        }
        for (size_t f = 0; f < E; ++f) {
            if (is_piv[f]) continue;
            std::vector<Rational> c_pls(pls.size(), Rational::zero());
            c_pls[eq_pos[f]] = Rational::one();
            Rational dot = pls[eq_pos[f]].aff.constant();
            for (size_t r = 0; r < V; ++r) {
                if (piv[r] >= 0) {
                    Rational v = mat[r][f].negate();
                    c_pls[eq_pos[static_cast<size_t>(piv[r])]] = v;
                    dot = dot.add(v.mul(pls[eq_pos[static_cast<size_t>(piv[r])]].aff.constant()));
                }
            }
            if (!dot.is_zero()) {
                if (dot.signum() < 0) {
                    for (Rational& x : c_pls) x = x.negate();
                }
                if (check_and_commit(c_pls)) return true;
            }
        }
    }

    // Case 2: single inequality + equalities.
    for (size_t k : ineq_pos) {
        if (solve_with_ineq({{k, Rational::one()}})) return true;
    }

    // Case 3: pairs of inequalities (with unit weights, and also exact 1-var elimination) + equalities.
    if (ineq_pos.size() >= 2 && ineq_pos.size() <= 16) {
        for (size_t i = 0; i < ineq_pos.size(); ++i) {
            for (size_t j = i + 1; j < ineq_pos.size(); ++j) {
                size_t ki = ineq_pos[i], kj = ineq_pos[j];
                if (solve_with_ineq({{ki, Rational::one()}, {kj, Rational::one()}})) return true;
                if (!pls[ki].aff.summands().empty()) {
                    const auto& fe = *pls[ki].aff.summands().begin();
                    if (auto* cjv = pls[kj].aff.summands().find_ptr(fe.key); cjv && !cjv->is_zero() && !fe.value.is_zero()) {
                        if (fe.value.signum() * cjv->signum() < 0) {
                            Rational wi = cjv->abs();
                            Rational wj = fe.value.abs();
                            if (solve_with_ineq({{ki, wi}, {kj, wj}})) return true;
                        }
                    }
                }
            }
        }
    }

    // Case 4: all inequalities with weight 1 + equalities.
    if (ineq_pos.size() >= 3) {
        std::vector<std::pair<size_t, Rational>> all;
        all.reserve(ineq_pos.size());
        for (size_t k : ineq_pos) all.emplace_back(k, Rational::one());
        if (solve_with_ineq(all)) return true;
    }

    // Case 5: general RREF on [A_eq | A_ineq] to solve multi-ineq positive combinations directly.
    if (ineq_pos.size() >= 2 && V > 0) {
        size_t I = ineq_pos.size();
        size_t N = E + I;
        std::vector<std::vector<Rational>> mat(V, std::vector<Rational>(N, Rational::zero()));
        for (size_t j = 0; j < E; ++j) {
            for (const auto& ent : pls[eq_pos[j]].aff.summands()) {
                mat[var_idx[ent.key]][j] = ent.value;
            }
        }
        for (size_t j = 0; j < I; ++j) {
            for (const auto& ent : pls[ineq_pos[j]].aff.summands()) {
                mat[var_idx[ent.key]][E + j] = ent.value;
            }
        }
        std::vector<int> piv = rref_rational(mat, N);
        std::vector<bool> is_piv(N, false);
        for (size_t r = 0; r < V; ++r) {
            if (piv[r] >= 0) is_piv[static_cast<size_t>(piv[r])] = true;
        }
        // Try each free inequality column with unit weight (clearing negative pivot ineqs fails safely).
        for (size_t f = E; f < N; ++f) {
            if (is_piv[f]) continue;
            std::vector<Rational> c_pls(pls.size(), Rational::zero());
            c_pls[ineq_pos[f - E]] = Rational::one();
            bool ok = true;
            for (size_t r = 0; r < V; ++r) {
                if (piv[r] < 0) continue;
                size_t pc = static_cast<size_t>(piv[r]);
                Rational v = mat[r][f].negate();
                if (pc >= E) {
                    if (v.signum() < 0) { ok = false; break; }
                    c_pls[ineq_pos[pc - E]] = v;
                } else {
                    c_pls[eq_pos[pc]] = v;
                }
            }
            if (ok && check_and_commit(c_pls)) return true;
        }
        // Also try setting all free inequality columns to 1.
        {
            std::vector<Rational> c_pls(pls.size(), Rational::zero());
            bool any_free_ineq = false;
            for (size_t f = E; f < N; ++f) {
                if (!is_piv[f]) {
                    c_pls[ineq_pos[f - E]] = Rational::one();
                    any_free_ineq = true;
                }
            }
            if (any_free_ineq) {
                bool ok = true;
                for (size_t r = 0; r < V; ++r) {
                    if (piv[r] < 0) continue;
                    size_t pc = static_cast<size_t>(piv[r]);
                    Rational v = Rational::zero();
                    for (size_t f = E; f < N; ++f) {
                        if (!is_piv[f] && !mat[r][f].is_zero()) v = v.sub(mat[r][f]);
                    }
                    if (pc >= E) {
                        if (v.signum() < 0) { ok = false; break; }
                        c_pls[ineq_pos[pc - E]] = v;
                    } else {
                        c_pls[eq_pos[pc]] = v;
                    }
                }
                if (ok && check_and_commit(c_pls)) return true;
            }
        }
    }
    return false;
}

bool is_unit_int_eq_infeasible(const std::vector<Term*>& lits) {
    if (lits.size() != 1) return false;
    SMTAffineTerm a; bool st = false, ieq = false;
    if (!negated_arith_lit_to_affine(lits[0], a, st, ieq) || !ieq || a.summands().empty()) return false;
    auto is_int_valued = [](Term* t) -> bool {
        t = unwrap_annot(t);
        if (!t) return false;
        if (t->sort()->real_sort()->is_int_sort()) return true;
        return t->is_application() && t->as_app()->function()->name() == smtlib::TO_REAL &&
               t->as_app()->num_params() == 1 &&
               t->as_app()->param(0)->sort()->real_sort()->is_int_sort();
    };
    BigInt lcm_den(1);
    for (const auto& ent : a.summands()) {
        if (!is_int_valued(ent.key)) return false;
        lcm_den = BigInt::lcm(lcm_den, ent.value.denominator().abs());
    }
    if (lcm_den.is_zero()) return false;
    BigInt g(0);
    for (const auto& ent : a.summands()) {
        BigInt mi = ent.value.mul(Rational::value_of(lcm_den)).numerator().abs();
        g = g.is_zero() ? mi : BigInt::gcd(g, mi);
    }
    if (g.is_zero()) return false;
    Rational scaled_rhs = a.constant().negate().mul(Rational::value_of(lcm_den)).div(Rational::value_of(g));
    return !scaled_rhs.is_integral();
}

std::optional<Term*> find_complementary_pair(Theory& th, const std::vector<Term*>& lits) {
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(lits.begin(), lits.end());
    for (Term* l : lits) {
        if (seen.count(neg_norm_lit(th, l))) {
            bool neg = false;
            Term* atom = strip_neg(l, neg);
            return neg ? atom : l;
        }
    }
    return std::nullopt;
}

bool match_exact_trans(const std::vector<Term*>& lits) {
    Term *pl = nullptr, *pr = nullptr;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> adj;
    for (Term* l : lits) {
        bool neg = false;
        Term* atom = strip_neg(l, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) return false;
        if (!neg) {
            if (pl) return false;
            pl = a; pr = b;
        } else {
            adj[a].push_back(b);
            adj[b].push_back(a);
        }
    }
    if (!pl || !pr) return false;
    if (pl == pr) return true;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{pl};
    std::vector<Term*> q{pl};
    for (size_t i = 0; i < q.size(); ++i) {
        auto it = adj.find(q[i]);
        if (it == adj.end()) continue;
        for (Term* nxt : it->second) {
            if (nxt == pr) return true;
            if (vis.insert(nxt).second) q.push_back(nxt);
        }
    }
    return false;
}

bool is_exact_select_store_same(Term* l) {
    bool neg = false;
    Term* atom = strip_neg(l, neg);
    Term *a = nullptr, *b = nullptr;
    if (neg || !is_eq_pair(atom, a, b)) return false;
    auto check = [](Term* sel, Term* val) {
        sel = unwrap_annot(sel);
        if (!sel || !sel->is_application() || sel->as_app()->function()->name() != smtlib::SELECT ||
            sel->as_app()->num_params() != 2) return false;
        Term* st = unwrap_annot(sel->as_app()->param(0));
        Term* i = unwrap_annot(sel->as_app()->param(1));
        if (!st || !st->is_application() || st->as_app()->function()->name() != smtlib::STORE ||
            st->as_app()->num_params() != 3) return false;
        return unwrap_annot(st->as_app()->param(1)) == i &&
               unwrap_annot(st->as_app()->param(2)) == unwrap_annot(val);
    };
    return check(a, b) || check(b, a);
}

std::string fmt_la_generic_args(const std::vector<Term*>& lits, const std::vector<Rational>& cs) {
    // Carcara / cvc5 la_generic convention multiplies `(not (= lhs rhs))` by `(rhs - lhs)`,
    // whereas `negated_arith_lit_to_affine_ex` uses `(lhs - rhs)`.
    std::string args;
    for (size_t i = 0; i < cs.size(); ++i) {
        if (i > 0) args.push_back(' ');
        bool neg = false;
        Term* atom = strip_neg(lits[i], neg);
        Term *a = nullptr, *b = nullptr;
        bool is_eq = neg && is_eq_pair(atom, a, b);
        args += fmt_alethe_rational(is_eq ? cs[i].negate() : cs[i]);
    }
    return args;
}

AletheMapping map_axiom_to_alethe(Theory& th, ResoluteRule rule, const std::string& param,
                                  const std::vector<Term*>& lits) {
    auto hole = [&]() -> AletheMapping {
        return {"hole", "", true, std::string(resolute_rule_name(rule))};
    };

    switch (rule) {
        case ResoluteRule::TRUE_PLUS:
            if (lits.size() == 1 && lits[0] == th.true_term()) return {"true", "", false, ""};
            return hole();
        case ResoluteRule::FALSE_MINUS:
            if (lits.size() == 1 && lits[0] == neg_norm_lit(th, th.false_term())) return {"false", "", false, ""};
            return hole();
        // Core Boolean rules are emitted via `try_emit_bridged_core` so verbatim literal
        // ordering, equality orientation, and double negations strictly match Carcara 1.1.0.
        case ResoluteRule::AND_MINUS:
        case ResoluteRule::AND_PLUS:
        case ResoluteRule::OR_MINUS:
        case ResoluteRule::OR_PLUS:
        case ResoluteRule::IMP_MINUS:
        case ResoluteRule::IMP_PLUS:
        case ResoluteRule::XOR_MINUS:
        case ResoluteRule::XOR_PLUS:
        case ResoluteRule::IFF_MINUS1:
        case ResoluteRule::IFF_MINUS2:
        case ResoluteRule::EQ_MINUS:
        case ResoluteRule::IFF_PLUS1:
        case ResoluteRule::IFF_PLUS2:
        case ResoluteRule::EQ_PLUS:
        case ResoluteRule::ITE1:
        case ResoluteRule::ITE2:
            return hole();
        case ResoluteRule::REFL:
            if (lits.size() == 1) {
                Term *a = nullptr, *b = nullptr;
                if (is_eq_pair(lits[0], a, b) && a == b) return {"eq_reflexive", "", false, ""};
            }
            return hole();
        case ResoluteRule::TRANS:
            if (match_exact_trans(lits)) return {"eq_transitive", "", false, ""};
            return hole();
        case ResoluteRule::CONG: {
            // Defer congruence steps to `try_emit_cc_alethe` so all argument premises
            // (including identical `(= a a)` resolved with `eq_reflexive`) are emitted strictly.
            if (lits.size() == 1) {
                Term *a = nullptr, *b = nullptr;
                if (is_eq_pair(lits[0], a, b) && a == b) return {"eq_reflexive", "", false, ""};
            }
            return hole();
        }
        case ResoluteRule::FARKAS: {
            if (!param.empty()) {
                std::vector<Rational> cs = parse_coeff_list(param);
                if (is_exact_farkas_ex(lits, cs, false)) {
                    return {"la_generic", fmt_la_generic_args(lits, cs), false, ""};
                }
                if (is_exact_farkas_ex(lits, cs, true)) {
                    return {"lia_generic", "", false, ""};
                }
            }
            {
                std::vector<Rational> cs;
                if (solve_farkas_coeffs_mode(lits, false, cs)) {
                    return {"la_generic", fmt_la_generic_args(lits, cs), false, ""};
                }
                if (solve_farkas_coeffs_mode(lits, true, cs)) {
                    return {"lia_generic", "", false, ""};
                }
            }
            if (is_unit_int_eq_infeasible(lits)) {
                return {"lia_generic", "", false, ""};
            }
            return hole();
        }
        case ResoluteRule::TOTAL:
            if (lits.size() == 2) {
                bool n0 = false, n1 = false;
                Term* a0 = strip_neg(lits[0], n0);
                Term* a1 = strip_neg(lits[1], n1);
                if (!n0 && !n1 && is_app_named(a0, smtlib::LEQ) && is_app_named(a1, smtlib::LEQ) &&
                    a0->as_app()->num_params() == 2 && a1->as_app()->num_params() == 2 &&
                    a0->as_app()->param(0) == a1->as_app()->param(1) &&
                    a0->as_app()->param(1) == a1->as_app()->param(0)) {
                    return {"la_totality", "", false, ""};
                }
            }
            return hole();
        case ResoluteRule::TOTAL_INT:
            return {"lia_generic", "", false, ""};
        case ResoluteRule::SELECTSTORE1:
        case ResoluteRule::SELECTSTORE2:
            if (lits.size() == 1 && is_exact_select_store_same(lits[0])) {
                return {"arrays_idx", "", false, ""};
            }
            return hole();
        default:
            return hole();
    }
}

bool AletheExporter::is_giant_tree(const Term* root) {
    size_t cost = 0;
    std::vector<const Term*> st{root};
    while (!st.empty()) {
        const Term* cur = st.back(); st.pop_back();
        if (!cur) continue;
        if (++cost > 256) return true;
        if (cur != root &&
            (sh_proxy_name.count(cur) ||
             (cur->is_application() && cur->as_app()->num_params() > 0 && fmt_cache.count(cur)))) {
            return true;
        }
        if (cur->is_application()) {
            for (Term* ch : cur->as_app()->parameters()) st.push_back(ch);
        } else if (cur->is_annotated()) {
            st.push_back(cur->as_annot()->subterm());
        } else if (cur->kind() == TermKind::Let) {
            for (Term* v : cur->as_let()->values()) st.push_back(v);
            st.push_back(cur->as_let()->subterm());
        } else if (cur->kind() == TermKind::Quantified) {
            st.push_back(cur->as_quant()->subformula());
        }
    }
    return false;
}

std::string AletheExporter::fmt_term_dag(const Term* root) {
    if (!root) return "";
    if (auto it = fmt_cache.find(root); it != fmt_cache.end()) return it->second;
    if (auto sit = sh_proxy_name.find(root); sit != sh_proxy_name.end()) return sit->second;
    if (root->is_application() && root->as_app()->function()->name() == smtlib::NOT &&
        root->as_app()->num_params() == 1) {
        std::string inner = fmt_term_dag(root->as_app()->param(0));
        std::string res = "(not " + inner + ")";
        return fmt_cache.emplace(root, std::move(res)).first->second;
    }
    if (root->is_application() && root->as_app()->num_params() > 0 && root->as_app()->num_params() <= 8) {
        const auto* app = root->as_app();
        bool all_ready = true;
        bool any_cached_compound = false;
        bool all_closed = true;
        for (Term* ch : app->parameters()) {
            if (sh_proxy_name.count(ch)) {
                any_cached_compound = true;
            } else if (fmt_cache.count(ch)) {
                if (ch->is_application() && ch->as_app()->num_params() > 0) any_cached_compound = true;
                if (ch->kind() == TermKind::Variable) all_closed = false;
            } else if (ch->kind() == TermKind::Constant ||
                       (ch->is_application() && ch->as_app()->num_params() == 0)) {
                // Leaf symbol/constant ready.
            } else {
                all_ready = false;
                break;
            }
        }
        if (all_ready && any_cached_compound) {
            std::string fn_s = app->function()->indexed_name();
            if (app->function()->is_return_overload()) {
                fn_s = "(as " + fn_s + " " + app->function()->return_sort()->to_string() + ")";
            }
            std::string s;
            s.reserve(fn_s.size() + 2 + app->num_params() * 12);
            s.push_back('(');
            s.append(fn_s);
            for (Term* ch : app->parameters()) {
                s.push_back(' ');
                if (auto sit = sh_proxy_name.find(ch); sit != sh_proxy_name.end()) {
                    s.append(sit->second);
                } else if (auto fit = fmt_cache.find(ch); fit != fmt_cache.end()) {
                    s.append(fit->second);
                } else {
                    std::string ls = print_term::format_term(ch, false);
                    s.append(ls);
                    fmt_cache.emplace(ch, std::move(ls));
                }
            }
            s.push_back(')');
            std::string_view nm = app->function()->name();
            if (all_closed && (nm == smtlib::AND || nm == smtlib::OR)) {
                std::string pname = "@sh." + std::to_string(next_sh++);
                sh_def_buf << "(define-fun " << pname << " () " << root->sort()->to_string()
                           << " " << s << ")\n";
                sh_proxy_name.emplace(root, pname);
                return fmt_cache.emplace(root, std::move(pname)).first->second;
            }
            return fmt_cache.emplace(root, std::move(s)).first->second;
        }
    }
    if (!is_giant_tree(root)) {
        return fmt_cache.emplace(root, print_term::format_term(root, false)).first->second;
    }
    // Build DAG post-order (only traverse Application / Annotated nodes; keep
    // binders opaque via `print_term::format_term` so free vars never escape).
    std::unordered_map<const Term*, size_t> ref_cnt;
    std::unordered_map<const Term*, bool> visited;
    std::vector<const Term*> order;
    struct Frame { const Term* t; bool post; };
    std::vector<Frame> st{{root, false}};
    while (!st.empty()) {
        auto [t, post] = st.back(); st.pop_back();
        if (!t) continue;
        if (post) {
            order.push_back(t);
            continue;
        }
        if (sh_proxy_name.count(t) || fmt_cache.count(t)) continue;
        if (visited.count(t)) continue;
        visited[t] = true;
        if (t->is_application() && t->as_app()->num_params() > 0) {
            st.push_back({t, true});
            for (Term* ch : t->as_app()->parameters()) {
                ++ref_cnt[ch];
                if (!visited.count(ch)) st.push_back({ch, false});
            }
        } else {
            order.push_back(t);
        }
    }
    std::unordered_map<const Term*, std::string> local_str;
    std::unordered_map<const Term*, bool> is_closed;
    for (const Term* t : order) {
        if (auto sit = sh_proxy_name.find(t); sit != sh_proxy_name.end()) {
            local_str[t] = sit->second;
            is_closed[t] = true;
            continue;
        }
        if (auto fit = fmt_cache.find(t); fit != fmt_cache.end()) {
            local_str[t] = fit->second;
            is_closed[t] = (t->kind() != TermKind::Variable);
            continue;
        }
        if (!t->is_application() || t->as_app()->num_params() == 0) {
            local_str[t] = print_term::format_term(t, false);
            is_closed[t] = (t->kind() == TermKind::Constant ||
                            (t->is_application() && t->as_app()->num_params() == 0));
            continue;
        }
        const auto* app = t->as_app();
        bool closed = true;
        std::string fn_s = app->function()->indexed_name();
        if (app->function()->is_return_overload()) {
            fn_s = "(as " + fn_s + " " + app->function()->return_sort()->to_string() + ")";
        }
        std::string s;
        s.reserve(fn_s.size() + 2 + app->num_params() * 8);
        s.push_back('(');
        s.append(fn_s);
        for (Term* ch : app->parameters()) {
            std::string cs;
            bool ch_closed = false;
            if (auto lit = local_str.find(ch); lit != local_str.end()) {
                cs = lit->second;
                auto cit = is_closed.find(ch);
                ch_closed = (cit != is_closed.end() && cit->second);
            } else if (auto sit = sh_proxy_name.find(ch); sit != sh_proxy_name.end()) {
                cs = sit->second;
                ch_closed = true;
            } else if (auto fit = fmt_cache.find(ch); fit != fmt_cache.end()) {
                cs = fit->second;
                ch_closed = (ch->kind() != TermKind::Variable);
            } else {
                cs = print_term::format_term(ch, false);
            }
            if (!ch_closed) closed = false;
            s.push_back(' ');
            s.append(cs);
        }
        s.push_back(')');
        is_closed[t] = closed;
        std::string_view nm = app->function()->name();
        bool hoist = closed && (nm == smtlib::AND || nm == smtlib::OR);
        if (hoist) {
            std::string pname = "@sh." + std::to_string(next_sh++);
            sh_def_buf << "(define-fun " << pname << " () " << t->sort()->to_string()
                       << " " << s << ")\n";
            sh_proxy_name.emplace(t, pname);
            fmt_cache.emplace(t, pname);
            local_str[t] = std::move(pname);
        } else {
            local_str[t] = std::move(s);
        }
    }
    std::string out = local_str[root];
    return fmt_cache.emplace(root, std::move(out)).first->second;
}

const std::string& AletheExporter::fmt_term(const Term* t) {
    auto it = fmt_cache.find(t);
    if (it != fmt_cache.end()) return it->second;
    fmt_term_dag(t);
    return fmt_cache[t];
}

std::string AletheExporter::fmt_clause(const std::vector<Term*>& lits) {
    if (lits.empty()) return "(cl)";
    size_t est = 4 + lits.size();
    for (Term* l : lits) est += fmt_term(l).size();
    std::string out;
    out.reserve(est);
    out.append("(cl");
    for (Term* l : lits) {
        out.push_back(' ');
        out.append(fmt_term(l));
    }
    out.push_back(')');
    return out;
}

void AletheExporter::analyze_leaf_usage() {
std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
std::vector<Term*> st{resolute_proof};
std::vector<Term*> post_order;
while (!st.empty()) {
    Term* n = st.back();
    st.pop_back();
    if (!n || !vis.insert(n).second) continue;
    Term* raw = unwrap_annot(n);
    if (!raw || !raw->is_application()) continue;
    auto* app = raw->as_app();
    std::string_view fn = app->function()->name();
    if (fn == "res" && app->num_params() == 3) {
        post_order.push_back(n);
        st.push_back(app->param(1));
        st.push_back(app->param(2));
    } else if (fn == "quant" && app->num_params() == 3) {
        // Keep quantifier-body subproof local to Resolute; emit honest hole in Alethe.
        continue;
    } else if ((fn == "assume" || fn == "axiom" || fn == "oracle" || fn == "choose") &&
               app->num_params() >= 1) {
        leaf_raw_map[n] = norm_lit(th, app->param(0));
        split_lits_map[n] = extract_clause_lits(th, app->param(0));
    }
}
// Build clause literal sets bottom-up (reverse DFS discovery order is safe via post-order).
std::unordered_map<Term*, std::unordered_set<Term*, TermPtrHash, TermPtrEq>,
                   TermPtrHash, TermPtrEq> res_sets;
struct Frame { Term* n; bool post; };
std::vector<Frame> pf{{resolute_proof, false}};
std::unordered_set<Term*, TermPtrHash, TermPtrEq> done;
while (!pf.empty()) {
    auto [n, post] = pf.back();
    pf.pop_back();
    if (!n || done.count(n)) continue;
    Term* raw = unwrap_annot(n);
    if (!raw || !raw->is_application()) { done.insert(n); continue; }
    auto* app = raw->as_app();
    std::string_view fn = app->function()->name();
    if (fn != "res" || app->num_params() != 3) {
        if (auto it = split_lits_map.find(n); it != split_lits_map.end()) {
            res_sets[n].insert(it->second.begin(), it->second.end());
        }
        done.insert(n);
        continue;
    }
    Term* p1 = app->param(1);
    Term* p2 = app->param(2);
    if (!post) {
        pf.push_back({n, true});
        if (!done.count(p1)) pf.push_back({p1, false});
        if (!done.count(p2)) pf.push_back({p2, false});
        continue;
    }
    Term* piv = norm_lit(th, app->param(0));
    Term* npiv = neg_norm_lit(th, app->param(0));
    const auto& s1 = res_sets[p1];
    const auto& s2 = res_sets[p2];
    auto r1_it = leaf_raw_map.find(p1);
    auto r2_it = leaf_raw_map.find(p2);
    Term* rl1 = (r1_it != leaf_raw_map.end()) ? r1_it->second : nullptr;
    Term* rl2 = (r2_it != leaf_raw_map.end()) ? r2_it->second : nullptr;
    bool dir1 = s1.count(piv) && s2.count(npiv);
    bool dir2 = s1.count(npiv) && s2.count(piv);
    bool use_u1 = false, use_u2 = false;
    if (!dir1 && !dir2) {
        if ((s1.count(piv) || rl1 == piv) && (s2.count(npiv) || rl2 == npiv)) {
            dir1 = true; use_u1 = !s1.count(piv); use_u2 = !s2.count(npiv);
        } else if ((s1.count(npiv) || rl1 == npiv) && (s2.count(piv) || rl2 == piv)) {
            dir2 = true; use_u1 = !s1.count(npiv); use_u2 = !s2.count(piv);
        }
    }
    if (rl1) {
        if (use_u1) unit_or_leaves.insert(p1);
        else split_or_leaves.insert(p1);
    }
    if (rl2) {
        if (use_u2) unit_or_leaves.insert(p2);
        else split_or_leaves.insert(p2);
    }
    Term* drop1 = dir1 ? piv : npiv;
    Term* drop2 = dir1 ? npiv : piv;
    auto& out = res_sets[n];
    if (!use_u1) { for (Term* l : s1) if (l != drop1) out.insert(l); }
    if (!use_u2) { for (Term* l : s2) if (l != drop2) out.insert(l); }
    done.insert(n);
}
}

bool AletheExporter::is_safe_named_id(const std::string& s) const {
    if (s.empty() || used_assume_ids.count(s)) return false;
    if (s.size() >= 2 && (s[0] == 'a' || s[0] == 't') && std::isdigit(static_cast<unsigned char>(s[1]))) return false;
    for (unsigned char c : s) {
        if (!(std::isalnum(c) || c == '_' || c == '.' || c == '-' || c == '@')) return false;
    }
    return !std::isdigit(static_cast<unsigned char>(s[0]));
}

std::string AletheExporter::emit_assume(Term* formula) {
    Term* raw = unwrap_annot(formula);
    auto it = assume_id_of_formula.find(raw);
    if (it != assume_id_of_formula.end()) return it->second;
    std::string id;
    if (ctx) {
        if (auto nit = ctx->assertion_names.find(raw); nit != ctx->assertion_names.end() && is_safe_named_id(nit->second)) {
            id = nit->second;
        }
    }
    if (id.empty()) {
        do { id = "a" + std::to_string(next_a++); } while (used_assume_ids.count(id));
    }
    used_assume_ids.insert(id);
    assume_buf << "(assume " << id << " " << fmt_term(raw) << ")\n";
    assume_id_of_formula.emplace(raw, id);
    ++stats.total_steps;
    ++stats.assume_steps;
    return id;
}

std::string AletheExporter::emit_subproof_em(const std::vector<Term*>& lits, Term* pos_lit) {
    // Emit standard Alethe 2.0 zero-hole subproof deriving `(cl (not F) F)`
    // (includes an explicit inner step per Carcara/Alethe spec).
    std::string tid = "t" + std::to_string(next_t++);
    std::string aid = tid + ".a0";
    std::string sid = tid + ".t0";
    std::string pf = fmt_term(pos_lit);
    Term* np = neg_norm_lit(th, pos_lit);
    std::vector<Term*> ordered{np, pos_lit};
    step_buf << "(anchor :step " << tid << ")\n";
    step_buf << "(assume " << aid << " " << pf << ")\n";
    step_buf << "(step " << sid << " (cl " << pf << ") :rule reordering :premises (" << aid << "))\n";
    step_buf << "(step " << tid << " " << fmt_clause(ordered)
             << " :rule subproof :discharge (" << aid << "))\n";
    ++stats.total_steps;
    ++stats.verified_rules;
    if (lits.size() == 2 && lits[0] == pos_lit && lits[1] == np) {
        std::string rid = "t" + std::to_string(next_t++);
        step_buf << "(step " << rid << " " << fmt_clause(lits)
                 << " :rule reordering :premises (" << tid << "))\n";
        ++stats.total_steps;
        ++stats.verified_rules;
        return rid;
    }
    return tid;
}

bool AletheExporter::match_bool_proxy(Term* lit, Term* target, bool want_neg, bool& need_bridge) {
    need_bridge = false;
    Term* raw_lit = unwrap_annot(lit);
    Term* raw_tgt = unwrap_annot(target);
    Term* raw_want = want_neg ? th.term(th.not_fun(), raw_tgt) : raw_tgt;
    if (raw_lit == raw_want) return true;
    Term* norm_target = want_neg ? neg_norm_lit(th, target) : norm_lit(th, target);
    if (lit == norm_target) return true;
    bool neg = false;
    Term* atom = strip_neg(lit, neg);
    Term *a = nullptr, *b = nullptr;
    if (!is_eq_pair(atom, a, b)) return false;
    Term* other = nullptr;
    bool eq_true = false;
    if (a == th.true_term() && b->sort()->real_sort()->is_bool_sort()) { other = b; eq_true = true; }
    else if (b == th.true_term() && a->sort()->real_sort()->is_bool_sort()) { other = a; eq_true = true; }
    else if (a == th.false_term() && b->sort()->real_sort()->is_bool_sort()) { other = b; eq_true = false; }
    else if (b == th.false_term() && a->sort()->real_sort()->is_bool_sort()) { other = a; eq_true = false; }
    else return false;
    bool eff_neg = eq_true ? neg : !neg;
    if (eff_neg == want_neg && norm_lit(th, other) == norm_lit(th, target)) {
        need_bridge = true;
        return true;
    }
    return false;
}

std::string AletheExporter::get_true_id() {
    if (!cached_true_id.empty()) return cached_true_id;
    cached_true_id = "t" + std::to_string(next_t++);
    step_buf << "(step " << cached_true_id << " (cl true) :rule true)\n";
    ++stats.total_steps; ++stats.verified_rules;
    return cached_true_id;
}

std::string AletheExporter::get_false_id() {
    if (!cached_false_id.empty()) return cached_false_id;
    cached_false_id = "t" + std::to_string(next_t++);
    step_buf << "(step " << cached_false_id << " (cl (not false)) :rule false)\n";
    ++stats.total_steps; ++stats.verified_rules;
    return cached_false_id;
}

std::string AletheExporter::emit_clause_to_unit_or(const std::string& cl_id,
                                                   const std::vector<Term*>& cl_lits,
                                                   Term* unit_or_term) {
    unit_or_term = unwrap_annot(unit_or_term);
    if (!unit_or_term || !is_app_named(unit_or_term, smtlib::OR)) return {};
    auto ps = unit_or_term->as_app()->parameters();
    if (ps.size() < 2) return {};
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> pos_of;
    for (size_t i = 0; i < ps.size(); ++i) {
        pos_of.emplace(unwrap_annot(ps[i]), i);
    }
    std::vector<Term*> cur;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_cur;
    for (Term* x : cl_lits) {
        Term* ux = unwrap_annot(x);
        if (ux == unit_or_term && cl_lits.size() == 1) return cl_id;
        if (!pos_of.count(ux)) return {};
        if (seen_cur.insert(ux).second) cur.push_back(ux);
    }
    std::string cur_id = cl_id;
    for (size_t k = 0; k < cur.size(); ++k) {
        Term* drop = cur[k];
        size_t oi = pos_of[drop];
        Term* ndrop = th.term(th.not_fun(), drop);
        std::string s_on = "t" + std::to_string(next_t++);
        step_buf << "(step " << s_on << " " << fmt_clause({unit_or_term, ndrop})
                 << " :rule or_neg :args (" << oi << "))\n";
        std::vector<Term*> nxt;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_nxt;
        for (size_t m = k + 1; m < cur.size(); ++m) {
            if (seen_nxt.insert(cur[m]).second) nxt.push_back(cur[m]);
        }
        if (seen_nxt.insert(unit_or_term).second) nxt.push_back(unit_or_term);
        std::string s_r = "t" + std::to_string(next_t++);
        step_buf << "(step " << s_r << " " << fmt_clause(nxt)
                 << " :rule resolution :premises (" << cur_id << " " << s_on << "))\n";
        stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
        cur_id = std::move(s_r);
    }
    return cur_id;
}

std::string AletheExporter::emit_bool_proxy_bridge(Term* proxy_lit, Term* plain_target, bool want_neg) {
    // Produces `(cl <proxy_lit> <(not) plain_target_opposite>)` so resolving with
    // `(cl <main> <plain_target>)` yields `(cl <main> <proxy_lit>)` in pure Alethe 2.0,
    // matching exact Carcara operand order for (= true p) / (= p true) / (= false p) / (= p false).
    std::string ckey;
    ckey.reserve(32);
    ckey.append(std::to_string(reinterpret_cast<uintptr_t>(proxy_lit)));
    ckey.push_back(':');
    ckey.append(std::to_string(reinterpret_cast<uintptr_t>(plain_target)));
    ckey.push_back(want_neg ? '1' : '0');
    if (auto cit = bool_proxy_cache.find(ckey); cit != bool_proxy_cache.end()) return cit->second;
    bool neg = false;
    Term* atom = strip_neg(proxy_lit, neg);
    Term *a = nullptr, *b = nullptr;
    is_eq_pair(atom, a, b);
    bool is_true_side = (a == th.true_term() || b == th.true_term());
    bool const_first = (a == th.true_term() || a == th.false_term());
    Term* p_raw = unwrap_annot(plain_target);
    Term* np_raw = (is_app_named(p_raw, smtlib::NOT) && p_raw->as_app()->num_params() == 1)
        ? unwrap_annot(p_raw->as_app()->param(0))
        : th.term(th.not_fun(), p_raw);
    Term* plain_opp = want_neg ? p_raw : np_raw;
    std::string s_eq = "t" + std::to_string(next_t++);
    std::string s_res = "t" + std::to_string(next_t++);
    if (is_true_side) {
        std::string c_id = get_true_id();
        const char* r = neg ? (const_first ? "equiv_pos2" : "equiv_pos1")
                            : "equiv_neg1";
        step_buf << "(step " << s_eq << " (cl " << fmt_term(proxy_lit) << " ";
        if (const_first) step_buf << "(not true) " << fmt_term(plain_opp);
        else step_buf << fmt_term(plain_opp) << " (not true)";
        step_buf << ") :rule " << r << ")\n";
        step_buf << "(step " << s_res << " (cl " << fmt_term(proxy_lit)
                 << " " << fmt_term(plain_opp) << ") :rule resolution :premises (" << s_eq << " " << c_id << "))\n";
    } else {
        std::string c_id = get_false_id();
        const char* r = neg ? (const_first ? "equiv_pos1" : "equiv_pos2")
                            : "equiv_neg2";
        step_buf << "(step " << s_eq << " (cl " << fmt_term(proxy_lit) << " ";
        if (const_first) step_buf << "false " << fmt_term(plain_opp);
        else step_buf << fmt_term(plain_opp) << " false";
        step_buf << ") :rule " << r << ")\n";
        step_buf << "(step " << s_res << " (cl " << fmt_term(proxy_lit)
                 << " " << fmt_term(plain_opp) << ") :rule resolution :premises (" << s_eq << " " << c_id << "))\n";
    }
    stats.total_steps += 2;
    ++stats.verified_rules;
    ++stats.resolution_steps;
    bool_proxy_cache.emplace(std::move(ckey), s_res);
    return s_res;
}

std::string AletheExporter::try_emit_la_equiv_bridge(Term* target_lit, Term* base_lit,
                                                     bool allow_int_tighten) {
    // Prove `(cl target_lit (not base_lit))` via `la_generic :args (1 1)` (or `lia_generic`
    // when `allow_int_tighten` is set) when both are equivalent linear inequalities
    // (e.g. `(< x (- 22.0))` vs `(< x (/ (- 0 22) 1))`, or `(<= x 0)` vs `(< x 1)` on Int).
    // Keep `neg_base` strictly aligned with the raw `base_lit` syntax (no silent
    // double-negation stripping or annotation dropping).
    if (!target_lit || !base_lit || target_lit == base_lit) return {};
    bool tn = false, bn = false;
    if (strip_neg(target_lit, tn) == strip_neg(base_lit, bn)) return {};
    Term* raw_base = unwrap_annot(base_lit);
    Term* neg_base = nullptr;
    if (is_app_named(raw_base, smtlib::NOT) && raw_base->as_app()->num_params() == 1) {
        Term* inner = unwrap_annot(raw_base->as_app()->param(0));
        if (is_app_named(inner, smtlib::NOT) && inner->as_app()->num_params() == 1) return {};
        neg_base = inner;
    } else {
        neg_base = th.term(th.not_fun(), raw_base);
    }
    if (is_exact_farkas_ex({target_lit, neg_base}, {Rational::one(), Rational::one()}, false)) {
        std::string sid = "t" + std::to_string(next_t++);
        step_buf << "(step " << sid << " " << fmt_clause({target_lit, neg_base})
                 << " :rule la_generic :args (1 1))\n";
        ++stats.total_steps;
        ++stats.verified_rules;
        return sid;
    }
    {
        std::vector<Rational> cs;
        if (solve_farkas_coeffs_mode({target_lit, neg_base}, false, cs)) {
            std::string sid = "t" + std::to_string(next_t++);
            step_buf << "(step " << sid << " " << fmt_clause({target_lit, neg_base})
                     << " :rule la_generic :args (" << fmt_la_generic_args({target_lit, neg_base}, cs) << "))\n";
            ++stats.total_steps;
            ++stats.verified_rules;
            return sid;
        }
    }
    if (allow_int_tighten) {
        std::vector<Rational> cs;
        if (is_exact_farkas_ex({target_lit, neg_base}, {Rational::one(), Rational::one()}, true) ||
            solve_farkas_coeffs_mode({target_lit, neg_base}, true, cs)) {
            std::string sid = "t" + std::to_string(next_t++);
            step_buf << "(step " << sid << " " << fmt_clause({target_lit, neg_base})
                     << " :rule lia_generic)\n";
            ++stats.total_steps;
            ++stats.verified_rules;
            return sid;
        }
    }
    return {};
}

std::string AletheExporter::emit_eq_symm_bridge(Term* bl, Term* tl) {
    // Derive `(cl (not bl) tl)` (or `(cl (not tl) (not bl))` for negative equalities)
    // using pure Carcara 1.1.0 valid `eq_reflexive` + 3-literal `eq_transitive` + `resolution`.
    bool b_neg = false;
    Term* b_atom = strip_neg(bl, b_neg);
    uint64_t ckey = (static_cast<uint64_t>(reinterpret_cast<uintptr_t>(b_atom)) << 1) | (b_neg ? 1ULL : 0ULL);
    if (auto cit = eq_symm_cache.find(ckey); cit != eq_symm_cache.end()) return cit->second;
    Term *a = nullptr, *b = nullptr;
    if (!is_eq_pair(b_atom, a, b) || a == b || fmt_term(a) == fmt_term(b)) return {};
    std::string s_rf = "t" + std::to_string(next_t++);
    step_buf << "(step " << s_rf << " (cl (= " << fmt_term(a) << " " << fmt_term(a) << ")) :rule eq_reflexive)\n";
    std::string s_tr = "t" + std::to_string(next_t++);
    std::string s_br = "t" + std::to_string(next_t++);
    Term* eq_ab = b_atom;
    Term* eq_ba = th.mk_eq(b, a);
    Term* n_eq_ab = th.term(th.not_fun(), eq_ab);
    Term* n_eq_ba = th.term(th.not_fun(), eq_ba);
    Term* n_eq_aa = th.term(th.not_fun(), raw_eq(th, a, a));
    if (!b_neg) {
        step_buf << "(step " << s_tr << " " << fmt_clause({n_eq_ab, n_eq_aa, eq_ba}) << " :rule eq_transitive)\n";
        step_buf << "(step " << s_br << " " << fmt_clause({n_eq_ab, eq_ba})
                 << " :rule resolution :premises (" << s_tr << " " << s_rf << "))\n";
    } else {
        step_buf << "(step " << s_tr << " " << fmt_clause({n_eq_ba, n_eq_aa, eq_ab}) << " :rule eq_transitive)\n";
        step_buf << "(step " << s_br << " " << fmt_clause({n_eq_ba, eq_ab})
                 << " :rule resolution :premises (" << s_tr << " " << s_rf << "))\n";
    }
    stats.total_steps += 3;
    stats.verified_rules += 2;
    ++stats.resolution_steps;
    eq_symm_cache.emplace(ckey, s_br);
    return s_br;
}

void AletheExporter::init_proxy_maps() {
    if (ctx) {
        for (const auto& [proxy, orig] : ctx->aux_defs) {
            if (!proxy || !orig || !proxy->is_application()) continue;
            auto* pa = proxy->as_app();
            if (pa->num_params() != 0) continue;
            std::string_view nm = pa->function()->name();
            if (nm.empty() || nm[0] != '@') continue;
            Term* uorig = unwrap_annot(orig);
            // Skip `abs` aliases stored by `arith_aux_map_` (they share `@ite.*` proxies
            // but are not syntactically identical to `(ite ...)` in Alethe / Carcara).
            if (is_app_named(uorig, smtlib::ABS)) continue;
            proxy_to_orig.emplace(proxy, uorig);
            orig_to_proxy_term.emplace(uorig, proxy);
            orig_to_proxy_name.emplace(uorig, std::string(nm));
        }
    }
}

Term* AletheExporter::lift_proxies(Term* x, Term* root) {
    x = unwrap_annot(x);
    if (!x) return x;
    if (x != root) {
        if (auto it = orig_to_proxy_term.find(x); it != orig_to_proxy_term.end()) return it->second;
        if (auto mit = lift_memo.find(x); mit != lift_memo.end()) return mit->second;
    }
    if (!x->is_application() || x->as_app()->num_params() == 0) return x;
    auto* app = x->as_app();
    bool changed = false;
    std::vector<Term*> nps;
    nps.reserve(app->num_params());
    for (Term* ch : app->parameters()) {
        Term* lch = lift_proxies(ch, root);
        if (lch != ch) changed = true;
        nps.push_back(lch);
    }
    Term* res = changed ? th.term(app->function(), nps) : x;
    if (changed && x != root) {
        if (auto it = orig_to_proxy_term.find(res); it != orig_to_proxy_term.end()) res = it->second;
    }
    if (x != root) lift_memo.emplace(x, res);
    return res;
}

} // namespace helix::alethe_detail
