#include "proof/alethe_proof.hpp"
#include "logic/term_utils.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/print_term.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/resolute_rules.hpp"

#include <algorithm>
#include <cctype>
#include <functional>
#include <optional>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace helix {

namespace {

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

struct AletheMapping {
    std::string rule;
    std::string args;
    bool is_hole = false;
    std::string comment;
};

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

// ---------------------------------------------------------------------------
// Minimal S-expression parser for independent AletheProof::check()
// ---------------------------------------------------------------------------
struct SExpr {
    bool is_atom = true;
    std::string atom;
    std::vector<SExpr> list;

    std::string to_string() const {
        if (is_atom) return atom;
        std::string out = "(";
        for (size_t i = 0; i < list.size(); ++i) {
            if (i > 0) out.push_back(' ');
            out += list[i].to_string();
        }
        out.push_back(')');
        return out;
    }
};

struct AletheParser {
    std::string_view src;
    size_t pos = 0;

    void skip_ws() {
        while (pos < src.size()) {
            char c = src[pos];
            if (std::isspace(static_cast<unsigned char>(c))) { ++pos; continue; }
            if (c == ';') {
                while (pos < src.size() && src[pos] != '\n') ++pos;
                continue;
            }
            break;
        }
    }

    bool parse_next(SExpr& out, std::string& err, bool& eof) {
        skip_ws();
        if (pos >= src.size()) { eof = true; return true; }
        eof = false;
        char c = src[pos];
        if (c == '(') {
            ++pos;
            out = SExpr{false, {}, {}};
            while (true) {
                skip_ws();
                if (pos >= src.size()) { err = "Unclosed '(' in Alethe proof"; return false; }
                if (src[pos] == ')') { ++pos; return true; }
                SExpr child;
                bool child_eof = false;
                if (!parse_next(child, err, child_eof) || child_eof) {
                    if (err.empty()) err = "Unexpected EOF in Alethe list";
                    return false;
                }
                out.list.push_back(std::move(child));
            }
        }
        if (c == ')') { err = "Unexpected ')' in Alethe proof"; return false; }
        if (c == '|') {
            size_t start = pos++;
            while (pos < src.size() && src[pos] != '|') ++pos;
            if (pos >= src.size()) { err = "Unterminated quoted symbol in Alethe proof"; return false; }
            ++pos;
            out = SExpr{true, std::string(src.substr(start, pos - start)), {}};
            return true;
        }
        if (c == '"') {
            size_t start = pos++;
            while (pos < src.size()) {
                if (src[pos] == '"') {
                    if (pos + 1 < src.size() && src[pos + 1] == '"') { pos += 2; continue; }
                    ++pos;
                    break;
                }
                ++pos;
            }
            out = SExpr{true, std::string(src.substr(start, pos - start)), {}};
            return true;
        }
        size_t start = pos;
        while (pos < src.size()) {
            char ch = src[pos];
            if (std::isspace(static_cast<unsigned char>(ch)) || ch == '(' || ch == ')' || ch == ';') break;
            ++pos;
        }
        out = SExpr{true, std::string(src.substr(start, pos - start)), {}};
        return true;
    }
};

std::string canon_sexpr_lit(const SExpr& e) {
    if (!e.is_atom && e.list.size() == 3 && e.list[0].is_atom && e.list[0].atom == "=") {
        std::string a = e.list[1].to_string();
        std::string b = e.list[2].to_string();
        if (b < a) return "(= " + b + " " + a + ")";
        return "(= " + a + " " + b + ")";
    }
    if (!e.is_atom && e.list.size() == 2 && e.list[0].is_atom && e.list[0].atom == "not") {
        return "(not " + canon_sexpr_lit(e.list[1]) + ")";
    }
    return e.to_string();
}

bool sexpr_is_eq(const SExpr& e, std::string& a, std::string& b) {
    if (e.is_atom || e.list.size() != 3 || !e.list[0].is_atom || e.list[0].atom != "=") return false;
    a = e.list[1].to_string();
    b = e.list[2].to_string();
    return true;
}

std::string neg_str_lit(const std::string& c) {
    if (c.rfind("(not ", 0) == 0 && c.size() > 6 && c.back() == ')') {
        return c.substr(5, c.size() - 6);
    }
    return "(not " + c + ")";
}

std::vector<std::string> extract_cl_strings(const SExpr& expr, bool& is_cl) {
    if (!expr.is_atom && !expr.list.empty() && expr.list[0].is_atom && expr.list[0].atom == "cl") {
        is_cl = true;
        std::vector<std::string> out;
        out.reserve(expr.list.size() - 1);
        for (size_t i = 1; i < expr.list.size(); ++i) {
            out.push_back(canon_sexpr_lit(expr.list[i]));
        }
        return out;
    }
    is_cl = false;
    return {canon_sexpr_lit(expr)};
}

} // namespace

std::string AletheProof::export_from_resolute(Theory& th, Term* resolute_proof,
                                              AletheStats* out_stats,
                                              const AletheExportContext* ctx) {
    if (!resolute_proof) return {};
    AletheStats stats;
    std::unordered_map<const Term*, std::string> fmt_cache;
    std::unordered_map<const Term*, std::string> sh_proxy_name;
    std::ostringstream sh_def_buf;
    size_t next_sh = 0;
    auto is_giant_tree = [&](const Term* root) -> bool {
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
    };
    std::function<std::string(const Term*)> fmt_term_dag = [&](const Term* root) -> std::string {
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
    };
    auto fmt_term = [&](const Term* t) -> const std::string& {
        auto it = fmt_cache.find(t);
        if (it != fmt_cache.end()) return it->second;
        fmt_term_dag(t);
        return fmt_cache[t];
    };
    auto fmt_clause = [&](const std::vector<Term*>& lits) -> std::string {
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
    };

    // Pass 1: identify leaf nodes used as unsplit unit `(or ...)` premises in any `res` step.
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> unit_or_leaves;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> split_or_leaves;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> leaf_raw_map;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> split_lits_map;
    {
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

    // Pass 2: emit Alethe commands bottom-up with deduplicated assumes and steps.
    std::ostringstream assume_buf;
    std::ostringstream step_buf;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> assume_id_of_formula;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> split_id;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> unit_id;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> emitted_lits;
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> emitted_raw_lits;
    size_t next_a = 0;
    size_t next_t = 0;

    std::unordered_set<std::string> used_assume_ids;
    auto is_safe_named_id = [&](const std::string& s) -> bool {
        if (s.empty() || used_assume_ids.count(s)) return false;
        if (s.size() >= 2 && (s[0] == 'a' || s[0] == 't') && std::isdigit(static_cast<unsigned char>(s[1]))) return false;
        for (unsigned char c : s) {
            if (!(std::isalnum(c) || c == '_' || c == '.' || c == '-' || c == '@')) return false;
        }
        return !std::isdigit(static_cast<unsigned char>(s[0]));
    };

    auto emit_assume = [&](Term* formula) -> std::string {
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
    };

    auto emit_subproof_em = [&](const std::vector<Term*>& lits, Term* pos_lit) -> std::string {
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
    };

    // Helper: recognize `(= true p)` / `(not (= true p))` / `(= false p)` / `(not (= false p))`
    // as Helix's CC-encoded representation of Boolean literal `p` / `(not p)`.
    auto match_bool_proxy = [&](Term* lit, Term* target, bool want_neg, bool& need_bridge) -> bool {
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
    };

    std::string cached_true_id;
    std::string cached_false_id;
    auto get_true_id = [&]() -> std::string {
        if (!cached_true_id.empty()) return cached_true_id;
        cached_true_id = "t" + std::to_string(next_t++);
        step_buf << "(step " << cached_true_id << " (cl true) :rule true)\n";
        ++stats.total_steps; ++stats.verified_rules;
        return cached_true_id;
    };
    auto get_false_id = [&]() -> std::string {
        if (!cached_false_id.empty()) return cached_false_id;
        cached_false_id = "t" + std::to_string(next_t++);
        step_buf << "(step " << cached_false_id << " (cl (not false)) :rule false)\n";
        ++stats.total_steps; ++stats.verified_rules;
        return cached_false_id;
    };

    std::function<Term*(Term*, Term*)> lift_proxies_fn;
    std::function<std::string(const std::string&, const std::vector<Term*>&, Term*)> emit_clause_to_unit_or =
        [&](const std::string& cl_id, const std::vector<Term*>& cl_lits, Term* unit_or_term) -> std::string {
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
        };

    std::unordered_map<std::string, std::string> bool_proxy_cache;
    auto emit_bool_proxy_bridge = [&](Term* proxy_lit, Term* plain_target, bool want_neg) -> std::string {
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
    };

    auto try_emit_la_equiv_bridge = [&](Term* target_lit, Term* base_lit,
                                        bool allow_int_tighten = false) -> std::string {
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
    };

    std::unordered_map<uint64_t, std::string> eq_symm_cache;
    auto emit_eq_symm_bridge = [&](Term* bl, Term* tl) -> std::string {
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
    };

    auto try_emit_general_core_bridge = [&](const std::string& rule_name,
                                            const std::string& rule_args,
                                            const std::vector<Term*>& base_lits,
                                            const std::vector<Term*>& target_lits) -> std::string {
        // match_to[i]:
        //   >= 0 : index in target_lits
        //   -2   : drop `false` via `:rule false`
        //   -3   : drop `(not true)` via `:rule true`
        //   -4   : duplicate of an earlier matched base_lit (collapsed by resolution)
        //   -5   : drop `(not (= a b))` with `a == b` via `:rule eq_reflexive`
        //   -6   : drop const-false arith lit via `:rule la_generic :args (1)`
        //   -7   : drop const-false arith lit after folding constant-cond `(ite true/false a b)`
        // bridge_kind[i]:
        //   0 = exact verbatim match
        //   1 = Bool proxy bridge (`(= true p)` / `(= false p)`)
        //   2 = LA equiv bridge (`la_generic :args (1 1)` or solved coeffs)
        //   3 = double-negation strip (`not_not`)
        //   4 = equality flip (`eq_symm`: `eq_reflexive` + 3-lit `eq_transitive`)
        //   5 = LA equiv bridge with Int tightening (`lia_generic`)
        //   6 = double-negation strip followed by equality flip
        //   7 = double-negation strip followed by LA equiv bridge (`la_generic`)
        //   8 = double-negation strip followed by LA equiv bridge (`lia_generic`)
        //   9 = double-negation strip followed by Bool proxy bridge
        auto strip_double_nots = [](Term* x) -> Term* {
            Term* cur = unwrap_annot(x);
            while (cur && is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1) {
                Term* mid = unwrap_annot(cur->as_app()->param(0));
                if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
                cur = unwrap_annot(mid->as_app()->param(0));
            }
            return cur;
        };
        auto is_double_not_of = [](Term* outer, Term* inner, int& out_pairs) -> bool {
            out_pairs = 0;
            Term* cur = unwrap_annot(outer);
            inner = unwrap_annot(inner);
            while (cur && cur != inner && is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1) {
                Term* mid = unwrap_annot(cur->as_app()->param(0));
                if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
                cur = unwrap_annot(mid->as_app()->param(0));
                ++out_pairs;
            }
            return out_pairs > 0 && cur == inner;
        };
        auto is_flipped_eq = [&](Term* a, Term* b) -> bool {
            a = unwrap_annot(a); b = unwrap_annot(b);
            bool na = is_app_named(a, smtlib::NOT) && a->as_app()->num_params() == 1;
            bool nb = is_app_named(b, smtlib::NOT) && b->as_app()->num_params() == 1;
            if (na != nb) return false;
            if (na) {
                a = unwrap_annot(a->as_app()->param(0));
                b = unwrap_annot(b->as_app()->param(0));
            }
            Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
            return is_eq_pair(a, a0, a1) && is_eq_pair(b, b0, b1) && a0 != a1 &&
                   fmt_term(a0) != fmt_term(a1) && a0 == b1 && a1 == b0;
        };

        std::vector<int> match_to(base_lits.size(), -1);
        std::vector<int> bridge_kind(base_lits.size(), 0);
        std::vector<bool> used(target_lits.size(), false);
        std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> seen_base;
        for (size_t i = 0; i < base_lits.size(); ++i) {
            Term* bl = unwrap_annot(base_lits[i]);
            Term* bl_nn = strip_double_nots(bl);
            Term* bl_l = lift_proxies_fn ? lift_proxies_fn(bl, nullptr) : bl;
            Term* bl_nn_l = (bl_nn != bl && lift_proxies_fn) ? lift_proxies_fn(bl_nn, nullptr) : bl_l;
            bool b_neg = false;
            Term* b_atom = strip_neg(bl, b_neg);
            bool bl_neg = false;
            Term* bl_atom = strip_neg(bl_l, bl_neg);
            bool bn_neg = false;
            Term* bn_atom = strip_neg(bl_nn, bn_neg);
            bool bnl_neg = false;
            Term* bnl_atom = strip_neg(bl_nn_l, bnl_neg);
            int hit = -1;
            int bk = 0;
            // Priority 0: exact verbatim (or proxy-lifted) Term* match.
            for (size_t j = 0; j < target_lits.size(); ++j) {
                Term* tl = unwrap_annot(target_lits[j]);
                if (!used[j] && (tl == bl || tl == bl_l)) {
                    hit = static_cast<int>(j); bk = 0; break;
                }
            }
            // Priority 3: double negation strip (`(not (not X))` -> `X`).
            if (hit < 0) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    int pairs = 0;
                    if (!used[j] && (is_double_not_of(bl, target_lits[j], pairs) ||
                                     (bl_l != bl && is_double_not_of(bl_l, target_lits[j], pairs)))) {
                        hit = static_cast<int>(j); bk = 3; break;
                    }
                }
            }
            // Priority 4: flipped equality (`(= a b)` <-> `(= b a)`).
            if (hit < 0) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (!used[j] && (is_flipped_eq(bl, target_lits[j]) ||
                                     (bl_l != bl && is_flipped_eq(bl_l, target_lits[j])))) {
                        hit = static_cast<int>(j); bk = 4; break;
                    }
                }
            }
            // Priority 6: double-negation strip + flipped equality (`(not (not (= a b)))` -> `(= b a)`).
            if (hit < 0 && bl_nn != bl) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (!used[j] && (is_flipped_eq(bl_nn, target_lits[j]) ||
                                     (bl_nn_l != bl_nn && is_flipped_eq(bl_nn_l, target_lits[j])))) {
                        hit = static_cast<int>(j); bk = 6; break;
                    }
                }
            }
            // Priority 1: Bool proxy (`(= true p)` / `(= false p)`).
            if (hit < 0) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    bool tmp_br = false;
                    if (match_bool_proxy(target_lits[j], b_atom, b_neg, tmp_br) ||
                        (bl_l != bl && match_bool_proxy(target_lits[j], bl_atom, bl_neg, tmp_br))) {
                        if (tmp_br) { hit = static_cast<int>(j); bk = 1; break; }
                    }
                }
            }
            // Priority 9: double-negation strip + Bool proxy.
            if (hit < 0 && bl_nn != bl) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    bool tmp_br = false;
                    if (match_bool_proxy(target_lits[j], bn_atom, bn_neg, tmp_br) ||
                        (bl_nn_l != bl_nn && match_bool_proxy(target_lits[j], bnl_atom, bnl_neg, tmp_br))) {
                        if (tmp_br) { hit = static_cast<int>(j); bk = 9; break; }
                    }
                }
            }
            // Priority 2/5/7/8: numerically equivalent inequality (including scaled coeffs and Int tightening).
            // Pass A prefers exact tight equivalences (`sum == 0` in Q, or `sum == 1` unit-gap in Int)
            // so a stronger literal cannot steal another target literal's exact slot (e.g. LIA 26811/133756).
            if (hit < 0) {
                auto is_tier_la_pair = [&](Term* tlit, Term* nlit, int tier) -> bool {
                    // tier 0: exact Q negation (`sum==0, st != sn`)
                    // tier 1: exact Int unit-gap negation (`sum==wt, allow_int_tighten=true`)
                    // tier 2: Q boundary overlap (`sum==0, st && sn`)
                    bool int_mode = (tier == 1);
                    SMTAffineTerm at, an;
                    bool st = false, eq_t = false, sn = false, eq_n = false;
                    if (!negated_arith_lit_to_affine_ex(tlit, at, st, eq_t, int_mode) || eq_t) return false;
                    if (!negated_arith_lit_to_affine_ex(nlit, an, sn, eq_n, int_mode) || eq_n) return false;
                    if (at.summands().empty() || an.summands().empty()) return false;
                    auto e0 = *at.summands().begin();
                    auto* vn = an.summands().find_ptr(e0.key);
                    if (!vn || vn->is_zero() || e0.value.signum() * vn->signum() >= 0) return false;
                    Rational wt = vn->abs();
                    Rational wn = e0.value.abs();
                    SMTAffineTerm sum;
                    sum.add(wt, at);
                    sum.add(wn, an);
                    if (!sum.is_constant()) return false;
                    if (tier == 0) return sum.constant().is_zero() && (st != sn);
                    if (tier == 1) {
                        return !st && !sn && sum.constant() == wt && wt == wn &&
                               tlit->sort()->real_sort()->is_bool_sort();
                    }
                    return sum.constant().is_zero() && (st && sn);
                };
                auto try_la_match = [&](Term* cand, int bk_q, int bk_i) -> bool {
                    Term* neg_c = neg_norm_lit(th, cand);
                    std::vector<Rational> cs;
                    for (int tier = 0; tier < 3; ++tier) {
                        for (size_t j = 0; j < target_lits.size(); ++j) {
                            if (!used[j] && is_tier_la_pair(target_lits[j], neg_c, tier)) {
                                hit = static_cast<int>(j);
                                bk = (tier == 1) ? bk_i : bk_q;
                                return true;
                            }
                        }
                    }
                    for (size_t j = 0; j < target_lits.size(); ++j) {
                        if (used[j]) continue;
                        if (is_exact_farkas_ex({target_lits[j], neg_c}, {Rational::one(), Rational::one()}, false) ||
                            (solve_farkas_coeffs_mode({target_lits[j], neg_c}, false, cs) &&
                             cs.size() == 2 && !cs[0].is_zero() && !cs[1].is_zero())) {
                            hit = static_cast<int>(j);
                            bk = bk_q;
                            return true;
                        }
                    }
                    for (size_t j = 0; j < target_lits.size(); ++j) {
                        if (used[j]) continue;
                        if (is_exact_farkas_ex({target_lits[j], neg_c}, {Rational::one(), Rational::one()}, true) ||
                            (solve_farkas_coeffs_mode({target_lits[j], neg_c}, true, cs) &&
                             cs.size() == 2 && !cs[0].is_zero() && !cs[1].is_zero())) {
                            hit = static_cast<int>(j);
                            bk = bk_i;
                            return true;
                        }
                    }
                    return false;
                };
                if (!try_la_match(bl_l, 2, 5) && bl_nn != bl) {
                    try_la_match(bl_nn_l, 7, 8);
                }
            }
            // Priority 10: affine equality equivalence (e.g. `(= (+ x (* -1 2)) -1)` <-> `(= -1 (+ x (* 2 -1)))`).
            if (hit < 0) {
                bool bn_neg_eq = is_app_named(bl_nn_l, smtlib::NOT) && bl_nn_l->as_app()->num_params() == 1;
                Term* b_eq_at = bn_neg_eq ? unwrap_annot(bl_nn_l->as_app()->param(0)) : bl_nn_l;
                Term *ba = nullptr, *bb = nullptr;
                if (!bn_neg_eq && is_eq_pair(b_eq_at, ba, bb) &&
                    ba->sort()->real_sort()->is_numeric_sort() && bb->sort()->real_sort()->is_numeric_sort()) {
                    SMTAffineTerm db = SMTAffineTerm::from_term(ba);
                    db.add(Rational::mone(), SMTAffineTerm::from_term(bb));
                    for (size_t j = 0; j < target_lits.size(); ++j) {
                        if (used[j]) continue;
                        Term* tl = unwrap_annot(target_lits[j]);
                        Term *ta = nullptr, *tb = nullptr;
                        if (!is_eq_pair(tl, ta, tb) ||
                            !ta->sort()->real_sort()->is_numeric_sort() ||
                            !tb->sort()->real_sort()->is_numeric_sort()) continue;
                        SMTAffineTerm dt = SMTAffineTerm::from_term(ta);
                        dt.add(Rational::mone(), SMTAffineTerm::from_term(tb));
                        SMTAffineTerm dp = dt; dp.add(Rational::mone(), db);
                        SMTAffineTerm dm = dt; dm.add(Rational::one(), db);
                        if (dp.is_zero() || dm.is_zero()) {
                            hit = static_cast<int>(j);
                            bk = 10;
                            break;
                        }
                    }
                }
            }
            if (hit >= 0) {
                used[static_cast<size_t>(hit)] = true;
                match_to[i] = hit;
                bridge_kind[i] = bk;
                seen_base[bl] = hit;
            } else if (seen_base.count(bl)) {
                match_to[i] = -4;
            } else if (!bn_neg && bn_atom == th.false_term() && bl_nn == th.false_term()) {
                match_to[i] = -2;
                seen_base[bl] = -2;
            } else if (bn_neg && bn_atom == th.true_term() && bl_nn == th.term(th.not_fun(), th.true_term())) {
                match_to[i] = -3;
                seen_base[bl] = -3;
            } else {
                // Check constant-false literal drop (`(not (= t t))` or valid `(not bl)` in Q-arith).
                bool dropped = false;
                if (bn_neg) {
                    Term *ea = nullptr, *eb = nullptr;
                    if (is_eq_pair(bn_atom, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb))) {
                        match_to[i] = -5;
                        seen_base[bl] = -5;
                        dropped = true;
                    }
                }
                if (!dropped) {
                    Term* neg_bnl = (is_app_named(bl_nn_l, smtlib::NOT) && bl_nn_l->as_app()->num_params() == 1)
                        ? unwrap_annot(bl_nn_l->as_app()->param(0))
                        : th.term(th.not_fun(), bl_nn_l);
                    if (is_exact_farkas_ex({neg_bnl}, {Rational::one()}, false) ||
                        is_const_false_num_eq(bl_nn_l)) {
                        match_to[i] = -6;
                        seen_base[bl] = -6;
                        dropped = true;
                    }
                }
                if (!dropped) {
                    std::function<Term*(Term*, int)> fold_const_ite_pure = [&](Term* t, int depth) -> Term* {
                        t = unwrap_annot(t);
                        if (!t || depth > 16 || !t->is_application()) return t;
                        const auto* app = t->as_app();
                        std::string_view nm = app->function()->name();
                        if (nm == smtlib::ITE && app->num_params() == 3) {
                            Term* c = unwrap_annot(app->param(0));
                            if (c == th.true_term()) return fold_const_ite_pure(app->param(1), depth + 1);
                            if (c == th.false_term()) return fold_const_ite_pure(app->param(2), depth + 1);
                            return t;
                        }
                        if (nm != smtlib::PLUS && nm != smtlib::MINUS && nm != smtlib::MUL &&
                            nm != smtlib::EQUALS && nm != smtlib::LEQ && nm != smtlib::LT &&
                            nm != smtlib::GEQ && nm != smtlib::GT) {
                            return t;
                        }
                        bool changed = false;
                        std::vector<Term*> nps;
                        nps.reserve(app->num_params());
                        for (Term* ch : app->parameters()) {
                            Term* fc = fold_const_ite_pure(ch, depth + 1);
                            if (fc != ch) changed = true;
                            nps.push_back(fc);
                        }
                        return changed ? th.term(app->function(), nps) : t;
                    };
                    bool bn_is_not = is_app_named(bl_nn, smtlib::NOT) && bl_nn->as_app()->num_params() == 1;
                    Term* bn_body = bn_is_not ? unwrap_annot(bl_nn->as_app()->param(0)) : bl_nn;
                    if (bn_body && bn_body->is_application() && bn_body->as_app()->num_params() == 2) {
                        std::string_view nm = bn_body->as_app()->function()->name();
                        if (nm == smtlib::EQUALS || nm == smtlib::LEQ || nm == smtlib::LT ||
                            nm == smtlib::GEQ || nm == smtlib::GT) {
                            Term* p0 = unwrap_annot(bn_body->as_app()->param(0));
                            Term* p1 = unwrap_annot(bn_body->as_app()->param(1));
                            Term* f0 = fold_const_ite_pure(p0, 0);
                            Term* f1 = fold_const_ite_pure(p1, 0);
                            if (f0 != p0 || f1 != p1) {
                                Term* f_atom = th.term(bn_body->as_app()->function(), f0, f1);
                                Term* f_lit = bn_is_not ? th.term(th.not_fun(), f_atom) : f_atom;
                                Term* f_neg = bn_is_not ? f_atom : th.term(th.not_fun(), f_atom);
                                if (is_exact_farkas_ex({f_neg}, {Rational::one()}, false) ||
                                    is_const_false_num_eq(f_lit) ||
                                    (bn_is_not && (f0 == f1 || fmt_term(f0) == fmt_term(f1)))) {
                                    match_to[i] = -7;
                                    seen_base[bl] = -7;
                                    dropped = true;
                                }
                            }
                        }
                    }
                }
                if (!dropped) return {};
            }
        }
        for (bool u : used) if (!u) return {};
        std::string cur_id = "t" + std::to_string(next_t++);
        step_buf << "(step " << cur_id << " " << fmt_clause(base_lits) << " :rule " << rule_name;
        if (!rule_args.empty()) step_buf << " :args (" << rule_args << ")";
        step_buf << ")\n";
        ++stats.total_steps;
        ++stats.verified_rules;
        std::vector<Term*> cur = base_lits;
        auto emit_strip_double_nots = [&](Term* start_bl, Term* stop_tgt) -> Term* {
            Term* step_bl = start_bl;
            while (step_bl != stop_tgt && is_app_named(step_bl, smtlib::NOT) && step_bl->as_app()->num_params() == 1) {
                Term* mid = unwrap_annot(step_bl->as_app()->param(0));
                if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
                Term* next_bl = unwrap_annot(mid->as_app()->param(0));
                Term* not_step_bl = th.term(th.not_fun(), step_bl);
                std::string s_nn = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_nn << " " << fmt_clause({not_step_bl, next_bl}) << " :rule not_not)\n";
                ++stats.total_steps; ++stats.verified_rules;
                std::vector<Term*> nxt;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                for (Term* x : cur) if (x != step_bl && seen.insert(x).second) nxt.push_back(x);
                if (seen.insert(next_bl).second) nxt.push_back(next_bl);
                std::string rid = "t" + std::to_string(next_t++);
                step_buf << "(step " << rid << " " << fmt_clause(nxt)
                         << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                ++stats.total_steps; ++stats.resolution_steps;
                cur_id = std::move(rid);
                cur = std::move(nxt);
                step_bl = next_bl;
            }
            return step_bl;
        };
        for (size_t i = 0; i < base_lits.size(); ++i) {
            if (match_to[i] == -4 || (match_to[i] >= 0 && bridge_kind[i] == 0)) continue;
            Term* bl = unwrap_annot(base_lits[i]);
            if (std::find(cur.begin(), cur.end(), bl) == cur.end()) continue;
            if (match_to[i] >= 0 && bridge_kind[i] == 3) {
                Term* tgt = unwrap_annot(target_lits[static_cast<size_t>(match_to[i])]);
                emit_strip_double_nots(bl, tgt);
                continue;
            }
            int eff_bk = bridge_kind[i];
            Term* eff_bl = bl;
            if (match_to[i] >= 0 && (eff_bk == 6 || eff_bk == 7 || eff_bk == 8 || eff_bk == 9)) {
                Term* nn_tgt = strip_double_nots(bl);
                eff_bl = emit_strip_double_nots(bl, nn_tgt);
                if (eff_bl != nn_tgt) return {};
                if (eff_bk == 6) eff_bk = 4;
                else if (eff_bk == 7) eff_bk = 2;
                else if (eff_bk == 8) eff_bk = 5;
                else eff_bk = 1;
            }
            std::string prem_id;
            Term* add_lit = nullptr;
            if (match_to[i] >= 0 && eff_bk == 4) {
                add_lit = unwrap_annot(target_lits[static_cast<size_t>(match_to[i])]);
                Term* bl_l = lift_proxies_fn ? lift_proxies_fn(eff_bl, nullptr) : eff_bl;
                if (bl_l != eff_bl) {
                    bool bn = false;
                    Term* bat = strip_neg(eff_bl, bn);
                    Term *ba = nullptr, *bb = nullptr;
                    if (is_eq_pair(bat, ba, bb)) {
                        Term* sw = th.mk_eq(bb, ba);
                        add_lit = bn ? th.term(th.not_fun(), sw) : sw;
                    }
                }
                prem_id = emit_eq_symm_bridge(eff_bl, add_lit);
                if (prem_id.empty()) return {};
            } else if (match_to[i] >= 0 && eff_bk == 1) {
                bool b_neg = false;
                Term* b_atom = strip_neg(eff_bl, b_neg);
                add_lit = target_lits[static_cast<size_t>(match_to[i])];
                prem_id = emit_bool_proxy_bridge(add_lit, b_atom, b_neg);
            } else if (match_to[i] >= 0 && (eff_bk == 2 || eff_bk == 5)) {
                add_lit = target_lits[static_cast<size_t>(match_to[i])];
                Term* bl_l = lift_proxies_fn ? lift_proxies_fn(eff_bl, nullptr) : eff_bl;
                if (bl_l != eff_bl) {
                    Term* neg_bl = (is_app_named(eff_bl, smtlib::NOT) && eff_bl->as_app()->num_params() == 1)
                        ? unwrap_annot(eff_bl->as_app()->param(0))
                        : th.term(th.not_fun(), eff_bl);
                    Term* neg_l = (is_app_named(bl_l, smtlib::NOT) && bl_l->as_app()->num_params() == 1)
                        ? unwrap_annot(bl_l->as_app()->param(0))
                        : th.term(th.not_fun(), bl_l);
                    std::vector<Rational> cs;
                    if (is_exact_farkas_ex({add_lit, neg_l}, {Rational::one(), Rational::one()}, false)) {
                        prem_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << prem_id << " " << fmt_clause({add_lit, neg_bl})
                                 << " :rule la_generic :args (1 1))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    } else if (solve_farkas_coeffs_mode({add_lit, neg_l}, false, cs)) {
                        prem_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << prem_id << " " << fmt_clause({add_lit, neg_bl})
                                 << " :rule la_generic :args (" << fmt_la_generic_args({add_lit, neg_l}, cs) << "))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    } else if (eff_bk == 5 &&
                               (is_exact_farkas_ex({add_lit, neg_l}, {Rational::one(), Rational::one()}, true) ||
                                solve_farkas_coeffs_mode({add_lit, neg_l}, true, cs))) {
                        prem_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << prem_id << " " << fmt_clause({add_lit, neg_bl})
                                 << " :rule lia_generic)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    }
                } else {
                    prem_id = try_emit_la_equiv_bridge(add_lit, eff_bl, eff_bk == 5);
                }
                if (prem_id.empty()) return {};
            } else if (match_to[i] >= 0 && eff_bk == 10) {
                add_lit = unwrap_annot(target_lits[static_cast<size_t>(match_to[i])]);
                Term* bl_l = lift_proxies_fn ? lift_proxies_fn(eff_bl, nullptr) : eff_bl;
                Term* neg_bl = th.term(th.not_fun(), eff_bl);
                Term* neg_bl_l = th.term(th.not_fun(), bl_l);
                Term *ta = nullptr, *tb = nullptr;
                if (!is_eq_pair(add_lit, ta, tb)) return {};
                Sort* ls1[2] = {ta->sort(), tb->sort()};
                Sort* ls2[2] = {tb->sort(), ta->sort()};
                FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
                FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
                if (!le_f1 || !le_f2) return {};
                Term* le_ab = th.term(le_f1, ta, tb);
                Term* le_ba = th.term(le_f2, tb, ta);
                Term* nle_ab = th.term(th.not_fun(), le_ab);
                Term* nle_ba = th.term(th.not_fun(), le_ba);
                std::vector<Rational> c1, c2;
                bool ok1 = is_exact_farkas_ex({le_ab, neg_bl_l}, {Rational::one(), Rational::one()}, false)
                    ? (c1 = {Rational::one(), Rational::one()}, true)
                    : (is_exact_farkas_ex({le_ab, neg_bl_l}, {Rational::one(), Rational::mone()}, false)
                       ? (c1 = {Rational::one(), Rational::mone()}, true)
                       : solve_farkas_coeffs_mode({le_ab, neg_bl_l}, false, c1));
                bool ok2 = is_exact_farkas_ex({le_ba, neg_bl_l}, {Rational::one(), Rational::one()}, false)
                    ? (c2 = {Rational::one(), Rational::one()}, true)
                    : (is_exact_farkas_ex({le_ba, neg_bl_l}, {Rational::one(), Rational::mone()}, false)
                       ? (c2 = {Rational::one(), Rational::mone()}, true)
                       : solve_farkas_coeffs_mode({le_ba, neg_bl_l}, false, c2));
                if (!ok1 || !ok2) return {};
                std::string raw_d = "t" + std::to_string(next_t++);
                std::string s0 = "t" + std::to_string(next_t++);
                std::string s1 = "t" + std::to_string(next_t++);
                std::string s2 = "t" + std::to_string(next_t++);
                std::string s3 = "t" + std::to_string(next_t++);
                std::string s4 = "t" + std::to_string(next_t++);
                step_buf << "(step " << raw_d << " (cl (or " << fmt_term(add_lit)
                         << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                         << ")) :rule la_disequality)\n";
                step_buf << "(step " << s0 << " " << fmt_clause({add_lit, nle_ab, nle_ba})
                         << " :rule or :premises (" << raw_d << "))\n";
                step_buf << "(step " << s1 << " " << fmt_clause({le_ab, neg_bl})
                         << " :rule la_generic :args (" << fmt_la_generic_args({le_ab, neg_bl_l}, c1) << "))\n";
                step_buf << "(step " << s2 << " " << fmt_clause({le_ba, neg_bl})
                         << " :rule la_generic :args (" << fmt_la_generic_args({le_ba, neg_bl_l}, c2) << "))\n";
                step_buf << "(step " << s3 << " " << fmt_clause({add_lit, nle_ba, neg_bl})
                         << " :rule resolution :premises (" << s0 << " " << s1 << "))\n";
                step_buf << "(step " << s4 << " " << fmt_clause({add_lit, neg_bl})
                         << " :rule resolution :premises (" << s3 << " " << s2 << "))\n";
                stats.total_steps += 6; stats.verified_rules += 4; stats.resolution_steps += 2;
                prem_id = std::move(s4);
            } else if (match_to[i] == -2) {
                Term* nn_bl = strip_double_nots(bl);
                eff_bl = emit_strip_double_nots(bl, nn_bl);
                if (eff_bl != nn_bl) return {};
                prem_id = get_false_id();
            } else if (match_to[i] == -3) {
                Term* nn_bl = strip_double_nots(bl);
                eff_bl = emit_strip_double_nots(bl, nn_bl);
                if (eff_bl != nn_bl) return {};
                prem_id = get_true_id();
            } else if (match_to[i] == -5) {
                Term* nn_bl = strip_double_nots(bl);
                eff_bl = emit_strip_double_nots(bl, nn_bl);
                if (eff_bl != nn_bl || !is_app_named(eff_bl, smtlib::NOT) || eff_bl->as_app()->num_params() != 1) {
                    return {};
                }
                Term* eq_at = unwrap_annot(eff_bl->as_app()->param(0));
                prem_id = "t" + std::to_string(next_t++);
                step_buf << "(step " << prem_id << " (cl " << fmt_term(eq_at) << ") :rule eq_reflexive)\n";
                ++stats.total_steps; ++stats.verified_rules;
            } else if (match_to[i] == -6) {
                Term* nn_bl = strip_double_nots(bl);
                eff_bl = emit_strip_double_nots(bl, nn_bl);
                if (eff_bl != nn_bl) return {};
                Term* neg_eff = (is_app_named(eff_bl, smtlib::NOT) && eff_bl->as_app()->num_params() == 1)
                    ? unwrap_annot(eff_bl->as_app()->param(0))
                    : th.term(th.not_fun(), eff_bl);
                prem_id = "t" + std::to_string(next_t++);
                step_buf << "(step " << prem_id << " (cl " << fmt_term(neg_eff) << ") :rule la_generic :args (1))\n";
                ++stats.total_steps; ++stats.verified_rules;
            } else if (match_to[i] == -7) {
                Term* nn_bl = strip_double_nots(bl);
                eff_bl = emit_strip_double_nots(bl, nn_bl);
                if (eff_bl != nn_bl) return {};
                std::function<std::pair<std::string, Term*>(Term*, int)> emit_fold_ite =
                    [&](Term* t, int depth) -> std::pair<std::string, Term*> {
                    t = unwrap_annot(t);
                    if (!t || depth > 16 || !t->is_application()) return {"", t};
                    const auto* app = t->as_app();
                    std::string_view nm = app->function()->name();
                    if (nm == smtlib::ITE && app->num_params() == 3) {
                        Term* c = unwrap_annot(app->param(0));
                        if (c == th.true_term() || c == th.false_term()) {
                            Term* br = unwrap_annot(c == th.true_term() ? app->param(1) : app->param(2));
                            std::string s_is = "t" + std::to_string(next_t++);
                            Term* eq_tb = raw_eq(th, t, br);
                            step_buf << "(step " << s_is << " (cl " << fmt_term(eq_tb) << ") :rule ite_simplify)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            auto [bid, bf] = emit_fold_ite(br, depth + 1);
                            if (bid.empty() || bf == br) return {s_is, br};
                            Term* eq_bf = raw_eq(th, br, bf);
                            Term* eq_tf = raw_eq(th, t, bf);
                            std::string s_tr = "t" + std::to_string(next_t++);
                            std::string s_r1 = "t" + std::to_string(next_t++);
                            std::string s_r2 = "t" + std::to_string(next_t++);
                            Term* n_tb = th.term(th.not_fun(), eq_tb);
                            Term* n_bf = th.term(th.not_fun(), eq_bf);
                            step_buf << "(step " << s_tr << " " << fmt_clause({n_tb, n_bf, eq_tf}) << " :rule eq_transitive)\n";
                            step_buf << "(step " << s_r1 << " " << fmt_clause({n_bf, eq_tf})
                                     << " :rule resolution :premises (" << s_tr << " " << s_is << "))\n";
                            step_buf << "(step " << s_r2 << " (cl " << fmt_term(eq_tf)
                                     << ") :rule resolution :premises (" << s_r1 << " " << bid << "))\n";
                            stats.total_steps += 3; ++stats.verified_rules; stats.resolution_steps += 2;
                            return {s_r2, bf};
                        }
                        return {"", t};
                    }
                    if (nm != smtlib::PLUS && nm != smtlib::MINUS && nm != smtlib::MUL) return {"", t};
                    std::vector<std::string> cids;
                    std::vector<Term*> nps;
                    bool changed = false;
                    for (Term* ch : app->parameters()) {
                        auto [cid, fc] = emit_fold_ite(ch, depth + 1);
                        if (fc != ch) changed = true;
                        cids.push_back(std::move(cid));
                        nps.push_back(fc);
                    }
                    if (!changed) return {"", t};
                    Term* tf = th.term(app->function(), nps);
                    Term* eq_t_tf = raw_eq(th, t, tf);
                    std::vector<Term*> cg_cl;
                    std::vector<std::string> prems;
                    for (size_t k = 0; k < nps.size(); ++k) {
                        Term* pk = unwrap_annot(app->param(k));
                        Term* eqk = raw_eq(th, pk, nps[k]);
                        cg_cl.push_back(th.term(th.not_fun(), eqk));
                        if (cids[k].empty()) {
                            std::string s_rf = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_rf << " (cl " << fmt_term(eqk) << ") :rule eq_reflexive)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            prems.push_back(s_rf);
                        } else {
                            prems.push_back(cids[k]);
                        }
                    }
                    cg_cl.push_back(eq_t_tf);
                    std::string cid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << cid << " " << fmt_clause(cg_cl) << " :rule eq_congruent)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    std::vector<Term*> orig_cg = cg_cl;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> resolved_eqs;
                    for (size_t k = 0; k < nps.size(); ++k) {
                        Term* drop = orig_cg[k];
                        if (!resolved_eqs.insert(drop).second) continue;
                        std::vector<Term*> nxt;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* x : cg_cl) if (x != drop && seen.insert(x).second) nxt.push_back(x);
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                 << " :rule resolution :premises (" << cid << " " << prems[k] << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cid = std::move(rid);
                        cg_cl = std::move(nxt);
                    }
                    return {cid, tf};
                };
                bool bn_is_not = is_app_named(eff_bl, smtlib::NOT) && eff_bl->as_app()->num_params() == 1;
                Term* bn_body = bn_is_not ? unwrap_annot(eff_bl->as_app()->param(0)) : eff_bl;
                Term* p0 = unwrap_annot(bn_body->as_app()->param(0));
                Term* p1 = unwrap_annot(bn_body->as_app()->param(1));
                auto [id0, f0] = emit_fold_ite(p0, 0);
                auto [id1, f1] = emit_fold_ite(p1, 0);
                Term* eq0 = raw_eq(th, p0, f0);
                Term* eq1 = raw_eq(th, p1, f1);
                if (id0.empty()) {
                    id0 = "t" + std::to_string(next_t++);
                    step_buf << "(step " << id0 << " (cl " << fmt_term(eq0) << ") :rule eq_reflexive)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                }
                if (id1.empty()) {
                    id1 = "t" + std::to_string(next_t++);
                    step_buf << "(step " << id1 << " (cl " << fmt_term(eq1) << ") :rule eq_reflexive)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                }
                Term* f_atom = th.term(bn_body->as_app()->function(), f0, f1);
                Term* f_neg = bn_is_not ? f_atom : th.term(th.not_fun(), f_atom);
                std::string s_base = "t" + std::to_string(next_t++);
                if (bn_is_not && is_app_named(f_atom, smtlib::EQUALS) &&
                    (f0 == f1 || fmt_term(f0) == fmt_term(f1))) {
                    step_buf << "(step " << s_base << " (cl " << fmt_term(f_atom) << ") :rule eq_reflexive)\n";
                } else {
                    step_buf << "(step " << s_base << " (cl " << fmt_term(f_neg) << ") :rule la_generic :args (1))\n";
                }
                ++stats.total_steps; ++stats.verified_rules;
                Term* eq_atoms = raw_eq(th, bn_body, f_atom);
                Term* n_eq0 = th.term(th.not_fun(), eq0);
                Term* n_eq1 = th.term(th.not_fun(), eq1);
                std::string s_cg = "t" + std::to_string(next_t++);
                std::vector<Term*> cg_cl{n_eq0, n_eq1, eq_atoms};
                step_buf << "(step " << s_cg << " " << fmt_clause(cg_cl) << " :rule eq_congruent)\n";
                ++stats.total_steps; ++stats.verified_rules;
                std::string s_cg1 = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_cg1 << " " << fmt_clause({n_eq1, eq_atoms})
                         << " :rule resolution :premises (" << s_cg << " " << id0 << "))\n";
                std::string s_cg2 = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_cg2 << " (cl " << fmt_term(eq_atoms)
                         << ") :rule resolution :premises (" << s_cg1 << " " << id1 << "))\n";
                stats.total_steps += 2; stats.resolution_steps += 2;
                Term* n_eq_atoms = th.term(th.not_fun(), eq_atoms);
                std::string s_ev = "t" + std::to_string(next_t++);
                std::string s_ev1 = "t" + std::to_string(next_t++);
                std::string s_ev2 = "t" + std::to_string(next_t++);
                if (bn_is_not) {
                    // Derive `bn_body` from `f_atom` and `(= bn_body f_atom)`.
                    Term* n_f_atom = th.term(th.not_fun(), f_atom);
                    step_buf << "(step " << s_ev << " " << fmt_clause({n_eq_atoms, bn_body, n_f_atom})
                             << " :rule equiv_pos1)\n";
                    step_buf << "(step " << s_ev1 << " " << fmt_clause({bn_body, n_f_atom})
                             << " :rule resolution :premises (" << s_ev << " " << s_cg2 << "))\n";
                    step_buf << "(step " << s_ev2 << " (cl " << fmt_term(bn_body)
                             << ") :rule resolution :premises (" << s_ev1 << " " << s_base << "))\n";
                } else {
                    // Derive `(not bn_body)` from `(not f_atom)` and `(= bn_body f_atom)`.
                    Term* n_bn = th.term(th.not_fun(), bn_body);
                    step_buf << "(step " << s_ev << " " << fmt_clause({n_eq_atoms, n_bn, f_atom})
                             << " :rule equiv_pos2)\n";
                    step_buf << "(step " << s_ev1 << " " << fmt_clause({n_bn, f_atom})
                             << " :rule resolution :premises (" << s_ev << " " << s_cg2 << "))\n";
                    step_buf << "(step " << s_ev2 << " (cl " << fmt_term(n_bn)
                             << ") :rule resolution :premises (" << s_ev1 << " " << s_base << "))\n";
                }
                stats.total_steps += 3; ++stats.verified_rules; stats.resolution_steps += 2;
                prem_id = std::move(s_ev2);
            } else {
                prem_id = get_true_id();
            }
            std::vector<Term*> nxt;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* x : cur) if (x != eff_bl && seen.insert(x).second) nxt.push_back(x);
            if (add_lit && seen.insert(add_lit).second) nxt.push_back(add_lit);
            std::string rid = "t" + std::to_string(next_t++);
            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                     << " :rule resolution :premises (" << cur_id << " " << prem_id << "))\n";
            ++stats.total_steps;
            ++stats.resolution_steps;
            cur_id = std::move(rid);
            cur = std::move(nxt);
        }
        return cur_id;
    };

    auto unwrap_proxy_target = [&](Term* lit, Term*& out_atom, bool& out_neg) -> bool {
        bool neg = false;
        Term* atom = strip_neg(lit, neg);
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair(atom, a, b)) {
            if (a == th.true_term() && b->sort()->real_sort()->is_bool_sort()) {
                out_atom = b; out_neg = neg; return true;
            }
            if (b == th.true_term() && a->sort()->real_sort()->is_bool_sort()) {
                out_atom = a; out_neg = neg; return true;
            }
            if (a == th.false_term() && b->sort()->real_sort()->is_bool_sort()) {
                out_atom = b; out_neg = !neg; return true;
            }
            if (b == th.false_term() && a->sort()->real_sort()->is_bool_sort()) {
                out_atom = a; out_neg = !neg; return true;
            }
        }
        out_atom = atom;
        out_neg = neg;
        return false;
    };

    auto try_emit_bridged_core = [&](ResoluteRule rule, const std::vector<Term*>& lits) -> std::string {
        auto try_all = [&](const char* rname, const std::string& args,
                           const std::vector<Term*>& base) -> std::string {
            return try_emit_general_core_bridge(rname, args, base, lits);
        };
        auto raw_pos = [&](Term* x) -> Term* { return unwrap_annot(x); };
        auto raw_neg = [&](Term* x) -> Term* { return th.term(th.not_fun(), unwrap_annot(x)); };
        if (rule == ResoluteRule::AND_MINUS && lits.size() <= 2) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                bool is_proxy = unwrap_proxy_target(l, atom, neg);
                if (!neg || !is_app_named(atom, smtlib::AND)) continue;
                auto ps = atom->as_app()->parameters();
                for (size_t i = 0; i < ps.size(); ++i) {
                    if (auto id = try_all("and_pos", std::to_string(i), {raw_neg(atom), raw_pos(ps[i])}); !id.empty()) return id;
                }
                if (lits.size() == 1) {
                    // Single-literal `(not (and ...))`: derive directly when a nested conjunct is
                    // constant-false (e.g. `false`, `(not true)`, `(not (= x x))`, or false arith).
                    auto prove_false_lit = [&](Term* c) -> std::string {
                        c = unwrap_annot(c);
                        if (!c) return {};
                        if (c == th.false_term()) return get_false_id();
                        bool cn = false;
                        Term* catom = strip_neg(c, cn);
                        if (cn && catom == th.true_term() && c == th.term(th.not_fun(), th.true_term())) {
                            return get_true_id();
                        }
                        if (cn) {
                            Term *ea = nullptr, *eb = nullptr;
                            if (is_eq_pair(catom, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb)) &&
                                c == th.term(th.not_fun(), catom)) {
                                std::string rid = "t" + std::to_string(next_t++);
                                step_buf << "(step " << rid << " (cl " << fmt_term(catom) << ") :rule eq_reflexive)\n";
                                ++stats.total_steps; ++stats.verified_rules;
                                return rid;
                            }
                        }
                        Term* neg_c = (is_app_named(c, smtlib::NOT) && c->as_app()->num_params() == 1)
                            ? unwrap_annot(c->as_app()->param(0))
                            : th.term(th.not_fun(), c);
                        if (is_exact_farkas_ex({neg_c}, {Rational::one()}, false) ||
                            is_const_false_num_eq(c)) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(neg_c) << ") :rule la_generic :args (1))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            return rid;
                        }
                        return {};
                    };
                    std::vector<std::pair<Term*, size_t>> chain;
                    size_t visited = 0;
                    std::function<std::string(Term*, int)> dfs_false = [&](Term* cur, int depth) -> std::string {
                        if (depth > 16 || ++visited > 256) return {};
                        cur = unwrap_annot(cur);
                        if (!cur) return {};
                        if (is_app_named(cur, smtlib::AND)) {
                            auto cps = cur->as_app()->parameters();
                            for (size_t i = 0; i < cps.size(); ++i) {
                                chain.emplace_back(cur, i);
                                std::string r = dfs_false(cps[i], depth + 1);
                                if (!r.empty()) return r;
                                chain.pop_back();
                            }
                            return {};
                        }
                        return prove_false_lit(cur);
                    };
                    std::string base_id = dfs_false(atom, 0);
                    if (!base_id.empty() && !chain.empty()) {
                        std::string cur_id = std::move(base_id);
                        for (size_t ci = chain.size(); ci > 0; --ci) {
                            auto [par, idx] = chain[ci - 1];
                            Term* child = unwrap_annot(par->as_app()->param(idx));
                            std::string s_ap = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_ap << " " << fmt_clause({raw_neg(par), child})
                                     << " :rule and_pos :args (" << idx << "))\n";
                            std::string s_r = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_r << " " << fmt_clause({raw_neg(par)})
                                     << " :rule resolution :premises (" << s_ap << " " << cur_id << "))\n";
                            stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                            cur_id = std::move(s_r);
                        }
                        if (!is_proxy || raw_neg(atom) == unwrap_annot(l)) return cur_id;
                        std::string bbr = emit_bool_proxy_bridge(l, atom, true);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_fin << " " << fmt_clause({l})
                                 << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        return s_fin;
                    }
                }
            }
        } else if (rule == ResoluteRule::AND_PLUS) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                unwrap_proxy_target(l, atom, neg);
                if (neg || !is_app_named(atom, smtlib::AND)) continue;
                std::vector<Term*> base{raw_pos(atom)};
                for (Term* p : atom->as_app()->parameters()) base.push_back(raw_neg(p));
                if (auto id = try_all("and_neg", "", base); !id.empty()) return id;
            }
        } else if (rule == ResoluteRule::OR_MINUS) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                bool is_proxy = unwrap_proxy_target(l, atom, neg);
                if (!neg || !is_app_named(atom, smtlib::OR)) continue;
                std::vector<Term*> base{raw_neg(atom)};
                for (Term* p : atom->as_app()->parameters()) base.push_back(raw_pos(p));
                if (auto id = try_all("or_pos", "", base); !id.empty()) return id;
                if (lits.size() == 1) {
                    // Single-literal `(not (or ...))`: derive directly when every disjunct
                    // (recursively across nested `or`s) is constant-false.
                    auto check_false_disj = [&](Term* d) -> int {
                        d = unwrap_annot(d);
                        if (!d) return 0;
                        if (d == th.false_term()) return 1;
                        bool dn = false;
                        Term* da = strip_neg(d, dn);
                        if (dn && da == th.true_term() && d == th.term(th.not_fun(), th.true_term())) return 2;
                        if (dn) {
                            Term *ea = nullptr, *eb = nullptr;
                            if (is_eq_pair(da, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb)) &&
                                d == th.term(th.not_fun(), da)) return 3;
                        }
                        Term* nd = (is_app_named(d, smtlib::NOT) && d->as_app()->num_params() == 1)
                            ? unwrap_annot(d->as_app()->param(0))
                            : th.term(th.not_fun(), d);
                        if (is_exact_farkas_ex({nd}, {Rational::one()}, false) || is_const_false_num_eq(d)) return 4;
                        return 0;
                    };
                    size_t budget = 128;
                    std::function<bool(Term*, int)> all_false = [&](Term* cur, int depth) -> bool {
                        if (depth > 16 || budget == 0) return false;
                        --budget;
                        cur = unwrap_annot(cur);
                        if (!cur) return false;
                        if (is_app_named(cur, smtlib::OR)) {
                            auto cps = cur->as_app()->parameters();
                            if (cps.empty()) return false;
                            for (Term* cp : cps) if (!all_false(cp, depth + 1)) return false;
                            return true;
                        }
                        return check_false_disj(cur) != 0;
                    };
                    std::function<std::string(Term*)> emit_not_all_false = [&](Term* cur) -> std::string {
                        cur = unwrap_annot(cur);
                        if (!is_app_named(cur, smtlib::OR)) {
                            int k = check_false_disj(cur);
                            if (k == 1) return get_false_id();
                            if (k == 2) return get_true_id();
                            if (k == 3) {
                                Term* da = unwrap_annot(cur->as_app()->param(0));
                                std::string rid = "t" + std::to_string(next_t++);
                                step_buf << "(step " << rid << " (cl " << fmt_term(da) << ") :rule eq_reflexive)\n";
                                ++stats.total_steps; ++stats.verified_rules;
                                return rid;
                            }
                            Term* nd = (is_app_named(cur, smtlib::NOT) && cur->as_app()->num_params() == 1)
                                ? unwrap_annot(cur->as_app()->param(0))
                                : th.term(th.not_fun(), cur);
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(nd) << ") :rule la_generic :args (1))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            return rid;
                        }
                        auto cps = cur->as_app()->parameters();
                        std::vector<std::string> sub_ids;
                        sub_ids.reserve(cps.size());
                        for (Term* cp : cps) sub_ids.push_back(emit_not_all_false(cp));
                        std::vector<Term*> cur_cl{raw_neg(cur)};
                        for (Term* cp : cps) cur_cl.push_back(unwrap_annot(cp));
                        std::string cur_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << cur_id << " " << fmt_clause(cur_cl) << " :rule or_pos)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        for (size_t i = 0; i < cps.size(); ++i) {
                            Term* drop = unwrap_annot(cps[i]);
                            if (std::find(cur_cl.begin(), cur_cl.end(), drop) == cur_cl.end()) continue;
                            std::vector<Term*> nxt;
                            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                            for (Term* x : cur_cl) if (x != drop && seen.insert(x).second) nxt.push_back(x);
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                     << " :rule resolution :premises (" << cur_id << " " << sub_ids[i] << "))\n";
                            ++stats.total_steps; ++stats.resolution_steps;
                            cur_id = std::move(rid);
                            cur_cl = std::move(nxt);
                        }
                        return cur_id;
                    };
                    if (all_false(atom, 0)) {
                        std::string cur_id = emit_not_all_false(atom);
                        if (!is_proxy || raw_neg(atom) == unwrap_annot(l)) return cur_id;
                        std::string bbr = emit_bool_proxy_bridge(l, atom, true);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_fin << " " << fmt_clause({l})
                                 << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        return s_fin;
                    }
                }
            }
        } else if (rule == ResoluteRule::OR_PLUS && lits.size() <= 2) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                bool is_proxy = unwrap_proxy_target(l, atom, neg);
                if (neg || !is_app_named(atom, smtlib::OR)) continue;
                auto ps = atom->as_app()->parameters();
                for (size_t i = 0; i < ps.size(); ++i) {
                    if (auto id = try_all("or_neg", std::to_string(i), {raw_pos(atom), raw_neg(ps[i])}); !id.empty()) return id;
                }
                if (lits.size() == 1) {
                    // Single-literal `(or ...)`: derive directly when a nested disjunct is
                    // constant-true (e.g. `true`, `(not false)`, `(= x x)`, or valid arith).
                    auto prove_true_lit = [&](Term* c) -> std::string {
                        c = unwrap_annot(c);
                        if (!c) return {};
                        if (c == th.true_term()) return get_true_id();
                        bool cn = false;
                        Term* catom = strip_neg(c, cn);
                        if (cn && catom == th.false_term() && c == th.term(th.not_fun(), th.false_term())) {
                            return get_false_id();
                        }
                        if (!cn) {
                            Term *ea = nullptr, *eb = nullptr;
                            if (is_eq_pair(catom, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb))) {
                                std::string rid = "t" + std::to_string(next_t++);
                                step_buf << "(step " << rid << " (cl " << fmt_term(catom) << ") :rule eq_reflexive)\n";
                                ++stats.total_steps; ++stats.verified_rules;
                                return rid;
                            }
                        }
                        if (is_exact_farkas_ex({c}, {Rational::one()}, false)) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(c) << ") :rule la_generic :args (1))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            return rid;
                        }
                        return {};
                    };
                    std::vector<std::pair<Term*, size_t>> chain;
                    size_t visited = 0;
                    std::function<std::string(Term*, int)> dfs_true = [&](Term* cur, int depth) -> std::string {
                        if (depth > 16 || ++visited > 256) return {};
                        cur = unwrap_annot(cur);
                        if (!cur) return {};
                        if (is_app_named(cur, smtlib::OR)) {
                            auto cps = cur->as_app()->parameters();
                            for (size_t i = 0; i < cps.size(); ++i) {
                                chain.emplace_back(cur, i);
                                std::string r = dfs_true(cps[i], depth + 1);
                                if (!r.empty()) return r;
                                chain.pop_back();
                            }
                            return {};
                        }
                        return prove_true_lit(cur);
                    };
                    std::string base_id = dfs_true(atom, 0);
                    if (!base_id.empty() && !chain.empty()) {
                        std::string cur_id = std::move(base_id);
                        for (size_t ci = chain.size(); ci > 0; --ci) {
                            auto [par, idx] = chain[ci - 1];
                            Term* child = unwrap_annot(par->as_app()->param(idx));
                            std::string s_on = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_on << " " << fmt_clause({raw_pos(par), raw_neg(child)})
                                     << " :rule or_neg :args (" << idx << "))\n";
                            std::string s_r = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_r << " " << fmt_clause({raw_pos(par)})
                                     << " :rule resolution :premises (" << s_on << " " << cur_id << "))\n";
                            stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                            cur_id = std::move(s_r);
                        }
                        if (!is_proxy || raw_pos(atom) == unwrap_annot(l)) return cur_id;
                        std::string bbr = emit_bool_proxy_bridge(l, atom, false);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_fin << " " << fmt_clause({l})
                                 << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        return s_fin;
                    }
                }
            }
        } else if (rule == ResoluteRule::IMP_MINUS && lits.size() <= 3) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                unwrap_proxy_target(l, atom, neg);
                if (!neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() != 2) continue;
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                if (auto id = try_all("implies_pos", "", {raw_neg(atom), raw_neg(a), raw_pos(b)}); !id.empty()) return id;
            }
        } else if (rule == ResoluteRule::IMP_PLUS && lits.size() <= 2) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                unwrap_proxy_target(l, atom, neg);
                if (neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() != 2) continue;
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                if (auto id = try_all("implies_neg1", "", {raw_pos(atom), raw_pos(a)}); !id.empty()) return id;
                if (auto id = try_all("implies_neg2", "", {raw_pos(atom), raw_neg(b)}); !id.empty()) return id;
            }
        } else if (rule == ResoluteRule::XOR_MINUS && lits.size() <= 3) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                unwrap_proxy_target(l, atom, neg);
                if (!neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() != 2) continue;
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                if (auto id = try_all("xor_pos1", "", {raw_neg(atom), raw_pos(a), raw_pos(b)}); !id.empty()) return id;
                if (auto id = try_all("xor_pos2", "", {raw_neg(atom), raw_neg(a), raw_neg(b)}); !id.empty()) return id;
            }
        } else if (rule == ResoluteRule::XOR_PLUS && lits.size() <= 3) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                unwrap_proxy_target(l, atom, neg);
                if (neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() != 2) continue;
                Term* a = atom->as_app()->param(0);
                Term* b = atom->as_app()->param(1);
                if (auto id = try_all("xor_neg1", "", {raw_pos(atom), raw_pos(a), raw_neg(b)}); !id.empty()) return id;
                if (auto id = try_all("xor_neg2", "", {raw_pos(atom), raw_neg(a), raw_pos(b)}); !id.empty()) return id;
            }
        } else if ((rule == ResoluteRule::IFF_MINUS1 || rule == ResoluteRule::IFF_MINUS2 || rule == ResoluteRule::EQ_MINUS) && lits.size() <= 3) {
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) continue;
                if (auto id = try_all("equiv_pos1", "", {raw_neg(atom), raw_pos(a), raw_neg(b)}); !id.empty()) return id;
                if (auto id = try_all("equiv_pos2", "", {raw_neg(atom), raw_neg(a), raw_pos(b)}); !id.empty()) return id;
            }
        } else if ((rule == ResoluteRule::IFF_PLUS1 || rule == ResoluteRule::IFF_PLUS2 || rule == ResoluteRule::EQ_PLUS) && lits.size() <= 3) {
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) continue;
                if (auto id = try_all("equiv_neg1", "", {raw_pos(atom), raw_neg(a), raw_neg(b)}); !id.empty()) return id;
                if (auto id = try_all("equiv_neg2", "", {raw_pos(atom), raw_pos(a), raw_pos(b)}); !id.empty()) return id;
            }
        } else if ((rule == ResoluteRule::ITE1 || rule == ResoluteRule::ITE2) && lits.size() <= 3) {
            for (Term* l : lits) {
                Term* atom = nullptr; bool neg = false;
                unwrap_proxy_target(l, atom, neg);
                if (!is_app_named(atom, smtlib::ITE) || atom->as_app()->num_params() != 3) continue;
                Term* c = atom->as_app()->param(0);
                Term* t = atom->as_app()->param(1);
                Term* e = atom->as_app()->param(2);
                if (!t->sort()->real_sort()->is_bool_sort()) continue;
                if (neg) {
                    if (auto id = try_all("ite_pos1", "", {raw_neg(atom), raw_pos(c), raw_pos(e)}); !id.empty()) return id;
                    if (auto id = try_all("ite_pos2", "", {raw_neg(atom), raw_neg(c), raw_pos(t)}); !id.empty()) return id;
                } else {
                    if (auto id = try_all("ite_neg1", "", {raw_pos(atom), raw_pos(c), raw_neg(e)}); !id.empty()) return id;
                    if (auto id = try_all("ite_neg2", "", {raw_pos(atom), raw_neg(c), raw_neg(t)}); !id.empty()) return id;
                }
            }
        } else if (rule == ResoluteRule::DISTINCT_MINUS && lits.size() == 2) {
            // (cl (not (distinct x_0 ... x_{n-1})) (not (= x_i x_j)))
            for (size_t k = 0; k < 2; ++k) {
                bool neg = false;
                Term* d_atom = strip_neg(lits[k], neg);
                if (!neg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
                auto ps = d_atom->as_app()->parameters();
                bool o_neg = false;
                Term* eq_atom = strip_neg(lits[1 - k], o_neg);
                Term *ea = nullptr, *eb = nullptr;
                if (!o_neg || !is_eq_pair(eq_atom, ea, eb)) continue;
                std::vector<Term*> neqs;
                int target_idx = -1;
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        Term* neq_ij = th.term(th.not_fun(), th.mk_eq(ps[i], ps[j]));
                        if ((ps[i] == ea && ps[j] == eb) || (ps[i] == eb && ps[j] == ea)) {
                            target_idx = static_cast<int>(neqs.size());
                        }
                        neqs.push_back(neq_ij);
                    }
                }
                if (target_idx < 0 || neqs.empty()) continue;
                Term* rhs = (neqs.size() == 1) ? neqs[0] : th.term(th.and_fun(), neqs);
                Term* def_eq = th.mk_eq(d_atom, rhs);
                std::string s_def = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_def << " " << fmt_clause({def_eq}) << " :rule distinct_elim)\n";
                std::string s_ep = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                         << " " << fmt_term(lits[k]) << " " << fmt_term(rhs) << ") :rule equiv_pos2)\n";
                std::string s_imp = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_imp << " (cl " << fmt_term(lits[k]) << " " << fmt_term(rhs)
                         << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                stats.total_steps += 3;
                stats.verified_rules += 2;
                ++stats.resolution_steps;
                if (neqs.size() == 1) {
                    if (unwrap_annot(rhs) == unwrap_annot(lits[1 - k])) return s_imp;
                    std::string ebr = emit_eq_symm_bridge(rhs, unwrap_annot(lits[1 - k]));
                    if (ebr.empty()) return {};
                    std::string s_sym = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_sym << " " << fmt_clause(lits)
                             << " :rule resolution :premises (" << s_imp << " " << ebr << "))\n";
                    ++stats.total_steps;
                    ++stats.resolution_steps;
                    return s_sym;
                }
                std::string s_ap = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_ap << " (cl " << fmt_term(neg_norm_lit(th, rhs))
                         << " " << fmt_term(lits[1 - k]) << ") :rule and_pos :args (" << target_idx << "))\n";
                std::string s_out = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_out << " " << fmt_clause(lits)
                         << " :rule resolution :premises (" << s_imp << " " << s_ap << "))\n";
                stats.total_steps += 2;
                ++stats.verified_rules;
                ++stats.resolution_steps;
                return s_out;
            }
        } else if (rule == ResoluteRule::DISTINCT_PLUS && lits.size() >= 2) {
            // (cl (distinct x_0 ... x_{n-1}) (= x_0 x_1) ... (= x_{n-2} x_{n-1}))
            for (size_t k = 0; k < lits.size(); ++k) {
                bool neg = false;
                Term* d_atom = strip_neg(lits[k], neg);
                if (neg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
                auto ps = d_atom->as_app()->parameters();
                if (ps.size() < 2) continue;
                if (ps.size() == 2 && lits.size() == 2) {
                    Term* eq_canon = raw_eq(th, ps[0], ps[1]);
                    Term* other = unwrap_annot(lits[1 - k]);
                    bool oneg = false;
                    Term* oatom = strip_neg(other, oneg);
                    Term *oa = nullptr, *ob = nullptr;
                    if (oneg || !is_eq_pair(oatom, oa, ob)) continue;
                    bool same_dir = (oa == ps[0] && ob == ps[1]);
                    bool flip_dir = (oa == ps[1] && ob == ps[0]);
                    if (!same_dir && !flip_dir) continue;
                    Term* neq_canon = th.term(th.not_fun(), eq_canon);
                    Term* def_eq = th.mk_eq(d_atom, neq_canon);
                    std::string s_def = "t" + std::to_string(next_t++);
                    std::string s_ep = "t" + std::to_string(next_t++);
                    std::string s_imp = "t" + std::to_string(next_t++);
                    std::string s_nn = "t" + std::to_string(next_t++);
                    std::string s_fin = "t" + std::to_string(next_t++);
                    Term* nn_eq = th.term(th.not_fun(), neq_canon);
                    Term* nnn_eq = th.term(th.not_fun(), nn_eq);
                    step_buf << "(step " << s_def << " " << fmt_clause({def_eq}) << " :rule distinct_elim)\n";
                    step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                             << " " << fmt_term(d_atom) << " " << fmt_term(nn_eq)
                             << ") :rule equiv_pos1)\n";
                    step_buf << "(step " << s_imp << " (cl " << fmt_term(d_atom) << " "
                             << fmt_term(nn_eq)
                             << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                    step_buf << "(step " << s_nn << " (cl " << fmt_term(nnn_eq) << " " << fmt_term(eq_canon)
                             << ") :rule not_not)\n";
                    step_buf << "(step " << s_fin << " (cl " << fmt_term(d_atom) << " " << fmt_term(eq_canon)
                             << ") :rule resolution :premises (" << s_imp << " " << s_nn << "))\n";
                    stats.total_steps += 5;
                    stats.verified_rules += 3;
                    stats.resolution_steps += 2;
                    if (same_dir) return s_fin;
                    std::string ebr = emit_eq_symm_bridge(eq_canon, other);
                    if (ebr.empty()) return {};
                    std::string s_sym = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_sym << " " << fmt_clause(lits)
                             << " :rule resolution :premises (" << s_fin << " " << ebr << "))\n";
                    ++stats.total_steps;
                    ++stats.resolution_steps;
                    return s_sym;
                }
                if (ps.size() >= 3 && !ps[0]->sort()->real_sort()->is_bool_sort()) {
                    // (cl (distinct x_0 ... x_{n-1}) (= x_0 x_1) ... (= x_{n-2} x_{n-1}))
                    std::vector<Term*> neqs;
                    std::vector<Term*> eqs;
                    neqs.reserve(ps.size() * (ps.size() - 1) / 2);
                    eqs.reserve(ps.size() * (ps.size() - 1) / 2);
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            Term* eq_ij = raw_eq(th, ps[i], ps[j]);
                            eqs.push_back(eq_ij);
                            neqs.push_back(th.term(th.not_fun(), eq_ij));
                        }
                    }
                    // Verify every required pairwise equality is present in `lits` (same or flipped direction).
                    std::vector<Term*> matched_target(eqs.size(), nullptr);
                    std::vector<bool> flipped(eqs.size(), false);
                    bool all_matched = true;
                    for (size_t m = 0; m < eqs.size(); ++m) {
                        Term *ea = nullptr, *eb = nullptr;
                        is_eq_pair(eqs[m], ea, eb);
                        bool found = false;
                        for (size_t li = 0; li < lits.size(); ++li) {
                            if (li == k) continue;
                            Term* cand = unwrap_annot(lits[li]);
                            bool cneg = false;
                            Term* cat = strip_neg(cand, cneg);
                            Term *oa = nullptr, *ob = nullptr;
                            if (cneg || !is_eq_pair(cat, oa, ob)) continue;
                            if (oa == ea && ob == eb) {
                                matched_target[m] = cand; flipped[m] = false; found = true; break;
                            }
                            if (oa == eb && ob == ea) {
                                matched_target[m] = cand; flipped[m] = true; found = true; break;
                            }
                        }
                        if (!found) { all_matched = false; break; }
                    }
                    if (!all_matched || neqs.size() < 3) continue;
                    Term* and_rhs = th.term(th.and_fun(), neqs);
                    Term* def_eq = th.mk_eq(d_atom, and_rhs);
                    std::string s_def = "t" + std::to_string(next_t++);
                    std::string s_ep = "t" + std::to_string(next_t++);
                    std::string s_imp = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_def << " " << fmt_clause({def_eq}) << " :rule distinct_elim)\n";
                    step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                             << " " << fmt_term(d_atom) << " " << fmt_term(th.term(th.not_fun(), and_rhs))
                             << ") :rule equiv_pos1)\n";
                    step_buf << "(step " << s_imp << " (cl " << fmt_term(d_atom) << " "
                             << fmt_term(th.term(th.not_fun(), and_rhs))
                             << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                    stats.total_steps += 3;
                    stats.verified_rules += 2;
                    ++stats.resolution_steps;
                    std::vector<Term*> na_lits;
                    na_lits.reserve(neqs.size() + 1);
                    na_lits.push_back(and_rhs);
                    std::vector<Term*> cur_lits;
                    cur_lits.reserve(neqs.size() + 1);
                    cur_lits.push_back(d_atom);
                    for (Term* nq : neqs) {
                        Term* nn = th.term(th.not_fun(), nq);
                        na_lits.push_back(nn);
                        cur_lits.push_back(nn);
                    }
                    std::string s_na = "t" + std::to_string(next_t++);
                    std::string cur_id = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_na << " " << fmt_clause(na_lits) << " :rule and_neg)\n";
                    step_buf << "(step " << cur_id << " " << fmt_clause(cur_lits)
                             << " :rule resolution :premises (" << s_imp << " " << s_na << "))\n";
                    stats.total_steps += 2;
                    ++stats.verified_rules;
                    ++stats.resolution_steps;
                    for (size_t m = 0; m < eqs.size(); ++m) {
                        Term* nn = th.term(th.not_fun(), neqs[m]);
                        Term* nnn = th.term(th.not_fun(), nn);
                        std::string s_nn = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_nn << " (cl " << fmt_term(nnn) << " " << fmt_term(eqs[m])
                                 << ") :rule not_not)\n";
                        cur_lits[1 + m] = eqs[m];
                        std::string s_r = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_r << " " << fmt_clause(cur_lits)
                                 << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                        stats.total_steps += 2;
                        ++stats.verified_rules;
                        ++stats.resolution_steps;
                        cur_id = std::move(s_r);
                        if (flipped[m]) {
                            std::string ebr = emit_eq_symm_bridge(eqs[m], matched_target[m]);
                            if (ebr.empty()) { cur_id.clear(); break; }
                            cur_lits[1 + m] = matched_target[m];
                            std::string s_sym = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_sym << " " << fmt_clause(cur_lits)
                                     << " :rule resolution :premises (" << cur_id << " " << ebr << "))\n";
                            ++stats.total_steps;
                            ++stats.resolution_steps;
                            cur_id = std::move(s_sym);
                        }
                    }
                    if (!cur_id.empty()) return cur_id;
                }
            }
        }
        return {};
    };

    // Exact multi-step Alethe 2.0 Congruence Closure proof elaborator for `:cong` / `:trans` / `:symm` / `:refl`.
    // Emits only `eq_reflexive`, `eq_transitive`, `eq_congruent`, `eq_congruent_pred`, `la_generic`,
    // `true`, `false`, `equiv_pos2`, and `resolution`. Returns `{step_id, derived_lits}` (where
    // `derived_lits` is a subset of `lits`), or `{"", {}}` if no pure equality proof applies.
    auto try_emit_cc_alethe = [&](const std::vector<Term*>& lits) -> std::pair<std::string, std::vector<Term*>> {
        if (lits.empty() || lits.size() > 256) return {"", {}};
        std::vector<std::pair<Term*, Term*>> pos_eqs;
        std::vector<std::pair<Term*, Term*>> neg_eqs;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> terms;
        bool has_ite = false;
        auto add_sub = [&](Term* root) {
            std::vector<Term*> q{root};
            while (!q.empty()) {
                Term* t = unwrap_annot(q.back()); q.pop_back();
                if (!t || !terms.insert(t).second) continue;
                if (t->is_application()) {
                    if (t->as_app()->function()->name() == smtlib::ITE) has_ite = true;
                    for (Term* p : t->as_app()->parameters()) q.push_back(p);
                }
            }
        };
        for (Term* lt : lits) {
            bool neg = false;
            Term* atom = strip_neg(lt, neg);
            Term *a = nullptr, *b = nullptr;
            if (!is_eq_pair(atom, a, b)) return {"", {}};
            add_sub(a); add_sub(b);
            if (neg) neg_eqs.emplace_back(a, b);
            else pos_eqs.emplace_back(a, b);
        }
        if (terms.size() > 2048) return {"", {}};

        struct ProofEdge {
            Term* to = nullptr;
            bool is_cong = false;
            bool is_poly = false;
            // If !is_cong && !is_poly: premise `(not (= u to))` (stored normalized).
            Term* premise_lit = nullptr;
            // If is_cong: original oriented lhs/rhs applications (`lhs == u` or `rhs == u`).
            Term* cong_from = nullptr;
            Term* cong_to = nullptr;
            bool is_pred = false;
        };
        std::unordered_map<Term*, std::vector<ProofEdge>, TermPtrHash, TermPtrEq> pf_adj;
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> sz;
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> parents;
        auto ifind = [&](Term* x) -> Term* {
            Term* r = x;
            while (true) {
                auto it = uf.find(r);
                if (it == uf.end() || it->second == r) break;
                r = it->second;
            }
            while (x != r) {
                auto it = uf.find(x);
                Term* p = it->second;
                it->second = r;
                x = p;
            }
            return r;
        };
        auto unite_with_edge = [&](Term* a, Term* b, const ProofEdge& e_ab, const ProofEdge& e_ba) -> bool {
            Term* r1 = ifind(a), *r2 = ifind(b);
            if (r1 == r2) return false;
            pf_adj[a].push_back(e_ab);
            pf_adj[b].push_back(e_ba);
            size_t s1 = sz.count(r1) ? sz[r1] : 1;
            size_t s2 = sz.count(r2) ? sz[r2] : 1;
            if (s1 > s2) { std::swap(r1, r2); std::swap(s1, s2); }
            uf[r1] = r2;
            sz[r2] = s1 + s2;
            return true;
        };

        struct SigKey {
            FunctionSymbol* fn;
            std::vector<Term*> args;
            bool operator==(const SigKey& o) const noexcept { return fn == o.fn && args == o.args; }
        };
        struct SigHash {
            size_t operator()(const SigKey& k) const noexcept {
                size_t h = hash_utils::hash_ptr(k.fn);
                for (Term* a : k.args) h ^= hash_utils::hash_ptr(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::unordered_map<SigKey, Term*, SigHash> sig;
        std::vector<std::pair<Term*, Term*>> pending;
        std::vector<Term*> apps;
        for (Term* t : terms) {
            if (t->is_application() && t->as_app()->num_params() > 0) {
                apps.push_back(t);
            }
        }
        auto rehash = [&](Term* t) {
            auto* app = t->as_app();
            SigKey k{app->function(), {}};
            k.args.reserve(app->num_params());
            for (Term* p : app->parameters()) k.args.push_back(ifind(p));
            auto [it, ins] = sig.emplace(std::move(k), t);
            if (!ins && ifind(it->second) != ifind(t)) pending.emplace_back(it->second, t);
        };
        auto merge_parents = [&](Term* old_rep, Term* new_rep) {
            if (auto pit = parents.find(old_rep); pit != parents.end()) {
                std::vector<Term*> mv = std::move(pit->second);
                parents.erase(pit);
                auto& dst = parents[new_rep];
                for (Term* p : mv) { dst.push_back(p); rehash(p); }
            }
        };

        // Add premise edges first (cost 0), then index `parents` by current representatives
        // so subsequent congruence merges rehash every affected parent application.
        for (auto [a, b] : neg_eqs) {
            Term* pl = neg_norm_lit(th, th.mk_eq(a, b));
            Term* r1 = ifind(a), *r2 = ifind(b);
            if (r1 != r2) {
                ProofEdge e1{b, false, false, pl, nullptr, nullptr, false};
                ProofEdge e2{a, false, false, pl, nullptr, nullptr, false};
                unite_with_edge(a, b, e1, e2);
            }
        }
        for (Term* t : apps) {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_p;
            for (Term* p : t->as_app()->parameters()) {
                Term* rp = ifind(p);
                if (seen_p.insert(rp).second) parents[rp].push_back(t);
            }
        }
        for (Term* t : apps) rehash(t);
        size_t merge_steps = 0;
        while (!pending.empty() && merge_steps < 50000) {
            ++merge_steps;
            auto [a, b] = pending.back(); pending.pop_back();
            Term* r1 = ifind(a), *r2 = ifind(b);
            if (r1 == r2) continue;
            bool is_pred = a->sort()->real_sort()->is_bool_sort();
            ProofEdge e1{b, true, false, nullptr, a, b, is_pred};
            ProofEdge e2{a, true, false, nullptr, b, a, is_pred};
            size_t s1 = sz.count(r1) ? sz[r1] : 1;
            size_t s2 = sz.count(r2) ? sz[r2] : 1;
            Term* old_rep = (s1 > s2) ? r2 : r1;
            Term* new_rep = (s1 > s2) ? r1 : r2;
            unite_with_edge(a, b, e1, e2);
            merge_parents(old_rep, new_rep);
        }

        // Check if we can prove a target WITHOUT needing poly_simp first (pure EUF + constants!).
        Term* goal_a = nullptr;
        Term* goal_b = nullptr;
        bool goal_is_const_contra = false;
        bool goal_is_bool_contra = false;
        for (auto [a, b] : pos_eqs) {
            if (a == b || ifind(a) == ifind(b)) {
                goal_a = a; goal_b = b; break;
            }
        }
        if (!goal_a && ifind(th.true_term()) == ifind(th.false_term())) {
            goal_a = th.true_term(); goal_b = th.false_term(); goal_is_bool_contra = true;
        }
        if (!goal_a) {
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> num_classes;
            for (Term* t : terms) {
                if (t->sort()->is_numeric_sort()) num_classes[ifind(t)].push_back(t);
            }
            for (const auto& [rep, members] : num_classes) {
                (void)rep;
                if (members.size() < 2) continue;
                for (size_t i = 0; i < members.size() && !goal_a; ++i) {
                    SMTAffineTerm ai = SMTAffineTerm::from_term(members[i]);
                    for (size_t j = i + 1; j < members.size(); ++j) {
                        SMTAffineTerm diff = ai;
                        diff.add(Rational::mone(), SMTAffineTerm::from_term(members[j]));
                        if (diff.is_constant() && !diff.constant().is_zero()) {
                            goal_a = members[i]; goal_b = members[j]; goal_is_const_contra = true; break;
                        }
                    }
                }
                if (goal_a) break;
            }
        }
        if (!goal_a) return {"", {}};

        // Helper: find acyclic path in `pf_adj` from `src` to `dst`.
        auto find_path = [&](Term* src, Term* dst) -> std::vector<std::pair<Term*, ProofEdge>> {
            if (src == dst) return {};
            std::unordered_map<Term*, std::pair<Term*, ProofEdge>, TermPtrHash, TermPtrEq> prev;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{src};
            std::vector<Term*> q{src};
            bool found = false;
            for (size_t qi = 0; qi < q.size() && !found; ++qi) {
                Term* u = q[qi];
                auto it = pf_adj.find(u);
                if (it == pf_adj.end()) continue;
                for (const auto& e : it->second) {
                    if (vis.insert(e.to).second) {
                        prev.emplace(e.to, std::make_pair(u, e));
                        if (e.to == dst) { found = true; break; }
                        q.push_back(e.to);
                    }
                }
            }
            if (!found) return {};
            std::vector<std::pair<Term*, ProofEdge>> path;
            for (Term* cur = dst; cur != src; ) {
                auto it = prev.find(cur);
                path.emplace_back(it->second.first, it->second.second);
                cur = it->second.first;
            }
            std::reverse(path.begin(), path.end());
            return path;
        };

        // Emit proof steps for `(cl <neg_eq_deps> (= src dst))` recursively with memoization & cycle guard.
        // We stage emitted commands into a local buffer so we can cleanly abort to `:rule hole` if needed.
        std::ostringstream local_buf;
        AletheStats local_stats;
        size_t local_next_t = next_t;
        struct PairHash {
            size_t operator()(const std::pair<Term*, Term*>& p) const noexcept {
                size_t h1 = hash_utils::hash_ptr(p.first);
                size_t h2 = hash_utils::hash_ptr(p.second);
                return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
            }
        };
        struct Derived {
            std::string id;
            std::vector<Term*> lits;
        };
        std::unordered_map<std::pair<Term*, Term*>, Derived, PairHash> eq_memo;
        std::unordered_set<std::pair<Term*, Term*>, PairHash> eq_active;

        auto local_eq_symm = [&](const std::string& pid, const std::vector<Term*>& plits,
                                 Term* from_eq, Term* to_eq,
                                 std::string& oid, std::vector<Term*>& olits) -> bool {
            if (from_eq == to_eq) { oid = pid; olits = plits; return true; }
            Term *a = nullptr, *b = nullptr;
            if (!is_eq_pair(from_eq, a, b) || a == b || fmt_term(a) == fmt_term(b)) return false;
            Term* n_from = th.term(th.not_fun(), from_eq);
            Term* eq_aa = raw_eq(th, a, a);
            Term* n_aa = th.term(th.not_fun(), eq_aa);
            std::string s_rf = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_rf << " (cl " << fmt_term(eq_aa) << ") :rule eq_reflexive)\n";
            std::string s_tr = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_tr << " " << fmt_clause({n_from, n_aa, to_eq}) << " :rule eq_transitive)\n";
            std::string s_br = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_br << " " << fmt_clause({n_from, to_eq})
                      << " :rule resolution :premises (" << s_tr << " " << s_rf << "))\n";
            std::vector<Term*> nxt;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* x : plits) if (x != from_eq && seen.insert(x).second) nxt.push_back(x);
            if (seen.insert(to_eq).second) nxt.push_back(to_eq);
            std::string s_r = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_r << " " << fmt_clause(nxt)
                      << " :rule resolution :premises (" << pid << " " << s_br << "))\n";
            local_stats.total_steps += 4;
            local_stats.verified_rules += 2;
            local_stats.resolution_steps += 2;
            oid = std::move(s_r);
            olits = std::move(nxt);
            return true;
        };

        std::function<bool(Term*, Term*, int, Derived&)> prove_eq = [&](Term* src, Term* dst, int depth, Derived& out) -> bool {
            if (depth > 64 || eq_memo.size() > 10000 || (local_next_t - next_t) > 30000) return false;
            auto key = std::make_pair(src, dst);
            if (auto it = eq_memo.find(key); it != eq_memo.end()) { out = it->second; return true; }
            if (src == dst) {
                Term* eq_t = raw_eq(th, src, dst);
                std::string sid = "t" + std::to_string(local_next_t++);
                local_buf << "(step " << sid << " (cl " << fmt_term(eq_t) << ") :rule eq_reflexive)\n";
                ++local_stats.total_steps; ++local_stats.verified_rules;
                out = {sid, {eq_t}};
                eq_memo[key] = out;
                return true;
            }
            if (!eq_active.insert(key).second) return false;
            auto path = find_path(src, dst);
            if (path.empty()) { eq_active.erase(key); return false; }

            // Collect any non-premise edge proofs first (keeping exact oriented Term*s for Carcara 1.1.0).
            std::vector<std::optional<Derived>> edge_proofs(path.size());
            std::vector<Term*> chain_lits;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> chain_seen;
            for (size_t i = 0; i < path.size(); ++i) {
                Term* u = path[i].first;
                const ProofEdge& e = path[i].second;
                if (e.is_cong) {
                    auto* al = e.cong_from->as_app();
                    auto* ar = e.cong_to->as_app();
                    if (al->function() != ar->function() || al->num_params() != ar->num_params()) {
                        eq_active.erase(key); return false;
                    }
                    std::vector<Term*> c_lits;
                    std::vector<Derived> arg_pfs;
                    std::vector<Term*> arg_eq_lits;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> arg_seen;
                    for (size_t ai = 0; ai < al->num_params(); ++ai) {
                        Term* pa = al->param(ai);
                        Term* pb = ar->param(ai);
                        Derived ap;
                        if (!prove_eq(pa, pb, depth + 1, ap)) { eq_active.erase(key); return false; }
                        Term* aeq = raw_eq(th, pa, pb);
                        c_lits.push_back(th.term(th.not_fun(), aeq));
                        if (!arg_seen.insert(aeq).second) continue;
                        arg_pfs.push_back(std::move(ap));
                        arg_eq_lits.push_back(aeq);
                    }
                    Term* concl_eq = raw_eq(th, e.cong_from, e.cong_to);
                    c_lits.push_back(concl_eq);
                    std::string cid = "t" + std::to_string(local_next_t++);
                    local_buf << "(step " << cid << " " << fmt_clause(c_lits)
                              << " :rule eq_congruent)\n";
                    ++local_stats.total_steps; ++local_stats.verified_rules;
                    std::vector<Term*> cur_lits = c_lits;
                    std::string cur_id = cid;
                    for (size_t k = 0; k < arg_pfs.size(); ++k) {
                        Term* piv = arg_eq_lits[k];
                        Term* npiv = th.term(th.not_fun(), piv);
                        if (std::find(cur_lits.begin(), cur_lits.end(), npiv) == cur_lits.end()) continue;
                        std::string ap_id = arg_pfs[k].id;
                        std::vector<Term*> ap_lits = arg_pfs[k].lits;
                        if (std::find(ap_lits.begin(), ap_lits.end(), piv) == ap_lits.end()) {
                            Term *pa = nullptr, *pb = nullptr;
                            if (is_eq_pair(piv, pa, pb)) {
                                Term* rev = raw_eq(th, pb, pa);
                                if (std::find(ap_lits.begin(), ap_lits.end(), rev) != ap_lits.end()) {
                                    if (!local_eq_symm(ap_id, ap_lits, rev, piv, ap_id, ap_lits)) {
                                        eq_active.erase(key); return false;
                                    }
                                }
                            }
                        }
                        if (std::find(ap_lits.begin(), ap_lits.end(), piv) == ap_lits.end()) {
                            eq_active.erase(key); return false;
                        }
                        std::vector<Term*> nxt;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* x : cur_lits) if (x != npiv && seen.insert(x).second) nxt.push_back(x);
                        for (Term* x : ap_lits) if (x != piv && seen.insert(x).second) nxt.push_back(x);
                        std::string rid = "t" + std::to_string(local_next_t++);
                        local_buf << "(step " << rid << " " << fmt_clause(nxt)
                                  << " :rule resolution :premises (" << cur_id << " " << ap_id << "))\n";
                        ++local_stats.total_steps; ++local_stats.resolution_steps;
                        cur_id = std::move(rid);
                        cur_lits = std::move(nxt);
                    }
                    edge_proofs[i] = Derived{cur_id, cur_lits};
                }
                Term* step_neq = th.term(th.not_fun(), raw_eq(th, u, e.to));
                if (chain_seen.insert(step_neq).second) chain_lits.push_back(step_neq);
            }
            std::string cur_id;
            std::vector<Term*> cur_lits;
            if (path.size() == 1 && edge_proofs[0].has_value()) {
                cur_id = edge_proofs[0]->id;
                cur_lits = edge_proofs[0]->lits;
            } else if (path.size() == 1 && !edge_proofs[0].has_value()) {
                // Single premise edge: emit exact oriented `(cl (not (= src dst)) (= src dst))` via subproof.
                Term* eq_t = raw_eq(th, src, dst);
                Term* neq_t = th.term(th.not_fun(), eq_t);
                std::string sid = "t" + std::to_string(local_next_t++);
                std::string aid = sid + ".a0";
                std::string iid = sid + ".t0";
                std::string pf = fmt_term(eq_t);
                local_buf << "(anchor :step " << sid << ")\n";
                local_buf << "(assume " << aid << " " << pf << ")\n";
                local_buf << "(step " << iid << " (cl " << pf << ") :rule reordering :premises (" << aid << "))\n";
                local_buf << "(step " << sid << " " << fmt_clause({neq_t, eq_t})
                          << " :rule subproof :discharge (" << aid << "))\n";
                ++local_stats.total_steps; ++local_stats.verified_rules;
                cur_id = sid;
                cur_lits = {neq_t, eq_t};
            } else {
                Term* concl_eq = raw_eq(th, src, dst);
                chain_lits.push_back(concl_eq);
                cur_id = "t" + std::to_string(local_next_t++);
                local_buf << "(step " << cur_id << " " << fmt_clause(chain_lits) << " :rule eq_transitive)\n";
                ++local_stats.total_steps; ++local_stats.verified_rules;
                cur_lits = chain_lits;
                for (size_t i = 0; i < path.size(); ++i) {
                    if (!edge_proofs[i].has_value()) continue;
                    Term* u = path[i].first;
                    Term* v = path[i].second.to;
                    Term* piv = raw_eq(th, u, v);
                    Term* npiv = th.term(th.not_fun(), piv);
                    if (std::find(cur_lits.begin(), cur_lits.end(), npiv) == cur_lits.end()) continue;
                    std::string ep_id = edge_proofs[i]->id;
                    std::vector<Term*> ep_lits = edge_proofs[i]->lits;
                    if (std::find(ep_lits.begin(), ep_lits.end(), piv) == ep_lits.end()) {
                        Term* rev = raw_eq(th, v, u);
                        if (std::find(ep_lits.begin(), ep_lits.end(), rev) != ep_lits.end()) {
                            if (!local_eq_symm(ep_id, ep_lits, rev, piv, ep_id, ep_lits)) {
                                eq_active.erase(key); return false;
                            }
                        }
                    }
                    if (std::find(ep_lits.begin(), ep_lits.end(), piv) == ep_lits.end()) {
                        eq_active.erase(key); return false;
                    }
                    std::vector<Term*> nxt;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    for (Term* x : cur_lits) if (x != npiv && seen.insert(x).second) nxt.push_back(x);
                    for (Term* x : ep_lits) if (x != piv && seen.insert(x).second) nxt.push_back(x);
                    std::string rid = "t" + std::to_string(local_next_t++);
                    local_buf << "(step " << rid << " " << fmt_clause(nxt)
                              << " :rule resolution :premises (" << cur_id << " " << ep_id << "))\n";
                    ++local_stats.total_steps; ++local_stats.resolution_steps;
                    cur_id = std::move(rid);
                    cur_lits = std::move(nxt);
                }
            }
            eq_active.erase(key);
            out = {cur_id, cur_lits};
            eq_memo[key] = out;
            return true;
        };

        Derived top;
        if (!prove_eq(goal_a, goal_b, 0, top)) return {"", {}};

        if (goal_is_bool_contra) {
            std::string tid_true = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << tid_true << " (cl true) :rule true)\n";
            std::string tid_false = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << tid_false << " (cl (not false)) :rule false)\n";
            Term* tf_eq = raw_eq(th, th.true_term(), th.false_term());
            Term* tf_raw_neg = th.term(th.not_fun(), tf_eq);
            std::string s_ep = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_ep << " (cl " << fmt_term(tf_raw_neg) << " (not true) false) :rule equiv_pos2)\n";
            std::string s_r1 = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_r1 << " (cl " << fmt_term(tf_raw_neg) << " false) :rule resolution :premises (" << s_ep << " " << tid_true << "))\n";
            std::string s_r2 = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_r2 << " (cl " << fmt_term(tf_raw_neg) << ") :rule resolution :premises (" << s_r1 << " " << tid_false << "))\n";
            std::vector<Term*> nxt;
            for (Term* x : top.lits) if (x != tf_eq) nxt.push_back(x);
            std::string s_fin = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_fin << " " << fmt_clause(nxt)
                      << " :rule resolution :premises (" << top.id << " " << s_r2 << "))\n";
            local_stats.total_steps += 6;
            local_stats.verified_rules += 3;
            local_stats.resolution_steps += 3;
            top = {s_fin, nxt};
        } else if (goal_is_const_contra) {
            Term* eq_t = raw_eq(th, goal_a, goal_b);
            Term* eq_raw_neg = th.term(th.not_fun(), eq_t);
            SMTAffineTerm diff = SMTAffineTerm::from_term(goal_a);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(goal_b));
            int coeff = (diff.constant().signum() > 0) ? -1 : 1;
            std::string s_la = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_la << " (cl " << fmt_term(eq_raw_neg) << ") :rule la_generic :args ("
                      << fmt_alethe_rational(Rational::value_of(coeff)) << "))\n";
            std::vector<Term*> nxt;
            for (Term* x : top.lits) if (x != eq_t) nxt.push_back(x);
            std::string s_fin = "t" + std::to_string(local_next_t++);
            local_buf << "(step " << s_fin << " " << fmt_clause(nxt)
                      << " :rule resolution :premises (" << top.id << " " << s_la << "))\n";
            local_stats.total_steps += 2;
            ++local_stats.verified_rules;
            ++local_stats.resolution_steps;
            top = {s_fin, nxt};
        }

        // Verify derived literals (normalized) are a subset of `lits`.
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> orig_set(lits.begin(), lits.end());
        for (Term* x : top.lits) {
            if (!orig_set.count(norm_lit(th, x))) return {"", {}};
        }
        step_buf << local_buf.str();
        next_t = local_next_t;
        stats.total_steps += local_stats.total_steps;
        stats.verified_rules += local_stats.verified_rules;
        stats.resolution_steps += local_stats.resolution_steps;
        return {top.id, top.lits};
    };

    // Zero-hole Alethe 2.0 emission for `(= true p) \/ (= false p)` (Bool excluded middle).
    auto try_emit_bool_em = [&](const std::vector<Term*>& lits) -> std::string {
        if (lits.size() != 2) return {};
        Term *a0 = nullptr, *b0 = nullptr, *a1 = nullptr, *b1 = nullptr;
        bool n0 = false, n1 = false;
        Term* at0 = strip_neg(lits[0], n0);
        Term* at1 = strip_neg(lits[1], n1);
        if (n0 || n1 || !is_eq_pair(at0, a0, b0) || !is_eq_pair(at1, a1, b1)) return {};
        auto unpack = [&](Term* a, Term* b, Term*& p, bool& is_true, bool& const_first) -> bool {
            if (a == th.true_term() && b->sort()->real_sort()->is_bool_sort()) { p = b; is_true = true; const_first = true; return true; }
            if (b == th.true_term() && a->sort()->real_sort()->is_bool_sort()) { p = a; is_true = true; const_first = false; return true; }
            if (a == th.false_term() && b->sort()->real_sort()->is_bool_sort()) { p = b; is_true = false; const_first = true; return true; }
            if (b == th.false_term() && a->sort()->real_sort()->is_bool_sort()) { p = a; is_true = false; const_first = false; return true; }
            return false;
        };
        Term *p0 = nullptr, *p1 = nullptr;
        bool t0 = false, cf0 = false, t1 = false, cf1 = false;
        if (!unpack(a0, b0, p0, t0, cf0) || !unpack(a1, b1, p1, t1, cf1)) return {};
        if (p0 != p1 || t0 == t1) return {};
        Term* eq_true_lit = t0 ? lits[0] : lits[1];
        Term* eq_false_lit = t0 ? lits[1] : lits[0];
        std::string b1_id = emit_bool_proxy_bridge(eq_true_lit, p0, false);
        std::string b2_id = emit_bool_proxy_bridge(eq_false_lit, p0, true);
        std::string rid = "t" + std::to_string(next_t++);
        step_buf << "(step " << rid << " " << fmt_clause(lits)
                 << " :rule resolution :premises (" << b1_id << " " << b2_id << "))\n";
        ++stats.total_steps;
        ++stats.resolution_steps;
        return rid;
    };

    // Zero-hole Alethe 2.0 emission for arithmetic trichotomy / disequality clauses
    // `(cl (= a b) L1 L2)` via `la_disequality` + `la_generic` / `lia_generic` + `resolution`.
    auto try_emit_la_diseq_bridge = [&](const std::vector<Term*>& lits) -> std::string {
        if (lits.size() != 3) return {};
        for (size_t ei = 0; ei < 3; ++ei) {
            bool neg = false;
            Term* atom = strip_neg(lits[ei], neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b) ||
                !a->sort()->is_numeric_sort() || !b->sort()->is_numeric_sort()) continue;
            Sort* leq_sorts[2] = {a->sort(), b->sort()};
            FunctionSymbol* leq_fn = th.get_function(smtlib::LEQ, leq_sorts);
            if (!leq_fn) continue;
            Term* le_ab = th.term(leq_fn, a, b);
            Sort* leq_sorts_rev[2] = {b->sort(), a->sort()};
            FunctionSymbol* leq_fn_rev = th.get_function(smtlib::LEQ, leq_sorts_rev);
            if (!leq_fn_rev) continue;
            Term* le_ba = th.term(leq_fn_rev, b, a);
            Term* nle_ab = th.term(th.not_fun(), le_ab);
            Term* nle_ba = th.term(th.not_fun(), le_ba);
            Term* oth[2] = {lits[(ei + 1) % 3], lits[(ei + 2) % 3]};
            // Try matching `(oth[0], oth[1])` to `(nle_ab, nle_ba)` in either order.
            for (int perm = 0; perm < 2; ++perm) {
                Term* o0 = oth[perm];
                Term* o1 = oth[1 - perm];
                auto prove_imp = [&](Term* concl_lit, Term* hyp_pos_le) -> std::pair<std::string, bool> {
                    if (concl_lit == neg_norm_lit(th, hyp_pos_le)) return {"EXACT", true};
                    std::vector<Term*> pair{concl_lit, hyp_pos_le};
                    if (is_exact_farkas_ex(pair, {Rational::one(), Rational::one()}, false)) {
                        return {"la_generic", true};
                    }
                    if (is_exact_farkas_ex(pair, {Rational::one(), Rational::one()}, true)) {
                        return {"lia_generic", true};
                    }
                    return {"", false};
                };
                auto [r0, ok0] = prove_imp(o0, le_ab);
                auto [r1, ok1] = prove_imp(o1, le_ba);
                if (!ok0 || !ok1) continue;
                std::string raw_d = "t" + std::to_string(next_t++);
                step_buf << "(step " << raw_d << " (cl (or " << fmt_term(lits[ei])
                         << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                         << ")) :rule la_disequality)\n";
                std::string cur_id = "t" + std::to_string(next_t++);
                step_buf << "(step " << cur_id << " (cl " << fmt_term(lits[ei])
                         << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                         << ") :rule or :premises (" << raw_d << "))\n";
                stats.total_steps += 2; stats.verified_rules += 2;
                std::vector<Term*> cur{lits[ei], norm_lit(th, nle_ab), norm_lit(th, nle_ba)};
                auto apply_step = [&](const std::string& rkind, Term* hyp_pos_le, Term* target_o) {
                    if (rkind == "EXACT") return;
                    Term* npiv = neg_norm_lit(th, hyp_pos_le);
                    std::string sid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << sid << " (cl " << fmt_term(target_o)
                             << " " << fmt_term(hyp_pos_le) << ") :rule " << rkind;
                    if (rkind == "la_generic") step_buf << " :args (1 1)";
                    step_buf << ")\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    std::vector<Term*> nxt;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    for (Term* x : cur) if (x != npiv && seen.insert(x).second) nxt.push_back(x);
                    if (seen.insert(target_o).second) nxt.push_back(target_o);
                    std::string rid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << rid << " " << fmt_clause(nxt)
                             << " :rule resolution :premises (" << cur_id << " " << sid << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    cur_id = std::move(rid);
                    cur = std::move(nxt);
                };
                apply_step(r0, le_ab, o0);
                apply_step(r1, le_ba, o1);
                return cur_id;
            }
        }
        return {};
    };

    // Index auxiliary `(proxy -> orig)` definitions for fast term-level `ite` axioms,
    // proxy-aware assertion linking, and O(DAG) `(define-fun ...)` header emission.
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> proxy_to_orig;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> orig_to_proxy_term;
    std::unordered_map<Term*, std::string, TermPtrHash, TermPtrEq> orig_to_proxy_name;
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
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> lift_memo;
    std::function<Term*(Term*, Term*)> lift_proxies = [&](Term* x, Term* root) -> Term* {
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
    };
    lift_proxies_fn = lift_proxies;

    // -----------------------------------------------------------------------
    // Lazy assertion-to-clause linker (lightweight PreprocessProofGenerator):
    // decomposes original `(assert ...)` terms using Carcara 1.1.0 valid rules
    // (`and`, `not_or`, `or`, `not_and`, `implies`, `not_implies1/2`, `ite1/2`,
    // `not_ite1/2`, `xor1/2`, `not_xor1/2`, `equiv1/2`, `not_equiv1/2`, `not_not`)
    // and bridges Bool proxies / flipped equalities / numeric equivalents.
    // -----------------------------------------------------------------------
    struct DerivNode {
        std::vector<Term*> raw_lits;
        bool is_cl = false;
        int parent = -1;
        const char* rule = nullptr;
        int arg_idx = -1;
        bool is_not_not = false;
        int strip_const_kind = 0; // 1 = resolve out `false`, 2 = resolve out `(not true)`
        bool is_distinct2_eq = false;
        std::string emitted_id;
    };
    struct VecIdHash {
        size_t operator()(const std::vector<uint64_t>& v) const noexcept {
            size_t h = v.size();
            for (uint64_t x : v) h ^= std::hash<uint64_t>{}(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };
    std::vector<DerivNode> deriv_nodes;
    std::unordered_map<Term*, int, TermPtrHash, TermPtrEq> deriv_by_unit;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_norm;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_lifted;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_stripped;
    std::unordered_map<size_t, std::vector<int>> deriv_by_len;
    std::unordered_map<uint64_t, std::vector<int>> deriv_by_member;
    std::unordered_map<std::vector<uint64_t>, int, VecIdHash> deriv_by_canon;

    auto strip_bool_proxy_key = [&](Term* lit) -> uint64_t {
        Term* atom = nullptr; bool neg = false;
        unwrap_proxy_target(lit, atom, neg);
        Term* n = neg ? neg_norm_lit(th, atom) : norm_lit(th, atom);
        return n ? static_cast<uint64_t>(n->id()) : 0ULL;
    };
    auto make_norm_key = [&](const std::vector<Term*>& ls) {
        std::vector<uint64_t> k;
        k.reserve(ls.size());
        for (Term* l : ls) {
            Term* nl = norm_lit(th, l);
            k.push_back(nl ? static_cast<uint64_t>(nl->id()) : 0ULL);
        }
        std::sort(k.begin(), k.end());
        k.erase(std::unique(k.begin(), k.end()), k.end());
        return k;
    };
    auto make_lifted_key = [&](const std::vector<Term*>& ls) {
        std::vector<uint64_t> k;
        k.reserve(ls.size());
        for (Term* l : ls) {
            Term* ll = lift_proxies(l, nullptr);
            Term* nl = norm_lit(th, ll);
            k.push_back(nl ? static_cast<uint64_t>(nl->id()) : 0ULL);
        }
        std::sort(k.begin(), k.end());
        k.erase(std::unique(k.begin(), k.end()), k.end());
        return k;
    };
    auto make_stripped_key = [&](const std::vector<Term*>& ls) {
        std::vector<uint64_t> k;
        k.reserve(ls.size());
        for (Term* l : ls) k.push_back(strip_bool_proxy_key(l));
        std::sort(k.begin(), k.end());
        k.erase(std::unique(k.begin(), k.end()), k.end());
        return k;
    };
    auto make_canon_key = [&](const std::vector<Term*>& ls, bool lift) {
        std::vector<uint64_t> k;
        k.reserve(ls.size());
        for (Term* l : ls) {
            Term* ll = (lift && !orig_to_proxy_term.empty()) ? lift_proxies(l, nullptr) : unwrap_annot(l);
            bool ok = false;
            uint64_t ch = canon_ineq_hash(th, ll, true, ok);
            if (!ok) {
                Term* nl = norm_lit(th, ll);
                ch = nl ? (static_cast<uint64_t>(nl->id()) ^ 0xA5A5A5A55A5A5A5AULL) : 0ULL;
            }
            k.push_back(ch);
        }
        std::sort(k.begin(), k.end());
        k.erase(std::unique(k.begin(), k.end()), k.end());
        return k;
    };

    if (ctx && !ctx->assertions.empty()) {
        constexpr size_t kMaxDerivNodes = 16384;
        std::vector<std::pair<int, int>> bfs; // (node_idx, depth)
        auto push_node = [&](DerivNode dn, int depth) -> int {
            if (deriv_nodes.size() >= kMaxDerivNodes) return -1;
            int idx = static_cast<int>(deriv_nodes.size());
            if (!dn.is_cl && dn.raw_lits.size() == 1) {
                if (deriv_by_unit.count(dn.raw_lits[0])) return -1;
                deriv_by_unit.emplace(dn.raw_lits[0], idx);
            }
            auto nk = make_norm_key(dn.raw_lits);
            deriv_by_norm.emplace(nk, idx);
            std::vector<uint64_t> lk;
            if (!orig_to_proxy_term.empty()) {
                lk = make_lifted_key(dn.raw_lits);
                deriv_by_lifted.emplace(lk, idx);
            }
            auto sk = make_stripped_key(dn.raw_lits);
            deriv_by_stripped.emplace(sk, idx);
            if (dn.raw_lits.size() >= 2 && dn.raw_lits.size() <= 512) {
                auto ck = make_canon_key(dn.raw_lits, false);
                deriv_by_canon.emplace(std::move(ck), idx);
                if (!orig_to_proxy_term.empty()) {
                    auto ckl = make_canon_key(dn.raw_lits, true);
                    deriv_by_canon.emplace(std::move(ckl), idx);
                }
            }
            if (dn.raw_lits.size() <= 8) {
                auto& bucket = deriv_by_len[dn.raw_lits.size()];
                if (bucket.size() < 512) bucket.push_back(idx);
            }
            if (dn.raw_lits.size() >= 2 && dn.raw_lits.size() <= 8) {
                for (uint64_t id : nk) {
                    if (!id) continue;
                    auto& mb = deriv_by_member[id];
                    if (mb.size() < 512 && (mb.empty() || mb.back() != idx)) mb.push_back(idx);
                }
                for (uint64_t id : lk) {
                    if (!id) continue;
                    auto& mb = deriv_by_member[id];
                    if (mb.size() < 512 && (mb.empty() || mb.back() != idx)) mb.push_back(idx);
                }
            }
            deriv_nodes.push_back(std::move(dn));
            if (depth < 4096) bfs.emplace_back(idx, depth);
            return idx;
        };
        for (Term* a : ctx->assertions) {
            Term* raw = unwrap_annot(a);
            if (!raw) continue;
            raw = unwrap_annot(formula_unlet(raw));
            if (!raw) continue;
            push_node(DerivNode{{raw}, false, -1, nullptr, -1, false, 0, false, {}}, 0);
        }
        for (size_t qi = 0; qi < bfs.size() && deriv_nodes.size() < kMaxDerivNodes; ++qi) {
            auto [pidx, depth] = bfs[qi];
            if (deriv_nodes[pidx].is_cl) {
                if (deriv_nodes[pidx].raw_lits.size() == 2) {
                    Term* l0 = unwrap_annot(deriv_nodes[pidx].raw_lits[0]);
                    Term* l1 = unwrap_annot(deriv_nodes[pidx].raw_lits[1]);
                    Term* not_true = th.term(th.not_fun(), th.true_term());
                    if (l0 == th.false_term()) {
                        push_node(DerivNode{{l1}, false, pidx, nullptr, -1, false, 1, false, {}}, depth + 1);
                    } else if (l1 == th.false_term()) {
                        push_node(DerivNode{{l0}, false, pidx, nullptr, -1, false, 1, false, {}}, depth + 1);
                    } else if (l0 == not_true) {
                        push_node(DerivNode{{l1}, false, pidx, nullptr, -1, false, 2, false, {}}, depth + 1);
                    } else if (l1 == not_true) {
                        push_node(DerivNode{{l0}, false, pidx, nullptr, -1, false, 2, false, {}}, depth + 1);
                    }
                }
                continue;
            }
            if (deriv_nodes[pidx].raw_lits.size() != 1) continue;
            Term* f = unwrap_annot(deriv_nodes[pidx].raw_lits[0]);
            if (!f || !f->is_application()) continue;
            auto* app = f->as_app();
            std::string_view fn = app->function()->name();
            auto ps = app->parameters();
            auto add_u = [&](Term* u, const char* r, int ai = -1, bool nn = false) {
                push_node(DerivNode{{unwrap_annot(u)}, false, pidx, r, ai, nn, 0, false, {}}, depth + 1);
            };
            auto add_c = [&](std::vector<Term*> cs, const char* r) {
                push_node(DerivNode{std::move(cs), true, pidx, r, -1, false, 0, false, {}}, depth + 1);
            };
            if (fn == smtlib::AND && !ps.empty()) {
                for (size_t i = 0; i < ps.size(); ++i) add_u(ps[i], "and", static_cast<int>(i));
            } else if (fn == smtlib::OR && !ps.empty()) {
                std::vector<Term*> cs; cs.reserve(ps.size());
                for (Term* p : ps) cs.push_back(unwrap_annot(p));
                add_c(std::move(cs), "or");
            } else if (fn == smtlib::DISTINCT && ps.size() == 2) {
                Term* d0 = unwrap_annot(ps[0]);
                Term* d1 = unwrap_annot(ps[1]);
                push_node(DerivNode{{th.term(th.not_fun(), raw_eq(th, d0, d1))},
                                    false, pidx, nullptr, -1, false, 0, true, {}}, depth + 1);
            } else if (fn == smtlib::IMPLIES && ps.size() == 2) {
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), unwrap_annot(ps[1])}, "implies");
            } else if (fn == smtlib::ITE && ps.size() == 3 && ps[1]->sort()->real_sort()->is_bool_sort()) {
                add_c({unwrap_annot(ps[0]), unwrap_annot(ps[2])}, "ite1");
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), unwrap_annot(ps[1])}, "ite2");
            } else if (fn == smtlib::XOR && ps.size() == 2) {
                add_c({unwrap_annot(ps[0]), unwrap_annot(ps[1])}, "xor1");
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), th.term(th.not_fun(), unwrap_annot(ps[1]))}, "xor2");
            } else if (fn == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->real_sort()->is_bool_sort()) {
                add_c({th.term(th.not_fun(), unwrap_annot(ps[0])), unwrap_annot(ps[1])}, "equiv1");
                add_c({unwrap_annot(ps[0]), th.term(th.not_fun(), unwrap_annot(ps[1]))}, "equiv2");
            } else if (fn == smtlib::NOT && ps.size() == 1) {
                Term* inner = unwrap_annot(ps[0]);
                if (!inner || !inner->is_application()) continue;
                auto* iapp = inner->as_app();
                std::string_view ifn = iapp->function()->name();
                auto ips = iapp->parameters();
                if (ifn == smtlib::NOT && ips.size() == 1) {
                    add_u(ips[0], "not_not", -1, true);
                } else if (ifn == smtlib::OR && !ips.empty()) {
                    for (size_t i = 0; i < ips.size(); ++i) {
                        add_u(th.term(th.not_fun(), unwrap_annot(ips[i])), "not_or", static_cast<int>(i));
                    }
                } else if (ifn == smtlib::AND && !ips.empty()) {
                    std::vector<Term*> cs; cs.reserve(ips.size());
                    for (Term* p : ips) cs.push_back(th.term(th.not_fun(), unwrap_annot(p)));
                    add_c(std::move(cs), "not_and");
                } else if (ifn == smtlib::IMPLIES && ips.size() == 2) {
                    add_u(ips[0], "not_implies1");
                    add_u(th.term(th.not_fun(), unwrap_annot(ips[1])), "not_implies2");
                } else if (ifn == smtlib::ITE && ips.size() == 3 && ips[1]->sort()->real_sort()->is_bool_sort()) {
                    add_c({unwrap_annot(ips[0]), th.term(th.not_fun(), unwrap_annot(ips[2]))}, "not_ite1");
                    add_c({th.term(th.not_fun(), unwrap_annot(ips[0])), th.term(th.not_fun(), unwrap_annot(ips[1]))}, "not_ite2");
                } else if (ifn == smtlib::XOR && ips.size() == 2) {
                    add_c({unwrap_annot(ips[0]), th.term(th.not_fun(), unwrap_annot(ips[1]))}, "not_xor1");
                    add_c({th.term(th.not_fun(), unwrap_annot(ips[0])), unwrap_annot(ips[1])}, "not_xor2");
                } else if (ifn == smtlib::EQUALS && ips.size() == 2 && ips[0]->sort()->real_sort()->is_bool_sort()) {
                    add_c({unwrap_annot(ips[0]), unwrap_annot(ips[1])}, "not_equiv1");
                    add_c({th.term(th.not_fun(), unwrap_annot(ips[0])), th.term(th.not_fun(), unwrap_annot(ips[1]))}, "not_equiv2");
                }
            }
        }
    }

    auto materialize_deriv = [&](int idx) -> std::string {
        std::vector<int> chain;
        for (int cur = idx; cur >= 0; cur = deriv_nodes[cur].parent) {
            if (!deriv_nodes[cur].emitted_id.empty()) break;
            chain.push_back(cur);
        }
        std::reverse(chain.begin(), chain.end());
        for (int k : chain) {
            DerivNode& dn = deriv_nodes[k];
            if (dn.parent < 0) {
                dn.emitted_id = emit_assume(dn.raw_lits[0]);
            } else if (dn.strip_const_kind != 0) {
                const std::string& pid = deriv_nodes[dn.parent].emitted_id;
                std::string cid = (dn.strip_const_kind == 1) ? get_false_id() : get_true_id();
                std::string s_r = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_r << " " << fmt_clause(dn.raw_lits)
                         << " :rule resolution :premises (" << pid << " " << cid << "))\n";
                ++stats.total_steps; ++stats.resolution_steps;
                dn.emitted_id = std::move(s_r);
            } else if (dn.is_distinct2_eq) {
                const std::string& pid = deriv_nodes[dn.parent].emitted_id;
                Term* d_atom = unwrap_annot(deriv_nodes[dn.parent].raw_lits[0]);
                Term* neq_t = dn.raw_lits[0];
                Term* def_eq = th.mk_eq(d_atom, neq_t);
                std::string s_de = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_de << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                std::string s_ep = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_ep << " "
                         << fmt_clause({th.term(th.not_fun(), def_eq), th.term(th.not_fun(), d_atom), neq_t})
                         << " :rule equiv_pos2)\n";
                std::string s_r1 = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_r1 << " "
                         << fmt_clause({th.term(th.not_fun(), d_atom), neq_t})
                         << " :rule resolution :premises (" << s_ep << " " << s_de << "))\n";
                std::string s_r2 = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_r2 << " (cl " << fmt_term(neq_t)
                         << ") :rule resolution :premises (" << pid << " " << s_r1 << "))\n";
                stats.total_steps += 4;
                stats.verified_rules += 2;
                stats.resolution_steps += 2;
                dn.emitted_id = std::move(s_r2);
            } else if (dn.is_not_not) {
                const std::string& pid = deriv_nodes[dn.parent].emitted_id;
                Term* outer = deriv_nodes[dn.parent].raw_lits[0];
                Term* tgt = dn.raw_lits[0];
                Term* n_outer = th.term(th.not_fun(), outer);
                std::string s_nn = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_nn << " " << fmt_clause({n_outer, tgt}) << " :rule not_not)\n";
                std::string s_r = "t" + std::to_string(next_t++);
                step_buf << "(step " << s_r << " " << fmt_clause({tgt})
                         << " :rule resolution :premises (" << pid << " " << s_nn << "))\n";
                stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                dn.emitted_id = std::move(s_r);
            } else {
                const std::string& pid = deriv_nodes[dn.parent].emitted_id;
                std::string tid = "t" + std::to_string(next_t++);
                step_buf << "(step " << tid << " " << fmt_clause(dn.raw_lits)
                         << " :rule " << dn.rule << " :premises (" << pid << ")";
                if (dn.arg_idx >= 0) step_buf << " :args (" << dn.arg_idx << ")";
                step_buf << ")\n";
                ++stats.total_steps; ++stats.verified_rules;
                dn.emitted_id = std::move(tid);
            }
        }
        return deriv_nodes[idx].emitted_id;
    };

    auto try_bridge_derived_clause = [&](int didx, const std::vector<Term*>& target_lits,
                                         std::string& out_id, std::vector<Term*>& out_raw_lits) -> bool {
        const DerivNode& dn = deriv_nodes[didx];
        const auto& src = dn.raw_lits;
        if (src.size() != target_lits.size()) return false;
        // Match each `src[i]` to a distinct `target_lits[j]`.
        auto is_feq_local = [&](Term* a, Term* b) -> bool {
            a = unwrap_annot(a); b = unwrap_annot(b);
            bool na = is_app_named(a, smtlib::NOT) && a->as_app()->num_params() == 1;
            bool nb = is_app_named(b, smtlib::NOT) && b->as_app()->num_params() == 1;
            if (na != nb) return false;
            if (na) { a = unwrap_annot(a->as_app()->param(0)); b = unwrap_annot(b->as_app()->param(0)); }
            Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
            return is_eq_pair(a, a0, a1) && is_eq_pair(b, b0, b1) &&
                   a0 != a1 && fmt_term(a0) != fmt_term(a1) && a0 == b1 && a1 == b0;
        };
        std::vector<int> match(src.size(), -1);
        std::vector<int> bkind(src.size(), 0); // 0=exact, 1=bool_proxy, 2=la_equiv, 3=eq_symm, 4=not_not, 5=eq_refl, 6=lia_equiv
        std::vector<bool> used(target_lits.size(), false);
        if (src.size() > 8) {
            if (src.size() > 512) return false;
            std::unordered_map<Term*, std::vector<size_t>, TermPtrHash, TermPtrEq> exact_idx;
            std::unordered_map<uint64_t, std::vector<size_t>> la_idx;
            std::unordered_map<uint64_t, std::vector<size_t>> lia_idx;
            for (size_t j = 0; j < target_lits.size(); ++j) {
                Term* tl = unwrap_annot(target_lits[j]);
                exact_idx[tl].push_back(j);
                bool ok = false;
                uint64_t h0 = canon_ineq_hash(th, tl, false, ok);
                if (ok) la_idx[h0].push_back(j);
                uint64_t h1 = canon_ineq_hash(th, tl, true, ok);
                if (ok) lia_idx[h1].push_back(j);
            }
            for (size_t i = 0; i < src.size(); ++i) {
                Term* sl = unwrap_annot(src[i]);
                Term* sl_l = orig_to_proxy_term.empty() ? sl : lift_proxies(sl, nullptr);
                int hit = -1; int bk = 0;
                for (Term* cand : {sl, sl_l}) {
                    if (auto eit = exact_idx.find(cand); eit != exact_idx.end()) {
                        for (size_t j : eit->second) {
                            if (!used[j]) { hit = static_cast<int>(j); bk = 0; break; }
                        }
                    }
                    if (hit >= 0) break;
                }
                if (hit < 0) {
                    bool ok = false;
                    uint64_t h0 = canon_ineq_hash(th, sl_l, false, ok);
                    Term* neg_sl = neg_norm_lit(th, sl_l);
                    if (ok) {
                        if (auto lit = la_idx.find(h0); lit != la_idx.end()) {
                            for (size_t j : lit->second) {
                                if (used[j]) continue;
                                if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, false)) {
                                    hit = static_cast<int>(j); bk = 2; break;
                                }
                            }
                        }
                    }
                    if (hit < 0) {
                        uint64_t h1 = canon_ineq_hash(th, sl_l, true, ok);
                        if (ok) {
                            if (auto lit = lia_idx.find(h1); lit != lia_idx.end()) {
                                for (size_t j : lit->second) {
                                    if (used[j]) continue;
                                    if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, true)) {
                                        hit = static_cast<int>(j); bk = 6; break;
                                    }
                                }
                            }
                        }
                    }
                }
                if (hit < 0) return false;
                used[static_cast<size_t>(hit)] = true;
                match[i] = hit;
                bkind[i] = bk;
            }
        } else for (size_t i = 0; i < src.size(); ++i) {
            Term* sl = unwrap_annot(src[i]);
            Term* sl_l = orig_to_proxy_term.empty() ? sl : lift_proxies(sl, nullptr);
            int hit = -1; int bk = 0;
            for (size_t j = 0; j < target_lits.size(); ++j) {
                Term* tl = unwrap_annot(target_lits[j]);
                if (!used[j] && (tl == sl || tl == sl_l)) { hit = static_cast<int>(j); bk = 0; break; }
            }
            if (hit < 0) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    Term* tl = unwrap_annot(target_lits[j]);
                    if (is_feq_local(sl, tl) || (sl_l != sl && is_feq_local(sl_l, tl))) {
                        hit = static_cast<int>(j); bk = 3; break;
                    }
                }
            }
            if (hit < 0) {
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    bool neg = false; Term* atom = strip_neg(sl_l, neg);
                    bool need_br = false;
                    if (match_bool_proxy(target_lits[j], atom, neg, need_br)) {
                        if (need_br) {
                            // Avoid `equiv_neg1`/`equiv_neg2` duplicate `(not true)`/`false` on `(= true true)`/`(= false false)`.
                            Term* tatom = nullptr; bool tneg = false;
                            tatom = strip_neg(target_lits[j], tneg);
                            Term *ta = nullptr, *tb = nullptr;
                            if (atom == th.true_term() || atom == th.false_term()) {
                                if (src.size() == 1 && !tneg && is_eq_pair(tatom, ta, tb) && ta == tb) {
                                    hit = static_cast<int>(j); bk = 5; break;
                                }
                                continue;
                            }
                            hit = static_cast<int>(j); bk = 1; break;
                        }
                        if (sl_l != target_lits[j] && norm_lit(th, sl_l) == norm_lit(th, target_lits[j])) {
                            // double-negation stripping
                            hit = static_cast<int>(j); bk = 4; break;
                        }
                    }
                }
            }
            if (hit < 0 && src.size() <= 8) {
                Term* neg_sl = neg_norm_lit(th, sl_l);
                std::vector<Rational> cs;
                for (size_t j = 0; j < target_lits.size(); ++j) {
                    if (used[j]) continue;
                    if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, false) ||
                        solve_farkas_coeffs_mode({target_lits[j], neg_sl}, false, cs)) {
                        hit = static_cast<int>(j); bk = 2; break;
                    }
                }
                if (hit < 0) {
                    for (size_t j = 0; j < target_lits.size(); ++j) {
                        if (used[j]) continue;
                        if (is_exact_farkas_ex({target_lits[j], neg_sl}, {Rational::one(), Rational::one()}, true) ||
                            solve_farkas_coeffs_mode({target_lits[j], neg_sl}, true, cs)) {
                            hit = static_cast<int>(j); bk = 6; break;
                        }
                    }
                }
            }
            if (hit < 0) return false;
            used[static_cast<size_t>(hit)] = true;
            match[i] = hit;
            bkind[i] = bk;
        }
        if (src.size() == 1 && bkind[0] == 5) {
            Term* tl = unwrap_annot(target_lits[static_cast<size_t>(match[0])]);
            std::string rf = "t" + std::to_string(next_t++);
            step_buf << "(step " << rf << " (cl " << fmt_term(tl) << ") :rule eq_reflexive)\n";
            ++stats.total_steps; ++stats.verified_rules;
            out_id = std::move(rf);
            out_raw_lits = {tl};
            return true;
        }
        std::string cur_id = materialize_deriv(didx);
        std::vector<Term*> cur = src;
        for (size_t i = 0; i < src.size(); ++i) {
            if (bkind[i] == 0) continue;
            Term* sl = unwrap_annot(src[i]);
            Term* sl_l = orig_to_proxy_term.empty() ? sl : lift_proxies(sl, nullptr);
            Term* tl = unwrap_annot(target_lits[static_cast<size_t>(match[i])]);
            if (std::find(cur.begin(), cur.end(), sl) == cur.end()) continue;
            if (bkind[i] == 4 || bkind[i] == 2 || bkind[i] == 6) {
                Term* step_bl = sl;
                while (step_bl != tl && is_app_named(step_bl, smtlib::NOT) && step_bl->as_app()->num_params() == 1) {
                    Term* mid = unwrap_annot(step_bl->as_app()->param(0));
                    if (!mid || !is_app_named(mid, smtlib::NOT) || mid->as_app()->num_params() != 1) break;
                    Term* next_bl = unwrap_annot(mid->as_app()->param(0));
                    Term* not_step_bl = th.term(th.not_fun(), step_bl);
                    std::string s_nn = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_nn << " " << fmt_clause({not_step_bl, next_bl}) << " :rule not_not)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    std::vector<Term*> nxt;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    for (Term* x : cur) if (x != step_bl && seen.insert(x).second) nxt.push_back(x);
                    if (seen.insert(next_bl).second) nxt.push_back(next_bl);
                    std::string rid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << rid << " " << fmt_clause(nxt)
                             << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    cur_id = std::move(rid); cur = std::move(nxt); step_bl = next_bl;
                }
                if (bkind[i] == 4 || step_bl == tl) continue;
                Term* bridge_bl = (orig_to_proxy_term.empty() ? step_bl : lift_proxies(step_bl, nullptr));
                std::string prem_id;
                if (bridge_bl != step_bl) {
                    // Check proxy-lifted equivalence and emit against `step_bl` (expanded via `define-fun`).
                    Term* neg_step = (is_app_named(step_bl, smtlib::NOT) && step_bl->as_app()->num_params() == 1)
                        ? unwrap_annot(step_bl->as_app()->param(0))
                        : th.term(th.not_fun(), step_bl);
                    Term* neg_bridge = (is_app_named(bridge_bl, smtlib::NOT) && bridge_bl->as_app()->num_params() == 1)
                        ? unwrap_annot(bridge_bl->as_app()->param(0))
                        : th.term(th.not_fun(), bridge_bl);
                    std::vector<Rational> cs;
                    if (is_exact_farkas_ex({tl, neg_bridge}, {Rational::one(), Rational::one()}, false)) {
                        prem_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << prem_id << " " << fmt_clause({tl, neg_step})
                                 << " :rule la_generic :args (1 1))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    } else if (solve_farkas_coeffs_mode({tl, neg_bridge}, false, cs)) {
                        prem_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << prem_id << " " << fmt_clause({tl, neg_step})
                                 << " :rule la_generic :args (" << fmt_la_generic_args({tl, neg_bridge}, cs) << "))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    } else if (bkind[i] == 6 &&
                               (is_exact_farkas_ex({tl, neg_bridge}, {Rational::one(), Rational::one()}, true) ||
                                solve_farkas_coeffs_mode({tl, neg_bridge}, true, cs))) {
                        prem_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << prem_id << " " << fmt_clause({tl, neg_step})
                                 << " :rule lia_generic)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    }
                } else {
                    prem_id = try_emit_la_equiv_bridge(tl, step_bl, bkind[i] == 6);
                }
                if (prem_id.empty()) return false;
                std::vector<Term*> nxt;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                for (Term* x : cur) if (x != step_bl && seen.insert(x).second) nxt.push_back(x);
                if (seen.insert(tl).second) nxt.push_back(tl);
                std::string rid = "t" + std::to_string(next_t++);
                step_buf << "(step " << rid << " " << fmt_clause(nxt)
                         << " :rule resolution :premises (" << cur_id << " " << prem_id << "))\n";
                ++stats.total_steps; ++stats.resolution_steps;
                cur_id = std::move(rid); cur = std::move(nxt);
                continue;
            }
            std::string prem_id;
            Term* tl_emit = tl;
            if (bkind[i] == 1) {
                bool neg = false; Term* atom = strip_neg(sl, neg);
                prem_id = emit_bool_proxy_bridge(tl, atom, neg);
            } else if (bkind[i] == 3) {
                if (sl_l != sl) {
                    bool bneg = false;
                    Term* batom = strip_neg(sl, bneg);
                    Term *ba = nullptr, *bb = nullptr;
                    if (is_eq_pair(batom, ba, bb)) {
                        Term* eq_ba = th.mk_eq(bb, ba);
                        tl_emit = bneg ? th.term(th.not_fun(), eq_ba) : eq_ba;
                    }
                }
                prem_id = emit_eq_symm_bridge(sl, tl_emit);
                if (prem_id.empty()) return false;
            }
            std::vector<Term*> nxt;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* x : cur) if (x != sl && seen.insert(x).second) nxt.push_back(x);
            if (seen.insert(tl_emit).second) nxt.push_back(tl_emit);
            std::string rid = "t" + std::to_string(next_t++);
            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                     << " :rule resolution :premises (" << cur_id << " " << prem_id << "))\n";
            ++stats.total_steps; ++stats.resolution_steps;
            cur_id = std::move(rid); cur = std::move(nxt);
        }
        out_id = std::move(cur_id);
        out_raw_lits = std::move(cur);
        return true;
    };

    auto try_emit_internal_axiom = [&](const std::vector<Term*>& raw_lits) -> std::string {
        if (raw_lits.empty()) return {};
        // 1. Unit tautologies: `true`, `(not false)`, `(= x x)`, constant-cond `(= @ite.k x/y)`.
        if (raw_lits.size() == 1) {
            Term* u = unwrap_annot(raw_lits[0]);
            if (u == th.true_term()) return get_true_id();
            if (is_app_named(u, smtlib::NOT) && u->as_app()->num_params() == 1 &&
                unwrap_annot(u->as_app()->param(0)) == th.false_term()) {
                return get_false_id();
            }
            Term *a = nullptr, *b = nullptr;
            if (is_eq_pair(u, a, b)) {
                if (a == b || fmt_term(a) == fmt_term(b)) {
                    std::string rf = "t" + std::to_string(next_t++);
                    step_buf << "(step " << rf << " (cl " << fmt_term(u) << ") :rule eq_reflexive)\n";
                    ++stats.total_steps; ++stats.verified_rules;
                    return rf;
                }
                auto emit_ite_branch_core = [&](Term* p, Term* orig, Term* c, Term* t, Term* e,
                                                Term* val, bool pos_branch) -> std::string {
                    Term* bv = pos_branch ? th.true_term() : th.false_term();
                    Term* eq_cb = raw_eq(th, c, bv);
                    Term* n_eq_cb = th.term(th.not_fun(), eq_cb);
                    Term* c_lit = pos_branch ? th.term(th.not_fun(), c) : c;
                    std::string s_eqv = "t" + std::to_string(next_t++);
                    std::string s_eqv1 = "t" + std::to_string(next_t++);
                    if (pos_branch) {
                        std::string tid_c = get_true_id();
                        step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.term(th.not_fun(), th.true_term())})
                                 << " :rule equiv_neg1)\n";
                        step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                                 << " :rule resolution :premises (" << s_eqv << " " << tid_c << "))\n";
                    } else {
                        std::string fid_c = get_false_id();
                        step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.false_term()})
                                 << " :rule equiv_neg2)\n";
                        step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                                 << " :rule resolution :premises (" << s_eqv << " " << fid_c << "))\n";
                    }
                    Term* eq_tt = raw_eq(th, t, t);
                    Term* eq_ee = raw_eq(th, e, e);
                    Term* ite_b = th.term(orig->as_app()->function(), bv, t, e);
                    Term* eq_ite = raw_eq(th, p, ite_b);
                    Term* eq_val = raw_eq(th, p, val);
                    Term* eq_simp = raw_eq(th, ite_b, val);
                    Term* eq_tr_lhs = eq_val;
                    std::string s_rt = "t" + std::to_string(next_t++);
                    std::string s_cg = "t" + std::to_string(next_t++);
                    std::string s_cg0 = "t" + std::to_string(next_t++);
                    std::string s_cg1 = s_cg0;
                    std::string s_si = "t" + std::to_string(next_t++);
                    std::string s_tr = "t" + std::to_string(next_t++);
                    std::string s_tr1 = "t" + std::to_string(next_t++);
                    std::string s_br = "t" + std::to_string(next_t++);
                    std::string s_fin = "t" + std::to_string(next_t++);
                    step_buf << "(step " << s_rt << " (cl " << fmt_term(eq_tt) << ") :rule eq_reflexive)\n";
                    if (t == e) {
                        step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                                 << " :rule eq_congruent)\n";
                        step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, eq_ite})
                                 << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                        stats.total_steps += 10;
                        stats.verified_rules += 5;
                        stats.resolution_steps += 5;
                    } else {
                        std::string s_re = "t" + std::to_string(next_t++);
                        s_cg1 = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_re << " (cl " << fmt_term(eq_ee) << ") :rule eq_reflexive)\n";
                        step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                                 << " :rule eq_congruent)\n";
                        step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_ee), eq_ite})
                                 << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                        step_buf << "(step " << s_cg1 << " " << fmt_clause({n_eq_cb, eq_ite})
                                 << " :rule resolution :premises (" << s_cg0 << " " << s_re << "))\n";
                        stats.total_steps += 12;
                        stats.verified_rules += 6;
                        stats.resolution_steps += 6;
                    }
                    step_buf << "(step " << s_si << " (cl " << fmt_term(eq_simp) << ") :rule ite_simplify)\n";
                    step_buf << "(step " << s_tr << " " << fmt_clause({th.term(th.not_fun(), eq_ite), th.term(th.not_fun(), eq_simp), eq_tr_lhs})
                             << " :rule eq_transitive)\n";
                    step_buf << "(step " << s_tr1 << " " << fmt_clause({th.term(th.not_fun(), eq_ite), eq_tr_lhs})
                             << " :rule resolution :premises (" << s_tr << " " << s_si << "))\n";
                    step_buf << "(step " << s_br << " " << fmt_clause({n_eq_cb, eq_tr_lhs})
                             << " :rule resolution :premises (" << s_cg1 << " " << s_tr1 << "))\n";
                    step_buf << "(step " << s_fin << " " << fmt_clause({c_lit, eq_val})
                             << " :rule resolution :premises (" << s_eqv1 << " " << s_br << "))\n";
                    return s_fin;
                };
                auto check_ite_const = [&](Term* p, Term* rhs, bool flipped) -> std::string {
                    auto it = proxy_to_orig.find(p);
                    if (it == proxy_to_orig.end()) return {};
                    Term* orig = it->second;
                    if (!is_app_named(orig, smtlib::ITE) || orig->as_app()->num_params() != 3) return {};
                    Term* c_raw = unwrap_annot(orig->as_app()->param(0));
                    Term* t = lift_proxies(unwrap_annot(orig->as_app()->param(1)), orig);
                    Term* e = lift_proxies(unwrap_annot(orig->as_app()->param(2)), orig);
                    std::string base_id;
                    Term *ca = nullptr, *cb = nullptr;
                    if ((c_raw == th.true_term() && rhs == t) || (c_raw == th.false_term() && rhs == e)) {
                        Term* eq_pr = raw_eq(th, p, rhs);
                        base_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr) << ") :rule ite_simplify)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                    } else if (rhs == t && is_eq_pair(c_raw, ca, cb) && unwrap_annot(ca) == unwrap_annot(cb)) {
                        Term* c = lift_proxies(c_raw, orig);
                        Term* eq_pr = raw_eq(th, p, rhs);
                        std::string s_c = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_c << " (cl " << fmt_term(c) << ") :rule eq_reflexive)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        std::string s_br = emit_ite_branch_core(p, orig, c, t, e, rhs, true);
                        base_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr)
                                 << ") :rule resolution :premises (" << s_br << " " << s_c << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                    } else if (rhs == e && is_app_named(c_raw, smtlib::DISTINCT) &&
                               c_raw->as_app()->num_params() == 2 &&
                               unwrap_annot(c_raw->as_app()->param(0)) == unwrap_annot(c_raw->as_app()->param(1))) {
                        Term* c = lift_proxies(c_raw, orig);
                        Term* x = unwrap_annot(c->as_app()->param(0));
                        Term* eq_xx = raw_eq(th, x, x);
                        Term* neq_xx = th.term(th.not_fun(), eq_xx);
                        Term* def_eq = th.mk_eq(c, neq_xx);
                        Term* eq_pr = raw_eq(th, p, rhs);
                        std::string s_def = "t" + std::to_string(next_t++);
                        std::string s_ep = "t" + std::to_string(next_t++);
                        std::string s_imp = "t" + std::to_string(next_t++);
                        std::string s_r = "t" + std::to_string(next_t++);
                        std::string s_c = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_def << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                        step_buf << "(step " << s_ep << " (cl " << fmt_term(neg_norm_lit(th, def_eq))
                                 << " " << fmt_term(th.term(th.not_fun(), c)) << " " << fmt_term(neq_xx)
                                 << ") :rule equiv_pos2)\n";
                        step_buf << "(step " << s_imp << " (cl " << fmt_term(th.term(th.not_fun(), c)) << " "
                                 << fmt_term(neq_xx) << ") :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                        step_buf << "(step " << s_r << " (cl " << fmt_term(eq_xx) << ") :rule eq_reflexive)\n";
                        step_buf << "(step " << s_c << " (cl " << fmt_term(th.term(th.not_fun(), c))
                                 << ") :rule resolution :premises (" << s_imp << " " << s_r << "))\n";
                        stats.total_steps += 5; stats.verified_rules += 3; stats.resolution_steps += 2;
                        std::string s_br = emit_ite_branch_core(p, orig, c, t, e, rhs, false);
                        base_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr)
                                 << ") :rule resolution :premises (" << s_br << " " << s_c << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                    } else {
                        Term* c = lift_proxies(c_raw, orig);
                        Term* not_c = th.term(th.not_fun(), c);
                        bool const_true = (rhs == t) && is_exact_farkas_ex({c}, {Rational::one()}, false);
                        bool const_false = !const_true && (rhs == e) &&
                                           (is_exact_farkas_ex({not_c}, {Rational::one()}, false) ||
                                            is_const_false_num_eq(c));
                        if (!const_true && !const_false) return {};
                        Term* eq_pr = raw_eq(th, p, rhs);
                        std::string s_c = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_c << " (cl " << fmt_term(const_true ? c : not_c)
                                 << ") :rule la_generic :args (1))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        std::string s_br = emit_ite_branch_core(p, orig, c, t, e, rhs, const_true);
                        base_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << base_id << " (cl " << fmt_term(eq_pr)
                                 << ") :rule resolution :premises (" << s_br << " " << s_c << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                    }
                    if (!flipped) return base_id;
                    Term* eq_pr = raw_eq(th, p, rhs);
                    std::string br = emit_eq_symm_bridge(eq_pr, u);
                    if (br.empty()) return {};
                    std::string rid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << rid << " (cl " << fmt_term(u)
                             << ") :rule resolution :premises (" << base_id << " " << br << "))\n";
                    ++stats.total_steps; ++stats.resolution_steps;
                    return rid;
                };
                if (auto r = check_ite_const(a, b, false); !r.empty()) return r;
                if (auto r = check_ite_const(b, a, true); !r.empty()) return r;
            }
            return {};
        }

        // 2. Term-level `ite` proxy branch axioms: `(or (not c) (= @ite.k t))` / `(or c (= @ite.k e))`.
        if (raw_lits.size() == 2) {
            auto try_ite_branch = [&](Term* cond_lit, Term* eq_lit) -> std::string {
                Term* eq_raw = unwrap_annot(eq_lit);
                Term *ea = nullptr, *eb = nullptr;
                if (!is_eq_pair(eq_raw, ea, eb)) return {};
                auto try_dir = [&](Term* p, Term* val, bool eq_flipped) -> std::string {
                    auto it = proxy_to_orig.find(p);
                    if (it == proxy_to_orig.end()) return {};
                    Term* orig = it->second;
                    if (!is_app_named(orig, smtlib::ITE) || orig->as_app()->num_params() != 3) return {};
                    Term* c_raw = unwrap_annot(orig->as_app()->param(0));
                    Term* t_raw = unwrap_annot(orig->as_app()->param(1));
                    Term* e_raw = unwrap_annot(orig->as_app()->param(2));
                    Term* c = lift_proxies(c_raw, orig);
                    Term* t = lift_proxies(t_raw, orig);
                    Term* e = lift_proxies(e_raw, orig);
                    auto match_with_cond = [&](Term* c_use) -> std::string {
                        if (c_use == th.true_term() || c_use == th.false_term()) return {};
                        bool pos_branch = false;
                        bool need_bool_br = false;
                        bool need_la_br = false;
                        bool need_lia_br = false;
                        bool c_was_not = false;
                        Term* c_match = c_use;
                        bool matched = false;
                        if (val == t && match_bool_proxy(cond_lit, c_use, true, need_bool_br)) {
                            pos_branch = true; matched = true;
                        } else if (val == e && match_bool_proxy(cond_lit, c_use, false, need_bool_br)) {
                            pos_branch = false; matched = true;
                        } else if (is_app_named(c_use, smtlib::NOT) && c_use->as_app()->num_params() == 1) {
                            Term* ci = unwrap_annot(c_use->as_app()->param(0));
                            if (val == t && match_bool_proxy(cond_lit, ci, false, need_bool_br)) {
                                pos_branch = true; c_was_not = true; c_match = ci; matched = true;
                            } else if (val == e && match_bool_proxy(cond_lit, ci, true, need_bool_br)) {
                                pos_branch = false; c_was_not = true; c_match = ci; matched = true;
                            }
                        }
                        if (!matched && (val == t || val == e)) {
                            auto check_branch_arith = [&](bool try_pos) -> bool {
                                if (!c_was_not && is_app_named(c_match, smtlib::NOT) &&
                                    c_match->as_app()->num_params() == 1) {
                                    return false;
                                }
                                bool eff_neg = c_was_not ? !try_pos : try_pos;
                                Term* base_lit = eff_neg ? th.term(th.not_fun(), c_match) : c_match;
                                Term* neg_base = eff_neg ? c_match : th.term(th.not_fun(), c_match);
                                if (cond_lit == base_lit) return false;
                                if (is_exact_farkas_ex({cond_lit, neg_base}, {Rational::one(), Rational::one()}, false)) {
                                    pos_branch = try_pos; need_la_br = true; return true;
                                }
                                std::vector<Rational> cs;
                                if (solve_farkas_coeffs_mode({cond_lit, neg_base}, false, cs)) {
                                    pos_branch = try_pos; need_la_br = true; return true;
                                }
                                if (is_exact_farkas_ex({cond_lit, neg_base}, {Rational::one(), Rational::one()}, true) ||
                                    solve_farkas_coeffs_mode({cond_lit, neg_base}, true, cs)) {
                                    pos_branch = try_pos; need_lia_br = true; return true;
                                }
                                return false;
                            };
                            if (val == t && check_branch_arith(true)) matched = true;
                            else if (val == e && check_branch_arith(false)) matched = true;
                            else if (is_app_named(c_use, smtlib::NOT) && c_use->as_app()->num_params() == 1) {
                                Term* ci = unwrap_annot(c_use->as_app()->param(0));
                                c_was_not = true; c_match = ci;
                                if (val == t && check_branch_arith(true)) matched = true;
                                else if (val == e && check_branch_arith(false)) matched = true;
                                else { c_was_not = false; c_match = c_use; }
                            }
                        }
                        if (!matched) return {};
                        if (need_bool_br && (c_match == th.true_term() || c_match == th.false_term())) return {};
                        Term* bv = pos_branch ? th.true_term() : th.false_term();
                        Term* eq_cb = raw_eq(th, c_use, bv);
                        Term* n_eq_cb = th.term(th.not_fun(), eq_cb);
                        Term* c_lit = pos_branch ? th.term(th.not_fun(), c_use) : c_use;
                        std::string s_eqv = "t" + std::to_string(next_t++);
                        std::string s_eqv1 = "t" + std::to_string(next_t++);
                        if (pos_branch) {
                            std::string tid_c = get_true_id();
                            step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.term(th.not_fun(), th.true_term())})
                                     << " :rule equiv_neg1)\n";
                            step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                                     << " :rule resolution :premises (" << s_eqv << " " << tid_c << "))\n";
                        } else {
                            std::string fid_c = get_false_id();
                            step_buf << "(step " << s_eqv << " " << fmt_clause({eq_cb, c_lit, th.false_term()})
                                     << " :rule equiv_neg2)\n";
                            step_buf << "(step " << s_eqv1 << " " << fmt_clause({eq_cb, c_lit})
                                     << " :rule resolution :premises (" << s_eqv << " " << fid_c << "))\n";
                        }
                        Term* eq_tt = raw_eq(th, t, t);
                        Term* eq_ee = raw_eq(th, e, e);
                        Term* ite_b = th.term(orig->as_app()->function(), bv, t, e);
                        Term* eq_ite = raw_eq(th, p, ite_b);
                        Term* eq_val = raw_eq(th, p, val);
                        Term* eq_simp = raw_eq(th, ite_b, val);
                        Term* eq_tr_lhs = eq_val;
                        std::string s_rt = "t" + std::to_string(next_t++);
                        std::string s_cg = "t" + std::to_string(next_t++);
                        std::string s_cg0 = "t" + std::to_string(next_t++);
                        std::string s_cg1 = s_cg0;
                        std::string s_si = "t" + std::to_string(next_t++);
                        std::string s_tr = "t" + std::to_string(next_t++);
                        std::string s_tr1 = "t" + std::to_string(next_t++);
                        std::string s_br = "t" + std::to_string(next_t++);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_rt << " (cl " << fmt_term(eq_tt) << ") :rule eq_reflexive)\n";
                        if (t == e) {
                            step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                                     << " :rule eq_congruent)\n";
                            step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, eq_ite})
                                     << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                            stats.total_steps += 10;
                            stats.verified_rules += 5;
                            stats.resolution_steps += 5;
                        } else {
                            std::string s_re = "t" + std::to_string(next_t++);
                            s_cg1 = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s_re << " (cl " << fmt_term(eq_ee) << ") :rule eq_reflexive)\n";
                            step_buf << "(step " << s_cg << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_tt), th.term(th.not_fun(), eq_ee), eq_ite})
                                     << " :rule eq_congruent)\n";
                            step_buf << "(step " << s_cg0 << " " << fmt_clause({n_eq_cb, th.term(th.not_fun(), eq_ee), eq_ite})
                                     << " :rule resolution :premises (" << s_cg << " " << s_rt << "))\n";
                            step_buf << "(step " << s_cg1 << " " << fmt_clause({n_eq_cb, eq_ite})
                                     << " :rule resolution :premises (" << s_cg0 << " " << s_re << "))\n";
                            stats.total_steps += 12;
                            stats.verified_rules += 6;
                            stats.resolution_steps += 6;
                        }
                        step_buf << "(step " << s_si << " (cl " << fmt_term(eq_simp) << ") :rule ite_simplify)\n";
                        step_buf << "(step " << s_tr << " " << fmt_clause({th.term(th.not_fun(), eq_ite), th.term(th.not_fun(), eq_simp), eq_tr_lhs})
                                 << " :rule eq_transitive)\n";
                        step_buf << "(step " << s_tr1 << " " << fmt_clause({th.term(th.not_fun(), eq_ite), eq_tr_lhs})
                                 << " :rule resolution :premises (" << s_tr << " " << s_si << "))\n";
                        step_buf << "(step " << s_br << " " << fmt_clause({n_eq_cb, eq_tr_lhs})
                                 << " :rule resolution :premises (" << s_cg1 << " " << s_tr1 << "))\n";
                        step_buf << "(step " << s_fin << " " << fmt_clause({c_lit, eq_val})
                                 << " :rule resolution :premises (" << s_eqv1 << " " << s_br << "))\n";
                        std::string cur_id = s_fin;
                        std::vector<Term*> cur{c_lit, eq_val};
                        if (c_was_not) {
                            if (pos_branch) {
                                std::string s_nn = "t" + std::to_string(next_t++);
                                std::string s_nr = "t" + std::to_string(next_t++);
                                step_buf << "(step " << s_nn << " " << fmt_clause({th.term(th.not_fun(), c_lit), c_match})
                                         << " :rule not_not)\n";
                                step_buf << "(step " << s_nr << " " << fmt_clause({c_match, eq_val})
                                         << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                                stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                                cur_id = std::move(s_nr);
                                cur = {c_match, eq_val};
                            } else {
                                cur = {c_lit, eq_val};
                            }
                        }
                        if (need_bool_br) {
                            std::string bbr = emit_bool_proxy_bridge(cond_lit, c_match, c_was_not ? !pos_branch : pos_branch);
                            std::string rid = "t" + std::to_string(next_t++);
                            cur = {cond_lit, eq_val};
                            step_buf << "(step " << rid << " " << fmt_clause(cur)
                                     << " :rule resolution :premises (" << cur_id << " " << bbr << "))\n";
                            ++stats.total_steps; ++stats.resolution_steps;
                            cur_id = std::move(rid);
                        } else if (need_la_br || need_lia_br) {
                            Term* base_lit = cur[0];
                            std::string lbr = try_emit_la_equiv_bridge(cond_lit, base_lit, need_lia_br);
                            if (lbr.empty()) return {};
                            std::string rid = "t" + std::to_string(next_t++);
                            cur = {cond_lit, eq_val};
                            step_buf << "(step " << rid << " " << fmt_clause(cur)
                                     << " :rule resolution :premises (" << cur_id << " " << lbr << "))\n";
                            ++stats.total_steps; ++stats.resolution_steps;
                            cur_id = std::move(rid);
                        }
                        if (eq_flipped) {
                            std::string ebr = emit_eq_symm_bridge(eq_val, eq_raw);
                            if (ebr.empty()) return {};
                            std::string rid = "t" + std::to_string(next_t++);
                            cur = {cond_lit, eq_raw};
                            step_buf << "(step " << rid << " " << fmt_clause(cur)
                                     << " :rule resolution :premises (" << cur_id << " " << ebr << "))\n";
                            ++stats.total_steps; ++stats.resolution_steps;
                            cur_id = std::move(rid);
                        }
                        return cur_id;
                    };
                    if (auto r = match_with_cond(c); !r.empty()) return r;
                    if (c_raw != c) {
                        if (auto r = match_with_cond(c_raw); !r.empty()) return r;
                    }
                    return {};
                };
                if (auto r = try_dir(ea, eb, false); !r.empty()) return r;
                if (auto r = try_dir(eb, ea, true); !r.empty()) return r;
                return {};
            };
            if (auto r = try_ite_branch(raw_lits[0], raw_lits[1]); !r.empty()) return r;
            if (auto r = try_ite_branch(raw_lits[1], raw_lits[0]); !r.empty()) return r;
        }

        // 3. `distinct` definition axioms.
        for (Term* l : raw_lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (!is_app_named(atom, "distinct") || atom->as_app()->num_params() < 2) continue;
            auto ps = atom->as_app()->parameters();
            std::vector<Term*> neqs;
            for (size_t i = 0; i < ps.size(); ++i) {
                for (size_t j = i + 1; j < ps.size(); ++j) {
                    neqs.push_back(th.term(th.not_fun(), raw_eq(th, ps[i], ps[j])));
                }
            }
            if (neqs.size() > 64) break;
            if (!neg && raw_lits.size() == neqs.size() + 1) {
                Term* conj = (neqs.size() == 1) ? neqs[0] : th.term(th.and_fun(), neqs);
                if (neqs.size() >= 2) {
                    // Check exact match BEFORE emitting any steps into `step_buf`.
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> expected_set{unwrap_annot(atom)};
                    for (Term* nq : neqs) expected_set.insert(unwrap_annot(nq->as_app()->param(0)));
                    bool exact_ok = (expected_set.size() == raw_lits.size());
                    if (exact_ok) {
                        for (Term* rl : raw_lits) if (!expected_set.count(unwrap_annot(rl))) { exact_ok = false; break; }
                    }
                    if (!exact_ok) break;
                    std::string d0 = "t" + std::to_string(next_t++);
                    std::string d1 = "t" + std::to_string(next_t++);
                    std::string d2 = "t" + std::to_string(next_t++);
                    std::string d3 = "t" + std::to_string(next_t++);
                    std::string d4 = "t" + std::to_string(next_t++);
                    Term* eq_d = raw_eq(th, atom, conj);
                    Term* n_eq_d = th.term(th.not_fun(), eq_d);
                    Term* n_conj = th.term(th.not_fun(), conj);
                    step_buf << "(step " << d0 << " (cl " << fmt_term(eq_d) << ") :rule distinct_elim)\n";
                    step_buf << "(step " << d1 << " " << fmt_clause({n_eq_d, atom, n_conj}) << " :rule equiv_pos1)\n";
                    step_buf << "(step " << d2 << " " << fmt_clause({atom, n_conj})
                             << " :rule resolution :premises (" << d1 << " " << d0 << "))\n";
                    std::vector<Term*> an_lits{conj};
                    for (Term* nq : neqs) an_lits.push_back(th.term(th.not_fun(), nq));
                    step_buf << "(step " << d3 << " " << fmt_clause(an_lits) << " :rule and_neg)\n";
                    std::vector<Term*> cur{atom};
                    for (Term* nq : neqs) cur.push_back(th.term(th.not_fun(), nq));
                    step_buf << "(step " << d4 << " " << fmt_clause(cur)
                             << " :rule resolution :premises (" << d2 << " " << d3 << "))\n";
                    stats.total_steps += 5; stats.verified_rules += 3; stats.resolution_steps += 2;
                    std::string cur_id = d4;
                    for (size_t k = 0; k < neqs.size(); ++k) {
                        Term* nn_eq = th.term(th.not_fun(), neqs[k]);
                        Term* eq_ij = unwrap_annot(neqs[k]->as_app()->param(0));
                        std::string n_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << n_id << " " << fmt_clause({th.term(th.not_fun(), nn_eq), eq_ij})
                                 << " :rule not_not)\n";
                        std::vector<Term*> nxt;
                        for (Term* x : cur) if (x != nn_eq) nxt.push_back(x);
                        nxt.push_back(eq_ij);
                        std::string r_id = "t" + std::to_string(next_t++);
                        step_buf << "(step " << r_id << " " << fmt_clause(nxt)
                                 << " :rule resolution :premises (" << cur_id << " " << n_id << "))\n";
                        stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                        cur_id = std::move(r_id);
                        cur = std::move(nxt);
                    }
                    return cur_id;
                }
            } else if (neg && raw_lits.size() == 2 && neqs.size() == 1) {
                Term* n_atom = th.term(th.not_fun(), atom);
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> rs;
                for (Term* rl : raw_lits) rs.insert(unwrap_annot(rl));
                if (rs.count(n_atom) && rs.count(neqs[0])) {
                    Term* eq_d = raw_eq(th, atom, neqs[0]);
                    Term* n_eq_d = th.term(th.not_fun(), eq_d);
                    std::string d0 = "t" + std::to_string(next_t++);
                    std::string d1 = "t" + std::to_string(next_t++);
                    std::string d2 = "t" + std::to_string(next_t++);
                    step_buf << "(step " << d0 << " (cl " << fmt_term(eq_d) << ") :rule distinct_elim)\n";
                    step_buf << "(step " << d1 << " " << fmt_clause({n_eq_d, n_atom, neqs[0]}) << " :rule equiv_pos2)\n";
                    step_buf << "(step " << d2 << " " << fmt_clause({n_atom, neqs[0]})
                             << " :rule resolution :premises (" << d1 << " " << d0 << "))\n";
                    stats.total_steps += 3; stats.verified_rules += 2; ++stats.resolution_steps;
                    return d2;
                }
            } else if (neg && raw_lits.size() == 2 && neqs.size() >= 2 &&
                       !(ps.size() >= 3 && ps[0]->sort()->real_sort()->is_bool_sort())) {
                Term* conj = th.term(th.and_fun(), neqs);
                for (size_t i = 0; i < neqs.size(); ++i) {
                    std::vector<Term*> base{th.term(th.not_fun(), atom), neqs[i]};
                    Term* eq_d = raw_eq(th, atom, conj);
                    Term* n_eq_d = th.term(th.not_fun(), eq_d);
                    Term* n_atom = th.term(th.not_fun(), atom);
                    // Only emit when `raw_lits` matches `{n_atom, neqs[i]}` directly.
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> rs;
                    for (Term* rl : raw_lits) rs.insert(unwrap_annot(rl));
                    if (rs.count(n_atom) && rs.count(neqs[i])) {
                        std::string d0 = "t" + std::to_string(next_t++);
                        std::string d1 = "t" + std::to_string(next_t++);
                        std::string d2 = "t" + std::to_string(next_t++);
                        std::string d3 = "t" + std::to_string(next_t++);
                        std::string d4 = "t" + std::to_string(next_t++);
                        step_buf << "(step " << d0 << " (cl " << fmt_term(eq_d) << ") :rule distinct_elim)\n";
                        step_buf << "(step " << d1 << " " << fmt_clause({n_eq_d, n_atom, conj}) << " :rule equiv_pos2)\n";
                        step_buf << "(step " << d2 << " " << fmt_clause({n_atom, conj})
                                 << " :rule resolution :premises (" << d1 << " " << d0 << "))\n";
                        step_buf << "(step " << d3 << " " << fmt_clause({th.term(th.not_fun(), conj), neqs[i]})
                                 << " :rule and_pos :args (" << i << "))\n";
                        step_buf << "(step " << d4 << " " << fmt_clause({n_atom, neqs[i]})
                                 << " :rule resolution :premises (" << d2 << " " << d3 << "))\n";
                        stats.total_steps += 5; stats.verified_rules += 3; stats.resolution_steps += 2;
                        return d4;
                    }
                }
            }
        }

        // 4. Tseitin Bool gate definition axioms (reusing `try_emit_bridged_core`).
        for (Term* l : raw_lits) {
            Term* atom = nullptr; bool neg = false;
            unwrap_proxy_target(l, atom, neg);
            if (!atom || !atom->is_application()) continue;
            std::string_view afn = atom->as_app()->function()->name();
            std::string id;
            if (afn == smtlib::AND) {
                id = try_emit_bridged_core(neg ? ResoluteRule::AND_MINUS : ResoluteRule::AND_PLUS, raw_lits);
            } else if (afn == smtlib::OR) {
                id = try_emit_bridged_core(neg ? ResoluteRule::OR_MINUS : ResoluteRule::OR_PLUS, raw_lits);
            } else if (afn == smtlib::IMPLIES) {
                id = try_emit_bridged_core(neg ? ResoluteRule::IMP_MINUS : ResoluteRule::IMP_PLUS, raw_lits);
            } else if (afn == smtlib::XOR) {
                id = try_emit_bridged_core(neg ? ResoluteRule::XOR_MINUS : ResoluteRule::XOR_PLUS, raw_lits);
            } else if (afn == smtlib::ITE && atom->as_app()->num_params() == 3 &&
                       atom->as_app()->param(1)->sort()->real_sort()->is_bool_sort()) {
                id = try_emit_bridged_core(ResoluteRule::ITE1, raw_lits);
            } else if (afn == smtlib::EQUALS && atom->as_app()->num_params() == 2 &&
                       atom->as_app()->param(0)->sort()->real_sort()->is_bool_sort()) {
                id = try_emit_bridged_core(neg ? ResoluteRule::IFF_MINUS1 : ResoluteRule::IFF_PLUS1, raw_lits);
            }
            if (!id.empty()) return id;
        }
        return {};
    };

    struct Frame { Term* n; bool post; };
    std::vector<Frame> st{{resolute_proof, false}};
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> done;

    while (!st.empty()) {
        auto [node, post] = st.back();
        st.pop_back();
        if (!node || done.count(node)) continue;
        Term* raw = unwrap_annot(node);
        if (!raw || !raw->is_application()) return {};
        auto* app = raw->as_app();
        std::string_view fn = app->function()->name();

        if (fn == "assume") {
            if (app->num_params() != 1) return {};
            Term* arg = unwrap_annot(app->param(0));
            const auto& lits = split_lits_map[node];
            std::vector<Term*> raw_lits = extract_raw_clause_lits(th, arg);

            // Try linking this CNF assume leaf back to an original `(assert ...)` formula first.
            if (ctx && !ctx->assertions.empty() && !unit_or_leaves.count(node)) {
                int hit_idx = -1;
                if (auto it = deriv_by_unit.find(arg); it != deriv_by_unit.end()) {
                    hit_idx = it->second;
                } else if (auto it2 = deriv_by_norm.find(make_norm_key(raw_lits)); it2 != deriv_by_norm.end()) {
                    hit_idx = it2->second;
                } else if (!orig_to_proxy_term.empty()) {
                    if (auto itl = deriv_by_lifted.find(make_lifted_key(raw_lits)); itl != deriv_by_lifted.end()) {
                        hit_idx = itl->second;
                    }
                }
                if (hit_idx < 0) {
                    if (auto it3 = deriv_by_stripped.find(make_stripped_key(raw_lits)); it3 != deriv_by_stripped.end()) {
                        hit_idx = it3->second;
                    }
                }
                if (hit_idx < 0 && raw_lits.size() >= 2 && raw_lits.size() <= 512) {
                    if (auto itc = deriv_by_canon.find(make_canon_key(raw_lits, false)); itc != deriv_by_canon.end()) {
                        hit_idx = itc->second;
                    } else if (!orig_to_proxy_term.empty()) {
                        if (auto itcl = deriv_by_canon.find(make_canon_key(raw_lits, true)); itcl != deriv_by_canon.end()) {
                            hit_idx = itcl->second;
                        }
                    }
                }
                if (hit_idx >= 0) {
                    const DerivNode& dn = deriv_nodes[hit_idx];
                    if (!dn.is_cl && dn.raw_lits.size() == 1 && dn.raw_lits[0] == arg) {
                        std::string did = materialize_deriv(hit_idx);
                        unit_id[node] = did;
                        if (lits.size() <= 1) {
                            split_id[node] = did;
                            emitted_raw_lits[node] = {arg};
                        } else {
                            std::string tid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << tid << " " << fmt_clause(raw_lits)
                                     << " :rule or :premises (" << did << "))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            split_id[node] = tid;
                            emitted_raw_lits[node] = std::move(raw_lits);
                        }
                        emitted_lits[node] = lits;
                        done.insert(node);
                        continue;
                    }
                    std::string bridged_id;
                    std::vector<Term*> bridged_raw;
                    if (try_bridge_derived_clause(hit_idx, raw_lits, bridged_id, bridged_raw)) {
                        if (lits.size() <= 1) unit_id[node] = bridged_id;
                        split_id[node] = std::move(bridged_id);
                        emitted_raw_lits[node] = std::move(bridged_raw);
                        emitted_lits[node] = lits;
                        done.insert(node);
                        continue;
                    }
                }
                // Try O(1) member-indexed lookup before falling back to `deriv_by_len`
                // (handles large conjunctions of binary/small clauses where `deriv_by_len` caps out).
                if (raw_lits.size() >= 2 && raw_lits.size() <= 8) {
                    std::vector<const std::vector<int>*> buckets;
                    auto collect_bucket = [&](uint64_t id) {
                        if (!id) return;
                        if (auto mit = deriv_by_member.find(id); mit != deriv_by_member.end()) {
                            buckets.push_back(&mit->second);
                        }
                    };
                    for (Term* rl : raw_lits) {
                        Term* nl = norm_lit(th, rl);
                        collect_bucket(nl ? static_cast<uint64_t>(nl->id()) : 0ULL);
                        if (!orig_to_proxy_term.empty()) {
                            Term* ll = lift_proxies(rl, nullptr);
                            Term* nll = norm_lit(th, ll);
                            if (nll && nll != nl) collect_bucket(static_cast<uint64_t>(nll->id()));
                        }
                    }
                    std::sort(buckets.begin(), buckets.end(),
                              [](const std::vector<int>* a, const std::vector<int>* b) {
                                  return a->size() < b->size();
                              });
                    std::unordered_set<int> tried;
                    bool linked = false;
                    for (const std::vector<int>* b : buckets) {
                        for (int cidx : *b) {
                            if (tried.size() >= 128) break;
                            if (!tried.insert(cidx).second) continue;
                            if (deriv_nodes[cidx].raw_lits.size() != raw_lits.size()) continue;
                            std::string bridged_id;
                            std::vector<Term*> bridged_raw;
                            if (try_bridge_derived_clause(cidx, raw_lits, bridged_id, bridged_raw)) {
                                if (lits.size() <= 1) unit_id[node] = bridged_id;
                                split_id[node] = std::move(bridged_id);
                                emitted_raw_lits[node] = std::move(bridged_raw);
                                emitted_lits[node] = lits;
                                done.insert(node);
                                linked = true;
                                break;
                            }
                        }
                        if (linked || tried.size() >= 128) break;
                    }
                    if (linked) continue;
                }
                // Try LA-equivalence matching (e.g. `(<= x 0)` vs `(<= x 0.0)`, `(>= x 1)` vs `(not (< x 1.0))`).
                if (raw_lits.size() <= 4) {
                    if (auto bit = deriv_by_len.find(raw_lits.size()); bit != deriv_by_len.end()) {
                        bool linked = false;
                        for (int cidx : bit->second) {
                            if (deriv_nodes[cidx].is_cl && deriv_nodes[cidx].raw_lits.size() != raw_lits.size()) continue;
                            std::string bridged_id;
                            std::vector<Term*> bridged_raw;
                            if (try_bridge_derived_clause(cidx, raw_lits, bridged_id, bridged_raw)) {
                                if (lits.size() <= 1) unit_id[node] = bridged_id;
                                split_id[node] = std::move(bridged_id);
                                emitted_raw_lits[node] = std::move(bridged_raw);
                                emitted_lits[node] = lits;
                                done.insert(node);
                                linked = true;
                                break;
                            }
                        }
                        if (linked) continue;
                    }
                }
            }

            // Try emitting pure Alethe proofs for internal Clausifier axioms
            // (reflexivity, `ite` proxy branch definitions, `distinct`, Tseitin Bool gates).
            if (std::string ax_id = try_emit_internal_axiom(raw_lits); !ax_id.empty()) {
                bool is_uo = unit_or_leaves.count(node) != 0;
                if (!is_uo) {
                    if (lits.size() <= 1) unit_id[node] = ax_id;
                    split_id[node] = std::move(ax_id);
                    emitted_raw_lits[node] = std::move(raw_lits);
                    emitted_lits[node] = lits;
                    done.insert(node);
                    continue;
                }
                if (std::string uid = emit_clause_to_unit_or(ax_id, raw_lits, arg); !uid.empty()) {
                    unit_id[node] = std::move(uid);
                    split_id[node] = std::move(ax_id);
                    emitted_raw_lits[node] = std::move(raw_lits);
                    emitted_lits[node] = lits;
                    done.insert(node);
                    continue;
                }
                // Wait: if `unit_or_leaves` needs a nested `(or ...)`, leave `ax_id` unused?
                // Even cleaner: only call `emit_clause_to_unit_or` safely before emitting steps,
                // or keep `ax_id` as `split_id` and fall back to `emit_assume(arg)` for `unit_id`.
                split_id[node] = std::move(ax_id);
                unit_id[node] = emit_assume(arg);
                emitted_raw_lits[node] = std::move(raw_lits);
                emitted_lits[node] = lits;
                done.insert(node);
                continue;
            }

            std::string aid = emit_assume(arg);
            if (unit_or_leaves.count(node) || lits.size() <= 1) {
                unit_id[node] = aid;
            }
            if (lits.size() <= 1) {
                split_id[node] = aid;
                emitted_raw_lits[node] = {arg};
            } else if (split_or_leaves.count(node) || !unit_or_leaves.count(node)) {
                std::string tid = "t" + std::to_string(next_t++);
                step_buf << "(step " << tid << " " << fmt_clause(raw_lits)
                         << " :rule or :premises (" << aid << "))\n";
                ++stats.total_steps;
                ++stats.verified_rules;
                split_id[node] = tid;
                emitted_raw_lits[node] = std::move(raw_lits);
            } else {
                emitted_raw_lits[node] = {arg};
            }
            emitted_lits[node] = lits;
            done.insert(node);
            continue;
        }

        if (fn == "axiom" || fn == "oracle" || fn == "choose") {
            if (app->num_params() < 1) return {};
            Term* arg = app->param(0);
            ResoluteRule rule = (fn == "oracle") ? ResoluteRule::ORACLE : ResoluteRule::AXIOM;
            std::string param;
            if (arg->is_annotated()) {
                for (const auto& an : arg->as_annot()->annotations()) {
                    if (parse_resolute_rule(an.key, rule)) {
                        if (std::holds_alternative<std::string_view>(an.value)) {
                            param = std::string(std::get<std::string_view>(an.value));
                        }
                        break;
                    }
                }
            }
            const auto& lits = split_lits_map[node];
            std::vector<Term*> node_emitted_lits = lits;
            std::string emitted_id;
            // Handle 2-literal excluded middle `(cl (not F) F)` using a zero-hole Alethe subproof,
            // preserving raw double-negations for `:not-` and flipped equalities for `:symm`.
            if (rule == ResoluteRule::NOT_MINUS) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 2) {
                    auto is_nn_pair = [](Term* a, Term* b) -> bool {
                        a = unwrap_annot(a); b = unwrap_annot(b);
                        if (!is_app_named(a, smtlib::NOT) || a->as_app()->num_params() != 1) return false;
                        Term* m1 = unwrap_annot(a->as_app()->param(0));
                        if (!is_app_named(m1, smtlib::NOT) || m1->as_app()->num_params() != 1) return false;
                        Term* m2 = unwrap_annot(m1->as_app()->param(0));
                        if (!is_app_named(m2, smtlib::NOT) || m2->as_app()->num_params() != 1) return false;
                        return unwrap_annot(m2->as_app()->param(0)) == b;
                    };
                    if (is_nn_pair(raw_l[0], raw_l[1]) || is_nn_pair(raw_l[1], raw_l[0])) {
                        std::string tid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << tid << " " << fmt_clause(raw_l) << " :rule not_not)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        emitted_id = tid;
                        node_emitted_lits = raw_l;
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::SYMM) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 2) {
                    auto is_symm_pair = [&](Term* neg_eq, Term* pos_eq) -> bool {
                        neg_eq = unwrap_annot(neg_eq); pos_eq = unwrap_annot(pos_eq);
                        if (!is_app_named(neg_eq, smtlib::NOT) || neg_eq->as_app()->num_params() != 1) return false;
                        Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
                        return is_eq_pair(unwrap_annot(neg_eq->as_app()->param(0)), a0, a1) &&
                               is_eq_pair(pos_eq, b0, b1) &&
                               a0 == b1 && a1 == b0 && a0 != a1 && fmt_term(a0) != fmt_term(a1);
                    };
                    if (is_symm_pair(raw_l[0], raw_l[1])) {
                        emitted_id = emit_eq_symm_bridge(unwrap_annot(raw_l[0]->as_app()->param(0)), raw_l[1]);
                        if (!emitted_id.empty()) node_emitted_lits = raw_l;
                    } else if (is_symm_pair(raw_l[1], raw_l[0])) {
                        emitted_id = emit_eq_symm_bridge(unwrap_annot(raw_l[1]->as_app()->param(0)), raw_l[0]);
                        if (!emitted_id.empty()) node_emitted_lits = raw_l;
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::SELECTSTORE2) {
                // Direct 1-to-1 Alethe 2.0 translation of primitive `:selectstore2`:
                // `(cl (= k j) (= (select (store a k v) j) (select a j)))` ->
                //   anchor + assume (not (= k j)) + arrays_row + subproof + not_not.
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() == 2) {
                    for (int k_side = 0; k_side < 2; ++k_side) {
                        Term* eq_idx = unwrap_annot(raw_l[k_side]);
                        Term* eq_row = unwrap_annot(raw_l[1 - k_side]);
                        Term *ia = nullptr, *ib = nullptr, *ra = nullptr, *rb = nullptr;
                        if (!is_eq_pair(eq_idx, ia, ib) || !is_eq_pair(eq_row, ra, rb)) continue;
                        auto match_row = [&](Term* s_sto, Term* s_base) -> bool {
                            if (!is_app_named(s_sto, smtlib::SELECT) || s_sto->as_app()->num_params() != 2) return false;
                            if (!is_app_named(s_base, smtlib::SELECT) || s_base->as_app()->num_params() != 2) return false;
                            Term* sto = unwrap_annot(s_sto->as_app()->param(0));
                            Term* j1 = unwrap_annot(s_sto->as_app()->param(1));
                            Term* base = unwrap_annot(s_base->as_app()->param(0));
                            Term* j2 = unwrap_annot(s_base->as_app()->param(1));
                            if (j1 != j2 || !is_app_named(sto, smtlib::STORE) || sto->as_app()->num_params() != 3) return false;
                            if (unwrap_annot(sto->as_app()->param(0)) != base) return false;
                            Term* sk = unwrap_annot(sto->as_app()->param(1));
                            return (ia == sk && ib == j1) || (ia == j1 && ib == sk);
                        };
                        if (!match_row(ra, rb) && !match_row(rb, ra)) continue;
                        Term* n_eq_idx = th.term(th.not_fun(), eq_idx);
                        Term* nn_eq_idx = th.term(th.not_fun(), n_eq_idx);
                        Term* nnn_eq_idx = th.term(th.not_fun(), nn_eq_idx);
                        std::string sid = "t" + std::to_string(next_t++);
                        std::string aid = sid + ".a0";
                        std::string iid = sid + ".t0";
                        std::string s_nn = "t" + std::to_string(next_t++);
                        std::string s_out = "t" + std::to_string(next_t++);
                        step_buf << "(anchor :step " << sid << ")\n";
                        step_buf << "(assume " << aid << " " << fmt_term(n_eq_idx) << ")\n";
                        step_buf << "(step " << iid << " (cl " << fmt_term(eq_row)
                                 << ") :rule arrays_row :premises (" << aid << "))\n";
                        step_buf << "(step " << sid << " " << fmt_clause({nn_eq_idx, eq_row})
                                 << " :rule subproof :discharge (" << aid << "))\n";
                        step_buf << "(step " << s_nn << " " << fmt_clause({nnn_eq_idx, eq_idx})
                                 << " :rule not_not)\n";
                        step_buf << "(step " << s_out << " " << fmt_clause({eq_idx, eq_row})
                                 << " :rule resolution :premises (" << sid << " " << s_nn << "))\n";
                        stats.total_steps += 4;
                        stats.verified_rules += 3;
                        ++stats.resolution_steps;
                        emitted_id = std::move(s_out);
                        node_emitted_lits = {eq_idx, eq_row};
                        break;
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::CONG) {
                // Direct 1-to-1 Alethe 2.0 translation of primitive `:cong`:
                // `(cl (not (= a0 b0)) ... (= (f a0 ...) (f b0 ...)))` -> `eq_congruent`
                // (preserving exact arg count/order, including identical `(= a_i a_i)`).
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (raw_l.size() >= 2) {
                    Term* concl = unwrap_annot(raw_l.back());
                    Term *fa = nullptr, *fb = nullptr;
                    if (is_eq_pair(concl, fa, fb) && fa->is_application() && fb->is_application() &&
                        fa->as_app()->function() == fb->as_app()->function() &&
                        fa->as_app()->num_params() == fb->as_app()->num_params() &&
                        fa->as_app()->num_params() + 1 == raw_l.size()) {
                        bool exact = true;
                        for (size_t i = 0; i < fa->as_app()->num_params(); ++i) {
                            Term* nl = unwrap_annot(raw_l[i]);
                            if (!is_app_named(nl, smtlib::NOT) || nl->as_app()->num_params() != 1) { exact = false; break; }
                            Term *ea = nullptr, *eb = nullptr;
                            if (!is_eq_pair(unwrap_annot(nl->as_app()->param(0)), ea, eb)) { exact = false; break; }
                            Term* ai = unwrap_annot(fa->as_app()->param(i));
                            Term* bi = unwrap_annot(fb->as_app()->param(i));
                            if (ea != ai || eb != bi) { exact = false; break; }
                        }
                        if (exact) {
                            std::string tid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << tid << " " << fmt_clause(raw_l) << " :rule eq_congruent)\n";
                            ++stats.total_steps;
                            ++stats.verified_rules;
                            emitted_id = std::move(tid);
                            node_emitted_lits = raw_l;
                        }
                    }
                }
            }
            if (emitted_id.empty() && rule == ResoluteRule::DISTINCT_MINUS) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                bool handled_bool_dist = false;
                if (raw_l.size() == 2) {
                    for (size_t k = 0; k < 2; ++k) {
                        bool dneg = false;
                        Term* d_atom = strip_neg(raw_l[k], dneg);
                        if (!dneg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
                        auto dps = d_atom->as_app()->parameters();
                        if (dps.size() < 3 || !dps[0]->sort()->real_sort()->is_bool_sort()) continue;
                        Term* def_eq = raw_eq(th, d_atom, th.false_term());
                        std::string s_def = "t" + std::to_string(next_t++);
                        std::string s_ep = "t" + std::to_string(next_t++);
                        std::string s_imp = "t" + std::to_string(next_t++);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        std::string fid_c = get_false_id();
                        step_buf << "(step " << s_def << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                        step_buf << "(step " << s_ep << " "
                                 << fmt_clause({th.term(th.not_fun(), def_eq), raw_l[k], th.false_term()})
                                 << " :rule equiv_pos2)\n";
                        step_buf << "(step " << s_imp << " " << fmt_clause({raw_l[k], th.false_term()})
                                 << " :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                        step_buf << "(step " << s_fin << " " << fmt_clause({raw_l[k]})
                                 << " :rule resolution :premises (" << s_imp << " " << fid_c << "))\n";
                        stats.total_steps += 4; stats.verified_rules += 2; stats.resolution_steps += 2;
                        emitted_id = std::move(s_fin);
                        node_emitted_lits = {raw_l[k]};
                        handled_bool_dist = true;
                        break;
                    }
                }
                if (!handled_bool_dist) {
                    if (std::string d_id = try_emit_internal_axiom(raw_l); !d_id.empty()) {
                        emitted_id = std::move(d_id);
                        node_emitted_lits = std::move(raw_l);
                    }
                }
            }
            if (emitted_id.empty() &&
                (rule == ResoluteRule::ITE1 || rule == ResoluteRule::ITE2 || rule == ResoluteRule::ORACLE)) {
                std::vector<Term*> raw_l = extract_raw_clause_lits(th, arg);
                if (std::string ite_id = try_emit_internal_axiom(raw_l); !ite_id.empty()) {
                    emitted_id = std::move(ite_id);
                    node_emitted_lits = std::move(raw_l);
                }
            }
            if (emitted_id.empty() && lits.size() == 2 &&
                (rule == ResoluteRule::NOT_PLUS || rule == ResoluteRule::NOT_MINUS ||
                 rule == ResoluteRule::SYMM || rule == ResoluteRule::CONG ||
                 rule == ResoluteRule::TRANS)) {
                if (auto comp = find_complementary_pair(th, lits)) {
                    emitted_id = emit_subproof_em(lits, *comp);
                }
            }
            if (emitted_id.empty()) {
                AletheMapping am = map_axiom_to_alethe(th, rule, param, lits);
                if (am.is_hole && rule == ResoluteRule::DISTINCT_MINUS && lits.size() == 2) {
                    // Carcara 1.1.0 simplifies `(distinct b0 b1 b2 ...)` with >= 3 Bool args to `false`.
                    for (size_t k = 0; k < 2; ++k) {
                        bool neg = false;
                        Term* d_atom = strip_neg(lits[k], neg);
                        if (!neg || !is_app_named(d_atom, smtlib::DISTINCT)) continue;
                        auto ps = d_atom->as_app()->parameters();
                        if (ps.size() < 3 || !ps[0]->sort()->real_sort()->is_bool_sort()) continue;
                        Term* def_eq = raw_eq(th, d_atom, th.false_term());
                        std::string s_def = "t" + std::to_string(next_t++);
                        std::string s_ep = "t" + std::to_string(next_t++);
                        std::string s_imp = "t" + std::to_string(next_t++);
                        std::string s_fin = "t" + std::to_string(next_t++);
                        std::string fid_c = get_false_id();
                        step_buf << "(step " << s_def << " (cl " << fmt_term(def_eq) << ") :rule distinct_elim)\n";
                        step_buf << "(step " << s_ep << " "
                                 << fmt_clause({th.term(th.not_fun(), def_eq), lits[k], th.false_term()})
                                 << " :rule equiv_pos2)\n";
                        step_buf << "(step " << s_imp << " " << fmt_clause({lits[k], th.false_term()})
                                 << " :rule resolution :premises (" << s_ep << " " << s_def << "))\n";
                        step_buf << "(step " << s_fin << " " << fmt_clause({lits[k]})
                                 << " :rule resolution :premises (" << s_imp << " " << fid_c << "))\n";
                        stats.total_steps += 4; stats.verified_rules += 2; stats.resolution_steps += 2;
                        emitted_id = std::move(s_fin);
                        node_emitted_lits = {lits[k]};
                        break;
                    }
                }
                if (emitted_id.empty() && am.is_hole) {
                    emitted_id = try_emit_bridged_core(rule, lits);
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::ORACLE || rule == ResoluteRule::NOT_PLUS)) {
                    emitted_id = try_emit_bool_em(lits);
                }
                if (emitted_id.empty() && am.is_hole && rule == ResoluteRule::FARKAS) {
                    emitted_id = try_emit_la_diseq_bridge(lits);
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::EXPAND || rule == ResoluteRule::DEL_ANNOT) &&
                    lits.size() == 1) {
                    Term *ea = nullptr, *eb = nullptr;
                    bool eneg = false;
                    Term* eatom = strip_neg(lits[0], eneg);
                    if (!eneg && is_eq_pair(eatom, ea, eb)) {
                        Term* ua = unwrap_annot(ea);
                        Term* ub = unwrap_annot(eb);
                        bool matched = false;
                        if (rule == ResoluteRule::DEL_ANNOT) {
                            matched = (ua == ub);
                        } else {
                            if (ctx) {
                                for (const auto& [sym_t, def_t] : ctx->aux_defs) {
                                    if ((ua == sym_t && ub == def_t) || (ub == sym_t && ua == def_t)) {
                                        matched = true;
                                        break;
                                    }
                                }
                            }
                            auto match_let_or_def = [&](Term* lhs, Term* rhs) -> bool {
                                if (lhs->is_let()) {
                                    auto* lt = lhs->as_let();
                                    std::unordered_map<TermVariable*, Term*> sub;
                                    auto vs = lt->variables();
                                    auto vals = lt->values();
                                    for (size_t i = 0; i < vs.size() && i < vals.size(); ++i) sub[vs[i]] = vals[i];
                                    if (unwrap_annot(substitute_term(th, lt->subterm(), sub)) == rhs) return true;
                                }
                                if (lhs->is_application()) {
                                    auto* app = lhs->as_app();
                                    FunctionSymbol* fn = app->function();
                                    if (fn->is_defined() && fn->definition()) {
                                        std::unordered_map<TermVariable*, Term*> sub;
                                        auto formals = fn->definition_vars();
                                        for (size_t i = 0; i < formals.size() && i < app->num_params(); ++i) {
                                            sub[formals[i]] = app->param(i);
                                        }
                                        if (unwrap_annot(substitute_term(th, fn->definition(), sub)) == rhs) return true;
                                    }
                                }
                                return false;
                            };
                            if (!matched && (match_let_or_def(ua, ub) || match_let_or_def(ub, ua))) {
                                // Only emit `refl` when the Alethe checker can verify it (aux_defs);
                                // keep `let` / `define-fun` expansion honest unless Carcara expands them.
                                matched = false;
                            }
                        }
                        if (matched) {
                            std::string s0 = "t" + std::to_string(next_t++);
                            step_buf << "(step " << s0 << " " << fmt_clause({lits[0]}) << " :rule refl)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            emitted_id = std::move(s0);
                            node_emitted_lits = {lits[0]};
                        }
                    }
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::CONG || rule == ResoluteRule::TRANS ||
                     rule == ResoluteRule::SYMM || rule == ResoluteRule::REFL)) {
                    auto [cc_id, cc_lits] = try_emit_cc_alethe(lits);
                    if (!cc_id.empty()) {
                        emitted_id = std::move(cc_id);
                        node_emitted_lits = std::move(cc_lits);
                    }
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::CONG || rule == ResoluteRule::TRANS ||
                     rule == ResoluteRule::SYMM || rule == ResoluteRule::REFL)) {
                    // Pure linear arithmetic equality equivalence tagged as `:cong`
                    // (e.g. `(= (- (- x20 2) x59) 4) \/ (not (= x20 (+ 6 x59)))`):
                    // prove via `la_disequality` + 2x `la_generic` + 2x `resolution`.
                    auto try_emit_la_eq_pair = [&]() -> std::pair<std::string, std::vector<Term*>> {
                        for (size_t pi = 0; pi < lits.size(); ++pi) {
                            bool pneg = false;
                            Term* pat = strip_neg(lits[pi], pneg);
                            Term *pa = nullptr, *pb = nullptr;
                            if (pneg || !is_eq_pair(pat, pa, pb) ||
                                !pa->sort()->real_sort()->is_numeric_sort() ||
                                !pb->sort()->real_sort()->is_numeric_sort()) continue;
                            SMTAffineTerm dp = SMTAffineTerm::from_term(pa);
                            dp.add(Rational::mone(), SMTAffineTerm::from_term(pb));
                            Sort* ls1[2] = {pa->sort(), pb->sort()};
                            Sort* ls2[2] = {pb->sort(), pa->sort()};
                            FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
                            FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
                            if (!le_f1 || !le_f2) continue;
                            Term* le_ab = th.term(le_f1, pa, pb);
                            Term* le_ba = th.term(le_f2, pb, pa);
                            Term* nle_ab = th.term(th.not_fun(), le_ab);
                            Term* nle_ba = th.term(th.not_fun(), le_ba);
                            if (dp.is_zero()) {
                                if (pa == pb || fmt_term(pa) == fmt_term(pb)) {
                                    std::string s0 = "t" + std::to_string(next_t++);
                                    step_buf << "(step " << s0 << " " << fmt_clause({lits[pi]}) << " :rule eq_reflexive)\n";
                                    ++stats.total_steps; ++stats.verified_rules;
                                    return {s0, {lits[pi]}};
                                }
                                if (!is_exact_farkas_ex({le_ab}, {Rational::one()}, false) ||
                                    !is_exact_farkas_ex({le_ba}, {Rational::one()}, false)) continue;
                                std::string raw_d = "t" + std::to_string(next_t++);
                                std::string s0 = "t" + std::to_string(next_t++);
                                std::string s1 = "t" + std::to_string(next_t++);
                                std::string s2 = "t" + std::to_string(next_t++);
                                std::string s3 = "t" + std::to_string(next_t++);
                                std::string s4 = "t" + std::to_string(next_t++);
                                step_buf << "(step " << raw_d << " (cl (or " << fmt_term(lits[pi])
                                         << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                                         << ")) :rule la_disequality)\n";
                                step_buf << "(step " << s0 << " " << fmt_clause({lits[pi], nle_ab, nle_ba})
                                         << " :rule or :premises (" << raw_d << "))\n";
                                step_buf << "(step " << s1 << " " << fmt_clause({le_ab}) << " :rule la_generic :args (1))\n";
                                step_buf << "(step " << s2 << " " << fmt_clause({le_ba}) << " :rule la_generic :args (1))\n";
                                step_buf << "(step " << s3 << " " << fmt_clause({lits[pi], nle_ba})
                                         << " :rule resolution :premises (" << s0 << " " << s1 << "))\n";
                                step_buf << "(step " << s4 << " " << fmt_clause({lits[pi]})
                                         << " :rule resolution :premises (" << s3 << " " << s2 << "))\n";
                                stats.total_steps += 6; stats.verified_rules += 4; stats.resolution_steps += 2;
                                return {s4, {lits[pi]}};
                            }
                            if (dp.summands().empty()) continue;
                            for (size_t ni = 0; ni < lits.size(); ++ni) {
                                if (ni == pi) continue;
                                bool nneg = false;
                                Term* nat = strip_neg(lits[ni], nneg);
                                Term *na = nullptr, *nb = nullptr;
                                if (!nneg || !is_eq_pair(nat, na, nb) ||
                                    !na->sort()->real_sort()->is_numeric_sort() ||
                                    !nb->sort()->real_sort()->is_numeric_sort()) continue;
                                SMTAffineTerm dn = SMTAffineTerm::from_term(na);
                                dn.add(Rational::mone(), SMTAffineTerm::from_term(nb));
                                if (dn.summands().size() != dp.summands().size()) continue;
                                const auto& fe = *dp.summands().begin();
                                auto* bptr = dn.summands().find_ptr(fe.key);
                                if (!bptr || bptr->is_zero() || fe.value.is_zero()) continue;
                                Rational k = fe.value.div(*bptr);
                                if (k.is_zero() || dp.constant() != k.mul(dn.constant())) continue;
                                bool match = true;
                                for (const auto& ent : dp.summands()) {
                                    auto* bp = dn.summands().find_ptr(ent.key);
                                    if (!bp || ent.value != k.mul(*bp)) { match = false; break; }
                                }
                                if (!match) continue;
                                std::vector<Rational> cs1{Rational::one(), k};
                                std::vector<Rational> cs2{Rational::one(), k.negate()};
                                if (!is_exact_farkas_ex({le_ab, lits[ni]}, cs1, false) ||
                                    !is_exact_farkas_ex({le_ba, lits[ni]}, cs2, false)) continue;
                                std::string raw_d = "t" + std::to_string(next_t++);
                                std::string s0 = "t" + std::to_string(next_t++);
                                std::string s1 = "t" + std::to_string(next_t++);
                                std::string s2 = "t" + std::to_string(next_t++);
                                std::string s3 = "t" + std::to_string(next_t++);
                                std::string s4 = "t" + std::to_string(next_t++);
                                step_buf << "(step " << raw_d << " (cl (or " << fmt_term(lits[pi])
                                         << " " << fmt_term(nle_ab) << " " << fmt_term(nle_ba)
                                         << ")) :rule la_disequality)\n";
                                step_buf << "(step " << s0 << " " << fmt_clause({lits[pi], nle_ab, nle_ba})
                                         << " :rule or :premises (" << raw_d << "))\n";
                                step_buf << "(step " << s1 << " " << fmt_clause({le_ab, lits[ni]})
                                         << " :rule la_generic :args (" << fmt_la_generic_args({le_ab, lits[ni]}, cs1) << "))\n";
                                step_buf << "(step " << s2 << " " << fmt_clause({le_ba, lits[ni]})
                                         << " :rule la_generic :args (" << fmt_la_generic_args({le_ba, lits[ni]}, cs2) << "))\n";
                                step_buf << "(step " << s3 << " " << fmt_clause({lits[pi], nle_ba, lits[ni]})
                                         << " :rule resolution :premises (" << s0 << " " << s1 << "))\n";
                                step_buf << "(step " << s4 << " " << fmt_clause({lits[pi], lits[ni]})
                                         << " :rule resolution :premises (" << s3 << " " << s2 << "))\n";
                                stats.total_steps += 6; stats.verified_rules += 4; stats.resolution_steps += 2;
                                return {s4, {lits[pi], lits[ni]}};
                            }
                        }
                        return {"", {}};
                    };
                    auto [le_id, le_lits] = try_emit_la_eq_pair();
                    if (!le_id.empty()) {
                        emitted_id = std::move(le_id);
                        node_emitted_lits = std::move(le_lits);
                    }
                }
                if (emitted_id.empty() && am.is_hole && lits.size() == 3 &&
                    (rule == ResoluteRule::CONG || rule == ResoluteRule::TRANS)) {
                    // 3-literal transitivity across an affine identity:
                    // `(cl (= A B) (not (= X A)) (not (= Y B)))` where `SMTAffineTerm(X) == SMTAffineTerm(Y)`.
                    auto try_emit_la_trans3 = [&]() -> std::pair<std::string, std::vector<Term*>> {
                        for (size_t pi = 0; pi < 3; ++pi) {
                            bool pneg = false;
                            Term* pat = strip_neg(lits[pi], pneg);
                            Term *A = nullptr, *B = nullptr;
                            if (pneg || !is_eq_pair(pat, A, B)) continue;
                            A = unwrap_annot(A); B = unwrap_annot(B);
                            size_t i1 = (pi + 1) % 3, i2 = (pi + 2) % 3;
                            auto parse_neg_eq = [&](Term* lt, Term*& x, Term*& y) -> bool {
                                bool ng = false; Term* at = strip_neg(lt, ng);
                                if (!ng || !is_eq_pair(at, x, y)) return false;
                                x = unwrap_annot(x); y = unwrap_annot(y);
                                return true;
                            };
                            Term *e1a = nullptr, *e1b = nullptr, *e2a = nullptr, *e2b = nullptr;
                            if (!parse_neg_eq(lits[i1], e1a, e1b) || !parse_neg_eq(lits[i2], e2a, e2b)) continue;
                            auto match_order = [&](size_t ia, Term* ea, Term* eb, size_t ib, Term* fa, Term* fb) -> std::pair<std::string, std::vector<Term*>> {
                                Term* X = nullptr; bool flip_a = false;
                                if (ea == A) { X = eb; flip_a = false; }
                                else if (eb == A) { X = ea; flip_a = true; }
                                else return {"", {}};
                                Term* Y = nullptr; bool flip_b = false;
                                if (fb == B) { Y = fa; flip_b = false; }
                                else if (fa == B) { Y = fb; flip_b = true; }
                                else return {"", {}};
                                if (!X->sort()->real_sort()->is_numeric_sort() ||
                                    !Y->sort()->real_sort()->is_numeric_sort()) return {"", {}};
                                SMTAffineTerm dx = SMTAffineTerm::from_term(X);
                                dx.add(Rational::mone(), SMTAffineTerm::from_term(Y));
                                if (!dx.is_zero()) return {"", {}};
                                Sort* ls1[2] = {X->sort(), Y->sort()};
                                Sort* ls2[2] = {Y->sort(), X->sort()};
                                FunctionSymbol* le_f1 = th.get_function(smtlib::LEQ, ls1);
                                FunctionSymbol* le_f2 = th.get_function(smtlib::LEQ, ls2);
                                if (!le_f1 || !le_f2) return {"", {}};
                                Term* eq_xy = raw_eq(th, X, Y);
                                Term* le_xy = th.term(le_f1, X, Y);
                                Term* le_yx = th.term(le_f2, Y, X);
                                Term* nle_xy = th.term(th.not_fun(), le_xy);
                                Term* nle_yx = th.term(th.not_fun(), le_yx);
                                if (!is_exact_farkas_ex({le_xy}, {Rational::one()}, false) ||
                                    !is_exact_farkas_ex({le_yx}, {Rational::one()}, false)) return {"", {}};
                                std::string raw_d = "t" + std::to_string(next_t++);
                                std::string s0 = "t" + std::to_string(next_t++);
                                std::string s1 = "t" + std::to_string(next_t++);
                                std::string s2 = "t" + std::to_string(next_t++);
                                std::string s3 = "t" + std::to_string(next_t++);
                                std::string s_xy = "t" + std::to_string(next_t++);
                                step_buf << "(step " << raw_d << " (cl (or " << fmt_term(eq_xy)
                                         << " " << fmt_term(nle_xy) << " " << fmt_term(nle_yx)
                                         << ")) :rule la_disequality)\n";
                                step_buf << "(step " << s0 << " " << fmt_clause({eq_xy, nle_xy, nle_yx})
                                         << " :rule or :premises (" << raw_d << "))\n";
                                step_buf << "(step " << s1 << " " << fmt_clause({le_xy}) << " :rule la_generic :args (1))\n";
                                step_buf << "(step " << s2 << " " << fmt_clause({le_yx}) << " :rule la_generic :args (1))\n";
                                step_buf << "(step " << s3 << " " << fmt_clause({eq_xy, nle_yx})
                                         << " :rule resolution :premises (" << s0 << " " << s1 << "))\n";
                                step_buf << "(step " << s_xy << " " << fmt_clause({eq_xy})
                                         << " :rule resolution :premises (" << s3 << " " << s2 << "))\n";
                                stats.total_steps += 6; stats.verified_rules += 4; stats.resolution_steps += 2;
                                Term* eq_ax = raw_eq(th, A, X);
                                Term* eq_yb = raw_eq(th, Y, B);
                                Term* neq_ax = th.term(th.not_fun(), eq_ax);
                                Term* neq_xy = th.term(th.not_fun(), eq_xy);
                                Term* neq_yb = th.term(th.not_fun(), eq_yb);
                                std::string s_tr = "t" + std::to_string(next_t++);
                                std::string s_out = "t" + std::to_string(next_t++);
                                step_buf << "(step " << s_tr << " " << fmt_clause({neq_ax, neq_xy, neq_yb, pat})
                                         << " :rule eq_transitive)\n";
                                step_buf << "(step " << s_out << " " << fmt_clause({neq_ax, neq_yb, pat})
                                         << " :rule resolution :premises (" << s_tr << " " << s_xy << "))\n";
                                stats.total_steps += 2; ++stats.verified_rules; ++stats.resolution_steps;
                                Term* cur_na = neq_ax;
                                Term* cur_nb = neq_yb;
                                std::string cur_id = s_out;
                                if (flip_a) {
                                    std::string br = emit_eq_symm_bridge(neq_ax, lits[ia]);
                                    if (br.empty()) return {"", {}};
                                    std::string nr = "t" + std::to_string(next_t++);
                                    step_buf << "(step " << nr << " " << fmt_clause({lits[ia], cur_nb, pat})
                                             << " :rule resolution :premises (" << cur_id << " " << br << "))\n";
                                    ++stats.total_steps; ++stats.resolution_steps;
                                    cur_na = lits[ia]; cur_id = std::move(nr);
                                }
                                if (flip_b) {
                                    std::string br = emit_eq_symm_bridge(neq_yb, lits[ib]);
                                    if (br.empty()) return {"", {}};
                                    std::string nr = "t" + std::to_string(next_t++);
                                    step_buf << "(step " << nr << " " << fmt_clause({cur_na, lits[ib], pat})
                                             << " :rule resolution :premises (" << cur_id << " " << br << "))\n";
                                    ++stats.total_steps; ++stats.resolution_steps;
                                    cur_nb = lits[ib]; cur_id = std::move(nr);
                                }
                                return {cur_id, {cur_na, cur_nb, pat}};
                            };
                            if (auto r = match_order(i1, e1a, e1b, i2, e2a, e2b); !r.first.empty()) return r;
                            if (auto r = match_order(i2, e2a, e2b, i1, e1a, e1b); !r.first.empty()) return r;
                        }
                        return {"", {}};
                    };
                    auto [lt_id, lt_lits] = try_emit_la_trans3();
                    if (!lt_id.empty()) {
                        emitted_id = std::move(lt_id);
                        node_emitted_lits = std::move(lt_lits);
                    }
                }
                if (emitted_id.empty() && am.is_hole && lits.size() == 2) {
                    if (auto comp = find_complementary_pair(th, lits)) {
                        emitted_id = emit_subproof_em(lits, *comp);
                    }
                }
                if (emitted_id.empty() && am.is_hole &&
                    (rule == ResoluteRule::OR_PLUS || rule == ResoluteRule::NOT_PLUS || rule == ResoluteRule::ORACLE)) {
                    Term* not_false = th.term(th.not_fun(), th.false_term());
                    for (Term* x : lits) {
                        Term* ux = unwrap_annot(x);
                        if (ux == th.true_term()) {
                            emitted_id = get_true_id();
                            node_emitted_lits = {ux};
                            break;
                        }
                        if (ux == not_false) {
                            emitted_id = get_false_id();
                            node_emitted_lits = {ux};
                            break;
                        }
                        Term *ea = nullptr, *eb = nullptr;
                        if (is_eq_pair(ux, ea, eb) && (ea == eb || fmt_term(ea) == fmt_term(eb))) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(ux) << ") :rule eq_reflexive)\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            emitted_id = std::move(rid);
                            node_emitted_lits = {ux};
                            break;
                        }
                        if (is_app_named(ux, smtlib::NOT) && ux->as_app()->num_params() == 1 &&
                            is_const_false_num_eq(ux->as_app()->param(0))) {
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " (cl " << fmt_term(ux) << ") :rule la_generic :args (1))\n";
                            ++stats.total_steps; ++stats.verified_rules;
                            emitted_id = std::move(rid);
                            node_emitted_lits = {ux};
                            break;
                        }
                    }
                }
                bool emitted_is_hole = false;
                if (emitted_id.empty()) {
                    std::string tid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << tid << " " << fmt_clause(lits) << " :rule " << am.rule;
                    if (!am.args.empty()) step_buf << " :args (" << am.args << ")";
                    step_buf << ")";
                    if (!am.comment.empty()) step_buf << " ; resolute-rule: " << am.comment;
                    step_buf << "\n";
                    ++stats.total_steps;
                    if (am.is_hole) { ++stats.hole_steps; emitted_is_hole = true; }
                    else ++stats.verified_rules;
                    emitted_id = tid;
                }
                split_id[node] = emitted_id;
                if (unit_or_leaves.count(node)) {
                    Term* rl = leaf_raw_map[node];
                    std::string uid = emitted_is_hole ? std::string{} : emit_clause_to_unit_or(emitted_id, node_emitted_lits, rl);
                    if (uid.empty()) {
                        uid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << uid << " " << fmt_clause({rl}) << " :rule hole)"
                                 << " ; resolute-rule: " << resolute_rule_name(rule) << " (unit-or)\n";
                        ++stats.total_steps;
                        ++stats.hole_steps;
                    }
                    unit_id[node] = std::move(uid);
                }
            } else {
                split_id[node] = emitted_id;
                if (unit_or_leaves.count(node)) {
                    Term* rl = leaf_raw_map[node];
                    std::string uid = emit_clause_to_unit_or(emitted_id, node_emitted_lits, rl);
                    if (uid.empty()) {
                        uid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << uid << " " << fmt_clause({rl}) << " :rule hole)"
                                 << " ; resolute-rule: " << resolute_rule_name(rule) << " (unit-or)\n";
                        ++stats.total_steps;
                        ++stats.hole_steps;
                    }
                    unit_id[node] = std::move(uid);
                }
            }
            emitted_raw_lits[node] = node_emitted_lits;
            if (rule == ResoluteRule::CONG || rule == ResoluteRule::TRANS ||
                rule == ResoluteRule::SYMM || rule == ResoluteRule::REFL ||
                rule == ResoluteRule::NOT_MINUS || rule == ResoluteRule::DISTINCT_MINUS ||
                rule == ResoluteRule::SELECTSTORE2 || rule == ResoluteRule::ITE1 ||
                rule == ResoluteRule::ITE2 || rule == ResoluteRule::ORACLE) {
                // Keep exact oriented/double-negated raw literals in `emitted_raw_lits`,
                // while indexing normalized literals in `emitted_lits` for resolution matching.
                std::vector<Term*> normed;
                normed.reserve(node_emitted_lits.size());
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> ns;
                for (Term* x : node_emitted_lits) {
                    Term* nx = norm_lit(th, x);
                    if (ns.insert(nx).second) normed.push_back(nx);
                }
                emitted_lits[node] = std::move(normed);
            } else {
                emitted_lits[node] = std::move(node_emitted_lits);
            }
            done.insert(node);
            continue;
        }

        if (fn == "res") {
            if (app->num_params() != 3) return {};
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!done.count(p1)) st.push_back({p1, false});
                if (!done.count(p2)) st.push_back({p2, false});
                continue;
            }
            Term* piv = norm_lit(th, app->param(0));
            Term* npiv = neg_norm_lit(th, app->param(0));
            const auto& c1 = emitted_lits[p1];
            const auto& c2 = emitted_lits[p2];
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s1(c1.begin(), c1.end());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s2(c2.begin(), c2.end());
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
                } else {
                    // Sound proof trimming: if a child derived a strictly stronger clause (subset)
                    // that already omits the pivot, forward that stronger clause directly!
                    bool p1_has = s1.count(piv) || s1.count(npiv) || rl1 == piv || rl1 == npiv;
                    bool p2_has = s2.count(piv) || s2.count(npiv) || rl2 == piv || rl2 == npiv;
                    if (!p1_has) {
                        split_id[node] = split_id[p1];
                        emitted_lits[node] = c1;
                        emitted_raw_lits[node] = emitted_raw_lits.count(p1) ? emitted_raw_lits[p1] : c1;
                        done.insert(node);
                        continue;
                    }
                    if (!p2_has) {
                        split_id[node] = split_id[p2];
                        emitted_lits[node] = c2;
                        emitted_raw_lits[node] = emitted_raw_lits.count(p2) ? emitted_raw_lits[p2] : c2;
                        done.insert(node);
                        continue;
                    }
                    return {};
                }
            }
            std::string id1 = (use_u1 && unit_id.count(p1)) ? unit_id[p1] : split_id[p1];
            std::string id2 = (use_u2 && unit_id.count(p2)) ? unit_id[p2] : split_id[p2];
            Term* drop1 = dir1 ? piv : npiv;
            Term* drop2 = dir1 ? npiv : piv;
            std::vector<Term*> rc1;
            if (use_u1) {
                Term* raw_u = unwrap_annot(p1)->as_app()->param(0);
                rc1 = {unwrap_annot(raw_u)};
            } else {
                rc1 = emitted_raw_lits.count(p1) ? emitted_raw_lits[p1] : c1;
            }
            std::vector<Term*> rc2;
            if (use_u2) {
                Term* raw_u = unwrap_annot(p2)->as_app()->param(0);
                rc2 = {unwrap_annot(raw_u)};
            } else {
                rc2 = emitted_raw_lits.count(p2) ? emitted_raw_lits[p2] : c2;
            }

            auto norm_lifted = [&](Term* t) -> Term* {
                return norm_lit(th, orig_to_proxy_term.empty() ? t : lift_proxies(t, nullptr));
            };
            auto lift_raw = [&](Term* t) -> Term* {
                t = unwrap_annot(t);
                return orig_to_proxy_term.empty() ? t : lift_proxies(t, nullptr);
            };
            Term* drop1_l = norm_lifted(drop1);
            Term* drop2_l = norm_lifted(drop2);
            // Align raw pivot orientation and double negations for strict Carcara 1.1.0 resolution.
            auto align_side_to = [&](std::string& cur_id, std::vector<Term*>& rc,
                                     Term* drop_norm_l, Term* target_raw) {
                auto is_feq = [&](Term* a, Term* b) -> bool {
                    a = unwrap_annot(a); b = unwrap_annot(b);
                    bool na = is_app_named(a, smtlib::NOT) && a->as_app()->num_params() == 1;
                    bool nb = is_app_named(b, smtlib::NOT) && b->as_app()->num_params() == 1;
                    if (na != nb) return false;
                    if (na) { a = unwrap_annot(a->as_app()->param(0)); b = unwrap_annot(b->as_app()->param(0)); }
                    Term *a0 = nullptr, *a1 = nullptr, *b0 = nullptr, *b1 = nullptr;
                    return is_eq_pair(a, a0, a1) && is_eq_pair(b, b0, b1) && a0 != a1 &&
                           fmt_term(a0) != fmt_term(a1) &&
                           lift_raw(a0) == lift_raw(b1) && lift_raw(a1) == lift_raw(b0);
                };
                auto count_nots = [](Term* t) -> int {
                    t = unwrap_annot(t);
                    int n = 0;
                    while (t && is_app_named(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
                        ++n;
                        t = unwrap_annot(t->as_app()->param(0));
                    }
                    return n;
                };
                int want_nots = count_nots(target_raw);
                for (size_t pass = 0; pass < rc.size(); ++pass) {
                    Term* bad = nullptr;
                    for (Term* x : rc) {
                        if (norm_lifted(x) == drop_norm_l && lift_raw(x) != lift_raw(target_raw)) {
                            bad = x; break;
                        }
                    }
                    if (!bad) break;
                    Term* step_bl = bad;
                    while (lift_raw(step_bl) != lift_raw(target_raw) && count_nots(step_bl) >= want_nots + 2) {
                        Term* mid = unwrap_annot(step_bl->as_app()->param(0));
                        Term* next_bl = unwrap_annot(mid->as_app()->param(0));
                        Term* not_step_bl = th.term(th.not_fun(), step_bl);
                        std::string s_nn = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_nn << " " << fmt_clause({not_step_bl, next_bl}) << " :rule not_not)\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        std::vector<Term*> nxt;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                        for (Term* y : rc) if (y != step_bl && seen.insert(y).second) nxt.push_back(y);
                        if (seen.insert(next_bl).second) nxt.push_back(next_bl);
                        std::string rid = "t" + std::to_string(next_t++);
                        step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                 << " :rule resolution :premises (" << cur_id << " " << s_nn << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        cur_id = std::move(rid);
                        rc = std::move(nxt);
                        step_bl = next_bl;
                        if (lift_raw(step_bl) == lift_raw(target_raw)) break;
                    }
                    if (lift_raw(step_bl) != lift_raw(target_raw) && is_feq(step_bl, target_raw)) {
                        Term* sym_tgt = target_raw;
                        if (lift_raw(step_bl) != unwrap_annot(step_bl)) {
                            bool bneg = false;
                            Term* batom = strip_neg(step_bl, bneg);
                            Term *ba = nullptr, *bb = nullptr;
                            if (is_eq_pair(batom, ba, bb)) {
                                Term* eq_ba = th.mk_eq(bb, ba);
                                sym_tgt = bneg ? th.term(th.not_fun(), eq_ba) : eq_ba;
                            }
                        }
                        std::string br = emit_eq_symm_bridge(step_bl, sym_tgt);
                        if (!br.empty()) {
                            std::vector<Term*> nxt;
                            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                            for (Term* y : rc) if (y != step_bl && seen.insert(y).second) nxt.push_back(y);
                            if (seen.insert(sym_tgt).second) nxt.push_back(sym_tgt);
                            std::string rid = "t" + std::to_string(next_t++);
                            step_buf << "(step " << rid << " " << fmt_clause(nxt)
                                     << " :rule resolution :premises (" << cur_id << " " << br << "))\n";
                            ++stats.total_steps; ++stats.resolution_steps;
                            cur_id = std::move(rid);
                            rc = std::move(nxt);
                        }
                    }
                    if (step_bl == bad && !is_feq(step_bl, target_raw)) break;
                }
            };
            // Always align every raw variant matching `drop1`/`drop2` (e.g. when a CC clause
            // contains both `(not (= (f a) b))` and `(not (= b (f a)))`) for strict Carcara 1.1.0 resolution.
            if (!use_u1 && !use_u2) {
                Term* r1 = nullptr; Term* r2 = nullptr;
                for (Term* x : rc1) if (norm_lifted(x) == drop1_l) { r1 = x; break; }
                for (Term* x : rc2) if (norm_lifted(x) == drop2_l) { r2 = x; break; }
                if (r1 && r2) {
                    bool r2_neg = is_app_named(r2, smtlib::NOT) && r2->as_app()->num_params() == 1;
                    Term* r2_atom = r2_neg ? unwrap_annot(r2->as_app()->param(0)) : r2;
                    Term* want_r1 = r2_neg ? r2_atom : th.term(th.not_fun(), r2);
                    align_side_to(id1, rc1, drop1_l, want_r1);
                    Term* cur_r1 = nullptr;
                    for (Term* x : rc1) if (norm_lifted(x) == drop1_l) { cur_r1 = x; break; }
                    if (cur_r1) {
                        bool r1_neg = is_app_named(cur_r1, smtlib::NOT) && cur_r1->as_app()->num_params() == 1;
                        Term* r1_atom = r1_neg ? unwrap_annot(cur_r1->as_app()->param(0)) : cur_r1;
                        Term* want_r2 = r1_neg ? r1_atom : th.term(th.not_fun(), cur_r1);
                        align_side_to(id2, rc2, drop2_l, want_r2);
                    }
                }
            } else if (use_u1 && !use_u2 && rc1.size() == 1) {
                Term* r1 = rc1[0];
                bool r1_neg = is_app_named(r1, smtlib::NOT) && r1->as_app()->num_params() == 1;
                Term* want_r2 = r1_neg ? unwrap_annot(r1->as_app()->param(0)) : th.term(th.not_fun(), r1);
                align_side_to(id2, rc2, drop2_l, want_r2);
            } else if (!use_u1 && use_u2 && rc2.size() == 1) {
                Term* r2 = rc2[0];
                bool r2_neg = is_app_named(r2, smtlib::NOT) && r2->as_app()->num_params() == 1;
                Term* want_r1 = r2_neg ? unwrap_annot(r2->as_app()->param(0)) : th.term(th.not_fun(), r2);
                align_side_to(id1, rc1, drop1_l, want_r1);
            }

            std::vector<Term*> out_norm;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out_norm_seen;
            if (!use_u1) {
                for (Term* l : c1) if (norm_lifted(l) != drop1_l && out_norm_seen.insert(l).second) out_norm.push_back(l);
            }
            if (!use_u2) {
                for (Term* l : c2) if (norm_lifted(l) != drop2_l && out_norm_seen.insert(l).second) out_norm.push_back(l);
            }
            std::vector<Term*> out_raw;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out_raw_seen;
            if (!use_u1) {
                for (Term* l : rc1) if (norm_lifted(l) != drop1_l && out_raw_seen.insert(l).second) out_raw.push_back(l);
            }
            if (!use_u2) {
                for (Term* l : rc2) if (norm_lifted(l) != drop2_l && out_raw_seen.insert(l).second) out_raw.push_back(l);
            }
            std::string tid = "t" + std::to_string(next_t++);
            step_buf << "(step " << tid << " " << fmt_clause(out_raw)
                     << " :rule resolution :premises (" << id1 << " " << id2 << "))\n";
            ++stats.total_steps;
            ++stats.resolution_steps;
            bool derived_empty = out_raw.empty();
            split_id[node] = tid;
            emitted_lits[node] = std::move(out_norm);
            emitted_raw_lits[node] = std::move(out_raw);
            done.insert(node);
            if (derived_empty) break;
            continue;
        }
        return {};
    }

    // In Alethe, a bare `(assume a0 false)` or `(assume a0 (not true))` must be explicitly
    // closed with `:rule false`/`:rule true` + `:rule resolution` to derive `(cl)`.
    {
        Term* rr = unwrap_annot(resolute_proof);
        if (rr && rr->is_application() && rr->as_app()->function()->name() == "assume" &&
            rr->as_app()->num_params() == 1) {
            Term* arg = unwrap_annot(rr->as_app()->param(0));
            std::string aid = split_id.count(resolute_proof) ? split_id[resolute_proof]
                                                             : (unit_id.count(resolute_proof) ? unit_id[resolute_proof] : "");
            if (!aid.empty() && arg == th.false_term()) {
                std::string fid = get_false_id();
                std::string eid = "t" + std::to_string(next_t++);
                step_buf << "(step " << eid << " (cl) :rule resolution :premises (" << aid << " " << fid << "))\n";
                ++stats.total_steps;
                ++stats.resolution_steps;
            } else if (!aid.empty() && arg == neg_norm_lit(th, th.true_term())) {
                std::string tid_true = get_true_id();
                std::string eid = "t" + std::to_string(next_t++);
                step_buf << "(step " << eid << " (cl) :rule resolution :premises (" << aid << " " << tid_true << "))\n";
                ++stats.total_steps;
                ++stats.resolution_steps;
            }
        }
    }

    std::string body = assume_buf.str() + step_buf.str();
    std::string sh_defs = sh_def_buf.str();
    std::ostringstream def_buf;
    if (ctx && !ctx->aux_defs.empty()) {
        auto is_sym_char = [](unsigned char c) -> bool {
            return std::isalnum(c) || c == '_' || c == '.' || c == '-' || c == '@' || c == '!';
        };
        // Single linear token pass over `body` and `sh_defs` to collect all referenced `@...` symbols.
        std::unordered_set<std::string> body_syms;
        auto scan_syms = [&](const std::string& text) {
            for (size_t i = 0; i < text.size(); ) {
                if (text[i] == '@' && (i == 0 || !is_sym_char(static_cast<unsigned char>(text[i - 1])))) {
                    size_t j = i + 1;
                    while (j < text.size() && is_sym_char(static_cast<unsigned char>(text[j]))) ++j;
                    body_syms.emplace(text.substr(i, j - i));
                    i = j;
                } else {
                    ++i;
                }
            }
        };
        scan_syms(body);
        scan_syms(sh_defs);
        std::unordered_map<std::string, std::pair<Term*, Term*>> def_by_name;
        std::vector<std::string> def_names;
        for (const auto& [proxy, orig] : ctx->aux_defs) {
            if (!proxy || !orig || !proxy->is_application()) continue;
            auto* pa = proxy->as_app();
            if (pa->num_params() != 0) continue;
            std::string nm(pa->function()->name());
            if (nm.empty() || nm[0] != '@') continue;
            if (def_by_name.emplace(nm, std::make_pair(proxy, unwrap_annot(orig))).second) {
                def_names.push_back(nm);
            }
        }
        // Memoized check for whether a term has any proper descendant in `orig_to_proxy_name`,
        // preventing exponential DAG-to-tree string expansion in `print_term::append`.
        std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> has_proxy_memo;
        std::function<bool(Term*)> has_proxy_desc = [&](Term* t) -> bool {
            t = unwrap_annot(t);
            if (!t || !t->is_application()) return false;
            if (auto it = has_proxy_memo.find(t); it != has_proxy_memo.end()) return it->second;
            bool res = false;
            auto* app = t->as_app();
            for (Term* ch : app->parameters()) {
                Term* cu = unwrap_annot(ch);
                if (orig_to_proxy_name.count(cu) || proxy_to_orig.count(cu) || has_proxy_desc(cu)) {
                    res = true;
                    break;
                }
            }
            has_proxy_memo.emplace(t, res);
            return res;
        };
        std::function<void(std::string&, Term*, Term*, std::vector<std::string>&)> fmt_with_proxies =
            [&](std::string& out, Term* t, Term* root, std::vector<std::string>& deps) {
                t = unwrap_annot(t);
                if (!t) return;
                if (t != root) {
                    if (auto it = orig_to_proxy_name.find(t); it != orig_to_proxy_name.end()) {
                        out += it->second;
                        deps.push_back(it->second);
                        return;
                    }
                    if (t->is_application() && t->as_app()->num_params() == 0) {
                        std::string_view pnm = t->as_app()->function()->name();
                        if (!pnm.empty() && pnm[0] == '@' && def_by_name.count(std::string(pnm))) {
                            out += pnm;
                            deps.emplace_back(pnm);
                            return;
                        }
                    }
                }
                if (!t->is_application() || t->as_app()->num_params() == 0 || !has_proxy_desc(t)) {
                    print_term::append(out, t);
                    return;
                }
                auto* app = t->as_app();
                out.push_back('(');
                out += app->function()->indexed_name();
                for (Term* ch : app->parameters()) {
                    out.push_back(' ');
                    fmt_with_proxies(out, ch, root, deps);
                }
                out.push_back(')');
            };
        std::unordered_set<std::string> emitted_def;
        std::unordered_set<std::string> active_def;
        std::function<void(const std::string&)> emit_def_rec = [&](const std::string& nm) {
            if (emitted_def.count(nm) || !active_def.insert(nm).second) return;
            auto it = def_by_name.find(nm);
            if (it == def_by_name.end()) { active_def.erase(nm); return; }
            std::string rhs;
            std::vector<std::string> deps;
            Term* lifted_rhs = lift_proxies(it->second.second, it->second.second);
            fmt_with_proxies(rhs, lifted_rhs, lifted_rhs, deps);
            for (const std::string& other : deps) {
                if (other != nm) emit_def_rec(other);
            }
            def_buf << "(define-fun " << nm << " () " << it->second.first->sort()->to_string()
                    << " " << rhs << ")\n";
            emitted_def.insert(nm);
            active_def.erase(nm);
        };
        for (const std::string& nm : def_names) {
            if (body_syms.count(nm)) emit_def_rec(nm);
        }
    }

    if (out_stats) *out_stats = stats;
    return def_buf.str() + sh_defs + body;
}

bool AletheProof::check(std::string_view alethe_text, std::string& out_error,
                        AletheStats* out_stats, bool allow_hole) {
    AletheParser parser{alethe_text, 0};
    AletheStats stats;

    struct Scope {
        std::string anchor_id;
        std::unordered_map<std::string, std::string> assumed_formula;
    };
    std::vector<Scope> scopes;
    scopes.push_back({"", {}});

    std::unordered_map<std::string, std::vector<std::string>> step_cl;
    std::unordered_map<std::string, std::vector<std::string>> step_raw_cl;
    std::unordered_map<std::string, std::string> step_raw;
    std::unordered_map<std::string, SExpr> def_funs;
    std::unordered_set<std::string> known_ids;
    std::string last_id;
    bool saw_cmd = false;

    while (true) {
        SExpr cmd;
        bool eof = false;
        if (!parser.parse_next(cmd, out_error, eof)) return false;
        if (eof) break;
        if (cmd.is_atom || cmd.list.empty() || !cmd.list[0].is_atom) {
            out_error = "Malformed Alethe command";
            return false;
        }
        const std::string& kw = cmd.list[0].atom;
        saw_cmd = true;

        if (kw == "define-fun") {
            if (cmd.list.size() != 5 || !cmd.list[1].is_atom) {
                out_error = "Malformed define-fun command";
                return false;
            }
            def_funs[cmd.list[1].atom] = cmd.list[4];
            continue;
        }

        if (kw == "anchor") {
            std::string sid;
            for (size_t i = 1; i + 1 < cmd.list.size(); i += 2) {
                if (cmd.list[i].is_atom && cmd.list[i].atom == ":step" && cmd.list[i + 1].is_atom) {
                    sid = cmd.list[i + 1].atom;
                }
            }
            if (sid.empty()) { out_error = "anchor missing :step id"; return false; }
            scopes.push_back({sid, {}});
            continue;
        }

        if (kw == "assume") {
            if (cmd.list.size() != 3 || !cmd.list[1].is_atom) {
                out_error = "Malformed assume command";
                return false;
            }
            const std::string& id = cmd.list[1].atom;
            if (!known_ids.insert(id).second) {
                out_error = "Duplicate Alethe step id: " + id;
                return false;
            }
            std::string c = canon_sexpr_lit(cmd.list[2]);
            step_cl[id] = {c};
            step_raw_cl[id] = {cmd.list[2].to_string()};
            step_raw[id] = c;
            scopes.back().assumed_formula[id] = c;
            last_id = id;
            ++stats.total_steps;
            ++stats.assume_steps;
            continue;
        }

        if (kw == "step") {
            if (cmd.list.size() < 5 || !cmd.list[1].is_atom) {
                out_error = "Malformed step command";
                return false;
            }
            const std::string& id = cmd.list[1].atom;
            if (!known_ids.insert(id).second) {
                out_error = "Duplicate Alethe step id: " + id;
                return false;
            }
            bool is_cl = false;
            std::vector<std::string> lits = extract_cl_strings(cmd.list[2], is_cl);
            std::vector<std::string> raw_lits;
            if (!cmd.list[2].is_atom && !cmd.list[2].list.empty() &&
                cmd.list[2].list[0].is_atom && cmd.list[2].list[0].atom == "cl") {
                for (size_t li = 1; li < cmd.list[2].list.size(); ++li) {
                    raw_lits.push_back(cmd.list[2].list[li].to_string());
                }
            } else {
                raw_lits.push_back(cmd.list[2].to_string());
            }
            std::string rule;
            std::vector<std::string> premises;
            std::vector<SExpr> args;
            std::vector<std::string> discharge;
            for (size_t i = 3; i + 1 < cmd.list.size(); i += 2) {
                if (!cmd.list[i].is_atom) { out_error = "Expected keyword in step"; return false; }
                const std::string& key = cmd.list[i].atom;
                const SExpr& val = cmd.list[i + 1];
                if (key == ":rule" && val.is_atom) {
                    rule = val.atom;
                } else if (key == ":premises" && !val.is_atom) {
                    for (const auto& p : val.list) {
                        if (!p.is_atom) { out_error = "Non-atom premise id"; return false; }
                        premises.push_back(p.atom);
                    }
                } else if (key == ":args" && !val.is_atom) {
                    args = val.list;
                } else if (key == ":discharge" && !val.is_atom) {
                    for (const auto& d : val.list) {
                        if (!d.is_atom) { out_error = "Non-atom discharge id"; return false; }
                        discharge.push_back(d.atom);
                    }
                }
            }
            if (rule.empty()) { out_error = "step missing :rule: " + id; return false; }
            for (const std::string& p : premises) {
                if (!step_cl.count(p)) {
                    out_error = "Unknown premise id '" + p + "' in step " + id;
                    return false;
                }
            }
            ++stats.total_steps;

            if (rule == "hole") {
                if (!allow_hole) {
                    out_error = "Disallowed :rule hole in strict Alethe check (step " + id + ")";
                    return false;
                }
                ++stats.hole_steps;
            } else if (rule == "subproof") {
                if (scopes.size() <= 1 || scopes.back().anchor_id != id) {
                    out_error = "subproof scope mismatch for step " + id;
                    return false;
                }
                if (discharge.size() != 1 || !scopes.back().assumed_formula.count(discharge[0])) {
                    out_error = "subproof missing discharged local assumption in step " + id;
                    return false;
                }
                const std::string& af = scopes.back().assumed_formula[discharge[0]];
                std::unordered_set<std::string> lset(lits.begin(), lits.end());
                bool ok_em = lset.count(af) && lset.count(neg_str_lit(af));
                bool ok_disc = lset.count("(not " + af + ")") || lset.count(neg_str_lit(af));
                if (!ok_em && !ok_disc) {
                    out_error = "subproof conclusion missing discharged assumption negation in step " + id;
                    return false;
                }
                scopes.pop_back();
                ++stats.verified_rules;
            } else if (rule == "or" || rule == "and" || rule == "not_or" || rule == "not_and" ||
                       rule == "implies" || rule == "not_implies1" || rule == "not_implies2" ||
                       rule == "ite1" || rule == "ite2" || rule == "not_ite1" || rule == "not_ite2" ||
                       rule == "xor1" || rule == "xor2" || rule == "not_xor1" || rule == "not_xor2" ||
                       rule == "equiv1" || rule == "equiv2" || rule == "not_equiv1" || rule == "not_equiv2") {
                if (premises.size() != 1) {
                    out_error = "`" + rule + "` rule expects 1 premise in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "resolution") {
                if (premises.size() != 2) {
                    out_error = "`resolution` expects 2 premises in step " + id;
                    return false;
                }
                const auto& c1 = step_cl[premises[0]];
                const auto& c2 = step_cl[premises[1]];
                std::unordered_set<std::string> s1(c1.begin(), c1.end());
                std::unordered_set<std::string> s2(c2.begin(), c2.end());
                bool ok = false;
                std::unordered_set<std::string> concl(lits.begin(), lits.end());
                auto try_pivot = [&](const std::string& p, bool u1, bool u2) -> bool {
                    std::string np = neg_str_lit(p);
                    std::unordered_set<std::string> expected;
                    if (!u1) { for (const auto& x : c1) if (x != p) expected.insert(x); }
                    if (!u2) { for (const auto& x : c2) if (x != np) expected.insert(x); }
                    return expected == concl;
                };
                for (const auto& x : c1) {
                    std::string nx = neg_str_lit(x);
                    std::string wx = "(not " + x + ")";
                    if (s2.count(nx) && try_pivot(x, false, false)) { ok = true; break; }
                    if (s2.count(wx)) {
                        std::unordered_set<std::string> expected;
                        for (const auto& a : c1) if (a != x) expected.insert(a);
                        for (const auto& b : c2) if (b != wx) expected.insert(b);
                        if (expected == concl) { ok = true; break; }
                    }
                    if (step_raw.count(premises[1]) && step_raw[premises[1]] == nx && try_pivot(x, false, true)) { ok = true; break; }
                }
                if (!ok) {
                    for (const auto& x : c2) {
                        std::string nx = neg_str_lit(x);
                        std::string wx = "(not " + x + ")";
                        if (s1.count(wx)) {
                            std::unordered_set<std::string> expected;
                            for (const auto& a : c1) if (a != wx) expected.insert(a);
                            for (const auto& b : c2) if (b != x) expected.insert(b);
                            if (expected == concl) { ok = true; break; }
                        }
                        if (step_raw.count(premises[0]) && step_raw[premises[0]] == nx) {
                            std::unordered_set<std::string> expected;
                            for (const auto& y : c2) if (y != x) expected.insert(y);
                            if (expected == concl) { ok = true; break; }
                        }
                    }
                }
                if (!ok && step_raw.count(premises[0]) && step_raw.count(premises[1])) {
                    if (step_raw[premises[0]] == neg_str_lit(step_raw[premises[1]]) && concl.empty()) ok = true;
                }
                // Also accept exact oriented Carcara-style resolution (e.g. resolving `(not (= a b))`
                // against `(= a b)` while keeping `(not (= b a))` intact).
                if (!ok) {
                    const auto& rc1 = step_raw_cl[premises[0]];
                    const auto& rc2 = step_raw_cl[premises[1]];
                    std::unordered_set<std::string> rs1(rc1.begin(), rc1.end());
                    std::unordered_set<std::string> rs2(rc2.begin(), rc2.end());
                    std::unordered_set<std::string> rconcl(raw_lits.begin(), raw_lits.end());
                    auto check_raw_pair = [&](const std::string& p1, const std::string& p2) -> bool {
                        std::unordered_set<std::string> expected;
                        for (const auto& a : rc1) if (a != p1) expected.insert(a);
                        for (const auto& b : rc2) if (b != p2) expected.insert(b);
                        return expected == rconcl;
                    };
                    for (const auto& x : rc1) {
                        std::string wx = "(not " + x + ")";
                        if (rs2.count(wx) && check_raw_pair(x, wx)) { ok = true; break; }
                    }
                    if (!ok) {
                        for (const auto& x : rc2) {
                            std::string wx = "(not " + x + ")";
                            if (rs1.count(wx) && check_raw_pair(wx, x)) { ok = true; break; }
                        }
                    }
                }
                if (!ok && !def_funs.empty()) {
                    // Depth-bounded `define-fun` expansion fallback so resolutions between
                    // proxy literals (e.g. `(= x7 @ite.0.0)`) and original assertions
                    // (e.g. `(= x7 (ite ...))`) match just as under Carcara `--apply-function-defs`.
                    std::function<SExpr(const SExpr&, int, size_t&)> expand_defs =
                        [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                        if (depth >= 64 || budget == 0) return e;
                        if (e.is_atom) {
                            auto it = def_funs.find(e.atom);
                            if (it == def_funs.end()) return e;
                            --budget;
                            return expand_defs(it->second, depth + 1, budget);
                        }
                        if (e.list.empty()) return e;
                        SExpr out;
                        out.is_atom = false;
                        out.list.reserve(e.list.size());
                        for (const auto& ch : e.list) out.list.push_back(expand_defs(ch, depth, budget));
                        return out;
                    };
                    auto expand_lit = [&](const std::string& raw_s, const std::string& canon_s, bool canon) -> std::string {
                        if (raw_s.find('@') == std::string::npos) return canon ? canon_s : raw_s;
                        AletheParser ap{raw_s, 0};
                        SExpr se; bool se_eof = false; std::string se_err;
                        if (!ap.parse_next(se, se_err, se_eof)) return canon ? canon_s : raw_s;
                        size_t budget = 131072;
                        SExpr ex = expand_defs(se, 0, budget);
                        return canon ? canon_sexpr_lit(ex) : ex.to_string();
                    };
                    const auto& rc1 = step_raw_cl[premises[0]];
                    const auto& rc2 = step_raw_cl[premises[1]];
                    const auto& cc1 = step_cl[premises[0]];
                    const auto& cc2 = step_cl[premises[1]];
                    std::vector<std::string> ec1, ec2, econcl;
                    ec1.reserve(rc1.size()); ec2.reserve(rc2.size()); econcl.reserve(raw_lits.size());
                    for (size_t i = 0; i < rc1.size(); ++i) ec1.push_back(expand_lit(rc1[i], cc1[i], true));
                    for (size_t i = 0; i < rc2.size(); ++i) ec2.push_back(expand_lit(rc2[i], cc2[i], true));
                    for (size_t i = 0; i < raw_lits.size(); ++i) econcl.push_back(expand_lit(raw_lits[i], lits[i], true));
                    std::unordered_set<std::string> es2(ec2.begin(), ec2.end());
                    std::unordered_set<std::string> ec_set(econcl.begin(), econcl.end());
                    auto try_exp_pivot = [&](const std::string& p1, const std::string& p2) -> bool {
                        std::unordered_set<std::string> expected;
                        for (const auto& a : ec1) if (a != p1) expected.insert(a);
                        for (const auto& b : ec2) if (b != p2) expected.insert(b);
                        return expected == ec_set;
                    };
                    for (const auto& x : ec1) {
                        std::string nx = neg_str_lit(x);
                        std::string wx = "(not " + x + ")";
                        if (es2.count(nx) && try_exp_pivot(x, nx)) { ok = true; break; }
                        if (es2.count(wx) && try_exp_pivot(x, wx)) { ok = true; break; }
                    }
                    if (!ok) {
                        std::unordered_set<std::string> es1(ec1.begin(), ec1.end());
                        for (const auto& x : ec2) {
                            std::string wx = "(not " + x + ")";
                            if (es1.count(wx) && try_exp_pivot(wx, x)) { ok = true; break; }
                        }
                    }
                    if (!ok) {
                        std::vector<std::string> er1, er2, erconcl;
                        er1.reserve(rc1.size()); er2.reserve(rc2.size()); erconcl.reserve(raw_lits.size());
                        for (size_t i = 0; i < rc1.size(); ++i) er1.push_back(expand_lit(rc1[i], cc1[i], false));
                        for (size_t i = 0; i < rc2.size(); ++i) er2.push_back(expand_lit(rc2[i], cc2[i], false));
                        for (size_t i = 0; i < raw_lits.size(); ++i) erconcl.push_back(expand_lit(raw_lits[i], lits[i], false));
                        std::unordered_set<std::string> ers1(er1.begin(), er1.end());
                        std::unordered_set<std::string> ers2(er2.begin(), er2.end());
                        std::unordered_set<std::string> erc_set(erconcl.begin(), erconcl.end());
                        auto try_er_pivot = [&](const std::string& p1, const std::string& p2) -> bool {
                            std::unordered_set<std::string> expected;
                            for (const auto& a : er1) if (a != p1) expected.insert(a);
                            for (const auto& b : er2) if (b != p2) expected.insert(b);
                            return expected == erc_set;
                        };
                        for (const auto& x : er1) {
                            std::string wx = "(not " + x + ")";
                            if (ers2.count(wx) && try_er_pivot(x, wx)) { ok = true; break; }
                        }
                        if (!ok) {
                            for (const auto& x : er2) {
                                std::string wx = "(not " + x + ")";
                                if (ers1.count(wx) && try_er_pivot(wx, x)) { ok = true; break; }
                            }
                        }
                    }
                }
                if (!ok) {
                    out_error = "Invalid `resolution` step " + id;
                    return false;
                }
                ++stats.resolution_steps;
            } else if (rule == "reordering") {
                if (premises.size() != 1) {
                    out_error = "`reordering` expects 1 premise in step " + id;
                    return false;
                }
                std::unordered_set<std::string> pset(step_cl[premises[0]].begin(), step_cl[premises[0]].end());
                std::unordered_set<std::string> cset(lits.begin(), lits.end());
                if (pset != cset) {
                    out_error = "`reordering` conclusion mismatch in step " + id;
                    return false;
                }
            } else if (rule == "eq_reflexive") {
                std::string a, b;
                const SExpr& eq_node = is_cl ? (cmd.list[2].list.size() == 2 ? cmd.list[2].list[1] : cmd.list[2]) : cmd.list[2];
                if (lits.size() != 1 || !sexpr_is_eq(eq_node, a, b) || a != b) {
                    out_error = "Invalid `eq_reflexive` in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "refl") {
                std::string a, b;
                const SExpr& eq_node = is_cl ? (cmd.list[2].list.size() == 2 ? cmd.list[2].list[1] : cmd.list[2]) : cmd.list[2];
                if (lits.size() != 1 || !sexpr_is_eq(eq_node, a, b)) {
                    out_error = "Invalid `refl` in step " + id;
                    return false;
                }
                if (a != b) {
                    std::unordered_map<std::string, SExpr> exp_memo;
                    std::unordered_set<std::string> exp_active;
                    std::function<SExpr(const SExpr&, int, size_t&)> expand_d =
                        [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                        if (depth >= 512 || budget == 0) return e;
                        if (e.is_atom) {
                            auto it = def_funs.find(e.atom);
                            if (it == def_funs.end()) return e;
                            if (auto mit = exp_memo.find(e.atom); mit != exp_memo.end()) return mit->second;
                            if (!exp_active.insert(e.atom).second) return e;
                            --budget;
                            SExpr res = expand_d(it->second, depth + 1, budget);
                            exp_active.erase(e.atom);
                            exp_memo.emplace(e.atom, res);
                            return res;
                        }
                        if (e.list.empty()) return e;
                        SExpr out;
                        out.is_atom = false;
                        out.list.reserve(e.list.size());
                        for (const auto& ch : e.list) out.list.push_back(expand_d(ch, depth, budget));
                        return out;
                    };
                    auto norm_def = [&](const std::string& s) {
                        AletheParser ap{s, 0};
                        SExpr se; bool eof = false; std::string er;
                        if (!ap.parse_next(se, er, eof)) return s;
                        size_t budget = 1048576;
                        return expand_d(se, 0, budget).to_string();
                    };
                    if (def_funs.empty() || norm_def(a) != norm_def(b)) {
                        out_error = "Invalid `refl` in step " + id;
                        return false;
                    }
                }
                ++stats.verified_rules;
            } else if (rule == "eq_transitive") {
                if (lits.empty()) {
                    out_error = "Empty `eq_transitive` in step " + id;
                    return false;
                }
                std::unordered_map<std::string, std::vector<std::string>> adj;
                std::string pa, pb;
                int pos_cnt = 0;
                for (const auto& lt : lits) {
                    bool is_neg = (lt.rfind("(not ", 0) == 0 && lt.size() > 6 && lt.back() == ')');
                    std::string atom = is_neg ? lt.substr(5, lt.size() - 6) : lt;
                    AletheParser ap{atom, 0};
                    SExpr ae; bool ae_eof = false; std::string ae_err;
                    std::string ea, eb;
                    if (!ap.parse_next(ae, ae_err, ae_eof) || !sexpr_is_eq(ae, ea, eb)) {
                        out_error = "Non-equality literal in `eq_transitive` step " + id;
                        return false;
                    }
                    if (!is_neg) { pa = ea; pb = eb; ++pos_cnt; }
                    else { adj[ea].push_back(eb); adj[eb].push_back(ea); }
                }
                bool reach = (pos_cnt == 1 && pa == pb);
                if (pos_cnt == 1 && !reach) {
                    std::unordered_set<std::string> vis{pa};
                    std::vector<std::string> q{pa};
                    for (size_t qi = 0; qi < q.size() && !reach; ++qi) {
                        auto it = adj.find(q[qi]);
                        if (it == adj.end()) continue;
                        for (const auto& nxt : it->second) {
                            if (nxt == pb) { reach = true; break; }
                            if (vis.insert(nxt).second) q.push_back(nxt);
                        }
                    }
                }
                if (!reach && pos_cnt == 1 && !def_funs.empty()) {
                    std::unordered_map<std::string, SExpr> exp_memo;
                    std::unordered_set<std::string> exp_active;
                    std::function<SExpr(const SExpr&, int, size_t&)> expand_d =
                        [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                        if (depth >= 512 || budget == 0) return e;
                        if (e.is_atom) {
                            auto it = def_funs.find(e.atom);
                            if (it == def_funs.end()) return e;
                            if (auto mit = exp_memo.find(e.atom); mit != exp_memo.end()) return mit->second;
                            if (!exp_active.insert(e.atom).second) return e;
                            --budget;
                            SExpr res = expand_d(it->second, depth + 1, budget);
                            exp_active.erase(e.atom);
                            exp_memo.emplace(e.atom, res);
                            return res;
                        }
                        if (e.list.empty()) return e;
                        SExpr out;
                        out.is_atom = false;
                        out.list.reserve(e.list.size());
                        for (const auto& ch : e.list) out.list.push_back(expand_d(ch, depth, budget));
                        return out;
                    };
                    auto norm_def = [&](const std::string& s) {
                        AletheParser ap{s, 0};
                        SExpr se; bool eof = false; std::string er;
                        if (!ap.parse_next(se, er, eof)) return s;
                        size_t budget = 1048576;
                        return expand_d(se, 0, budget).to_string();
                    };
                    std::unordered_map<std::string, std::vector<std::string>> eadj;
                    for (const auto& [k, vs] : adj) {
                        std::string nk = norm_def(k);
                        for (const auto& v : vs) eadj[nk].push_back(norm_def(v));
                    }
                    std::string npa = norm_def(pa), npb = norm_def(pb);
                    if (npa == npb) reach = true;
                    else {
                        std::unordered_set<std::string> vis{npa};
                        std::vector<std::string> q{npa};
                        for (size_t qi = 0; qi < q.size() && !reach; ++qi) {
                            auto it = eadj.find(q[qi]);
                            if (it == eadj.end()) continue;
                            for (const auto& nxt : it->second) {
                                if (nxt == npb) { reach = true; break; }
                                if (vis.insert(nxt).second) q.push_back(nxt);
                            }
                        }
                    }
                }
                if (!reach) {
                    out_error = "Invalid `eq_transitive` chain in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "eq_congruent" || rule == "eq_congruent_pred") {
                std::vector<std::pair<std::string, std::string>> neg_eqs;
                SExpr pos_lhs, pos_rhs;
                int pos_cnt = 0;
                for (const auto& lt : lits) {
                    bool is_neg = (lt.rfind("(not ", 0) == 0 && lt.size() > 6 && lt.back() == ')');
                    std::string atom = is_neg ? lt.substr(5, lt.size() - 6) : lt;
                    AletheParser ap{atom, 0};
                    SExpr ae; bool ae_eof = false; std::string ae_err;
                    if (!ap.parse_next(ae, ae_err, ae_eof) || ae.is_atom || ae.list.size() != 3 ||
                        !ae.list[0].is_atom || ae.list[0].atom != "=") {
                        out_error = "Non-equality literal in `" + rule + "` step " + id;
                        return false;
                    }
                    if (!is_neg) { pos_lhs = ae.list[1]; pos_rhs = ae.list[2]; ++pos_cnt; }
                    else neg_eqs.emplace_back(ae.list[1].to_string(), ae.list[2].to_string());
                }
                if (pos_cnt == 1 && pos_lhs.is_atom) {
                    if (auto dit = def_funs.find(pos_lhs.atom); dit != def_funs.end()) {
                        pos_lhs = dit->second;
                    }
                }
                if (pos_cnt == 1 && pos_rhs.is_atom) {
                    if (auto dit = def_funs.find(pos_rhs.atom); dit != def_funs.end()) {
                        pos_rhs = dit->second;
                    }
                }
                bool ok = (pos_cnt == 1 && !pos_lhs.is_atom && !pos_rhs.is_atom &&
                           pos_lhs.list.size() == pos_rhs.list.size() && pos_lhs.list.size() >= 2 &&
                           pos_lhs.list[0].to_string() == pos_rhs.list[0].to_string());
                if (ok) {
                    auto expand_str = [&](const std::string& s) -> std::string {
                        if (def_funs.empty() || s.find('@') == std::string::npos) return s;
                        std::function<SExpr(const SExpr&, int, size_t&)> ex_rec =
                            [&](const SExpr& e, int depth, size_t& budget) -> SExpr {
                            if (depth >= 64 || budget == 0) return e;
                            if (e.is_atom) {
                                auto it = def_funs.find(e.atom);
                                if (it == def_funs.end()) return e;
                                --budget;
                                return ex_rec(it->second, depth + 1, budget);
                            }
                            if (e.list.empty()) return e;
                            SExpr out;
                            out.is_atom = false;
                            out.list.reserve(e.list.size());
                            for (const auto& ch : e.list) out.list.push_back(ex_rec(ch, depth, budget));
                            return out;
                        };
                        AletheParser ap{s, 0};
                        SExpr se; bool se_eof = false; std::string se_err;
                        if (!ap.parse_next(se, se_err, se_eof)) return s;
                        size_t budget = 131072;
                        return ex_rec(se, 0, budget).to_string();
                    };
                    for (size_t i = 1; i < pos_lhs.list.size(); ++i) {
                        std::string a = pos_lhs.list[i].to_string();
                        std::string b = pos_rhs.list[i].to_string();
                        bool found = false;
                        for (const auto& [na, nb] : neg_eqs) {
                            if ((na == a && nb == b) || (na == b && nb == a)) { found = true; break; }
                        }
                        if (!found && !def_funs.empty()) {
                            std::string ea = expand_str(a);
                            std::string eb = expand_str(b);
                            for (const auto& [na, nb] : neg_eqs) {
                                std::string ena = expand_str(na);
                                std::string enb = expand_str(nb);
                                if ((ena == ea && enb == eb) || (ena == eb && enb == ea)) { found = true; break; }
                            }
                        }
                        if (!found) { ok = false; break; }
                    }
                }
                if (!ok) {
                    out_error = "Invalid `" + rule + "` in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "and_pos" || rule == "or_neg") {
                if (lits.size() != 2 || args.size() != 1 || !args[0].is_atom) {
                    out_error = "Invalid `" + rule + "` arity/args in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "la_disequality") {
                if (lits.size() != 1 && lits.size() != 3) {
                    out_error = "`la_disequality` expects 1 or 3 literals in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "arrays_row") {
                if (premises.size() != 1) {
                    out_error = "`arrays_row` expects 1 premise in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "not_not") {
                if (lits.size() != 2) {
                    out_error = "`not_not` expects 2 literals in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else if (rule == "la_generic") {
                if (!args.empty() && args.size() != lits.size()) {
                    out_error = "`la_generic` args count mismatch in step " + id;
                    return false;
                }
                ++stats.verified_rules;
            } else {
                ++stats.verified_rules;
            }

            if (scopes.size() > 1 && (rule == "reordering" || rule == "arrays_row")) {
                // Inner subproof step; keep active scope open and don't clobber outer stats.
                step_cl[id] = std::move(lits);
                step_raw_cl[id] = std::move(raw_lits);
                step_raw[id] = is_cl ? "" : canon_sexpr_lit(cmd.list[2]);
                continue;
            }
            step_cl[id] = std::move(lits);
            step_raw_cl[id] = std::move(raw_lits);
            step_raw[id] = is_cl ? "" : canon_sexpr_lit(cmd.list[2]);
            last_id = id;
            continue;
        }

        out_error = "Unknown Alethe command: " + kw;
        return false;
    }

    if (!saw_cmd || last_id.empty()) {
        out_error = "Empty Alethe proof";
        return false;
    }
    if (scopes.size() != 1) {
        out_error = "Unclosed Alethe anchor scope";
        return false;
    }
    if (!step_cl[last_id].empty()) {
        out_error = "Final Alethe step does not derive the empty clause (cl)";
        return false;
    }
    if (out_stats) *out_stats = stats;
    return true;
}

} // namespace helix
