#include "model/mbp/mbp_internal.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::mbp {

namespace {

using detail::contains_any;
using detail::eval_rat;
using detail::is_bool_op;
using detail::strip_ann;

// Sparse linear expression: sum c_i * x_i + k.
struct LinExpr {
    std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> coeffs;
    Rational k = Rational::zero();

    Rational coeff_of(Term* v) const {
        auto it = coeffs.find(v);
        return it == coeffs.end() ? Rational::zero() : it->second;
    }

    void add_term(Term* v, const Rational& c) {
        if (c.is_zero()) return;
        auto it = coeffs.find(v);
        if (it == coeffs.end()) {
            coeffs.emplace(v, c);
        } else {
            Rational nv = it->second.add(c);
            if (nv.is_zero()) coeffs.erase(it);
            else it->second = std::move(nv);
        }
    }

    void add_scaled(const LinExpr& o, const Rational& s) {
        if (s.is_zero()) return;
        k = k.add(o.k.mul(s));
        for (const auto& [v, c] : o.coeffs) {
            add_term(v, c.mul(s));
        }
    }

    void scale(const Rational& s) {
        if (s.is_zero()) { coeffs.clear(); k = Rational::zero(); return; }
        k = k.mul(s);
        for (auto& [_, c] : coeffs) c = c.mul(s);
    }

    void negate() { scale(Rational::mone()); }

    bool is_const() const noexcept { return coeffs.empty(); }

    Rational eval(const EvalFn& eval_fn) const {
        Rational r = k;
        for (const auto& [v, c] : coeffs) r = r.add(c.mul(eval_rat(eval_fn, v)));
        return r;
    }

    // Substitute `v := rhs` (where `rhs` does not contain `v`).
    void substitute(Term* v, const LinExpr& rhs) {
        auto it = coeffs.find(v);
        if (it == coeffs.end()) return;
        Rational cv = it->second;
        coeffs.erase(it);
        add_scaled(rhs, cv);
    }

    Term* to_term(Theory& th, Sort* sort) const {
        if (coeffs.empty()) return th.constant(k, sort);
        Sort* s2[2] = {sort, sort};
        FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, s2);
        FunctionSymbol* mul_f = th.get_function(smtlib::MUL, s2);
        std::vector<Term*> vars;
        vars.reserve(coeffs.size());
        for (const auto& [v, _] : coeffs) vars.push_back(v);
        std::sort(vars.begin(), vars.end());
        std::vector<Term*> parts;
        parts.reserve(vars.size() + 1);
        for (Term* v : vars) {
            const Rational& c = coeffs.at(v);
            if (c.is_one()) parts.push_back(v);
            else parts.push_back(th.term(mul_f, th.constant(c, sort), v));
        }
        if (!k.is_zero()) parts.push_back(th.constant(k, sort));
        Term* acc = parts[0];
        for (size_t i = 1; i < parts.size(); ++i) acc = th.term(plus_f, acc, parts[i]);
        return acc;
    }
};

bool affine_from_term_checked(Term* t,
                              const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& elim_set,
                              LinExpr& out) {
    // Reject nonlinear products or opaque ops involving eliminated variables.
    SMTAffineTerm aff = SMTAffineTerm::from_term(t);
    out.coeffs.clear();
    out.k = aff.constant();
    for (const auto& se : aff.summands()) {
        Term* v = se.key;
        if (!elim_set.count(v) && contains_any(v, elim_set)) {
            return false;
        }
        out.add_term(v, se.value);
    }
    return true;
}

bool parse_linear_literal(Term* raw,
                          const EvalFn& eval_fn,
                          const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& elim_set,
                          bool is_int,
                          struct LinearConstraint& out);

struct LinearConstraint {
    // GT=0 (> 0), GE=1 (>= 0), EQ=2 (= 0), POS_DIV=3 (div | expr), NEG_DIV=4 (not (div | expr))
    enum Tag : uint8_t { GT = 0, GE = 1, EQ = 2, POS_DIV = 3, NEG_DIV = 4 };
    Tag tag = GE;
    LinExpr expr;
    BigInt divisor{1};

    void normalize_int_ineq() {
        if (tag == GT) {
            // expr > 0 over Z <=> expr - 1 >= 0
            expr.k = expr.k.sub(Rational::one());
            tag = GE;
        }
        if (tag == GE || tag == EQ) {
            BigInt lcm_d = expr.k.denominator();
            for (const auto& [_, c] : expr.coeffs) lcm_d = BigInt::lcm(lcm_d, c.denominator());
            if (lcm_d > BigInt(1)) expr.scale(Rational::value_of(lcm_d));
        }
    }

    Term* to_term(Theory& th, bool is_int) const {
        Sort* s = is_int ? th.int_sort() : th.real_sort();
        Sort* s2[2] = {s, s};
        Term* zero = th.constant(Rational::zero(), s);
        if (tag == POS_DIV || tag == NEG_DIV) {
            std::string kstr = divisor.to_string();
            std::string_view idx[1] = {kstr};
            Sort* i1[1] = {th.int_sort()};
            FunctionSymbol* div_f = th.get_function_with_result(smtlib::DIVISIBLE, idx, th.bool_sort(), i1);
            Term* d = th.term(div_f, expr.to_term(th, th.int_sort()));
            return tag == POS_DIV ? d : th.mk_not(d);
        }
        Term* lhs = expr.to_term(th, s);
        if (tag == GT) return th.term(th.get_function(smtlib::GT, s2), lhs, zero);
        if (tag == GE) return th.term(th.get_function(smtlib::GEQ, s2), lhs, zero);
        return th.mk_eq(lhs, zero);
    }
};

bool parse_linear_literal(Term* raw,
                          const EvalFn& eval_fn,
                          const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& elim_set,
                          bool is_int,
                          LinearConstraint& out) {
    bool neg = false;
    Term* t = strip_ann(raw);
    while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        neg = !neg;
        t = strip_ann(t->as_app()->param(0));
    }
    if (!t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();

    if (nm == smtlib::DIVISIBLE && ps.size() == 1 && is_int) {
        if (app->function()->indices().empty()) return false;
        BigInt d(std::string(app->function()->indices()[0]));
        if (d.is_zero()) {
            // (divisible 0 expr) <=> (= expr 0)
            if (!affine_from_term_checked(ps[0], elim_set, out.expr)) return false;
            if (!neg) {
                out.tag = LinearConstraint::EQ;
                return true;
            }
            Rational v = out.expr.eval(eval_fn);
            if (v.is_negative()) out.expr.negate();
            out.tag = LinearConstraint::GT;
            out.normalize_int_ineq();
            return true;
        }
        if (!affine_from_term_checked(ps[0], elim_set, out.expr)) return false;
        out.divisor = d.abs();
        out.tag = neg ? LinearConstraint::NEG_DIV : LinearConstraint::POS_DIV;
        return true;
    }

    if (ps.size() != 2 || !ps[0]->sort()->is_numeric_sort() || !ps[1]->sort()->is_numeric_sort()) {
        return false;
    }
    if (is_int && (!ps[0]->sort()->is_int_sort() || !ps[1]->sort()->is_int_sort())) return false;

    LinExpr a, b;
    if (!affine_from_term_checked(ps[0], elim_set, a) ||
        !affine_from_term_checked(ps[1], elim_set, b)) {
        return false;
    }

    // diff = a - b
    LinExpr diff = a;
    diff.add_scaled(b, Rational::mone());

    if (nm == smtlib::EQUALS) {
        if (!neg) {
            out.tag = LinearConstraint::EQ;
            out.expr = std::move(diff);
        } else {
            // Model-split disequality: if M(a - b) > 0 emit a - b > 0, else b - a > 0.
            Rational v = diff.eval(eval_fn);
            if (v.is_negative()) diff.negate();
            out.tag = LinearConstraint::GT;
            out.expr = std::move(diff);
            if (is_int) out.normalize_int_ineq();
        }
        return true;
    }
    // Canonicalize to `expr >= 0` or `expr > 0`.
    bool strict = false;
    if (nm == smtlib::GEQ) {
        if (!neg) { out.expr = std::move(diff); strict = false; }
        else      { diff.negate(); out.expr = std::move(diff); strict = true; }
    } else if (nm == smtlib::GT) {
        if (!neg) { out.expr = std::move(diff); strict = true; }
        else      { diff.negate(); out.expr = std::move(diff); strict = false; }
    } else if (nm == smtlib::LEQ) {
        if (!neg) { diff.negate(); out.expr = std::move(diff); strict = false; }
        else      { out.expr = std::move(diff); strict = true; }
    } else if (nm == smtlib::LT) {
        if (!neg) { diff.negate(); out.expr = std::move(diff); strict = true; }
        else      { out.expr = std::move(diff); strict = false; }
    } else {
        return false;
    }
    out.tag = strict ? LinearConstraint::GT : LinearConstraint::GE;
    if (is_int) out.normalize_int_ineq();
    return true;
}

BigInt rat_mod_pos(const BigInt& x, const BigInt& m) {
    BigInt r = BigInt::smt_mod(x, m);
    if (r.is_negative()) r += m;
    return r;
}

} // namespace

namespace detail {

// Check if `v` appears anywhere outside pure linear arithmetic literals (e.g. inside select/UF/DT/nonlinear).
bool var_is_linear_in_cube(Term* v,
                           const std::vector<Term*>& lits,
                           const EvalFn& eval_fn,
                           bool is_int) {
    TermSet single{v};
    for (Term* lit : lits) {
        if (!contains_term(lit, v)) continue;
        LinearConstraint lc;
        if (!parse_linear_literal(lit, eval_fn, single, is_int, lc)) return false;
    }
    return true;
}

} // namespace detail

// ---------------------- project_lra_cube ----------------------

bool project_lra_cube(Theory& th,
                      const EvalFn& eval_fn,
                      const std::vector<Term*>& literals,
                      const std::vector<Term*>& elim_vars,
                      std::vector<Term*>& out_literals) {
    out_literals.clear();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> elim_set(elim_vars.begin(), elim_vars.end());
    std::vector<LinearConstraint> cns;
    for (Term* lit : literals) {
        if (!contains_any(lit, elim_set)) {
            out_literals.push_back(lit);
            continue;
        }
        LinearConstraint lc;
        if (!parse_linear_literal(lit, eval_fn, elim_set, false, lc)) return false;
        cns.push_back(std::move(lc));
    }

    for (Term* y : elim_vars) {
        if (!y->sort()->is_real_sort() && !y->sort()->is_int_sort()) continue;
        // 1. Gaussian elimination if any equality involves y
        size_t eq_idx = cns.size();
        for (size_t i = 0; i < cns.size(); ++i) {
            if (cns[i].tag == LinearConstraint::EQ && !cns[i].expr.coeff_of(y).is_zero()) {
                eq_idx = i;
                break;
            }
        }
        if (eq_idx < cns.size()) {
            Rational cy = cns[eq_idx].expr.coeff_of(y);
            LinExpr rhs = cns[eq_idx].expr;
            rhs.coeffs.erase(y);
            rhs.scale(Rational::mone().div(cy)); // y = rhs
            std::vector<LinearConstraint> next;
            for (size_t i = 0; i < cns.size(); ++i) {
                if (i == eq_idx) continue;
                cns[i].expr.substitute(y, rhs);
                if (!cns[i].expr.is_const()) next.push_back(std::move(cns[i]));
            }
            cns.swap(next);
            continue;
        }

        // Partition into lower bounds (cy > 0: y >= L), upper bounds (cy < 0: y <= U), and independent
        std::vector<size_t> pos_idx, neg_idx;
        std::vector<LinearConstraint> next;
        for (size_t i = 0; i < cns.size(); ++i) {
            Rational cy = cns[i].expr.coeff_of(y);
            if (cy.is_zero()) continue;
            if (cy.signum() > 0) pos_idx.push_back(i);
            else neg_idx.push_back(i);
        }
        if (pos_idx.empty() && neg_idx.empty()) continue;

        for (size_t i = 0; i < cns.size(); ++i) {
            if (cns[i].expr.coeff_of(y).is_zero()) next.push_back(cns[i]);
        }

        const size_t np = pos_idx.size();
        const size_t nn = neg_idx.size();
        // 2. Cheap Fourier-Motzkin
        if (np == 0 || nn == 0 || std::min(np, nn) == 1 || (np == 2 && nn == 2)) {
            for (size_t ip : pos_idx) {
                Rational cp = cns[ip].expr.coeff_of(y);
                for (size_t in : neg_idx) {
                    Rational cn = cns[in].expr.coeff_of(y).abs();
                    LinExpr comb;
                    comb.add_scaled(cns[ip].expr, Rational::one().div(cp));
                    comb.add_scaled(cns[in].expr, Rational::one().div(cn));
                    comb.coeffs.erase(y);
                    if (comb.is_const()) continue;
                    LinearConstraint nc;
                    nc.tag = static_cast<LinearConstraint::Tag>(cns[ip].tag & cns[in].tag);
                    nc.expr = std::move(comb);
                    next.push_back(std::move(nc));
                }
            }
            cns.swap(next);
            continue;
        }

        // 3. Sound model-guided Virtual Term Substitution (Loos-Weispfenning / midpoint).
        auto bound_expr = [&](size_t idx, bool is_lb) -> LinExpr {
            Rational cy = cns[idx].expr.coeff_of(y);
            LinExpr e = cns[idx].expr;
            e.coeffs.erase(y);
            if (is_lb) e.scale(Rational::mone().div(cy));      // y >= -rest/cy
            else       e.scale(Rational::one().div(cy.abs())); // y <= rest/|cy|
            return e;
        };

        Rational max_lb_val;
        bool has_strict_max_lb = false;
        LinExpr best_lb;
        for (size_t k = 0; k < np; ++k) {
            LinExpr le = bound_expr(pos_idx[k], true);
            Rational lv = le.eval(eval_fn);
            bool is_st = (cns[pos_idx[k]].tag == LinearConstraint::GT);
            if (k == 0 || lv > max_lb_val || (lv == max_lb_val && is_st && !has_strict_max_lb)) {
                max_lb_val = lv;
                has_strict_max_lb = is_st;
                best_lb = std::move(le);
            }
        }
        Rational min_ub_val;
        bool has_strict_min_ub = false;
        LinExpr best_ub;
        for (size_t k = 0; k < nn; ++k) {
            LinExpr ue = bound_expr(neg_idx[k], false);
            Rational uv = ue.eval(eval_fn);
            bool is_st = (cns[neg_idx[k]].tag == LinearConstraint::GT);
            if (k == 0 || uv < min_ub_val || (uv == min_ub_val && is_st && !has_strict_min_ub)) {
                min_ub_val = uv;
                has_strict_min_ub = is_st;
                best_ub = std::move(ue);
            }
        }

        LinExpr witness;
        if (!has_strict_max_lb) {
            witness = best_lb;
        } else if (!has_strict_min_ub) {
            witness = best_ub;
        } else {
            // Both tightest bounds are strict: M(best_lb) < M(y) < M(best_ub).
            witness.add_scaled(best_lb, Rational::value_of(1, 2));
            witness.add_scaled(best_ub, Rational::value_of(1, 2));
        }
        for (size_t i = 0; i < cns.size(); ++i) {
            if (cns[i].expr.coeff_of(y).is_zero()) continue;
            LinearConstraint nc = cns[i];
            nc.expr.substitute(y, witness);
            if (!nc.expr.is_const()) next.push_back(std::move(nc));
        }
        cns.swap(next);
    }

    for (const auto& c : cns) {
        if (!c.expr.is_const()) out_literals.push_back(c.to_term(th, false));
    }
    return true;
}

// ---------------------- project_lia_cube (Cooper) ----------------------

bool project_lia_cube(Theory& th,
                      const EvalFn& eval_fn,
                      const std::vector<Term*>& literals,
                      const std::vector<Term*>& elim_vars,
                      std::vector<Term*>& out_literals) {
    out_literals.clear();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> elim_set(elim_vars.begin(), elim_vars.end());
    std::vector<LinearConstraint> cns;
    for (Term* lit : literals) {
        if (!contains_any(lit, elim_set)) {
            out_literals.push_back(lit);
            continue;
        }
        LinearConstraint lc;
        if (!parse_linear_literal(lit, eval_fn, elim_set, true, lc)) return false;
        cns.push_back(std::move(lc));
    }

    for (Term* y : elim_vars) {
        if (!y->sort()->is_int_sort()) continue;
        // Ensure integer coefficients on every constraint touching y.
        for (auto& c : cns) {
            if (c.expr.coeff_of(y).is_zero()) continue;
            c.normalize_int_ineq();
        }
        // Step 1: check equality constraints touching y
        size_t eq_idx = cns.size();
        for (size_t i = 0; i < cns.size(); ++i) {
            if (cns[i].tag == LinearConstraint::EQ && !cns[i].expr.coeff_of(y).is_zero()) {
                eq_idx = i;
                break;
            }
        }
        if (eq_idx < cns.size()) {
            Rational cy = cns[eq_idx].expr.coeff_of(y);
            if (!cy.is_integral()) return false;
            BigInt a = cy.numerator();
            if (a.is_negative()) {
                cns[eq_idx].expr.negate();
                a = -a;
            }
            LinExpr rest = cns[eq_idx].expr;
            rest.coeffs.erase(y); // a * y = -rest
            rest.negate();
            std::vector<LinearConstraint> next;
            if (a > BigInt(1)) {
                LinearConstraint div_c;
                div_c.tag = LinearConstraint::POS_DIV;
                div_c.divisor = a;
                div_c.expr = rest;
                if (!div_c.expr.is_const()) next.push_back(std::move(div_c));
            }
            for (size_t i = 0; i < cns.size(); ++i) {
                if (i == eq_idx) continue;
                LinearConstraint nc = cns[i];
                Rational ci = nc.expr.coeff_of(y);
                if (!ci.is_zero()) {
                    // Scale nc by `a` so `a * ci * y` becomes `ci * (a * y) = ci * rest`.
                    Rational a_r = Rational::value_of(a);
                    nc.expr.coeffs.erase(y);
                    nc.expr.scale(a_r);
                    if (nc.tag == LinearConstraint::POS_DIV || nc.tag == LinearConstraint::NEG_DIV) {
                        nc.divisor = nc.divisor * a;
                    }
                    nc.expr.add_scaled(rest, ci);
                }
                if (!nc.expr.is_const()) next.push_back(std::move(nc));
            }
            cns.swap(next);
            continue;
        }

        // Step 2: Normalize |coeff(y)| to common LCM `L` across all constraints mentioning y.
        BigInt L(1);
        bool touches = false;
        for (const auto& c : cns) {
            Rational cy = c.expr.coeff_of(y);
            if (cy.is_zero()) continue;
            if (!cy.is_integral()) return false;
            touches = true;
            L = BigInt::lcm(L, cy.numerator().abs());
        }
        if (!touches) continue;

        BigInt y0 = eval_rat(eval_fn, y).numerator();
        BigInt yp0 = L * y0; // value of scaled variable y' = L * y

        std::vector<LinearConstraint> next;
        std::vector<LinExpr> lbs, ubs;
        std::vector<std::pair<BigInt, LinExpr>> pos_divs, neg_divs;
        BigInt delta(1);

        if (L > BigInt(1)) {
            // Divisibility constraint: L | y'
            pos_divs.push_back({L, LinExpr{}});
            delta = L;
        }

        for (const auto& c : cns) {
            Rational cy = c.expr.coeff_of(y);
            if (cy.is_zero()) {
                next.push_back(c);
                continue;
            }
            BigInt a = cy.numerator();
            BigInt mul = L / a.abs();
            LinExpr rest = c.expr;
            rest.coeffs.erase(y);
            rest.scale(Rational::value_of(mul));
            if (c.tag == LinearConstraint::GE) {
                if (a.signum() > 0) {
                    // y' + rest >= 0  <=>  y' >= -rest
                    rest.negate();
                    lbs.push_back(std::move(rest));
                } else {
                    // -y' + rest >= 0  <=>  y' <= rest
                    ubs.push_back(std::move(rest));
                }
            } else if (c.tag == LinearConstraint::POS_DIV || c.tag == LinearConstraint::NEG_DIV) {
                BigInt d_new = c.divisor * mul;
                delta = BigInt::lcm(delta, d_new);
                // a > 0: d_new | (y' + rest); a < 0: d_new | (-y' + rest) <=> d_new | (y' - rest)
                if (a.signum() < 0) rest.negate();
                if (c.tag == LinearConstraint::POS_DIV) pos_divs.push_back({d_new, std::move(rest)});
                else neg_divs.push_back({d_new, std::move(rest)});
            } else {
                return false;
            }
        }

        // Step 3: Cooper witness substitution preserving ALL inequalities and divisibilities mod delta.
        // When only lower bounds (ubs.empty()) OR only upper bounds (lbs.empty()) exist, Cooper's
        // +inf / -inf witness satisfies every bound automatically, leaving only mod-delta constraints!
        LinExpr witness;
        bool drop_bounds = lbs.empty() || ubs.empty();
        if (drop_bounds) {
            BigInt r = rat_mod_pos(yp0, delta);
            witness.k = Rational::value_of(r);
        } else {
            size_t best_i = 0;
            BigInt best_v = lbs[0].eval(eval_fn).numerator();
            for (size_t i = 1; i < lbs.size(); ++i) {
                BigInt v = lbs[i].eval(eval_fn).numerator();
                if (v > best_v) { best_v = v; best_i = i; }
            }
            BigInt r = rat_mod_pos(yp0 - best_v, delta);
            witness = lbs[best_i];
            witness.k = witness.k.add(Rational::value_of(r));
        }

        // Substitute y' := witness into all bounds (when two-sided) and divisibilities.
        if (!drop_bounds) {
            for (const auto& lb : lbs) {
                LinExpr diff = witness;
                diff.add_scaled(lb, Rational::mone());
                if (!diff.is_const()) next.push_back({LinearConstraint::GE, std::move(diff), BigInt(1)});
            }
            for (const auto& ub : ubs) {
                LinExpr diff = ub;
                diff.add_scaled(witness, Rational::mone());
                if (!diff.is_const()) next.push_back({LinearConstraint::GE, std::move(diff), BigInt(1)});
            }
        }
        for (const auto& [d, off] : pos_divs) {
            LinExpr sum = witness;
            sum.add_scaled(off, Rational::one());
            if (!sum.is_const()) next.push_back({LinearConstraint::POS_DIV, std::move(sum), d});
        }
        for (const auto& [d, off] : neg_divs) {
            LinExpr sum = witness;
            sum.add_scaled(off, Rational::one());
            if (!sum.is_const()) next.push_back({LinearConstraint::NEG_DIV, std::move(sum), d});
        }
        cns.swap(next);
    }

    for (const auto& c : cns) {
        if (!c.expr.is_const()) out_literals.push_back(c.to_term(th, true));
    }
    return true;
}

} // namespace helix::mbp
