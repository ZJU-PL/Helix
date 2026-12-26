#include "model/mbp/mbp.hpp"
#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/model.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <deque>
#include <unordered_map>
#include <unordered_set>

namespace helix::mbp {

namespace {

Term* strip_ann(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_bool_op(const Term* t, std::string_view op) noexcept {
    return t && t->is_application() && t->sort()->is_bool_sort() &&
           t->as_app()->function()->name() == op;
}

bool extract_rational(const Term* raw, Rational& out) {
    const Term* t = raw;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::MINUS && app->num_params() == 1) {
            Rational sub;
            if (extract_rational(app->param(0), sub)) {
                out = sub.negate();
                return true;
            }
        } else if (nm == smtlib::DIVIDE && app->num_params() == 2) {
            Rational a, b;
            if (extract_rational(app->param(0), a) && extract_rational(app->param(1), b) && !b.is_zero()) {
                out = a.div(b);
                return true;
            }
        }
    }
    return false;
}

bool eval_bool(Theory& th, const EvalFn& eval_fn, Term* f) {
    Term* v = eval_fn(f);
    return v == th.true_term();
}

Rational eval_rat(const EvalFn& eval_fn, Term* t) {
    Term* v = eval_fn(t);
    Rational r;
    if (extract_rational(v, r)) return r;
    return Rational::zero();
}

Term* mk_and_list(Theory& th, const std::vector<Term*>& lits) {
    if (lits.empty()) return th.true_term();
    if (lits.size() == 1) return lits[0];
    return th.mk_and(lits);
}

Term* mk_or_list(Theory& th, const std::vector<Term*>& lits) {
    if (lits.empty()) return th.false_term();
    if (lits.size() == 1) return lits[0];
    return th.mk_or(lits);
}

// Simultaneous substitution of nullary ground constant terms (`Term* -> Term*`).
Term* subst_ground_terms(Theory& th,
                         Term* root,
                         const std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& map) {
    if (map.empty() || !root) return root;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    auto rec = [&](auto&& self, Term* t) -> Term* {
        if (!t) return t;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (auto mt = map.find(t); mt != map.end()) { memo[t] = mt->second; return mt->second; }
        if (t->is_constant() || t->is_variable() || t->is_quantified() || t->is_match()) {
            memo[t] = t;
            return t;
        }
        if (t->is_annotated()) {
            Term* n = self(self, t->as_annot()->subterm());
            memo[t] = n;
            return n;
        }
        if (t->is_let()) {
            auto* lt = t->as_let();
            bool ch = false;
            std::vector<Term*> nvs;
            for (Term* v : lt->values()) {
                Term* nv = self(self, v);
                if (nv != v) ch = true;
                nvs.push_back(nv);
            }
            Term* ns = self(self, lt->subterm());
            if (ns != lt->subterm()) ch = true;
            Term* res = ch ? th.let(lt->variables(), nvs, ns) : t;
            memo[t] = res;
            return res;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() == 0) { memo[t] = t; return t; }
            bool ch = false;
            std::vector<Term*> nps;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = self(self, p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            Term* res = ch ? th.term(app->function(), nps) : t;
            memo[t] = res;
            return res;
        }
        memo[t] = t;
        return t;
    };
    return rec(rec, root);
}

bool contains_any(Term* root, const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& targets) {
    if (targets.empty() || !root) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (targets.count(t)) return true;
        if (!t || !vis.insert(t).second) continue;
        if (t->is_annotated()) stk.push_back(t->as_annot()->subterm());
        else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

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

// ---------------------- Multi-Theory Evaluation & Simplification ----------------------

namespace {

using TermMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;
using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;

bool is_bare_bool_sym(Theory& th, Term* t) {
    if (!t || !t->sort()->is_bool_sort()) return false;
    if (t == th.true_term() || t == th.false_term()) return false;
    if (t->is_variable()) return true;
    return t->is_application() && t->as_app()->num_params() == 0 &&
           t->as_app()->function()->is_uninterpreted();
}

Term* mk_bv_un(Theory& th, std::string_view op, Term* a) {
    Sort* s1[1] = {a->sort()};
    return th.term(th.get_function(op, s1), a);
}

Term* mk_bv_bin(Theory& th, std::string_view op, Term* a, Term* b) {
    Sort* s2[2] = {a->sort(), b->sort()};
    return th.term(th.get_function(op, s2), a, b);
}

Term* mk_bv_extract(Theory& th, Term* a, uint32_t hi, uint32_t lo) {
    uint32_t w = a->sort()->real_sort()->bitvec_width();
    if (lo == 0 && hi + 1 == w) return a;
    std::string s_hi = std::to_string(hi);
    std::string s_lo = std::to_string(lo);
    std::array<std::string_view, 2> idxs{s_hi, s_lo};
    std::array<Sort*, 1> s1{a->sort()};
    return th.term(th.get_function_with_result(smtlib::EXTRACT, idxs, nullptr, s1), a);
}

Term* mk_bv_concat(Theory& th, Term* hi, Term* lo) {
    Sort* s2[2] = {hi->sort(), lo->sort()};
    return th.term(th.get_function(smtlib::CONCAT, s2), hi, lo);
}

Term* mk_bv_rot(Theory& th, std::string_view op, uint32_t k, Term* a) {
    uint32_t w = a->sort()->real_sort()->bitvec_width();
    if (w == 0) return a;
    k %= w;
    if (k == 0) return a;
    std::string ks = std::to_string(k);
    std::array<std::string_view, 1> idxs{ks};
    std::array<Sort*, 1> s1{a->sort()};
    return th.term(th.get_function_with_result(op, idxs, nullptr, s1), a);
}

Term* mk_bv_repeat(Theory& th, uint32_t k, Term* a) {
    if (k <= 1) return a;
    std::string ks = std::to_string(k);
    std::array<std::string_view, 1> idxs{ks};
    std::array<Sort*, 1> s1{a->sort()};
    return th.term(th.get_function_with_result(smtlib::REPEAT, idxs, nullptr, s1), a);
}

bool is_concrete_value_term(Theory& th, const Term* raw) {
    const Term* t = raw;
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    if (!t) return false;
    if (t == th.true_term() || t == th.false_term()) return true;
    if (t->is_constant()) return true;
    Rational r;
    if (extract_rational(t, r)) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        if (fn->is_constructor()) {
            for (Term* p : app->parameters()) {
                if (!is_concrete_value_term(th, p)) return false;
            }
            return true;
        }
        std::string_view nm = fn->name();
        if (nm == smtlib::CONST_SYM && app->num_params() == 1 && app->sort()->real_sort()->is_array_sort()) {
            return is_concrete_value_term(th, app->param(0));
        }
        if (nm == smtlib::STORE && app->num_params() == 3) {
            return is_concrete_value_term(th, app->param(0)) &&
                   is_concrete_value_term(th, app->param(1)) &&
                   is_concrete_value_term(th, app->param(2));
        }
    }
    return false;
}

bool values_equal(Theory& th, Term* raw_a, Term* raw_b);

Term* lookup_array_model(Theory& th, Term* arr, Term* idx, bool& found_exact) {
    found_exact = false;
    Term* cur = strip_ann(arr);
    while (cur && cur->is_application()) {
        auto* app = cur->as_app();
        std::string_view nm = app->function()->name();
        if (nm == smtlib::STORE && app->num_params() == 3) {
            if (values_equal(th, app->param(1), idx)) {
                found_exact = true;
                return strip_ann(app->param(2));
            }
            cur = strip_ann(app->param(0));
        } else if (nm == smtlib::CONST_SYM && app->num_params() == 1) {
            found_exact = true;
            return strip_ann(app->param(0));
        } else {
            break;
        }
    }
    return nullptr;
}

void decompose_array_model(Term* arr,
                           std::vector<std::pair<Term*, Term*>>& entries,
                           Term*& base) {
    entries.clear();
    Term* cur = strip_ann(arr);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        auto* app = cur->as_app();
        entries.emplace_back(strip_ann(app->param(1)), strip_ann(app->param(2)));
        cur = strip_ann(app->param(0));
    }
    base = cur;
}

bool values_equal(Theory& th, Term* raw_a, Term* raw_b) {
    Term* a = strip_ann(raw_a);
    Term* b = strip_ann(raw_b);
    if (!a || !b) return a == b;
    if (a == b) return true;
    if (a->sort()->real_sort()->is_numeric_sort() && b->sort()->real_sort()->is_numeric_sort()) {
        Rational ra, rb;
        if (extract_rational(a, ra) && extract_rational(b, rb)) return ra == rb;
    }
    if (a->is_constant() && b->is_constant() &&
        a->as_const()->is_bitvec() && b->as_const()->is_bitvec()) {
        return a->sort()->real_sort()->bitvec_width() == b->sort()->real_sort()->bitvec_width() &&
               a->as_const()->as_bigint() == b->as_const()->as_bigint();
    }
    if (a->sort()->real_sort()->is_bool_sort() && b->sort()->real_sort()->is_bool_sort()) {
        if ((a == th.true_term() || a == th.false_term()) &&
            (b == th.true_term() || b == th.false_term())) {
            return a == b;
        }
    }
    if (a->is_application() && b->is_application() &&
        a->as_app()->function()->is_constructor() && b->as_app()->function()->is_constructor()) {
        auto* aa = a->as_app();
        auto* ba = b->as_app();
        if (aa->function()->name() != ba->function()->name() || aa->num_params() != ba->num_params()) {
            return false;
        }
        for (size_t i = 0; i < aa->num_params(); ++i) {
            if (!values_equal(th, aa->param(i), ba->param(i))) return false;
        }
        return true;
    }
    if (a->sort()->real_sort()->is_array_sort() && b->sort()->real_sort()->is_array_sort()) {
        std::vector<std::pair<Term*, Term*>> ea, eb;
        Term *ba = nullptr, *bb = nullptr;
        decompose_array_model(a, ea, ba);
        decompose_array_model(b, eb, bb);
        std::vector<Term*> keys;
        keys.reserve(ea.size() + eb.size());
        for (const auto& [k, _] : ea) keys.push_back(k);
        for (const auto& [k, _] : eb) keys.push_back(k);
        for (Term* k : keys) {
            bool fa = false, fb = false;
            Term* va = lookup_array_model(th, a, k, fa);
            Term* vb = lookup_array_model(th, b, k, fb);
            if (!fa || !fb) return false;
            if (!values_equal(th, va, vb)) return false;
        }
        Sort* idx_s = a->sort()->real_sort()->args()[0]->real_sort();
        if (idx_s->is_bool_sort()) {
            bool ft_a = false, ft_b = false, ff_a = false, ff_b = false;
            Term* vt_a = lookup_array_model(th, a, th.true_term(), ft_a);
            Term* vt_b = lookup_array_model(th, b, th.true_term(), ft_b);
            Term* vf_a = lookup_array_model(th, a, th.false_term(), ff_a);
            Term* vf_b = lookup_array_model(th, b, th.false_term(), ff_b);
            if (ft_a && ft_b && ff_a && ff_b) {
                return values_equal(th, vt_a, vt_b) && values_equal(th, vf_a, vf_b);
            }
        } else if (idx_s->is_bitvec_sort()) {
            uint32_t w = idx_s->bitvec_width();
            // By pigeonhole principle, if `keys` covers all 2^w distinct BV values,
            // every domain index was already verified equal above regardless of base defaults!
            if (w > 0 && w <= 20 && keys.size() >= (1ULL << w)) {
                std::unordered_set<uint64_t> covered;
                covered.reserve(keys.size());
                for (Term* k : keys) {
                    if (k && k->is_constant() && k->as_const()->is_bitvec()) {
                        BigInt bv = k->as_const()->as_bigint();
                        if (!bv.is_negative()) {
                            covered.insert(static_cast<uint64_t>(std::stoull(bv.to_string())));
                        }
                    }
                }
                if (covered.size() == (1ULL << w)) return true;
            }
        } else if (idx_s->is_datatype_sort()) {
            const auto& ctors = idx_s->symbol()->dt_constructors();
            bool all_nullary = !ctors.empty();
            for (const auto& c : ctors) {
                if (!c.selectors.empty()) { all_nullary = false; break; }
            }
            if (all_nullary && keys.size() >= ctors.size()) {
                std::unordered_set<std::string_view> covered;
                for (Term* k : keys) {
                    if (k && k->is_application() && k->as_app()->function()->is_constructor()) {
                        covered.insert(k->as_app()->function()->name());
                    }
                }
                if (covered.size() == ctors.size()) return true;
            }
        }
        if (ba == bb) return true;
        if (ba && bb && ba->is_application() && bb->is_application() &&
            ba->as_app()->function()->name() == smtlib::CONST_SYM &&
            bb->as_app()->function()->name() == smtlib::CONST_SYM &&
            ba->as_app()->num_params() == 1 && bb->as_app()->num_params() == 1) {
            return values_equal(th, ba->as_app()->param(0), bb->as_app()->param(0));
        }
        return false;
    }
    return false;
}

// Hybrid structural + callback model evaluator supporting fresh intermediate variables.
class MbpEval {
public:
    MbpEval(Theory& th, const EvalFn& base_eval, const TermMap* initial_fresh = nullptr)
        : th_(th), base_eval_(base_eval) {
        if (initial_fresh) {
            for (const auto& [k, v] : *initial_fresh) {
                set_fresh(k, v);
            }
        }
    }

    void set_fresh(Term* var, Term* val) {
        fresh_vals_[var] = val;
        fresh_set_.insert(var);
    }

    const TermMap& fresh_vals() const noexcept { return fresh_vals_; }
    bool has_fresh() const noexcept { return !fresh_set_.empty(); }

    EvalFn as_fn() const {
        return [this](Term* t) -> Term* { return eval(t); };
    }

    bool eval_bool(Term* f) const { return eval(f) == th_.true_term(); }

    Term* eval(Term* raw) const {
        Term* t = strip_ann(raw);
        if (!t) return th_.false_term();
        if (auto it = fresh_vals_.find(t); it != fresh_vals_.end()) return it->second;
        if (t == th_.true_term() || t == th_.false_term() || t->is_constant()) return t;
        if (t->is_variable()) {
            Term* v = base_eval_(t);
            return v ? strip_ann(v) : t;
        }
        if (t->is_let()) return eval(formula_unlet(t));
        if (!t->is_application()) return base_eval_(t);

        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        auto ps = app->parameters();

        if (ps.empty()) {
            if (fn->is_constructor()) return t;
            Term* v = base_eval_(t);
            return v ? strip_ann(v) : t;
        }

        // Boolean connectives
        if (nm == smtlib::NOT && ps.size() == 1) {
            return eval_bool(ps[0]) ? th_.false_term() : th_.true_term();
        }
        if (nm == smtlib::AND) {
            for (Term* p : ps) {
                if (!eval_bool(p)) return th_.false_term();
            }
            return th_.true_term();
        }
        if (nm == smtlib::OR) {
            for (Term* p : ps) {
                if (eval_bool(p)) return th_.true_term();
            }
            return th_.false_term();
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            for (size_t i = 0; i + 1 < ps.size(); ++i) {
                if (!eval_bool(ps[i])) return th_.true_term();
            }
            return eval_bool(ps.back()) ? th_.true_term() : th_.false_term();
        }
        if (nm == smtlib::XOR) {
            bool acc = false;
            for (Term* p : ps) {
                if (eval_bool(p)) acc = !acc;
            }
            return acc ? th_.true_term() : th_.false_term();
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            return eval_bool(ps[0]) ? eval(ps[1]) : eval(ps[2]);
        }

        // Equality & Distinct
        if (nm == smtlib::EQUALS && ps.size() >= 2) {
            std::vector<Term*> vs;
            vs.reserve(ps.size());
            bool all_concrete = true;
            for (Term* p : ps) {
                Term* v = eval(p);
                vs.push_back(v);
                if (!is_concrete_value_term(th_, v)) all_concrete = false;
            }
            if (all_concrete) {
                for (size_t i = 1; i < vs.size(); ++i) {
                    if (!values_equal(th_, vs[0], vs[i])) return th_.false_term();
                }
                return th_.true_term();
            }
            bool all_ptr_eq = true;
            for (size_t i = 1; i < vs.size(); ++i) {
                if (vs[0] != vs[i]) { all_ptr_eq = false; break; }
            }
            if (all_ptr_eq) return th_.true_term();
            if (!contains_any(t, fresh_set_)) {
                Term* fb = base_eval_(t);
                if (fb == th_.true_term() || fb == th_.false_term()) return fb;
            }
            return th_.false_term();
        }
        if (nm == smtlib::DISTINCT && ps.size() >= 2) {
            std::vector<Term*> vs;
            vs.reserve(ps.size());
            bool all_concrete = true;
            for (Term* p : ps) {
                Term* v = eval(p);
                vs.push_back(v);
                if (!is_concrete_value_term(th_, v)) all_concrete = false;
            }
            if (all_concrete) {
                for (size_t i = 0; i < vs.size(); ++i) {
                    for (size_t j = i + 1; j < vs.size(); ++j) {
                        if (values_equal(th_, vs[i], vs[j])) return th_.false_term();
                    }
                }
                return th_.true_term();
            }
            if (!contains_any(t, fresh_set_)) {
                Term* fb = base_eval_(t);
                if (fb == th_.true_term() || fb == th_.false_term()) return fb;
            }
            for (size_t i = 0; i < vs.size(); ++i) {
                for (size_t j = i + 1; j < vs.size(); ++j) {
                    if (vs[i] == vs[j]) return th_.false_term();
                }
            }
            return th_.true_term();
        }

        // Numeric arithmetic & comparisons
        if (t->sort()->real_sort()->is_numeric_sort()) {
            if (nm == smtlib::PLUS) {
                Rational acc = Rational::zero();
                bool ok = true;
                for (Term* p : ps) {
                    Rational r;
                    if (!extract_rational(eval(p), r)) { ok = false; break; }
                    acc = acc.add(r);
                }
                if (ok) return th_.constant(acc, t->sort());
            } else if (nm == smtlib::MINUS) {
                Rational r0;
                if (extract_rational(eval(ps[0]), r0)) {
                    if (ps.size() == 1) return th_.constant(r0.negate(), t->sort());
                    bool ok = true;
                    for (size_t i = 1; i < ps.size(); ++i) {
                        Rational ri;
                        if (!extract_rational(eval(ps[i]), ri)) { ok = false; break; }
                        r0 = r0.sub(ri);
                    }
                    if (ok) return th_.constant(r0, t->sort());
                }
            } else if (nm == smtlib::MUL) {
                Rational acc = Rational::one();
                bool ok = true;
                for (Term* p : ps) {
                    Rational r;
                    if (!extract_rational(eval(p), r)) { ok = false; break; }
                    acc = acc.mul(r);
                }
                if (ok) return th_.constant(acc, t->sort());
            } else if (nm == smtlib::DIVIDE && ps.size() == 2) {
                Rational a, b;
                if (extract_rational(eval(ps[0]), a) && extract_rational(eval(ps[1]), b) && !b.is_zero()) {
                    return th_.constant(a.div(b), t->sort());
                }
            } else if (nm == smtlib::DIV && ps.size() == 2) {
                Rational a, b;
                if (extract_rational(eval(ps[0]), a) && extract_rational(eval(ps[1]), b) &&
                    a.is_integral() && b.is_integral() && !b.is_zero()) {
                    return th_.numeral(BigInt::smt_div(a.numerator(), b.numerator()), t->sort());
                }
            } else if (nm == smtlib::MOD && ps.size() == 2) {
                Rational a, b;
                if (extract_rational(eval(ps[0]), a) && extract_rational(eval(ps[1]), b) &&
                    a.is_integral() && b.is_integral() && !b.is_zero()) {
                    return th_.numeral(BigInt::smt_mod(a.numerator(), b.numerator()), t->sort());
                }
            } else if (nm == smtlib::ABS && ps.size() == 1) {
                Rational a;
                if (extract_rational(eval(ps[0]), a)) return th_.constant(a.abs(), t->sort());
            } else if (nm == smtlib::TO_REAL && ps.size() == 1) {
                Rational a;
                if (extract_rational(eval(ps[0]), a)) return th_.constant(a, th_.real_sort());
            } else if (nm == smtlib::TO_INT && ps.size() == 1) {
                Rational a;
                if (extract_rational(eval(ps[0]), a)) {
                    BigInt q = a.is_integral() ? a.numerator() : BigInt::smt_div(a.numerator(), a.denominator());
                    return th_.numeral(q, th_.int_sort());
                }
            }
        }
        if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
            ps.size() >= 2 && ps[0]->sort()->real_sort()->is_numeric_sort()) {
            std::vector<Rational> rs;
            rs.reserve(ps.size());
            bool ok = true;
            for (Term* p : ps) {
                Rational r;
                if (!extract_rational(eval(p), r)) { ok = false; break; }
                rs.push_back(std::move(r));
            }
            if (ok) {
                for (size_t i = 0; i + 1 < rs.size(); ++i) {
                    bool step = false;
                    if (nm == smtlib::LEQ) step = (rs[i] <= rs[i + 1]);
                    else if (nm == smtlib::LT) step = (rs[i] < rs[i + 1]);
                    else if (nm == smtlib::GEQ) step = (rs[i] >= rs[i + 1]);
                    else step = (rs[i] > rs[i + 1]);
                    if (!step) return th_.false_term();
                }
                return th_.true_term();
            }
        }
        if (nm == smtlib::DIVISIBLE && ps.size() == 1 && !fn->indices().empty()) {
            BigInt d(std::string(fn->indices()[0]));
            Rational a;
            if (extract_rational(eval(ps[0]), a) && a.is_integral()) {
                if (d.is_zero()) return a.is_zero() ? th_.true_term() : th_.false_term();
                return BigInt::smt_mod(a.numerator(), d.abs()).is_zero() ? th_.true_term() : th_.false_term();
            }
        }

        // Arrays
        if (nm == smtlib::SELECT && ps.size() == 2) {
            Term* av = eval(ps[0]);
            Term* iv = eval(ps[1]);
            bool found = false;
            Term* val = lookup_array_model(th_, av, iv, found);
            if (found && val) return val;
            if (!contains_any(t, fresh_set_)) {
                Term* fb = base_eval_(t);
                if (fb) return strip_ann(fb);
            }
            Term* sub = subst_ground_terms(th_, t, fresh_vals_);
            Term* fb = base_eval_(sub);
            return fb ? strip_ann(fb) : t;
        }
        if (nm == smtlib::STORE && ps.size() == 3) {
            return th_.term(fn, eval(ps[0]), eval(ps[1]), eval(ps[2]));
        }
        if (nm == smtlib::CONST_SYM && ps.size() == 1 && t->sort()->real_sort()->is_array_sort()) {
            return th_.term(fn, eval(ps[0]));
        }

        // Datatypes
        if (fn->is_constructor()) {
            std::vector<Term*> evs;
            evs.reserve(ps.size());
            for (Term* p : ps) evs.push_back(eval(p));
            return th_.term(fn, evs);
        }
        if (fn->is_selector() && ps.size() == 1) {
            Term* dv = eval(ps[0]);
            if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
                Sort* ds = dv->sort()->real_sort();
                if (ds->is_datatype_sort()) {
                    for (const auto& c : ds->symbol()->dt_constructors()) {
                        if (c.name == dv->as_app()->function()->name()) {
                            for (size_t si = 0; si < c.selectors.size() && si < dv->as_app()->num_params(); ++si) {
                                if (c.selectors[si] == nm) return dv->as_app()->param(si);
                            }
                        }
                    }
                }
            }
            if (!contains_any(t, fresh_set_)) {
                Term* fb = base_eval_(t);
                if (fb) return strip_ann(fb);
            }
        }
        if (fn->is_tester() && ps.size() == 1 && fn->indices().size() == 1) {
            Term* dv = eval(ps[0]);
            if (dv && dv->is_application() && dv->as_app()->function()->is_constructor()) {
                return (dv->as_app()->function()->name() == fn->indices()[0]) ? th_.true_term() : th_.false_term();
            }
            if (!contains_any(t, fresh_set_)) {
                Term* fb = base_eval_(t);
                if (fb) return strip_ann(fb);
            }
        }

        // BitVectors (via ModelBuilder::eval_bv_app)
        if (Term* bv_res = ModelBuilder::eval_bv_app(th_, app, [this](Term* p) { return eval(p); })) {
            return strip_ann(bv_res);
        }

        // Fallback (uninterpreted functions, etc.)
        if (!contains_any(t, fresh_set_)) {
            Term* fb = base_eval_(t);
            if (fb) return strip_ann(fb);
        }
        Term* sub = subst_ground_terms(th_, t, fresh_vals_);
        Term* fb = base_eval_(sub);
        return fb ? strip_ann(fb) : sub;
    }

private:
    Theory& th_;
    EvalFn base_eval_;
    TermMap fresh_vals_;
    TermSet fresh_set_;
};

// Lightweight bottom-up simplification for MBP cubes (selectors, testers, const arrays,
// identity select-of-store, trivial equalities, BV identities & constant folding).
Term* simplify_mbp_term(Theory& th, Term* root) {
    if (!root) return root;
    Term* cur = strip_ann(root);
    for (int pass = 0; pass < 4; ++pass) {
        Term* next = transform_term(th, cur, [&](Term* t) -> Term* {
            if (!t || !t->is_application()) return t;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            auto ps = app->parameters();

            if (nm == smtlib::NOT && ps.size() == 1) {
                if (ps[0] == th.true_term()) return th.false_term();
                if (ps[0] == th.false_term()) return th.true_term();
                if (is_bool_op(ps[0], smtlib::NOT) && ps[0]->as_app()->num_params() == 1) {
                    return ps[0]->as_app()->param(0);
                }
                return t;
            }
            if (nm == smtlib::EQUALS && ps.size() == 2) {
                if (ps[0] == ps[1]) return th.true_term();
                if (ps[0]->sort()->is_bool_sort()) {
                    if (ps[0] == th.true_term()) return ps[1];
                    if (ps[1] == th.true_term()) return ps[0];
                    if (ps[0] == th.false_term()) return th.mk_not(ps[1]);
                    if (ps[1] == th.false_term()) return th.mk_not(ps[0]);
                }
                Rational r0, r1;
                if (extract_rational(ps[0], r0) && extract_rational(ps[1], r1)) {
                    return (r0 == r1) ? th.true_term() : th.false_term();
                }
                if (ps[0]->is_constant() && ps[1]->is_constant() &&
                    ps[0]->as_const()->is_bitvec() && ps[1]->as_const()->is_bitvec()) {
                    return (ps[0]->as_const()->as_bigint() == ps[1]->as_const()->as_bigint())
                               ? th.true_term() : th.false_term();
                }
                if (ps[0]->is_application() && ps[1]->is_application() &&
                    ps[0]->as_app()->function()->is_constructor() &&
                    ps[1]->as_app()->function()->is_constructor() &&
                    ps[0]->as_app()->function()->name() != ps[1]->as_app()->function()->name()) {
                    return th.false_term();
                }
                return t;
            }
            if (nm == smtlib::ITE && ps.size() == 3) {
                if (ps[0] == th.true_term()) return ps[1];
                if (ps[0] == th.false_term()) return ps[2];
                if (ps[1] == ps[2]) return ps[1];
                return t;
            }
            // Datatype reductions
            if (fn->is_selector() && ps.size() == 1 && ps[0]->is_application() &&
                ps[0]->as_app()->function()->is_constructor()) {
                Sort* ds = ps[0]->sort()->real_sort();
                if (ds->is_datatype_sort()) {
                    for (const auto& c : ds->symbol()->dt_constructors()) {
                        if (c.name == ps[0]->as_app()->function()->name()) {
                            for (size_t si = 0; si < c.selectors.size() && si < ps[0]->as_app()->num_params(); ++si) {
                                if (c.selectors[si] == nm) return ps[0]->as_app()->param(si);
                            }
                        }
                    }
                }
            }
            if (fn->is_tester() && ps.size() == 1 && ps[0]->is_application() &&
                ps[0]->as_app()->function()->is_constructor() && fn->indices().size() == 1) {
                return (fn->indices()[0] == ps[0]->as_app()->function()->name())
                           ? th.true_term() : th.false_term();
            }
            // Array reductions
            if (nm == smtlib::SELECT && ps.size() == 2 && ps[0]->is_application()) {
                auto* aa = ps[0]->as_app();
                std::string_view anm = aa->function()->name();
                if (anm == smtlib::CONST_SYM && aa->num_params() == 1) return aa->param(0);
                if (anm == smtlib::STORE && aa->num_params() == 3) {
                    if (aa->param(1) == ps[1]) return aa->param(2);
                    if (is_concrete_value_term(th, aa->param(1)) && is_concrete_value_term(th, ps[1])) {
                        if (values_equal(th, aa->param(1), ps[1])) return aa->param(2);
                        return th.term(th.get_select_fun(aa->param(0)->sort()), aa->param(0), ps[1]);
                    }
                }
            }
            // BV algebraic identities & constant folding
            if (t->sort()->real_sort()->is_bitvec_sort() ||
                (!ps.empty() && ps[0]->sort()->real_sort()->is_bitvec_sort())) {
                bool all_const = true;
                for (Term* p : ps) {
                    if (!p->is_constant() || !p->as_const()->is_bitvec()) { all_const = false; break; }
                }
                if (all_const) {
                    if (Term* folded = ModelBuilder::eval_bv_app(th, app, [](Term* p) { return p; })) {
                        return folded;
                    }
                }
                if (nm == smtlib::BVNOT && ps.size() == 1 && ps[0]->is_application()) {
                    auto* sub = ps[0]->as_app();
                    std::string_view snm = sub->function()->name();
                    if (snm == smtlib::BVNOT && sub->num_params() == 1) {
                        return sub->param(0);
                    }
                    if (snm == smtlib::CONCAT && sub->num_params() == 2) {
                        return mk_bv_concat(th, mk_bv_un(th, smtlib::BVNOT, sub->param(0)),
                                            mk_bv_un(th, smtlib::BVNOT, sub->param(1)));
                    }
                }
                if (nm == smtlib::BVNEG && ps.size() == 1 && ps[0]->is_application() &&
                    ps[0]->as_app()->function()->name() == smtlib::BVNEG && ps[0]->as_app()->num_params() == 1) {
                    return ps[0]->as_app()->param(0);
                }
                if (nm == smtlib::BVADD && ps.size() == 2) {
                    if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec() && ps[0]->as_const()->as_bigint().is_zero()) return ps[1];
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec() && ps[1]->as_const()->as_bigint().is_zero()) return ps[0];
                }
                if (nm == smtlib::BVSUB && ps.size() == 2) {
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec() && ps[1]->as_const()->as_bigint().is_zero()) return ps[0];
                    if (ps[0] == ps[1]) return th.bitvec_const(BigInt(0), t->sort()->real_sort()->bitvec_width());
                }
                if (nm == smtlib::BVMUL && ps.size() == 2) {
                    uint32_t w = t->sort()->real_sort()->bitvec_width();
                    if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec()) {
                        const BigInt& c = ps[0]->as_const()->as_bigint();
                        if (c.is_zero()) return th.bitvec_const(BigInt(0), w);
                        if (c.is_one()) return ps[1];
                    }
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
                        const BigInt& c = ps[1]->as_const()->as_bigint();
                        if (c.is_zero()) return th.bitvec_const(BigInt(0), w);
                        if (c.is_one()) return ps[0];
                    }
                }
                if ((nm == smtlib::BVAND || nm == smtlib::BVOR || nm == smtlib::BVXOR) && ps.size() == 2) {
                    uint32_t w = t->sort()->real_sort()->bitvec_width();
                    BigInt all1 = BigInt::pow2(w) - BigInt(1);
                    if (ps[0] == ps[1]) {
                        return (nm == smtlib::BVXOR) ? th.bitvec_const(BigInt(0), w) : ps[0];
                    }
                    for (int ci = 0; ci < 2; ++ci) {
                        Term* ct = ps[ci];
                        Term* ot = ps[1 - ci];
                        if (!ct->is_constant() || !ct->as_const()->is_bitvec()) continue;
                        const BigInt& c = ct->as_const()->as_bigint();
                        if (nm == smtlib::BVAND) {
                            if (c.is_zero()) return th.bitvec_const(BigInt(0), w);
                            if (c == all1) return ot;
                        } else if (nm == smtlib::BVOR) {
                            if (c.is_zero()) return ot;
                            if (c == all1) return th.bitvec_const(all1, w);
                        } else {
                            if (c.is_zero()) return ot;
                            if (c == all1) return mk_bv_un(th, smtlib::BVNOT, ot);
                        }
                        if (ot->is_application() && ot->as_app()->function()->name() == smtlib::CONCAT &&
                            ot->as_app()->num_params() == 2) {
                            Term* a_hi = ot->as_app()->param(0);
                            Term* b_lo = ot->as_app()->param(1);
                            uint32_t w_hi = a_hi->sort()->real_sort()->bitvec_width();
                            uint32_t w_lo = b_lo->sort()->real_sort()->bitvec_width();
                            BigInt c_hi = (c >> w_lo) & (BigInt::pow2(w_hi) - BigInt(1));
                            BigInt c_lo = c & (BigInt::pow2(w_lo) - BigInt(1));
                            return mk_bv_concat(
                                th,
                                mk_bv_bin(th, nm, th.bitvec_const(c_hi, w_hi), a_hi),
                                mk_bv_bin(th, nm, th.bitvec_const(c_lo, w_lo), b_lo));
                        }
                    }
                }
                if ((nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR) && ps.size() == 2) {
                    if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
                        uint32_t w = t->sort()->real_sort()->bitvec_width();
                        const BigInt& sh = ps[1]->as_const()->as_bigint();
                        if (sh.is_zero()) return ps[0];
                        if (sh >= BigInt(w) && (nm == smtlib::BVSHL || nm == smtlib::BVLSHR)) {
                            return th.bitvec_const(BigInt(0), w);
                        }
                    }
                }
                if (ps.size() == 2 && t->sort()->is_bool_sort() && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
                    uint32_t w = ps[0]->sort()->real_sort()->bitvec_width();
                    BigInt all1 = BigInt::pow2(w) - BigInt(1);
                    BigInt min_s = BigInt::pow2(w - 1);
                    BigInt max_s = min_s - BigInt(1);
                    if (ps[0] == ps[1]) {
                        if (nm == smtlib::BVULE || nm == smtlib::BVUGE ||
                            nm == smtlib::BVSLE || nm == smtlib::BVSGE) return th.true_term();
                        if (nm == smtlib::BVULT || nm == smtlib::BVUGT ||
                            nm == smtlib::BVSLT || nm == smtlib::BVSGT) return th.false_term();
                    }
                    bool c0 = ps[0]->is_constant() && ps[0]->as_const()->is_bitvec();
                    bool c1 = ps[1]->is_constant() && ps[1]->as_const()->is_bitvec();
                    if (c0) {
                        const BigInt& v0 = ps[0]->as_const()->as_bigint();
                        if (nm == smtlib::BVULE && v0.is_zero()) return th.true_term();
                        if (nm == smtlib::BVUGE && v0 == all1) return th.true_term();
                        if (nm == smtlib::BVULT && v0 == all1) return th.false_term();
                        if (nm == smtlib::BVUGT && v0.is_zero()) return th.false_term();
                        if (nm == smtlib::BVSLE && v0 == min_s) return th.true_term();
                        if (nm == smtlib::BVSGE && v0 == max_s) return th.true_term();
                        if (nm == smtlib::BVSLT && v0 == max_s) return th.false_term();
                        if (nm == smtlib::BVSGT && v0 == min_s) return th.false_term();
                    }
                    if (c1) {
                        const BigInt& v1 = ps[1]->as_const()->as_bigint();
                        if (nm == smtlib::BVULE && v1 == all1) return th.true_term();
                        if (nm == smtlib::BVUGE && v1.is_zero()) return th.true_term();
                        if (nm == smtlib::BVULT && v1.is_zero()) return th.false_term();
                        if (nm == smtlib::BVUGT && v1 == all1) return th.false_term();
                        if (nm == smtlib::BVSLE && v1 == max_s) return th.true_term();
                        if (nm == smtlib::BVSGE && v1 == min_s) return th.true_term();
                        if (nm == smtlib::BVSLT && v1 == min_s) return th.false_term();
                        if (nm == smtlib::BVSGT && v1 == max_s) return th.false_term();
                    }
                }
                if (nm == smtlib::EXTRACT && ps.size() == 1 && fn->indices().size() == 2) {
                    uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
                    uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[1])));
                    uint32_t ws = ps[0]->sort()->real_sort()->bitvec_width();
                    if (lo == 0 && hi + 1 == ws) return ps[0];
                    if (ps[0]->is_application()) {
                        auto* sub = ps[0]->as_app();
                        std::string_view snm = sub->function()->name();
                        if (snm == smtlib::EXTRACT && sub->num_params() == 1 && sub->function()->indices().size() == 2) {
                            uint32_t lo2 = static_cast<uint32_t>(std::stoul(std::string(sub->function()->indices()[1])));
                            return mk_bv_extract(th, sub->param(0), lo2 + hi, lo2 + lo);
                        }
                        if (snm == smtlib::CONCAT && sub->num_params() == 2) {
                            Term* a_hi = sub->param(0);
                            Term* b_lo = sub->param(1);
                            uint32_t wb = b_lo->sort()->real_sort()->bitvec_width();
                            if (hi < wb) return mk_bv_extract(th, b_lo, hi, lo);
                            if (lo >= wb) return mk_bv_extract(th, a_hi, hi - wb, lo - wb);
                            return mk_bv_concat(th, mk_bv_extract(th, a_hi, hi - wb, 0),
                                                mk_bv_extract(th, b_lo, wb - 1, lo));
                        }
                    }
                }
            }
            return t;
        });
        if (next == cur) break;
        cur = next;
    }
    return cur;
}

void dedup_and_clean_lits(Theory& th, std::vector<Term*>& lits) {
    TermSet seen;
    std::vector<Term*> out;
    out.reserve(lits.size());
    for (Term* raw : lits) {
        Term* t = simplify_mbp_term(th, raw);
        if (!t || t == th.true_term()) continue;
        if (is_bool_op(t, smtlib::AND)) {
            std::vector<Term*> stk{t};
            while (!stk.empty()) {
                Term* c = strip_ann(stk.back());
                stk.pop_back();
                if (!c || c == th.true_term()) continue;
                if (is_bool_op(c, smtlib::AND)) {
                    auto ps = c->as_app()->parameters();
                    for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);
                } else if (seen.insert(c).second) {
                    out.push_back(c);
                }
            }
        } else if (seen.insert(t).second) {
            out.push_back(t);
        }
    }
    lits.swap(out);
}

void collect_cube_rec_impl(Theory& th,
                           const EvalFn& eval_fn,
                           Term* raw,
                           bool polarity,
                           TermSet& seen,
                           std::vector<Term*>& out) {
    Term* t = strip_ann(raw);
    if (!t) return;
    if (t->is_let()) t = strip_ann(formula_unlet(t));
    while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        polarity = !polarity;
        t = strip_ann(t->as_app()->param(0));
        if (t && t->is_let()) t = strip_ann(formula_unlet(t));
    }
    if (t == th.true_term() || t == th.false_term()) return;
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::AND && polarity) {
            for (Term* p : ps) collect_cube_rec_impl(th, eval_fn, p, true, seen, out);
            return;
        }
        if (nm == smtlib::OR && !polarity) {
            for (Term* p : ps) collect_cube_rec_impl(th, eval_fn, p, false, seen, out);
            return;
        }
        if (nm == smtlib::OR && polarity) {
            for (Term* p : ps) {
                if (eval_bool(th, eval_fn, p)) {
                    collect_cube_rec_impl(th, eval_fn, p, true, seen, out);
                    return;
                }
            }
            return;
        }
        if (nm == smtlib::AND && !polarity) {
            for (Term* p : ps) {
                if (!eval_bool(th, eval_fn, p)) {
                    collect_cube_rec_impl(th, eval_fn, p, false, seen, out);
                    return;
                }
            }
            return;
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            if (polarity) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!eval_bool(th, eval_fn, ps[i])) {
                        collect_cube_rec_impl(th, eval_fn, ps[i], false, seen, out);
                        return;
                    }
                }
                collect_cube_rec_impl(th, eval_fn, ps.back(), true, seen, out);
            } else {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    collect_cube_rec_impl(th, eval_fn, ps[i], true, seen, out);
                }
                collect_cube_rec_impl(th, eval_fn, ps.back(), false, seen, out);
            }
            return;
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            bool cval = eval_bool(th, eval_fn, ps[0]);
            collect_cube_rec_impl(th, eval_fn, ps[0], cval, seen, out);
            collect_cube_rec_impl(th, eval_fn, cval ? ps[1] : ps[2], polarity, seen, out);
            return;
        }
        // Decompose Bool equality / xor when at least one side is compound or true/false.
        if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
            Term* p0 = strip_ann(ps[0]);
            Term* p1 = strip_ann(ps[1]);
            if (!is_bare_bool_sym(th, p0) || !is_bare_bool_sym(th, p1)) {
                bool v0 = eval_bool(th, eval_fn, p0);
                bool v1 = eval_bool(th, eval_fn, p1);
                collect_cube_rec_impl(th, eval_fn, p0, v0, seen, out);
                collect_cube_rec_impl(th, eval_fn, p1, v1, seen, out);
                return;
            }
        }
        if (nm == smtlib::XOR && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
            for (Term* p : ps) {
                bool vp = eval_bool(th, eval_fn, p);
                collect_cube_rec_impl(th, eval_fn, p, vp, seen, out);
            }
            return;
        }
        // Decompose chainable equality (= a b c ...) and pairwise (distinct a b ...)
        if (nm == smtlib::EQUALS && ps.size() > 2) {
            if (polarity) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    collect_cube_rec_impl(th, eval_fn, th.mk_eq(ps[i], ps[i + 1]), true, seen, out);
                }
            } else {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    Term* eqi = th.mk_eq(ps[i], ps[i + 1]);
                    if (!eval_bool(th, eval_fn, eqi)) {
                        collect_cube_rec_impl(th, eval_fn, eqi, false, seen, out);
                        return;
                    }
                }
            }
            return;
        }
        if (nm == smtlib::DISTINCT && ps.size() >= 2) {
            if (polarity) {
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        collect_cube_rec_impl(th, eval_fn, th.mk_eq(ps[i], ps[j]), false, seen, out);
                    }
                }
            } else {
                for (size_t i = 0; i < ps.size(); ++i) {
                    for (size_t j = i + 1; j < ps.size(); ++j) {
                        Term* eq = th.mk_eq(ps[i], ps[j]);
                        if (eval_bool(th, eval_fn, eq)) {
                            collect_cube_rec_impl(th, eval_fn, eq, true, seen, out);
                            return;
                        }
                    }
                }
            }
            return;
        }
    }
    Term* lit = polarity ? t : th.mk_not(t);
    if (seen.insert(lit).second) out.push_back(lit);
}

// Split non-Boolean ITE terms and multi-arity distinct/equals touching `elim_set`.
void normalize_cube_for_elim(Theory& th,
                             const MbpEval& meval,
                             std::vector<Term*>& lits,
                             const TermSet& elim_set) {
    EvalFn efn = meval.as_fn();
    bool changed = true;
    int guard = 0;
    while (changed && guard++ < 16) {
        changed = false;
        std::vector<Term*> next;
        TermSet extra_seen;
        std::vector<Term*> extra_conds;
        for (Term* raw : lits) {
            Term* lit = simplify_mbp_term(th, raw);
            if (!lit || lit == th.true_term()) continue;
            if (!contains_any(lit, elim_set)) {
                next.push_back(lit);
                continue;
            }
            // Strip negation for distinct / n-ary =
            bool neg = false;
            Term* atom = strip_ann(lit);
            while (is_bool_op(atom, smtlib::NOT) && atom->as_app()->num_params() == 1) {
                neg = !neg;
                atom = strip_ann(atom->as_app()->param(0));
            }
            if (atom->is_application()) {
                auto* app = atom->as_app();
                std::string_view nm = app->function()->name();
                auto ps = app->parameters();
                if ((nm == smtlib::DISTINCT && ps.size() >= 2) ||
                    (nm == smtlib::EQUALS && ps.size() > 2)) {
                    collect_cube_rec_impl(th, efn, atom, !neg, extra_seen, extra_conds);
                    changed = true;
                    continue;
                }
            }
            // Eliminate any ITE subterms inside this literal using model polarity.
            bool had_ite = false;
            Term* rewritten = transform_term(th, lit, [&](Term* sub) -> Term* {
                if (!sub || !sub->is_application()) return sub;
                auto* sapp = sub->as_app();
                if (sapp->function()->name() == smtlib::ITE && sapp->num_params() == 3) {
                    had_ite = true;
                    bool cv = meval.eval_bool(sapp->param(0));
                    collect_cube_rec_impl(th, efn, sapp->param(0), cv, extra_seen, extra_conds);
                    return cv ? sapp->param(1) : sapp->param(2);
                }
                return sub;
            });
            if (had_ite) changed = true;
            next.push_back(simplify_mbp_term(th, rewritten));
        }
        for (Term* ec : extra_conds) next.push_back(ec);
        dedup_and_clean_lits(th, next);
        lits.swap(next);
    }
}

// Parse a literal as (neg, lhs, rhs) if it is `(= lhs rhs)` or `(not (= lhs rhs))`.
bool parse_eq_lit(Term* lit, bool& is_neg, Term*& lhs, Term*& rhs) {
    is_neg = false;
    Term* t = strip_ann(lit);
    while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        is_neg = !is_neg;
        t = strip_ann(t->as_app()->param(0));
    }
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
        t->as_app()->num_params() == 2) {
        lhs = strip_ann(t->as_app()->param(0));
        rhs = strip_ann(t->as_app()->param(1));
        return true;
    }
    return false;
}

// Count occurrences of `target` inside `root` (stops at 2).
uint32_t count_occurrences(Term* root, Term* target) {
    if (!root || !target) return 0;
    uint32_t cnt = 0;
    std::vector<Term*> stk{root};
    while (!stk.empty() && cnt < 2) {
        Term* t = strip_ann(stk.back());
        stk.pop_back();
        if (!t) continue;
        if (t == target) {
            ++cnt;
            continue;
        }
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
    return cnt;
}

bool contains_term(Term* root, Term* target) {
    return count_occurrences(root, target) > 0;
}

// Eliminate variables in `elim_set` that have an exact defining equality `(= v rhs)`
// (or unit-coefficient linear equality over Int/Real) where `v` does not occur in `rhs`.
void apply_exact_eq_substitutions(Theory& th,
                                  std::vector<Term*>& lits,
                                  TermSet& elim_set) {
    bool progress = true;
    while (progress && !elim_set.empty()) {
        progress = false;
        for (size_t i = 0; i < lits.size(); ++i) {
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lits[i], neg, lhs, rhs) || neg) continue;

            Term* solved_var = nullptr;
            Term* solved_rhs = nullptr;
            if (elim_set.count(lhs) && !contains_term(rhs, lhs)) {
                solved_var = lhs;
                solved_rhs = rhs;
            } else if (elim_set.count(rhs) && !contains_term(lhs, rhs)) {
                solved_var = rhs;
                solved_rhs = lhs;
            } else if (lhs->sort()->real_sort()->is_numeric_sort() &&
                       rhs->sort()->real_sort()->is_numeric_sort()) {
                // Check unit-coefficient linear equality `(+/- 1) * v + rest = 0` for any numeric elim var v.
                SMTAffineTerm diff = SMTAffineTerm::from_term(lhs);
                diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                for (const auto& se : diff.summands()) {
                    Term* cand = se.key;
                    if (!elim_set.count(cand)) continue;
                    bool is_int = cand->sort()->real_sort()->is_int_sort();
                    if (is_int && !(se.value == Rational::one() || se.value == Rational::mone())) {
                        continue;
                    }
                    if (!is_int && se.value.is_zero()) continue;
                    // Verify cand does not also occur nested inside another summand key
                    bool nested = false;
                    for (const auto& se2 : diff.summands()) {
                        if (se2.key != cand && contains_term(se2.key, cand)) {
                            nested = true;
                            break;
                        }
                    }
                    if (nested) continue;
                    SMTAffineTerm rest = diff;
                    rest.add(se.value.negate(), cand);
                    rest.mul(Rational::mone().div(se.value));
                    solved_var = cand;
                    solved_rhs = rest.to_term(th, cand->sort());
                    break;
                }
            }

            if (solved_var && solved_rhs) {
                TermMap sub{{solved_var, solved_rhs}};
                std::vector<Term*> next;
                next.reserve(lits.size());
                for (size_t j = 0; j < lits.size(); ++j) {
                    if (j == i) continue;
                    next.push_back(simplify_mbp_term(th, subst_ground_terms(th, lits[j], sub)));
                }
                dedup_and_clean_lits(th, next);
                lits.swap(next);
                elim_set.erase(solved_var);
                progress = true;
                break;
            }
        }
    }
}

// Forward declaration of the unified staged elimination pipeline.
void eliminate_all_vars(Theory& th,
                        MbpEval& meval,
                        std::vector<Term*>& lits,
                        std::vector<Term*> elim_vars);

// ---------------------- Datatype MBP Helpers ----------------------

bool find_dt_ctor_index(SortSymbol* dsym, std::string_view ctor_name, size_t& out_ci) {
    const auto& ctors = dsym->dt_constructors();
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        if (ctors[ci].name == ctor_name) {
            out_ci = ci;
            return true;
        }
    }
    return false;
}

// Decompose constructor equalities & disequalities touching `elim_set`.
bool decompose_dt_eqs(Theory& th,
                      const MbpEval& meval,
                      std::vector<Term*>& lits,
                      const TermSet& elim_set) {
    bool changed_any = false;
    bool progress = true;
    int guard = 0;
    while (progress && guard++ < 32) {
        progress = false;
        std::vector<Term*> next;
        next.reserve(lits.size());
        for (Term* raw : lits) {
            Term* lit = simplify_mbp_term(th, raw);
            if (!lit || lit == th.true_term()) continue;
            if (!contains_any(lit, elim_set)) {
                next.push_back(lit);
                continue;
            }
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lit, neg, lhs, rhs) || !lhs->sort()->real_sort()->is_datatype_sort()) {
                next.push_back(lit);
                continue;
            }
            bool l_ctor = lhs->is_application() && lhs->as_app()->function()->is_constructor();
            bool r_ctor = rhs->is_application() && rhs->as_app()->function()->is_constructor();

            if (l_ctor && r_ctor) {
                auto* la = lhs->as_app();
                auto* ra = rhs->as_app();
                if (la->function()->name() != ra->function()->name()) {
                    if (neg) {
                        // Distinct constructors: disequality is a tautology.
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                    // Impossible in a valid model.
                    return false;
                }
                if (!neg) {
                    // Constructor injectivity: C(a_1..a_k) = C(b_1..b_k) <=> /\ a_j = b_j
                    for (size_t j = 0; j < la->num_params() && j < ra->num_params(); ++j) {
                        next.push_back(simplify_mbp_term(th, th.mk_eq(la->param(j), ra->param(j))));
                    }
                    progress = true;
                    changed_any = true;
                    continue;
                }
                // Model-guided disequality split: pick j with M(a_j) != M(b_j) (preferring elim-free).
                size_t best_j = la->num_params();
                for (size_t j = 0; j < la->num_params() && j < ra->num_params(); ++j) {
                    if (!values_equal(th, meval.eval(la->param(j)), meval.eval(ra->param(j)))) {
                        best_j = j;
                        if (!contains_any(la->param(j), elim_set) && !contains_any(ra->param(j), elim_set)) {
                            break;
                        }
                    }
                }
                if (best_j >= la->num_params()) return false;
                next.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(la->param(best_j), ra->param(best_j)))));
                progress = true;
                changed_any = true;
                continue;
            }

            if (l_ctor != r_ctor) {
                Term* ct = l_ctor ? lhs : rhs;
                Term* ot = l_ctor ? rhs : lhs;
                auto* ca = ct->as_app();
                Sort* ds = ct->sort()->real_sort();
                SortSymbol* dsym = ds->symbol();
                size_t ci = 0;
                if (!find_dt_ctor_index(dsym, ca->function()->name(), ci)) {
                    next.push_back(lit);
                    continue;
                }
                if (!neg) {
                    // C(a_1..a_k) = ot <=> ((_ is C) ot) /\ /\ a_j = (sel_j ot)
                    // (Skip if ot is itself an elim var so exact equality substitution can eliminate ot directly.)
                    if (elim_set.count(ot) && !contains_term(ct, ot)) {
                        next.push_back(lit);
                        continue;
                    }
                    FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ca->function()->name(), ds);
                    next.push_back(simplify_mbp_term(th, th.term(tester, ot)));
                    for (size_t si = 0; si < ca->num_params(); ++si) {
                        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                        next.push_back(simplify_mbp_term(th, th.mk_eq(ca->param(si), th.term(sel, ot))));
                    }
                    progress = true;
                    changed_any = true;
                    continue;
                }
                // Negated: C(a_1..a_k) != ot
                Term* ot_val = meval.eval(ot);
                if (ot_val && ot_val->is_application() && ot_val->as_app()->function()->is_constructor()) {
                    if (ot_val->as_app()->function()->name() != ca->function()->name()) {
                        // Different constructor in model: not((_ is C) ot) implies C(...) != ot!
                        FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ca->function()->name(), ds);
                        next.push_back(simplify_mbp_term(th, th.mk_not(th.term(tester, ot))));
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                    // Same constructor in model: pick field j where M(a_j) != M(sel_j(ot)).
                    // Sound unconditionally: a_j != sel_j(ot) => C(a_1..a_k) != ot.
                    size_t best_j = ca->num_params();
                    for (size_t si = 0; si < ca->num_params() && si < ot_val->as_app()->num_params(); ++si) {
                        if (!values_equal(th, meval.eval(ca->param(si)), ot_val->as_app()->param(si))) {
                            best_j = si;
                            if (!contains_any(ca->param(si), elim_set)) break;
                        }
                    }
                    if (best_j < ca->num_params()) {
                        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, best_j, ds->args());
                        next.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(ca->param(best_j), th.term(sel, ot)))));
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                }
            }
            if (!l_ctor && !r_ctor && neg) {
                // Shallow constructor-mismatch split for `(not (= v other))` when M(v) and M(other)
                // have different top constructors, avoiding unnecessary subfield expansion.
                Term* lv = meval.eval(lhs);
                Term* rv = meval.eval(rhs);
                if (lv && rv && lv->is_application() && rv->is_application() &&
                    lv->as_app()->function()->is_constructor() &&
                    rv->as_app()->function()->is_constructor() &&
                    lv->as_app()->function()->name() != rv->as_app()->function()->name()) {
                    Sort* ds = lhs->sort()->real_sort();
                    SortSymbol* dsym = ds->symbol();
                    bool l_elim = elim_set.count(lhs) && !contains_term(rhs, lhs);
                    bool r_elim = elim_set.count(rhs) && !contains_term(lhs, rhs);
                    if (l_elim || r_elim) {
                        Term* ev = l_elim ? lhs : rhs;
                        Term* ov = l_elim ? rhs : lhs;
                        std::string_view ev_ctor = (l_elim ? lv : rv)->as_app()->function()->name();
                        FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ev_ctor, ds);
                        next.push_back(simplify_mbp_term(th, th.term(tester, ev)));
                        next.push_back(simplify_mbp_term(th, th.mk_not(th.term(tester, ov))));
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                }
            }
            next.push_back(lit);
        }
        dedup_and_clean_lits(th, next);
        lits.swap(next);
    }
    (void)changed_any;
    return true;
}

bool dt_enum_cardinality(Sort* ds, size_t& out_card) {
    if (!ds || !ds->is_datatype_sort()) return false;
    const auto& ctors = ds->symbol()->dt_constructors();
    if (ctors.empty()) return false;
    for (const auto& c : ctors) {
        if (!c.selectors.empty()) return false;
    }
    out_card = ctors.size();
    return true;
}

bool is_infinite_sort(Sort* raw_s, std::unordered_set<SortSymbol*>& vis) {
    if (!raw_s) return false;
    Sort* s = raw_s->real_sort();
    if (s->is_int_sort() || s->is_real_sort()) return true;
    if (s->is_array_sort()) {
        Sort* ks = s->args()[0]->real_sort();
        Sort* vs = s->args()[1]->real_sort();
        if (is_infinite_sort(vs, vis)) return true;
        if (is_infinite_sort(ks, vis)) {
            if (vs->is_bool_sort() || vs->is_bitvec_sort()) return true;
            size_t vcard = 0;
            if (dt_enum_cardinality(vs, vcard) && vcard >= 2) return true;
        }
        return false;
    }
    if (s->is_datatype_sort()) {
        SortSymbol* sym = s->symbol();
        if (!vis.insert(sym).second) return true; // Recursive datatype (every valid SMT DT is inhabited)
        for (const auto& c : sym->dt_constructors()) {
            for (Sort* fs : c.selector_sorts) {
                if (is_infinite_sort(fs, vis)) return true;
            }
        }
        vis.erase(sym);
    }
    return false;
}

bool dt_ctor_is_infinite(Theory& th, Sort* ds, size_t ci) {
    SortSymbol* dsym = ds->symbol();
    const auto& ctors = dsym->dt_constructors();
    if (ci >= ctors.size()) return false;
    for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
        std::unordered_set<SortSymbol*> vis;
        if (is_infinite_sort(sel->return_sort(), vis)) return true;
    }
    return false;
}

// Bounded ground constructor term enumerator for Datatype index witness search.
std::vector<Term*> enumerate_dt_ground_values(Theory& th, Sort* raw_ds, size_t budget) {
    Sort* ds = raw_ds->real_sort();
    std::vector<Term*> results;
    if (!ds->is_datatype_sort() || budget == 0) return results;
    TermSet seen;
    auto push_res = [&](Term* t) {
        if (t && results.size() < budget && seen.insert(t).second) results.push_back(t);
    };

    SortSymbol* dsym = ds->symbol();
    const auto& ctors = dsym->dt_constructors();
    auto sample_for_sort = [&](Sort* fs_raw, const std::vector<Term*>& self_vals) -> std::vector<Term*> {
        Sort* fs = fs_raw->real_sort();
        if (fs->equals_sort(ds)) return self_vals;
        if (fs->is_bool_sort()) return {th.false_term(), th.true_term()};
        if (fs->is_int_sort() || fs->is_real_sort()) {
            return {th.constant(Rational::value_of(0), fs),
                    th.constant(Rational::value_of(1), fs),
                    th.constant(Rational::value_of(-1), fs),
                    th.constant(Rational::value_of(2), fs)};
        }
        if (fs->is_bitvec_sort()) {
            uint32_t w = fs->bitvec_width();
            std::vector<Term*> v{th.bitvec_const(BigInt(0), w), th.bitvec_const(BigInt(1), w)};
            if (w >= 2) v.push_back(th.bitvec_const(BigInt(2), w));
            return v;
        }
        if (fs->is_datatype_sort()) {
            return enumerate_dt_ground_values(th, fs, 4);
        }
        return {};
    };

    // Pass 0: nullary constructors
    for (size_t ci = 0; ci < ctors.size() && results.size() < budget; ++ci) {
        if (ctors[ci].selectors.empty()) {
            FunctionSymbol* cfn = th.instantiate_dt_constructor(dsym, ci, ds->args());
            push_res(th.term(cfn));
        }
    }
    // Passes 1..3: constructors of increasing nesting depth
    for (int depth = 0; depth < 3 && results.size() < budget; ++depth) {
        std::vector<Term*> prev_self = results;
        for (size_t ci = 0; ci < ctors.size() && results.size() < budget; ++ci) {
            if (ctors[ci].selectors.empty()) continue;
            FunctionSymbol* cfn = th.instantiate_dt_constructor(dsym, ci, ds->args());
            std::vector<std::vector<Term*>> field_cands;
            bool ok = true;
            for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                auto fc = sample_for_sort(sel->return_sort(), prev_self);
                if (fc.empty()) { ok = false; break; }
                field_cands.push_back(std::move(fc));
            }
            if (!ok) continue;
            std::vector<Term*> args(field_cands.size(), nullptr);
            std::function<void(size_t)> build = [&](size_t idx) {
                if (results.size() >= budget) return;
                if (idx == field_cands.size()) {
                    push_res(th.term(cfn, args));
                    return;
                }
                for (Term* c : field_cands[idx]) {
                    args[idx] = c;
                    build(idx + 1);
                    if (results.size() >= budget) return;
                }
            };
            build(0);
        }
    }
    return results;
}

// ---------------------- Array MBP Helpers ----------------------

// Extract base array and (index, value) write chain from `store(... store(base, i_1, v_1) ..., i_k, v_k)`.
// `writes` is ordered innermost-to-outermost.
Term* peel_store_chain(Term* t, std::vector<std::pair<Term*, Term*>>& writes) {
    writes.clear();
    Term* cur = strip_ann(t);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        auto* app = cur->as_app();
        writes.emplace_back(strip_ann(app->param(1)), strip_ann(app->param(2)));
        cur = strip_ann(app->param(0));
    }
    std::reverse(writes.begin(), writes.end());
    return cur;
}

// Bottom-up read-over-write normalization on all terms in `lits` touching `elim_set`:
// - `(select (const d) j)` -> `d`
// - `(select (store arr i v) j)`:
//     if M(i) == M(j): emit `(= i j)` and replace with `v`
//     else:            emit `(not (= i j))` and replace with `(select arr j)`
void normalize_array_row(Theory& th,
                         const MbpEval& meval,
                         std::vector<Term*>& lits,
                         const TermSet& elim_set,
                         bool normalize_all_stores = false) {
    bool changed = true;
    int guard = 0;
    while (changed && guard++ < 64) {
        changed = false;
        std::vector<Term*> extra;
        TermSet extra_seen;
        for (Term*& lit : lits) {
            if (!normalize_all_stores && !contains_any(lit, elim_set)) continue;
            Term* nl = transform_term(th, lit, [&](Term* t) -> Term* {
                if (!t || !t->is_application()) return t;
                auto* app = t->as_app();
                if (app->function()->name() != smtlib::SELECT || app->num_params() != 2) return t;
                Term* arr = strip_ann(app->param(0));
                Term* idx = strip_ann(app->param(1));
                if (!arr->is_application()) return t;
                auto* aa = arr->as_app();
                std::string_view anm = aa->function()->name();
                if (anm == smtlib::CONST_SYM && aa->num_params() == 1) {
                    changed = true;
                    return aa->param(0);
                }
                if (anm == smtlib::STORE && aa->num_params() == 3) {
                    if (!normalize_all_stores && !contains_any(t, elim_set)) return t;
                    Term* si = strip_ann(aa->param(1));
                    Term* sv = strip_ann(aa->param(2));
                    Term* inner = strip_ann(aa->param(0));
                    changed = true;
                    if (si == idx) return sv;
                    Term* siv = meval.eval(si);
                    Term* idxv = meval.eval(idx);
                    if (values_equal(th, siv, idxv)) {
                        Term* eq = simplify_mbp_term(th, th.mk_eq(si, idx));
                        if (eq != th.true_term() && extra_seen.insert(eq).second) extra.push_back(eq);
                        return sv;
                    } else {
                        Term* neq = simplify_mbp_term(th, th.mk_not(th.mk_eq(si, idx)));
                        if (neq != th.true_term() && extra_seen.insert(neq).second) extra.push_back(neq);
                        return th.term(th.get_select_fun(inner->sort()), inner, idx);
                    }
                }
                return t;
            });
            lit = simplify_mbp_term(th, nl);
        }
        for (Term* e : extra) lits.push_back(e);
        dedup_and_clean_lits(th, lits);
    }
}

// Check if `target` ONLY occurs as `param(0)` of `(select target idx)` (and nowhere inside `idx` or elsewhere).
bool occurs_only_as_select_base(Term* root, Term* target) {
    if (!root || !target) return true;
    std::vector<Term*> stk{root};
    TermSet vis;
    while (!stk.empty()) {
        Term* t = strip_ann(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == target) return false;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2 &&
                strip_ann(app->param(0)) == target) {
                stk.push_back(app->param(1));
                continue;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
    return true;
}

// Find a witness index term (or concrete index value) where M(select(lhs, k)) != M(select(rhs, k)).
// Sets `out_is_fresh_val = true` if the returned Term* is a concrete model constant that should
// be wrapped in a fresh index variable rather than used as an existing symbolic cube term.
Term* find_array_diff_witness(Theory& th,
                              const MbpEval& meval,
                              Term* lhs,
                              Term* rhs,
                              const std::vector<Term*>& lits,
                              const TermSet& elim_set,
                              bool& out_is_fresh_val) {
    out_is_fresh_val = false;
    Sort* arr_s = lhs->sort()->real_sort();
    Sort* idx_s = arr_s->args()[0]->real_sort();
    FunctionSymbol* sel_f = th.get_select_fun(arr_s);

    auto differs_at = [&](Term* idx) -> bool {
        Term* vl = meval.eval(th.term(sel_f, lhs, idx));
        Term* vr = meval.eval(th.term(sel_f, rhs, idx));
        return !values_equal(th, vl, vr);
    };

    // 1. Try existing index terms appearing in the cube (preferring elim-free terms).
    std::vector<Term*> cand_clean, cand_other;
    TermSet seen_cand;
    {
        TermSet vis;
        std::vector<Term*> stk(lits.begin(), lits.end());
        while (!stk.empty()) {
            Term* t = strip_ann(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->sort()->real_sort()->equals_sort(idx_s) && !t->sort()->is_bool_sort()) {
                if (seen_cand.insert(t).second) {
                    if (!contains_any(t, elim_set)) cand_clean.push_back(t);
                    else cand_other.push_back(t);
                }
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
    }
    for (Term* c : cand_clean) {
        if (differs_at(c)) return c;
    }
    for (Term* c : cand_other) {
        if (differs_at(c)) return c;
    }

    // 2. Inspect concrete store keys in M(lhs) and M(rhs).
    Term* ml = meval.eval(lhs);
    Term* mr = meval.eval(rhs);
    std::vector<std::pair<Term*, Term*>> el, er;
    Term *bl = nullptr, *br = nullptr;
    decompose_array_model(ml, el, bl);
    decompose_array_model(mr, er, br);
    std::vector<Term*> model_keys;
    for (const auto& [k, _] : el) model_keys.push_back(k);
    for (const auto& [k, _] : er) model_keys.push_back(k);
    for (Term* k : model_keys) {
        if (differs_at(k)) {
            out_is_fresh_val = true;
            return k;
        }
    }

    // 3. Mint a fresh concrete index outside `model_keys` (when const defaults differ).
    auto key_used = [&](Term* k) {
        for (Term* mk : model_keys) {
            if (values_equal(th, mk, k)) return true;
        }
        return false;
    };
    if (idx_s->is_int_sort() || idx_s->is_real_sort()) {
        for (int64_t v = 0; v < 256; ++v) {
            Term* kc = th.constant(Rational::value_of(v), idx_s);
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
        Rational max_k = Rational::zero();
        for (Term* mk : model_keys) {
            Rational r;
            if (extract_rational(mk, r) && r > max_k) max_k = r;
        }
        Term* kc = th.constant(max_k.add(Rational::one()), idx_s);
        if (differs_at(kc)) {
            out_is_fresh_val = true;
            return kc;
        }
    } else if (idx_s->is_bitvec_sort()) {
        uint32_t w = idx_s->bitvec_width();
        uint64_t lim = (w >= 8) ? 256ULL : (1ULL << w);
        for (uint64_t v = 0; v < lim; ++v) {
            Term* kc = th.bitvec_const(BigInt(v), w);
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
    } else if (idx_s->is_bool_sort()) {
        for (Term* kc : {static_cast<Term*>(th.false_term()), static_cast<Term*>(th.true_term())}) {
            if (differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
    } else if (idx_s->is_datatype_sort()) {
        // Enumerate concrete constructor terms of `idx_s` to find a witness distinct from `model_keys`.
        for (Term* kc : enumerate_dt_ground_values(th, idx_s, 64)) {
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
        // For recursive/numeric DTs where all small terms were in `model_keys`, build a deeper/larger witness.
        SortSymbol* dsym = idx_s->symbol();
        const auto& ctors = dsym->dt_constructors();
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            if (ctors[ci].selectors.empty()) continue;
            FunctionSymbol* cfn = th.instantiate_dt_constructor(dsym, ci, idx_s->args());
            std::vector<Term*> args;
            bool built_larger = false;
            bool ok = true;
            for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, idx_s->args());
                Sort* fs = sel->return_sort()->real_sort();
                if ((fs->is_int_sort() || fs->is_real_sort()) && !built_larger) {
                    Rational max_f = Rational::zero();
                    for (Term* mk : model_keys) {
                        if (mk && mk->is_application() && mk->as_app()->function()->name() == ctors[ci].name &&
                            si < mk->as_app()->num_params()) {
                            Rational r;
                            if (extract_rational(mk->as_app()->param(si), r) && r > max_f) max_f = r;
                        }
                    }
                    args.push_back(th.constant(max_f.add(Rational::one()), fs));
                    built_larger = true;
                } else if (fs->equals_sort(idx_s) && !model_keys.empty()) {
                    // Wrap the largest existing DT key (by DAG size) to strictly exceed all model keys!
                    Term* deepest = model_keys[0];
                    size_t best_sz = dag_size(deepest);
                    for (Term* mk : model_keys) {
                        size_t sz = dag_size(mk);
                        if (sz > best_sz) { best_sz = sz; deepest = mk; }
                    }
                    args.push_back(deepest);
                    built_larger = true;
                } else if (fs->is_bool_sort()) {
                    args.push_back(th.false_term());
                } else if (fs->is_int_sort() || fs->is_real_sort()) {
                    args.push_back(th.constant(Rational::zero(), fs));
                } else if (fs->is_bitvec_sort()) {
                    args.push_back(th.bitvec_const(BigInt(0), fs->bitvec_width()));
                } else if (fs->is_datatype_sort()) {
                    auto sub_vals = enumerate_dt_ground_values(th, fs, 1);
                    if (sub_vals.empty()) { ok = false; break; }
                    args.push_back(sub_vals[0]);
                } else {
                    ok = false;
                    break;
                }
            }
            if (ok && built_larger) {
                Term* kc = th.term(cfn, args);
                if (!key_used(kc) && differs_at(kc)) {
                    out_is_fresh_val = true;
                    return kc;
                }
            }
        }
    }

    // 4. General fallback for uninterpreted-sort (or complex DT/Array) index sorts:
    //    when base const-array defaults differ, emit a fresh model witness distinct from all
    //    model keys so `project_array_cube` introduces a fresh symbolic index variable instead of failing.
    if (bl && br && bl->is_application() && br->is_application() &&
        bl->as_app()->function()->name() == smtlib::CONST_SYM &&
        br->as_app()->function()->name() == smtlib::CONST_SYM &&
        bl->as_app()->num_params() == 1 && br->as_app()->num_params() == 1 &&
        !values_equal(th, bl->as_app()->param(0), br->as_app()->param(0))) {
        static uint64_t s_arr_diff_uid = 0;
        for (int tries = 0; tries < 16; ++tries) {
            std::string nm = "@mbp_idx_w_" + std::to_string(++s_arr_diff_uid);
            Term* kc = th.term(th.get_or_create_model_value(nm, idx_s));
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
    }
    return nullptr;
}

// ---------------------- BitVec MBP Helpers ----------------------

BigInt bv_norm(const BigInt& x, uint32_t w) {
    BigInt m = BigInt::pow2(w);
    BigInt r = BigInt::smt_mod(x, m);
    if (r.is_negative()) r += m;
    return r;
}

BigInt bv_to_signed(const BigInt& u, uint32_t w) {
    BigInt half = BigInt::pow2(w - 1);
    if (u >= half) return u - BigInt::pow2(w);
    return u;
}

// Multiplicative inverse of an odd BigInt `a` modulo 2^w via quadratic Hensel lifting.
bool bv_odd_inverse(const BigInt& a_in, uint32_t w, BigInt& out_inv) {
    BigInt a = bv_norm(a_in, w);
    if (BigInt::smt_mod(a, BigInt(2)).is_zero()) return false;
    BigInt mod = BigInt::pow2(w);
    BigInt inv(1);
    for (uint32_t bits = 1; bits < w; bits *= 2) {
        // inv = inv * (2 - a * inv) mod 2^w
        inv = bv_norm(inv * (BigInt(2) - a * inv), w);
    }
    if (bv_norm(a * inv, w) != BigInt(1)) return false;
    out_inv = inv;
    return true;
}

// Collect linear BV sum over `bvadd` / `bvsub` / `bvneg` / `bvmul(const, _)` mod 2^w.
void collect_bv_affine(Term* raw,
                       const BigInt& sign_mult,
                       uint32_t w,
                       std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& coeffs,
                       BigInt& const_acc) {
    Term* t = strip_ann(raw);
    if (!t) return;
    if (t->is_constant() && t->as_const()->is_bitvec()) {
        const_acc = bv_norm(const_acc + sign_mult * t->as_const()->as_bigint(), w);
        return;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::BVADD && ps.size() >= 2) {
            for (Term* p : ps) collect_bv_affine(p, sign_mult, w, coeffs, const_acc);
            return;
        }
        if (nm == smtlib::BVSUB && ps.size() == 2) {
            collect_bv_affine(ps[0], sign_mult, w, coeffs, const_acc);
            collect_bv_affine(ps[1], bv_norm(-sign_mult, w), w, coeffs, const_acc);
            return;
        }
        if (nm == smtlib::BVNEG && ps.size() == 1) {
            collect_bv_affine(ps[0], bv_norm(-sign_mult, w), w, coeffs, const_acc);
            return;
        }
        if (nm == smtlib::BVMUL && ps.size() == 2) {
            if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec()) {
                collect_bv_affine(ps[1], bv_norm(sign_mult * ps[0]->as_const()->as_bigint(), w),
                                  w, coeffs, const_acc);
                return;
            }
            if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
                collect_bv_affine(ps[0], bv_norm(sign_mult * ps[1]->as_const()->as_bigint(), w),
                                  w, coeffs, const_acc);
                return;
            }
        }
    }
    auto it = coeffs.find(t);
    if (it == coeffs.end()) {
        BigInt c = bv_norm(sign_mult, w);
        if (!c.is_zero()) coeffs.emplace(t, std::move(c));
    } else {
        BigInt nc = bv_norm(it->second + sign_mult, w);
        if (nc.is_zero()) coeffs.erase(it);
        else it->second = std::move(nc);
    }
}

Term* build_bv_affine_term(Theory& th,
                           uint32_t w,
                           const std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq>& coeffs,
                           const BigInt& const_acc) {
    std::vector<Term*> vars;
    vars.reserve(coeffs.size());
    for (const auto& [v, _] : coeffs) vars.push_back(v);
    std::sort(vars.begin(), vars.end());

    BigInt mod = BigInt::pow2(w);
    BigInt neg_one = mod - BigInt(1);
    std::vector<Term*> parts;
    for (Term* v : vars) {
        const BigInt& c = coeffs.at(v);
        if (c.is_zero()) continue;
        if (c == BigInt(1)) {
            parts.push_back(v);
        } else if (c == neg_one) {
            parts.push_back(mk_bv_un(th, smtlib::BVNEG, v));
        } else {
            parts.push_back(mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(c, w), v));
        }
    }
    BigInt cn = bv_norm(const_acc, w);
    if (!cn.is_zero() || parts.empty()) {
        parts.push_back(th.bitvec_const(cn, w));
    }
    Term* acc = parts[0];
    for (size_t i = 1; i < parts.size(); ++i) {
        acc = mk_bv_bin(th, smtlib::BVADD, acc, parts[i]);
    }
    return simplify_mbp_term(th, acc);
}

// Factor a nonzero BV constant `c` mod 2^w as `2^k * odd` with `0 <= k < w` and `odd` odd.
bool bv_factor_pow2(const BigInt& c_in, uint32_t w, uint32_t& out_k, BigInt& out_odd) {
    BigInt c = bv_norm(c_in, w);
    if (c.is_zero()) return false;
    uint32_t k = 0;
    while (k < w && c.is_even()) {
        c = c >> 1;
        ++k;
    }
    out_k = k;
    out_odd = c;
    return true;
}

// Extract unit-coefficient affine BV offset `expr = v + offset` (mod 2^w) where `offset` is `v`-free.
bool extract_bv_unit_offset(Theory& th,
                            Term* expr,
                            Term* v,
                            uint32_t w,
                            Term*& out_offset,
                            bool& out_is_zero_offset) {
    expr = strip_ann(expr);
    if (expr == v) {
        out_offset = th.bitvec_const(BigInt(0), w);
        out_is_zero_offset = true;
        return true;
    }
    std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
    BigInt c_acc(0);
    collect_bv_affine(expr, BigInt(1), w, coeffs, c_acc);
    auto it = coeffs.find(v);
    if (it == coeffs.end() || it->second != BigInt(1)) return false;
    for (const auto& [k, _] : coeffs) {
        if (k != v && contains_term(k, v)) return false;
    }
    coeffs.erase(it);
    out_is_zero_offset = coeffs.empty() && c_acc.is_zero();
    out_offset = build_bv_affine_term(th, w, coeffs, c_acc);
    return true;
}

// Try to solve `cur = target` for a single-occurrence BV variable `v` via word-level inversion.
// May append exact side conditions to `side_conds` and smaller-width fresh BV vars to `fresh_bv_queue`.
bool invert_bv_eq_for_var(Theory& th,
                          MbpEval& meval,
                          Term* cur,
                          Term* target,
                          Term* v,
                          Term*& out_v_rhs,
                          std::vector<Term*>& side_conds,
                          std::deque<Term*>& fresh_bv_queue,
                          TermSet& bv_elim_set) {
    cur = strip_ann(cur);
    target = strip_ann(target);
    if (cur == v) {
        out_v_rhs = simplify_mbp_term(th, target);
        return true;
    }
    if (!cur->is_application()) return false;
    auto* app = cur->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view nm = fn->name();
    auto ps = app->parameters();

    if (nm == smtlib::BVNOT && ps.size() == 1) {
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_un(th, smtlib::BVNOT, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVNEG && ps.size() == 1) {
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_un(th, smtlib::BVNEG, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVADD && ps.size() >= 2) {
        size_t hit = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            if (contains_term(ps[i], v)) {
                if (hit != ps.size()) return false;
                hit = i;
            }
        }
        if (hit == ps.size()) return false;
        Term* nt = target;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i != hit) nt = mk_bv_bin(th, smtlib::BVSUB, nt, ps[i]);
        }
        return invert_bv_eq_for_var(th, meval, ps[hit], nt, v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVSUB && ps.size() == 2) {
        bool in0 = contains_term(ps[0], v);
        bool in1 = contains_term(ps[1], v);
        if (in0 && !in1) {
            return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_bin(th, smtlib::BVADD, target, ps[1]),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        if (!in0 && in1) {
            return invert_bv_eq_for_var(th, meval, ps[1], mk_bv_bin(th, smtlib::BVSUB, ps[0], target),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if (nm == smtlib::BVXOR && ps.size() >= 2) {
        size_t hit = ps.size();
        for (size_t i = 0; i < ps.size(); ++i) {
            if (contains_term(ps[i], v)) {
                if (hit != ps.size()) return false;
                hit = i;
            }
        }
        if (hit == ps.size()) return false;
        Term* nt = target;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (i != hit) nt = mk_bv_bin(th, smtlib::BVXOR, nt, ps[i]);
        }
        return invert_bv_eq_for_var(th, meval, ps[hit], nt, v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::BVMUL && ps.size() == 2) {
        uint32_t w = cur->sort()->real_sort()->bitvec_width();
        int cidx = -1;
        if (ps[0]->is_constant() && ps[0]->as_const()->is_bitvec() && !contains_term(ps[0], v)) {
            cidx = 0;
        } else if (ps[1]->is_constant() && ps[1]->as_const()->is_bitvec() && !contains_term(ps[1], v)) {
            cidx = 1;
        }
        if (cidx >= 0) {
            Term* sub = ps[1 - cidx];
            BigInt coeff = ps[cidx]->as_const()->as_bigint();
            uint32_t k = 0;
            BigInt odd;
            if (!bv_factor_pow2(coeff, w, k, odd)) return false;
            if (k == 0) {
                BigInt inv;
                if (bv_odd_inverse(odd, w, inv)) {
                    return invert_bv_eq_for_var(th, meval, sub,
                                                mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(inv, w), target),
                                                v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
                }
            } else if (k < w) {
                // Exact decomposition for even-coefficient multiplication:
                //   (2^k * odd) * sub = target (mod 2^w)
                //   <=> target[k-1:0] = 0 /\ exists f_hi:BV(k). sub = concat(f_hi, odd^{-1} * target[w-1:k])
                uint32_t w_lo = w - k;
                BigInt inv_lo;
                if (!bv_odd_inverse(odd, w_lo, inv_lo)) return false;
                Term* sub_val = meval.eval(sub);
                if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
                BigInt sval = sub_val->as_const()->as_bigint();
                side_conds.push_back(simplify_mbp_term(
                    th, th.mk_eq(mk_bv_extract(th, target, k - 1, 0), th.bitvec_const(BigInt(0), k))));
                BigInt hi_bits = bv_norm(sval >> w_lo, k);
                Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                meval.set_fresh(f_hi, th.bitvec_const(hi_bits, k));
                fresh_bv_queue.push_back(f_hi);
                bv_elim_set.insert(f_hi);
                Term* tgt_hi = mk_bv_extract(th, target, w - 1, k);
                Term* sub_lo = inv_lo.is_one()
                                   ? tgt_hi
                                   : mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(inv_lo, w_lo), tgt_hi);
                Term* recon = mk_bv_concat(th, f_hi, sub_lo);
                return invert_bv_eq_for_var(th, meval, sub, recon, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
        }
        return false;
    }
    if ((nm == smtlib::BVSHL || nm == smtlib::BVLSHR || nm == smtlib::BVASHR) && ps.size() == 2) {
        if (contains_term(ps[0], v) && ps[1]->is_constant() && ps[1]->as_const()->is_bitvec()) {
            uint32_t w = cur->sort()->real_sort()->bitvec_width();
            const BigInt& sh = ps[1]->as_const()->as_bigint();
            if (sh.is_zero()) {
                return invert_bv_eq_for_var(th, meval, ps[0], target, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            Term* sub_val = meval.eval(ps[0]);
            if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
            BigInt sval = sub_val->as_const()->as_bigint();
            if (sh >= BigInt(w)) {
                if (nm != smtlib::BVASHR) return false;
                if (w == 1) {
                    return invert_bv_eq_for_var(th, meval, ps[0], target, v, out_v_rhs,
                                                side_conds, fresh_bv_queue, bv_elim_set);
                }
                Term* sbit = mk_bv_extract(th, target, 0, 0);
                side_conds.push_back(simplify_mbp_term(th, th.mk_eq(target, mk_bv_repeat(th, w, sbit))));
                BigInt lo_bits = bv_norm(sval, w - 1);
                Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(w - 1));
                meval.set_fresh(f_lo, th.bitvec_const(lo_bits, w - 1));
                fresh_bv_queue.push_back(f_lo);
                bv_elim_set.insert(f_lo);
                return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_concat(th, sbit, f_lo),
                                            v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
            }
            uint32_t k = static_cast<uint32_t>(sh.to_u64());
            if (nm == smtlib::BVSHL) {
                side_conds.push_back(simplify_mbp_term(
                    th, th.mk_eq(mk_bv_extract(th, target, k - 1, 0), th.bitvec_const(BigInt(0), k))));
                BigInt hi_bits = bv_norm(sval >> (w - k), k);
                Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                meval.set_fresh(f_hi, th.bitvec_const(hi_bits, k));
                fresh_bv_queue.push_back(f_hi);
                bv_elim_set.insert(f_hi);
                Term* recon = mk_bv_concat(th, f_hi, mk_bv_extract(th, target, w - 1, k));
                return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            if (nm == smtlib::BVLSHR) {
                side_conds.push_back(simplify_mbp_term(
                    th, th.mk_eq(mk_bv_extract(th, target, w - 1, w - k), th.bitvec_const(BigInt(0), k))));
                BigInt lo_bits = bv_norm(sval, k);
                Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                meval.set_fresh(f_lo, th.bitvec_const(lo_bits, k));
                fresh_bv_queue.push_back(f_lo);
                bv_elim_set.insert(f_lo);
                Term* recon = mk_bv_concat(th, mk_bv_extract(th, target, w - 1 - k, 0), f_lo);
                return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            // BVASHR with 1 <= k < w: top k bits of target must match bit (w - 1 - k)
            Term* sign_bit = mk_bv_extract(th, target, w - 1 - k, w - 1 - k);
            side_conds.push_back(simplify_mbp_term(
                th, th.mk_eq(mk_bv_extract(th, target, w - 1, w - k), mk_bv_repeat(th, k, sign_bit))));
            BigInt lo_bits = bv_norm(sval, k);
            Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
            meval.set_fresh(f_lo, th.bitvec_const(lo_bits, k));
            fresh_bv_queue.push_back(f_lo);
            bv_elim_set.insert(f_lo);
            Term* recon = mk_bv_concat(th, mk_bv_extract(th, target, w - 1 - k, 0), f_lo);
            return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs,
                                        side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if ((nm == smtlib::BVAND || nm == smtlib::BVOR) && ps.size() >= 2) {
        size_t hit = ps.size();
        uint32_t w = cur->sort()->real_sort()->bitvec_width();
        bool is_and = (nm == smtlib::BVAND);
        BigInt all1 = BigInt::pow2(w) - BigInt(1);
        BigInt mask = is_and ? all1 : BigInt(0);
        bool all_other_const = true;
        for (size_t i = 0; i < ps.size(); ++i) {
            if (contains_term(ps[i], v)) {
                if (hit != ps.size()) return false;
                hit = i;
            } else if (ps[i]->is_constant() && ps[i]->as_const()->is_bitvec()) {
                BigInt cm = bv_norm(ps[i]->as_const()->as_bigint(), w);
                mask = is_and ? (mask & cm) : (mask | cm);
            } else {
                all_other_const = false;
                break;
            }
        }
        if (hit != ps.size() && all_other_const) {
            if ((is_and && mask == all1) || (!is_and && mask.is_zero())) {
                return invert_bv_eq_for_var(th, meval, ps[hit], target, v, out_v_rhs,
                                            side_conds, fresh_bv_queue, bv_elim_set);
            }
            if ((is_and && mask.is_zero()) || (!is_and && mask == all1)) {
                return false;
            }
            Term* sub_val = meval.eval(ps[hit]);
            if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
            BigInt sval = sub_val->as_const()->as_bigint();

            struct BitRun {
                uint32_t lo = 0;
                uint32_t hi = 0;
                bool forced = false;
            };
            std::vector<BitRun> runs;
            uint32_t forced_cnt = 0;
            for (uint32_t b = 0; b < w;) {
                bool bit_is_one = mask.test_bit(b);
                bool forced = is_and ? !bit_is_one : bit_is_one;
                uint32_t e = b;
                while (e + 1 < w) {
                    bool nb = mask.test_bit(e + 1);
                    if ((is_and ? !nb : nb) != forced) break;
                    ++e;
                }
                runs.push_back(BitRun{b, e, forced});
                if (forced) ++forced_cnt;
                b = e + 1;
            }
            if (forced_cnt > 16) return false;

            Term* recon = nullptr;
            for (size_t ri = runs.size(); ri-- > 0;) {
                const BitRun& run = runs[ri];
                uint32_t rw = run.hi - run.lo + 1;
                Term* piece = nullptr;
                if (run.forced) {
                    BigInt exp_val = is_and ? BigInt(0) : (BigInt::pow2(rw) - BigInt(1));
                    side_conds.push_back(simplify_mbp_term(
                        th, th.mk_eq(mk_bv_extract(th, target, run.hi, run.lo),
                                     th.bitvec_const(exp_val, rw))));
                    BigInt slice_v = bv_norm(sval >> run.lo, rw);
                    Term* fr = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(rw));
                    meval.set_fresh(fr, th.bitvec_const(slice_v, rw));
                    fresh_bv_queue.push_back(fr);
                    bv_elim_set.insert(fr);
                    piece = fr;
                } else {
                    piece = mk_bv_extract(th, target, run.hi, run.lo);
                }
                recon = recon ? mk_bv_concat(th, recon, piece) : piece;
            }
            return invert_bv_eq_for_var(th, meval, ps[hit], recon, v, out_v_rhs,
                                        side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if (nm == smtlib::CONCAT && ps.size() == 2) {
        uint32_t w_lo = ps[1]->sort()->real_sort()->bitvec_width();
        uint32_t w_tot = target->sort()->real_sort()->bitvec_width();
        bool in0 = contains_term(ps[0], v);
        bool in1 = contains_term(ps[1], v);
        if (in0 && !in1) {
            side_conds.push_back(simplify_mbp_term(th, th.mk_eq(ps[1], mk_bv_extract(th, target, w_lo - 1, 0))));
            return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_extract(th, target, w_tot - 1, w_lo),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        if (!in0 && in1) {
            side_conds.push_back(simplify_mbp_term(th, th.mk_eq(ps[0], mk_bv_extract(th, target, w_tot - 1, w_lo))));
            return invert_bv_eq_for_var(th, meval, ps[1], mk_bv_extract(th, target, w_lo - 1, 0),
                                        v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
        }
        return false;
    }
    if (nm == smtlib::EXTRACT && ps.size() == 1 && fn->indices().size() == 2) {
        uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[1])));
        uint32_t w_sub = ps[0]->sort()->real_sort()->bitvec_width();
        Term* sub_val = meval.eval(ps[0]);
        if (!sub_val || !sub_val->is_constant() || !sub_val->as_const()->is_bitvec()) return false;
        BigInt sval = sub_val->as_const()->as_bigint();

        Term* recon = target;
        // Introduce fresh smaller-width BV variables for unconstrained upper/lower slices
        // (guaranteed termination because their widths are strictly smaller than w_sub).
        if (hi + 1 < w_sub) {
            uint32_t w_hi = w_sub - 1 - hi;
            BigInt hi_bits = bv_norm(BigInt::smt_div(sval, BigInt::pow2(hi + 1)), w_hi);
            Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(w_hi));
            meval.set_fresh(f_hi, th.bitvec_const(hi_bits, w_hi));
            fresh_bv_queue.push_back(f_hi);
            bv_elim_set.insert(f_hi);
            recon = mk_bv_concat(th, f_hi, recon);
        }
        if (lo > 0) {
            BigInt lo_bits = bv_norm(sval, lo);
            Term* f_lo = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(lo));
            meval.set_fresh(f_lo, th.bitvec_const(lo_bits, lo));
            fresh_bv_queue.push_back(f_lo);
            bv_elim_set.insert(f_lo);
            recon = mk_bv_concat(th, recon, f_lo);
        }
        return invert_bv_eq_for_var(th, meval, ps[0], recon, v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::ZERO_EXTEND && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        uint32_t w_sub = ps[0]->sort()->real_sort()->bitvec_width();
        if (k > 0) {
            side_conds.push_back(simplify_mbp_term(
                th, th.mk_eq(mk_bv_extract(th, target, w_sub + k - 1, w_sub), th.bitvec_const(BigInt(0), k))));
        }
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_extract(th, target, w_sub - 1, 0),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::SIGN_EXTEND && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        uint32_t w_sub = ps[0]->sort()->real_sort()->bitvec_width();
        if (k > 0) {
            Term* sign_bit = mk_bv_extract(th, target, w_sub - 1, w_sub - 1);
            Term* ext_expected = mk_bv_repeat(th, k, sign_bit);
            side_conds.push_back(simplify_mbp_term(
                th, th.mk_eq(mk_bv_extract(th, target, w_sub + k - 1, w_sub), ext_expected)));
        }
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_extract(th, target, w_sub - 1, 0),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::ROTATE_LEFT && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_rot(th, smtlib::ROTATE_RIGHT, k, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    if (nm == smtlib::ROTATE_RIGHT && ps.size() == 1 && fn->indices().size() == 1) {
        uint32_t k = static_cast<uint32_t>(std::stoul(std::string(fn->indices()[0])));
        return invert_bv_eq_for_var(th, meval, ps[0], mk_bv_rot(th, smtlib::ROTATE_LEFT, k, target),
                                    v, out_v_rhs, side_conds, fresh_bv_queue, bv_elim_set);
    }
    return false;
}

// Bound projection for BV variable `v`, supporting:
//  - pure unsigned or pure signed bounds on `v`
//  - mixed signed + unsigned bounds on `v` (via model sign-bit half-range split)
//  - affine-offset bounds (`bvadd(v, c) <op> b`, `bvsub(v, c) <op> b`, and `!=`) via
//    exact modular wraparound interval splitting!
bool try_project_bv_bounds(Theory& th,
                           const MbpEval& meval,
                           std::vector<Term*>& lits,
                           Term* v) {
    uint32_t w = v->sort()->real_sort()->bitvec_width();
    Term* v_val_t = meval.eval(v);
    if (!v_val_t || !v_val_t->is_constant() || !v_val_t->as_const()->is_bitvec()) return false;
    BigInt v_u = bv_norm(v_val_t->as_const()->as_bigint(), w);

    struct RawBound {
        bool is_signed = false;
        bool is_lower = false; // true: bound <(=) v + offset; false: v + offset <(=) bound
        bool is_strict = false;
        Term* offset = nullptr;
        bool zero_offset = true;
        Term* bound = nullptr;
    };

    bool saw_unsigned = false;
    bool saw_signed = false;
    bool saw_nonzero_offset = false;
    std::vector<RawBound> raw_specs;
    std::vector<Term*> kept;
    std::vector<Term*> diseq_others;

    for (Term* lit : lits) {
        if (!contains_term(lit, v)) {
            kept.push_back(lit);
            continue;
        }
        bool neg = false;
        Term* atom = strip_ann(lit);
        while (is_bool_op(atom, smtlib::NOT) && atom->as_app()->num_params() == 1) {
            neg = !neg;
            atom = strip_ann(atom->as_app()->param(0));
        }
        if (!atom->is_application() || atom->as_app()->num_params() != 2) return false;
        auto* app = atom->as_app();
        std::string_view nm = app->function()->name();
        Term* a = strip_ann(app->param(0));
        Term* b = strip_ann(app->param(1));
        if (!a->sort()->real_sort()->is_bitvec_sort() ||
            a->sort()->real_sort()->bitvec_width() != w) {
            return false;
        }

        if (nm == smtlib::EQUALS) {
            if (!neg) return false; // Positive equalities handled earlier
            // Support affine disequalities `(v + c != b)` -> `(v != b - c)` and `(c - v != b)` -> `(v != c - b)`.
            std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
            BigInt c_acc(0);
            collect_bv_affine(a, BigInt(1), w, coeffs, c_acc);
            collect_bv_affine(b, bv_norm(BigInt(-1), w), w, coeffs, c_acc);
            auto it = coeffs.find(v);
            if (it == coeffs.end()) return false;
            for (const auto& [k, _] : coeffs) {
                if (k != v && contains_term(k, v)) return false;
            }
            BigInt inv;
            if (!bv_odd_inverse(it->second, w, inv)) return false;
            BigInt scale = bv_norm(-inv, w);
            coeffs.erase(it);
            for (auto& [_, c] : coeffs) c = bv_norm(c * scale, w);
            c_acc = bv_norm(c_acc * scale, w);
            diseq_others.push_back(build_bv_affine_term(th, w, coeffs, c_acc));
            continue;
        }

        bool a_has_v = contains_term(a, v);
        bool b_has_v = contains_term(b, v);
        if (a_has_v == b_has_v) return false;

        Term* v_side = a_has_v ? a : b;
        Term* other = a_has_v ? b : a;
        Term* offset = nullptr;
        bool zero_off = true;
        if (!extract_bv_unit_offset(th, v_side, v, w, offset, zero_off)) return false;

        // Canonicalize comparison with `v + offset` vs `other`.
        bool is_s = false;
        bool v_is_left = a_has_v;
        bool lt_dir = false; // true: left <(=) right; false: left >(=) right
        bool strict = false;

        if (nm == smtlib::BVULT)      { is_s = false; lt_dir = true;  strict = true;  }
        else if (nm == smtlib::BVULE) { is_s = false; lt_dir = true;  strict = false; }
        else if (nm == smtlib::BVUGT) { is_s = false; lt_dir = false; strict = true;  }
        else if (nm == smtlib::BVUGE) { is_s = false; lt_dir = false; strict = false; }
        else if (nm == smtlib::BVSLT) { is_s = true;  lt_dir = true;  strict = true;  }
        else if (nm == smtlib::BVSLE) { is_s = true;  lt_dir = true;  strict = false; }
        else if (nm == smtlib::BVSGT) { is_s = true;  lt_dir = false; strict = true;  }
        else if (nm == smtlib::BVSGE) { is_s = true;  lt_dir = false; strict = false; }
        else return false;

        if (neg) {
            lt_dir = !lt_dir;
            strict = !strict;
        }
        if (!v_is_left) lt_dir = !lt_dir;
        if (is_s) saw_signed = true;
        else saw_unsigned = true;
        if (!zero_off) saw_nonzero_offset = true;
        raw_specs.push_back(RawBound{is_s, !lt_dir, strict, offset, zero_off, other});
    }

    struct PlainBound {
        bool is_lower = false;
        bool is_strict = false;
        Term* bound = nullptr;
    };

    const bool pure_signed = saw_signed && !saw_unsigned && !saw_nonzero_offset;
    const bool use_signed = pure_signed;
    std::vector<PlainBound> specs;
    std::vector<Term*> guards;

    BigInt mod_w = BigInt::pow2(w);
    BigInt half_u = BigInt::pow2(w - 1);
    BigInt max_pos_u = half_u - BigInt(1);
    Term* half_t = th.bitvec_const(half_u, w);
    Term* max_pos_t = th.bitvec_const(max_pos_u, w);

    if (pure_signed || (!saw_signed && !saw_nonzero_offset)) {
        // Fast path: all bounds are plain `v <op> other` in one unified ordering (signed or unsigned).
        for (const RawBound& rb : raw_specs) {
            specs.push_back(PlainBound{rb.is_lower, rb.is_strict, rb.bound});
        }
    } else {
        // Unified unsigned reduction:
        //  1) Plain signed bounds (zero_offset && is_signed): condition on v's model sign bit so
        //     signed and unsigned orders coincide on that half-range.
        //  2) Affine-offset bounds (signed or unsigned): convert signed via `x <=_s y <=> x + 2^(w-1) <=_u y + 2^(w-1)`,
        //     then split each `v + c'` on its model wraparound status (`v <=_u ~c'` vs `v >_u ~c'`).
        bool added_sign_half = false;
        bool v_is_neg = (v_u >= half_u);

        auto ensure_sign_half = [&]() {
            if (added_sign_half) return;
            added_sign_half = true;
            if (v_is_neg) {
                specs.push_back(PlainBound{true, false, half_t});     // half_u <=_u v
            } else {
                specs.push_back(PlainBound{false, false, max_pos_t}); // v <=_u max_pos_u
            }
        };

        for (const RawBound& rb : raw_specs) {
            if (rb.zero_offset && !rb.is_signed) {
                specs.push_back(PlainBound{rb.is_lower, rb.is_strict, rb.bound});
                continue;
            }
            if (rb.zero_offset && rb.is_signed) {
                ensure_sign_half();
                Term* ov = meval.eval(rb.bound);
                if (!ov || !ov->is_constant() || !ov->as_const()->is_bitvec()) return false;
                BigInt o_u = bv_norm(ov->as_const()->as_bigint(), w);
                bool o_neg = (o_u >= half_u);
                if (!v_is_neg) {
                    // v in [0, MAX_POS]
                    if (rb.is_lower) {
                        if (o_neg) {
                            // other <_s 0 <=_s v holds automatically when other >=_u HALF
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVUGE, rb.bound, half_t)));
                        } else {
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, rb.bound, max_pos_t)));
                            specs.push_back(PlainBound{true, rb.is_strict, rb.bound});
                        }
                    } else {
                        if (o_neg) return false; // Impossible in valid model
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, rb.bound, max_pos_t)));
                        specs.push_back(PlainBound{false, rb.is_strict, rb.bound});
                    }
                } else {
                    // v in [HALF, MAX_U] (negative)
                    if (rb.is_lower) {
                        if (!o_neg) return false; // Impossible in valid model
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVUGE, rb.bound, half_t)));
                        specs.push_back(PlainBound{true, rb.is_strict, rb.bound});
                    } else {
                        if (!o_neg) {
                            // v <_s 0 <=_s other holds automatically when other <_u HALF
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, rb.bound, half_t)));
                        } else {
                            guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVUGE, rb.bound, half_t)));
                            specs.push_back(PlainBound{false, rb.is_strict, rb.bound});
                        }
                    }
                }
                continue;
            }

            // Nonzero affine offset: `v + c <op> b` (reduce signed to unsigned via +HALF).
            Term* c_term = rb.is_signed
                               ? simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVADD, rb.offset, half_t))
                               : rb.offset;
            Term* b_term = rb.is_signed
                               ? simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVADD, rb.bound, half_t))
                               : rb.bound;
            Term* cv = meval.eval(c_term);
            Term* bv = meval.eval(b_term);
            if (!cv || !cv->is_constant() || !cv->as_const()->is_bitvec()) return false;
            if (!bv || !bv->is_constant() || !bv->as_const()->is_bitvec()) return false;
            BigInt c_u = bv_norm(cv->as_const()->as_bigint(), w);
            BigInt b_u = bv_norm(bv->as_const()->as_bigint(), w);

            if (c_u.is_zero() && c_term->is_constant()) {
                specs.push_back(PlainBound{rb.is_lower, rb.is_strict, b_term});
                continue;
            }

            Term* not_c = simplify_mbp_term(th, mk_bv_un(th, smtlib::BVNOT, c_term));
            Term* b_sub_c = simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVSUB, b_term, c_term));
            bool wraps = (v_u + c_u >= mod_w);

            if (!wraps) {
                // No unsigned overflow: v <=_u (~c), so (v + c) = v +_Z c in [c, 2^w - 1].
                specs.push_back(PlainBound{false, false, not_c}); // v <=_u ~c
                if (!rb.is_lower) {
                    // v + c <=_u b (or <_u b) -> requires c <=_u b and v <=_u (b - c) (or <_u)
                    if (c_u > b_u) return false;
                    guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, c_term, b_term)));
                    specs.push_back(PlainBound{false, rb.is_strict, b_sub_c});
                } else {
                    // b <=_u v + c (or <_u v + c)
                    if (!rb.is_strict && b_u <= c_u) {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, b_term, c_term)));
                    } else if (rb.is_strict && b_u < c_u) {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, b_term, c_term)));
                    } else {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, c_term, b_term)));
                        specs.push_back(PlainBound{true, rb.is_strict, b_sub_c});
                    }
                }
            } else {
                // Unsigned wraparound: v >_u (~c), so (v + c) = v -_Z (2^w - c) in [0, c - 1].
                specs.push_back(PlainBound{true, true, not_c}); // ~c <_u v
                if (!rb.is_lower) {
                    // v + c <=_u b (or <_u b)
                    if (b_u >= c_u) {
                        // Since v + c <_u c <=_u b, holds automatically!
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULE, c_term, b_term)));
                    } else {
                        guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, b_term, c_term)));
                        specs.push_back(PlainBound{false, rb.is_strict, b_sub_c});
                    }
                } else {
                    // b <=_u v + c (or <_u v + c) -> requires b <_u c and (b - c) <=_u v (or <_u)
                    if (b_u >= c_u) return false;
                    guards.push_back(simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVULT, b_term, c_term)));
                    specs.push_back(PlainBound{true, rb.is_strict, b_sub_c});
                }
            }
        }
    }

    auto ord_val = [&](const BigInt& u) -> BigInt {
        return use_signed ? bv_to_signed(u, w) : u;
    };
    BigInt v_ord = ord_val(v_u);

    // Split disequalities `v != other` into strict bounds using model ordering.
    for (Term* other : diseq_others) {
        Term* ov = meval.eval(other);
        if (!ov || !ov->is_constant() || !ov->as_const()->is_bitvec()) return false;
        BigInt o_ord = ord_val(bv_norm(ov->as_const()->as_bigint(), w));
        if (v_ord == o_ord) return false;
        if (v_ord > o_ord) {
            specs.push_back(PlainBound{true, true, other});  // other < v
        } else {
            specs.push_back(PlainBound{false, true, other}); // v < other
        }
    }

    // Tighten strict bounds to non-strict bounds with overflow/underflow guards.
    Term* one = th.bitvec_const(BigInt(1), w);
    BigInt min_u = use_signed ? half_u : BigInt(0);
    BigInt max_u = use_signed ? max_pos_u : (mod_w - BigInt(1));
    Term* min_t = th.bitvec_const(min_u, w);
    Term* max_t = th.bitvec_const(max_u, w);

    std::vector<std::pair<Term*, BigInt>> lbs, ubs;

    for (const PlainBound& sp : specs) {
        Term* bv = meval.eval(sp.bound);
        if (!bv || !bv->is_constant() || !bv->as_const()->is_bitvec()) return false;
        BigInt b_ord = ord_val(bv_norm(bv->as_const()->as_bigint(), w));
        if (sp.is_lower) {
            if (sp.is_strict) {
                guards.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(sp.bound, max_t))));
                Term* tight = simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVADD, sp.bound, one));
                lbs.emplace_back(tight, b_ord + BigInt(1));
            } else {
                lbs.emplace_back(sp.bound, b_ord);
            }
        } else {
            if (sp.is_strict) {
                guards.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(sp.bound, min_t))));
                Term* tight = simplify_mbp_term(th, mk_bv_bin(th, smtlib::BVSUB, sp.bound, one));
                ubs.emplace_back(tight, b_ord - BigInt(1));
            } else {
                ubs.emplace_back(sp.bound, b_ord);
            }
        }
    }

    std::string_view le_op = use_signed ? smtlib::BVSLE : smtlib::BVULE;
    Term* witness = nullptr;
    if (!lbs.empty()) {
        size_t best = 0;
        for (size_t i = 1; i < lbs.size(); ++i) {
            if (lbs[i].second > lbs[best].second) best = i;
        }
        witness = lbs[best].first;
    } else if (!ubs.empty()) {
        size_t best = 0;
        for (size_t i = 1; i < ubs.size(); ++i) {
            if (ubs[i].second < ubs[best].second) best = i;
        }
        witness = ubs[best].first;
    }

    for (Term* g : guards) kept.push_back(g);
    if (witness) {
        for (const auto& [lb, _] : lbs) {
            if (lb != witness) kept.push_back(simplify_mbp_term(th, mk_bv_bin(th, le_op, lb, witness)));
        }
        for (const auto& [ub, _] : ubs) {
            if (ub != witness) kept.push_back(simplify_mbp_term(th, mk_bv_bin(th, le_op, witness, ub)));
        }
    }
    dedup_and_clean_lits(th, kept);
    lits.swap(kept);
    return true;
}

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

} // namespace

// ---------------------- project_dt_cube ----------------------

bool project_dt_cube(Theory& th,
                     const EvalFn& eval_fn,
                     const std::vector<Term*>& literals,
                     const std::vector<Term*>& elim_vars,
                     std::vector<Term*>& out_literals,
                     std::vector<Term*>* out_fresh_vars,
                     TermMap* out_fresh_vals) {
    out_literals.clear();
    MbpEval meval(th, eval_fn, out_fresh_vals);
    std::vector<Term*> cur = literals;
    dedup_and_clean_lits(th, cur);

    std::deque<Term*> dt_queue;
    TermSet dt_elim_set;
    for (Term* v : elim_vars) {
        if (v && v->sort()->real_sort()->is_datatype_sort() && dt_elim_set.insert(v).second) {
            dt_queue.push_back(v);
        }
    }
    if (dt_queue.empty()) {
        out_literals = std::move(cur);
        return true;
    }

    std::vector<Term*> local_fresh_vars;
    size_t steps = 0;
    constexpr size_t kMaxDtSteps = 256;

    while (!dt_queue.empty() && steps++ < kMaxDtSteps) {
        normalize_cube_for_elim(th, meval, cur, dt_elim_set);
        if (!decompose_dt_eqs(th, meval, cur, dt_elim_set)) return false;
        apply_exact_eq_substitutions(th, cur, dt_elim_set);

        Term* v = dt_queue.front();
        dt_queue.pop_front();
        if (!dt_elim_set.count(v)) continue; // Already eliminated via equality substitution

        bool still_present = false;
        for (Term* l : cur) {
            if (contains_term(l, v)) { still_present = true; break; }
        }
        if (!still_present) {
            dt_elim_set.erase(v);
            continue;
        }

        // Model-guided shallow DT projection before full constructor expansion:
        Term* mv = meval.eval(v);
        Sort* ds = v->sort()->real_sort();
        if (!mv || !mv->is_application() || !mv->as_app()->function()->is_constructor()) {
            // Sound fallback: if model value isn't a constructor app, cannot expand cleanly.
            return false;
        }
        auto* mapp = mv->as_app();
        size_t ci = 0;
        if (!find_dt_ctor_index(ds->symbol(), mapp->function()->name(), ci)) {
            return false;
        }
        const auto& cinfo = ds->symbol()->dt_constructors()[ci];

        // Shallow Case 1: `v` appears ONLY in top-level testers and/or disequalities `v != other`
        // (no selectors, no equalities, no nested occurrences). Eliminate without expanding when
        // guaranteed inhabited after accounting for all positive/negative testers and disequalities!
        {
            bool only_testers_and_diseqs = true;
            bool has_pos_tester = false;
            std::unordered_set<std::string_view> neg_ctors;
            size_t diseq_count = 0;
            for (Term* l : cur) {
                if (!contains_term(l, v)) continue;
                bool neg = false;
                Term* atom = strip_ann(l);
                while (is_bool_op(atom, smtlib::NOT) && atom->as_app()->num_params() == 1) {
                    neg = !neg;
                    atom = strip_ann(atom->as_app()->param(0));
                }
                if (!atom->is_application()) { only_testers_and_diseqs = false; break; }
                auto* aa = atom->as_app();
                if (aa->function()->is_tester() && aa->num_params() == 1 &&
                    strip_ann(aa->param(0)) == v && aa->function()->indices().size() == 1) {
                    if (!neg) {
                        has_pos_tester = true;
                    } else {
                        size_t nci = 0;
                        if (find_dt_ctor_index(ds->symbol(), aa->function()->indices()[0], nci)) {
                            neg_ctors.insert(ds->symbol()->dt_constructors()[nci].name);
                        }
                    }
                    continue;
                }
                if (neg && aa->function()->name() == smtlib::EQUALS && aa->num_params() == 2) {
                    Term* a = strip_ann(aa->param(0));
                    Term* b = strip_ann(aa->param(1));
                    if ((a == v && !contains_term(b, v)) || (b == v && !contains_term(a, v))) {
                        ++diseq_count;
                        continue;
                    }
                }
                only_testers_and_diseqs = false;
                break;
            }
            if (only_testers_and_diseqs) {
                bool can_drop = (diseq_count == 0);
                if (!can_drop) {
                    if (dt_ctor_is_infinite(th, ds, ci)) {
                        // M(v)'s constructor `ci` already satisfies every positive & negative tester
                        // in `cur` and has infinitely many distinct values -> avoids any finite set
                        // of disequalities!
                        can_drop = true;
                    } else if (!has_pos_tester) {
                        size_t card = 0;
                        if (dt_enum_cardinality(ds, card) &&
                            diseq_count + neg_ctors.size() < card) {
                            can_drop = true;
                        }
                    }
                }
                if (can_drop) {
                    std::vector<Term*> next;
                    next.reserve(cur.size());
                    for (Term* l : cur) {
                        if (!contains_term(l, v)) next.push_back(l);
                    }
                    dt_elim_set.erase(v);
                    cur.swap(next);
                    dedup_and_clean_lits(th, cur);
                    continue;
                }
            }
        }

        // Shallow Case 2: Every occurrence of `v` in `cur` is directly inside a tester `((_ is C') v)`
        // or a selector `(sel_si v)` belonging to `M(v)`'s constructor `C_v`.
        // Replace ONLY the referenced selectors with fresh field vars, avoiding untouched DT subfields!
        {
            bool shallow_ok = true;
            std::unordered_map<size_t, Term*> used_sel_sample;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> stk(cur.begin(), cur.end());
            while (!stk.empty() && shallow_ok) {
                Term* t = strip_ann(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t == v) { shallow_ok = false; break; }
                if (t->is_application()) {
                    auto* aa = t->as_app();
                    FunctionSymbol* fn = aa->function();
                    if (fn->is_tester() && aa->num_params() == 1 && strip_ann(aa->param(0)) == v) {
                        continue;
                    }
                    if (fn->is_selector() && aa->num_params() == 1 && strip_ann(aa->param(0)) == v) {
                        bool matched_sel = false;
                        for (size_t si = 0; si < cinfo.selectors.size(); ++si) {
                            if (cinfo.selectors[si] == fn->name()) {
                                used_sel_sample.emplace(si, t);
                                matched_sel = true;
                                break;
                            }
                        }
                        if (!matched_sel) { shallow_ok = false; break; }
                        continue;
                    }
                    for (Term* p : aa->parameters()) stk.push_back(p);
                } else if (t->is_let()) {
                    for (Term* lv : t->as_let()->values()) stk.push_back(lv);
                    stk.push_back(t->as_let()->subterm());
                }
            }
            if (shallow_ok) {
                std::unordered_map<std::string_view, Term*> sel_name_to_fv;
                for (const auto& [si, sel_sample] : used_sel_sample) {
                    FunctionSymbol* sel_fn = th.instantiate_dt_selector(ds->symbol(), ci, si, ds->args());
                    Sort* fs = sel_fn->return_sort();
                    Term* fv = th.create_fresh_term_variable("mbp_dt", fs);
                    Term* fval = (si < mapp->num_params()) ? mapp->param(si) : meval.eval(sel_sample);
                    meval.set_fresh(fv, fval);
                    sel_name_to_fv[cinfo.selectors[si]] = fv;
                    if (fs->real_sort()->is_datatype_sort()) {
                        if (dt_elim_set.insert(fv).second) dt_queue.push_back(fv);
                    } else {
                        local_fresh_vars.push_back(fv);
                    }
                }
                for (Term*& l : cur) {
                    Term* rewritten = transform_term(th, l, [&](Term* sub) -> Term* {
                        if (!sub || !sub->is_application()) return sub;
                        auto* aa = sub->as_app();
                        FunctionSymbol* fn = aa->function();
                        if (fn->is_selector() && aa->num_params() == 1 && strip_ann(aa->param(0)) == v) {
                            if (auto it = sel_name_to_fv.find(fn->name()); it != sel_name_to_fv.end()) {
                                return it->second;
                            }
                        }
                        if (fn->is_tester() && aa->num_params() == 1 &&
                            strip_ann(aa->param(0)) == v && fn->indices().size() == 1) {
                            return (fn->indices()[0] == cinfo.name)
                                       ? th.true_term() : th.false_term();
                        }
                        return sub;
                    });
                    l = simplify_mbp_term(th, rewritten);
                }
                dt_elim_set.erase(v);
                dedup_and_clean_lits(th, cur);
                continue;
            }
        }

        // Full constructor expansion fallback: v = Ctor(f_1, ..., f_k)
        FunctionSymbol* ctor_fn = th.instantiate_dt_constructor(ds->symbol(), ci, ds->args());

        std::vector<Term*> field_vars;
        field_vars.reserve(cinfo.selectors.size());
        for (size_t si = 0; si < cinfo.selectors.size(); ++si) {
            FunctionSymbol* sel_fn = th.instantiate_dt_selector(ds->symbol(), ci, si, ds->args());
            Sort* fs = sel_fn->return_sort();
            Term* fv = th.create_fresh_term_variable("mbp_dt", fs);
            Term* fval = (si < mapp->num_params()) ? mapp->param(si) : meval.eval(th.term(sel_fn, v));
            meval.set_fresh(fv, fval);
            field_vars.push_back(fv);
            if (fs->real_sort()->is_datatype_sort()) {
                if (dt_elim_set.insert(fv).second) dt_queue.push_back(fv);
            } else {
                local_fresh_vars.push_back(fv);
            }
        }

        Term* expanded = th.term(ctor_fn, field_vars);
        TermMap sub{{v, expanded}};
        for (Term*& l : cur) {
            l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
        }
        dt_elim_set.erase(v);
        dedup_and_clean_lits(th, cur);
    }

    if (!dt_queue.empty()) return false;
    // Final decomposition for any remaining constructor constraints touching fresh vars
    if (!local_fresh_vars.empty()) {
        TermSet fset(local_fresh_vars.begin(), local_fresh_vars.end());
        if (!decompose_dt_eqs(th, meval, cur, fset)) return false;
    }

    // Verify no DT elim vars remain.
    for (Term* v : elim_vars) {
        if (!v || !v->sort()->real_sort()->is_datatype_sort()) continue;
        for (Term* l : cur) {
            if (contains_term(l, v)) return false;
        }
    }

    if (out_fresh_vars && out_fresh_vals) {
        for (Term* fv : local_fresh_vars) {
            out_fresh_vars->push_back(fv);
            auto it = meval.fresh_vals().find(fv);
            if (it != meval.fresh_vals().end()) (*out_fresh_vals)[fv] = it->second;
        }
    } else if (!local_fresh_vars.empty()) {
        // Standalone call: eliminate all created fresh non-DT field variables before returning.
        eliminate_all_vars(th, meval, cur, local_fresh_vars);
    }

    dedup_and_clean_lits(th, cur);
    out_literals = std::move(cur);
    return true;
}

// ---------------------- project_array_cube ----------------------

bool project_array_cube(Theory& th,
                        const EvalFn& eval_fn,
                        const std::vector<Term*>& literals,
                        const std::vector<Term*>& elim_vars,
                        std::vector<Term*>& out_literals,
                        std::vector<Term*>* out_fresh_vars,
                        TermMap* out_fresh_vals) {
    out_literals.clear();
    MbpEval meval(th, eval_fn, out_fresh_vals);
    std::vector<Term*> cur = literals;
    dedup_and_clean_lits(th, cur);

    std::deque<Term*> arr_queue;
    TermSet arr_elim_set;
    for (Term* v : elim_vars) {
        if (v && v->sort()->real_sort()->is_array_sort() && arr_elim_set.insert(v).second) {
            arr_queue.push_back(v);
        }
    }
    if (arr_queue.empty()) {
        out_literals = std::move(cur);
        return true;
    }

    std::vector<Term*> local_fresh_vars;
    auto register_fresh = [&](Term* fv, Term* fval) {
        meval.set_fresh(fv, fval);
        if (fv->sort()->real_sort()->is_array_sort()) {
            if (arr_elim_set.insert(fv).second) arr_queue.push_back(fv);
        } else {
            local_fresh_vars.push_back(fv);
        }
    };

    size_t steps = 0;
    constexpr size_t kMaxArrSteps = 256;

    while (!arr_queue.empty() && steps++ < kMaxArrSteps) {
        normalize_cube_for_elim(th, meval, cur, arr_elim_set);
        normalize_array_row(th, meval, cur, arr_elim_set, true);
        apply_exact_eq_substitutions(th, cur, arr_elim_set);
        normalize_array_row(th, meval, cur, arr_elim_set, true);

        Term* a = arr_queue.front();
        arr_queue.pop_front();
        if (!arr_elim_set.count(a)) continue;

        bool still_present = false;
        for (Term* l : cur) {
            if (contains_term(l, a)) { still_present = true; break; }
        }
        if (!still_present) {
            arr_elim_set.erase(a);
            continue;
        }

        Sort* arr_s = a->sort()->real_sort();
        Sort* elem_s = arr_s->args()[1];
        FunctionSymbol* sel_f = th.get_select_fun(arr_s);
        FunctionSymbol* sto_f = th.get_store_fun(arr_s);

        // Phase 1: Eliminate array equalities & disequalities involving `a`.
        bool eliminated_a = false;
        bool arr_eq_progress = true;
        int eq_guard = 0;
        while (arr_eq_progress && !eliminated_a && eq_guard++ < 32) {
            arr_eq_progress = false;
            normalize_array_row(th, meval, cur, arr_elim_set);

            for (size_t i = 0; i < cur.size(); ++i) {
                bool neg = false;
                Term *lhs = nullptr, *rhs = nullptr;
                if (!parse_eq_lit(cur[i], neg, lhs, rhs)) continue;
                if (!lhs->sort()->real_sort()->is_array_sort()) continue;
                if (!contains_term(lhs, a) && !contains_term(rhs, a)) continue;

                if (!neg) {
                    // Direct equality `a = other`
                    if (lhs == a && !contains_term(rhs, a)) {
                        TermMap sub{{a, rhs}};
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                        arr_elim_set.erase(a);
                        normalize_array_row(th, meval, cur, arr_elim_set, true);
                        eliminated_a = true;
                        break;
                    }
                    if (rhs == a && !contains_term(lhs, a)) {
                        TermMap sub{{a, lhs}};
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                        arr_elim_set.erase(a);
                        normalize_array_row(th, meval, cur, arr_elim_set, true);
                        eliminated_a = true;
                        break;
                    }

                    std::vector<std::pair<Term*, Term*>> wl, wr;
                    Term* bl = peel_store_chain(lhs, wl);
                    Term* br = peel_store_chain(rhs, wr);

                    // Same-base store equality: store(...a...) = store(...a...)
                    if (bl == a && br == a) {
                        std::vector<Term*> keys;
                        TermSet seen_k;
                        for (const auto& [k, _] : wl) {
                            if (seen_k.insert(k).second) keys.push_back(k);
                        }
                        for (const auto& [k, _] : wr) {
                            if (seen_k.insert(k).second) keys.push_back(k);
                        }
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term* k : keys) {
                            cur.push_back(simplify_mbp_term(th, th.mk_eq(th.term(sel_f, lhs, k), th.term(sel_f, rhs, k))));
                        }
                        normalize_array_row(th, meval, cur, arr_elim_set);
                        arr_eq_progress = true;
                        break;
                    }

                    // Store-chain inversion: (= (store inner idx val) other) where `a` is the base
                    // of `lhs` (or `rhs`) and `a` does not occur in `other`, `idx`, or `val`.
                    auto try_invert_store_eq = [&](Term* s_side, Term* o_side) -> bool {
                        if (!s_side->is_application() ||
                            s_side->as_app()->function()->name() != smtlib::STORE ||
                            s_side->as_app()->num_params() != 3) {
                            return false;
                        }
                        std::vector<std::pair<Term*, Term*>> ws;
                        if (peel_store_chain(s_side, ws) != a) return false;
                        if (contains_term(o_side, a)) return false;
                        Term* inner = strip_ann(s_side->as_app()->param(0));
                        Term* idx = strip_ann(s_side->as_app()->param(1));
                        Term* val = strip_ann(s_side->as_app()->param(2));
                        if (contains_term(idx, a) || !occurs_only_as_select_base(val, a)) return false;

                        // Exact equivalence:
                        //   store(inner, idx, val) = o_side
                        //   <=> select(o_side, idx) = val /\ exists w. inner = store(o_side, idx, w)
                        Term* w = th.create_fresh_term_variable("mbp_arr", elem_s);
                        Term* w_val = meval.eval(th.term(sel_f, inner, idx));
                        register_fresh(w, w_val);
                        cur[i] = simplify_mbp_term(th, th.mk_eq(inner, th.term(sto_f, o_side, idx, w)));
                        cur.push_back(simplify_mbp_term(th, th.mk_eq(th.term(sel_f, o_side, idx), val)));
                        return true;
                    };
                    if (try_invert_store_eq(lhs, rhs) || try_invert_store_eq(rhs, lhs)) {
                        normalize_array_row(th, meval, cur, arr_elim_set);
                        arr_eq_progress = true;
                        break;
                    }
                } else {
                    // Array disequality: (not (= lhs rhs)) -> (not (= (select lhs k) (select rhs k)))
                    bool is_fresh_val = false;
                    Term* wit = find_array_diff_witness(th, meval, lhs, rhs, cur, arr_elim_set, is_fresh_val);
                    if (!wit) return false;
                    Term* idx_term = wit;
                    if (is_fresh_val) {
                        Sort* idx_s = lhs->sort()->real_sort()->args()[0];
                        Term* kv = th.create_fresh_term_variable("mbp_idx", idx_s);
                        register_fresh(kv, wit);
                        idx_term = kv;
                    }
                    FunctionSymbol* lsel = th.get_select_fun(lhs->sort());
                    cur[i] = simplify_mbp_term(th, th.mk_not(th.mk_eq(th.term(lsel, lhs, idx_term),
                                                                      th.term(lsel, rhs, idx_term))));
                    normalize_array_row(th, meval, cur, arr_elim_set);
                    arr_eq_progress = true;
                    break;
                }
            }
        }
        if (eliminated_a) continue;

        // Phase 2: Flatten nested selects `(select a (... (select a s) ...))` innermost-first.
        bool flat_progress = true;
        int flat_guard = 0;
        while (flat_progress && flat_guard++ < 32) {
            flat_progress = false;
            Term* inner_sel = nullptr;
            // Search for any `(select a s)` that appears INSIDE the index of another `(select a t)`.
            auto find_nested = [&](Term* root) {
                TermSet vis;
                std::vector<std::pair<Term*, bool>> stk{{root, false}};
                while (!stk.empty() && !inner_sel) {
                    auto [t, in_a_idx] = stk.back();
                    stk.pop_back();
                    t = strip_ann(t);
                    if (!t) continue;
                    if (!in_a_idx && !vis.insert(t).second) continue;
                    if (t->is_application()) {
                        auto* app = t->as_app();
                        if (app->function()->name() == smtlib::SELECT && app->num_params() == 2 &&
                            strip_ann(app->param(0)) == a) {
                            Term* idx = strip_ann(app->param(1));
                            if (in_a_idx && !contains_term(idx, a)) {
                                inner_sel = t;
                                return;
                            }
                            stk.emplace_back(idx, true);
                            continue;
                        }
                        for (Term* p : app->parameters()) stk.emplace_back(p, in_a_idx);
                    }
                }
            };
            for (Term* l : cur) {
                find_nested(l);
                if (inner_sel) break;
            }
            if (inner_sel) {
                Term* e = th.create_fresh_term_variable("mbp_sel", elem_s);
                register_fresh(e, meval.eval(inner_sel));
                TermMap sub{{inner_sel, e}};
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                cur.push_back(simplify_mbp_term(th, th.mk_eq(inner_sel, e)));
                flat_progress = true;
            }
        }

        // Phase 3: Check if `a` now occurs ONLY as base of `(select a t_k)`.
        bool pure_selects = true;
        for (Term* l : cur) {
            if (!occurs_only_as_select_base(l, a)) {
                pure_selects = false;
                break;
            }
        }
        if (!pure_selects) {
            // Sound fallback when `a` is trapped inside an opaque UF or nested non-select context:
            // substitute its concrete model value if available.
            Term* ma = meval.eval(a);
            if (ma && is_concrete_value_term(th, ma)) {
                TermMap sub{{a, ma}};
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                arr_elim_set.erase(a);
                normalize_array_row(th, meval, cur, arr_elim_set);
                continue;
            }
            return false;
        }

        // Phase 4: Ackermann / index-equality projection!
        // Collect all distinct `(select a t_1), ..., (select a t_m)`.
        std::vector<Term*> select_terms;
        TermSet seen_sel;
        {
            TermSet vis;
            std::vector<Term*> stk(cur.begin(), cur.end());
            while (!stk.empty()) {
                Term* t = strip_ann(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_application()) {
                    auto* app = t->as_app();
                    if (app->function()->name() == smtlib::SELECT && app->num_params() == 2 &&
                        strip_ann(app->param(0)) == a) {
                        if (seen_sel.insert(t).second) select_terms.push_back(t);
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                }
            }
        }

        // Partition selects into equivalence classes by M(index).
        // Within each class, share ONE fresh element variable `e_c` (so t_p = t_q => e_c = e_c
        // holds vacuously); between distinct classes, emit `(not (= t_p t_q))`.
        struct IdxClass {
            Term* rep_idx_val = nullptr;
            Term* fresh_elem = nullptr;
            std::vector<Term*> idx_terms;
            std::vector<Term*> sel_terms;
        };
        std::vector<IdxClass> classes;
        for (Term* st : select_terms) {
            Term* idx = strip_ann(st->as_app()->param(1));
            Term* idx_val = meval.eval(idx);
            size_t found = classes.size();
            for (size_t c = 0; c < classes.size(); ++c) {
                if (values_equal(th, classes[c].rep_idx_val, idx_val)) {
                    found = c;
                    break;
                }
            }
            if (found == classes.size()) {
                Term* ev = th.create_fresh_term_variable("mbp_el", elem_s);
                register_fresh(ev, meval.eval(st));
                classes.push_back(IdxClass{idx_val, ev, {idx}, {st}});
            } else {
                classes[found].idx_terms.push_back(idx);
                classes[found].sel_terms.push_back(st);
            }
        }

        TermMap sel_sub;
        for (const auto& cls : classes) {
            for (Term* st : cls.sel_terms) sel_sub[st] = cls.fresh_elem;
        }
        for (Term*& l : cur) {
            l = simplify_mbp_term(th, subst_ground_terms(th, l, sel_sub));
        }
        // Emit disequalities between indices in distinct classes.
        for (size_t c1 = 0; c1 < classes.size(); ++c1) {
            for (size_t c2 = c1 + 1; c2 < classes.size(); ++c2) {
                for (Term* t1 : classes[c1].idx_terms) {
                    for (Term* t2 : classes[c2].idx_terms) {
                        Term* neq = simplify_mbp_term(th, th.mk_not(th.mk_eq(t1, t2)));
                        if (neq != th.true_term()) cur.push_back(neq);
                    }
                }
            }
        }
        arr_elim_set.erase(a);
        dedup_and_clean_lits(th, cur);
    }

    if (!arr_queue.empty()) return false;
    for (Term* v : elim_vars) {
        if (!v || !v->sort()->real_sort()->is_array_sort()) continue;
        for (Term* l : cur) {
            if (contains_term(l, v)) return false;
        }
    }

    if (out_fresh_vars && out_fresh_vals) {
        for (Term* fv : local_fresh_vars) {
            out_fresh_vars->push_back(fv);
            auto it = meval.fresh_vals().find(fv);
            if (it != meval.fresh_vals().end()) (*out_fresh_vals)[fv] = it->second;
        }
    } else if (!local_fresh_vars.empty()) {
        eliminate_all_vars(th, meval, cur, local_fresh_vars);
    }

    dedup_and_clean_lits(th, cur);
    out_literals = std::move(cur);
    return true;
}

// ---------------------- project_bv_cube ----------------------

bool project_bv_cube(Theory& th,
                     const EvalFn& eval_fn,
                     const std::vector<Term*>& literals,
                     const std::vector<Term*>& elim_vars,
                     std::vector<Term*>& out_literals) {
    out_literals.clear();
    MbpEval meval(th, eval_fn);
    std::vector<Term*> cur = literals;
    dedup_and_clean_lits(th, cur);

    std::deque<Term*> bv_queue;
    TermSet bv_elim_set;
    for (Term* v : elim_vars) {
        if (v && v->sort()->real_sort()->is_bitvec_sort() && bv_elim_set.insert(v).second) {
            bv_queue.push_back(v);
        }
    }
    if (bv_queue.empty()) {
        out_literals = std::move(cur);
        return true;
    }

    size_t steps = 0;
    constexpr size_t kMaxBvSteps = 256;

    while (!bv_queue.empty() && steps++ < kMaxBvSteps) {
        normalize_cube_for_elim(th, meval, cur, bv_elim_set);
        apply_exact_eq_substitutions(th, cur, bv_elim_set);

        Term* v = bv_queue.front();
        bv_queue.pop_front();
        if (!bv_elim_set.count(v)) continue;

        bool still_present = false;
        for (Term* l : cur) {
            if (contains_term(l, v)) { still_present = true; break; }
        }
        if (!still_present) {
            bv_elim_set.erase(v);
            continue;
        }

        // 1. Word-level equality inversion (affine BV equations OR single-occurrence invertible paths).
        bool eliminated = false;
        for (size_t i = 0; i < cur.size() && !eliminated; ++i) {
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(cur[i], neg, lhs, rhs) || neg) continue;
            if (!lhs->sort()->real_sort()->is_bitvec_sort()) continue;
            if (!contains_term(lhs, v) && !contains_term(rhs, v)) continue;

            uint32_t w = lhs->sort()->real_sort()->bitvec_width();

            // 1a. Try affine BV equation solver over bvadd/bvsub/bvneg/bvmul(const, _).
            if (w == v->sort()->real_sort()->bitvec_width()) {
                std::unordered_map<Term*, BigInt, TermPtrHash, TermPtrEq> coeffs;
                BigInt c_acc(0);
                collect_bv_affine(lhs, BigInt(1), w, coeffs, c_acc);
                collect_bv_affine(rhs, bv_norm(BigInt(-1), w), w, coeffs, c_acc);
                bool nested_v = false;
                for (const auto& [k, _] : coeffs) {
                    if (k != v && contains_term(k, v)) { nested_v = true; break; }
                }
                if (!nested_v) {
                    auto it = coeffs.find(v);
                    if (it == coeffs.end()) {
                        // v cancelled out completely! Replace equality with v-free affine equation.
                        Term* zero = th.bitvec_const(BigInt(0), w);
                        cur[i] = simplify_mbp_term(th, th.mk_eq(build_bv_affine_term(th, w, coeffs, c_acc), zero));
                        dedup_and_clean_lits(th, cur);
                        continue;
                    }
                    BigInt cv = it->second;
                    BigInt inv;
                    if (bv_odd_inverse(cv, w, inv)) {
                        // cv * v + rest = 0 => v = (-inv) * rest (mod 2^w)
                        BigInt scale = bv_norm(-inv, w);
                        coeffs.erase(it);
                        for (auto& [_, c] : coeffs) c = bv_norm(c * scale, w);
                        c_acc = bv_norm(c_acc * scale, w);
                        Term* v_rhs = build_bv_affine_term(th, w, coeffs, c_acc);
                        TermMap sub{{v, v_rhs}};
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                        bv_elim_set.erase(v);
                        dedup_and_clean_lits(th, cur);
                        eliminated = true;
                        break;
                    }
                    uint32_t k = 0;
                    BigInt odd;
                    if (bv_factor_pow2(cv, w, k, odd) && k > 0 && k < w) {
                        // Even coefficient: (2^k * odd) * v = -rest (mod 2^w)
                        uint32_t w_lo = w - k;
                        BigInt inv_lo;
                        Term* v_val = meval.eval(v);
                        if (bv_odd_inverse(odd, w_lo, inv_lo) &&
                            v_val && v_val->is_constant() && v_val->as_const()->is_bitvec()) {
                            coeffs.erase(it);
                            for (auto& [_, c] : coeffs) c = bv_norm(-c, w);
                            c_acc = bv_norm(-c_acc, w);
                            Term* target = build_bv_affine_term(th, w, coeffs, c_acc);
                            Term* low_cond = simplify_mbp_term(
                                th, th.mk_eq(mk_bv_extract(th, target, k - 1, 0),
                                             th.bitvec_const(BigInt(0), k)));
                            BigInt sval = v_val->as_const()->as_bigint();
                            BigInt hi_bits = bv_norm(sval >> w_lo, k);
                            Term* f_hi = th.create_fresh_term_variable("mbp_bv", th.get_bitvec_sort(k));
                            meval.set_fresh(f_hi, th.bitvec_const(hi_bits, k));
                            if (bv_elim_set.insert(f_hi).second) bv_queue.push_back(f_hi);
                            Term* tgt_hi = mk_bv_extract(th, target, w - 1, k);
                            Term* sub_lo = inv_lo.is_one()
                                               ? tgt_hi
                                               : mk_bv_bin(th, smtlib::BVMUL, th.bitvec_const(inv_lo, w_lo), tgt_hi);
                            Term* v_rhs = simplify_mbp_term(th, mk_bv_concat(th, f_hi, sub_lo));
                            TermMap sub{{v, v_rhs}};
                            cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                            cur.push_back(low_cond);
                            bv_elim_set.erase(v);
                            dedup_and_clean_lits(th, cur);
                            eliminated = true;
                            break;
                        }
                    }
                }
            }

            // 1b. Single-occurrence word-level path inversion (bvnot, bvneg, bvadd, bvsub, bvxor,
            //     bvmul(odd_const), concat, extract, zero_extend, sign_extend, rotate_left/right).
            uint32_t cnt_l = count_occurrences(lhs, v);
            uint32_t cnt_r = count_occurrences(rhs, v);
            if ((cnt_l == 1 && cnt_r == 0) || (cnt_r == 1 && cnt_l == 0)) {
                Term* v_side = (cnt_l == 1) ? lhs : rhs;
                Term* o_side = (cnt_l == 1) ? rhs : lhs;
                Term* v_rhs = nullptr;
                std::vector<Term*> side_conds;
                std::deque<Term*> added_fresh;
                TermSet added_set;
                if (invert_bv_eq_for_var(th, meval, v_side, o_side, v, v_rhs, side_conds, added_fresh, added_set) &&
                    v_rhs && !contains_term(v_rhs, v)) {
                    for (Term* fv : added_fresh) {
                        if (bv_elim_set.insert(fv).second) bv_queue.push_back(fv);
                    }
                    TermMap sub{{v, v_rhs}};
                    cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                    for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                    for (Term* sc : side_conds) {
                        cur.push_back(simplify_mbp_term(th, subst_ground_terms(th, sc, sub)));
                    }
                    bv_elim_set.erase(v);
                    dedup_and_clean_lits(th, cur);
                    eliminated = true;
                    break;
                }
            }
        }
        if (eliminated) continue;

        // 2. Pure unsigned or pure signed bound projection for `v`.
        if (try_project_bv_bounds(th, meval, cur, v)) {
            bv_elim_set.erase(v);
            continue;
        }

        // 3. Clean sound model-value fallback for nonlinear / bitwise / mixed-sign BV ops.
        Term* mv = meval.eval(v);
        if (!mv || !mv->is_constant() || !mv->as_const()->is_bitvec()) return false;
        TermMap sub{{v, mv}};
        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
        bv_elim_set.erase(v);
        dedup_and_clean_lits(th, cur);
    }

    if (!bv_queue.empty()) return false;
    for (Term* v : elim_vars) {
        if (!v || !v->sort()->real_sort()->is_bitvec_sort()) continue;
        for (Term* l : cur) {
            if (contains_term(l, v)) return false;
        }
    }

    dedup_and_clean_lits(th, cur);
    out_literals = std::move(cur);
    return true;
}

// ---------------------- collect_implicant_cube ----------------------

bool collect_implicant_cube(Theory& th,
                            const EvalFn& eval_fn,
                            std::span<Term* const> formulas,
                            std::vector<Term*>& out_literals) {
    out_literals.clear();
    TermSet seen;
    for (Term* f : formulas) {
        if (!f) continue;
        Term* uf = formula_unlet(f);
        if (!eval_bool(th, eval_fn, uf)) return false;
        collect_cube_rec_impl(th, eval_fn, uf, true, seen, out_literals);
    }
    return true;
}

// ---------------------- Staged Multi-Theory MBP & generalize_model ----------------------

namespace {

// Normalize store-on-keep-array-with-elim-index patterns:
//  - read-over-write `(select (store a i v) j)` even when `a` is kept and `i`/`v` is eliminated
//  - redundant overwrite `(store (store a i1 v1) i2 v2)` when M(i1) == M(i2)
//  - same-base kept-array store equalities `(= (store a i v) a)` -> `(= v (select a i))`
//  - kept-array store equality propagation `(= b (store a i v))` into `(select b j)`
void normalize_kept_array_stores(Theory& th,
                                 const MbpEval& meval,
                                 std::vector<Term*>& lits,
                                 const TermSet& elim_set) {
    bool changed = true;
    int guard = 0;
    TermSet propagated_selects;
    while (changed && guard++ < 16) {
        changed = false;
        normalize_array_row(th, meval, lits, elim_set, false);

        // 1. Redundant store-over-store overwrite when indices match in model.
        std::vector<Term*> extra;
        TermSet extra_seen;
        for (Term*& lit : lits) {
            if (!contains_any(lit, elim_set)) continue;
            Term* nl = transform_term(th, lit, [&](Term* t) -> Term* {
                if (!t || !t->is_application()) return t;
                auto* app = t->as_app();
                if (app->function()->name() != smtlib::STORE || app->num_params() != 3) return t;
                Term* inner = strip_ann(app->param(0));
                if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::STORE ||
                    inner->as_app()->num_params() != 3) return t;
                if (!contains_any(t, elim_set)) return t;
                Term* i2 = strip_ann(app->param(1));
                Term* v2 = strip_ann(app->param(2));
                Term* i1 = strip_ann(inner->as_app()->param(1));
                Term* base = strip_ann(inner->as_app()->param(0));
                if (values_equal(th, meval.eval(i1), meval.eval(i2))) {
                    changed = true;
                    Term* eq = simplify_mbp_term(th, th.mk_eq(i1, i2));
                    if (eq != th.true_term() && extra_seen.insert(eq).second) extra.push_back(eq);
                    return th.term(app->function(), base, i2, v2);
                }
                return t;
            });
            lit = simplify_mbp_term(th, nl);
        }
        for (Term* e : extra) lits.push_back(e);
        if (!extra.empty()) dedup_and_clean_lits(th, lits);

        // 2. Same-base store equalities on kept arrays touching elim_set:
        //    (= (store ... base ...) (store ... base ...)) <=> /\_{k in keys} (= (select lhs k) (select rhs k))
        for (size_t i = 0; i < lits.size(); ++i) {
            if (!contains_any(lits[i], elim_set)) continue;
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lits[i], neg, lhs, rhs) || neg) continue;
            if (!lhs->sort()->real_sort()->is_array_sort()) continue;
            std::vector<std::pair<Term*, Term*>> wl, wr;
            Term* bl = peel_store_chain(lhs, wl);
            Term* br = peel_store_chain(rhs, wr);
            if (bl == br && (!wl.empty() || !wr.empty())) {
                FunctionSymbol* sel_f = th.get_select_fun(lhs->sort());
                std::vector<Term*> keys;
                TermSet seen_k;
                for (const auto& [k, _] : wl) {
                    if (seen_k.insert(k).second) keys.push_back(k);
                }
                for (const auto& [k, _] : wr) {
                    if (seen_k.insert(k).second) keys.push_back(k);
                }
                lits.erase(lits.begin() + static_cast<std::ptrdiff_t>(i));
                for (Term* k : keys) {
                    lits.push_back(simplify_mbp_term(th, th.mk_eq(th.term(sel_f, lhs, k), th.term(sel_f, rhs, k))));
                }
                normalize_array_row(th, meval, lits, elim_set, false);
                changed = true;
                break;
            }
        }
        if (changed) continue;

        // 3. Propagate `(= kept_arr (store base i v))` (touching elim_set) into `(select kept_arr j)`
        //    so ROW exposes `i = j` / `i != j` splits and eliminates `i` / `v` cleanly!
        std::vector<std::pair<Term*, Term*>> kept_store_defs;
        for (Term* lit : lits) {
            if (!contains_any(lit, elim_set)) continue;
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lit, neg, lhs, rhs) || neg) continue;
            if (!lhs->sort()->real_sort()->is_array_sort()) continue;
            auto is_store_app = [](Term* t) {
                return t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE &&
                       t->as_app()->num_params() == 3;
            };
            if (!is_store_app(lhs) && is_store_app(rhs) && !elim_set.count(lhs) && !contains_term(rhs, lhs)) {
                kept_store_defs.emplace_back(lhs, rhs);
            } else if (!is_store_app(rhs) && is_store_app(lhs) && !elim_set.count(rhs) && !contains_term(lhs, rhs)) {
                kept_store_defs.emplace_back(rhs, lhs);
            }
        }
        if (!kept_store_defs.empty()) {
            for (Term*& lit : lits) {
                Term* nl = transform_term(th, lit, [&](Term* t) -> Term* {
                    if (!t || !t->is_application()) return t;
                    auto* app = t->as_app();
                    if (app->function()->name() != smtlib::SELECT || app->num_params() != 2) return t;
                    if (!propagated_selects.insert(t).second) return t;
                    Term* arr = strip_ann(app->param(0));
                    for (const auto& [karr, sdef] : kept_store_defs) {
                        if (arr == karr) {
                            changed = true;
                            return th.term(app->function(), sdef, app->param(1));
                        }
                    }
                    return t;
                });
                lit = simplify_mbp_term(th, nl);
            }
            if (changed) normalize_array_row(th, meval, lits, elim_set, false);
        }
    }
}

void eliminate_all_vars(Theory& th,
                        MbpEval& meval,
                        std::vector<Term*>& cur,
                        std::vector<Term*> elim_vars) {
    if (elim_vars.empty()) return;

    std::vector<Term*> dt_elims, arr_elims, bv_elims, real_elims, int_elims, bool_elims, uninterp_elims;
    TermSet all_elims;

    auto route_var = [&](Term* v) {
        if (!v || !all_elims.insert(v).second) return;
        Sort* rs = v->sort()->real_sort();
        if (rs->is_datatype_sort()) dt_elims.push_back(v);
        else if (rs->is_array_sort()) arr_elims.push_back(v);
        else if (rs->is_bitvec_sort()) bv_elims.push_back(v);
        else if (rs->is_real_sort()) real_elims.push_back(v);
        else if (rs->is_int_sort()) int_elims.push_back(v);
        else if (rs->is_bool_sort()) bool_elims.push_back(v);
        else uninterp_elims.push_back(v);
    };
    for (Term* v : elim_vars) route_var(v);

    // Pre-pass: exact equality substitution across ALL sorts before theory projection.
    const bool had_arr_elim = !arr_elims.empty();
    const bool had_dt_elim = !dt_elims.empty();
    normalize_cube_for_elim(th, meval, cur, all_elims);
    apply_exact_eq_substitutions(th, cur, all_elims);
    if (had_arr_elim) {
        normalize_array_row(th, meval, cur, all_elims, true);
        apply_exact_eq_substitutions(th, cur, all_elims);
    }
    if (had_dt_elim) {
        (void)decompose_dt_eqs(th, meval, cur, all_elims);
        apply_exact_eq_substitutions(th, cur, all_elims);
    }

    auto prune_eliminated = [&](std::vector<Term*>& vec) {
        vec.erase(std::remove_if(vec.begin(), vec.end(),
                                 [&](Term* v) { return !all_elims.count(v); }),
                  vec.end());
    };
    prune_eliminated(dt_elims);
    prune_eliminated(arr_elims);
    prune_eliminated(bv_elims);
    prune_eliminated(real_elims);
    prune_eliminated(int_elims);
    prune_eliminated(bool_elims);
    prune_eliminated(uninterp_elims);

    // Helper: eliminate Bool variables eagerly (true/false never leak aux symbols).
    auto elim_bools = [&]() {
        if (bool_elims.empty()) return;
        TermSet bset(bool_elims.begin(), bool_elims.end());
        apply_exact_eq_substitutions(th, cur, bset);
        TermMap bsub;
        for (Term* v : bool_elims) {
            if (bset.count(v)) bsub[v] = meval.eval(v);
            all_elims.erase(v);
        }
        if (!bsub.empty()) {
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, bsub));
            dedup_and_clean_lits(th, cur);
        }
        bool_elims.clear();
    };
    elim_bools();

    // Stages 1 & 2: DT <-> Array fixpoint loop (handles nested DT-of-Array-of-DT!).
    for (int iter = 0; iter < 16 && (!dt_elims.empty() || !arr_elims.empty()); ++iter) {
        if (!dt_elims.empty()) {
            std::vector<Term*> next;
            std::vector<Term*> fresh_vars;
            TermMap fresh_vals = meval.fresh_vals();
            if (project_dt_cube(th, meval.as_fn(), cur, dt_elims, next, &fresh_vars, &fresh_vals)) {
                cur.swap(next);
                for (Term* v : dt_elims) all_elims.erase(v);
                dt_elims.clear();
                for (Term* fv : fresh_vars) {
                    if (auto it = fresh_vals.find(fv); it != fresh_vals.end()) meval.set_fresh(fv, it->second);
                    route_var(fv);
                }
            } else {
                TermMap sub;
                for (Term* v : dt_elims) {
                    sub[v] = meval.eval(v);
                    all_elims.erase(v);
                }
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
                dt_elims.clear();
            }
            elim_bools();
        }
        if (!arr_elims.empty()) {
            std::vector<Term*> next;
            std::vector<Term*> fresh_vars;
            TermMap fresh_vals = meval.fresh_vals();
            if (project_array_cube(th, meval.as_fn(), cur, arr_elims, next, &fresh_vars, &fresh_vals)) {
                cur.swap(next);
                for (Term* v : arr_elims) all_elims.erase(v);
                arr_elims.clear();
                for (Term* fv : fresh_vars) {
                    if (auto it = fresh_vals.find(fv); it != fresh_vals.end()) meval.set_fresh(fv, it->second);
                    route_var(fv);
                }
            } else {
                TermMap sub;
                for (Term* v : arr_elims) {
                    sub[v] = meval.eval(v);
                    all_elims.erase(v);
                }
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
                arr_elims.clear();
            }
            elim_bools();
        }
        if (!all_elims.empty()) {
            apply_exact_eq_substitutions(th, cur, all_elims);
            prune_eliminated(dt_elims);
            prune_eliminated(arr_elims);
            prune_eliminated(bv_elims);
            prune_eliminated(real_elims);
            prune_eliminated(int_elims);
            prune_eliminated(bool_elims);
            prune_eliminated(uninterp_elims);
        }
    }

    // Store-on-keep-array-with-elim-index normalization BEFORE BV/Real/Int stages!
    if (!all_elims.empty()) {
        normalize_kept_array_stores(th, meval, cur, all_elims);
        apply_exact_eq_substitutions(th, cur, all_elims);
        prune_eliminated(bv_elims);
        prune_eliminated(real_elims);
        prune_eliminated(int_elims);
        prune_eliminated(bool_elims);
        prune_eliminated(uninterp_elims);
        elim_bools();
    }

    // Stage 3: BitVec MBP
    if (!bv_elims.empty()) {
        std::vector<Term*> next;
        if (project_bv_cube(th, meval.as_fn(), cur, bv_elims, next)) {
            cur.swap(next);
        } else {
            TermMap sub;
            for (Term* v : bv_elims) sub[v] = meval.eval(v);
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
            dedup_and_clean_lits(th, cur);
        }
        for (Term* v : bv_elims) all_elims.erase(v);
        bv_elims.clear();
    }

    // Exact equality re-pass before arithmetic (fresh vars from DT/Array often have `f = expr`).
    if (!real_elims.empty() || !int_elims.empty()) {
        normalize_cube_for_elim(th, meval, cur, all_elims);
        apply_exact_eq_substitutions(th, cur, all_elims);
        prune_eliminated(real_elims);
        prune_eliminated(int_elims);
        prune_eliminated(uninterp_elims);
    }

    // Stage 4: LRA MBP (with per-variable fallback for vars trapped in non-arithmetic terms).
    if (!real_elims.empty()) {
        EvalFn efn = meval.as_fn();
        std::vector<Term*> clean_reals;
        TermMap trapped_sub;
        for (Term* v : real_elims) {
            if (var_is_linear_in_cube(v, cur, efn, false)) clean_reals.push_back(v);
            else trapped_sub[v] = meval.eval(v);
        }
        if (!trapped_sub.empty()) {
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, trapped_sub));
            dedup_and_clean_lits(th, cur);
        }
        if (!clean_reals.empty()) {
            std::vector<Term*> next;
            if (project_lra_cube(th, efn, cur, clean_reals, next)) {
                cur.swap(next);
            } else {
                TermMap sub;
                for (Term* v : clean_reals) sub[v] = meval.eval(v);
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
            }
        }
        for (Term* v : real_elims) all_elims.erase(v);
        real_elims.clear();
    }

    // Stage 5: LIA MBP (with per-variable fallback for vars trapped in select/UF/nonlinear).
    if (!int_elims.empty()) {
        EvalFn efn = meval.as_fn();
        std::vector<Term*> clean_ints;
        TermMap trapped_sub;
        for (Term* v : int_elims) {
            if (var_is_linear_in_cube(v, cur, efn, true)) clean_ints.push_back(v);
            else trapped_sub[v] = meval.eval(v);
        }
        if (!trapped_sub.empty()) {
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, trapped_sub));
            dedup_and_clean_lits(th, cur);
        }
        if (!clean_ints.empty()) {
            std::vector<Term*> next;
            if (project_lia_cube(th, efn, cur, clean_ints, next)) {
                cur.swap(next);
            } else {
                TermMap sub;
                for (Term* v : clean_ints) sub[v] = meval.eval(v);
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                dedup_and_clean_lits(th, cur);
            }
        }
        for (Term* v : int_elims) all_elims.erase(v);
        int_elims.clear();
    }

    // Stage 6: Deferred uninterpreted-sort elimination (after BV/LRA/LIA so fresh diff-witness
    // index variables whose element values were already projected away disappear cleanly!).
    if (!uninterp_elims.empty()) {
        TermSet uset(uninterp_elims.begin(), uninterp_elims.end());
        apply_exact_eq_substitutions(th, cur, uset);
        for (Term* v : uninterp_elims) {
            if (!uset.count(v)) { all_elims.erase(v); continue; }
            bool present = false;
            for (Term* l : cur) {
                if (contains_term(l, v)) { present = true; break; }
            }
            if (!present) { all_elims.erase(v); continue; }

            Term* repl = meval.eval(v);
            // Avoid leaking synthetic model values when an existing kept term of the same sort
            // satisfies all literals mentioning `v` under `meval`!
            if (repl && repl->is_application() && repl->as_app()->function()->is_model_value()) {
                Sort* vs = v->sort()->real_sort();
                TermSet vis;
                std::vector<Term*> stk(cur.begin(), cur.end());
                std::vector<Term*> kept_cands;
                while (!stk.empty()) {
                    Term* t = strip_ann(stk.back());
                    stk.pop_back();
                    if (!t || !vis.insert(t).second) continue;
                    if (t->sort()->real_sort()->equals_sort(vs) && !contains_any(t, all_elims) &&
                        !(t->is_application() && t->as_app()->function()->is_model_value())) {
                        kept_cands.push_back(t);
                    }
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                    }
                }
                for (Term* cand : kept_cands) {
                    TermMap csub{{v, cand}};
                    bool all_sat = true;
                    for (Term* l : cur) {
                        if (!contains_term(l, v)) continue;
                        if (!meval.eval_bool(subst_ground_terms(th, l, csub))) {
                            all_sat = false;
                            break;
                        }
                    }
                    if (all_sat) { repl = cand; break; }
                }
            }
            TermMap vsub{{v, repl}};
            for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, vsub));
            dedup_and_clean_lits(th, cur);
            all_elims.erase(v);
        }
        uninterp_elims.clear();
    }

    // Final safety guarantee: ensure NO eliminated or fresh variable leaks into `cur`.
    TermMap leak_sub;
    for (Term* v : elim_vars) {
        for (Term* l : cur) {
            if (contains_term(l, v)) { leak_sub[v] = meval.eval(v); break; }
        }
    }
    for (const auto& [fv, fval] : meval.fresh_vals()) {
        for (Term* l : cur) {
            if (contains_term(l, fv)) { leak_sub[fv] = fval; break; }
        }
    }
    if (!leak_sub.empty()) {
        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, leak_sub));
    }
    dedup_and_clean_lits(th, cur);
}

Term* project_cube_lits(Theory& th,
                        const EvalFn& eval_fn,
                        const std::vector<Term*>& cube,
                        std::span<Term* const> elim_vars) {
    MbpEval meval(th, eval_fn);
    std::vector<Term*> cur = cube;
    std::vector<Term*> ev(elim_vars.begin(), elim_vars.end());
    eliminate_all_vars(th, meval, cur, std::move(ev));
    return mk_and_list(th, cur);
}

Term* gen_wide(Theory& th,
               const EvalFn& eval_fn,
               std::span<Term* const> formulas,
               std::span<Term* const> elim_vars,
               uint32_t cube_budget) {
    // Genuine recursive disjunctive implicant-cube enumeration with cube blocking
    // and diversity-guided branch ordering up to `cube_budget`.
    MbpEval meval(th, eval_fn);
    EvalFn efn = meval.as_fn();

    std::vector<std::pair<Term*, bool>> init_tasks;
    init_tasks.reserve(formulas.size());
    for (Term* f : formulas) {
        if (!f) continue;
        Term* uf = strip_ann(formula_unlet(f));
        if (!eval_bool(th, efn, uf)) return th.false_term();
        init_tasks.emplace_back(uf, true);
    }

    const uint32_t limit = cube_budget == 0 ? 64u : cube_budget;
    std::vector<std::vector<Term*>> blocked_cubes;
    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> lit_freq;
    std::vector<Term*> disj_projs;
    TermSet seen_projs;

    auto is_subsumed_by_blocked = [&](const TermSet& cur_set) -> bool {
        for (const auto& b : blocked_cubes) {
            if (b.size() > cur_set.size()) continue;
            bool all_in = true;
            for (Term* bl : b) {
                if (!cur_set.count(bl)) { all_in = false; break; }
            }
            if (all_in) return true;
        }
        return false;
    };

    auto branch_score = [&](Term* t, bool pol) -> uint32_t {
        Term* s = strip_ann(t);
        while (is_bool_op(s, smtlib::NOT) && s->as_app()->num_params() == 1) {
            pol = !pol;
            s = strip_ann(s->as_app()->param(0));
        }
        Term* lit = pol ? s : th.mk_not(s);
        auto it = lit_freq.find(lit);
        return it == lit_freq.end() ? 0u : it->second;
    };

    for (uint32_t iter = 0; iter < limit; ++iter) {
        std::vector<Term*> found_cube;
        TermSet cur_set;
        std::vector<Term*> cur_lits;
        uint32_t node_budget = 4096;

        auto search = [&](auto&& self, std::vector<std::pair<Term*, bool>> tasks) -> bool {
            if (node_budget == 0) return false;
            --node_budget;

            while (!tasks.empty()) {
                auto [raw, pol] = tasks.back();
                tasks.pop_back();
                Term* t = strip_ann(raw);
                if (!t) continue;
                if (t->is_let()) t = strip_ann(formula_unlet(t));
                while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
                    pol = !pol;
                    t = strip_ann(t->as_app()->param(0));
                    if (t && t->is_let()) t = strip_ann(formula_unlet(t));
                }
                if (t == th.true_term() || t == th.false_term()) continue;

                if (t->is_application()) {
                    auto* app = t->as_app();
                    std::string_view nm = app->function()->name();
                    auto ps = app->parameters();

                    if ((nm == smtlib::AND && pol) || (nm == smtlib::OR && !pol)) {
                        for (size_t i = ps.size(); i-- > 0;) tasks.emplace_back(ps[i], pol);
                        continue;
                    }
                    if ((nm == smtlib::OR && pol) || (nm == smtlib::AND && !pol)) {
                        std::vector<std::pair<Term*, bool>> cands;
                        for (Term* p : ps) {
                            if (eval_bool(th, efn, p) == pol) cands.emplace_back(p, pol);
                        }
                        if (cands.empty()) return false;
                        std::stable_sort(cands.begin(), cands.end(), [&](const auto& a, const auto& b) {
                            return branch_score(a.first, a.second) < branch_score(b.first, b.second);
                        });
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::IMPLIES && ps.size() >= 2) {
                        if (!pol) {
                            tasks.emplace_back(ps.back(), false);
                            for (size_t i = ps.size() - 1; i-- > 0;) tasks.emplace_back(ps[i], true);
                            continue;
                        }
                        std::vector<std::pair<Term*, bool>> cands;
                        for (size_t i = 0; i + 1 < ps.size(); ++i) {
                            if (!eval_bool(th, efn, ps[i])) cands.emplace_back(ps[i], false);
                        }
                        if (eval_bool(th, efn, ps.back())) cands.emplace_back(ps.back(), true);
                        if (cands.empty()) return false;
                        std::stable_sort(cands.begin(), cands.end(), [&](const auto& a, const auto& b) {
                            return branch_score(a.first, a.second) < branch_score(b.first, b.second);
                        });
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::ITE && ps.size() == 3) {
                        bool cval = eval_bool(th, efn, ps[0]);
                        bool both_match = (eval_bool(th, efn, ps[1]) == pol) &&
                                          (eval_bool(th, efn, ps[2]) == pol);
                        if (!both_match) {
                            tasks.emplace_back(cval ? ps[1] : ps[2], pol);
                            tasks.emplace_back(ps[0], cval);
                            continue;
                        }
                        // Try active branch first, then condition-free `t /\ e` branch!
                        for (int mode = 0; mode < 2; ++mode) {
                            auto next_tasks = tasks;
                            if (mode == 0) {
                                next_tasks.emplace_back(cval ? ps[1] : ps[2], pol);
                                next_tasks.emplace_back(ps[0], cval);
                            } else {
                                next_tasks.emplace_back(ps[2], pol);
                                next_tasks.emplace_back(ps[1], pol);
                            }
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
                        Term* p0 = strip_ann(ps[0]);
                        Term* p1 = strip_ann(ps[1]);
                        if (!is_bare_bool_sym(th, p0) || !is_bare_bool_sym(th, p1)) {
                            tasks.emplace_back(p1, eval_bool(th, efn, p1));
                            tasks.emplace_back(p0, eval_bool(th, efn, p0));
                            continue;
                        }
                    }
                    if (nm == smtlib::XOR && ps.size() >= 2 && ps[0]->sort()->is_bool_sort()) {
                        for (size_t i = ps.size(); i-- > 0;) {
                            tasks.emplace_back(ps[i], eval_bool(th, efn, ps[i]));
                        }
                        continue;
                    }
                    if (nm == smtlib::EQUALS && ps.size() > 2) {
                        if (pol) {
                            for (size_t i = ps.size() - 1; i-- > 0;) {
                                tasks.emplace_back(th.mk_eq(ps[i], ps[i + 1]), true);
                            }
                            continue;
                        }
                        std::vector<std::pair<Term*, bool>> cands;
                        for (size_t i = 0; i + 1 < ps.size(); ++i) {
                            Term* eqi = th.mk_eq(ps[i], ps[i + 1]);
                            if (!eval_bool(th, efn, eqi)) cands.emplace_back(eqi, false);
                        }
                        if (cands.empty()) return false;
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                    if (nm == smtlib::DISTINCT && ps.size() >= 2) {
                        if (pol) {
                            for (size_t i = 0; i < ps.size(); ++i) {
                                for (size_t j = i + 1; j < ps.size(); ++j) {
                                    tasks.emplace_back(th.mk_eq(ps[i], ps[j]), false);
                                }
                            }
                            continue;
                        }
                        std::vector<std::pair<Term*, bool>> cands;
                        for (size_t i = 0; i < ps.size(); ++i) {
                            for (size_t j = i + 1; j < ps.size(); ++j) {
                                Term* eq = th.mk_eq(ps[i], ps[j]);
                                if (eval_bool(th, efn, eq)) cands.emplace_back(eq, true);
                            }
                        }
                        if (cands.empty()) return false;
                        for (const auto& br : cands) {
                            auto next_tasks = tasks;
                            next_tasks.push_back(br);
                            size_t saved_sz = cur_lits.size();
                            if (self(self, std::move(next_tasks))) return true;
                            while (cur_lits.size() > saved_sz) {
                                cur_set.erase(cur_lits.back());
                                cur_lits.pop_back();
                            }
                            if (node_budget == 0) return false;
                        }
                        return false;
                    }
                }

                // Atomic literal leaf
                Term* lit = pol ? t : th.mk_not(t);
                if (cur_set.insert(lit).second) {
                    cur_lits.push_back(lit);
                    if (is_subsumed_by_blocked(cur_set)) return false;
                }
            }

            if (is_subsumed_by_blocked(cur_set)) return false;
            found_cube = cur_lits;
            return true;
        };

        if (!search(search, init_tasks)) break;
        std::vector<Term*> sorted_c = found_cube;
        std::sort(sorted_c.begin(), sorted_c.end());
        blocked_cubes.push_back(std::move(sorted_c));
        for (Term* l : found_cube) ++lit_freq[l];

        Term* p = project_cube_lits(th, eval_fn, found_cube, elim_vars);
        if (p == th.true_term()) return th.true_term();
        if (p && p != th.false_term() && seen_projs.insert(p).second) {
            disj_projs.push_back(p);
        }
    }

    if (disj_projs.empty()) {
        std::vector<Term*> fallback_cube;
        if (!collect_implicant_cube(th, efn, formulas, fallback_cube)) return th.false_term();
        return project_cube_lits(th, eval_fn, fallback_cube, elim_vars);
    }
    return mk_or_list(th, disj_projs);
}

} // namespace

Term* generalize_model(Theory& th,
                       const EvalFn& eval_fn,
                       std::span<Term* const> formulas,
                       std::span<Term* const> elim_vars,
                       GenMode mode,
                       uint32_t cube_budget) {
    if (formulas.empty()) return th.true_term();
    if (elim_vars.empty()) {
        std::vector<Term*> fs(formulas.begin(), formulas.end());
        return mk_and_list(th, fs);
    }

    if (mode == GenMode::SUBST) {
        MbpEval meval(th, eval_fn);
        TermMap sub;
        for (Term* v : elim_vars) sub[v] = meval.eval(v);
        std::vector<Term*> res;
        res.reserve(formulas.size());
        for (Term* f : formulas) res.push_back(subst_ground_terms(th, f, sub));
        return mk_and_list(th, res);
    }

    bool has_mbp_sort = false;
    for (Term* v : elim_vars) {
        Sort* rs = v->sort()->real_sort();
        if (rs->is_numeric_sort() || rs->is_array_sort() || rs->is_datatype_sort() || rs->is_bitvec_sort()) {
            has_mbp_sort = true;
            break;
        }
    }
    if (mode == GenMode::DEFAULT && !has_mbp_sort) {
        return generalize_model(th, eval_fn, formulas, elim_vars, GenMode::SUBST, cube_budget);
    }
    if (mode == GenMode::PROJ_WIDE) {
        return gen_wide(th, eval_fn, formulas, elim_vars, cube_budget);
    }

    MbpEval meval(th, eval_fn);
    std::vector<Term*> cube;
    if (!collect_implicant_cube(th, meval.as_fn(), formulas, cube)) {
        return th.false_term();
    }
    return project_cube_lits(th, eval_fn, cube, elim_vars);
}

} // namespace helix::mbp
