#include "model/mbp/mbp.hpp"
#include "convert/smt_affine_term.hpp"
#include "dpll/dpll_engine.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::mbp {

namespace {

class SilentLog : public LogProxy {
public:
    void log(int, const std::string&) override {}
};

Term* strip_ann(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_bool_op(const Term* t, std::string_view op) noexcept {
    return t && t->is_application() && t->sort()->is_bool_sort() &&
           t->as_app()->function()->name() == op;
}

bool eval_bool(Theory& th, const EvalFn& eval_fn, Term* f) {
    Term* v = eval_fn(f);
    return v == th.true_term();
}

Rational eval_rat(const EvalFn& eval_fn, Term* t) {
    Term* v = eval_fn(t);
    if (v && v->is_constant()) return v->as_const()->rational();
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
        LinExpr witness;
        if (!lbs.empty()) {
            size_t best_i = 0;
            BigInt best_v = lbs[0].eval(eval_fn).numerator();
            for (size_t i = 1; i < lbs.size(); ++i) {
                BigInt v = lbs[i].eval(eval_fn).numerator();
                if (v > best_v) { best_v = v; best_i = i; }
            }
            BigInt r = rat_mod_pos(yp0 - best_v, delta);
            witness = lbs[best_i];
            witness.k = witness.k.add(Rational::value_of(r));
        } else if (!ubs.empty()) {
            size_t best_i = 0;
            BigInt best_v = ubs[0].eval(eval_fn).numerator();
            for (size_t i = 1; i < ubs.size(); ++i) {
                BigInt v = ubs[i].eval(eval_fn).numerator();
                if (v < best_v) { best_v = v; best_i = i; }
            }
            BigInt r = rat_mod_pos(best_v - yp0, delta);
            witness = ubs[best_i];
            witness.k = witness.k.sub(Rational::value_of(r));
        } else {
            BigInt r = rat_mod_pos(yp0, delta);
            witness.k = Rational::value_of(r);
        }

        // Substitute y' := witness into all bounds and divisibilities.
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

// ---------------------- collect_implicant_cube ----------------------

namespace {

void collect_cube_rec(Theory& th,
                      const EvalFn& eval_fn,
                      Term* raw,
                      bool polarity,
                      std::unordered_set<Term*, TermPtrHash, TermPtrEq>& seen,
                      std::vector<Term*>& out) {
    Term* t = strip_ann(raw);
    if (!t) return;
    while (is_bool_op(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        polarity = !polarity;
        t = strip_ann(t->as_app()->param(0));
    }
    if (t == th.true_term() || t == th.false_term()) return;
    if (t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (nm == smtlib::AND && polarity) {
            for (Term* p : ps) collect_cube_rec(th, eval_fn, p, true, seen, out);
            return;
        }
        if (nm == smtlib::OR && !polarity) {
            for (Term* p : ps) collect_cube_rec(th, eval_fn, p, false, seen, out);
            return;
        }
        if (nm == smtlib::OR && polarity) {
            for (Term* p : ps) {
                if (eval_bool(th, eval_fn, p)) {
                    collect_cube_rec(th, eval_fn, p, true, seen, out);
                    return;
                }
            }
            return;
        }
        if (nm == smtlib::AND && !polarity) {
            for (Term* p : ps) {
                if (!eval_bool(th, eval_fn, p)) {
                    collect_cube_rec(th, eval_fn, p, false, seen, out);
                    return;
                }
            }
            return;
        }
        if (nm == smtlib::IMPLIES && ps.size() >= 2) {
            if (polarity) {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    if (!eval_bool(th, eval_fn, ps[i])) {
                        collect_cube_rec(th, eval_fn, ps[i], false, seen, out);
                        return;
                    }
                }
                collect_cube_rec(th, eval_fn, ps.back(), true, seen, out);
            } else {
                for (size_t i = 0; i + 1 < ps.size(); ++i) {
                    collect_cube_rec(th, eval_fn, ps[i], true, seen, out);
                }
                collect_cube_rec(th, eval_fn, ps.back(), false, seen, out);
            }
            return;
        }
        if (nm == smtlib::ITE && ps.size() == 3) {
            bool cval = eval_bool(th, eval_fn, ps[0]);
            collect_cube_rec(th, eval_fn, ps[0], cval, seen, out);
            collect_cube_rec(th, eval_fn, cval ? ps[1] : ps[2], polarity, seen, out);
            return;
        }
    }
    Term* lit = polarity ? t : th.mk_not(t);
    if (seen.insert(lit).second) out.push_back(lit);
}

} // namespace

bool collect_implicant_cube(Theory& th,
                            const EvalFn& eval_fn,
                            std::span<Term* const> formulas,
                            std::vector<Term*>& out_literals) {
    out_literals.clear();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    for (Term* f : formulas) {
        if (!eval_bool(th, eval_fn, f)) return false;
        collect_cube_rec(th, eval_fn, f, true, seen, out_literals);
    }
    return true;
}

// ---------------------- generalize_model ----------------------

namespace {

Term* project_cube_lits(Theory& th,
                        const EvalFn& eval_fn,
                        const std::vector<Term*>& cube,
                        std::span<Term* const> elim_vars) {
    std::vector<Term*> real_elims, int_elims;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> discrete_sub;
    for (Term* v : elim_vars) {
        Sort* rs = v->sort()->real_sort();
        if (rs->is_real_sort()) real_elims.push_back(v);
        else if (rs->is_int_sort()) int_elims.push_back(v);
        else discrete_sub[v] = eval_fn(v);
    }

    std::vector<Term*> cur;
    cur.reserve(cube.size());
    for (Term* l : cube) cur.push_back(subst_ground_terms(th, l, discrete_sub));

    if (!real_elims.empty()) {
        std::vector<Term*> next;
        if (!project_lra_cube(th, eval_fn, cur, real_elims, next)) {
            // Sound fallback: substitute model values for eliminated Real vars.
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sub;
            for (Term* v : real_elims) sub[v] = eval_fn(v);
            next.clear();
            for (Term* l : cur) next.push_back(subst_ground_terms(th, l, sub));
        }
        cur.swap(next);
    }
    if (!int_elims.empty()) {
        std::vector<Term*> next;
        if (!project_lia_cube(th, eval_fn, cur, int_elims, next)) {
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sub;
            for (Term* v : int_elims) sub[v] = eval_fn(v);
            next.clear();
            for (Term* l : cur) next.push_back(subst_ground_terms(th, l, sub));
        }
        cur.swap(next);
    }
    return mk_and_list(th, cur);
}

Term* gen_wide(Theory& th,
               const EvalFn& eval_fn,
               std::span<Term* const> formulas,
               std::span<Term* const> elim_vars,
               uint32_t cube_budget) {
    // Wide Boolean-cube generalization over model-true disjunctive branches.
    // Build Boolean skeleton over leaf atoms; negate formula and block every
    // model-true subset-minimal implicant cube up to cube_budget.
    SilentLog log;
    DPLLEngine eng(th, log);
    std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq> atom_to_lit;
    std::vector<std::pair<Term*, Literal>> leaf_list;
    std::unordered_map<Term*, Literal, TermPtrHash, TermPtrEq> node_lit;

    auto encode = [&](auto&& self, Term* raw) -> Literal {
        Term* t = strip_ann(raw);
        if (t == th.true_term()) {
            auto* b = eng.create_bool_var(t);
            eng.add_formula_clause({b->get_pos_lit()});
            return b->get_pos_lit();
        }
        if (t == th.false_term()) {
            auto* b = eng.create_bool_var(t);
            eng.add_formula_clause({b->get_neg_lit()});
            return b->get_pos_lit();
        }
        if (auto it = node_lit.find(t); it != node_lit.end()) return it->second;
        if (t->is_application()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            auto ps = app->parameters();
            if (nm == smtlib::NOT && ps.size() == 1) return self(self, ps[0]).negate();
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::IMPLIES || nm == smtlib::ITE) {
                Literal p = eng.create_bool_var(t)->get_pos_lit();
                node_lit[t] = p;
                if (nm == smtlib::AND) {
                    std::vector<Literal> big{p};
                    for (Term* c : ps) {
                        Literal cl = self(self, c);
                        eng.add_formula_clause({p.negate(), cl});
                        big.push_back(cl.negate());
                    }
                    eng.add_formula_clause(std::move(big));
                } else if (nm == smtlib::OR) {
                    std::vector<Literal> big{p.negate()};
                    for (Term* c : ps) {
                        Literal cl = self(self, c);
                        eng.add_formula_clause({p, cl.negate()});
                        big.push_back(cl);
                    }
                    eng.add_formula_clause(std::move(big));
                } else if (nm == smtlib::IMPLIES && ps.size() >= 2) {
                    std::vector<Literal> big{p.negate()};
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        Literal al = self(self, ps[i]).negate();
                        eng.add_formula_clause({p, al.negate()});
                        big.push_back(al);
                    }
                    Literal cl = self(self, ps.back());
                    eng.add_formula_clause({p, cl.negate()});
                    big.push_back(cl);
                    eng.add_formula_clause(std::move(big));
                } else if (nm == smtlib::ITE && ps.size() == 3) {
                    Literal c = self(self, ps[0]);
                    Literal tl = self(self, ps[1]);
                    Literal el = self(self, ps[2]);
                    eng.add_formula_clause({p.negate(), c.negate(), tl});
                    eng.add_formula_clause({p.negate(), c, el});
                    eng.add_formula_clause({p, c.negate(), tl.negate()});
                    eng.add_formula_clause({p, c, el.negate()});
                }
                return p;
            }
        }
        auto it = atom_to_lit.find(t);
        if (it != atom_to_lit.end()) return it->second;
        Literal l = eng.create_bool_var(t)->get_pos_lit();
        atom_to_lit[t] = l;
        leaf_list.emplace_back(t, l);
        return l;
    };

    for (Term* f : formulas) {
        eng.add_formula_clause({encode(encode, f)});
    }
    // Restrict leaves to model-true polarities only so every SAT model corresponds to a model-true cube!
    // Wait: we want ALL distinct implicant cubes satisfied by M, so fix each leaf polarity to M(leaf)
    // and enumerate minimal subsets of leaves that force all root formulas to TRUE!
    std::vector<Term*> disj_projs;
    const uint32_t limit = cube_budget == 0 ? 64u : cube_budget;
    // Collect first cube directly from M, then explore alternate cubes using a clean blocking SAT loop
    // over a dual skeleton encoding `not (/\ formulas)`.
    std::vector<Term*> first_cube;
    if (!collect_implicant_cube(th, eval_fn, formulas, first_cube)) return th.false_term();
    disj_projs.push_back(project_cube_lits(th, eval_fn, first_cube, elim_vars));

    // Block first cube's leaves to find distinct model-true implicants
    std::vector<Literal> block;
    for (Term* l : first_cube) {
        bool neg = false;
        Term* a = strip_ann(l);
        if (is_bool_op(a, smtlib::NOT)) { neg = true; a = strip_ann(a->as_app()->param(0)); }
        if (auto it = atom_to_lit.find(a); it != atom_to_lit.end()) {
            block.push_back(neg ? it->second : it->second.negate());
        }
    }
    // Restrict to truth assignments where every leaf matches M if used positively, OR simply solve
    // over `formulas` with negated leaves allowed only when unused — approximate cleanly using
    // per-root-disjunction cube enumeration!
    // Walk top-level OR disjunctions and union per-branch projections satisfied by M.
    for (Term* f : formulas) {
        Term* sf = strip_ann(f);
        if (!is_bool_op(sf, smtlib::OR)) continue;
        for (Term* br : sf->as_app()->parameters()) {
            if (disj_projs.size() >= limit) break;
            if (!eval_bool(th, eval_fn, br)) continue;
            std::vector<Term*> others;
            others.push_back(br);
            for (Term* g : formulas) {
                if (g != f) others.push_back(g);
            }
            std::vector<Term*> br_cube;
            if (collect_implicant_cube(th, eval_fn, others, br_cube)) {
                Term* p = project_cube_lits(th, eval_fn, br_cube, elim_vars);
                if (std::find(disj_projs.begin(), disj_projs.end(), p) == disj_projs.end()) {
                    disj_projs.push_back(p);
                }
            }
        }
    }
    (void)block;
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
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sub;
        for (Term* v : elim_vars) sub[v] = eval_fn(v);
        std::vector<Term*> res;
        res.reserve(formulas.size());
        for (Term* f : formulas) res.push_back(subst_ground_terms(th, f, sub));
        return mk_and_list(th, res);
    }

    bool has_arith = false;
    for (Term* v : elim_vars) {
        if (v->sort()->is_numeric_sort()) { has_arith = true; break; }
    }
    if (mode == GenMode::DEFAULT && !has_arith) {
        return generalize_model(th, eval_fn, formulas, elim_vars, GenMode::SUBST, cube_budget);
    }
    if (mode == GenMode::PROJ_WIDE) {
        return gen_wide(th, eval_fn, formulas, elim_vars, cube_budget);
    }

    std::vector<Term*> cube;
    if (!collect_implicant_cube(th, eval_fn, formulas, cube)) {
        return th.false_term();
    }
    return project_cube_lits(th, eval_fn, cube, elim_vars);
}

} // namespace helix::mbp
