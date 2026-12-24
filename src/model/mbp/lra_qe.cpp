#include "model/mbp/lra_qe.hpp"
#include "logic/bigint.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <map>
#include <unordered_map>
#include <unordered_set>

namespace helix::mbp {

namespace {

using TermSet = std::unordered_set<Term*, TermPtrHash, TermPtrEq>;
using TermMap = std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>;

Term* strip_ann(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_bool_app(const Term* t, std::string_view op) noexcept {
    return t && t->is_application() && t->sort()->is_bool_sort() &&
           t->as_app()->function()->name() == op;
}

bool contains_any_term(Term* root, const TermSet& targets) {
    if (!root || targets.empty()) return false;
    TermSet vis;
    std::vector<Term*> stk{root};
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t) continue;
        if (targets.count(t)) return true;
        if (!vis.insert(t).second) continue;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_quantified()) {
            stk.push_back(t->as_quant()->subformula());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }
    return false;
}

Term* mk_and_simp(Theory& th, const std::vector<Term*>& items) {
    std::vector<Term*> flat;
    TermSet seen;
    for (Term* raw : items) {
        Term* t = strip_ann(raw);
        if (!t || t == th.true_term()) continue;
        if (t == th.false_term()) return th.false_term();
        if (is_bool_app(t, smtlib::AND)) {
            for (Term* p : t->as_app()->parameters()) {
                Term* sp = strip_ann(p);
                if (sp == th.false_term()) return th.false_term();
                if (sp != th.true_term() && seen.insert(sp).second) flat.push_back(sp);
            }
        } else if (seen.insert(t).second) {
            flat.push_back(t);
        }
    }
    if (flat.empty()) return th.true_term();
    if (flat.size() == 1) return flat[0];
    return th.mk_and(flat);
}

Term* mk_or_simp(Theory& th, const std::vector<Term*>& items) {
    std::vector<Term*> flat;
    TermSet seen;
    for (Term* raw : items) {
        Term* t = strip_ann(raw);
        if (!t || t == th.false_term()) continue;
        if (t == th.true_term()) return th.true_term();
        if (is_bool_app(t, smtlib::OR)) {
            for (Term* p : t->as_app()->parameters()) {
                Term* sp = strip_ann(p);
                if (sp == th.true_term()) return th.true_term();
                if (sp != th.false_term() && seen.insert(sp).second) flat.push_back(sp);
            }
        } else if (seen.insert(t).second) {
            flat.push_back(t);
        }
    }
    if (flat.empty()) return th.false_term();
    if (flat.size() == 1) return flat[0];
    return th.mk_or(flat);
}

Term* mk_not_simp(Theory& th, Term* raw) {
    Term* t = strip_ann(raw);
    if (!t) return t;
    if (t == th.true_term()) return th.false_term();
    if (t == th.false_term()) return th.true_term();
    if (is_bool_app(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        return strip_ann(t->as_app()->param(0));
    }
    return th.mk_not(t);
}

Term* subst_terms_map(Theory& th, Term* root, const TermMap& map) {
    if (!root || map.empty()) return root;
    TermMap memo;
    auto rec = [&](auto&& self, Term* t) -> Term* {
        if (!t) return t;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        if (auto mt = map.find(t); mt != map.end()) {
            memo[t] = mt->second;
            return mt->second;
        }
        if (t->is_constant() || t->is_variable() || t->is_match()) {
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
            nvs.reserve(lt->values().size());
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
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            Term* ns = self(self, q->subformula());
            Term* res = (ns != q->subformula())
                ? th.quantified_formula(q->quantifier(), q->variables(), ns)
                : t;
            memo[t] = res;
            return res;
        }
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->num_params() == 0) {
                memo[t] = t;
                return t;
            }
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

// Sparse linear expression over Real terms: sum c_i * t_i + k.
struct QLin {
    std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> coeffs;
    Rational k = Rational::zero();

    Rational coeff_of(Term* v) const {
        auto it = coeffs.find(v);
        return it == coeffs.end() ? Rational::zero() : it->second;
    }

    bool is_const() const noexcept { return coeffs.empty(); }

    void clear() {
        coeffs.clear();
        k = Rational::zero();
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

    void add_scaled(const QLin& o, const Rational& s) {
        if (s.is_zero()) return;
        k = k.add(o.k.mul(s));
        for (const auto& [v, c] : o.coeffs) add_term(v, c.mul(s));
    }

    void scale(const Rational& s) {
        if (s.is_zero()) {
            clear();
            return;
        }
        k = k.mul(s);
        for (auto& [_, c] : coeffs) c = c.mul(s);
    }

    void negate() { scale(Rational::mone()); }

    void substitute(Term* v, const QLin& rhs) {
        auto it = coeffs.find(v);
        if (it == coeffs.end()) return;
        Rational cv = it->second;
        coeffs.erase(it);
        add_scaled(rhs, cv);
    }

    std::vector<std::pair<Term*, Rational>> sorted_terms() const {
        std::vector<std::pair<Term*, Rational>> out;
        out.reserve(coeffs.size());
        for (const auto& [v, c] : coeffs) out.emplace_back(v, c);
        std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        return out;
    }

    // Scale by positive factor so coefficients + constant have denominator 1 and gcd 1.
    void canonicalize_pos() {
        if (coeffs.empty()) return;
        BigInt lcm_d = k.denominator();
        for (const auto& [_, c] : coeffs) lcm_d = BigInt::lcm(lcm_d, c.denominator());
        if (lcm_d > BigInt(1)) scale(Rational::value_of(lcm_d));
        BigInt g = k.is_zero() ? BigInt(0) : k.numerator().abs();
        for (const auto& [_, c] : coeffs) {
            BigInt cn = c.numerator().abs();
            g = g.is_zero() ? cn : BigInt::gcd(g, cn);
        }
        if (g > BigInt(1)) scale(Rational::one().div(Rational::value_of(g)));
    }
};

bool parse_qlin(Term* raw, const TermSet& elim_set, QLin& out) {
    Term* t = strip_ann(raw);
    out.clear();
    if (!t) return false;
    if (t->is_constant()) {
        if (!t->sort()->is_numeric_sort()) return false;
        out.k = t->as_const()->rational();
        return true;
    }
    if (elim_set.count(t)) {
        if (!t->sort()->real_sort()->is_real_sort()) return false;
        out.add_term(t, Rational::one());
        return true;
    }
    const bool has_elim = contains_any_term(t, elim_set);
    auto fallback_opaque = [&]() -> bool {
        if (has_elim || !t->sort()->is_numeric_sort()) return false;
        out.clear();
        out.add_term(t, Rational::one());
        return true;
    };
    if (!t->is_application()) return fallback_opaque();
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();

    if (nm == smtlib::TO_REAL && ps.size() == 1) {
        return parse_qlin(ps[0], elim_set, out) || fallback_opaque();
    }
    if (nm == smtlib::PLUS) {
        for (Term* p : ps) {
            QLin sub;
            if (!parse_qlin(p, elim_set, sub)) return fallback_opaque();
            out.add_scaled(sub, Rational::one());
        }
        return true;
    }
    if (nm == smtlib::MINUS) {
        if (ps.empty()) return fallback_opaque();
        if (ps.size() == 1) {
            if (!parse_qlin(ps[0], elim_set, out)) return fallback_opaque();
            out.negate();
            return true;
        }
        if (!parse_qlin(ps[0], elim_set, out)) return fallback_opaque();
        for (size_t i = 1; i < ps.size(); ++i) {
            QLin sub;
            if (!parse_qlin(ps[i], elim_set, sub)) return fallback_opaque();
            out.add_scaled(sub, Rational::mone());
        }
        return true;
    }
    if (nm == smtlib::MUL && !ps.empty()) {
        Rational factor = Rational::one();
        bool have_var_part = false;
        QLin var_part;
        for (Term* p : ps) {
            QLin sub;
            if (!parse_qlin(p, elim_set, sub)) return fallback_opaque();
            if (sub.is_const()) {
                factor = factor.mul(sub.k);
            } else if (!have_var_part) {
                have_var_part = true;
                var_part = std::move(sub);
            } else {
                // Product of two non-constant expressions where at least one mentions elim_set.
                return fallback_opaque();
            }
        }
        if (have_var_part) {
            var_part.scale(factor);
            out = std::move(var_part);
        } else {
            out.k = factor;
        }
        return true;
    }
    if (nm == smtlib::DIVIDE && ps.size() == 2) {
        QLin num, den;
        if (!parse_qlin(ps[0], elim_set, num) || !parse_qlin(ps[1], elim_set, den)) {
            return fallback_opaque();
        }
        if (!den.is_const() || den.k.is_zero()) return fallback_opaque();
        num.scale(Rational::one().div(den.k));
        out = std::move(num);
        return true;
    }
    return fallback_opaque();
}

Term* qlin_to_term(Theory& th, const std::vector<std::pair<Term*, Rational>>& terms, const Rational& k) {
    Sort* rs = th.real_sort();
    if (terms.empty()) return th.constant(k, rs);
    Sort* s2[2] = {rs, rs};
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, s2);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, s2);
    std::vector<Term*> parts;
    parts.reserve(terms.size() + (k.is_zero() ? 0 : 1));
    for (const auto& [v, c] : terms) {
        Term* vt = v->sort()->real_sort()->is_real_sort() ? v : th.promote_to_real(v);
        if (c.is_one()) parts.push_back(vt);
        else parts.push_back(th.term(mul_f, th.constant(c, rs), vt));
    }
    if (!k.is_zero()) parts.push_back(th.constant(k, rs));
    if (parts.size() == 1) return parts[0];
    return th.term(plus_f, parts);
}

struct QConstr {
    enum Tag : uint8_t { GE = 0, GT = 1, EQ = 2 };
    Tag tag = GE;
    QLin expr; // expr >= 0 / expr > 0 / expr == 0

    // Returns: -1 = always false, 1 = always true, 0 = non-trivial
    int simplify_const() const noexcept {
        if (!expr.is_const()) return 0;
        int s = expr.k.signum();
        if (tag == GE) return s >= 0 ? 1 : -1;
        if (tag == GT) return s > 0 ? 1 : -1;
        return s == 0 ? 1 : -1;
    }

    void normalize() {
        if (expr.is_const()) return;
        expr.canonicalize_pos();
        if (tag == EQ) {
            auto st = expr.sorted_terms();
            if (!st.empty() && st[0].second.is_negative()) expr.negate();
        }
    }

    Term* to_term(Theory& th) const {
        Sort* rs = th.real_sort();
        Sort* s2[2] = {rs, rs};
        if (expr.is_const()) {
            return simplify_const() > 0 ? th.true_term() : th.false_term();
        }
        auto st = expr.sorted_terms();
        if (tag == EQ) {
            if (st.size() == 1) {
                Rational rhs = expr.k.negate().div(st[0].second);
                Term* vt = st[0].first->sort()->real_sort()->is_real_sort()
                    ? st[0].first : th.promote_to_real(st[0].first);
                return th.mk_eq(vt, th.constant(rhs, rs));
            }
            Term* lhs = qlin_to_term(th, st, Rational::zero());
            Term* rhs = th.constant(expr.k.negate(), rs);
            return th.mk_eq(lhs, rhs);
        }
        // Single variable: normalize so coefficient is +1 (e.g. z >= 0, z <= 15).
        if (st.size() == 1) {
            Rational c = st[0].second;
            Rational rhs = expr.k.negate().div(c);
            Term* vt = st[0].first->sort()->real_sort()->is_real_sort()
                ? st[0].first : th.promote_to_real(st[0].first);
            if (c.signum() > 0) {
                FunctionSymbol* op = th.get_function(tag == GE ? smtlib::GEQ : smtlib::GT, s2);
                return th.term(op, vt, th.constant(rhs, rs));
            }
            FunctionSymbol* op = th.get_function(tag == GE ? smtlib::LEQ : smtlib::LT, s2);
            return th.term(op, vt, th.constant(rhs, rs));
        }
        // Multi-variable: if all coefficients are negative, flip to <= / <.
        bool all_neg = true;
        for (const auto& [_, c] : st) {
            if (c.signum() > 0) { all_neg = false; break; }
        }
        if (all_neg) {
            QLin neg = expr;
            neg.negate();
            auto nst = neg.sorted_terms();
            Term* lhs = qlin_to_term(th, nst, Rational::zero());
            Term* rhs = th.constant(expr.k, rs);
            FunctionSymbol* op = th.get_function(tag == GE ? smtlib::LEQ : smtlib::LT, s2);
            return th.term(op, lhs, rhs);
        }
        Term* lhs = qlin_to_term(th, st, Rational::zero());
        Term* rhs = th.constant(expr.k.negate(), rs);
        FunctionSymbol* op = th.get_function(tag == GE ? smtlib::GEQ : smtlib::GT, s2);
        return th.term(op, lhs, rhs);
    }
};

bool parse_qconstr(Term* raw, const TermSet& elim_set, QConstr& out, bool& out_is_diseq) {
    out_is_diseq = false;
    bool neg = false;
    Term* t = strip_ann(raw);
    while (is_bool_app(t, smtlib::NOT) && t->as_app()->num_params() == 1) {
        neg = !neg;
        t = strip_ann(t->as_app()->param(0));
    }
    if (!t || !t->is_application()) return false;
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (ps.size() != 2 || !ps[0]->sort()->is_numeric_sort() || !ps[1]->sort()->is_numeric_sort()) {
        return false;
    }
    QLin a, b;
    if (!parse_qlin(ps[0], elim_set, a) || !parse_qlin(ps[1], elim_set, b)) return false;
    QLin diff = a;
    diff.add_scaled(b, Rational::mone());
    if (nm == smtlib::EQUALS) {
        if (neg) {
            out_is_diseq = true;
            out.tag = QConstr::EQ;
            out.expr = std::move(diff);
            return true;
        }
        out.tag = QConstr::EQ;
        out.expr = std::move(diff);
        return true;
    }
    if (nm == smtlib::DISTINCT) {
        out_is_diseq = !neg;
        out.tag = QConstr::EQ;
        out.expr = std::move(diff);
        return true;
    }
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
    out.tag = strict ? QConstr::GT : QConstr::GE;
    return true;
}

// Convert formula into NNF focusing on eliminating variable `v` (leaves subformulas
// not mentioning `v` untouched as opaque atoms).
Term* to_nnf_for_var(Theory& th, Term* raw, Term* v, bool polarity,
                     const LraQeBudget& budget, size_t& nodes, bool& ok) {
    if (!ok) return raw;
    if (++nodes > budget.max_nnf_nodes) { ok = false; return raw; }
    Term* t = strip_ann(raw);
    if (!t) return th.false_term();
    if (t == th.true_term()) return polarity ? th.true_term() : th.false_term();
    if (t == th.false_term()) return polarity ? th.false_term() : th.true_term();

    TermSet vset{v};
    if (!contains_any_term(t, vset)) {
        return polarity ? t : mk_not_simp(th, t);
    }
    if (t->is_let()) {
        return to_nnf_for_var(th, formula_unlet(t), v, polarity, budget, nodes, ok);
    }
    if (!t->is_application()) {
        return polarity ? t : mk_not_simp(th, t);
    }
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();

    if (nm == smtlib::NOT && ps.size() == 1) {
        return to_nnf_for_var(th, ps[0], v, !polarity, budget, nodes, ok);
    }
    if (nm == smtlib::AND) {
        std::vector<Term*> kids;
        kids.reserve(ps.size());
        for (Term* p : ps) kids.push_back(to_nnf_for_var(th, p, v, polarity, budget, nodes, ok));
        return polarity ? mk_and_simp(th, kids) : mk_or_simp(th, kids);
    }
    if (nm == smtlib::OR) {
        std::vector<Term*> kids;
        kids.reserve(ps.size());
        for (Term* p : ps) kids.push_back(to_nnf_for_var(th, p, v, polarity, budget, nodes, ok));
        return polarity ? mk_or_simp(th, kids) : mk_and_simp(th, kids);
    }
    if (nm == smtlib::IMPLIES && ps.size() >= 2) {
        // Right-associative: (=> a1 a2 ... ak b) === !a1 || !a2 || ... || !ak || b
        std::vector<Term*> kids;
        kids.reserve(ps.size());
        for (size_t i = 0; i + 1 < ps.size(); ++i) {
            kids.push_back(to_nnf_for_var(th, ps[i], v, !polarity, budget, nodes, ok));
        }
        kids.push_back(to_nnf_for_var(th, ps.back(), v, polarity, budget, nodes, ok));
        return polarity ? mk_or_simp(th, kids) : mk_and_simp(th, kids);
    }
    if ((nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) ||
        (nm == smtlib::XOR && ps.size() == 2)) {
        bool is_iff = (nm == smtlib::EQUALS) ? polarity : !polarity;
        Term* a_p = to_nnf_for_var(th, ps[0], v, true, budget, nodes, ok);
        Term* a_n = to_nnf_for_var(th, ps[0], v, false, budget, nodes, ok);
        Term* b_p = to_nnf_for_var(th, ps[1], v, true, budget, nodes, ok);
        Term* b_n = to_nnf_for_var(th, ps[1], v, false, budget, nodes, ok);
        if (is_iff) {
            return mk_or_simp(th, {mk_and_simp(th, {a_p, b_p}), mk_and_simp(th, {a_n, b_n})});
        }
        return mk_or_simp(th, {mk_and_simp(th, {a_p, b_n}), mk_and_simp(th, {a_n, b_p})});
    }
    if (nm == smtlib::ITE && ps.size() == 3 && t->sort()->is_bool_sort()) {
        Term* c_p = to_nnf_for_var(th, ps[0], v, true, budget, nodes, ok);
        Term* c_n = to_nnf_for_var(th, ps[0], v, false, budget, nodes, ok);
        Term* t1 = to_nnf_for_var(th, ps[1], v, polarity, budget, nodes, ok);
        Term* t2 = to_nnf_for_var(th, ps[2], v, polarity, budget, nodes, ok);
        return mk_or_simp(th, {mk_and_simp(th, {c_p, t1}), mk_and_simp(th, {c_n, t2})});
    }

    // Numeric atom referencing v: must be strictly linear in v.
    QConstr qc;
    bool is_diseq = false;
    Term* lit = polarity ? t : mk_not_simp(th, t);
    if (!parse_qconstr(lit, vset, qc, is_diseq)) {
        ok = false;
        return lit;
    }
    if (is_diseq) {
        if (qc.expr.is_const()) {
            return qc.expr.k.is_zero() ? th.false_term() : th.true_term();
        }
        QConstr lt_c{QConstr::GT, qc.expr};
        QConstr gt_c{QConstr::GT, qc.expr};
        gt_c.expr.negate();
        lt_c.normalize();
        gt_c.normalize();
        return mk_or_simp(th, {lt_c.to_term(th), gt_c.to_term(th)});
    }
    qc.normalize();
    return qc.to_term(th);
}

void flatten_and_vec(Term* raw, std::vector<Term*>& out) {
    Term* t = strip_ann(raw);
    if (!t) return;
    if (is_bool_app(t, smtlib::AND)) {
        for (Term* p : t->as_app()->parameters()) flatten_and_vec(p, out);
    } else {
        out.push_back(t);
    }
}

void flatten_or_vec(Term* raw, std::vector<Term*>& out) {
    Term* t = strip_ann(raw);
    if (!t) return;
    if (is_bool_app(t, smtlib::OR)) {
        for (Term* p : t->as_app()->parameters()) flatten_or_vec(p, out);
    } else {
        out.push_back(t);
    }
}

// Prune duplicate and constant-dominated inequalities in a cube.
bool prune_qconstrs(std::vector<QConstr>& cns) {
    // Key: (is_eq? 2 : 0, canonical coeff pairs) -> strongest constraint.
    // For GE/GT with identical variable coeffs, `expr + k1 >= 0` dominates `expr + k2 >= 0` iff k1 < k2
    // (or k1 == k2 and GT dominates GE).
    using Key = std::vector<std::pair<Term*, std::string>>;
    auto make_key = [](const QLin& e) -> Key {
        auto st = e.sorted_terms();
        Key key;
        key.reserve(st.size());
        for (const auto& [v, c] : st) key.emplace_back(v, c.to_string());
        return key;
    };

    std::vector<QConstr> eqs;
    std::map<Key, QConstr> best_ineq;
    for (auto& c : cns) {
        int sc = c.simplify_const();
        if (sc < 0) return false;
        if (sc > 0) continue;
        c.normalize();
        if (c.tag == QConstr::EQ) {
            eqs.push_back(std::move(c));
            continue;
        }
        // Normalize variable-only part scale so `2*x + 2 >= 0` and `x + 3 >= 0` share a key.
        QLin vpart = c.expr;
        vpart.k = Rational::zero();
        auto st = vpart.sorted_terms();
        BigInt lcm_d(1);
        for (const auto& [_, cv] : st) lcm_d = BigInt::lcm(lcm_d, cv.denominator());
        QLin scaled = c.expr;
        if (lcm_d > BigInt(1)) scaled.scale(Rational::value_of(lcm_d));
        BigInt g(0);
        for (const auto& [_, cv] : scaled.sorted_terms()) {
            BigInt cn = cv.numerator().abs();
            g = g.is_zero() ? cn : BigInt::gcd(g, cn);
        }
        if (g > BigInt(1)) scaled.scale(Rational::one().div(Rational::value_of(g)));
        Key k = make_key(scaled);
        auto it = best_ineq.find(k);
        if (it == best_ineq.end()) {
            QConstr nc{c.tag, std::move(scaled)};
            best_ineq.emplace(std::move(k), std::move(nc));
        } else {
            if (scaled.k < it->second.expr.k ||
                (scaled.k == it->second.expr.k && c.tag == QConstr::GT && it->second.tag == QConstr::GE)) {
                it->second.tag = c.tag;
                it->second.expr = std::move(scaled);
            }
        }
    }

    // Deduplicate equalities
    std::vector<QConstr> uniq_eqs;
    std::map<Key, std::string> seen_eq;
    for (auto& e : eqs) {
        Key k = make_key(e.expr);
        std::string ks = e.expr.k.to_string();
        auto it = seen_eq.find(k);
        if (it != seen_eq.end()) {
            if (it->second != ks) return false; // conflicting parallel equalities
            continue;
        }
        seen_eq.emplace(std::move(k), std::move(ks));
        uniq_eqs.push_back(std::move(e));
    }

    cns = std::move(uniq_eqs);
    for (auto& [_, ic] : best_ineq) cns.push_back(std::move(ic));
    return true;
}

// Fourier-Motzkin elimination of a single Real variable `v` from a conjunction cube.
// Returns nullptr if budget exceeded or non-linear atom encountered.
Term* fm_elim_cube_var(Theory& th, Term* v, const std::vector<Term*>& lits, const LraQeBudget& budget) {
    TermSet vset{v};
    std::vector<Term*> indep;
    std::vector<QConstr> cns;
    for (Term* raw : lits) {
        Term* t = strip_ann(raw);
        if (!t || t == th.true_term()) continue;
        if (t == th.false_term()) return th.false_term();
        if (!contains_any_term(t, vset)) {
            indep.push_back(t);
            continue;
        }
        QConstr qc;
        bool is_diseq = false;
        if (!parse_qconstr(t, vset, qc, is_diseq) || is_diseq) return nullptr;
        int sc = qc.simplify_const();
        if (sc < 0) return th.false_term();
        if (sc > 0) continue;
        cns.push_back(std::move(qc));
    }
    if (cns.empty()) return mk_and_simp(th, indep);

    // 1. Exact Gaussian elimination if any equality mentions v.
    size_t eq_idx = cns.size();
    for (size_t i = 0; i < cns.size(); ++i) {
        if (cns[i].tag == QConstr::EQ && !cns[i].expr.coeff_of(v).is_zero()) {
            eq_idx = i;
            break;
        }
    }
    if (eq_idx < cns.size()) {
        Rational cv = cns[eq_idx].expr.coeff_of(v);
        QLin rhs = cns[eq_idx].expr;
        rhs.coeffs.erase(v);
        rhs.scale(Rational::mone().div(cv));
        std::vector<QConstr> next;
        for (size_t i = 0; i < cns.size(); ++i) {
            if (i == eq_idx) continue;
            cns[i].expr.substitute(v, rhs);
            int sc = cns[i].simplify_const();
            if (sc < 0) return th.false_term();
            if (sc == 0) next.push_back(std::move(cns[i]));
        }
        if (!prune_qconstrs(next)) return th.false_term();
        for (const auto& nc : next) indep.push_back(nc.to_term(th));
        return mk_and_simp(th, indep);
    }

    // 2. Partition into lower bounds (coeff > 0) and upper bounds (coeff < 0).
    std::vector<size_t> pos_idx, neg_idx;
    std::vector<QConstr> next;
    for (size_t i = 0; i < cns.size(); ++i) {
        Rational cv = cns[i].expr.coeff_of(v);
        if (cv.is_zero()) next.push_back(std::move(cns[i]));
        else if (cv.signum() > 0) pos_idx.push_back(i);
        else neg_idx.push_back(i);
    }
    // Unbounded on at least one side in R => all v-constraints are satisfiable.
    if (!pos_idx.empty() && !neg_idx.empty()) {
        if (pos_idx.size() * neg_idx.size() + next.size() > budget.max_fm_constraints) {
            return nullptr;
        }
        for (size_t ip : pos_idx) {
            Rational cp = cns[ip].expr.coeff_of(v);
            for (size_t in : neg_idx) {
                Rational cn = cns[in].expr.coeff_of(v).abs();
                QLin comb;
                comb.add_scaled(cns[ip].expr, Rational::one().div(cp));
                comb.add_scaled(cns[in].expr, Rational::one().div(cn));
                comb.coeffs.erase(v);
                QConstr nc;
                nc.tag = (cns[ip].tag == QConstr::GT || cns[in].tag == QConstr::GT)
                    ? QConstr::GT : QConstr::GE;
                nc.expr = std::move(comb);
                int sc = nc.simplify_const();
                if (sc < 0) return th.false_term();
                if (sc == 0) next.push_back(std::move(nc));
            }
        }
    }
    if (!prune_qconstrs(next)) return th.false_term();
    for (const auto& nc : next) indep.push_back(nc.to_term(th));
    return mk_and_simp(th, indep);
}

// Convert NNF formula to DNF cubes (bounded by budget.max_cubes).
bool nnf_to_cubes(Term* raw, std::vector<std::vector<Term*>>& out_cubes, const LraQeBudget& budget) {
    Term* t = strip_ann(raw);
    if (!t) return false;
    if (is_bool_app(t, smtlib::OR)) {
        out_cubes.clear();
        for (Term* p : t->as_app()->parameters()) {
            std::vector<std::vector<Term*>> sub;
            if (!nnf_to_cubes(p, sub, budget)) return false;
            if (out_cubes.size() + sub.size() > budget.max_cubes) return false;
            for (auto& c : sub) out_cubes.push_back(std::move(c));
        }
        return true;
    }
    if (is_bool_app(t, smtlib::AND)) {
        out_cubes.assign(1, {});
        for (Term* p : t->as_app()->parameters()) {
            std::vector<std::vector<Term*>> sub;
            if (!nnf_to_cubes(p, sub, budget)) return false;
            if (sub.empty()) {
                out_cubes.clear();
                return true;
            }
            if (out_cubes.size() * sub.size() > budget.max_cubes) return false;
            std::vector<std::vector<Term*>> prod;
            prod.reserve(out_cubes.size() * sub.size());
            for (const auto& a : out_cubes) {
                for (const auto& b : sub) {
                    std::vector<Term*> m = a;
                    m.insert(m.end(), b.begin(), b.end());
                    prod.push_back(std::move(m));
                }
            }
            out_cubes.swap(prod);
        }
        return true;
    }
    out_cubes.assign(1, {t});
    return true;
}

// Eliminate a single Real variable `v` from `exists v. body`.
// Returns nullptr if `v` cannot be eliminated within budget / linearity restrictions.
Term* elim_single_real_var(Theory& th, Term* body, Term* v, const LraQeBudget& budget) {
    if (!v || !v->sort()->real_sort()->is_real_sort()) return nullptr;
    TermSet vset{v};
    if (!contains_any_term(body, vset)) return body;

    size_t nnf_nodes = 0;
    bool ok = true;
    Term* nnf = to_nnf_for_var(th, body, v, true, budget, nnf_nodes, ok);
    if (!ok) return nullptr;
    if (nnf == th.true_term() || nnf == th.false_term()) return nnf;

    // Distribute over top-level OR before factoring/DNF.
    if (is_bool_app(nnf, smtlib::OR)) {
        std::vector<Term*> parts;
        flatten_or_vec(nnf, parts);
        std::vector<Term*> res;
        res.reserve(parts.size());
        for (Term* p : parts) {
            Term* ep = elim_single_real_var(th, p, v, budget);
            if (!ep) return nullptr;
            if (ep == th.true_term()) return th.true_term();
            res.push_back(ep);
        }
        return mk_or_simp(th, res);
    }

    // Factor out conjuncts that do not mention v.
    std::vector<Term*> conj;
    flatten_and_vec(nnf, conj);
    std::vector<Term*> indep, dep;
    for (Term* c : conj) {
        if (c == th.false_term()) return th.false_term();
        if (c == th.true_term()) continue;
        if (!contains_any_term(c, vset)) indep.push_back(c);
        else dep.push_back(c);
    }
    if (dep.empty()) return mk_and_simp(th, indep);

    // Pre-pass: if any dependent top-level conjunct is a linear equality solving v, substitute globally.
    for (size_t i = 0; i < dep.size(); ++i) {
        QConstr qc;
        bool is_diseq = false;
        if (parse_qconstr(dep[i], vset, qc, is_diseq) && !is_diseq && qc.tag == QConstr::EQ) {
            Rational cv = qc.expr.coeff_of(v);
            if (!cv.is_zero()) {
                QLin rhs = qc.expr;
                rhs.coeffs.erase(v);
                rhs.scale(Rational::mone().div(cv));
                Term* rhs_term = qlin_to_term(th, rhs.sorted_terms(), rhs.k);
                TermMap sub{{v, rhs_term}};
                for (size_t j = 0; j < dep.size(); ++j) {
                    if (j == i) continue;
                    Term* s = subst_terms_map(th, dep[j], sub);
                    // Re-simplify constant arithmetic atoms via parse_qconstr.
                    QConstr sqc;
                    bool sd = false;
                    if (parse_qconstr(s, vset, sqc, sd)) {
                        if (sd && sqc.expr.is_const()) {
                            s = sqc.expr.k.is_zero() ? th.false_term() : th.true_term();
                        } else if (!sd) {
                            int sc = sqc.simplify_const();
                            if (sc < 0) return th.false_term();
                            if (sc > 0) continue;
                            sqc.normalize();
                            s = sqc.to_term(th);
                        }
                    }
                    indep.push_back(s);
                }
                return mk_and_simp(th, indep);
            }
        }
    }

    Term* dep_fml = mk_and_simp(th, dep);
    std::vector<std::vector<Term*>> cubes;
    if (!nnf_to_cubes(dep_fml, cubes, budget)) return nullptr;

    std::vector<Term*> disj;
    disj.reserve(cubes.size());
    for (const auto& cube : cubes) {
        Term* ec = fm_elim_cube_var(th, v, cube, budget);
        if (!ec) return nullptr;
        if (ec == th.true_term()) return mk_and_simp(th, indep);
        disj.push_back(ec);
    }
    indep.push_back(mk_or_simp(th, disj));
    return mk_and_simp(th, indep);
}

// Simplify a single quantifier-free Boolean node without touching arithmetic atoms.
Term* elim_quant_rec(Theory& th, Term* raw, uint32_t& aux_ctr, bool& out_changed, const LraQeBudget& budget) {
    Term* t = strip_ann(raw);
    if (!t) return t;
    if (t == th.true_term() || t == th.false_term() || t->is_constant() || t->is_variable()) {
        return t;
    }
    if (t->is_let()) {
        return elim_quant_rec(th, formula_unlet(t), aux_ctr, out_changed, budget);
    }
    if (t->is_quantified()) {
        auto* q = t->as_quant();
        bool is_forall = q->is_forall();
        bool inner_changed = false;
        Term* body = elim_quant_rec(th, q->subformula(), aux_ctr, inner_changed, budget);
        if (is_forall) body = mk_not_simp(th, body);

        // Replace bound TermVariable*s with fresh internal constants for elimination.
        std::vector<Term*> elim_consts;
        std::unordered_map<TermVariable*, Term*> var_to_const;
        TermMap const_to_var;
        elim_consts.reserve(q->variables().size());
        for (TermVariable* tv : q->variables()) {
            std::string nm = "@lraqe_" + std::to_string(aux_ctr++) + "_" + std::string(tv->name());
            FunctionSymbol* fn = th.get_or_create_fresh_aux_fun(nm, {}, tv->sort());
            Term* ct = th.term(fn);
            elim_consts.push_back(ct);
            var_to_const[tv] = ct;
            const_to_var[ct] = tv;
        }
        Term* body_c = substitute_term(th, body, var_to_const);
        std::vector<Term*> rem_consts;
        Term* res_c = eliminate_lra_exists_consts(th, body_c, elim_consts, rem_consts, budget);

        bool elim_any = (rem_consts.size() < elim_consts.size());
        if (!elim_any && !inner_changed) {
            return t;
        }
        out_changed = true;
        if (res_c == th.true_term() || res_c == th.false_term()) {
            return is_forall ? mk_not_simp(th, res_c) : res_c;
        }
        Term* res_body = subst_terms_map(th, res_c, const_to_var);
        if (rem_consts.empty()) {
            return is_forall ? mk_not_simp(th, res_body) : res_body;
        }
        std::vector<TermVariable*> rem_vars;
        rem_vars.reserve(rem_consts.size());
        for (Term* rc : rem_consts) rem_vars.push_back(const_to_var[rc]->as_var());
        if (is_forall) {
            return th.quantified_formula(QuantifiedFormula::FORALL, rem_vars, mk_not_simp(th, res_body));
        }
        return th.quantified_formula(QuantifiedFormula::EXISTS, rem_vars, res_body);
    }
    if (!t->is_application()) return t;
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();
    if (nm == smtlib::NOT && ps.size() == 1) {
        bool c = false;
        Term* sub = elim_quant_rec(th, ps[0], aux_ctr, c, budget);
        if (!c) return t;
        out_changed = true;
        return mk_not_simp(th, sub);
    }
    if (nm == smtlib::AND || nm == smtlib::OR) {
        bool any_c = false;
        std::vector<Term*> kids;
        kids.reserve(ps.size());
        for (Term* p : ps) {
            bool c = false;
            kids.push_back(elim_quant_rec(th, p, aux_ctr, c, budget));
            any_c = any_c || c;
        }
        if (!any_c) return t;
        out_changed = true;
        return nm == smtlib::AND ? mk_and_simp(th, kids) : mk_or_simp(th, kids);
    }
    if (nm == smtlib::IMPLIES && ps.size() >= 2) {
        bool any_c = false;
        std::vector<Term*> kids;
        kids.reserve(ps.size());
        for (Term* p : ps) {
            bool c = false;
            kids.push_back(elim_quant_rec(th, p, aux_ctr, c, budget));
            any_c = any_c || c;
        }
        if (!any_c) return t;
        out_changed = true;
        // Fold right-associatively with Boolean constant simplification.
        Term* acc = kids.back();
        for (size_t i = kids.size() - 1; i > 0; --i) {
            Term* ant = kids[i - 1];
            if (ant == th.false_term() || acc == th.true_term()) acc = th.true_term();
            else if (acc == th.false_term()) acc = mk_not_simp(th, ant);
            else if (ant != th.true_term()) acc = th.mk_implies(ant, acc);
        }
        return acc;
    }
    if (nm == smtlib::EQUALS && ps.size() == 2 && ps[0]->sort()->is_bool_sort()) {
        bool c0 = false, c1 = false;
        Term* a = elim_quant_rec(th, ps[0], aux_ctr, c0, budget);
        Term* b = elim_quant_rec(th, ps[1], aux_ctr, c1, budget);
        if (!c0 && !c1) return t;
        out_changed = true;
        if (a == th.true_term()) return b;
        if (b == th.true_term()) return a;
        if (a == th.false_term()) return mk_not_simp(th, b);
        if (b == th.false_term()) return mk_not_simp(th, a);
        if (a == b) return th.true_term();
        return th.mk_eq(a, b);
    }
    return t;
}

} // namespace

Term* eliminate_lra_exists_consts(Theory& th,
                                  Term* body,
                                  const std::vector<Term*>& elim_consts,
                                  std::vector<Term*>& out_remaining,
                                  const LraQeBudget& budget) {
    out_remaining.clear();
    if (!body || elim_consts.empty()) {
        out_remaining = elim_consts;
        return body;
    }
    Term* cur = strip_ann(body);
    std::vector<Term*> pending = elim_consts;
    bool progress = true;
    while (progress && !pending.empty()) {
        progress = false;
        std::vector<Term*> next_pending;
        for (Term* v : pending) {
            if (!v || !v->sort()->real_sort()->is_real_sort()) {
                next_pending.push_back(v);
                continue;
            }
            if (!contains_any_term(cur, TermSet{v})) {
                progress = true;
                continue;
            }
            Term* eliminated = elim_single_real_var(th, cur, v, budget);
            if (eliminated) {
                cur = eliminated;
                progress = true;
            } else {
                next_pending.push_back(v);
            }
        }
        pending.swap(next_pending);
    }
    out_remaining = std::move(pending);
    return cur;
}

Term* eliminate_lra_quantifiers(Theory& th,
                                Term* formula,
                                bool& out_changed,
                                const LraQeBudget& budget) {
    out_changed = false;
    if (!formula) return formula;
    uint32_t aux_ctr = 0;
    return elim_quant_rec(th, formula, aux_ctr, out_changed, budget);
}

} // namespace helix::mbp
