#include "proof/resolute_rules_internal.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::resolute_detail {

namespace {

// Convert a negated arithmetic literal `not(lit)` into `affine <= 0` (setting `strict` if `< 0`).
bool negated_arith_lit_to_affine(Term* lit_term, SMTAffineTerm& out_aff, bool& out_strict, bool& out_is_eq) {
    bool is_neg = false;
    Term* atom = strip_neg(lit_term, is_neg);
    out_strict = false;
    out_is_eq = false;
    if (!atom || !atom->is_application()) return false;
    auto* a = atom->as_app();
    std::string_view fn = a->function()->name();
    if (a->num_params() != 2) return false;
    Term* lhs = a->param(0);
    Term* rhs = a->param(1);
    if (!lhs->sort()->is_numeric_sort() || !rhs->sort()->is_numeric_sort()) return false;
    bool is_int = lhs->sort()->is_int_sort() && rhs->sort()->is_int_sort();

    // Note: we want the semantic condition of `NOT lit_term`!
    bool eff_pos = is_neg; // if lit is (not A), then NOT lit is A (eff_pos = true)
    SMTAffineTerm la = SMTAffineTerm::from_term(lhs);
    SMTAffineTerm ra = SMTAffineTerm::from_term(rhs);

    if (fn == smtlib::EQUALS) {
        if (!eff_pos) return false; // NOT (a != b) would be disequality
        out_is_eq = true;
        out_aff = la;
        out_aff.add(Rational::mone(), ra);
        return true;
    }
    if (fn == smtlib::LEQ) {
        if (eff_pos) {
            // a <= b  =>  a - b <= 0
            out_aff = la; out_aff.add(Rational::mone(), ra);
        } else {
            // a > b  =>  b - a < 0 (Int: b - a + 1 <= 0)
            out_aff = ra; out_aff.add(Rational::mone(), la);
            if (is_int) out_aff.add(Rational::one());
            else out_strict = true;
        }
        return true;
    }
    if (fn == smtlib::LT) {
        if (eff_pos) {
            // a < b  =>  a - b < 0 (Int: a - b + 1 <= 0)
            out_aff = la; out_aff.add(Rational::mone(), ra);
            if (is_int) out_aff.add(Rational::one());
            else out_strict = true;
        } else {
            // a >= b  =>  b - a <= 0
            out_aff = ra; out_aff.add(Rational::mone(), la);
        }
        return true;
    }
    if (fn == smtlib::GEQ) {
        if (eff_pos) {
            out_aff = ra; out_aff.add(Rational::mone(), la);
        } else {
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
        } else {
            out_aff = la; out_aff.add(Rational::mone(), ra);
        }
        return true;
    }
    return false;
}

std::vector<Rational> parse_coeff_list(std::string_view s) {
    std::vector<Rational> out;
    size_t start = 0;
    while (start <= s.size()) {
        size_t comma = s.find(',', start);
        std::string_view tok = (comma == std::string_view::npos)
            ? s.substr(start) : s.substr(start, comma - start);
        if (!tok.empty()) {
            out.push_back(Rational::from_string(tok));
        }
        if (comma == std::string_view::npos) break;
        start = comma + 1;
    }
    return out;
}

} // namespace

bool verify_farkas_clause(Theory& th, const std::vector<Term*>& lits,
                          const std::string& coeff_str, std::string& out_error) {
    (void)th;
    if (lits.empty()) {
        out_error = ":farkas axiom has empty clause";
        return false;
    }
    if (coeff_str.empty()) {
        // Without explicit multipliers, verify simple pairwise/unit arithmetic contradiction
        if (lits.size() == 1) {
            SMTAffineTerm a; bool st = false, ieq = false;
            if (negated_arith_lit_to_affine(lits[0], a, st, ieq) && a.is_constant()) {
                int sg = a.constant().signum();
                if (sg > 0 || (sg == 0 && !ieq && st)) return true;
                out_error = ":farkas sum without coefficients is not contradictory: " + a.constant().to_string();
                return false;
            }
        } else if (lits.size() == 2) {
            SMTAffineTerm a0, a1;
            bool st0 = false, ieq0 = false, st1 = false, ieq1 = false;
            if (negated_arith_lit_to_affine(lits[0], a0, st0, ieq0) &&
                negated_arith_lit_to_affine(lits[1], a1, st1, ieq1)) {
                auto is_contra = [](const Rational& c0, const Rational& c1,
                                    const SMTAffineTerm& x0, bool s0, bool e0,
                                    const SMTAffineTerm& x1, bool s1, bool e1) -> bool {
                    if (!e0 && c0.signum() < 0) return false;
                    if (!e1 && c1.signum() < 0) return false;
                    SMTAffineTerm s;
                    s.add(c0, x0);
                    s.add(c1, x1);
                    if (!s.is_constant()) return false;
                    int sg = s.constant().signum();
                    bool strict = (!e0 && s0 && c0.signum() > 0) || (!e1 && s1 && c1.signum() > 0);
                    return sg > 0 || (sg == 0 && strict);
                };
                if (is_contra(Rational::one(), Rational::zero(), a0, st0, ieq0, a1, st1, ieq1) ||
                    is_contra(Rational::zero(), Rational::one(), a0, st0, ieq0, a1, st1, ieq1) ||
                    is_contra(Rational::one(), Rational::one(), a0, st0, ieq0, a1, st1, ieq1) ||
                    is_contra(Rational::mone(), Rational::one(), a0, st0, ieq0, a1, st1, ieq1) ||
                    is_contra(Rational::one(), Rational::mone(), a0, st0, ieq0, a1, st1, ieq1) ||
                    is_contra(Rational::mone(), Rational::mone(), a0, st0, ieq0, a1, st1, ieq1)) {
                    return true;
                }
                if (!a0.summands().empty() && !a1.summands().empty()) {
                    const auto& fe = *a0.summands().begin();
                    if (auto* c1v = a1.summands().find_ptr(fe.key); c1v && !c1v->is_zero() && !fe.value.is_zero()) {
                        Rational m0 = c1v->abs();
                        Rational m1 = fe.value.mul(m0).div(*c1v).negate();
                        if (is_contra(m0, m1, a0, st0, ieq0, a1, st1, ieq1) ||
                            is_contra(m0.negate(), m1.negate(), a0, st0, ieq0, a1, st1, ieq1)) {
                            return true;
                        }
                    }
                }
                SMTAffineTerm sum = a0;
                sum.add(Rational::one(), a1);
                if (sum.is_constant()) {
                    out_error = ":farkas sum without coefficients is not contradictory: " + sum.constant().to_string();
                    return false;
                }
            }
        }
        out_error = ":farkas missing explicit multipliers";
        return false;
    }
    std::vector<Rational> coeffs = parse_coeff_list(coeff_str);
    if (coeffs.size() != lits.size()) {
        out_error = ":farkas multiplier count does not match clause length";
        return false;
    }
    SMTAffineTerm sum;
    bool any_strict = false;
    for (size_t i = 0; i < lits.size(); ++i) {
        if (coeffs[i].is_zero()) continue;
        SMTAffineTerm a; bool st = false, ieq = false;
        if (!negated_arith_lit_to_affine(lits[i], a, st, ieq)) return true;
        if (!ieq && coeffs[i].signum() < 0) {
            out_error = ":farkas has negative multiplier on inequality literal";
            return false;
        }
        sum.add(coeffs[i], a);
        if (!ieq && st) any_strict = true;
    }
    if (!sum.is_constant()) {
        // Handle 1-literal integer GCD / non-integral equality infeasibility
        // (e.g. j = 2.5, (1/3)*x = 1/2, 256*@div.0 = 1) emitted with an LAAnnotation.
        if (lits.size() == 1) {
            SMTAffineTerm a; bool st = false, ieq = false;
            if (negated_arith_lit_to_affine(lits[0], a, st, ieq) && ieq && !a.summands().empty()) {
                auto is_int_valued = [](Term* t) -> bool {
                    t = unwrap_annot(t);
                    if (!t) return false;
                    if (t->sort()->real_sort()->is_int_sort()) return true;
                    return t->is_application() && t->as_app()->function()->name() == smtlib::TO_REAL &&
                           t->as_app()->num_params() == 1 &&
                           t->as_app()->param(0)->sort()->real_sort()->is_int_sort();
                };
                bool all_int = true;
                BigInt lcm_den(1);
                for (const auto& ent : a.summands()) {
                    if (!is_int_valued(ent.key)) { all_int = false; break; }
                    lcm_den = BigInt::lcm(lcm_den, ent.value.denominator().abs());
                }
                if (all_int && !lcm_den.is_zero()) {
                    BigInt g(0);
                    for (const auto& ent : a.summands()) {
                        BigInt mi = ent.value.mul(Rational::value_of(lcm_den)).numerator().abs();
                        g = g.is_zero() ? mi : BigInt::gcd(g, mi);
                    }
                    if (!g.is_zero()) {
                        Rational scaled_rhs = a.constant().negate().mul(Rational::value_of(lcm_den)).div(Rational::value_of(g));
                        if (!scaled_rhs.is_integral()) return true;
                    }
                }
            }
        }
        out_error = ":farkas linear combination did not cancel all variables";
        return false;
    }
    int sg = sum.constant().signum();
    if (sg > 0 || (sg == 0 && any_strict)) return true;
    out_error = ":farkas constant term is not contradictory: " + sum.constant().to_string();
    return false;
}

bool verify_arith_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error) {
    if (lits.empty()) {
        out_error = std::string(resolute_rule_name(rule)) + " axiom has empty clause";
        return false;
    }
    auto has_fn = [&](std::string_view name) {
        for (Term* l : lits) {
            std::vector<Term*> st{l};
            while (!st.empty()) {
                Term* t = unwrap_annot(st.back()); st.pop_back();
                if (!t || !t->is_application()) continue;
                if (t->as_app()->function()->name() == name) return true;
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
        return false;
    };
    auto has_denom_zero_guard = [&](Term* denom) -> bool {
        denom = unwrap_annot(denom);
        if (!denom) return false;
        for (Term* l : lits) {
            bool neg = false;
            Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (neg || !is_eq_pair(atom, a, b)) continue;
            a = unwrap_annot(a); b = unwrap_annot(b);
            if ((a == denom && b->is_constant() && b->as_const()->rational().is_zero()) ||
                (b == denom && a->is_constant() && a->as_const()->rational().is_zero())) {
                return true;
            }
        }
        return false;
    };
    switch (rule) {
        case ResoluteRule::TRICHOTOMY: {
            // Exact 3-way trichotomy over identical (or non-zero scaled / Int-tightened)
            // affine difference `de = ea - eb`:
            // `(de < 0) \/ (de = 0) \/ (de > 0)`.
            auto match_nonzero_scale = [](const SMTAffineTerm& a, const SMTAffineTerm& b, Rational& out_k) -> bool {
                if (a.summands().size() != b.summands().size() || b.summands().empty()) return false;
                const auto& fe = *b.summands().begin();
                const Rational* ap = a.summands().find_ptr(fe.key);
                if (!ap || ap->is_zero() || fe.value.is_zero()) return false;
                Rational k = ap->div(fe.value);
                if (k.is_zero()) return false;
                if (a.constant() != k.mul(b.constant())) return false;
                for (const auto& ent : b.summands()) {
                    const Rational* av = a.summands().find_ptr(ent.key);
                    if (!av || *av != k.mul(ent.value)) return false;
                }
                out_k = std::move(k);
                return true;
            };
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                Term *ea = nullptr, *eb = nullptr;
                if (neg || !is_eq_pair(atom, ea, eb) ||
                    !ea->sort()->is_numeric_sort() || !eb->sort()->is_numeric_sort()) continue;
                SMTAffineTerm de = SMTAffineTerm::from_term(ea);
                de.add(Rational::mone(), SMTAffineTerm::from_term(eb));
                if (de.is_zero()) return true;
                // Using `negated_arith_lit_to_affine`, each other literal's negation yields
                // `aff <= 0` (already Int-tightened when operands are Int):
                //   aff == k * de with k > 0  =>  negated l2 implies de <= 0
                //   aff == k * de with k < 0  =>  negated l2 implies de >= 0
                bool has_le = false, has_ge = false;
                for (Term* l2 : lits) {
                    if (l2 == l) continue;
                    SMTAffineTerm aff;
                    bool st = false, ieq = false;
                    if (!negated_arith_lit_to_affine(l2, aff, st, ieq) || ieq) continue;
                    Rational k;
                    if (match_nonzero_scale(aff, de, k)) {
                        if (k.signum() > 0) has_le = true;
                        else if (k.signum() < 0) has_ge = true;
                    }
                }
                if (has_le && has_ge) return true;
            }
            out_error = ":trichotomy requires matching <, =, > literals on the same expression";
            return false;
        }
        case ResoluteRule::TOTAL: {
            // Exact totality: `(a <= b) \/ (b < a)` or `(a <= b) \/ (b <= a)` on the same affine diff.
            std::vector<std::pair<SMTAffineTerm, bool>> ineqs;
            for (Term* l : lits) {
                SMTAffineTerm a; bool st = false, ieq = false;
                if (negated_arith_lit_to_affine(l, a, st, ieq) && !ieq) {
                    ineqs.emplace_back(a, st);
                }
            }
            for (size_t i = 0; i < ineqs.size(); ++i) {
                for (size_t j = i + 1; j < ineqs.size(); ++j) {
                    SMTAffineTerm sum = ineqs[i].first;
                    sum.add(Rational::one(), ineqs[j].first);
                    if (sum.is_constant()) {
                        int sg = sum.constant().signum();
                        if (sg > 0 || (sg == 0 && (ineqs[i].second || ineqs[j].second))) return true;
                    }
                }
            }
            out_error = ":total requires complementary ordering literals on the same expression";
            return false;
        }
        case ResoluteRule::TOTAL_INT: {
            std::vector<SMTAffineTerm> ineqs;
            for (Term* l : lits) {
                SMTAffineTerm a; bool st = false, ieq = false;
                if (negated_arith_lit_to_affine(l, a, st, ieq) && !ieq) {
                    ineqs.push_back(a);
                }
            }
            for (size_t i = 0; i < ineqs.size(); ++i) {
                for (size_t j = i + 1; j < ineqs.size(); ++j) {
                    SMTAffineTerm sum = ineqs[i];
                    sum.add(Rational::one(), ineqs[j]);
                    if (sum.is_constant() && sum.constant().signum() > 0) return true;
                }
            }
            out_error = ":total-int bounds do not form a valid integer gap";
            return false;
        }
        case ResoluteRule::POLY_PLUS:
        case ResoluteRule::POLY_MUL: {
            // Exact multivariate polynomial normalizer for verifying :poly+ and :poly*
            auto expand_poly = [](Term* root) {
                using Mon = std::vector<Term*>; // sorted factor Term*s
                struct MonLess {
                    bool operator()(const Mon& a, const Mon& b) const noexcept {
                        if (a.size() != b.size()) return a.size() < b.size();
                        for (size_t i = 0; i < a.size(); ++i) {
                            if (a[i]->id() != b[i]->id()) return a[i]->id() < b[i]->id();
                        }
                        return false;
                    }
                };
                using Poly = std::map<Mon, Rational, MonLess>;
                auto add_p = [](Poly& dst, const Poly& src, const Rational& scale) {
                    if (scale.is_zero()) return;
                    for (const auto& [m, c] : src) {
                        Rational nv = dst[m].add(c.mul(scale));
                        if (nv.is_zero()) dst.erase(m);
                        else dst[m] = nv;
                    }
                };
                auto mul_p = [](const Poly& a, const Poly& b) {
                    Poly out;
                    for (const auto& [ma, ca] : a) {
                        for (const auto& [mb, cb] : b) {
                            Mon m;
                            m.reserve(ma.size() + mb.size());
                            m.insert(m.end(), ma.begin(), ma.end());
                            m.insert(m.end(), mb.begin(), mb.end());
                            std::sort(m.begin(), m.end(), [](Term* x, Term* y) { return x->id() < y->id(); });
                            Rational nv = out[m].add(ca.mul(cb));
                            if (nv.is_zero()) out.erase(m);
                            else out[m] = nv;
                        }
                    }
                    return out;
                };
                std::function<bool(Term*, Poly&, int)> go = [&](Term* t, Poly& out, int depth) -> bool {
                    t = unwrap_annot(t);
                    if (!t || depth > 24) return false;
                    if (t->is_constant()) {
                        const Rational& r = t->as_const()->rational();
                        if (!r.is_zero()) out[{}] = r;
                        return true;
                    }
                    if (t->is_application()) {
                        auto* app = t->as_app();
                        std::string_view fn = app->function()->name();
                        if (fn == smtlib::PLUS) {
                            for (Term* p : app->parameters()) {
                                Poly sp; if (!go(p, sp, depth + 1)) return false;
                                add_p(out, sp, Rational::one());
                            }
                            return true;
                        }
                        if (fn == smtlib::MINUS) {
                            if (app->num_params() == 1) {
                                Poly sp; if (!go(app->param(0), sp, depth + 1)) return false;
                                add_p(out, sp, Rational::mone());
                                return true;
                            }
                            Poly p0; if (!go(app->param(0), p0, depth + 1)) return false;
                            add_p(out, p0, Rational::one());
                            for (size_t i = 1; i < app->num_params(); ++i) {
                                Poly sp; if (!go(app->param(i), sp, depth + 1)) return false;
                                add_p(out, sp, Rational::mone());
                            }
                            return true;
                        }
                        if (fn == smtlib::MUL && app->num_params() <= 6) {
                            Poly acc; acc[{}] = Rational::one();
                            for (Term* p : app->parameters()) {
                                Poly sp; if (!go(p, sp, depth + 1)) return false;
                                acc = mul_p(acc, sp);
                                if (acc.size() > 64) return false;
                            }
                            out = std::move(acc);
                            return true;
                        }
                    }
                    out[{t}] = Rational::one();
                    return true;
                };
                Poly res;
                bool ok = go(root, res, 0);
                return std::make_pair(ok, std::move(res));
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b) &&
                    a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                    if (rule == ResoluteRule::POLY_PLUS &&
                        !(SMTAffineTerm::from_term(a) == SMTAffineTerm::from_term(b))) {
                        out_error = ":poly+ equality mismatch";
                        return false;
                    }
                    if (rule == ResoluteRule::POLY_MUL) {
                        auto [oka, pa] = expand_poly(a);
                        auto [okb, pb] = expand_poly(b);
                        if (!oka || !okb || pa != pb) {
                            out_error = ":poly* polynomial equality mismatch";
                            return false;
                        }
                    }
                    return true;
                }
            }
            out_error = std::string(resolute_rule_name(rule)) + " missing numeric equality";
            return false;
        }
        case ResoluteRule::MULPOS: {
            // Require a positive product inequality together with sign guards on its factors,
            // e.g. `(<= a 0) \/ (<= b 0) \/ (<= 0 (* a b))` (or `<` / `>=` / `>` equivalents).
            auto get_sign_bound = [](Term* l, Term*& out_term, bool& out_is_pos, bool& out_strict) -> bool {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                if (!atom || !atom->is_application() || atom->as_app()->num_params() != 2) return false;
                std::string_view fn = atom->as_app()->function()->name();
                if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ && fn != smtlib::GT) return false;
                bool flip = (fn == smtlib::GEQ || fn == smtlib::GT);
                bool strict = (fn == smtlib::LT || fn == smtlib::GT);
                SMTAffineTerm d = SMTAffineTerm::from_term(atom->as_app()->param(flip ? 1 : 0));
                d.add(Rational::mone(), SMTAffineTerm::from_term(atom->as_app()->param(flip ? 0 : 1)));
                if (neg) { d.negate(); strict = !strict; }
                if (!d.constant().is_zero() || d.num_summands() != 1) return false;
                const auto& se = *d.summands().begin();
                out_term = unwrap_annot(se.key);
                out_is_pos = (se.value.signum() < 0); // -t <= 0  <=>  t >= 0
                out_strict = strict;
                return true;
            };
            for (Term* l : lits) {
                Term* prod = nullptr; bool p_pos = false, p_strict = false;
                if (!get_sign_bound(l, prod, p_pos, p_strict) || !prod || !prod->is_application() ||
                    prod->as_app()->function()->name() != smtlib::MUL || prod->as_app()->num_params() < 2) {
                    continue;
                }
                int neg_sign_count = 0;
                bool all_guarded = true;
                for (Term* fac : prod->as_app()->parameters()) {
                    fac = unwrap_annot(fac);
                    if (fac->is_constant()) {
                        int sg = fac->as_const()->rational().signum();
                        if (sg == 0) { all_guarded = false; break; }
                        if (sg < 0) ++neg_sign_count;
                        continue;
                    }
                    bool found = false;
                    for (Term* lg : lits) {
                        if (lg == l) continue;
                        Term* gt = nullptr; bool g_pos = false, g_strict = false;
                        if (!get_sign_bound(lg, gt, g_pos, g_strict) || gt != fac) continue;
                        // In a clause `neg_guard \/ pos_conclusion`, `!g_pos` guards `fac > 0`.
                        if (g_pos) ++neg_sign_count;
                        found = true;
                        break;
                    }
                    if (!found) { all_guarded = false; break; }
                }
                if (all_guarded && ((p_pos && (neg_sign_count % 2 == 0)) || (!p_pos && (neg_sign_count % 2 == 1)))) {
                    return true;
                }
            }
            out_error = ":mulpos missing matching product sign guards";
            return false;
        }
        case ResoluteRule::TO_INT_HIGH:
        case ResoluteRule::TO_INT_LOW: {
            if (!has_fn(smtlib::TO_INT)) {
                out_error = std::string(resolute_rule_name(rule)) + " missing to_int term";
                return false;
            }
            // Exact MinimalProofChecker reduction:
            //   :to_int-high: to_real(to_int(x)) <= x       <=> to_real(to_int(x)) - x <= 0
            //   :to_int-low : x - 1 < to_real(to_int(x))   <=> x - to_real(to_int(x)) - 1 < 0
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                if (!atom || !atom->is_application() || atom->as_app()->num_params() != 2) continue;
                std::string_view fn = atom->as_app()->function()->name();
                if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ && fn != smtlib::GT) continue;
                bool flip = (fn == smtlib::GEQ || fn == smtlib::GT);
                bool strict = (fn == smtlib::LT || fn == smtlib::GT);
                SMTAffineTerm d = SMTAffineTerm::from_term(atom->as_app()->param(flip ? 1 : 0));
                d.add(Rational::mone(), SMTAffineTerm::from_term(atom->as_app()->param(flip ? 0 : 1)));
                if (neg) {
                    d.negate();
                    strict = !strict;
                }
                for (const auto& se : d.summands()) {
                    Term* k = unwrap_annot(se.key);
                    if (!k || !k->is_application()) continue;
                    // SMTAffineTerm::from_term strips to_real, so summand keys are (to_int x) directly.
                    Term* inner = (k->as_app()->function()->name() == smtlib::TO_REAL &&
                                   k->as_app()->num_params() == 1)
                        ? unwrap_annot(k->as_app()->param(0))
                        : k;
                    if (!inner || !inner->is_application() ||
                        inner->as_app()->function()->name() != smtlib::TO_INT ||
                        inner->as_app()->num_params() != 1) continue;
                    Term* x = inner->as_app()->param(0);
                    if (rule == ResoluteRule::TO_INT_HIGH) {
                        SMTAffineTerm exp = SMTAffineTerm::from_term(inner);
                        exp.add(Rational::mone(), SMTAffineTerm::from_term(x));
                        if (!strict && d == exp) return true;
                    } else {
                        SMTAffineTerm exp = SMTAffineTerm::from_term(x);
                        exp.add(Rational::mone(), SMTAffineTerm::from_term(inner));
                        exp.add(Rational::mone());
                        if (strict && d == exp) return true;
                    }
                }
            }
            out_error = std::string(resolute_rule_name(rule)) + " failed exact to_real(to_int(x)) bound reduction";
            return false;
        }
        case ResoluteRule::TO_REAL_DEF:
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b) &&
                    a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort() &&
                    (is_app_named(a, smtlib::TO_REAL) || is_app_named(b, smtlib::TO_REAL)) &&
                    SMTAffineTerm::from_term(a) == SMTAffineTerm::from_term(b)) {
                    return true;
                }
            }
            out_error = ":to_real-def missing valid (= (to_real x) x) equality";
            return false;
        case ResoluteRule::DIVIDE_DEF:
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                auto match_divdef = [&](Term* mul_t, Term* num_t) -> bool {
                    mul_t = unwrap_annot(mul_t);
                    num_t = unwrap_annot(num_t);
                    if (!mul_t || !mul_t->is_application() || mul_t->as_app()->function()->name() != smtlib::MUL ||
                        mul_t->as_app()->num_params() != 2) return false;
                    auto chk = [&](Term* div_t, Term* d_t) {
                        div_t = unwrap_annot(div_t);
                        d_t = unwrap_annot(d_t);
                        if (!div_t || !div_t->is_application() || div_t->as_app()->function()->name() != smtlib::DIVIDE ||
                            div_t->as_app()->num_params() != 2) return false;
                        if (unwrap_annot(div_t->as_app()->param(0)) != num_t ||
                            unwrap_annot(div_t->as_app()->param(1)) != d_t) return false;
                        if (d_t->is_constant()) return !d_t->as_const()->rational().is_zero();
                        return has_denom_zero_guard(d_t);
                    };
                    return chk(mul_t->as_app()->param(0), mul_t->as_app()->param(1)) ||
                           chk(mul_t->as_app()->param(1), mul_t->as_app()->param(0));
                };
                if (match_divdef(a, b) || match_divdef(b, a)) return true;
            }
            out_error = ":/def requires (= (* d (/ n d)) n) with nonzero constant d or (= d 0) guard";
            return false;
        case ResoluteRule::DIV_LOW:
        case ResoluteRule::DIV_HIGH: {
            if (!has_fn(smtlib::DIV)) {
                out_error = std::string(resolute_rule_name(rule)) + " missing div term";
                return false;
            }
            // Exact MinimalProofChecker reduction for constant integer k != 0:
            //   :div-low : k * (div x k) - x <= 0
            //   :div-high: x - k * (div x k) - |k| < 0  (or x - k * (div x k) - (|k| - 1) <= 0)
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                if (!atom || !atom->is_application() || atom->as_app()->num_params() != 2) continue;
                std::string_view fn = atom->as_app()->function()->name();
                if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ && fn != smtlib::GT) continue;
                bool flip = (fn == smtlib::GEQ || fn == smtlib::GT);
                bool strict = (fn == smtlib::LT || fn == smtlib::GT);
                SMTAffineTerm d = SMTAffineTerm::from_term(atom->as_app()->param(flip ? 1 : 0));
                d.add(Rational::mone(), SMTAffineTerm::from_term(atom->as_app()->param(flip ? 0 : 1)));
                if (neg) {
                    d.negate();
                    strict = !strict;
                }
                for (const auto& se : d.summands()) {
                    Term* qt = unwrap_annot(se.key);
                    if (!qt || !qt->is_application()) continue;
                    // Case 1: constant integer denominator `k * (div x k)`
                    if (qt->as_app()->function()->name() == smtlib::DIV && qt->as_app()->num_params() == 2) {
                        Term* x = qt->as_app()->param(0);
                        Term* denom = unwrap_annot(qt->as_app()->param(1));
                        if (denom && denom->is_constant() && denom->as_const()->rational().is_integral()) {
                            Rational kv = denom->as_const()->rational();
                            if (kv.is_zero()) continue;
                            if (rule == ResoluteRule::DIV_LOW) {
                                SMTAffineTerm exp(qt);
                                exp.mul(kv);
                                exp.add(Rational::mone(), SMTAffineTerm::from_term(x));
                                if (!strict && d == exp) return true;
                            } else {
                                Rational abs_k = kv.abs();
                                SMTAffineTerm base = SMTAffineTerm::from_term(x);
                                SMTAffineTerm kq(qt);
                                kq.mul(kv);
                                base.add(Rational::mone(), kq);
                                SMTAffineTerm exp_lt = base;
                                exp_lt.add(abs_k.negate());
                                SMTAffineTerm exp_le = base;
                                exp_le.add(Rational::one().sub(abs_k));
                                if ((strict && d == exp_lt) || (!strict && d == exp_le)) return true;
                            }
                        }
                        continue;
                    }
                    // Case 2: symbolic denominator `(* denom (div x denom))` guarded by `(= denom 0)`
                    if (qt->as_app()->function()->name() == smtlib::MUL && qt->as_app()->num_params() == 2) {
                        auto try_sym_div = [&](Term* div_t, Term* denom) -> bool {
                            div_t = unwrap_annot(div_t);
                            denom = unwrap_annot(denom);
                            if (!div_t || !denom || !div_t->is_application() ||
                                div_t->as_app()->function()->name() != smtlib::DIV ||
                                div_t->as_app()->num_params() != 2) return false;
                            if (unwrap_annot(div_t->as_app()->param(1)) != denom) return false;
                            if (!has_denom_zero_guard(denom)) return false;
                            Term* x = unwrap_annot(div_t->as_app()->param(0));
                            if (rule == ResoluteRule::DIV_LOW) {
                                SMTAffineTerm exp(qt);
                                exp.add(Rational::mone(), SMTAffineTerm::from_term(x));
                                return !strict && d == exp;
                            } else {
                                SMTAffineTerm exp = SMTAffineTerm::from_term(x);
                                exp.add(Rational::mone(), SMTAffineTerm(qt));
                                SMTAffineTerm exp_pos = exp; exp_pos.add(Rational::mone(), SMTAffineTerm(denom));
                                SMTAffineTerm exp_neg = exp; exp_neg.add(Rational::one(), SMTAffineTerm(denom));
                                return strict && (d == exp_pos || d == exp_neg);
                            }
                        };
                        if (try_sym_div(qt->as_app()->param(0), qt->as_app()->param(1)) ||
                            try_sym_div(qt->as_app()->param(1), qt->as_app()->param(0))) {
                            return true;
                        }
                    }
                }
            }
            out_error = std::string(resolute_rule_name(rule)) + " failed exact div bound reduction";
            return false;
        }
        case ResoluteRule::MOD_DEF: {
            if (!has_fn(smtlib::MOD)) {
                out_error = ":mod-def missing mod term";
                return false;
            }
            // Exact MinimalProofChecker reduction:
            //   x = k * (div x k) + (mod x k)   (or exact range bound 0 <= (mod x k) < |k|)
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    SMTAffineTerm d = SMTAffineTerm::from_term(a);
                    d.add(Rational::mone(), SMTAffineTerm::from_term(b));
                    SMTAffineTerm neg_d = d;
                    neg_d.negate();
                    bool saw_mod = false, saw_div = false;
                    for (const auto& se : d.summands()) {
                        Term* mt = unwrap_annot(se.key);
                        if (!mt || !mt->is_application()) continue;
                        std::string_view fn = mt->as_app()->function()->name();
                        if (fn == smtlib::DIV) saw_div = true;
                        if (fn == smtlib::MUL && mt->as_app()->num_params() == 2) {
                            Term* p0 = unwrap_annot(mt->as_app()->param(0));
                            Term* p1 = unwrap_annot(mt->as_app()->param(1));
                            if (is_app_named(p0, smtlib::DIV) || is_app_named(p1, smtlib::DIV)) saw_div = true;
                        }
                        if (fn != smtlib::MOD || mt->as_app()->num_params() != 2) continue;
                        if (se.value.abs() != Rational::one()) continue;
                        saw_mod = true;
                        Term* x = mt->as_app()->param(0);
                        Term* denom = unwrap_annot(mt->as_app()->param(1));
                        if (denom && denom->is_constant() && denom->as_const()->rational().is_integral()) {
                            Rational kv = denom->as_const()->rational();
                            if (kv.is_zero()) continue;
                            // Match x - k * div_term - mod_term == 0 (up to sign)
                            for (const auto& se2 : d.summands()) {
                                Term* qt = unwrap_annot(se2.key);
                                if (!qt || !qt->is_application() || qt->as_app()->function()->name() != smtlib::DIV ||
                                    qt->as_app()->num_params() != 2) continue;
                                if (qt->as_app()->param(0) != x || qt->as_app()->param(1) != denom) continue;
                                SMTAffineTerm exp = SMTAffineTerm::from_term(x);
                                SMTAffineTerm kq(qt);
                                kq.mul(kv);
                                exp.add(Rational::mone(), kq);
                                exp.add(Rational::mone(), SMTAffineTerm(mt));
                                if (d == exp || neg_d == exp) return true;
                            }
                        }
                    }
                    if (saw_mod && saw_div) {
                        // Allow symbolic denominator form `a = b*(div a b) + (mod a b)` only when `(= b 0)` guards it.
                        for (const auto& se : d.summands()) {
                            Term* mt = unwrap_annot(se.key);
                            if (!mt || !mt->is_application() || mt->as_app()->function()->name() != smtlib::MOD ||
                                mt->as_app()->num_params() != 2) continue;
                            Term* x = unwrap_annot(mt->as_app()->param(0));
                            Term* denom = unwrap_annot(mt->as_app()->param(1));
                            if (denom && denom->is_constant() && denom->as_const()->rational().is_integral()) continue;
                            if (!has_denom_zero_guard(denom)) continue;
                            for (const auto& se2 : d.summands()) {
                                Term* mul_t = unwrap_annot(se2.key);
                                if (!mul_t || !mul_t->is_application() || mul_t->as_app()->function()->name() != smtlib::MUL ||
                                    mul_t->as_app()->num_params() != 2) continue;
                                auto is_div_pair = [&](Term* dt, Term* d2) {
                                    dt = unwrap_annot(dt); d2 = unwrap_annot(d2);
                                    return d2 == denom && dt && dt->is_application() &&
                                           dt->as_app()->function()->name() == smtlib::DIV &&
                                           dt->as_app()->num_params() == 2 &&
                                           unwrap_annot(dt->as_app()->param(0)) == x &&
                                           unwrap_annot(dt->as_app()->param(1)) == denom;
                                };
                                if (!is_div_pair(mul_t->as_app()->param(0), mul_t->as_app()->param(1)) &&
                                    !is_div_pair(mul_t->as_app()->param(1), mul_t->as_app()->param(0))) continue;
                                SMTAffineTerm exp = SMTAffineTerm::from_term(x);
                                exp.add(Rational::mone(), SMTAffineTerm(mul_t));
                                exp.add(Rational::mone(), SMTAffineTerm(mt));
                                if (d == exp || neg_d == exp) return true;
                            }
                        }
                    }
                }
                if (atom && atom->is_application() && atom->as_app()->num_params() == 2) {
                    std::string_view fn = atom->as_app()->function()->name();
                    if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ && fn != smtlib::GT) continue;
                    bool flip = (fn == smtlib::GEQ || fn == smtlib::GT);
                    bool strict = (fn == smtlib::LT || fn == smtlib::GT);
                    SMTAffineTerm d = SMTAffineTerm::from_term(atom->as_app()->param(flip ? 1 : 0));
                    d.add(Rational::mone(), SMTAffineTerm::from_term(atom->as_app()->param(flip ? 0 : 1)));
                    if (neg) { d.negate(); strict = !strict; }
                    for (const auto& se : d.summands()) {
                        Term* mt = unwrap_annot(se.key);
                        if (!mt || !mt->is_application() || mt->as_app()->function()->name() != smtlib::MOD ||
                            mt->as_app()->num_params() != 2) continue;
                        Term* denom = unwrap_annot(mt->as_app()->param(1));
                        if (d.num_summands() == 1 && !strict && se.value == Rational::mone() && d.constant().is_zero()) {
                            bool non_zero_d = (denom && denom->is_constant() &&
                                               denom->as_const()->rational().is_integral() &&
                                               !denom->as_const()->rational().is_zero());
                            if (non_zero_d || has_denom_zero_guard(denom)) return true; // 0 <= (mod x k)
                        }
                        if (denom && denom->is_constant() && denom->as_const()->rational().is_integral()) {
                            Rational abs_k = denom->as_const()->rational().abs();
                            if (!abs_k.is_zero() && d.num_summands() == 1 && se.value == Rational::one() &&
                                ((strict && d.constant() == abs_k.negate()) ||
                                 (!strict && d.constant() == Rational::one().sub(abs_k)))) {
                                return true; // (mod x k) < |k| or <= |k| - 1
                            }
                        }
                    }
                }
            }
            out_error = ":mod-def failed exact mod equality or range bound reduction";
            return false;
        }
        case ResoluteRule::DIVISIBLE_LCM: {
            // Each literal must be (+/-)(= (- base (* k q)) 0) or (+/-)(= (mod base k) 0)
            // with positive integral k and identical `base`. Sound iff lcm(neg_ks) % pos_k == 0
            // for some positive literal (or some neg_k % pos_k == 0).
            auto extract_div_lit = [](Term* lit, bool& is_neg, Term*& out_base, BigInt& out_k) -> bool {
                Term* atom = strip_neg(lit, is_neg);
                Term *a = nullptr, *b = nullptr;
                if (!is_eq_pair(atom, a, b)) return false;
                auto check_zero_side = [&](Term* expr, Term* z) -> bool {
                    if (!z || !z->is_constant() || !z->as_const()->rational().is_zero()) return false;
                    // Form 1: (= (mod base k) 0)
                    Term* ue = unwrap_annot(expr);
                    if (ue && ue->is_application() && ue->as_app()->function()->name() == smtlib::MOD &&
                        ue->as_app()->num_params() == 2) {
                        Term* kt = unwrap_annot(ue->as_app()->param(1));
                        if (kt && kt->is_constant() && kt->as_const()->rational().is_integral()) {
                            BigInt kv = kt->as_const()->rational().numerator().abs();
                            if (kv.signum() > 0) {
                                out_base = unwrap_annot(ue->as_app()->param(0));
                                out_k = kv;
                                return out_base != nullptr;
                            }
                        }
                    }
                    // Form 2: (= (- base (* k q)) 0) (or (+ base (* (- k) q)))
                    SMTAffineTerm aff = SMTAffineTerm::from_term(ue);
                    if (!aff.constant().is_zero() || aff.num_summands() != 2) return false;
                    Term* cand_base = nullptr;
                    BigInt cand_k(0);
                    int unit_cnt = 0;
                    int mult_cnt = 0;
                    for (const auto& se : aff.summands()) {
                        if (!se.value.is_integral()) return false;
                        BigInt ac = se.value.numerator().abs();
                        if (ac.is_one()) {
                            cand_base = se.key;
                            ++unit_cnt;
                        } else if (ac.signum() > 0) {
                            cand_k = ac;
                            ++mult_cnt;
                        }
                    }
                    if (unit_cnt == 1 && mult_cnt == 1 && cand_base && cand_k.signum() > 0) {
                        out_base = cand_base;
                        out_k = cand_k;
                        return true;
                    }
                    return false;
                };
                return check_zero_side(a, b) || check_zero_side(b, a);
            };
            Term* common_base = nullptr;
            std::vector<BigInt> pos_ks, neg_ks;
            for (Term* l : lits) {
                bool is_neg = false;
                Term* base = nullptr;
                BigInt k(0);
                if (!extract_div_lit(l, is_neg, base, k)) {
                    out_error = ":divisible-lcm literal is not a canonical divisibility equality";
                    return false;
                }
                if (!common_base) common_base = base;
                else if (common_base != base) {
                    out_error = ":divisible-lcm literals do not share a common base term";
                    return false;
                }
                if (is_neg) neg_ks.push_back(k);
                else pos_ks.push_back(k);
            }
            if (pos_ks.empty() || neg_ks.empty()) {
                out_error = ":divisible-lcm requires both negative premise(s) and positive conclusion";
                return false;
            }
            BigInt neg_lcm(1);
            for (const BigInt& nk : neg_ks) neg_lcm = BigInt::lcm(neg_lcm, nk);
            for (const BigInt& pk : pos_ks) {
                if ((neg_lcm % pk).is_zero()) return true;
            }
            out_error = ":divisible-lcm lcm of premises is not divisible by conclusion modulus";
            return false;
        }
        default:
            return true;
    }
}

} // namespace helix::resolute_detail
