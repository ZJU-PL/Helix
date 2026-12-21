#include "proof/alethe_proof.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/print_term.hpp"
#include "logic/rational.hpp"
#include "logic/smtlib_constants.hpp"
#include "proof/resolute_rules.hpp"

#include <algorithm>
#include <cctype>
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

bool is_app_named(Term* t, std::string_view name) {
    t = unwrap_annot(t);
    return t && t->is_application() && t->as_app()->function()->name() == name;
}

std::string fmt_term(const Term* t) {
    return print_term::format_term(t, false);
}

std::string fmt_clause(const std::vector<Term*>& lits) {
    if (lits.empty()) return "(cl)";
    std::string out = "(cl";
    for (Term* l : lits) {
        out.push_back(' ');
        out += fmt_term(l);
    }
    out.push_back(')');
    return out;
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

bool negated_arith_lit_to_affine(Term* lit_term, SMTAffineTerm& out_aff,
                                 bool& out_strict, bool& out_is_eq) {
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
    bool is_int = lhs->sort()->is_int_sort() && rhs->sort()->is_int_sort();
    std::string_view fn = a->function()->name();
    bool eff_pos = is_neg;
    SMTAffineTerm la = SMTAffineTerm::from_term(lhs);
    SMTAffineTerm ra = SMTAffineTerm::from_term(rhs);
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

bool is_exact_farkas(const std::vector<Term*>& lits, const std::vector<Rational>& coeffs) {
    if (lits.empty() || coeffs.size() != lits.size()) return false;
    SMTAffineTerm sum;
    bool any_strict = false;
    for (size_t i = 0; i < lits.size(); ++i) {
        if (coeffs[i].is_zero()) continue;
        SMTAffineTerm a; bool st = false, ieq = false;
        if (!negated_arith_lit_to_affine(lits[i], a, st, ieq)) return false;
        if (!ieq && coeffs[i].signum() < 0) return false;
        sum.add(coeffs[i], a);
        if (!ieq && st) any_strict = true;
    }
    if (!sum.is_constant()) return false;
    int sg = sum.constant().signum();
    return sg > 0 || (sg == 0 && any_strict);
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

bool match_exact_cong(const std::vector<Term*>& lits, bool& out_is_pred) {
    out_is_pred = false;
    Term *pl = nullptr, *pr = nullptr;
    std::vector<std::pair<Term*, Term*>> neg_eqs;
    for (Term* l : lits) {
        bool neg = false;
        Term* atom = strip_neg(l, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) return false;
        if (!neg) {
            if (pl) return false;
            pl = a; pr = b;
        } else {
            neg_eqs.emplace_back(a, b);
        }
    }
    if (!pl || !pr || !pl->is_application() || !pr->is_application()) return false;
    auto* al = pl->as_app();
    auto* ar = pr->as_app();
    if (al->function() != ar->function() || al->num_params() != ar->num_params() || al->num_params() == 0) {
        return false;
    }
    // Check that every differing argument pair matches a premise `(not (= a_i b_i))`.
    for (size_t i = 0; i < al->num_params(); ++i) {
        Term* a = al->param(i);
        Term* b = ar->param(i);
        if (a == b) continue;
        bool found = false;
        for (auto [na, nb] : neg_eqs) {
            if ((na == a && nb == b) || (na == b && nb == a)) { found = true; break; }
        }
        if (!found) return false;
    }
    out_is_pred = pl->sort()->real_sort()->is_bool_sort();
    return true;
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

AletheMapping map_axiom_to_alethe(Theory& th, ResoluteRule rule, const std::string& param,
                                  const std::vector<Term*>& lits) {
    auto lit_set_eq = [&](const std::vector<Term*>& expected) -> bool {
        if (lits.size() != expected.size()) return false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> s1(lits.begin(), lits.end());
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> s2(expected.begin(), expected.end());
        return s1 == s2;
    };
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
        case ResoluteRule::AND_MINUS:
            if (lits.size() == 2) {
                for (size_t k = 0; k < 2; ++k) {
                    bool neg = false;
                    Term* atom = strip_neg(lits[k], neg);
                    if (!neg || !is_app_named(atom, smtlib::AND)) continue;
                    auto ps = atom->as_app()->parameters();
                    Term* other = lits[1 - k];
                    for (size_t i = 0; i < ps.size(); ++i) {
                        if (norm_lit(th, ps[i]) == other) {
                            return {"and_pos", std::to_string(i), false, ""};
                        }
                    }
                }
            }
            return hole();
        case ResoluteRule::AND_PLUS:
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                if (neg || !is_app_named(atom, smtlib::AND)) continue;
                std::vector<Term*> exp{norm_lit(th, atom)};
                for (Term* p : atom->as_app()->parameters()) exp.push_back(neg_norm_lit(th, p));
                if (lit_set_eq(exp)) return {"and_neg", "", false, ""};
            }
            return hole();
        case ResoluteRule::OR_MINUS:
            for (Term* l : lits) {
                bool neg = false;
                Term* atom = strip_neg(l, neg);
                if (!neg || !is_app_named(atom, smtlib::OR)) continue;
                std::vector<Term*> exp{neg_norm_lit(th, atom)};
                for (Term* p : atom->as_app()->parameters()) exp.push_back(norm_lit(th, p));
                if (lit_set_eq(exp)) return {"or_pos", "", false, ""};
            }
            return hole();
        case ResoluteRule::OR_PLUS:
            if (lits.size() == 2) {
                for (size_t k = 0; k < 2; ++k) {
                    bool neg = false;
                    Term* atom = strip_neg(lits[k], neg);
                    if (neg || !is_app_named(atom, smtlib::OR)) continue;
                    auto ps = atom->as_app()->parameters();
                    Term* other = lits[1 - k];
                    for (size_t i = 0; i < ps.size(); ++i) {
                        if (neg_norm_lit(th, ps[i]) == other) {
                            return {"or_neg", std::to_string(i), false, ""};
                        }
                    }
                }
            }
            return hole();
        case ResoluteRule::IMP_MINUS:
            if (lits.size() == 3) {
                for (Term* l : lits) {
                    bool neg = false;
                    Term* atom = strip_neg(l, neg);
                    if (!neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() != 2) continue;
                    Term* a = atom->as_app()->param(0);
                    Term* b = atom->as_app()->param(1);
                    if (lit_set_eq({neg_norm_lit(th, atom), neg_norm_lit(th, a), norm_lit(th, b)})) {
                        return {"implies_pos", "", false, ""};
                    }
                }
            }
            return hole();
        case ResoluteRule::IMP_PLUS:
            if (lits.size() == 2) {
                for (size_t k = 0; k < 2; ++k) {
                    bool neg = false;
                    Term* atom = strip_neg(lits[k], neg);
                    if (neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() != 2) continue;
                    Term* a = atom->as_app()->param(0);
                    Term* b = atom->as_app()->param(1);
                    if (lits[1 - k] == norm_lit(th, a)) return {"implies_neg1", "", false, ""};
                    if (lits[1 - k] == neg_norm_lit(th, b)) return {"implies_neg2", "", false, ""};
                }
            }
            return hole();
        case ResoluteRule::XOR_MINUS:
            if (lits.size() == 3) {
                for (Term* l : lits) {
                    bool neg = false;
                    Term* atom = strip_neg(l, neg);
                    if (!neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() != 2) continue;
                    Term* a = atom->as_app()->param(0);
                    Term* b = atom->as_app()->param(1);
                    if (lit_set_eq({neg_norm_lit(th, atom), norm_lit(th, a), norm_lit(th, b)})) {
                        return {"xor_pos1", "", false, ""};
                    }
                    if (lit_set_eq({neg_norm_lit(th, atom), neg_norm_lit(th, a), neg_norm_lit(th, b)})) {
                        return {"xor_pos2", "", false, ""};
                    }
                }
            }
            return hole();
        case ResoluteRule::XOR_PLUS:
            if (lits.size() == 3) {
                for (Term* l : lits) {
                    bool neg = false;
                    Term* atom = strip_neg(l, neg);
                    if (neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() != 2) continue;
                    Term* a = atom->as_app()->param(0);
                    Term* b = atom->as_app()->param(1);
                    if (lit_set_eq({norm_lit(th, atom), norm_lit(th, a), neg_norm_lit(th, b)})) {
                        return {"xor_neg1", "", false, ""};
                    }
                    if (lit_set_eq({norm_lit(th, atom), neg_norm_lit(th, a), norm_lit(th, b)})) {
                        return {"xor_neg2", "", false, ""};
                    }
                }
            }
            return hole();
        case ResoluteRule::IFF_MINUS1:
        case ResoluteRule::IFF_MINUS2:
        case ResoluteRule::EQ_MINUS:
            if (lits.size() == 3) {
                for (Term* l : lits) {
                    bool neg = false;
                    Term* atom = strip_neg(l, neg);
                    Term *a = nullptr, *b = nullptr;
                    if (!neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) continue;
                    if (lit_set_eq({neg_norm_lit(th, atom), norm_lit(th, a), neg_norm_lit(th, b)})) {
                        return {"equiv_pos1", "", false, ""};
                    }
                    if (lit_set_eq({neg_norm_lit(th, atom), neg_norm_lit(th, a), norm_lit(th, b)})) {
                        return {"equiv_pos2", "", false, ""};
                    }
                }
            }
            return hole();
        case ResoluteRule::IFF_PLUS1:
        case ResoluteRule::IFF_PLUS2:
        case ResoluteRule::EQ_PLUS:
            if (lits.size() == 3) {
                for (Term* l : lits) {
                    bool neg = false;
                    Term* atom = strip_neg(l, neg);
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) continue;
                    if (lit_set_eq({norm_lit(th, atom), neg_norm_lit(th, a), neg_norm_lit(th, b)})) {
                        return {"equiv_neg1", "", false, ""};
                    }
                    if (lit_set_eq({norm_lit(th, atom), norm_lit(th, a), norm_lit(th, b)})) {
                        return {"equiv_neg2", "", false, ""};
                    }
                }
            }
            return hole();
        case ResoluteRule::ITE1:
        case ResoluteRule::ITE2:
            if (lits.size() == 3) {
                for (Term* l : lits) {
                    bool neg = false;
                    Term* atom = strip_neg(l, neg);
                    if (!is_app_named(atom, smtlib::ITE) || atom->as_app()->num_params() != 3) continue;
                    Term* c = atom->as_app()->param(0);
                    Term* t = atom->as_app()->param(1);
                    Term* e = atom->as_app()->param(2);
                    if (!t->sort()->real_sort()->is_bool_sort()) continue;
                    if (neg) {
                        if (lit_set_eq({neg_norm_lit(th, atom), norm_lit(th, c), norm_lit(th, e)})) {
                            return {"ite_pos1", "", false, ""};
                        }
                        if (lit_set_eq({neg_norm_lit(th, atom), neg_norm_lit(th, c), norm_lit(th, t)})) {
                            return {"ite_pos2", "", false, ""};
                        }
                    } else {
                        if (lit_set_eq({norm_lit(th, atom), norm_lit(th, c), neg_norm_lit(th, e)})) {
                            return {"ite_neg1", "", false, ""};
                        }
                        if (lit_set_eq({norm_lit(th, atom), neg_norm_lit(th, c), neg_norm_lit(th, t)})) {
                            return {"ite_neg2", "", false, ""};
                        }
                    }
                }
            }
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
            bool is_pred = false;
            if (match_exact_cong(lits, is_pred)) {
                return {is_pred ? "eq_congruent_pred" : "eq_congruent", "", false, ""};
            }
            if (match_exact_trans(lits)) return {"eq_transitive", "", false, ""};
            if (lits.size() == 1) {
                Term *a = nullptr, *b = nullptr;
                if (is_eq_pair(lits[0], a, b) && a == b) return {"eq_reflexive", "", false, ""};
            }
            return hole();
        }
        case ResoluteRule::FARKAS: {
            if (!param.empty()) {
                std::vector<Rational> cs = parse_coeff_list(param);
                if (is_exact_farkas(lits, cs)) {
                    std::string args;
                    for (size_t i = 0; i < cs.size(); ++i) {
                        if (i > 0) args.push_back(' ');
                        args += fmt_alethe_rational(cs[i]);
                    }
                    return {"la_generic", std::move(args), false, ""};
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
    }
    if (!e.is_atom && e.list.size() == 2 && e.list[0].is_atom && e.list[0].atom == "not") {
        const SExpr& inner = e.list[1];
        if (!inner.is_atom && inner.list.size() == 3 && inner.list[0].is_atom && inner.list[0].atom == "=") {
            std::string a = inner.list[1].to_string();
            std::string b = inner.list[2].to_string();
            if (b < a) return "(not (= " + b + " " + a + "))";
        }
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
                                              AletheStats* out_stats) {
    if (!resolute_proof) return {};
    AletheStats stats;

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
    size_t next_a = 0;
    size_t next_t = 0;

    auto emit_assume = [&](Term* formula) -> std::string {
        Term* raw = unwrap_annot(formula);
        auto it = assume_id_of_formula.find(raw);
        if (it != assume_id_of_formula.end()) return it->second;
        std::string id = "a" + std::to_string(next_a++);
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
        step_buf << "(anchor :step " << tid << ")\n";
        step_buf << "(assume " << aid << " " << pf << ")\n";
        step_buf << "(step " << sid << " " << pf << " :rule reordering :premises (" << aid << "))\n";
        step_buf << "(step " << tid << " " << fmt_clause(lits)
                 << " :rule subproof :discharge (" << aid << "))\n";
        ++stats.total_steps;
        ++stats.verified_rules;
        return tid;
    };

    // Helper: recognize `(= true p)` / `(not (= true p))` / `(= false p)` / `(not (= false p))`
    // as Helix's CC-encoded representation of Boolean literal `p` / `(not p)`.
    auto match_bool_proxy = [&](Term* lit, Term* target, bool want_neg, bool& need_bridge) -> bool {
        need_bridge = false;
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

    auto emit_bool_proxy_bridge = [&](Term* proxy_lit, Term* plain_target, bool want_neg) -> std::string {
        // Produces `(cl <proxy_lit> <(not) plain_target_opposite>)` so resolving with
        // `(cl <main> <plain_target>)` yields `(cl <main> <proxy_lit>)` in pure Alethe 2.0!
        bool neg = false;
        Term* atom = strip_neg(proxy_lit, neg);
        Term *a = nullptr, *b = nullptr;
        is_eq_pair(atom, a, b);
        bool is_true_side = (a == th.true_term() || b == th.true_term());
        Term* p_norm = norm_lit(th, plain_target);
        Term* np_norm = neg_norm_lit(th, plain_target);
        Term* plain_opp = want_neg ? p_norm : np_norm;
        std::string s_eq = "t" + std::to_string(next_t++);
        std::string s_res = "t" + std::to_string(next_t++);
        if (is_true_side) {
            std::string c_id = get_true_id();
            const char* r = neg ? "equiv_pos2" : "equiv_neg1";
            // `equiv_pos2`: (cl (not (= true p)) (not true) p)
            // `equiv_neg1`: (cl (= true p) (not true) (not p))
            step_buf << "(step " << s_eq << " (cl " << fmt_term(proxy_lit)
                     << " (not true) " << fmt_term(plain_opp) << ") :rule " << r << ")\n";
            step_buf << "(step " << s_res << " (cl " << fmt_term(proxy_lit)
                     << " " << fmt_term(plain_opp) << ") :rule resolution :premises (" << s_eq << " " << c_id << "))\n";
        } else {
            std::string c_id = get_false_id();
            const char* r = neg ? "equiv_pos1" : "equiv_neg2";
            // `equiv_pos1`: (cl (not (= false p)) false (not p))
            // `equiv_neg2`: (cl (= false p) false p)
            step_buf << "(step " << s_eq << " (cl " << fmt_term(proxy_lit)
                     << " false " << fmt_term(plain_opp) << ") :rule " << r << ")\n";
            step_buf << "(step " << s_res << " (cl " << fmt_term(proxy_lit)
                     << " " << fmt_term(plain_opp) << ") :rule resolution :premises (" << s_eq << " " << c_id << "))\n";
        }
        stats.total_steps += 2;
        ++stats.verified_rules;
        ++stats.resolution_steps;
        return s_res;
    };

    auto try_emit_bridged_core = [&](ResoluteRule rule, const std::vector<Term*>& lits) -> std::string {
        if (lits.size() != 2) return {};
        if (rule == ResoluteRule::AND_MINUS) {
            for (size_t k = 0; k < 2; ++k) {
                bool neg = false;
                Term* atom = strip_neg(lits[k], neg);
                if (!neg || !is_app_named(atom, smtlib::AND)) continue;
                auto ps = atom->as_app()->parameters();
                Term* other = lits[1 - k];
                for (size_t i = 0; i < ps.size(); ++i) {
                    bool need_bridge = false;
                    if (match_bool_proxy(other, ps[i], false, need_bridge) && need_bridge) {
                        std::string s_base = "t" + std::to_string(next_t++);
                        std::vector<Term*> base_lits{lits[k], norm_lit(th, ps[i])};
                        step_buf << "(step " << s_base << " " << fmt_clause(base_lits)
                                 << " :rule and_pos :args (" << i << "))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        std::string s_br = emit_bool_proxy_bridge(other, ps[i], false);
                        std::string s_out = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_out << " " << fmt_clause(lits)
                                 << " :rule resolution :premises (" << s_base << " " << s_br << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        return s_out;
                    }
                }
            }
        } else if (rule == ResoluteRule::OR_PLUS) {
            for (size_t k = 0; k < 2; ++k) {
                bool neg = false;
                Term* atom = strip_neg(lits[k], neg);
                if (neg || !is_app_named(atom, smtlib::OR)) continue;
                auto ps = atom->as_app()->parameters();
                Term* other = lits[1 - k];
                for (size_t i = 0; i < ps.size(); ++i) {
                    bool need_bridge = false;
                    if (match_bool_proxy(other, ps[i], true, need_bridge) && need_bridge) {
                        std::string s_base = "t" + std::to_string(next_t++);
                        std::vector<Term*> base_lits{lits[k], neg_norm_lit(th, ps[i])};
                        step_buf << "(step " << s_base << " " << fmt_clause(base_lits)
                                 << " :rule or_neg :args (" << i << "))\n";
                        ++stats.total_steps; ++stats.verified_rules;
                        std::string s_br = emit_bool_proxy_bridge(other, ps[i], true);
                        std::string s_out = "t" + std::to_string(next_t++);
                        step_buf << "(step " << s_out << " " << fmt_clause(lits)
                                 << " :rule resolution :premises (" << s_base << " " << s_br << "))\n";
                        ++stats.total_steps; ++stats.resolution_steps;
                        return s_out;
                    }
                }
            }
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
            std::string aid = emit_assume(arg);
            if (unit_or_leaves.count(node) || lits.size() <= 1) {
                unit_id[node] = aid;
            }
            if (lits.size() <= 1) {
                split_id[node] = aid;
            } else if (split_or_leaves.count(node) || !unit_or_leaves.count(node)) {
                std::string tid = "t" + std::to_string(next_t++);
                step_buf << "(step " << tid << " " << fmt_clause(lits)
                         << " :rule or :premises (" << aid << "))\n";
                ++stats.total_steps;
                ++stats.verified_rules;
                split_id[node] = tid;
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
            std::string emitted_id;
            // Handle 2-literal excluded middle `(cl (not F) F)` using a zero-hole Alethe subproof!
            if (lits.size() == 2 && (rule == ResoluteRule::NOT_PLUS || rule == ResoluteRule::NOT_MINUS ||
                                    rule == ResoluteRule::SYMM || rule == ResoluteRule::CONG ||
                                    rule == ResoluteRule::TRANS)) {
                if (auto comp = find_complementary_pair(th, lits)) {
                    emitted_id = emit_subproof_em(lits, *comp);
                }
            }
            if (emitted_id.empty()) {
                AletheMapping am = map_axiom_to_alethe(th, rule, param, lits);
                if (am.is_hole) {
                    emitted_id = try_emit_bridged_core(rule, lits);
                }
                if (emitted_id.empty() && am.is_hole && lits.size() == 2) {
                    if (auto comp = find_complementary_pair(th, lits)) {
                        emitted_id = emit_subproof_em(lits, *comp);
                    }
                }
                if (emitted_id.empty()) {
                    std::string tid = "t" + std::to_string(next_t++);
                    step_buf << "(step " << tid << " " << fmt_clause(lits) << " :rule " << am.rule;
                    if (!am.args.empty()) step_buf << " :args (" << am.args << ")";
                    step_buf << ")";
                    if (!am.comment.empty()) step_buf << " ; resolute-rule: " << am.comment;
                    step_buf << "\n";
                    ++stats.total_steps;
                    if (am.is_hole) ++stats.hole_steps;
                    else ++stats.verified_rules;
                    emitted_id = tid;
                }
            }
            split_id[node] = emitted_id;
            if (unit_or_leaves.count(node)) {
                // Emit an explicit singleton clause `(cl <raw_arg>)` so resolution steps
                // referencing this axiom as an unsplit `(or ...)` unit literal match exactly.
                std::string uid = "t" + std::to_string(next_t++);
                Term* rl = leaf_raw_map[node];
                step_buf << "(step " << uid << " " << fmt_clause({rl}) << " :rule hole)"
                         << " ; resolute-rule: " << resolute_rule_name(rule) << " (unit-or)\n";
                ++stats.total_steps;
                ++stats.hole_steps;
                unit_id[node] = uid;
            }
            emitted_lits[node] = lits;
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
                }
            }
            if (!dir1 && !dir2) return {};
            std::string id1 = (use_u1 && unit_id.count(p1)) ? unit_id[p1] : split_id[p1];
            std::string id2 = (use_u2 && unit_id.count(p2)) ? unit_id[p2] : split_id[p2];
            std::vector<Term*> out;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out_seen;
            Term* drop1 = dir1 ? piv : npiv;
            Term* drop2 = dir1 ? npiv : piv;
            if (!use_u1) {
                for (Term* l : c1) if (l != drop1 && out_seen.insert(l).second) out.push_back(l);
            }
            if (!use_u2) {
                for (Term* l : c2) if (l != drop2 && out_seen.insert(l).second) out.push_back(l);
            }
            std::string tid = "t" + std::to_string(next_t++);
            step_buf << "(step " << tid << " " << fmt_clause(out)
                     << " :rule resolution :premises (" << id1 << " " << id2 << "))\n";
            ++stats.total_steps;
            ++stats.resolution_steps;
            split_id[node] = tid;
            emitted_lits[node] = std::move(out);
            done.insert(node);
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

    if (out_stats) *out_stats = stats;
    return assume_buf.str() + step_buf.str();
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
    std::unordered_map<std::string, std::string> step_raw;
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
                if (!lset.count(af) || !lset.count(neg_str_lit(af))) {
                    out_error = "subproof conclusion missing complementary discharged literals in step " + id;
                    return false;
                }
                scopes.pop_back();
                ++stats.verified_rules;
            } else if (rule == "or") {
                if (premises.size() != 1) {
                    out_error = "`or` rule expects 1 premise in step " + id;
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
                    if (s2.count(nx) && try_pivot(x, false, false)) { ok = true; break; }
                    if (step_raw.count(premises[1]) && step_raw[premises[1]] == nx && try_pivot(x, false, true)) { ok = true; break; }
                }
                if (!ok) {
                    for (const auto& x : c2) {
                        std::string nx = neg_str_lit(x);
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
            } else if (rule == "and_pos" || rule == "or_neg") {
                if (lits.size() != 2 || args.size() != 1 || !args[0].is_atom) {
                    out_error = "Invalid `" + rule + "` arity/args in step " + id;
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

            if (scopes.size() > 1 && rule == "reordering") {
                // Inner subproof step; keep active scope open and don't clobber outer stats.
                step_cl[id] = std::move(lits);
                step_raw[id] = is_cl ? "" : canon_sexpr_lit(cmd.list[2]);
                continue;
            }
            step_cl[id] = std::move(lits);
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
