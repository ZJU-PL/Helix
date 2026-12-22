#include "proof/resolute_rules.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/cclosure/cclosure.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace helix {

namespace {

struct RuleMapping {
    ResoluteRule rule;
    std::string_view name;
};

constexpr RuleMapping kRuleTable[] = {
    {ResoluteRule::ASSUME, "assume"},
    {ResoluteRule::RES, "res"},
    {ResoluteRule::AXIOM, "axiom"},
    {ResoluteRule::ORACLE, ":oracle"},

    {ResoluteRule::FALSE_MINUS, ":false-"},
    {ResoluteRule::TRUE_PLUS, ":true+"},
    {ResoluteRule::NOT_PLUS, ":not+"},
    {ResoluteRule::NOT_MINUS, ":not-"},
    {ResoluteRule::OR_PLUS, ":or+"},
    {ResoluteRule::OR_MINUS, ":or-"},
    {ResoluteRule::AND_PLUS, ":and+"},
    {ResoluteRule::AND_MINUS, ":and-"},
    {ResoluteRule::IMP_PLUS, ":=>+"},
    {ResoluteRule::IMP_MINUS, ":=>-"},
    {ResoluteRule::IFF_PLUS1, ":=+1"},
    {ResoluteRule::IFF_PLUS2, ":=+2"},
    {ResoluteRule::IFF_MINUS1, ":=-1"},
    {ResoluteRule::IFF_MINUS2, ":=-2"},
    {ResoluteRule::XOR_PLUS, ":xor+"},
    {ResoluteRule::XOR_MINUS, ":xor-"},
    {ResoluteRule::FORALL_PLUS, ":forall+"},
    {ResoluteRule::FORALL_MINUS, ":forall-"},
    {ResoluteRule::EXISTS_PLUS, ":exists+"},
    {ResoluteRule::EXISTS_MINUS, ":exists-"},
    {ResoluteRule::EQ_PLUS, ":=+"},
    {ResoluteRule::EQ_MINUS, ":=-"},
    {ResoluteRule::DISTINCT_PLUS, ":distinct+"},
    {ResoluteRule::DISTINCT_MINUS, ":distinct-"},
    {ResoluteRule::ITE1, ":ite1"},
    {ResoluteRule::ITE2, ":ite2"},
    {ResoluteRule::REFL, ":refl"},
    {ResoluteRule::SYMM, ":symm"},
    {ResoluteRule::TRANS, ":trans"},
    {ResoluteRule::CONG, ":cong"},
    {ResoluteRule::EXPAND, ":expand"},
    {ResoluteRule::DEL_ANNOT, ":del!"},

    {ResoluteRule::TRICHOTOMY, ":trichotomy"},
    {ResoluteRule::TOTAL, ":total"},
    {ResoluteRule::TOTAL_INT, ":total-int"},
    {ResoluteRule::FARKAS, ":farkas"},
    {ResoluteRule::MULPOS, ":mulpos"},
    {ResoluteRule::TO_INT_HIGH, ":to_int-high"},
    {ResoluteRule::TO_INT_LOW, ":to_int-low"},
    {ResoluteRule::DIVIDE_DEF, ":/def"},
    {ResoluteRule::POLY_PLUS, ":poly+"},
    {ResoluteRule::POLY_MUL, ":poly*"},
    {ResoluteRule::TO_REAL_DEF, ":to_real-def"},
    {ResoluteRule::DIV_LOW, ":div-low"},
    {ResoluteRule::DIV_HIGH, ":div-high"},
    {ResoluteRule::MOD_DEF, ":mod-def"},
    {ResoluteRule::DIVISIBLE_LCM, ":divisible-lcm"},

    {ResoluteRule::SELECTSTORE1, ":selectstore1"},
    {ResoluteRule::SELECTSTORE2, ":selectstore2"},
    {ResoluteRule::EXTDIFF, ":extdiff"},
    {ResoluteRule::CONST, ":const"},
    {ResoluteRule::CONST_WEAKEQ, ":const-weakeq"},
    {ResoluteRule::READ_OVER_WEAKEQ, ":read-over-weakeq"},
    {ResoluteRule::READ_CONST_WEAKEQ, ":read-const-weakeq"},
    {ResoluteRule::WEAKEQ_EXT, ":weakeq-ext"},

    {ResoluteRule::DT_PROJECT, ":dt-project"},
    {ResoluteRule::DT_CONS, ":dt-cons"},
    {ResoluteRule::DT_TEST_PLUS, ":dt-test+"},
    {ResoluteRule::DT_TEST_MINUS, ":dt-test-"},
    {ResoluteRule::DT_EXHAUST, ":dt-exhaust"},
    {ResoluteRule::DT_ACYCLIC, ":dt-acyclic"},
    {ResoluteRule::DT_MATCH, ":dt-match"},

    {ResoluteRule::BVCONST, ":bvconst"},
    {ResoluteRule::BVLITERAL, ":bvliteral"},
    {ResoluteRule::INT2UBV2INT, ":int2ubv2int"},
    {ResoluteRule::INT2SBV2INT, ":int2sbv2int"},
    {ResoluteRule::UBV2INT2BV, ":ubv2int2bv"},
    {ResoluteRule::POW2CONST, ":pow2const"},
    {ResoluteRule::POW2ADD, ":pow2add"},
    {ResoluteRule::LOG2LOW, ":log2low"},
    {ResoluteRule::LOG2HIGH, ":log2high"},
    {ResoluteRule::BWANDFLAT, ":&flat"},
    {ResoluteRule::BWANDSHIFT, ":&shift"},
    {ResoluteRule::BWANDSPLIT, ":&split"},
    {ResoluteRule::BWANDBOUND, ":&bound"},
    {ResoluteRule::BWANDNONNEG, ":&nonneg"},
};

Term* clause_lits_to_term(Theory& th, const std::vector<Literal>& lits) {
    if (lits.empty()) return th.false_term();
    if (lits.size() == 1) return lits[0].get_smt_formula(th);
    std::vector<Term*> ts;
    ts.reserve(lits.size());
    for (Literal l : lits) ts.push_back(l.get_smt_formula(th));
    // Do NOT flatten nested (or ...) literals via mk_or, so Resolute (res (or p q) ...)
    // preserves clause literal boundaries (e.g. proof/or_neg.smt2)!
    return th.term(th.or_fun(), ts);
}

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

Term* norm_lit_term(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.term(th.get_equals_fun(a->sort()->real_sort()), b, a);
    }
    return neg ? th.term(th.not_fun(), atom) : atom;
}

Term* negate_norm_lit(Theory& th, Term* t) {
    bool neg = false;
    Term* atom = strip_neg(t, neg);
    if (!atom) return t;
    if (atom->is_application() && atom->as_app()->function()->name() == smtlib::EQUALS &&
        atom->as_app()->num_params() == 2) {
        Term* a = atom->as_app()->param(0);
        Term* b = atom->as_app()->param(1);
        if (b->id() < a->id()) atom = th.term(th.get_equals_fun(a->sort()->real_sort()), b, a);
    }
    return neg ? atom : th.term(th.not_fun(), atom);
}

std::vector<Term*> extract_clause_lits(Theory& th, Term* ct) {
    ct = unwrap_annot(ct);
    if (!ct || ct == th.false_term()) return {};
    std::vector<Term*> out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) {
            out.push_back(norm_lit_term(th, p));
        }
        return out;
    }
    out.push_back(norm_lit_term(th, ct));
    return out;
}

std::vector<Term*> extract_raw_clause_lits(Term* ct) {
    ct = unwrap_annot(ct);
    if (!ct) return {};
    std::vector<Term*> out;
    if (ct->is_application() && ct->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : ct->as_app()->parameters()) out.push_back(unwrap_annot(p));
        return out;
    }
    out.push_back(ct);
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

bool check_local_cc(Theory& th, const std::vector<Term*>& clause_lits) {
    std::vector<std::pair<Term*, Term*>> pos_eqs, neg_eqs;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> terms;
    bool has_ite = false;
    auto add_sub = [&](Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back(); st.pop_back();
            if (!t || !terms.insert(t).second) continue;
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    };
    for (Term* lt : clause_lits) {
        bool neg = false;
        Term* atom = strip_neg(lt, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) {
            if (!atom || !atom->sort()->real_sort()->is_bool_sort()) return false;
            a = atom;
            b = th.true_term();
        }
        add_sub(a); add_sub(b);
        if (neg) neg_eqs.emplace_back(a, b);
        else pos_eqs.emplace_back(a, b);
    }
    (void)has_ite;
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
    std::vector<std::pair<Term*, Term*>> pending = neg_eqs;
    std::vector<Term*> apps;
    for (Term* t : terms) {
        if (t->is_application() && t->as_app()->num_params() > 0) {
            apps.push_back(t);
            for (Term* p : t->as_app()->parameters()) parents[p].push_back(t);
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
    for (Term* t : apps) rehash(t);
    while (!pending.empty()) {
        auto [a, b] = pending.back(); pending.pop_back();
        Term* r1 = ifind(a), *r2 = ifind(b);
        if (r1 == r2) continue;
        size_t s1 = sz.count(r1) ? sz[r1] : 1;
        size_t s2 = sz.count(r2) ? sz[r2] : 1;
        if (s1 > s2) { std::swap(r1, r2); std::swap(s1, s2); }
        uf[r1] = r2;
        sz[r2] = s1 + s2;
        if (auto pit = parents.find(r1); pit != parents.end()) {
            std::vector<Term*> mv = std::move(pit->second);
            parents.erase(pit);
            auto& dst = parents[r2];
            for (Term* p : mv) { dst.push_back(p); rehash(p); }
        }
    }
    if (ifind(th.true_term()) == ifind(th.false_term())) return true;
    // Unite syntactically distinct numeric terms that share the exact same SMTAffineTerm
    // (e.g. (+ x x) and (* 2 x) in hash_uns_* congruence axioms), keyed structurally by Term*.
    {
        struct AffKey {
            Rational constant;
            std::vector<std::pair<Term*, Rational>> terms;
            bool operator==(const AffKey& o) const noexcept {
                return constant == o.constant && terms == o.terms;
            }
        };
        struct AffKeyHash {
            size_t operator()(const AffKey& k) const noexcept {
                size_t h = std::hash<std::string>{}(k.constant.to_string());
                for (const auto& [t, c] : k.terms) {
                    size_t ht = hash_utils::hash_ptr(t);
                    size_t hc = std::hash<std::string>{}(c.to_string());
                    h ^= ht + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                    h ^= hc + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                }
                return h;
            }
        };
        std::unordered_map<AffKey, Term*, AffKeyHash> aff_rep;
        for (Term* t : terms) {
            if (!t->sort()->is_numeric_sort()) continue;
            SMTAffineTerm aff = SMTAffineTerm::from_term(t);
            AffKey key;
            key.constant = aff.constant();
            key.terms.reserve(aff.summands().size());
            for (const auto& ent : aff.summands()) {
                key.terms.emplace_back(ent.key, ent.value);
            }
            std::sort(key.terms.begin(), key.terms.end(),
                      [](const auto& a, const auto& b) { return a.first->id() < b.first->id(); });
            auto [it, ins] = aff_rep.emplace(std::move(key), t);
            if (!ins) {
                Term* r1 = ifind(it->second);
                Term* r2 = ifind(t);
                if (r1 != r2) {
                    uf[r1] = r2;
                    sz[r2] = (sz.count(r1) ? sz[r1] : 1) + (sz.count(r2) ? sz[r2] : 1);
                }
            }
        }
    }
    // Detect trivial arithmetic disequality contradiction inside any CC equivalence class (e.g. x = x + 1).
    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> num_classes;
    for (Term* t : terms) {
        if (t->sort()->is_numeric_sort()) num_classes[ifind(t)].push_back(t);
    }
    for (const auto& [rep, members] : num_classes) {
        (void)rep;
        if (members.size() < 2) continue;
        for (size_t i = 0; i < members.size(); ++i) {
            SMTAffineTerm ai = SMTAffineTerm::from_term(members[i]);
            for (size_t j = i + 1; j < members.size(); ++j) {
                SMTAffineTerm diff = ai;
                diff.add(Rational::mone(), SMTAffineTerm::from_term(members[j]));
                if (diff.is_constant() && !diff.constant().is_zero()) return true;
            }
        }
    }
    for (auto [a, b] : pos_eqs) {
        if (ifind(a) == ifind(b)) return true;
        if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
            SMTAffineTerm dp = SMTAffineTerm::from_term(a);
            dp.add(Rational::mone(), SMTAffineTerm::from_term(b));
            if (dp.is_zero()) return true;
            for (auto [na, nb] : neg_eqs) {
                if (!na->sort()->is_numeric_sort() || !nb->sort()->is_numeric_sort()) continue;
                SMTAffineTerm dn = SMTAffineTerm::from_term(na);
                dn.add(Rational::mone(), SMTAffineTerm::from_term(nb));
                if (dp == dn) return true;
                SMTAffineTerm neg_dn = dn; neg_dn.negate();
                if (dp == neg_dn) return true;
                if (dp.summands().size() == dn.summands().size() && !dp.summands().empty()) {
                    const auto& fe = *dp.summands().begin();
                    auto b_it = dn.summands().find_ptr(fe.key);
                    if (b_it && !b_it->is_zero() && !fe.value.is_zero()) {
                        Rational k = fe.value.div(*b_it);
                        if (!k.is_zero()) {
                            bool all_match = (dp.constant() == k.mul(dn.constant()));
                            if (all_match) {
                                for (const auto& ent : dp.summands()) {
                                    auto bp = dn.summands().find_ptr(ent.key);
                                    if (!bp || ent.value != k.mul(*bp)) { all_match = false; break; }
                                }
                            }
                            if (all_match) return true;
                        }
                    }
                }
            }
        }
    }
    return pos_eqs.empty() && neg_eqs.empty();
}

bool check_tautology_clause(Theory& th, const std::vector<Term*>& lits) {
    if (lits.empty()) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen(lits.begin(), lits.end());
    for (Term* l : lits) {
        if (seen.count(negate_norm_lit(th, l))) return true;
        if (l == th.true_term()) return true;
        bool neg = false;
        Term* atom = strip_neg(l, neg);
        Term *a = nullptr, *b = nullptr;
        if (!neg && is_eq_pair(atom, a, b) && a == b) return true;
        if (neg && atom == th.false_term()) return true;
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

bool is_app_named(Term* t, std::string_view name) {
    t = unwrap_annot(t);
    return t && t->is_application() && t->as_app()->function()->name() == name;
}

bool is_store_term(Term* t, Term*& base, Term*& idx, Term*& val) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE &&
        t->as_app()->num_params() == 3) {
        base = t->as_app()->param(0);
        idx = t->as_app()->param(1);
        val = t->as_app()->param(2);
        return true;
    }
    return false;
}

bool is_select_term(Term* t, Term*& arr, Term*& idx) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::SELECT &&
        t->as_app()->num_params() == 2) {
        arr = t->as_app()->param(0);
        idx = t->as_app()->param(1);
        return true;
    }
    return false;
}

bool is_const_arr_term(Term* t, Term*& val) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
        t->as_app()->num_params() == 1) {
        val = t->as_app()->param(0);
        return true;
    }
    return false;
}

// Local union-find + weak-equivalence reachability checker over clause literals.
bool check_local_weak_eq_reach(const std::vector<Term*>& lits,
                               Term* start_arr,
                               Term* dest_arr,
                               Term* weak_idx,
                               bool allow_any_store_edge) {
    if (!start_arr || !dest_arr) return false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
    auto find = [&](Term* x) -> Term* {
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
    auto unite = [&](Term* a, Term* b) {
        Term* ra = find(a); Term* rb = find(b);
        if (ra != rb) uf[ra] = rb;
    };
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> all_terms;
    std::vector<std::pair<Term*, Term*>> pos_eqs;
    auto collect_terms = [&](Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = unwrap_annot(st.back()); st.pop_back();
            if (!t || !all_terms.insert(t).second) continue;
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
    };
    for (Term* lt : lits) {
        bool neg = false;
        Term* atom = strip_neg(lt, neg);
        Term *a = nullptr, *b = nullptr;
        if (!is_eq_pair(atom, a, b)) continue;
        collect_terms(a); collect_terms(b);
        if (neg) unite(a, b); // negated equality in clause => assumed true
        else pos_eqs.emplace_back(a, b);
    }
    collect_terms(start_arr);
    collect_terms(dest_arr);
    if (weak_idx) collect_terms(weak_idx);

    // Run O(n log n) hash-table congruence closure on store/select applications over assumed equalities
    // (e.g. store(b, 0, 0) == store(b, y, y) when 0 = y).
    {
        struct AppSig {
            FunctionSymbol* fn;
            std::vector<Term*> args;
            bool operator==(const AppSig& o) const noexcept { return fn == o.fn && args == o.args; }
        };
        struct AppSigHash {
            size_t operator()(const AppSig& k) const noexcept {
                size_t h = hash_utils::hash_ptr(k.fn);
                for (Term* a : k.args) h ^= hash_utils::hash_ptr(a) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::vector<Term*> apps;
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> parents;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> app_seen;
        for (Term* t : all_terms) {
            if (t->is_application() && t->as_app()->num_params() > 0 &&
                (t->as_app()->function()->name() == smtlib::STORE ||
                 t->as_app()->function()->name() == smtlib::SELECT)) {
                apps.push_back(t);
                app_seen.clear();
                for (Term* p : t->as_app()->parameters()) {
                    Term* rp = find(p);
                    if (app_seen.insert(rp).second) parents[rp].push_back(t);
                }
            }
        }
        std::unordered_map<AppSig, Term*, AppSigHash> sig;
        std::vector<std::pair<Term*, Term*>> pending;
        auto rehash = [&](Term* t) {
            auto* app = t->as_app();
            AppSig k{app->function(), {}};
            k.args.reserve(app->num_params());
            for (Term* p : app->parameters()) k.args.push_back(find(p));
            auto [it, ins] = sig.emplace(std::move(k), t);
            if (!ins && find(it->second) != find(t)) pending.emplace_back(it->second, t);
        };
        for (Term* t : apps) rehash(t);
        size_t steps = 0;
        while (!pending.empty() && steps < 100000) {
            ++steps;
            auto [a, b] = pending.back();
            pending.pop_back();
            Term* ra = find(a);
            Term* rb = find(b);
            if (ra == rb) continue;
            auto it_a = parents.find(ra);
            auto it_b = parents.find(rb);
            size_t sa = (it_a != parents.end()) ? it_a->second.size() : 0;
            size_t sb = (it_b != parents.end()) ? it_b->second.size() : 0;
            if (sa > sb) { std::swap(ra, rb); std::swap(it_a, it_b); }
            uf[ra] = rb;
            if (it_a != parents.end()) {
                std::vector<Term*> mv = std::move(it_a->second);
                parents.erase(it_a);
                auto& dst = parents[rb];
                for (Term* p : mv) {
                    dst.push_back(p);
                    rehash(p);
                }
            }
        }
    }

    if (find(start_arr) == find(dest_arr)) return true;

    // Collect store edges (store_rep <-> base_rep) guarded by weak_idx == k in pos_eqs (if weak_idx != nullptr)
    auto idx_guarded = [&](Term* k) -> bool {
        if (allow_any_store_edge || !weak_idx) return true;
        Term* rw = find(weak_idx);
        Term* rk = find(k);
        if (rw == rk) return false;
        for (auto [pa, pb] : pos_eqs) {
            Term* rpa = find(pa); Term* rpb = find(pb);
            if ((rpa == rw && rpb == rk) || (rpa == rk && rpb == rw)) return true;
        }
        return false;
    };

    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> adj;
    for (Term* t : all_terms) {
        Term *base = nullptr, *idx = nullptr, *val = nullptr;
        if (!is_store_term(t, base, idx, val)) continue;
        if (!idx_guarded(idx)) continue;
        Term* rs = find(t);
        Term* rb = find(base);
        if (rs != rb) {
            adj[rs].push_back(rb);
            adj[rb].push_back(rs);
        }
    }
    Term* rs = find(start_arr);
    Term* rd = find(dest_arr);
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{rs};
    std::vector<Term*> q{rs};
    for (size_t i = 0; i < q.size(); ++i) {
        Term* u = q[i];
        auto it = adj.find(u);
        if (it == adj.end()) continue;
        for (Term* v : it->second) {
            if (v == rd) return true;
            if (vis.insert(v).second) q.push_back(v);
        }
    }
    return false;
}

bool has_dt_subterm_cycle(Term* root, Term* target, bool strict) {
    if (!root || !target) return false;
    if (!strict && root == target) return true;
    root = unwrap_annot(root);
    if (!root || !root->is_application()) return false;
    if (!root->as_app()->function()->is_constructor()) return false;
    for (Term* p : root->as_app()->parameters()) {
        if (has_dt_subterm_cycle(p, target, false)) return true;
    }
    return false;
}

bool verify_core_axiom(Theory& th, ResoluteRule rule, const std::vector<Term*>& lits,
                       const std::vector<std::pair<Term*, Term*>>* aux_defs,
                       std::string& out_error) {
    if (lits.empty()) {
        out_error = std::string(resolute_rule_name(rule)) + " axiom has empty clause";
        return false;
    }
    if (check_tautology_clause(th, lits)) return true;

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> lit_set(lits.begin(), lits.end());
    auto has_lit = [&](Term* t) -> bool {
        return lit_set.count(norm_lit_term(th, t)) > 0;
    };
    auto has_neg_lit = [&](Term* t) -> bool {
        return lit_set.count(negate_norm_lit(th, t)) > 0;
    };
    auto mk_raw_eq = [&](Term* a, Term* b) -> Term* {
        a = unwrap_annot(a);
        b = unwrap_annot(b);
        return th.term(th.get_equals_fun(a->sort()->real_sort()), a, b);
    };
    auto match_eq_or_unit_bool = [&](auto&& fn) -> bool {
        for (Term* l : lits) {
            bool neg = false;
            Term* atom = strip_neg(l, neg);
            if (fn(l, neg, atom)) return true;
        }
        return false;
    };

    switch (rule) {
        case ResoluteRule::NOT_PLUS:
            // {p, (not p)} (via check_tautology_clause), {(= x true), (= x false)}, or (= (not false) true)
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b)) return false;
                    auto check_nf = [&](Term* x, Term* y) {
                        bool yn = false; Term* ya = strip_neg(y, yn);
                        return x == th.true_term() && yn && ya == th.false_term();
                    };
                    return check_nf(a, b) || check_nf(b, a);
                })) return true;
            {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> eq_true, eq_false;
                for (Term* l : lits) {
                    bool neg = false; Term* atom = strip_neg(l, neg);
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b)) continue;
                    if (a == th.true_term() && b->sort()->real_sort()->is_bool_sort()) eq_true.insert(b);
                    else if (b == th.true_term() && a->sort()->real_sort()->is_bool_sort()) eq_true.insert(a);
                    else if (a == th.false_term() && b->sort()->real_sort()->is_bool_sort()) eq_false.insert(b);
                    else if (b == th.false_term() && a->sort()->real_sort()->is_bool_sort()) eq_false.insert(a);
                }
                for (Term* t : eq_true) {
                    if (eq_false.count(t)) return true;
                }
            }
            out_error = ":not+ clause is not a valid negation introduction tautology";
            return false;
        case ResoluteRule::NOT_MINUS:
            // {(not (not p)), p} (via check_tautology_clause) or (= (not true) false)
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b)) return false;
                    auto check_nt = [&](Term* x, Term* y) {
                        bool yn = false; Term* ya = strip_neg(y, yn);
                        return x == th.false_term() && yn && ya == th.true_term();
                    };
                    return check_nt(a, b) || check_nt(b, a);
                })) return true;
            out_error = ":not- clause is not a valid negation elimination tautology";
            return false;
        case ResoluteRule::AND_PLUS:
            // {(and p1 ... pn), (not p1), ..., (not pn)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (neg || !is_app_named(atom, smtlib::AND)) return false;
                    for (Term* p : atom->as_app()->parameters()) {
                        if (!has_neg_lit(p)) return false;
                    }
                    return true;
                })) return true;
            out_error = ":and+ missing matching (and p1 ... pn) and all (not pi)";
            return false;
        case ResoluteRule::AND_MINUS:
            // {(not (and ... pi ...)), pi}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::AND)) return false;
                    for (Term* p : atom->as_app()->parameters()) {
                        if (has_lit(p)) return true;
                    }
                    return false;
                })) return true;
            out_error = ":and- missing matching (not (and ... pi ...)) and pi";
            return false;
        case ResoluteRule::OR_PLUS:
            // {(or ... pi ...), (not pi)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (neg || !is_app_named(atom, smtlib::OR)) return false;
                    for (Term* p : atom->as_app()->parameters()) {
                        if (has_neg_lit(p)) return true;
                    }
                    return false;
                })) return true;
            out_error = ":or+ missing matching (or ... pi ...) and (not pi)";
            return false;
        case ResoluteRule::OR_MINUS:
            // {(not (or p1 ... pn)), p1, ..., pn}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::OR)) return false;
                    for (Term* p : atom->as_app()->parameters()) {
                        if (!has_lit(p)) return false;
                    }
                    return true;
                })) return true;
            out_error = ":or- missing matching (not (or p1 ... pn)) and all pi";
            return false;
        case ResoluteRule::IMP_PLUS:
            // {(=> p1 ... pk), pi} for i < k-1, or {(=> p1 ... pk), (not pk)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        if (has_lit(ps[i])) return true;
                    }
                    return has_neg_lit(ps.back());
                })) return true;
            out_error = ":=>+ missing matching (=> ...) and premise/negated conclusion";
            return false;
        case ResoluteRule::IMP_MINUS:
            // {(not (=> p1 ... pk)), (not p1), ..., (not p_{k-1}), pk}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::IMPLIES) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        if (!has_neg_lit(ps[i])) return false;
                    }
                    return has_lit(ps.back());
                })) return true;
            out_error = ":=>- missing matching (not (=> ...)), negated premises, and conclusion";
            return false;
        case ResoluteRule::IFF_PLUS1:
            // {(= a b), (not a), (not b)} or {(= eq true), (not eq)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) return false;
                    if (has_neg_lit(a) && has_neg_lit(b)) return true;
                    if (b == th.true_term() && has_neg_lit(a)) return true;
                    if (a == th.true_term() && has_neg_lit(b)) return true;
                    return false;
                })) return true;
            out_error = ":=+1 missing matching (= a b), (not a), (not b)";
            return false;
        case ResoluteRule::IFF_PLUS2:
            // {(= a b), a, b} or {(= eq false), eq}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_bool_sort()) return false;
                    if (has_lit(a) && has_lit(b)) return true;
                    if (b == th.false_term() && has_lit(a)) return true;
                    if (a == th.false_term() && has_lit(b)) return true;
                    return false;
                })) return true;
            out_error = ":=+2 missing matching (= a b), a, b";
            return false;
        case ResoluteRule::IFF_MINUS1:
        case ResoluteRule::IFF_MINUS2:
            // {(not (= p0 ... pn)), (not pi), p_{i+1}} or {..., pi, (not p_{i+1})}
            // Note: 2-arg (= a b) is ID-canonicalized by norm_lit_term, so polarity orientation
            // on {a, b} may swap across :-1 / :-2; both forms are sound Boolean tautologies.
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::EQUALS) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    if (!ps[0]->sort()->real_sort()->is_bool_sort()) return false;
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        if (rule == ResoluteRule::IFF_MINUS1) {
                            if (has_neg_lit(ps[i]) && has_lit(ps[i + 1])) return true;
                            if (ps.size() == 2 && has_lit(ps[i]) && has_neg_lit(ps[i + 1])) return true;
                        } else {
                            if (has_lit(ps[i]) && has_neg_lit(ps[i + 1])) return true;
                            if (ps.size() == 2 && has_neg_lit(ps[i]) && has_lit(ps[i + 1])) return true;
                        }
                    }
                    return false;
                })) return true;
            out_error = std::string(resolute_rule_name(rule)) + " missing matching (not (= a b)) and opposite-polarity literals";
            return false;
        case ResoluteRule::EQ_PLUS:
            // {(= p0 ... pn), (not (= p0 p1)), ..., (not (= p_{n-1} pn))}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (neg || !is_app_named(atom, smtlib::EQUALS) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    for (size_t i = 0; i + 1 < ps.size(); ++i) {
                        if (!has_neg_lit(mk_raw_eq(ps[i], ps[i + 1]))) return false;
                    }
                    return true;
                })) return true;
            out_error = ":=+ missing matching (= p0 ... pn) and negated adjacent equalities";
            return false;
        case ResoluteRule::EQ_MINUS:
            // {(not (= p0 ... pn)), (= pi pj)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::EQUALS) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (has_lit(mk_raw_eq(ps[i], ps[j]))) return true;
                        }
                    }
                    return false;
                })) return true;
            out_error = ":=- missing matching (not (= p0 ... pn)) and implied pair equality";
            return false;
        case ResoluteRule::XOR_PLUS:
            // {(xor a b), (not a), b} or {(xor a b), a, (not b)}
            // Also allow left-associated n-ary step: (xor p0 ... p_{k-2} p_{k-1}) vs
            // acc=(xor (xor p0 p1) ... p_{k-2}) or flat (xor p0 ... p_{k-2}), and b=p_{k-1}.
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    Term* a_flat = (ps.size() == 2) ? ps[0] : th.term(th.xor_fun(), std::span<Term* const>(ps.data(), ps.size() - 1));
                    Term* a_left = ps[0];
                    for (size_t i = 1; i + 1 < ps.size(); ++i) a_left = th.term(th.xor_fun(), a_left, ps[i]);
                    Term* b = ps.back();
                    return (has_neg_lit(a_flat) && has_lit(b)) || (has_lit(a_flat) && has_neg_lit(b)) ||
                           (has_neg_lit(a_left) && has_lit(b)) || (has_lit(a_left) && has_neg_lit(b));
                })) return true;
            out_error = ":xor+ missing matching (xor a b) and opposite-polarity literals";
            return false;
        case ResoluteRule::XOR_MINUS:
            // {(not (xor a b)), (not a), (not b)} or {(not (xor a b)), a, b}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::XOR) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    Term* a_flat = (ps.size() == 2) ? ps[0] : th.term(th.xor_fun(), std::span<Term* const>(ps.data(), ps.size() - 1));
                    Term* a_left = ps[0];
                    for (size_t i = 1; i + 1 < ps.size(); ++i) a_left = th.term(th.xor_fun(), a_left, ps[i]);
                    Term* b = ps.back();
                    return (has_neg_lit(a_flat) && has_neg_lit(b)) || (has_lit(a_flat) && has_lit(b)) ||
                           (has_neg_lit(a_left) && has_neg_lit(b)) || (has_lit(a_left) && has_lit(b));
                })) return true;
            out_error = ":xor- missing matching (not (xor a b)) and same-polarity literals";
            return false;
        case ResoluteRule::DISTINCT_PLUS:
            // {(distinct p0 ... pn), (= pi pj) for all i < j}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (neg || !is_app_named(atom, smtlib::DISTINCT) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (!has_lit(mk_raw_eq(ps[i], ps[j]))) return false;
                        }
                    }
                    return true;
                })) return true;
            out_error = ":distinct+ missing matching (distinct ...) and all pairwise equalities";
            return false;
        case ResoluteRule::DISTINCT_MINUS:
            // {(not (distinct p0 ... pn)), (not (= pi pj))}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (!neg || !is_app_named(atom, smtlib::DISTINCT) || atom->as_app()->num_params() < 2) return false;
                    const auto& ps = atom->as_app()->parameters();
                    for (size_t i = 0; i < ps.size(); ++i) {
                        for (size_t j = i + 1; j < ps.size(); ++j) {
                            if (has_neg_lit(mk_raw_eq(ps[i], ps[j]))) return true;
                        }
                    }
                    return false;
                })) return true;
            out_error = ":distinct- missing matching (not (distinct ...)) and negated pair equality";
            return false;
        case ResoluteRule::ITE1:
            // Bool: {(not (ite c t e)), (not c), t} or {(ite c t e), (not c), (not t)}
            // Value: {(not c), (= (ite c t e) t)} or {(= (ite true t e) t)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (is_app_named(atom, smtlib::ITE) && atom->as_app()->num_params() == 3) {
                        Term* c = atom->as_app()->param(0);
                        Term* t = atom->as_app()->param(1);
                        if (!has_neg_lit(c) && c != th.true_term()) return false;
                        return neg ? has_lit(t) : has_neg_lit(t);
                    }
                    Term *a = nullptr, *b = nullptr;
                    if (!neg && is_eq_pair(atom, a, b)) {
                        auto chk = [&](Term* it, Term* val) {
                            if (!is_app_named(it, smtlib::ITE) || it->as_app()->num_params() != 3) return false;
                            Term* c = it->as_app()->param(0);
                            Term* t = it->as_app()->param(1);
                            return val == t && (c == th.true_term() || has_neg_lit(c));
                        };
                        return chk(a, b) || chk(b, a);
                    }
                    return false;
                })) return true;
            out_error = ":ite1 clause does not match (ite c t e) true-branch rule";
            return false;
        case ResoluteRule::ITE2:
            // Bool: {(not (ite c t e)), c, e} or {(ite c t e), c, (not e)}
            // Value: {c, (= (ite c t e) e)} or {(= (ite false t e) e)}
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    if (is_app_named(atom, smtlib::ITE) && atom->as_app()->num_params() == 3) {
                        Term* c = atom->as_app()->param(0);
                        Term* e = atom->as_app()->param(2);
                        if (!has_lit(c) && c != th.false_term()) return false;
                        return neg ? has_lit(e) : has_neg_lit(e);
                    }
                    Term *a = nullptr, *b = nullptr;
                    if (!neg && is_eq_pair(atom, a, b)) {
                        auto chk = [&](Term* it, Term* val) {
                            if (!is_app_named(it, smtlib::ITE) || it->as_app()->num_params() != 3) return false;
                            Term* c = it->as_app()->param(0);
                            Term* e = it->as_app()->param(2);
                            return val == e && (c == th.false_term() || has_lit(c));
                        };
                        return chk(a, b) || chk(b, a);
                    }
                    return false;
                })) return true;
            out_error = ":ite2 clause does not match (ite c t e) false-branch rule";
            return false;
        case ResoluteRule::FORALL_PLUS:
        case ResoluteRule::FORALL_MINUS:
        case ResoluteRule::EXISTS_PLUS:
        case ResoluteRule::EXISTS_MINUS: {
            // Exact quantifier body matching: require quantifier literal + an instance literal
            // matching body under a consistent variable-to-term substitution.
            auto match_inst = [&](Term* pat, Term* inst,
                                  const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& bvars,
                                  std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& env,
                                  auto&& self) -> bool {
                pat = unwrap_annot(pat);
                inst = unwrap_annot(inst);
                if (!pat || !inst) return false;
                if (bvars.count(pat)) {
                    auto it = env.find(pat);
                    if (it != env.end()) return it->second == inst;
                    if (pat->sort()->real_sort() != inst->sort()->real_sort()) return false;
                    env[pat] = inst;
                    return true;
                }
                if (pat == inst) return true;
                if (pat->is_application() && inst->is_application()) {
                    auto* pa = pat->as_app();
                    auto* ia = inst->as_app();
                    if (pa->function() != ia->function() || pa->num_params() != ia->num_params()) return false;
                    bool all_ok = true;
                    auto env_snap = env;
                    for (size_t i = 0; i < pa->num_params(); ++i) {
                        if (!self(pa->param(i), ia->param(i), bvars, env, self)) { all_ok = false; break; }
                    }
                    if (all_ok) return true;
                    env = std::move(env_snap);
                    if (pa->function()->name() == smtlib::EQUALS && pa->num_params() == 2) {
                        return self(pa->param(0), ia->param(1), bvars, env, self) &&
                               self(pa->param(1), ia->param(0), bvars, env, self);
                    }
                    return false;
                }
                if (pat->is_quantified() && inst->is_quantified()) {
                    auto* pq = pat->as_quant();
                    auto* iq = inst->as_quant();
                    if (pq->quantifier() != iq->quantifier() ||
                        pq->variables().size() != iq->variables().size()) return false;
                    for (size_t i = 0; i < pq->variables().size(); ++i) {
                        if (pq->variables()[i] != iq->variables()[i]) return false;
                    }
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> inner_bv = bvars;
                    for (TermVariable* v : pq->variables()) inner_bv.erase(v);
                    return self(pq->subformula(), iq->subformula(), inner_bv, env, self);
                }
                if (pat->is_let() && inst->is_let()) {
                    auto* pl = pat->as_let();
                    auto* il = inst->as_let();
                    if (pl->variables().size() != il->variables().size() ||
                        pl->values().size() != il->values().size()) return false;
                    for (size_t i = 0; i < pl->values().size(); ++i) {
                        if (pl->variables()[i] != il->variables()[i]) return false;
                        if (!self(pl->values()[i], il->values()[i], bvars, env, self)) return false;
                    }
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> inner_bv = bvars;
                    for (TermVariable* v : pl->variables()) inner_bv.erase(v);
                    return self(pl->subterm(), il->subterm(), inner_bv, env, self);
                }
                return false;
            };
            bool want_forall = (rule == ResoluteRule::FORALL_PLUS || rule == ResoluteRule::FORALL_MINUS);
            bool want_neg_q = (rule == ResoluteRule::FORALL_MINUS || rule == ResoluteRule::EXISTS_MINUS);
            bool want_neg_b = (rule == ResoluteRule::FORALL_PLUS || rule == ResoluteRule::EXISTS_PLUS);
            for (Term* l : lits) {
                bool qneg = false;
                Term* qa = strip_neg(l, qneg);
                if (qneg != want_neg_q || !qa || !qa->is_quantified()) continue;
                auto* q = qa->as_quant();
                if (q->is_forall() != want_forall) continue;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> bvars(q->variables().begin(), q->variables().end());
                for (Term* l2 : lits) {
                    if (l2 == l) continue;
                    // Peel at most one outer `not` when matching negated body/instance so
                    // `(not (not F))` matches `(not F)` under `:forall+` and `(not F)` matches
                    // `(not F)` under `:exists-` (matching Java CoreRules.java).
                    Term* ul2 = unwrap_annot(l2);
                    Term* ba = ul2;
                    if (want_neg_b) {
                        if (is_app_named(ul2, smtlib::NOT) && ul2->as_app()->num_params() == 1) {
                            ba = unwrap_annot(ul2->as_app()->param(0));
                        } else {
                            continue;
                        }
                    }
                    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> env;
                    if (match_inst(q->subformula(), ba, bvars, env, match_inst)) return true;
                }
            }
            out_error = std::string(resolute_rule_name(rule)) + " failed exact quantifier instantiation check";
            return false;
        }
        case ResoluteRule::DEL_ANNOT:
            // {(= (! t ...) t)} or {(not (! t ...)), t} (latter already covered by check_tautology_clause)
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    Term *a = nullptr, *b = nullptr;
                    return !neg && is_eq_pair(atom, a, b) && unwrap_annot(a) == unwrap_annot(b);
                })) return true;
            out_error = ":del! clause does not equate annotated term with its subterm";
            return false;
        case ResoluteRule::EXPAND:
            if (match_eq_or_unit_bool([&](Term*, bool neg, Term* atom) {
                    Term *a = nullptr, *b = nullptr;
                    if (neg || !is_eq_pair(atom, a, b)) return false;
                    Term* ua = unwrap_annot(a);
                    Term* ub = unwrap_annot(b);
                    if (aux_defs) {
                        for (const auto& [sym_t, def_t] : *aux_defs) {
                            if ((ua == sym_t && ub == def_t) || (ub == sym_t && ua == def_t)) return true;
                        }
                    }
                    auto alpha_eq = [&](Term* x, Term* y,
                                        std::unordered_map<TermVariable*, TermVariable*>& map_xy,
                                        std::unordered_set<TermVariable*>& bound_y,
                                        auto&& self) -> bool {
                        x = unwrap_annot(x);
                        y = unwrap_annot(y);
                        if (!x || !y) return x == y;
                        if (x->is_variable() && y->is_variable()) {
                            auto* xv = x->as_var();
                            auto* yv = y->as_var();
                            if (auto it = map_xy.find(xv); it != map_xy.end()) return it->second == yv;
                            return !bound_y.count(yv) && xv == yv;
                        }
                        if (x == y && map_xy.empty() && bound_y.empty()) return true;
                        if (x->kind() != y->kind()) return false;
                        if (x->is_constant()) return x == y;
                        if (x->is_application()) {
                            auto* ax = x->as_app();
                            auto* ay = y->as_app();
                            if (ax->function() != ay->function() || ax->num_params() != ay->num_params()) return false;
                            for (size_t i = 0; i < ax->num_params(); ++i) {
                                if (!self(ax->param(i), ay->param(i), map_xy, bound_y, self)) return false;
                            }
                            return true;
                        }
                        if (x->is_quantified()) {
                            auto* qx = x->as_quant();
                            auto* qy = y->as_quant();
                            if (qx->quantifier() != qy->quantifier() ||
                                qx->variables().size() != qy->variables().size()) return false;
                            auto saved_m = map_xy;
                            auto saved_b = bound_y;
                            for (size_t i = 0; i < qx->variables().size(); ++i) {
                                if (qx->variables()[i]->sort()->real_sort() != qy->variables()[i]->sort()->real_sort()) return false;
                                map_xy[qx->variables()[i]] = qy->variables()[i];
                                bound_y.insert(qy->variables()[i]);
                            }
                            bool ok = self(qx->subformula(), qy->subformula(), map_xy, bound_y, self);
                            map_xy = std::move(saved_m);
                            bound_y = std::move(saved_b);
                            return ok;
                        }
                        if (x->is_let()) {
                            auto* lx = x->as_let();
                            auto* ly = y->as_let();
                            if (lx->variables().size() != ly->variables().size() ||
                                lx->values().size() != ly->values().size()) return false;
                            for (size_t i = 0; i < lx->values().size(); ++i) {
                                if (!self(lx->values()[i], ly->values()[i], map_xy, bound_y, self)) return false;
                            }
                            auto saved_m = map_xy;
                            auto saved_b = bound_y;
                            for (size_t i = 0; i < lx->variables().size(); ++i) {
                                if (lx->variables()[i]->sort()->real_sort() != ly->variables()[i]->sort()->real_sort()) return false;
                                map_xy[lx->variables()[i]] = ly->variables()[i];
                                bound_y.insert(ly->variables()[i]);
                            }
                            bool ok = self(lx->subterm(), ly->subterm(), map_xy, bound_y, self);
                            map_xy = std::move(saved_m);
                            bound_y = std::move(saved_b);
                            return ok;
                        }
                        return x == y;
                    };
                    auto eq_alpha = [&](Term* x, Term* y) -> bool {
                        if (x == y) return true;
                        std::unordered_map<TermVariable*, TermVariable*> map_xy;
                        std::unordered_set<TermVariable*> bound_y;
                        return alpha_eq(x, y, map_xy, bound_y, alpha_eq);
                    };
                    auto match_let_or_def = [&](Term* lhs, Term* rhs) -> bool {
                        if (lhs->is_let()) {
                            auto* lt = lhs->as_let();
                            std::unordered_map<TermVariable*, Term*> sub;
                            auto vs = lt->variables();
                            auto vals = lt->values();
                            for (size_t i = 0; i < vs.size() && i < vals.size(); ++i) sub[vs[i]] = vals[i];
                            if (eq_alpha(unwrap_annot(substitute_term(th, lt->subterm(), sub)), rhs)) return true;
                        }
                        if (lhs->is_application()) {
                            auto* app = lhs->as_app();
                            FunctionSymbol* fn = app->function();
                            std::string_view nm = fn->name();
                            if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
                                app->num_params() > 2 && is_app_named(rhs, smtlib::AND) &&
                                rhs->as_app()->num_params() + 1 == app->num_params()) {
                                bool ok_chain = true;
                                for (size_t i = 0; i + 1 < app->num_params(); ++i) {
                                    Term* exp_i = th.term(fn, app->param(i), app->param(i + 1));
                                    if (unwrap_annot(rhs->as_app()->param(i)) != exp_i) { ok_chain = false; break; }
                                }
                                if (ok_chain) return true;
                            }
                            if ((nm == smtlib::DIV || nm == smtlib::MOD) && app->num_params() > 2) {
                                Sort* int_s = th.int_sort();
                                Sort* i2[2] = {int_s, int_s};
                                FunctionSymbol* bin_fn = th.get_function(nm, i2);
                                Term* acc = unwrap_annot(app->param(0));
                                for (size_t i = 1; i < app->num_params(); ++i) {
                                    acc = th.term(bin_fn, acc, unwrap_annot(app->param(i)));
                                }
                                if (acc == rhs) return true;
                            }
                            if (nm == smtlib::DIVISIBLE && app->num_params() == 1 && !fn->indices().empty()) {
                                BigInt k(std::string(fn->indices()[0]));
                                Term* a0 = unwrap_annot(app->param(0));
                                Sort* int_s = th.int_sort();
                                Sort* i2[2] = {int_s, int_s};
                                Term* zero_i = th.numeral(0, int_s);
                                if (k.is_zero()) {
                                    if (rhs == mk_raw_eq(a0, zero_i)) return true;
                                } else if (k.is_one()) {
                                    if (rhs == th.true_term()) return true;
                                } else {
                                    Term* mod_t = th.term(th.get_function(smtlib::MOD, i2), a0, th.numeral(k, int_s));
                                    if (rhs == mk_raw_eq(mod_t, zero_i)) return true;
                                }
                            }
                            if (fn->is_defined() && fn->definition()) {
                                std::unordered_map<TermVariable*, Term*> sub;
                                auto formals = fn->definition_vars();
                                for (size_t i = 0; i < formals.size() && i < app->num_params(); ++i) {
                                    sub[formals[i]] = app->param(i);
                                }
                                if (eq_alpha(unwrap_annot(substitute_term(th, fn->definition(), sub)), rhs)) return true;
                            }
                        }
                        return false;
                    };
                    return match_let_or_def(ua, ub) || match_let_or_def(ub, ua);
                })) return true;
            out_error = ":expand clause does not match any known definition or let binding";
            return false;
        default:
            out_error = "Unhandled core rule in verify_core_axiom: " + std::string(resolute_rule_name(rule));
            return false;
    }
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

bool verify_dt_axiom(Theory& th, ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error) {
    if (lits.empty()) {
        out_error = std::string(resolute_rule_name(rule)) + " axiom has empty clause";
        return false;
    }
    auto is_tester = [](Term* t, std::string_view& out_ctor, Term*& out_arg) -> bool {
        t = unwrap_annot(t);
        if (t && t->is_application() && t->as_app()->function()->is_tester() && t->as_app()->num_params() == 1) {
            auto idxs = t->as_app()->function()->indices();
            if (!idxs.empty()) { out_ctor = idxs[0]; out_arg = t->as_app()->param(0); return true; }
        }
        return false;
    };
    switch (rule) {
        case ResoluteRule::DT_PROJECT: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                auto check_pair = [&](Term* sel_t, Term* rhs_t) -> int {
                    sel_t = unwrap_annot(sel_t);
                    if (!sel_t || !sel_t->is_application()) return 0;
                    if (sel_t->as_app()->function()->is_selector() &&
                        sel_t->as_app()->num_params() == 1) {
                        Term* inner = unwrap_annot(sel_t->as_app()->param(0));
                        auto check_ctor_eq = [&](Term* ctor_t) -> int {
                            ctor_t = unwrap_annot(ctor_t);
                            if (!ctor_t || !ctor_t->is_application() || !ctor_t->as_app()->function()->is_constructor()) return 0;
                            Sort* ds = ctor_t->sort()->real_sort();
                            if (!ds->is_datatype_sort()) return 0;
                            std::string_view ctor_nm = ctor_t->as_app()->function()->name();
                            std::string_view sel_nm = sel_t->as_app()->function()->name();
                            for (const auto& c : ds->symbol()->dt_constructors()) {
                                if (c.name == ctor_nm) {
                                    for (size_t i = 0; i < c.selectors.size(); ++i) {
                                        if (c.selectors[i] == sel_nm) {
                                            if (i < ctor_t->as_app()->num_params() &&
                                                unwrap_annot(ctor_t->as_app()->param(i)) == unwrap_annot(rhs_t)) return 2;
                                            return -1;
                                        }
                                    }
                                    return -1; // selector does not belong to this constructor
                                }
                            }
                            return 0;
                        };
                        if (inner && inner->is_application() && inner->as_app()->function()->is_constructor()) {
                            return check_ctor_eq(inner);
                        }
                        // 2-literal indirect projection: `(not (= inner (C ...))) \/ (= (sel_k inner) a_k)`.
                        for (Term* ol : lits) {
                            bool oneg = false;
                            Term* oat = strip_neg(ol, oneg);
                            Term *oa = nullptr, *ob = nullptr;
                            if (!oneg || !is_eq_pair(oat, oa, ob)) continue;
                            if (unwrap_annot(oa) == inner) {
                                int rc = check_ctor_eq(ob);
                                if (rc == 2) return 2;
                            } else if (unwrap_annot(ob) == inner) {
                                int rc = check_ctor_eq(oa);
                                if (rc == 2) return 2;
                            }
                        }
                        return 0;
                    }
                    return 0;
                };
                int r1 = check_pair(a, b);
                int r2 = check_pair(b, a);
                if (r1 == 2 || r2 == 2) return true;
                if (r1 == -1 || r2 == -1) {
                    out_error = ":dt-project selector/constructor argument mismatch";
                    return false;
                }
                if (r1 == 1 || r2 == 1) return true;
            }
            out_error = ":dt-project missing selector equality";
            return false;
        }
        case ResoluteRule::DT_TEST_PLUS: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                std::string_view cname; Term* arg = nullptr;
                if (!neg && is_tester(atom, cname, arg)) {
                    arg = unwrap_annot(arg);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        if (arg->as_app()->function()->name() != cname) {
                            out_error = ":dt-test+ tester does not match constructor";
                            return false;
                        }
                    }
                    return true;
                }
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    if (a == th.true_term() && is_tester(b, cname, arg)) return true;
                    if (b == th.true_term() && is_tester(a, cname, arg)) return true;
                }
            }
            out_error = ":dt-test+ missing positive tester literal";
            return false;
        }
        case ResoluteRule::DT_TEST_MINUS: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                std::string_view cname; Term* arg = nullptr;
                if (neg && is_tester(atom, cname, arg)) {
                    arg = unwrap_annot(arg);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        if (arg->as_app()->function()->name() == cname) {
                            out_error = ":dt-test- tester matches same constructor";
                            return false;
                        }
                    }
                    return true;
                }
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    if (a == th.false_term() && is_tester(b, cname, arg)) return true;
                    if (b == th.false_term() && is_tester(a, cname, arg)) return true;
                }
            }
            out_error = ":dt-test- missing negative tester literal";
            return false;
        }
        case ResoluteRule::DT_EXHAUST: {
            std::unordered_set<std::string_view> seen_ctors;
            Sort* dt_sort = nullptr;
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                std::string_view cname; Term* arg = nullptr;
                bool matched = false;
                if (!neg && is_tester(atom, cname, arg)) {
                    matched = true;
                } else if (!neg) {
                    Term *a = nullptr, *b = nullptr;
                    if (is_eq_pair(atom, a, b)) {
                        if (a == th.true_term() && is_tester(b, cname, arg)) matched = true;
                        else if (b == th.true_term() && is_tester(a, cname, arg)) matched = true;
                    }
                }
                if (matched) {
                    seen_ctors.insert(cname);
                    if (!dt_sort && arg) dt_sort = arg->sort()->real_sort();
                }
            }
            if (dt_sort && dt_sort->is_datatype_sort()) {
                for (const auto& c : dt_sort->symbol()->dt_constructors()) {
                    if (!seen_ctors.count(c.name)) {
                        out_error = ":dt-exhaust missing constructor tester: " + std::string(c.name);
                        return false;
                    }
                }
                return true;
            }
            out_error = ":dt-exhaust missing datatype tester literals";
            return false;
        }
        case ResoluteRule::DT_ACYCLIC: {
            // Soundness: collect assumed equalities `(not (= a b))` and check that some term
            // reaches a strict constructor subterm of itself through assumed equalities + ctor edges.
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> eq_adj;
            std::vector<Term*> nodes;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> node_set;
            auto add_node = [&](Term* t) {
                t = unwrap_annot(t);
                if (t && node_set.insert(t).second) nodes.push_back(t);
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg && is_eq_pair(atom, a, b)) {
                    a = unwrap_annot(a); b = unwrap_annot(b);
                    if (has_dt_subterm_cycle(a, b, true) || has_dt_subterm_cycle(b, a, true)) return true;
                    eq_adj[a].push_back(b);
                    eq_adj[b].push_back(a);
                    add_node(a); add_node(b);
                }
            }
            for (Term* start : nodes) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis0{start}, vis1;
                std::vector<std::pair<Term*, bool>> q{{start, false}};
                for (size_t qi = 0; qi < q.size() && qi < 1024; ++qi) {
                    auto [u, strict] = q[qi];
                    if (strict && u == start) return true;
                    if (auto it = eq_adj.find(u); it != eq_adj.end()) {
                        for (Term* v : it->second) {
                            auto& vs = strict ? vis1 : vis0;
                            if (vs.insert(v).second) q.emplace_back(v, strict);
                        }
                    }
                    if (u->is_application() && u->as_app()->function()->is_constructor()) {
                        for (Term* ch : u->as_app()->parameters()) {
                            Term* cu = unwrap_annot(ch);
                            if (cu && vis1.insert(cu).second) q.emplace_back(cu, true);
                        }
                    }
                }
            }
            out_error = ":dt-acyclic missing strict constructor subterm cycle";
            return false;
        }
        case ResoluteRule::DT_CONS: {
            // Exact shapes matching DataTypeRules.dtCons & datatype_theory.cpp (dtDistinct / dtInject / dtAcyclic):
            // 1) Two distinct constructors C1(...) and C2(...) reachable via assumed equalities `(not (= a b))`.
            // 2) Two same-constructor apps C(a_0...) and C(b_0...) reachable via assumed equalities with `(= a_k b_k)`.
            // 3) `(cl (not ((_ is C) u)) (= (C (sel_i u) ...) u))` constructor reconstruction.
            // 4) Strict constructor cycle across assumed equalities `(not (= a b))`.
            auto is_ctor_app = [](Term* t) -> ApplicationTerm* {
                t = unwrap_annot(t);
                return (t && t->is_application() && t->as_app()->function()->is_constructor()) ? t->as_app() : nullptr;
            };
            auto is_recon = [&](Term* ctor_t, Term* u_t, std::string_view cname) -> bool {
                auto* ca = is_ctor_app(ctor_t);
                if (!ca || ca->function()->name() != cname) return false;
                Sort* ds = ca->sort()->real_sort();
                if (!ds->is_datatype_sort()) return false;
                for (const auto& c : ds->symbol()->dt_constructors()) {
                    if (c.name != cname) continue;
                    if (ca->num_params() != c.selectors.size()) return false;
                    for (size_t i = 0; i < c.selectors.size(); ++i) {
                        Term* ai = unwrap_annot(ca->param(i));
                        if (!ai || !ai->is_application() || ai->as_app()->num_params() != 1 ||
                            !ai->as_app()->function()->is_selector() ||
                            ai->as_app()->function()->name() != c.selectors[i] ||
                            unwrap_annot(ai->as_app()->param(0)) != unwrap_annot(u_t)) return false;
                    }
                    return true;
                }
                return false;
            };
            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> eq_adj;
            std::vector<Term*> nodes;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> node_set;
            auto uf_find = [&](auto&& self, Term* t) -> Term* {
                auto it = uf.find(t);
                if (it == uf.end() || it->second == t) return t;
                return it->second = self(self, it->second);
            };
            auto uf_add = [&](Term* t) {
                t = unwrap_annot(t);
                if (t && node_set.insert(t).second) { uf[t] = t; nodes.push_back(t); }
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg && is_eq_pair(atom, a, b)) {
                    a = unwrap_annot(a); b = unwrap_annot(b);
                    uf_add(a); uf_add(b);
                    eq_adj[a].push_back(b);
                    eq_adj[b].push_back(a);
                    Term* ra = uf_find(uf_find, a);
                    Term* rb = uf_find(uf_find, b);
                    if (ra != rb) uf[ra] = rb;
                    if (has_dt_subterm_cycle(a, b, true) || has_dt_subterm_cycle(b, a, true)) return true;
                }
                std::string_view cn; Term* targ = nullptr;
                bool is_neg_t = (neg && is_tester(atom, cn, targ));
                if (!is_neg_t && neg && is_eq_pair(atom, a, b)) {
                    if (unwrap_annot(a) == th.true_term() && is_tester(b, cn, targ)) is_neg_t = true;
                    else if (unwrap_annot(b) == th.true_term() && is_tester(a, cn, targ)) is_neg_t = true;
                }
                if (is_neg_t) {
                    for (Term* pl : lits) {
                        bool pn = false; Term* pat = strip_neg(pl, pn);
                        Term *pa = nullptr, *pb = nullptr;
                        if (pn || !is_eq_pair(pat, pa, pb)) continue;
                        if (is_recon(pa, targ, cn) && unwrap_annot(pb) == unwrap_annot(targ)) return true;
                        if (is_recon(pb, targ, cn) && unwrap_annot(pa) == unwrap_annot(targ)) return true;
                    }
                }
            }
            auto uf_merge = [&](Term* x, Term* y) {
                Term* rx = uf_find(uf_find, x);
                Term* ry = uf_find(uf_find, y);
                if (rx != ry) { uf[rx] = ry; return true; }
                return false;
            };
            // Collect all subterms of nodes so congruence closure catches `(f a) = (f b)` from `a = b`.
            std::vector<Term*> cc_nodes = nodes;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> cc_seen = node_set;
            for (size_t ni = 0; ni < cc_nodes.size() && cc_nodes.size() < 4096; ++ni) {
                Term* cur = cc_nodes[ni];
                if (cur && cur->is_application()) {
                    for (Term* ch : cur->as_app()->parameters()) {
                        Term* cu = unwrap_annot(ch);
                        if (cu && cc_seen.insert(cu).second) {
                            uf[cu] = cu;
                            cc_nodes.push_back(cu);
                        }
                    }
                }
            }
            for (int iter = 0; iter < 64; ++iter) {
                bool changed = false;
                std::unordered_map<FunctionSymbol*, std::vector<ApplicationTerm*>> by_fn;
                for (Term* t : cc_nodes) {
                    if (t->is_application() && t->as_app()->num_params() > 0) {
                        by_fn[t->as_app()->function()].push_back(t->as_app());
                    }
                }
                for (const auto& [fn, apps] : by_fn) {
                    (void)fn;
                    if (apps.size() > 512) continue;
                    for (size_t i = 0; i < apps.size(); ++i) {
                        for (size_t j = i + 1; j < apps.size(); ++j) {
                            if (apps[i]->num_params() != apps[j]->num_params()) continue;
                            if (uf_find(uf_find, apps[i]) == uf_find(uf_find, apps[j])) continue;
                            bool same_args = true;
                            for (size_t k = 0; k < apps[i]->num_params(); ++k) {
                                if (uf_find(uf_find, unwrap_annot(apps[i]->param(k))) !=
                                    uf_find(uf_find, unwrap_annot(apps[j]->param(k)))) {
                                    same_args = false; break;
                                }
                            }
                            if (same_args) changed |= uf_merge(apps[i], apps[j]);
                        }
                    }
                }
                // DT injectivity saturation: if C(a_0...) == C(b_0...), then a_k == b_k.
                std::unordered_map<Term*, std::vector<ApplicationTerm*>, TermPtrHash, TermPtrEq> cur_ctors;
                for (Term* t : cc_nodes) {
                    if (auto* ca = is_ctor_app(t)) cur_ctors[uf_find(uf_find, t)].push_back(ca);
                }
                for (const auto& [rep, cs] : cur_ctors) {
                    (void)rep;
                    for (size_t i = 0; i < cs.size(); ++i) {
                        for (size_t j = i + 1; j < cs.size(); ++j) {
                            if (cs[i]->function()->name() == cs[j]->function()->name() &&
                                cs[i]->num_params() == cs[j]->num_params()) {
                                for (size_t k = 0; k < cs[i]->num_params(); ++k) {
                                    changed |= uf_merge(unwrap_annot(cs[i]->param(k)),
                                                        unwrap_annot(cs[j]->param(k)));
                                }
                            }
                        }
                    }
                }
                if (!changed) break;
            }
            std::unordered_map<Term*, std::vector<ApplicationTerm*>, TermPtrHash, TermPtrEq> class_ctors;
            for (Term* t : cc_nodes) {
                if (auto* ca = is_ctor_app(t)) class_ctors[uf_find(uf_find, t)].push_back(ca);
            }
            for (const auto& [rep, cs] : class_ctors) {
                (void)rep;
                for (size_t i = 0; i < cs.size(); ++i) {
                    for (size_t j = i + 1; j < cs.size(); ++j) {
                        if (cs[i]->function()->name() != cs[j]->function()->name()) return true;
                        if (cs[i]->num_params() == cs[j]->num_params()) {
                            for (Term* pl : lits) {
                                bool pn = false; Term* pat = strip_neg(pl, pn);
                                Term *pa = nullptr, *pb = nullptr;
                                if (pn || !is_eq_pair(pat, pa, pb)) continue;
                                pa = unwrap_annot(pa); pb = unwrap_annot(pb);
                                for (size_t k = 0; k < cs[i]->num_params(); ++k) {
                                    Term* x = unwrap_annot(cs[i]->param(k));
                                    Term* y = unwrap_annot(cs[j]->param(k));
                                    if ((pa == x && pb == y) || (pa == y && pb == x)) return true;
                                }
                            }
                        }
                    }
                }
            }
            for (Term* start : nodes) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis0{start}, vis1;
                std::vector<std::pair<Term*, bool>> q{{start, false}};
                for (size_t qi = 0; qi < q.size() && qi < 1024; ++qi) {
                    auto [u, strict] = q[qi];
                    if (strict && u == start) return true;
                    if (auto it = eq_adj.find(u); it != eq_adj.end()) {
                        for (Term* v : it->second) {
                            auto& vs = strict ? vis1 : vis0;
                            if (vs.insert(v).second) q.emplace_back(v, strict);
                        }
                    }
                    if (u->is_application() && u->as_app()->function()->is_constructor()) {
                        for (Term* ch : u->as_app()->parameters()) {
                            Term* cu = unwrap_annot(ch);
                            if (cu && vis1.insert(cu).second) q.emplace_back(cu, true);
                        }
                    }
                }
            }
            out_error = ":dt-cons failed constructor distinctness/injectivity/reconstruction check";
            return false;
        }
        case ResoluteRule::DT_MATCH: {
            // Exact shapes matching DataTypeRules.dtMatch & datatype_theory.cpp (dtMatch):
            // 1) `(cl (= (match ...) (ite ...)))`
            // 2) `(cl (not ((_ is C) u)) (= (C (sel_i u) ...) u))` (also allowing `(= true ((_ is C) u))`).
            auto is_recon = [&](Term* ctor_t, Term* u_t, std::string_view cname) -> bool {
                ctor_t = unwrap_annot(ctor_t);
                if (!ctor_t || !ctor_t->is_application() || !ctor_t->as_app()->function()->is_constructor()) return false;
                auto* ca = ctor_t->as_app();
                if (ca->function()->name() != cname) return false;
                Sort* ds = ca->sort()->real_sort();
                if (!ds->is_datatype_sort()) return false;
                for (const auto& c : ds->symbol()->dt_constructors()) {
                    if (c.name != cname) continue;
                    if (ca->num_params() != c.selectors.size()) return false;
                    for (size_t i = 0; i < c.selectors.size(); ++i) {
                        Term* ai = unwrap_annot(ca->param(i));
                        if (!ai || !ai->is_application() || ai->as_app()->num_params() != 1 ||
                            !ai->as_app()->function()->is_selector() ||
                            ai->as_app()->function()->name() != c.selectors[i] ||
                            unwrap_annot(ai->as_app()->param(0)) != unwrap_annot(u_t)) return false;
                    }
                    return true;
                }
                return false;
            };
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    if (unwrap_annot(a)->is_match() || unwrap_annot(b)->is_match()) return true;
                }
                std::string_view cn; Term* targ = nullptr;
                bool is_neg_t = (neg && is_tester(atom, cn, targ));
                if (neg && is_eq_pair(atom, a, b)) {
                    if (unwrap_annot(a) == th.true_term() && is_tester(b, cn, targ)) is_neg_t = true;
                    else if (unwrap_annot(b) == th.true_term() && is_tester(a, cn, targ)) is_neg_t = true;
                }
                if (is_neg_t) {
                    for (Term* pl : lits) {
                        bool pn = false; Term* pat = strip_neg(pl, pn);
                        Term *pa = nullptr, *pb = nullptr;
                        if (pn || !is_eq_pair(pat, pa, pb)) continue;
                        if (is_recon(pa, targ, cn) && unwrap_annot(pb) == unwrap_annot(targ)) return true;
                        if (is_recon(pb, targ, cn) && unwrap_annot(pa) == unwrap_annot(targ)) return true;
                    }
                }
            }
            out_error = ":dt-match failed match/constructor-reconstruction check";
            return false;
        }
        default:
            return true;
    }
}

bool verify_bv_axiom(ResoluteRule rule, const std::vector<Term*>& lits, std::string& out_error) {
    if (lits.empty()) {
        out_error = std::string(resolute_rule_name(rule)) + " axiom has empty clause";
        return false;
    }
    if (rule == ResoluteRule::POW2CONST) {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg && is_eq_pair(atom, a, b)) {
                auto check_p2 = [](Term* p2, Term* val) -> bool {
                    if (!p2 || !p2->is_application() || p2->as_app()->num_params() != 1) return false;
                    std::string_view pfn = p2->as_app()->function()->name();
                    if (pfn != "pow2" && pfn != "@pow2") return false;
                    Term* arg = unwrap_annot(p2->as_app()->param(0));
                    if (!arg || !arg->is_constant() || !val || !val->is_constant()) return false;
                    Rational er = arg->as_const()->rational();
                    Rational vr = val->as_const()->rational();
                    if (!er.is_integral() || er.signum() < 0 || !vr.is_integral()) return false;
                    if (er > Rational::value_of(256, 1)) return false;
                    uint32_t e = static_cast<uint32_t>(er.numerator().to_u64());
                    return vr.numerator() == BigInt::pow2(e);
                };
                if (check_p2(a, b) || check_p2(b, a)) return true;
            }
        }
        out_error = ":pow2const failed exact 2^c evaluation check";
        return false;
    }
    auto term_has_fn = [](Term* root, std::initializer_list<std::string_view> names) -> bool {
        if (!root) return false;
        std::vector<Term*> st{root};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        while (!st.empty()) {
            Term* t = unwrap_annot(st.back());
            st.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                std::string_view fn = t->as_app()->function()->name();
                for (std::string_view n : names) if (fn == n) return true;
                for (Term* p : t->as_app()->parameters()) st.push_back(p);
            }
        }
        return false;
    };
    auto any_lit_has_fn = [&](std::initializer_list<std::string_view> names) -> bool {
        for (Term* l : lits) if (term_has_fn(l, names)) return true;
        return false;
    };
    if (rule == ResoluteRule::POW2ADD) {
        if (!any_lit_has_fn({"pow2", "@pow2"}) || !any_lit_has_fn({smtlib::MUL}) || !any_lit_has_fn({smtlib::PLUS})) {
            out_error = ":pow2add missing pow2(a+b) = pow2(a)*pow2(b) structure";
            return false;
        }
        return true;
    }
    if (rule == ResoluteRule::LOG2LOW || rule == ResoluteRule::LOG2HIGH) {
        if (!any_lit_has_fn({"log2", "@log2"}) || !any_lit_has_fn({"pow2", "@pow2"})) {
            out_error = std::string(resolute_rule_name(rule)) + " missing pow2/log2 bound structure";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            if (is_app_named(atom, smtlib::LEQ) || is_app_named(atom, smtlib::LT) ||
                is_app_named(atom, smtlib::GEQ) || is_app_named(atom, smtlib::GT)) return true;
        }
        out_error = std::string(resolute_rule_name(rule)) + " missing inequality literal";
        return false;
    }
    if (rule == ResoluteRule::BWANDNONNEG) {
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            if (!atom || !atom->is_application() || atom->as_app()->num_params() != 2) continue;
            std::string_view fn = atom->as_app()->function()->name();
            if (fn != smtlib::LEQ && fn != smtlib::GEQ) continue;
            bool flip = (fn == smtlib::GEQ);
            SMTAffineTerm d = SMTAffineTerm::from_term(atom->as_app()->param(flip ? 1 : 0));
            d.add(Rational::mone(), SMTAffineTerm::from_term(atom->as_app()->param(flip ? 0 : 1)));
            if (neg) d.negate();
            if (d.num_summands() == 1 && d.constant().is_zero() &&
                d.summands().begin()->value == Rational::mone() &&
                term_has_fn(d.summands().begin()->key, {"intand", "@intand"})) {
                return true; // 0 <= intand(x, y)
            }
        }
        out_error = ":&nonneg failed 0 <= intand(...) check";
        return false;
    }
    if (rule == ResoluteRule::BWANDBOUND) {
        if (!any_lit_has_fn({"intand", "@intand"})) {
            out_error = ":&bound missing intand term";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            if (is_app_named(atom, smtlib::LEQ) || is_app_named(atom, smtlib::LT) ||
                is_app_named(atom, smtlib::GEQ) || is_app_named(atom, smtlib::GT)) return true;
        }
        out_error = ":&bound missing bound literal";
        return false;
    }
    if (rule == ResoluteRule::BWANDFLAT || rule == ResoluteRule::BWANDSHIFT || rule == ResoluteRule::BWANDSPLIT) {
        if (!any_lit_has_fn({"intand", "@intand"})) {
            out_error = std::string(resolute_rule_name(rule)) + " missing intand term";
            return false;
        }
        for (Term* l : lits) {
            bool neg = false; Term* atom = strip_neg(l, neg);
            Term *a = nullptr, *b = nullptr;
            if (!neg && is_eq_pair(atom, a, b)) return true;
        }
        out_error = std::string(resolute_rule_name(rule)) + " missing positive equality";
        return false;
    }
    if (rule == ResoluteRule::INT2SBV2INT || rule == ResoluteRule::UBV2INT2BV) {
        if (!any_lit_has_fn({smtlib::SBV_TO_INT, smtlib::UBV_TO_INT, "int_to_bv", smtlib::BV2NAT, smtlib::NAT2BV})) {
            out_error = std::string(resolute_rule_name(rule)) + " missing BV/Int conversion term";
            return false;
        }
    }
    for (Term* l : lits) {
        bool neg = false; Term* atom = strip_neg(l, neg);
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair(atom, a, b)) return true;
        if (is_app_named(atom, smtlib::LEQ) || is_app_named(atom, smtlib::LT) ||
            is_app_named(atom, smtlib::GEQ) || is_app_named(atom, smtlib::GT)) return true;
    }
    out_error = std::string(resolute_rule_name(rule)) + " missing BV/range equality or bound literal";
    return false;
}

bool verify_ite_proxy_clause(Theory& th, const std::vector<Term*>& lits,
                             const std::vector<std::pair<Term*, Term*>>* aux_defs) {
    if (!aux_defs || aux_defs->empty() || lits.empty() || lits.size() > 2) return false;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> proxy_to_orig;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> orig_to_proxy;
    for (const auto& [proxy, orig] : *aux_defs) {
        if (!proxy || !orig || !proxy->is_application()) continue;
        auto* pa = proxy->as_app();
        if (pa->num_params() != 0) continue;
        std::string_view nm = pa->function()->name();
        if (nm.empty() || nm[0] != '@') continue;
        Term* uo = unwrap_annot(orig);
        if (is_app_named(uo, smtlib::ABS)) continue;
        proxy_to_orig.emplace(proxy, uo);
        orig_to_proxy.emplace(uo, proxy);
    }
    if (proxy_to_orig.empty()) return false;
    auto eval_const_int = [](auto&& self, Term* e, Rational& out) -> bool {
        e = unwrap_annot(e);
        if (!e) return false;
        if (e->is_constant()) { out = e->as_const()->rational(); return true; }
        if (!e->is_application()) return false;
        auto* ap = e->as_app();
        std::string_view fn = ap->function()->name();
        if (ap->num_params() == 2) {
            if (fn == smtlib::MOD) {
                Rational r1;
                if (self(self, ap->param(1), r1) && r1.is_integral() && !r1.is_zero()) {
                    SMTAffineTerm af = SMTAffineTerm::from_term(ap->param(0));
                    if (af.is_zero()) { out = Rational::zero(); return true; }
                }
            }
            Rational r0, r1;
            if (!self(self, ap->param(0), r0) || !self(self, ap->param(1), r1)) return false;
            if (fn == smtlib::PLUS) { out = r0.add(r1); return true; }
            if (fn == smtlib::MINUS) { out = r0.sub(r1); return true; }
            if (fn == smtlib::MUL) { out = r0.mul(r1); return true; }
            if (fn == smtlib::DIV && r0.is_integral() && r1.is_integral() && !r1.is_zero()) {
                Rational q = r0.div(r1);
                out = r1.signum() > 0 ? q.floor() : q.ceil();
                return true;
            }
            if (fn == smtlib::MOD && r0.is_integral() && r1.is_integral() && !r1.is_zero()) {
                Rational q = r0.div(r1);
                q = r1.signum() > 0 ? q.floor() : q.ceil();
                out = r0.sub(q.mul(r1));
                return true;
            }
        } else if (ap->num_params() == 1 && fn == smtlib::MINUS) {
            Rational r0;
            if (!self(self, ap->param(0), r0)) return false;
            out = r0.negate();
            return true;
        }
        return false;
    };
    auto to_poly = [](auto&& self, Term* t, std::map<std::vector<uint32_t>, Rational>& out, int depth) -> bool {
        if (depth > 24) return false;
        t = unwrap_annot(t);
        if (!t) return false;
        auto add_mon = [&](const std::vector<uint32_t>& m, const Rational& c) {
            if (c.is_zero()) return;
            auto it = out.find(m);
            if (it == out.end()) out.emplace(m, c);
            else {
                it->second = it->second.add(c);
                if (it->second.is_zero()) out.erase(it);
            }
        };
        if (t->is_constant()) { add_mon({}, t->as_const()->rational()); return out.size() <= 64; }
        if (t->is_application()) {
            auto* ap = t->as_app();
            std::string_view fn = ap->function()->name();
            if (fn == smtlib::TO_REAL && ap->num_params() == 1) {
                return self(self, ap->param(0), out, depth + 1);
            }
            if (fn == smtlib::PLUS) {
                for (Term* ch : ap->parameters()) {
                    if (!self(self, ch, out, depth + 1) || out.size() > 64) return false;
                }
                return true;
            }
            if (fn == smtlib::MINUS && ap->num_params() >= 1) {
                if (ap->num_params() == 1) {
                    std::map<std::vector<uint32_t>, Rational> sub;
                    if (!self(self, ap->param(0), sub, depth + 1)) return false;
                    for (const auto& [m, c] : sub) add_mon(m, c.negate());
                    return out.size() <= 64;
                }
                if (!self(self, ap->param(0), out, depth + 1)) return false;
                for (size_t i = 1; i < ap->num_params(); ++i) {
                    std::map<std::vector<uint32_t>, Rational> sub;
                    if (!self(self, ap->param(i), sub, depth + 1)) return false;
                    for (const auto& [m, c] : sub) add_mon(m, c.negate());
                    if (out.size() > 64) return false;
                }
                return true;
            }
            if (fn == smtlib::MUL && ap->num_params() >= 1) {
                std::map<std::vector<uint32_t>, Rational> acc;
                acc.emplace(std::vector<uint32_t>{}, Rational::one());
                for (Term* ch : ap->parameters()) {
                    std::map<std::vector<uint32_t>, Rational> rhs;
                    if (!self(self, ch, rhs, depth + 1)) return false;
                    std::map<std::vector<uint32_t>, Rational> prod;
                    for (const auto& [m1, c1] : acc) {
                        for (const auto& [m2, c2] : rhs) {
                            std::vector<uint32_t> m;
                            m.reserve(m1.size() + m2.size());
                            std::merge(m1.begin(), m1.end(), m2.begin(), m2.end(), std::back_inserter(m));
                            Rational cv = c1.mul(c2);
                            if (cv.is_zero()) continue;
                            auto it = prod.find(m);
                            if (it == prod.end()) prod.emplace(std::move(m), cv);
                            else {
                                it->second = it->second.add(cv);
                                if (it->second.is_zero()) prod.erase(it);
                            }
                            if (prod.size() > 64) return false;
                        }
                    }
                    acc = std::move(prod);
                }
                for (const auto& [m, c] : acc) add_mon(m, c);
                return out.size() <= 64;
            }
        }
        add_mon({t->id()}, Rational::one());
        return out.size() <= 64;
    };
    std::map<std::pair<std::map<std::vector<uint32_t>, Rational>, uint32_t>, Term*> div_poly_to_proxy;
    for (const auto& [orig_t, proxy_t] : orig_to_proxy) {
        if (is_app_named(orig_t, smtlib::DIV) && orig_t->as_app()->num_params() == 2) {
            std::map<std::vector<uint32_t>, Rational> dp;
            if (to_poly(to_poly, orig_t->as_app()->param(0), dp, 0)) {
                div_poly_to_proxy.emplace(std::make_pair(std::move(dp), orig_t->as_app()->param(1)->id()), proxy_t);
            }
        }
    }
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> lift_memo;
    std::function<Term*(Term*, Term*)> lift_p = [&](Term* x, Term* root) -> Term* {
        x = unwrap_annot(x);
        if (!x) return x;
        if (x != root) {
            if (auto it = orig_to_proxy.find(x); it != orig_to_proxy.end()) return it->second;
            if (auto mit = lift_memo.find(x); mit != lift_memo.end()) return mit->second;
        }
        if (!x->is_application() || x->as_app()->num_params() == 0) return x;
        auto* app = x->as_app();
        if (app->function()->name() == smtlib::MOD && app->num_params() == 2) {
            Term* ma = unwrap_annot(app->param(0));
            Term* mb = unwrap_annot(app->param(1));
            if (mb && mb->is_constant() && !mb->as_const()->rational().is_zero()) {
                Sort* is = ma->sort()->real_sort();
                Sort* s2[2] = {is, is};
                FunctionSymbol* div_f = th.get_function(smtlib::DIV, s2);
                FunctionSymbol* mul_f = th.get_function(smtlib::MUL, s2);
                FunctionSymbol* sub_f = th.get_function(smtlib::MINUS, s2);
                if (div_f && mul_f && sub_f) {
                    Term* la = lift_p(ma, root);
                    std::map<std::vector<uint32_t>, Rational> lp0;
                    if (to_poly(to_poly, la, lp0, 0) && lp0.empty()) {
                        Term* z = th.constant(Rational::zero(), is);
                        if (x != root) lift_memo.emplace(x, z);
                        return z;
                    }
                    Rational rc;
                    if (eval_const_int(eval_const_int, x, rc)) {
                        Term* ct = th.constant(rc, is);
                        if (x != root) lift_memo.emplace(x, ct);
                        return ct;
                    }
                    Term* dv = th.term(div_f, la, mb);
                    if (auto dit = orig_to_proxy.find(dv); dit != orig_to_proxy.end()) {
                        dv = dit->second;
                    } else if (la != ma) {
                        Term* dv_raw = th.term(div_f, ma, mb);
                        if (auto d2 = orig_to_proxy.find(dv_raw); d2 != orig_to_proxy.end()) {
                            dv = d2->second;
                        } else {
                            std::map<std::vector<uint32_t>, Rational> lp;
                            if (to_poly(to_poly, la, lp, 0)) {
                                if (auto d3 = div_poly_to_proxy.find({lp, mb->id()}); d3 != div_poly_to_proxy.end()) {
                                    dv = d3->second;
                                }
                            }
                        }
                    } else {
                        std::map<std::vector<uint32_t>, Rational> lp;
                        if (to_poly(to_poly, la, lp, 0)) {
                            if (auto d3 = div_poly_to_proxy.find({lp, mb->id()}); d3 != div_poly_to_proxy.end()) {
                                dv = d3->second;
                            }
                        }
                    }
                    Term* res = th.term(sub_f, la, th.term(mul_f, mb, dv));
                    if (x != root) lift_memo.emplace(x, res);
                    return res;
                }
            }
        }
        bool ch = false;
        std::vector<Term*> nps;
        nps.reserve(app->num_params());
        for (Term* p : app->parameters()) {
            Term* lp = lift_p(p, root);
            if (lp != p) ch = true;
            nps.push_back(lp);
        }
        Term* res = ch ? th.term(app->function(), nps) : x;
        if (ch && x != root) {
            if (auto it = orig_to_proxy.find(res); it != orig_to_proxy.end()) res = it->second;
        }
        if (x != root) lift_memo.emplace(x, res);
        return res;
    };
    auto unwrap_bool_eq = [&](Term* x) -> Term* {
        x = unwrap_annot(x);
        bool neg = false;
        Term* at = strip_neg(x, neg);
        Term *a = nullptr, *b = nullptr;
        if (is_eq_pair(at, a, b) && a->sort()->real_sort()->is_bool_sort()) {
            Term* ua = unwrap_annot(a);
            Term* ub = unwrap_annot(b);
            Term* inner = nullptr;
            bool flip = false;
            if (ua == th.true_term()) inner = ub;
            else if (ub == th.true_term()) inner = ua;
            else if (ua == th.false_term()) { inner = ub; flip = true; }
            else if (ub == th.false_term()) { inner = ua; flip = true; }
            if (inner) {
                bool eff_neg = neg ^ flip;
                return eff_neg ? th.term(th.not_fun(), inner) : inner;
            }
        }
        return x;
    };
    auto same_lit = [&](Term* a, Term* b) -> bool {
        a = unwrap_bool_eq(a); b = unwrap_bool_eq(b);
        if (a == b) return true;
        bool na = false, nb = false;
        Term* aa = strip_neg(a, na);
        Term* ab = strip_neg(b, nb);
        if (na != nb) return false;
        if (aa == ab) return true;
        Term *xa = nullptr, *xb = nullptr, *ya = nullptr, *yb = nullptr;
        if (is_eq_pair(aa, xa, xb) && is_eq_pair(ab, ya, yb)) {
            return (xa == ya && xb == yb) || (xa == yb && xb == ya);
        }
        return false;
    };
    auto check_eq = [&](Term* eq_lit, Term* cond_lit) -> bool {
        bool eneg = false;
        Term* eat = strip_neg(eq_lit, eneg);
        Term *ea = nullptr, *eb = nullptr;
        if (eneg || !is_eq_pair(eat, ea, eb)) return false;
        auto try_dir = [&](Term* p, Term* val) -> bool {
            auto it = proxy_to_orig.find(unwrap_annot(p));
            if (it == proxy_to_orig.end()) return false;
            Term* orig = it->second;
            if (!is_app_named(orig, smtlib::ITE) || orig->as_app()->num_params() != 3) return false;
            Term* c_raw = unwrap_annot(orig->as_app()->param(0));
            Term* t_raw = unwrap_annot(orig->as_app()->param(1));
            Term* e_raw = unwrap_annot(orig->as_app()->param(2));
            Term* t_lift = lift_p(t_raw, orig);
            Term* e_lift = lift_p(e_raw, orig);
            // Handle `mod` expansion equivalence inside `=` / `distinct` / Bool atoms via `lift_p`.
            auto norm_struct = [&](auto&& self, Term* t) -> Term* {
                t = unwrap_annot(t);
                if (!t || !t->is_application()) return t;
                auto* ap = t->as_app();
                if (ap->num_params() == 0) return t;
                if (ap->function()->name() == smtlib::TO_REAL && ap->num_params() == 1) {
                    Term* inner = self(self, ap->param(0));
                    if (inner->sort()->real_sort()->is_int_sort()) return inner;
                }
                std::vector<Term*> ps;
                ps.reserve(ap->num_params());
                bool ch = false;
                for (Term* p : ap->parameters()) {
                    Term* lp = self(self, p);
                    if (lp != p) ch = true;
                    ps.push_back(lp);
                }
                if (is_app_named(t, smtlib::EQUALS) && ps.size() == 2 && ps[1]->id() < ps[0]->id()) {
                    std::swap(ps[0], ps[1]); ch = true;
                }
                if (is_app_named(t, smtlib::DISTINCT) && ps.size() == 2 && ps[1]->id() < ps[0]->id()) {
                    std::swap(ps[0], ps[1]); ch = true;
                }
                if (is_app_named(t, smtlib::PLUS) || is_app_named(t, smtlib::MINUS) ||
                    is_app_named(t, smtlib::MUL) || is_app_named(t, smtlib::TO_REAL)) {
                    if (t->sort()->real_sort()->is_numeric_sort()) {
                        SMTAffineTerm af = SMTAffineTerm::from_term(ch ? th.term(ap->function(), ps) : t);
                        if (af.summands().size() <= 8) return af.to_term(th, t->sort()->real_sort());
                    }
                }
                return ch ? th.term(ap->function(), ps) : t;
            };
            bool match_t = (unwrap_annot(val) == t_lift || unwrap_annot(val) == t_raw);
            bool match_e = (unwrap_annot(val) == e_lift || unwrap_annot(val) == e_raw);
            if (!match_t || !match_e) {
                Term* nv = norm_struct(norm_struct, val);
                if (!match_t && nv == norm_struct(norm_struct, t_lift)) match_t = true;
                if (!match_e && nv == norm_struct(norm_struct, e_lift)) match_e = true;
                Rational rv, rb;
                if ((!match_t || !match_e) && eval_const_int(eval_const_int, val, rv)) {
                    if (!match_t && eval_const_int(eval_const_int, t_raw, rb) && rv == rb) match_t = true;
                    if (!match_e && eval_const_int(eval_const_int, e_raw, rb) && rv == rb) match_e = true;
                }
                if (!match_t || !match_e) {
                    std::map<std::vector<uint32_t>, Rational> pv, pb;
                    if (to_poly(to_poly, val, pv, 0)) {
                        if (!match_t && to_poly(to_poly, t_lift, pb, 0) && pv == pb) match_t = true;
                        pb.clear();
                        if (!match_e && to_poly(to_poly, e_lift, pb, 0) && pv == pb) match_e = true;
                    }
                }
            }
            if (!match_t && !match_e) return false;
            if (!cond_lit) {
                if (c_raw == th.true_term() && match_t) return true;
                if (c_raw == th.false_term() && match_e) return true;
                Term *ca = nullptr, *cb = nullptr;
                if (is_eq_pair(c_raw, ca, cb) && unwrap_annot(ca) == unwrap_annot(cb) && match_t) return true;
                if (is_app_named(c_raw, smtlib::DISTINCT) && c_raw->as_app()->num_params() == 2 &&
                    unwrap_annot(c_raw->as_app()->param(0)) == unwrap_annot(c_raw->as_app()->param(1)) && match_e) return true;
                if ((is_app_named(c_raw, smtlib::LT) || is_app_named(c_raw, smtlib::GT)) &&
                    c_raw->as_app()->num_params() == 2 &&
                    unwrap_annot(c_raw->as_app()->param(0)) == unwrap_annot(c_raw->as_app()->param(1)) && match_e) return true;
                if ((is_app_named(c_raw, smtlib::LEQ) || is_app_named(c_raw, smtlib::GEQ)) &&
                    c_raw->as_app()->num_params() == 2 &&
                    unwrap_annot(c_raw->as_app()->param(0)) == unwrap_annot(c_raw->as_app()->param(1)) && match_t) return true;
                if (is_eq_pair(c_raw, ca, cb)) {
                    Rational r0, r1;
                    if (eval_const_int(eval_const_int, ca, r0) && eval_const_int(eval_const_int, cb, r1)) {
                        if ((r0 == r1 && match_t) || (r0 != r1 && match_e)) return true;
                    }
                    // Exact affine difference check after lifting `mod` -> `x - k*@div` (covers rw100/rw101/rw104).
                    auto check_aff_eq = [&](Term* la, Term* lb) -> bool {
                        if (!la->sort()->real_sort()->is_numeric_sort() || !lb->sort()->real_sort()->is_numeric_sort()) return false;
                        SMTAffineTerm af = SMTAffineTerm::from_term(la);
                        af.add(Rational::mone(), SMTAffineTerm::from_term(lb));
                        if (af.is_zero() && match_t) return true;
                        if (af.is_constant() && !af.constant().is_zero() && match_e) return true;
                        if (match_e && la->sort()->real_sort()->is_int_sort() && lb->sort()->real_sort()->is_int_sort()) {
                            bool all_int = !af.summands().empty() && af.constant().is_integral();
                            BigInt g(0);
                            for (const auto& se : af.summands()) {
                                Term* k = unwrap_annot(se.key);
                                if (!k || !k->sort()->real_sort()->is_int_sort() || !se.value.is_integral()) {
                                    all_int = false; break;
                                }
                                BigInt av = se.value.numerator().abs();
                                g = g.is_zero() ? av : BigInt::gcd(g, av);
                            }
                            if (all_int && !g.is_zero() && !(af.constant().numerator() % g).is_zero()) {
                                return true;
                            }
                        }
                        return false;
                    };
                    if (check_aff_eq(ca, cb) || check_aff_eq(lift_p(ca, orig), lift_p(cb, orig))) return true;
                }
                if (is_app_named(c_raw, smtlib::LEQ) || is_app_named(c_raw, smtlib::LT) ||
                    is_app_named(c_raw, smtlib::GEQ) || is_app_named(c_raw, smtlib::GT)) {
                    Rational r0, r1;
                    if (eval_const_int(eval_const_int, c_raw->as_app()->param(0), r0) &&
                        eval_const_int(eval_const_int, c_raw->as_app()->param(1), r1)) {
                        std::string_view fn = c_raw->as_app()->function()->name();
                        bool cv = (fn == smtlib::LEQ) ? (r0 <= r1) :
                                  (fn == smtlib::LT)  ? (r0 < r1) :
                                  (fn == smtlib::GEQ) ? (r0 >= r1) : (r0 > r1);
                        if ((cv && match_t) || (!cv && match_e)) return true;
                    }
                }
                auto eval_const_bool = [&](auto&& self, Term* e, bool& out, int depth) -> bool {
                    if (depth > 24 || !e) return false;
                    e = unwrap_annot(e);
                    if (e == th.true_term()) { out = true; return true; }
                    if (e == th.false_term()) { out = false; return true; }
                    if (!e->is_application()) return false;
                    auto* ap = e->as_app();
                    std::string_view fn = ap->function()->name();
                    if (fn == smtlib::NOT && ap->num_params() == 1) {
                        bool b = false;
                        if (!self(self, ap->param(0), b, depth + 1)) return false;
                        out = !b; return true;
                    }
                    if (fn == smtlib::AND) {
                        bool has_false = false, all_known = true;
                        for (Term* ch : ap->parameters()) {
                            bool b = false;
                            if (!self(self, ch, b, depth + 1)) all_known = false;
                            else if (!b) { has_false = true; break; }
                        }
                        if (has_false) { out = false; return true; }
                        if (all_known) { out = true; return true; }
                        return false;
                    }
                    if (fn == smtlib::OR) {
                        bool has_true = false, all_known = true;
                        for (Term* ch : ap->parameters()) {
                            bool b = false;
                            if (!self(self, ch, b, depth + 1)) all_known = false;
                            else if (b) { has_true = true; break; }
                        }
                        if (has_true) { out = true; return true; }
                        if (all_known) { out = false; return true; }
                        return false;
                    }
                    if (fn == smtlib::IMPLIES && ap->num_params() == 2) {
                        bool a = false, b = false;
                        bool oka = self(self, ap->param(0), a, depth + 1);
                        bool okb = self(self, ap->param(1), b, depth + 1);
                        if ((oka && !a) || (okb && b)) { out = true; return true; }
                        if (oka && okb) { out = !a || b; return true; }
                        return false;
                    }
                    if (fn == smtlib::XOR && ap->num_params() == 2) {
                        bool a = false, b = false;
                        if (!self(self, ap->param(0), a, depth + 1) || !self(self, ap->param(1), b, depth + 1)) return false;
                        out = (a != b); return true;
                    }
                    if (fn == smtlib::ITE && ap->num_params() == 3) {
                        bool c = false;
                        if (!self(self, ap->param(0), c, depth + 1)) return false;
                        return self(self, ap->param(c ? 1 : 2), out, depth + 1);
                    }
                    if (fn == smtlib::EQUALS && ap->num_params() == 2) {
                        Term* p0 = unwrap_annot(ap->param(0));
                        Term* p1 = unwrap_annot(ap->param(1));
                        if (p0 == p1) { out = true; return true; }
                        if (p0->sort()->real_sort()->is_bool_sort()) {
                            bool a = false, b = false;
                            if (!self(self, p0, a, depth + 1) || !self(self, p1, b, depth + 1)) return false;
                            out = (a == b); return true;
                        }
                        if (p0->sort()->real_sort()->is_numeric_sort() && p1->sort()->real_sort()->is_numeric_sort()) {
                            Rational r0, r1;
                            if (eval_const_int(eval_const_int, p0, r0) && eval_const_int(eval_const_int, p1, r1)) {
                                out = (r0 == r1); return true;
                            }
                            SMTAffineTerm af = SMTAffineTerm::from_term(p0);
                            af.add(Rational::mone(), SMTAffineTerm::from_term(p1));
                            if (af.is_constant()) { out = af.constant().is_zero(); return true; }
                        }
                        return false;
                    }
                    if ((fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT) &&
                        ap->num_params() == 2) {
                        Rational r0, r1;
                        if (eval_const_int(eval_const_int, ap->param(0), r0) &&
                            eval_const_int(eval_const_int, ap->param(1), r1)) {
                            out = (fn == smtlib::LEQ) ? (r0 <= r1) :
                                  (fn == smtlib::LT)  ? (r0 < r1) :
                                  (fn == smtlib::GEQ) ? (r0 >= r1) : (r0 > r1);
                            return true;
                        }
                    }
                    return false;
                };
                bool cb_val = false;
                if (eval_const_bool(eval_const_bool, c_raw, cb_val, 0)) {
                    if ((cb_val && match_t) || (!cb_val && match_e)) return true;
                }
                return false;
            }
            Term* c_lift = lift_p(c_raw, orig);
            Term* nc_raw = th.term(th.not_fun(), c_raw);
            Term* nc_lift = th.term(th.not_fun(), c_lift);
            if (match_t && (same_lit(cond_lit, nc_raw) || same_lit(cond_lit, nc_lift))) return true;
            if (match_e && (same_lit(cond_lit, c_raw) || same_lit(cond_lit, c_lift))) return true;
            // Handle arithmetic comparison normalization (<, <=, >, >=, integer unit-gap, negated).
            auto to_le_aff = [&](Term* lit, SMTAffineTerm& out_aff, bool& out_strict, bool& out_int) -> bool {
                lit = unwrap_bool_eq(lit);
                bool neg = false;
                Term* at = strip_neg(lit, neg);
                if (!at || !at->is_application() || at->as_app()->num_params() != 2) return false;
                std::string_view fn = at->as_app()->function()->name();
                if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ && fn != smtlib::GT) return false;
                Term* p0 = norm_struct(norm_struct, at->as_app()->param(0));
                Term* p1 = norm_struct(norm_struct, at->as_app()->param(1));
                out_int = p0->sort()->real_sort()->is_int_sort() && p1->sort()->real_sort()->is_int_sort();
                bool flip = (fn == smtlib::GEQ || fn == smtlib::GT) ^ neg;
                bool strict = (fn == smtlib::LT || fn == smtlib::GT) ^ neg;
                out_aff = SMTAffineTerm::from_term(flip ? p1 : p0);
                out_aff.add(Rational::mone(), SMTAffineTerm::from_term(flip ? p0 : p1));
                if (strict && out_int) {
                    out_aff.add(Rational::one());
                    strict = false;
                }
                out_strict = strict;
                return true;
            };
            {
                SMTAffineTerm a_cond, a_c;
                bool s_cond = false, s_c = false, i_cond = false, i_c = false;
                auto strip_to_real = [&](const SMTAffineTerm& in) -> SMTAffineTerm {
                    SMTAffineTerm out(in.constant());
                    for (const auto& se : in.summands()) {
                        Term* k = unwrap_annot(se.key);
                        if (is_app_named(k, smtlib::TO_REAL) && k->as_app()->num_params() == 1) {
                            k = unwrap_annot(k->as_app()->param(0));
                        }
                        out.add(se.value, k);
                    }
                    return out;
                };
                auto all_int_valued = [](const SMTAffineTerm& af) {
                    for (const auto& se : af.summands()) {
                        Term* k = unwrap_annot(se.key);
                        if (!k || !k->sort()->real_sort()->is_int_sort() || !se.value.is_integral()) return false;
                    }
                    return af.constant().is_integral();
                };
                auto same_ineq = [&](const SMTAffineTerm& a1, bool s1, bool i1,
                                     const SMTAffineTerm& a2, bool s2, bool i2) -> bool {
                    if (s1 == s2 && a1 == a2) return true;
                    SMTAffineTerm b1 = strip_to_real(a1);
                    SMTAffineTerm b2 = strip_to_real(a2);
                    if (s1 && all_int_valued(b1)) { b1.add(Rational::one()); s1 = false; }
                    if (s2 && all_int_valued(b2)) { b2.add(Rational::one()); s2 = false; }
                    if (s1 == s2 && b1 == b2) return true;
                    if (b1.summands().empty() || b1.summands().size() != b2.summands().size()) return false;
                    auto e0 = *b1.summands().begin();
                    auto* p2 = b2.summands().find_ptr(e0.key);
                    if (!p2 || e0.value.is_zero() || p2->is_zero()) return false;
                    Rational g = p2->div(e0.value); // b2 = g * b1
                    if (g.signum() <= 0) return false;
                    for (const auto& se : b1.summands()) {
                        auto* q = b2.summands().find_ptr(se.key);
                        if (!q || *q != g.mul(se.value)) return false;
                    }
                    if (s1 == s2 && b2.constant() == g.mul(b1.constant())) return true;
                    // Exact integer GCD equivalence: for integer-valued linear combination S and integer g > 0,
                    // `g*S <= -c2` iff `S <= floor(-c2 / g)`.
                    if (!s1 && !s2 && all_int_valued(b1) && all_int_valued(b2) && (i1 || i2)) {
                        if (g.is_integral() && b1.constant().negate() == b2.constant().negate().div(g).floor()) return true;
                        Rational inv = Rational::one().div(g);
                        if (inv.is_integral() && b2.constant().negate() == b1.constant().negate().div(inv).floor()) return true;
                    }
                    return false;
                };
                if (to_le_aff(cond_lit, a_cond, s_cond, i_cond)) {
                    Term* expect_t = nc_raw;
                    Term* expect_e = c_raw;
                    if (match_t && to_le_aff(expect_t, a_c, s_c, i_c) && same_ineq(a_cond, s_cond, i_cond, a_c, s_c, i_c)) return true;
                    if (match_e && to_le_aff(expect_e, a_c, s_c, i_c) && same_ineq(a_cond, s_cond, i_cond, a_c, s_c, i_c)) return true;
                    if (match_t && to_le_aff(nc_lift, a_c, s_c, i_c) && same_ineq(a_cond, s_cond, i_cond, a_c, s_c, i_c)) return true;
                    if (match_e && to_le_aff(c_lift, a_c, s_c, i_c) && same_ineq(a_cond, s_cond, i_cond, a_c, s_c, i_c)) return true;
                    // Distributed polynomial inequality fallback (e.g. `(mod (* (mod ...) x) 2^k)`).
                    auto poly_ineq = [&](Term* lit1, Term* lit2) -> bool {
                        auto get_poly_le = [&](Term* lt, std::map<std::vector<uint32_t>, Rational>& p, bool& st) -> bool {
                            bool ng = false;
                            Term* at = strip_neg(unwrap_bool_eq(lt), ng);
                            if (!at || !at->is_application() || at->as_app()->num_params() != 2) return false;
                            std::string_view fn = at->as_app()->function()->name();
                            if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ && fn != smtlib::GT) return false;
                            bool fl = (fn == smtlib::GEQ || fn == smtlib::GT) ^ ng;
                            st = (fn == smtlib::LT || fn == smtlib::GT) ^ ng;
                            Term* lhs = fl ? at->as_app()->param(1) : at->as_app()->param(0);
                            Term* rhs = fl ? at->as_app()->param(0) : at->as_app()->param(1);
                            std::map<std::vector<uint32_t>, Rational> pr;
                            if (!to_poly(to_poly, lhs, p, 0) || !to_poly(to_poly, rhs, pr, 0)) return false;
                            for (const auto& [m, c] : pr) {
                                auto it = p.find(m);
                                if (it == p.end()) p.emplace(m, c.negate());
                                else { it->second = it->second.sub(c); if (it->second.is_zero()) p.erase(it); }
                            }
                            if (st && lhs->sort()->real_sort()->is_int_sort() && rhs->sort()->real_sort()->is_int_sort()) {
                                auto it = p.find({});
                                if (it == p.end()) p.emplace(std::vector<uint32_t>{}, Rational::one());
                                else { it->second = it->second.add(Rational::one()); if (it->second.is_zero()) p.erase(it); }
                                st = false;
                            }
                            return true;
                        };
                        std::map<std::vector<uint32_t>, Rational> p1, p2;
                        bool st1 = false, st2 = false;
                        if (!get_poly_le(lit1, p1, st1) || !get_poly_le(lit2, p2, st2)) return false;
                        return st1 == st2 && p1 == p2;
                    };
                    if (match_t && poly_ineq(cond_lit, nc_lift)) return true;
                    if (match_e && poly_ineq(cond_lit, c_lift)) return true;
                }
            }
            {
                Term* u_cond = norm_struct(norm_struct, cond_lit);
                Term* u_t = norm_struct(norm_struct, nc_lift);
                Term* u_e = norm_struct(norm_struct, c_lift);
                if (match_t && same_lit(u_cond, u_t)) return true;
                if (match_e && same_lit(u_cond, u_e)) return true;
                // Numeric equality guard equivalence up to linear rearrangement, polynomial expansion, and non-zero scaling.
                auto same_num_eq = [&](Term* l1, Term* l2) -> bool {
                    bool n1 = false, n2 = false;
                    Term* a1 = strip_neg(unwrap_bool_eq(l1), n1);
                    Term* a2 = strip_neg(unwrap_bool_eq(l2), n2);
                    if (n1 != n2) return false;
                    Term *x1 = nullptr, *y1 = nullptr, *x2 = nullptr, *y2 = nullptr;
                    if (!is_eq_pair(a1, x1, y1) || !is_eq_pair(a2, x2, y2)) return false;
                    if (!x1->sort()->real_sort()->is_numeric_sort() || !x2->sort()->real_sort()->is_numeric_sort()) return false;
                    SMTAffineTerm d1 = SMTAffineTerm::from_term(x1);
                    d1.add(Rational::mone(), SMTAffineTerm::from_term(y1));
                    SMTAffineTerm d2 = SMTAffineTerm::from_term(x2);
                    d2.add(Rational::mone(), SMTAffineTerm::from_term(y2));
                    if (d1 == d2) return true;
                    if (!d1.summands().empty() && d1.summands().size() == d2.summands().size()) {
                        auto e0 = *d1.summands().begin();
                        auto* p2 = d2.summands().find_ptr(e0.key);
                        if (p2 && !e0.value.is_zero() && !p2->is_zero()) {
                            Rational k = p2->div(e0.value);
                            if (!k.is_zero() && d2.constant() == k.mul(d1.constant())) {
                                bool all_m = true;
                                for (const auto& se : d1.summands()) {
                                    auto* q = d2.summands().find_ptr(se.key);
                                    if (!q || *q != k.mul(se.value)) { all_m = false; break; }
                                }
                                if (all_m) return true;
                            }
                        }
                    }
                    // Polynomial ring equality check (distributes `*` over `+`/`-`).
                    std::map<std::vector<uint32_t>, Rational> p1, p1r, p2, p2r;
                    auto sub_poly = [](std::map<std::vector<uint32_t>, Rational>& dst, const std::map<std::vector<uint32_t>, Rational>& src) {
                        for (const auto& [m, c] : src) {
                            auto it = dst.find(m);
                            if (it == dst.end()) dst.emplace(m, c.negate());
                            else { it->second = it->second.sub(c); if (it->second.is_zero()) dst.erase(it); }
                        }
                    };
                    if (!to_poly(to_poly, x1, p1, 0) || !to_poly(to_poly, y1, p1r, 0) ||
                        !to_poly(to_poly, x2, p2, 0) || !to_poly(to_poly, y2, p2r, 0)) return false;
                    sub_poly(p1, p1r);
                    sub_poly(p2, p2r);
                    if (p1 == p2) return true;
                    if (p1.empty() || p1.size() != p2.size()) return false;
                    auto f1 = *p1.begin();
                    auto it2 = p2.find(f1.first);
                    if (it2 == p2.end() || f1.second.is_zero() || it2->second.is_zero()) return false;
                    Rational k = it2->second.div(f1.second);
                    if (k.is_zero()) return false;
                    for (const auto& [m, c] : p1) {
                        auto jt = p2.find(m);
                        if (jt == p2.end() || jt->second != k.mul(c)) return false;
                    }
                    return true;
                };
                if (match_t && same_num_eq(u_cond, u_t)) return true;
                if (match_e && same_num_eq(u_cond, u_e)) return true;
            }
            return false;
        };
        return try_dir(ea, eb) || try_dir(eb, ea);
    };
    if (lits.size() == 1) return check_eq(lits[0], nullptr);
    return check_eq(lits[0], lits[1]) || check_eq(lits[1], lits[0]);
}

bool verify_axiom(Theory& th, ResoluteRule rule, const std::string& param,
                  const std::vector<Term*>& lits, std::string& out_error,
                  ResoluteStats* stats, bool allow_oracle,
                  const std::vector<std::pair<Term*, Term*>>* aux_defs) {
    if (rule == ResoluteRule::ORACLE) {
        if (!allow_oracle) {
            out_error = "Disallowed :oracle rule encountered in strict Resolute check";
            return false;
        }
        if (stats) ++stats->oracle_steps;
        return true;
    }

    auto ok = [&]() {
        if (stats) ++stats->verified_axioms;
        return true;
    };

    switch (rule) {
        case ResoluteRule::TRUE_PLUS:
            for (Term* l : lits) if (l == th.true_term()) return ok();
            out_error = ":true+ axiom missing `true`";
            return false;
        case ResoluteRule::FALSE_MINUS:
            for (Term* l : lits) {
                bool neg = false; Term* a = strip_neg(l, neg);
                if (neg && a == th.false_term()) return ok();
            }
            out_error = ":false- axiom missing `(not false)`";
            return false;
        case ResoluteRule::REFL:
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b) && a == b) return ok();
            }
            out_error = ":refl axiom missing reflexive equality (= t t)";
            return false;
        case ResoluteRule::SYMM:
            if (check_tautology_clause(th, lits) || check_local_cc(th, lits)) return ok();
            out_error = ":symm axiom failed equality symmetry check";
            return false;
        case ResoluteRule::TRANS:
        case ResoluteRule::CONG:
            if (check_tautology_clause(th, lits) || check_local_cc(th, lits)) return ok();
            out_error = std::string(resolute_rule_name(rule)) + " axiom failed congruence closure check";
            return false;
        case ResoluteRule::ITE1:
        case ResoluteRule::ITE2:
            if (verify_ite_proxy_clause(th, lits, aux_defs)) return ok();
            if (!verify_core_axiom(th, rule, lits, aux_defs, out_error)) return false;
            return ok();
        case ResoluteRule::NOT_PLUS:
        case ResoluteRule::NOT_MINUS:
        case ResoluteRule::OR_PLUS:
        case ResoluteRule::OR_MINUS:
        case ResoluteRule::AND_PLUS:
        case ResoluteRule::AND_MINUS:
        case ResoluteRule::IMP_PLUS:
        case ResoluteRule::IMP_MINUS:
        case ResoluteRule::IFF_PLUS1:
        case ResoluteRule::IFF_PLUS2:
        case ResoluteRule::IFF_MINUS1:
        case ResoluteRule::IFF_MINUS2:
        case ResoluteRule::XOR_PLUS:
        case ResoluteRule::XOR_MINUS:
        case ResoluteRule::EQ_PLUS:
        case ResoluteRule::EQ_MINUS:
        case ResoluteRule::DISTINCT_PLUS:
        case ResoluteRule::DISTINCT_MINUS:
        case ResoluteRule::EXPAND:
        case ResoluteRule::DEL_ANNOT:
        case ResoluteRule::FORALL_PLUS:
        case ResoluteRule::FORALL_MINUS:
        case ResoluteRule::EXISTS_PLUS:
        case ResoluteRule::EXISTS_MINUS:
            if (!verify_core_axiom(th, rule, lits, aux_defs, out_error)) return false;
            return ok();
        case ResoluteRule::FARKAS:
            if (!verify_farkas_clause(th, lits, param, out_error)) return false;
            return ok();
        case ResoluteRule::TRICHOTOMY:
        case ResoluteRule::TOTAL:
        case ResoluteRule::TOTAL_INT:
        case ResoluteRule::MULPOS:
        case ResoluteRule::TO_INT_HIGH:
        case ResoluteRule::TO_INT_LOW:
        case ResoluteRule::DIVIDE_DEF:
        case ResoluteRule::POLY_PLUS:
        case ResoluteRule::POLY_MUL:
        case ResoluteRule::TO_REAL_DEF:
        case ResoluteRule::DIV_LOW:
        case ResoluteRule::DIV_HIGH:
        case ResoluteRule::MOD_DEF:
        case ResoluteRule::DIVISIBLE_LCM:
            if (!verify_arith_axiom(rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::SELECTSTORE1:
            if (lits.size() == 1) {
                bool neg = false; Term* atom = strip_neg(lits[0], neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    auto match_ss1 = [](Term* sel, Term* val) -> bool {
                        Term *arr = nullptr, *idx = nullptr;
                        if (!is_select_term(sel, arr, idx)) return false;
                        Term *base = nullptr, *si = nullptr, *sv = nullptr;
                        return is_store_term(arr, base, si, sv) && si == idx && sv == val;
                    };
                    if (match_ss1(a, b) || match_ss1(b, a)) return ok();
                }
                out_error = ":selectstore1 unit clause does not match (= (select (store a i v) i) v)";
                return false;
            }
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                auto match_ss1_eq = [&](Term* sel, Term* val) -> bool {
                    Term *arr = nullptr, *idx = nullptr;
                    if (!is_select_term(sel, arr, idx)) return false;
                    // Walk all store terms in the clause connected via negated equalities
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    std::vector<Term*> st(lits.begin(), lits.end());
                    while (!st.empty()) {
                        Term* t = unwrap_annot(st.back()); st.pop_back();
                        if (!t || !seen.insert(t).second) continue;
                        Term *base = nullptr, *si = nullptr, *sv = nullptr;
                        if (is_store_term(t, base, si, sv) && sv == val &&
                            check_local_weak_eq_reach(lits, arr, t, nullptr, false) &&
                            check_local_weak_eq_reach(lits, si, idx, nullptr, false)) {
                            return true;
                        }
                        if (t->is_application()) {
                            for (Term* p : t->as_app()->parameters()) st.push_back(p);
                        }
                    }
                    return false;
                };
                if (match_ss1_eq(a, b) || match_ss1_eq(b, a)) return ok();
            }
            out_error = ":selectstore1 clause failed exact store/select reachability check";
            return false;
        case ResoluteRule::SELECTSTORE2:
            if (lits.size() == 2) {
                auto match_ss2 = [](Term* eq_idx, Term* eq_row) -> bool {
                    bool ni = false, nr = false;
                    Term* ai = strip_neg(eq_idx, ni);
                    Term* ar = strip_neg(eq_row, nr);
                    Term *ia = nullptr, *ib = nullptr, *ra = nullptr, *rb = nullptr;
                    if (ni || nr || !is_eq_pair(ai, ia, ib) || !is_eq_pair(ar, ra, rb)) return false;
                    auto mr = [&](Term* s_sto, Term* s_base) -> bool {
                        Term *sto = nullptr, *j1 = nullptr, *b_arr = nullptr, *j2 = nullptr;
                        if (!is_select_term(s_sto, sto, j1) || !is_select_term(s_base, b_arr, j2)) return false;
                        Term *sb = nullptr, *si = nullptr, *sv = nullptr;
                        if (j1 != j2 || !is_store_term(sto, sb, si, sv) || sb != b_arr) return false;
                        return (ia == si && ib == j1) || (ia == j1 && ib == si);
                    };
                    return mr(ra, rb) || mr(rb, ra);
                };
                if (match_ss2(lits[0], lits[1]) || match_ss2(lits[1], lits[0])) return ok();
                out_error = ":selectstore2 2-literal clause does not match (= i j) \\/ (= (select (store a i v) j) (select a j))";
                return false;
            }
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                Term *sa1 = nullptr, *si1 = nullptr, *sa2 = nullptr, *si2 = nullptr;
                if (!is_select_term(a, sa1, si1) || !is_select_term(b, sa2, si2)) continue;
                if (check_local_weak_eq_reach(lits, sa1, sa2, si1, false) ||
                    check_local_weak_eq_reach(lits, sa1, sa2, si2, false)) {
                    return ok();
                }
            }
            out_error = ":selectstore2 clause failed weak-i select reachability check";
            return false;
        case ResoluteRule::EXTDIFF:
            if (lits.size() == 2) {
                auto match_ext = [](Term* eq_ab, Term* neq_sel) -> bool {
                    bool np = false, nn = false;
                    Term* ap = strip_neg(eq_ab, np);
                    Term* an = strip_neg(neq_sel, nn);
                    Term *a = nullptr, *b = nullptr, *s0 = nullptr, *s1 = nullptr;
                    if (np || !nn || !is_eq_pair(ap, a, b) || !a->sort()->real_sort()->is_array_sort()) return false;
                    if (!is_eq_pair(an, s0, s1)) return false;
                    auto is_diff_of = [&](Term* d) -> bool {
                        d = unwrap_annot(d);
                        if (!d || !d->is_application() || d->as_app()->function()->name() != smtlib::DIFF ||
                            d->as_app()->num_params() != 2) return false;
                        Term* d0 = unwrap_annot(d->as_app()->param(0));
                        Term* d1 = unwrap_annot(d->as_app()->param(1));
                        return (d0 == a && d1 == b) || (d0 == b && d1 == a);
                    };
                    Term *a0 = nullptr, *i0 = nullptr, *a1 = nullptr, *i1 = nullptr;
                    if (is_select_term(s0, a0, i0) && is_select_term(s1, a1, i1) &&
                        i0 == i1 && is_diff_of(i0) && ((a0 == a && a1 == b) || (a0 == b && a1 == a))) {
                        return true;
                    }
                    // Also allow exact 1-store extensionality: (= base (store base k v)) \/ (not (= (select base k) v)).
                    auto match_es1 = [&](Term* base, Term* sto) -> bool {
                        Term *sb = nullptr, *sk = nullptr, *sv = nullptr;
                        if (!is_store_term(sto, sb, sk, sv) || sb != base) return false;
                        auto chk = [&](Term* sl, Term* vl) -> bool {
                            Term *sa = nullptr, *si = nullptr;
                            return is_select_term(sl, sa, si) && sa == base && si == sk && vl == sv;
                        };
                        return chk(s0, s1) || chk(s1, s0);
                    };
                    return match_es1(a, b) || match_es1(b, a);
                };
                if (match_ext(lits[0], lits[1]) || match_ext(lits[1], lits[0])) return ok();
                out_error = ":extdiff 2-literal clause does not match extDiff or extStore1 axiom";
                return false;
            }
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_array_sort()) continue;
                if (check_local_weak_eq_reach(lits, a, b, nullptr, true)) return ok();
            }
            out_error = ":extdiff multi-literal clause failed weak-equivalence check";
            return false;
        case ResoluteRule::CONST:
            if (lits.size() == 1) {
                bool neg = false; Term* atom = strip_neg(lits[0], neg);
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    auto match_c = [](Term* sel, Term* val) -> bool {
                        Term *arr = nullptr, *idx = nullptr, *cv = nullptr;
                        return is_select_term(sel, arr, idx) && is_const_arr_term(arr, cv) && cv == val;
                    };
                    if (match_c(a, b) || match_c(b, a)) return ok();
                }
                out_error = ":const unit clause does not match (= (select (const v) i) v)";
                return false;
            }
            // Exact constArrayEq: `(not (= (const v1) (const v2))) \/ (= v1 v2)`.
            if (lits.size() == 2) {
                auto match_ceq = [](Term* neg_eq, Term* pos_eq) -> bool {
                    bool nn = false, np = false;
                    Term* an = strip_neg(neg_eq, nn);
                    Term* ap = strip_neg(pos_eq, np);
                    Term *a0 = nullptr, *a1 = nullptr, *p0 = nullptr, *p1 = nullptr;
                    if (!nn || np || !is_eq_pair(an, a0, a1) || !is_eq_pair(ap, p0, p1)) return false;
                    Term *v0 = nullptr, *v1 = nullptr;
                    if (!is_const_arr_term(a0, v0) || !is_const_arr_term(a1, v1)) return false;
                    return (p0 == v0 && p1 == v1) || (p0 == v1 && p1 == v0);
                };
                if (match_ceq(lits[0], lits[1]) || match_ceq(lits[1], lits[0])) return ok();
            }
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                auto match_c_reach = [&](Term* sel, Term* val) -> bool {
                    Term *arr = nullptr, *idx = nullptr;
                    if (!is_select_term(sel, arr, idx)) return false;
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                    std::vector<Term*> st(lits.begin(), lits.end());
                    while (!st.empty()) {
                        Term* t = unwrap_annot(st.back()); st.pop_back();
                        if (!t || !seen.insert(t).second) continue;
                        Term* cv = nullptr;
                        if (is_const_arr_term(t, cv) && cv == val &&
                            check_local_weak_eq_reach(lits, arr, t, idx, false)) {
                            return true;
                        }
                        if (t->is_application()) {
                            for (Term* p : t->as_app()->parameters()) st.push_back(p);
                        }
                    }
                    return false;
                };
                if (match_c_reach(a, b) || match_c_reach(b, a)) return ok();
            }
            out_error = ":const clause failed weak-i path check to const(v)";
            return false;
        case ResoluteRule::CONST_WEAKEQ: {
            std::vector<std::pair<Term*, Term*>> const_arrs; // (const_term, value)
            std::vector<std::pair<Term*, Term*>> pos_eqs;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            std::vector<Term*> st;
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (is_eq_pair(atom, a, b) && !neg) pos_eqs.emplace_back(a, b);
                st.push_back(l);
            }
            while (!st.empty()) {
                Term* t = unwrap_annot(st.back()); st.pop_back();
                if (!t || !seen.insert(t).second) continue;
                Term* cv = nullptr;
                if (is_const_arr_term(t, cv)) const_arrs.emplace_back(t, cv);
                if (t->is_application()) {
                    for (Term* p : t->as_app()->parameters()) st.push_back(p);
                }
            }
            if (!pos_eqs.empty() && const_arrs.size() >= 2) {
                for (size_t i = 0; i < const_arrs.size(); ++i) {
                    for (size_t j = i + 1; j < const_arrs.size(); ++j) {
                        if (!check_local_weak_eq_reach(lits, const_arrs[i].first, const_arrs[j].first, nullptr, true)) {
                            continue;
                        }
                        for (auto [pa, pb] : pos_eqs) {
                            if (check_local_weak_eq_reach(lits, pa, const_arrs[i].second, nullptr, false) &&
                                check_local_weak_eq_reach(lits, pb, const_arrs[j].second, nullptr, false)) return ok();
                            if (check_local_weak_eq_reach(lits, pb, const_arrs[i].second, nullptr, false) &&
                                check_local_weak_eq_reach(lits, pa, const_arrs[j].second, nullptr, false)) return ok();
                        }
                    }
                }
                out_error = ":const-weakeq const arrays are not connected by equality/store path matching conclusion";
                return false;
            }
            out_error = ":const-weakeq requires two const arrays connected by equality/store path";
            return false;
        }
        case ResoluteRule::READ_CONST_WEAKEQ: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                Term *sa = nullptr, *si = nullptr;
                bool la = is_select_term(a, sa, si);
                bool lb = is_select_term(b, sa, si);
                if (!la && !lb) continue;
                Term* sel_u = unwrap_annot(la ? a : b);
                Term* arr = sel_u->as_app()->param(0);
                Term* idx = sel_u->as_app()->param(1);
                Term* val = la ? b : a;
                // Find const(val) in clause terms
                std::vector<Term*> st(lits.begin(), lits.end());
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                while (!st.empty()) {
                    Term* t = unwrap_annot(st.back()); st.pop_back();
                    if (!t || !seen.insert(t).second) continue;
                    Term* cv = nullptr;
                    if (is_const_arr_term(t, cv) && cv == val) {
                        if (check_local_weak_eq_reach(lits, arr, t, idx, false)) return ok();
                    }
                    if (t->is_application()) {
                        for (Term* p : t->as_app()->parameters()) st.push_back(p);
                    }
                }
                out_error = ":read-const-weakeq failed weak-i path check to const(v)";
                return false;
            }
            out_error = ":read-const-weakeq missing positive select equality";
            return false;
        }
        case ResoluteRule::READ_OVER_WEAKEQ: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b)) continue;
                Term *sa1 = nullptr, *si1 = nullptr, *sa2 = nullptr, *si2 = nullptr;
                if (!is_select_term(a, sa1, si1) || !is_select_term(b, sa2, si2)) continue;
                if (check_local_weak_eq_reach(lits, sa1, sa2, si1, false) ||
                    check_local_weak_eq_reach(lits, sa1, sa2, si2, false)) {
                    return ok();
                }
                out_error = ":read-over-weakeq failed weak-i path check";
                return false;
            }
            out_error = ":read-over-weakeq missing positive select-select equality";
            return false;
        }
        case ResoluteRule::WEAKEQ_EXT: {
            for (Term* l : lits) {
                bool neg = false; Term* atom = strip_neg(l, neg);
                Term *a = nullptr, *b = nullptr;
                if (neg || !is_eq_pair(atom, a, b) || !a->sort()->real_sort()->is_array_sort()) continue;
                if (check_local_weak_eq_reach(lits, a, b, nullptr, true)) return ok();
                out_error = ":weakeq-ext failed weak-equivalence path check";
                return false;
            }
            out_error = ":weakeq-ext missing positive array equality";
            return false;
        }
        case ResoluteRule::DT_PROJECT:
        case ResoluteRule::DT_CONS:
        case ResoluteRule::DT_TEST_PLUS:
        case ResoluteRule::DT_TEST_MINUS:
        case ResoluteRule::DT_EXHAUST:
        case ResoluteRule::DT_ACYCLIC:
        case ResoluteRule::DT_MATCH:
            if (!verify_dt_axiom(th, rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::BVCONST:
        case ResoluteRule::BVLITERAL:
        case ResoluteRule::INT2UBV2INT:
        case ResoluteRule::INT2SBV2INT:
        case ResoluteRule::UBV2INT2BV:
        case ResoluteRule::POW2CONST:
        case ResoluteRule::POW2ADD:
        case ResoluteRule::LOG2LOW:
        case ResoluteRule::LOG2HIGH:
        case ResoluteRule::BWANDFLAT:
        case ResoluteRule::BWANDSHIFT:
        case ResoluteRule::BWANDSPLIT:
        case ResoluteRule::BWANDBOUND:
        case ResoluteRule::BWANDNONNEG:
            if (!verify_bv_axiom(rule, lits, out_error)) return false;
            return ok();
        case ResoluteRule::ASSUME:
        case ResoluteRule::RES:
        case ResoluteRule::AXIOM:
        case ResoluteRule::ORACLE:
            out_error = "Invalid structural rule inside axiom";
            return false;
    }
    return ok();
}

ResoluteRule classify_tautology(const std::string& r) {
    if (r == "true+" || r == "true") return ResoluteRule::TRUE_PLUS;
    if (r == "false-" || r == "false") return ResoluteRule::FALSE_MINUS;
    if (r == "not+" || r == "excludedMiddle") return ResoluteRule::NOT_PLUS;
    if (r == "not-") return ResoluteRule::NOT_MINUS;
    if (r == "or+") return ResoluteRule::OR_PLUS;
    if (r == "or-") return ResoluteRule::OR_MINUS;
    if (r == "and+") return ResoluteRule::AND_PLUS;
    if (r == "and-") return ResoluteRule::AND_MINUS;
    if (r == "imp+" || r == "=>+") return ResoluteRule::IMP_PLUS;
    if (r == "imp-" || r == "=>-") return ResoluteRule::IMP_MINUS;
    if (r == "iff+1" || r == "=+1") return ResoluteRule::IFF_PLUS1;
    if (r == "iff+2" || r == "=+2") return ResoluteRule::IFF_PLUS2;
    if (r == "iff-1" || r == "=-1") return ResoluteRule::IFF_MINUS1;
    if (r == "iff-2" || r == "=-2") return ResoluteRule::IFF_MINUS2;
    if (r == "xor+") return ResoluteRule::XOR_PLUS;
    if (r == "xor-") return ResoluteRule::XOR_MINUS;
    if (r == "ite1") return ResoluteRule::ITE1;
    if (r == "ite2") return ResoluteRule::ITE2;
    if (r == "eq+" || r == "=+") return ResoluteRule::EQ_PLUS;
    if (r == "eq-" || r == "=-") return ResoluteRule::EQ_MINUS;
    if (r == "distinct+") return ResoluteRule::DISTINCT_PLUS;
    if (r == "distinct-") return ResoluteRule::DISTINCT_MINUS;
    if (r == "refl") return ResoluteRule::REFL;
    if (r == "symm") return ResoluteRule::SYMM;
    if (r == "trans") return ResoluteRule::TRANS;
    if (r == "cong") return ResoluteRule::CONG;
    if (r == "forall+") return ResoluteRule::FORALL_PLUS;
    if (r == "forall-") return ResoluteRule::FORALL_MINUS;
    if (r == "exists+") return ResoluteRule::EXISTS_PLUS;
    if (r == "exists-") return ResoluteRule::EXISTS_MINUS;
    if (r == "expand") return ResoluteRule::EXPAND;
    if (r == "del!") return ResoluteRule::DEL_ANNOT;
    if (r == "divisibleLCM") return ResoluteRule::DIVISIBLE_LCM;
    if (r == "bvRange") return ResoluteRule::INT2UBV2INT;
    return ResoluteRule::OR_PLUS;
}

ResoluteRule classify_la(const std::string& r, const LAAnnotation* la) {
    if (r == "trichotomy" || r == "Trichotomy") return ResoluteRule::TRICHOTOMY;
    if (r == "total") return ResoluteRule::TOTAL;
    if (r == "total-int") return ResoluteRule::TOTAL_INT;
    if (r == "mulpos") return ResoluteRule::MULPOS;
    if (r == "to_int-high") return ResoluteRule::TO_INT_HIGH;
    if (r == "to_int-low") return ResoluteRule::TO_INT_LOW;
    if (r == "/def") return ResoluteRule::DIVIDE_DEF;
    if (r == "poly+") return ResoluteRule::POLY_PLUS;
    if (r == "poly*") return ResoluteRule::POLY_MUL;
    if (r == "to_real-def") return ResoluteRule::TO_REAL_DEF;
    if (r == "div-low") return ResoluteRule::DIV_LOW;
    if (r == "div-high") return ResoluteRule::DIV_HIGH;
    if (r == "mod-def") return ResoluteRule::MOD_DEF;
    if (r == "Nonlinear") return ResoluteRule::ORACLE;
    if (la && !la->entries().empty()) return ResoluteRule::FARKAS;
    return ResoluteRule::FARKAS;
}

ResoluteRule classify_cc(Theory& th, const CCAnnotation* cc, const std::vector<Literal>& lits) {
    const std::string& r = cc->rule();
    if (cc->kind() == CCAnnotation::Kind::Array) {
        if (r == "selectOverStore") {
            for (Literal l : lits) {
                if (l.is_negated()) continue;
                Term *a = nullptr, *b = nullptr;
                if (!is_eq_pair(l.get_smt_formula(th), a, b)) continue;
                auto is_ss1 = [&](Term* sel, Term* val) {
                    Term *arr = nullptr, *idx = nullptr, *sb = nullptr, *si = nullptr, *sv = nullptr;
                    return is_select_term(sel, arr, idx) && is_store_term(arr, sb, si, sv) && sv == val;
                };
                if (lits.size() == 1 && (is_ss1(a, b) || is_ss1(b, a))) return ResoluteRule::SELECTSTORE1;
                bool has_neg_eq = false;
                for (Literal l2 : lits) {
                    if (l2.is_negated()) {
                        Term *x = nullptr, *y = nullptr;
                        if (is_eq_pair(l2.get_smt_formula(th), x, y)) { has_neg_eq = true; break; }
                    }
                }
                if (has_neg_eq && (is_ss1(a, b) || is_ss1(b, a))) return ResoluteRule::SELECTSTORE1;
                bool as = a->is_application() && a->as_app()->function()->name() == smtlib::SELECT;
                bool bs = b->is_application() && b->as_app()->function()->name() == smtlib::SELECT;
                if (as && bs) return ResoluteRule::SELECTSTORE2;
                if (as || bs) return ResoluteRule::SELECTSTORE1;
            }
            return ResoluteRule::SELECTSTORE1;
        }
        if (r == "constArray" || r == "constArrayEq") return ResoluteRule::CONST;
        if (r == "constStoreEq") return ResoluteRule::CONST_WEAKEQ;
        if (r == "readOverWeakEQ") return ResoluteRule::READ_OVER_WEAKEQ;
        if (r == "readConstWeakEQ") return ResoluteRule::READ_CONST_WEAKEQ;
        if (r == "weakeqExt") return ResoluteRule::WEAKEQ_EXT;
        if (r == "extDiff" || r == "extStore1") return ResoluteRule::EXTDIFF;
        return ResoluteRule::ORACLE;
    }
    if (cc->kind() == CCAnnotation::Kind::DataType) {
        if (r == "dtProject" || r == "dt-project") return ResoluteRule::DT_PROJECT;
        if (r == "dtInject" || r == "dt-cons" || r == "dtDistinct") return ResoluteRule::DT_CONS;
        if (r == "dtTester" || r == "dt-test+") {
            for (Literal l : lits) {
                Term* f = l.get_smt_formula(th);
                bool neg = false; Term* atom = strip_neg(f, neg);
                if (neg && atom && atom->is_application() && atom->as_app()->function()->is_tester()) {
                    return ResoluteRule::DT_TEST_MINUS;
                }
                Term *a = nullptr, *b = nullptr;
                if (!neg && is_eq_pair(atom, a, b)) {
                    auto is_t = [](Term* t) { return t && t->is_application() && t->as_app()->function()->is_tester(); };
                    if ((a == th.false_term() && is_t(b)) || (b == th.false_term() && is_t(a))) {
                        return ResoluteRule::DT_TEST_MINUS;
                    }
                }
            }
            return ResoluteRule::DT_TEST_PLUS;
        }
        if (r == "dt-test-") return ResoluteRule::DT_TEST_MINUS;
        if (r == "dtExhaust" || r == "dt-exhaust") return ResoluteRule::DT_EXHAUST;
        if (r == "dtAcyclic" || r == "dt-acyclic") return ResoluteRule::DT_ACYCLIC;
        if (r == "dtMatch" || r == "dt-match") return ResoluteRule::DT_MATCH;
        return ResoluteRule::DT_CONS;
    }
    if (r == "refl") return ResoluteRule::REFL;
    if (r == "symm") return ResoluteRule::SYMM;
    if (r == "trans") return ResoluteRule::TRANS;
    return ResoluteRule::CONG;
}

std::string build_farkas_coeff_string(Theory& th, const std::vector<Literal>& lits, const LAAnnotation* la) {
    if (!la || la->entries().empty() || lits.empty()) return {};
    std::unordered_map<Literal, Rational, LiteralHash> cmap;
    for (const auto& e : la->entries()) {
        Rational c = e.coeff;
        // Align LAEquality multiplier sign/scale with normalized SMT `(lhs - rhs)` orientation!
        if (e.lit.get_atom() && e.lit.get_atom()->kind() == AtomKind::LAEquality) {
            auto* eq = static_cast<LAEquality*>(e.lit.get_atom());
            if (!eq->smt_scale().is_zero()) {
                c = c.div(eq->smt_scale());
            } else {
                Term *lhs = nullptr, *rhs = nullptr;
                if (is_eq_pair(eq->smt_term(), lhs, rhs)) {
                    SMTAffineTerm smt_diff = SMTAffineTerm::from_term(lhs);
                    smt_diff.add(Rational::mone(), SMTAffineTerm::from_term(rhs));
                    if (eq->var() && !eq->var()->is_slack && eq->var()->term) {
                        auto it = smt_diff.summands().find_ptr(eq->var()->term);
                        if (!it || it->is_zero()) return {};
                        c = c.div(*it);
                    } else {
                        return {};
                    }
                    if (rhs->id() < lhs->id()) c = c.negate();
                }
            }
        }
        auto [it, ins] = cmap.emplace(e.lit.negate(), c);
        if (!ins) it->second = it->second.add(c);
    }
    std::string out;
    for (size_t i = 0; i < lits.size(); ++i) {
        auto it = cmap.find(lits[i]);
        if (it == cmap.end()) return {}; // incomplete mapping: omit explicit vector
        if (i > 0) out.push_back(',');
        out += it->second.to_string();
    }
    return out;
}

} // namespace

std::string_view resolute_rule_name(ResoluteRule rule) noexcept {
    for (const auto& m : kRuleTable) {
        if (m.rule == rule) return m.name;
    }
    return ":oracle";
}

bool parse_resolute_rule(std::string_view name, ResoluteRule& out_rule) noexcept {
    for (const auto& m : kRuleTable) {
        if (m.name == name) {
            out_rule = m.rule;
            return true;
        }
    }
    return false;
}

bool is_known_resolute_rule(std::string_view name) noexcept {
    ResoluteRule dummy;
    return parse_resolute_rule(name, dummy);
}

const std::vector<std::string_view>& all_resolute_rule_names() {
    static const std::vector<std::string_view> names = []() {
        std::vector<std::string_view> v;
        v.reserve(sizeof(kRuleTable) / sizeof(kRuleTable[0]));
        for (const auto& m : kRuleTable) v.push_back(m.name);
        return v;
    }();
    return names;
}

Term* build_resolute_leaf_term(Theory& th,
                               int leaf_kind,
                               const IAnnotation* annot,
                               const std::vector<Literal>& lits,
                               const std::vector<Literal>& orig_lits,
                               FunctionSymbol* assume_fn,
                               FunctionSymbol* axiom_fn,
                               FunctionSymbol* oracle_fn) {
    const auto& use_lits = orig_lits.empty() ? lits : orig_lits;
    Term* ct = clause_lits_to_term(th, use_lits);

    if (leaf_kind == LeafNode::ASSERTED || leaf_kind == LeafNode::ASSUMPTION) {
        return th.term(assume_fn, ct);
    }

    ResoluteRule rule = ResoluteRule::ORACLE;
    std::string param;

    if (leaf_kind == LeafNode::TAUTOLOGY) {
        std::string rn = annot ? annot->to_string() : "or+";
        if (rn == "EQ") {
            if (check_tautology_clause(th, extract_clause_lits(th, ct))) rule = ResoluteRule::NOT_PLUS;
            else rule = ResoluteRule::CONG;
        } else if (rn == "linarShare") {
            rule = ResoluteRule::ORACLE;
        } else {
            rule = classify_tautology(rn);
            if (rule == ResoluteRule::NOT_PLUS && rn != "not+" && rn != "excludedMiddle" &&
                !check_tautology_clause(th, extract_clause_lits(th, ct))) {
                rule = ResoluteRule::OR_PLUS;
            }
        }
    } else if (annot && annot->is_la()) {
        const auto* la = static_cast<const LAAnnotation*>(annot);
        rule = classify_la(la->rule(), la);
        if (rule == ResoluteRule::FARKAS) {
            param = build_farkas_coeff_string(th, use_lits, la);
        }
    } else if (annot && annot->is_cc()) {
        const auto* cc = static_cast<const CCAnnotation*>(annot);
        rule = classify_cc(th, cc, use_lits);
    } else if (annot) {
        std::string rn = annot->to_string();
        if (rn == "EQ") {
            if (check_tautology_clause(th, extract_clause_lits(th, ct))) rule = ResoluteRule::NOT_PLUS;
            else rule = ResoluteRule::CONG;
        } else if (rn == "true") {
            rule = ResoluteRule::TRUE_PLUS;
        } else if (rn == "excludedMiddle") {
            rule = ResoluteRule::NOT_PLUS;
        } else if (rn == "divisibleLCM") {
            rule = ResoluteRule::DIVISIBLE_LCM;
        } else if (!parse_resolute_rule(rn, rule) && !parse_resolute_rule(":" + rn, rule)) {
            rule = ResoluteRule::ORACLE;
        }
    }

    if (rule == ResoluteRule::ORACLE) {
        std::vector<Annotation> anns;
        Annotation a;
        a.key = th.intern_string(":oracle");
        if (annot) a.value = th.intern_string(annot->to_string());
        else a.value = std::monostate{};
        anns.push_back(a);
        return th.term(oracle_fn, th.annotated_term(anns, ct));
    }

    std::vector<Annotation> anns;
    Annotation a;
    a.key = th.intern_string(resolute_rule_name(rule));
    if (!param.empty()) a.value = th.intern_string(param);
    else a.value = std::monostate{};
    anns.push_back(a);
    return th.term(axiom_fn, th.annotated_term(anns, ct));
}

bool ResoluteChecker::check_conclusion(Theory& th,
                                       Term* proof_term,
                                       std::vector<Term*>& out_conclusion,
                                       std::string& out_error,
                                       ResoluteStats* out_stats,
                                       bool allow_oracle,
                                       const std::vector<std::pair<Term*, Term*>>* aux_defs,
                                       const std::vector<Term*>* asserted_terms) {
    out_conclusion.clear();
    if (!proof_term) {
        out_error = "Null Resolute proof term";
        return false;
    }
    if (out_stats) *out_stats = ResoluteStats{};

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> allowed_assumes;
    if (asserted_terms) {
        for (Term* t : *asserted_terms) {
            if (!t) continue;
            allowed_assumes.insert(unwrap_annot(t));
            allowed_assumes.insert(norm_lit_term(th, t));
        }
    }

    auto is_reserved_meta_name = [](std::string_view name) {
        return name == "true" || name == "false" || name == "not" || name == "and" ||
               name == "or" || name == "xor" || name == "=>" || name == "=" ||
               name == "distinct" || name == "ite" || name == "+" || name == "-" ||
               name == "*" || name == "/" || name == "div" || name == "mod" ||
               name == "<" || name == "<=" || name == ">" || name == ">=" ||
               name == "select" || name == "store" || name == "to_real" || name == "to_int";
    };

    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> memo;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> leaf_raw;
    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> has_assume;
    std::unordered_set<std::string> meta_fun_defs;
    auto unwrap_meta = [&](Term* t, bool record_defs) -> Term* {
        // Unwrap annotations (including :define-fun / :refine-fun / :declare-fun)
        // and reject duplicate named defs or shadowing of built-in symbols on first visit
        // (matching MinimalProofChecker.java DefineFunWalker / addRefineFun).
        while (t && t->is_annotated()) {
            if (record_defs) {
                for (const auto& an : t->as_annot()->annotations()) {
                    if ((an.key == ":define-fun" || an.key == ":refine-fun") &&
                        std::holds_alternative<std::string_view>(an.value)) {
                        std::string fn_name(std::get<std::string_view>(an.value));
                        if (!fn_name.empty()) {
                            if (is_reserved_meta_name(fn_name)) {
                                out_error = std::string(an.key) + " attempts to shadow built-in symbol: " + fn_name;
                                return nullptr;
                            }
                            if (!meta_fun_defs.insert(fn_name).second) {
                                out_error = "Duplicate " + std::string(an.key) + " definition: " + fn_name;
                                return nullptr;
                            }
                        }
                    }
                }
            }
            t = t->as_annot()->subterm();
        }
        return t;
    };
    struct Frame { Term* node; bool post; };
    std::vector<Frame> st{{proof_term, false}};

    while (!st.empty()) {
        auto [node, post] = st.back();
        st.pop_back();
        if (!node || memo.count(node)) continue;
        Term* raw = unwrap_meta(node, !post);
        if (!raw) return false;
        if (!raw->is_application()) {
            out_error = "Malformed Resolute proof node (expected application)";
            return false;
        }
        auto* app = raw->as_app();
        std::string_view fn = app->function()->name();

        if (fn == "assume") {
            if (app->num_params() != 1) {
                out_error = "`assume` expects exactly 1 argument";
                return false;
            }
            if (asserted_terms) {
                Term* a_raw = unwrap_annot(app->param(0));
                Term* a_norm = norm_lit_term(th, app->param(0));
                if (!allowed_assumes.count(a_raw) && !allowed_assumes.count(a_norm)) {
                    out_error = "Resolute `assume` does not match any asserted formula";
                    return false;
                }
            }
            if (out_stats) { ++out_stats->total_nodes; ++out_stats->assume_steps; }
            has_assume[node] = true;
            leaf_raw[node] = norm_lit_term(th, app->param(0));
            memo[node] = extract_clause_lits(th, app->param(0));
            continue;
        }

        if (fn == "axiom" || fn == "oracle") {
            if (app->num_params() != 1) {
                out_error = "`" + std::string(fn) + "` expects exactly 1 argument";
                return false;
            }
            if (out_stats) ++out_stats->total_nodes;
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
                    out_error = "Unknown Resolute rule annotation: " + std::string(an.key);
                    return false;
                }
            } else if (fn == "axiom") {
                out_error = "`axiom` node missing Resolute rule annotation";
                return false;
            }
            leaf_raw[node] = norm_lit_term(th, arg);
            std::vector<Term*> lits = extract_clause_lits(th, arg);
            bool need_raw_lits = (rule == ResoluteRule::FORALL_PLUS || rule == ResoluteRule::FORALL_MINUS ||
                                  rule == ResoluteRule::EXISTS_PLUS || rule == ResoluteRule::EXISTS_MINUS);
            if (need_raw_lits) {
                std::vector<Term*> raw_lits = extract_raw_clause_lits(arg);
                if (!verify_axiom(th, rule, param, raw_lits, out_error, out_stats, allow_oracle, aux_defs)) {
                    return false;
                }
            } else if (!verify_axiom(th, rule, param, lits, out_error, out_stats, allow_oracle, aux_defs)) {
                return false;
            }
            has_assume[node] = false;
            memo[node] = std::move(lits);
            continue;
        }

        if (fn == "res") {
            if (app->num_params() != 3) {
                out_error = "`res` expects 3 arguments (pivot, p1, p2)";
                return false;
            }
            Term* p1 = app->param(1);
            Term* p2 = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!memo.count(p1)) st.push_back({p1, false});
                if (!memo.count(p2)) st.push_back({p2, false});
                continue;
            }
            if (out_stats) { ++out_stats->total_nodes; ++out_stats->res_steps; }
            Term* piv = norm_lit_term(th, app->param(0));
            Term* npiv = negate_norm_lit(th, app->param(0));
            const auto& c1 = memo[p1];
            const auto& c2 = memo[p2];
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s1(c1.begin(), c1.end());
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> s2(c2.begin(), c2.end());
            auto rl1_it = leaf_raw.find(p1);
            auto rl2_it = leaf_raw.find(p2);
            Term* rl1 = (rl1_it != leaf_raw.end()) ? rl1_it->second : nullptr;
            Term* rl2 = (rl2_it != leaf_raw.end()) ? rl2_it->second : nullptr;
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
            if (!dir1 && !dir2) {
                out_error = "Resolute `res` step pivot not complementary across premises";
                return false;
            }
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> out;
            Term* drop1 = dir1 ? piv : npiv;
            Term* drop2 = dir1 ? npiv : piv;
            if (!use_u1) {
                for (Term* l : c1) if (l != drop1) out.insert(l);
            }
            if (!use_u2) {
                for (Term* l : c2) if (l != drop2) out.insert(l);
            }
            has_assume[node] = has_assume[p1] || has_assume[p2];
            memo[node].assign(out.begin(), out.end());
            continue;
        }

        if (fn == "quant") {
            if (app->num_params() != 3) {
                out_error = "`quant` expects 3 arguments (orig_q, simp_q, body_eq_pf)";
                return false;
            }
            Term* orig_t = unwrap_annot(app->param(0));
            Term* simp_t = unwrap_annot(app->param(1));
            Term* sub_pf = app->param(2);
            if (!post) {
                st.push_back({node, true});
                if (!memo.count(sub_pf)) st.push_back({sub_pf, false});
                continue;
            }
            if (out_stats) ++out_stats->total_nodes;
            if (!orig_t || !simp_t || !orig_t->is_quantified() || !simp_t->is_quantified()) {
                out_error = "`quant` expects quantified formulas as first two arguments";
                return false;
            }
            if (has_assume[sub_pf]) {
                out_error = "`quant` body equivalence proof must not depend on `assume` steps";
                return false;
            }
            auto* oq = orig_t->as_quant();
            auto* sq = simp_t->as_quant();
            if (oq->quantifier() != sq->quantifier() ||
                oq->variables().size() != sq->variables().size()) {
                out_error = "`quant` binder mismatch";
                return false;
            }
            for (size_t i = 0; i < oq->variables().size(); ++i) {
                if (oq->variables()[i]->sort()->real_sort() != sq->variables()[i]->sort()->real_sort()) {
                    out_error = "`quant` variable sort mismatch";
                    return false;
                }
            }
            const auto& sc = memo[sub_pf];
            Term *lhs = nullptr, *rhs = nullptr;
            if (sc.size() != 1 || !is_eq_pair(sc[0], lhs, rhs)) {
                out_error = "`quant` premise must prove a unit equality";
                return false;
            }
            Term* o_body = oq->subformula();
            Term* s_body = sq->subformula();
            auto match_bodies = [&](Term* l, Term* r) -> bool {
                if (r != s_body) return false;
                if (l == o_body) {
                    for (size_t i = 0; i < oq->variables().size(); ++i) {
                        if (oq->variables()[i] != sq->variables()[i]) return false;
                    }
                    return true;
                }
                std::unordered_map<TermVariable*, Term*> rename;
                for (size_t i = 0; i < oq->variables().size(); ++i) {
                    if (oq->variables()[i] != sq->variables()[i]) rename[oq->variables()[i]] = sq->variables()[i];
                }
                return !rename.empty() && substitute_term(th, o_body, rename) == l;
            };
            if (!match_bodies(lhs, rhs) && !match_bodies(rhs, lhs)) {
                out_error = "`quant` premise equality does not match quantifier bodies";
                return false;
            }
            has_assume[node] = false;
            Term* eq_q = norm_lit_term(th, th.term(th.get_equals_fun(th.bool_sort()), oq, sq));
            leaf_raw[node] = eq_q;
            memo[node] = {eq_q};
            continue;
        }

        if (fn == "choose") {
            if (app->num_params() < 1) {
                out_error = "`choose` expects at least 1 argument";
                return false;
            }
            if (out_stats) ++out_stats->total_nodes;
            has_assume[node] = false;
            leaf_raw[node] = norm_lit_term(th, app->param(0));
            memo[node] = extract_clause_lits(th, app->param(0));
            continue;
        }

        out_error = "Unknown Resolute proof operator: " + std::string(fn);
        return false;
    }

    auto it = memo.find(proof_term);
    if (it == memo.end()) {
        out_error = "Resolute proof root was not evaluated";
        return false;
    }
    out_conclusion = it->second;
    return true;
}

bool ResoluteChecker::check(Theory& th,
                            Term* proof_term,
                            std::string& out_error,
                            ResoluteStats* out_stats,
                            bool allow_oracle,
                            const std::vector<std::pair<Term*, Term*>>* aux_defs,
                            const std::vector<Term*>* asserted_terms) {
    std::vector<Term*> conclusion;
    if (!check_conclusion(th, proof_term, conclusion, out_error, out_stats, allow_oracle, aux_defs, asserted_terms)) {
        return false;
    }
    if (!conclusion.empty()) {
        out_error = "Resolute proof root does not derive the empty clause (false)";
        return false;
    }
    return true;
}

} // namespace helix
