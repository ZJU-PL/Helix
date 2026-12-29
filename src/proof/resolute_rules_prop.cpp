#include "proof/resolute_rules_internal.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace helix::resolute_detail {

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
                    // `(not F)` under `:exists-`.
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

} // namespace helix::resolute_detail
