#include "interpolate/datatype_interpolator.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

namespace {

Term* unwrap_annot(Term* t) {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

bool is_eq_app(Term* t, Term*& lhs, Term*& rhs) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
        t->as_app()->num_params() == 2) {
        lhs = t->as_app()->param(0);
        rhs = t->as_app()->param(1);
        return true;
    }
    return false;
}

bool is_tester_app(Term* t, FunctionSymbol*& tester_fn, std::string_view& ctor_name, Term*& arg) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->is_tester() &&
        t->as_app()->num_params() == 1) {
        tester_fn = t->as_app()->function();
        auto idxs = tester_fn->indices();
        ctor_name = idxs.empty() ? std::string_view{} : idxs[0];
        arg = unwrap_annot(t->as_app()->param(0));
        return !ctor_name.empty() && arg != nullptr;
    }
    return false;
}

bool is_ctor_app(Term* t, FunctionSymbol*& ctor_fn) {
    t = unwrap_annot(t);
    if (t && t->is_application() && t->as_app()->function()->is_constructor()) {
        ctor_fn = t->as_app()->function();
        return true;
    }
    return false;
}

bool unwrap_lit_eq(Theory& th, Literal l, Term*& lhs, Term*& rhs) {
    Term* f = l.get_smt_formula(th);
    Term* pos = (l.is_negated() && f->is_application() &&
                 f->as_app()->function()->name() == smtlib::NOT &&
                 f->as_app()->num_params() == 1)
        ? f->as_app()->param(0)
        : f;
    return is_eq_app(pos, lhs, rhs);
}

Term* mk_tester(Theory& th, std::string_view ctor_name, Term* arg) {
    Sort* ds = arg->sort()->real_sort();
    std::string_view idx[1] = {ctor_name};
    Sort* p1[1] = {ds};
    FunctionSymbol* tf = th.get_function_with_result(smtlib::IS, idx, th.bool_sort(), p1);
    return th.term(tf, arg);
}

FunctionSymbol* find_selector_for_ctor_arg(Term* ctor_term, size_t arg_idx) {
    ctor_term = unwrap_annot(ctor_term);
    if (!ctor_term || !ctor_term->is_application()) return nullptr;
    Sort* ds = ctor_term->sort()->real_sort();
    if (!ds->is_datatype_sort()) return nullptr;
    FunctionSymbol* cf = ctor_term->as_app()->function();
    for (const auto& c : ds->symbol()->dt_constructors()) {
        if (c.ctor_sym == cf && arg_idx < c.sel_syms.size()) {
            return c.sel_syms[arg_idx];
        }
    }
    return nullptr;
}

} // namespace

Term* DatatypeInterpolator::interpolate_lemma(Theory& th,
                                              const Clause* cls,
                                              const CCAnnotation* ann,
                                              const TermColorFn& term_color,
                                              const LitColorFn& lit_color,
                                              bool& out_mixed) {
    if (!cls || !ann) return nullptr;

    auto is_ab = [&](const Term* t) -> bool {
        return t && term_color(t) == Color::AB;
    };

    bool has_a = false, has_b = false;
    for (Literal l : cls->literals()) {
        Color c = lit_color(l);
        if (c == Color::A) has_a = true;
        else if (c == Color::B) has_b = true;
    }
    if (!has_a) return th.true_term();
    if (!has_b) return th.false_term();

    const std::string& rule = ann->rule();

    // ------------------------------------------------------------------------
    // 1. dtExhaust: ((_ is c1) u) \/ ... \/ ((_ is ck) u)
    // ------------------------------------------------------------------------
    if (rule == "dtExhaust" || rule == "dt-exhaust") {
        std::vector<Term*> b_lits;
        bool ok = true;
        for (Literal l : cls->literals()) {
            Color c = lit_color(l);
            if (c == Color::B) {
                Term* pos = l.is_negated() ? l.negate().get_smt_formula(th) : l.get_smt_formula(th);
                Term* lt = l.is_negated() ? th.mk_not(pos) : pos;
                if (is_ab(lt)) b_lits.push_back(lt);
                else ok = false;
            }
        }
        if (ok && !b_lits.empty()) {
            return b_lits.size() == 1 ? b_lits[0] : th.mk_or(b_lits);
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 2. dtUnique: is_c1(u1) != true \/ is_c2(u2) != true \/ u1 != u2
    // ------------------------------------------------------------------------
    if (rule == "dtUnique" || rule == "dt-unique") {
        std::vector<std::pair<Literal, Term*>> testers; // (lit, tested_arg)
        std::vector<std::pair<Literal, std::pair<Term*, Term*>>> eqs;
        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            FunctionSymbol* tf = nullptr;
            std::string_view cn;
            Term* arg = nullptr;
            if (lhs == th.true_term() && is_tester_app(rhs, tf, cn, arg)) {
                testers.push_back({l, arg});
            } else if (rhs == th.true_term() && is_tester_app(lhs, tf, cn, arg)) {
                testers.push_back({l, arg});
            } else {
                eqs.push_back({l, {lhs, rhs}});
            }
        }
        if (testers.size() == 2) {
            Color c1 = lit_color(testers[0].first);
            Color c2 = lit_color(testers[1].first);
            bool eq_present = !eqs.empty();
            Color ceq = eq_present ? lit_color(eqs[0].first) : Color::AB;
            if ((c1 == Color::A || c1 == Color::AB) && (c2 == Color::A || c2 == Color::AB)) {
                if (eq_present && ceq == Color::B) {
                    Term* ep = th.mk_eq(eqs[0].second.first, eqs[0].second.second);
                    if (is_ab(ep)) return th.mk_not(ep);
                }
            } else if ((c1 == Color::B || c1 == Color::AB) && (c2 == Color::B || c2 == Color::AB)) {
                if (eq_present && ceq == Color::A) {
                    Term* ep = th.mk_eq(eqs[0].second.first, eqs[0].second.second);
                    if (is_ab(ep)) return ep;
                }
            } else {
                bool first_is_a = (c1 == Color::A);
                Term* a_t = (first_is_a ? testers[0] : testers[1]).first.negate().get_smt_formula(th);
                Term *lhs = nullptr, *rhs = nullptr;
                is_eq_app(a_t, lhs, rhs);
                Term* tester_pos = (lhs == th.true_term()) ? rhs : lhs;
                if (!eq_present || ceq == Color::B || ceq == Color::AB) {
                    if (tester_pos && is_ab(tester_pos)) return tester_pos;
                } else if (ceq == Color::A) {
                    FunctionSymbol* tf = nullptr;
                    std::string_view cn;
                    Term* dummy = nullptr;
                    Term* shared_sym = first_is_a ? testers[1].second : testers[0].second;
                    if (is_tester_app(tester_pos, tf, cn, dummy) && is_ab(shared_sym)) {
                        Term* res = mk_tester(th, cn, shared_sym);
                        if (is_ab(res)) return res;
                    }
                }
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 3. dtInject: (c(a1..an) != c(b1..bn)) \/ (ai = bi)
    // ------------------------------------------------------------------------
    if (rule == "dtInject" || rule == "dt-cons") {
        Literal neg_ceq, pos_aeq;
        Term *clhs = nullptr, *crhs = nullptr, *alhs = nullptr, *arhs = nullptr;
        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            FunctionSymbol *f1 = nullptr, *f2 = nullptr;
            if (l.is_negated() && is_ctor_app(lhs, f1) && is_ctor_app(rhs, f2) && f1 == f2) {
                neg_ceq = l; clhs = lhs; crhs = rhs;
            } else if (!l.is_negated()) {
                pos_aeq = l; alhs = lhs; arhs = rhs;
            }
        }
        if (!neg_ceq.is_null() && !pos_aeq.is_null()) {
            Color cc = lit_color(neg_ceq);
            Color dc = lit_color(pos_aeq);
            Term* apos = th.mk_eq(alhs, arhs);
            if (cc == Color::A && dc == Color::B && is_ab(apos)) return apos;
            if (cc == Color::B && dc == Color::A && is_ab(apos)) return th.mk_not(apos);
            // Mixed constructor equality: project via selector if one side is AB-shared!
            if (is_ab(clhs) || is_ab(crhs)) {
                auto* a1 = clhs->as_app();
                auto* a2 = crhs->as_app();
                for (size_t i = 0; i < a1->num_params() && i < a2->num_params(); ++i) {
                    Term* lhs_arg = nullptr;
                    Term* rhs_arg = nullptr;
                    if (a1->param(i) == alhs && a2->param(i) == arhs) {
                        lhs_arg = alhs; rhs_arg = arhs;
                    } else if (a1->param(i) == arhs && a2->param(i) == alhs) {
                        lhs_arg = arhs; rhs_arg = alhs;
                    } else {
                        continue;
                    }
                    FunctionSymbol* sel = find_selector_for_ctor_arg(clhs, i);
                    if (!sel) continue;
                    // `lhs_arg` belongs to `clhs`, `rhs_arg` belongs to `crhs`.
                    if (dc == Color::A && is_ab(crhs) && is_ab(lhs_arg)) {
                        Term* res = th.mk_not(th.mk_eq(lhs_arg, th.term(sel, crhs)));
                        if (is_ab(res)) return res;
                    }
                    if (dc == Color::B && is_ab(clhs) && is_ab(rhs_arg)) {
                        Term* res = th.mk_eq(rhs_arg, th.term(sel, clhs));
                        if (is_ab(res)) return res;
                    }
                }
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 4. dtDisjoint: (not (= c1 ...)) \/ ... \/ (not (= c2 ...))
    //    Path interpolation along the negated equality chain linking distinct
    //    constructors c1 and c2: each maximal A-segment emits either
    //    ((_ is ctor(c1)) u), ((_ is ctor(c2)) u), or (= u v).
    // ------------------------------------------------------------------------
    if (rule == "dtDisjoint" || rule == "dt-disjoint") {
        if (ann->terms().size() >= 2) {
            Term* c1 = unwrap_annot(ann->terms()[0]);
            Term* c2 = unwrap_annot(ann->terms()[1]);
            FunctionSymbol *f1 = nullptr, *f2 = nullptr;
            if (is_ctor_app(c1, f1) && is_ctor_app(c2, f2) && f1 != f2) {
                struct Edge { Term* to; Color color; };
                std::map<uint32_t, std::vector<Edge>> adj;
                std::map<uint32_t, Term*> term_of;
                term_of[c1->id()] = c1;
                term_of[c2->id()] = c2;
                for (Literal l : cls->literals()) {
                    if (!l.is_negated()) continue;
                    Term *lhs = nullptr, *rhs = nullptr;
                    if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
                    lhs = unwrap_annot(lhs);
                    rhs = unwrap_annot(rhs);
                    Color c = lit_color(l);
                    term_of[lhs->id()] = lhs;
                    term_of[rhs->id()] = rhs;
                    adj[lhs->id()].push_back({rhs, c});
                    adj[rhs->id()].push_back({lhs, c});
                }
                // BFS shortest path from c1 to c2
                std::unordered_map<uint32_t, uint32_t> parent;
                std::unordered_map<uint32_t, Color> pcolor;
                std::vector<uint32_t> q{c1->id()};
                parent[c1->id()] = c1->id();
                bool found = (c1->id() == c2->id());
                for (size_t qi = 0; qi < q.size() && !found; ++qi) {
                    uint32_t u = q[qi];
                    auto it = adj.find(u);
                    if (it == adj.end()) continue;
                    for (const Edge& e : it->second) {
                        uint32_t v = e.to->id();
                        if (parent.count(v)) continue;
                        parent[v] = u;
                        pcolor[v] = e.color;
                        if (v == c2->id()) { found = true; break; }
                        q.push_back(v);
                    }
                }
                if (found) {
                    std::vector<Term*> nodes;
                    std::vector<Color> ecolors;
                    uint32_t cur = c2->id();
                    while (cur != c1->id()) {
                        nodes.push_back(term_of[cur]);
                        ecolors.push_back(pcolor[cur]);
                        cur = parent[cur];
                    }
                    nodes.push_back(c1);
                    std::reverse(nodes.begin(), nodes.end());
                    std::reverse(ecolors.begin(), ecolors.end());
                    std::vector<Term*> conj;
                    bool ok = true;
                    size_t m = ecolors.size();
                    for (size_t i = 0; i < m; ) {
                        if (ecolors[i] != Color::A) { ++i; continue; }
                        size_t s = i;
                        while (i < m && ecolors[i] == Color::A) ++i;
                        size_t e = i;
                        if (s == 0 && e == m) {
                            return th.false_term();
                        } else if (s == 0) {
                            if (!is_ab(nodes[e])) { ok = false; break; }
                            conj.push_back(mk_tester(th, f1->name(), nodes[e]));
                        } else if (e == m) {
                            if (!is_ab(nodes[s])) { ok = false; break; }
                            conj.push_back(mk_tester(th, f2->name(), nodes[s]));
                        } else {
                            if (!is_ab(nodes[s]) || !is_ab(nodes[e])) { ok = false; break; }
                            conj.push_back(th.mk_eq(nodes[s], nodes[e]));
                        }
                    }
                    if (ok) {
                        if (conj.empty()) return th.true_term();
                        Term* res = conj.size() == 1 ? conj[0] : th.mk_and(conj);
                        if (is_ab(res)) return res;
                    }
                }
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 5. dtConstructor / dtProject / dtTester / dtMatch: 2-literal implication or unit axiom
    // ------------------------------------------------------------------------
    if (rule == "dtConstructor" || rule == "dt-constructor" ||
        rule == "dtProject" || rule == "dt-project" ||
        rule == "dtMatch" || rule == "dt-match" ||
        rule == "dtTester" || rule == "dt-test+" || rule == "dt-test-") {
        if (cls->literals().size() == 1) {
            Color c = lit_color(cls->literals()[0]);
            return (c == Color::A) ? th.false_term() : th.true_term();
        }
        std::vector<Literal> a_lits, b_lits;
        for (Literal l : cls->literals()) {
            Color c = lit_color(l);
            if (c == Color::A) a_lits.push_back(l);
            else if (c == Color::B) b_lits.push_back(l);
        }
        if (a_lits.empty()) return th.true_term();
        if (b_lits.empty()) return th.false_term();
        if (b_lits.size() == 1) {
            Term* pos = b_lits[0].is_negated() ? b_lits[0].negate().get_smt_formula(th)
                                               : b_lits[0].get_smt_formula(th);
            Term* lt = b_lits[0].is_negated() ? th.mk_not(pos) : pos;
            if (is_ab(lt)) return lt;
        }
        if (a_lits.size() == 1) {
            Term* pos = a_lits[0].is_negated() ? a_lits[0].negate().get_smt_formula(th)
                                               : a_lits[0].get_smt_formula(th);
            Term* lt = a_lits[0].is_negated() ? pos : th.mk_not(pos);
            if (is_ab(lt)) return lt;
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 6. dtCycle: cycle of negated equalities linking u = ctor(..., v, ...)
    //    Summarize every maximal A-side proper-subterm path u_s -> ... -> u_t
    //    between AB-shared nodes as:
    //      ((_ is c_1) u_s) /\ ... /\ (= u_t (sel_k ... (sel_1 u_s)))
    //    (sound by A-side equations; contradicts B-side cycle links by acyclicity!)
    // ------------------------------------------------------------------------
    if (rule == "dtCycle" || rule == "dt-cycle") {
        struct Edge {
            Term* to = nullptr;
            FunctionSymbol* sel = nullptr;
            std::string_view ctor_name;
            Color color = Color::AB;
        };
        std::map<uint32_t, std::vector<Edge>> adj;
        std::map<uint32_t, Term*> term_of;
        auto add_eq_edge = [&](Term* u, Term* v, Color c) {
            term_of[u->id()] = u;
            term_of[v->id()] = v;
            adj[u->id()].push_back({v, nullptr, {}, c});
            adj[v->id()].push_back({u, nullptr, {}, c});
        };
        auto add_ctor_edges = [&](Term* t, Color c) {
            FunctionSymbol* cf = nullptr;
            if (!is_ctor_app(t, cf)) return;
            auto* app = unwrap_annot(t)->as_app();
            Sort* ds = t->sort()->real_sort();
            if (!ds->is_datatype_sort()) return;
            for (const auto& ci : ds->symbol()->dt_constructors()) {
                if (ci.ctor_sym != cf) continue;
                for (size_t i = 0; i < app->num_params() && i < ci.sel_syms.size(); ++i) {
                    Term* arg = unwrap_annot(app->param(i));
                    if (!arg->sort()->is_datatype_sort()) continue;
                    term_of[t->id()] = t;
                    term_of[arg->id()] = arg;
                    adj[t->id()].push_back({arg, ci.sel_syms[i], cf->name(), c});
                }
                break;
            }
        };
        for (Literal l : cls->literals()) {
            if (!l.is_negated()) continue;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            Color c = lit_color(l);
            add_eq_edge(lhs, rhs, c);
            add_ctor_edges(lhs, c);
            add_ctor_edges(rhs, c);
        }
        std::vector<Term*> ab_nodes;
        for (auto& [tid, tm] : term_of) {
            if (is_ab(tm)) ab_nodes.push_back(tm);
        }
        std::vector<Term*> summaries;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_sum;
        for (Term* src : ab_nodes) {
            struct BfsItem {
                Term* node = nullptr;
                Term* expr = nullptr;
                bool saw_a = false;
                bool saw_sel = false;
                std::vector<Term*> guards;
            };
            std::vector<BfsItem> q{{src, src, false, false, {}}};
            std::unordered_set<uint32_t> vis{src->id()};
            for (size_t qi = 0; qi < q.size() && qi < 64; ++qi) {
                BfsItem cur = q[qi];
                auto it = adj.find(cur.node->id());
                if (it == adj.end()) continue;
                for (const Edge& e : it->second) {
                    if (e.color == Color::B) continue;
                    if (vis.count(e.to->id())) continue;
                    BfsItem nxt = cur;
                    nxt.node = e.to;
                    nxt.saw_a = nxt.saw_a || (e.color == Color::A);
                    if (e.sel) {
                        nxt.guards.push_back(mk_tester(th, e.ctor_name, nxt.expr));
                        nxt.expr = th.term(e.sel, nxt.expr);
                        nxt.saw_sel = true;
                    }
                    if (is_ab(e.to)) {
                        if (nxt.saw_a && nxt.saw_sel && nxt.expr && is_ab(nxt.expr)) {
                            std::vector<Term*> parts = nxt.guards;
                            parts.push_back(th.mk_eq(e.to, nxt.expr));
                            Term* conj = parts.size() == 1 ? parts[0] : th.mk_and(parts);
                            if (is_ab(conj) && seen_sum.insert(conj).second) {
                                summaries.push_back(conj);
                            }
                        }
                        continue; // stop at AB boundary
                    }
                    vis.insert(e.to->id());
                    q.push_back(std::move(nxt));
                }
            }
        }
        if (!summaries.empty()) {
            Term* res = summaries.size() == 1 ? summaries[0] : th.mk_and(summaries);
            if (is_ab(res)) return res;
        }
        out_mixed = true;
        return nullptr;
    }

    out_mixed = true;
    return nullptr;
}

} // namespace smtinterpol
