#include "chc/engines/cegar/chc_loop_templates.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <deque>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

Term* strip_double_not(Term* t) {
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        Term* inner = t->as_app()->param(0);
        if (inner && inner->is_application() && inner->as_app()->function()->name() == smtlib::NOT &&
            inner->as_app()->num_params() == 1) {
            t = inner->as_app()->param(0);
        } else {
            break;
        }
    }
    return t;
}

bool is_const_rational_term(const Term* t, Rational& out) {
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        Rational s;
        if (is_const_rational_term(t->as_app()->param(0), s)) {
            out = s.negate();
            return true;
        }
    }
    return false;
}

// Extract linear expression (clearing constant integer `div` denominators up to 8) from a term.
// Returns scaled affine term and scaling factor `scale >= 1`.
bool extract_div_cleared_affine(Term* t, SMTAffineTerm& out_aff, int64_t& out_scale) {
    out_scale = 1;
    if (!t || !t->sort()->real_sort()->is_numeric_sort()) return false;
    // Detect constant-divisor `(div expr k)` recursively and collect LCM of divisors
    int64_t div_lcm = 1;
    bool ok = true;
    std::function<void(Term*)> scan_divs = [&](Term* cur) {
        if (!cur || !ok) return;
        if (cur->is_variable() || cur->is_constant()) return;
        if (!cur->is_application()) { ok = false; return; }
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::PLUS || fn == smtlib::MINUS || fn == smtlib::TO_REAL) {
            for (Term* p : ps) scan_divs(p);
            return;
        }
        if (fn == smtlib::MUL) {
            int non_c = 0;
            for (Term* p : ps) {
                Rational r;
                if (!is_const_rational_term(p, r)) {
                    ++non_c;
                    scan_divs(p);
                }
            }
            if (non_c > 1) ok = false;
            return;
        }
        if (fn == smtlib::DIV && ps.size() == 2) {
            Rational kv;
            if (is_const_rational_term(ps[1], kv) && kv.is_integral() && kv.numerator().fits_i64_abs_safe()) {
                int64_t k = std::abs(kv.numerator().to_i64());
                if (k >= 2 && k <= 8) {
                    div_lcm = std::lcm(div_lcm, k);
                    if (div_lcm > 16) { ok = false; return; }
                    scan_divs(ps[0]);
                    return;
                }
            }
            ok = false;
            return;
        }
        if (fn == smtlib::DIVIDE && ps.size() == 2) {
            Rational kv;
            if (is_const_rational_term(ps[1], kv) && !kv.is_zero()) {
                scan_divs(ps[0]);
                return;
            }
            ok = false;
            return;
        }
        ok = false;
    };
    scan_divs(t);
    if (!ok) return false;

    std::function<SMTAffineTerm(Term*, Rational)> build = [&](Term* cur, Rational mult) -> SMTAffineTerm {
        SMTAffineTerm res;
        if (cur->is_constant()) {
            res.add(mult.mul(cur->as_const()->rational()));
            return res;
        }
        if (cur->is_variable()) {
            res.add(mult, cur);
            return res;
        }
        auto* app = cur->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (fn == smtlib::TO_REAL && ps.size() == 1) return build(ps[0], mult);
        if (fn == smtlib::PLUS) {
            for (Term* p : ps) res.add(build(p, mult));
            return res;
        }
        if (fn == smtlib::MINUS) {
            if (ps.size() == 1) return build(ps[0], mult.negate());
            res.add(build(ps[0], mult));
            for (size_t i = 1; i < ps.size(); ++i) res.add(build(ps[i], mult.negate()));
            return res;
        }
        if (fn == smtlib::MUL) {
            Rational f = mult;
            Term* nc = nullptr;
            for (Term* p : ps) {
                Rational r;
                if (is_const_rational_term(p, r)) f = f.mul(r);
                else nc = p;
            }
            if (!nc) { res.add(f); return res; }
            return build(nc, f);
        }
        if (fn == smtlib::DIV && ps.size() == 2) {
            Rational kv;
            (void)is_const_rational_term(ps[1], kv);
            return build(ps[0], mult.div(kv));
        }
        if (fn == smtlib::DIVIDE && ps.size() == 2) {
            Rational kv;
            (void)is_const_rational_term(ps[1], kv);
            return build(ps[0], mult.div(kv));
        }
        res.add(mult, cur);
        return res;
    };

    out_scale = div_lcm;
    out_aff = build(t, Rational::value_of(div_lcm));
    for (const auto& e : out_aff.summands()) {
        if (!e.key->is_variable() || !e.key->sort()->real_sort()->is_numeric_sort()) return false;
    }
    return true;
}

} // namespace

// =========================================================================
// LoopDetector
// =========================================================================

std::vector<RelLoopInfo> LoopDetector::analyze(const ChcProblem& prob) {
    Theory& th = *prob.th;
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelLoopInfo> infos(n);
    for (uint32_t r = 0; r < n; ++r) {
        infos[r].rel_id = r;
        infos[r].arg_roles.resize(prob.rels[r].arity(), ArgRole::NonNumeric);
        for (uint32_t i = 0; i < prob.rels[r].arity(); ++i) {
            if (prob.rels[r].arg_sorts[i]->real_sort()->is_numeric_sort()) {
                infos[r].arg_roles[i] = ArgRole::Unchanged;
            }
        }
    }

    // 1. Build dependency graph and compute Tarjan SCCs
    std::vector<std::vector<uint32_t>> adj(n);
    std::vector<bool> has_self_loop(n, false);
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value()) continue;
        uint32_t h = c.head->rel_id;
        for (const RelApp& b : c.body) {
            if (b.rel_id == h) has_self_loop[h] = true;
            adj[b.rel_id].push_back(h);
        }
    }

    std::vector<int> disc(n, -1), low(n, -1);
    std::vector<bool> on_stk(n, false);
    std::vector<uint32_t> stk;
    int timer = 0;
    uint32_t cur_scc = 0;
    std::vector<std::vector<uint32_t>> scc_members;

    std::function<void(uint32_t)> dfs = [&](uint32_t u) {
        disc[u] = low[u] = timer++;
        stk.push_back(u);
        on_stk[u] = true;
        for (uint32_t v : adj[u]) {
            if (disc[v] == -1) {
                dfs(v);
                low[u] = std::min(low[u], low[v]);
            } else if (on_stk[v]) {
                low[u] = std::min(low[u], disc[v]);
            }
        }
        if (low[u] == disc[u]) {
            std::vector<uint32_t> comp;
            while (true) {
                uint32_t w = stk.back();
                stk.pop_back();
                on_stk[w] = false;
                comp.push_back(w);
                if (w == u) break;
            }
            bool cyc = (comp.size() > 1);
            for (uint32_t w : comp) {
                infos[w].scc_id = cur_scc;
                infos[w].is_cyclic = cyc || has_self_loop[w];
            }
            scc_members.push_back(std::move(comp));
            ++cur_scc;
        }
    };
    for (uint32_t i = 0; i < n; ++i) {
        if (disc[i] == -1) dfs(i);
    }

    // 2. Analyze modified vs unchanged arguments (resolving clause linear equalities!),
    //    coupled pairs, and coupled triples across all clauses.
    std::vector<std::set<std::pair<uint32_t, uint32_t>>> coupled(n);
    std::vector<std::set<std::array<uint32_t, 3>>> coupled_triples(n);

    // Precompute intra-SCC affine transitions for elementary cycle delta discovery
    struct SccEdge {
        uint32_t dst = 0;
        AffineTransfer tf;
    };
    std::vector<std::vector<SccEdge>> scc_edges(n);

    for (const HornClause& c : prob.clauses) {
        std::vector<Term*> lits;
        flatten_conjunction(c.constraint, lits);

        // Quick variable-equality union-find for indirect variable matching in `c.constraint`
        std::unordered_map<TermVariable*, TermVariable*> eq_parent;
        std::function<TermVariable*(TermVariable*)> uf_find = [&](TermVariable* v) -> TermVariable* {
            auto it = eq_parent.find(v);
            if (it == eq_parent.end() || it->second == v) return v;
            return it->second = uf_find(it->second);
        };
        for (Term* lit : lits) {
            lit = strip_double_not(lit);
            if (lit && lit->is_application() && lit->as_app()->function()->name() == smtlib::EQUALS &&
                lit->as_app()->num_params() == 2) {
                Term* a = lit->as_app()->param(0);
                Term* b = lit->as_app()->param(1);
                if (a->is_variable() && b->is_variable()) {
                    TermVariable* ra = uf_find(a->as_var());
                    TermVariable* rb = uf_find(b->as_var());
                    if (ra != rb) eq_parent[ra] = rb;
                }
            }
        }

        // Detect modified arguments & collect intra-SCC affine transitions
        if (c.head.has_value()) {
            uint32_t h = c.head->rel_id;
            for (const RelApp& b : c.body) {
                if (infos[b.rel_id].is_cyclic && infos[b.rel_id].scc_id == infos[h].scc_id) {
                    AffineTransfer tf = KarrAffineAnalyzer::extract_clause_affine_transfer(th, prob, c, b, nullptr);
                    if (b.rel_id == h) {
                        for (uint32_t i = 0; i < prob.rels[h].arity(); ++i) {
                            if (infos[h].arg_roles[i] == ArgRole::NonNumeric) continue;
                            auto it = tf.head_exprs.find(i);
                            bool unchanged = (c.head->args[i] == b.args[i]);
                            if (!unchanged && it != tf.head_exprs.end() &&
                                it->second.second.is_zero() && it->second.first.size() == 1 &&
                                it->second.first.begin()->first == i &&
                                it->second.first.begin()->second.is_one()) {
                                unchanged = true;
                            }
                            if (!unchanged) infos[h].arg_roles[i] = ArgRole::Modified;
                        }
                        auto d = KarrAffineAnalyzer::extract_const_deltas(tf);
                        if (!d.empty()) infos[h].cycle_deltas.push_back(std::move(d));
                    } else {
                        // Multi-relation SCC clause: mark arg `i` unchanged if it equals some body arg
                        // via exact equality or transfer `h_i = 1 * b_k + 0`.
                        std::unordered_set<TermVariable*> body_reps;
                        for (Term* a : b.args) {
                            for (TermVariable* v : a->free_vars()) body_reps.insert(uf_find(v));
                        }
                        for (uint32_t i = 0; i < prob.rels[h].arity(); ++i) {
                            if (infos[h].arg_roles[i] == ArgRole::NonNumeric) continue;
                            bool unchanged = false;
                            auto it = tf.head_exprs.find(i);
                            if (it != tf.head_exprs.end() && it->second.second.is_zero() &&
                                it->second.first.size() == 1 &&
                                it->second.first.begin()->second.is_one()) {
                                unchanged = true;
                            } else if (c.head->args[i]->is_variable() &&
                                       body_reps.count(uf_find(c.head->args[i]->as_var()))) {
                                unchanged = true;
                            }
                            if (!unchanged) infos[h].arg_roles[i] = ArgRole::Modified;
                        }
                    }
                    if (!tf.head_exprs.empty() && scc_edges[b.rel_id].size() < 16) {
                        scc_edges[b.rel_id].push_back(SccEdge{h, std::move(tf)});
                    }
                }
            }
        }

        // Detect coupled argument pairs & triples appearing together in constraints or head updates
        auto record_coupled_for_app = [&](const RelApp& app) {
            uint32_t r = app.rel_id;
            std::unordered_map<TermVariable*, std::vector<uint32_t>> rep_to_args;
            for (uint32_t i = 0; i < app.args.size(); ++i) {
                if (!prob.rels[r].arg_sorts[i]->real_sort()->is_numeric_sort()) continue;
                for (TermVariable* v : app.args[i]->free_vars()) {
                    rep_to_args[uf_find(v)].push_back(i);
                }
            }
            // Also check args directly sharing a variable / equality class across app.args
            for (const auto& [rep, idxs] : rep_to_args) {
                if (idxs.size() >= 2 && idxs.size() <= 6) {
                    for (size_t x = 0; x < idxs.size(); ++x) {
                        for (size_t y = x + 1; y < idxs.size(); ++y) {
                            uint32_t a = std::min(idxs[x], idxs[y]);
                            uint32_t bb = std::max(idxs[x], idxs[y]);
                            if (a != bb && prob.rels[r].arg_sorts[a]->real_sort()->equals_sort(
                                               prob.rels[r].arg_sorts[bb]->real_sort())) {
                                coupled[r].emplace(a, bb);
                            }
                        }
                    }
                }
            }
            for (Term* lit : lits) {
                std::vector<uint32_t> touched;
                for (TermVariable* fv : lit->free_vars()) {
                    auto it = rep_to_args.find(uf_find(fv));
                    if (it != rep_to_args.end()) {
                        for (uint32_t idx : it->second) touched.push_back(idx);
                    }
                }
                std::sort(touched.begin(), touched.end());
                touched.erase(std::unique(touched.begin(), touched.end()), touched.end());
                for (size_t x = 0; x < touched.size(); ++x) {
                    for (size_t y = x + 1; y < touched.size(); ++y) {
                        if (prob.rels[r].arg_sorts[touched[x]]->real_sort()->equals_sort(
                                prob.rels[r].arg_sorts[touched[y]]->real_sort())) {
                            coupled[r].emplace(touched[x], touched[y]);
                        }
                    }
                }
                if (touched.size() >= 3 && touched.size() <= 6) {
                    for (size_t x = 0; x < touched.size(); ++x) {
                        for (size_t y = x + 1; y < touched.size(); ++y) {
                            for (size_t z = y + 1; z < touched.size(); ++z) {
                                Sort* sx = prob.rels[r].arg_sorts[touched[x]]->real_sort();
                                Sort* sy = prob.rels[r].arg_sorts[touched[y]]->real_sort();
                                Sort* sz = prob.rels[r].arg_sorts[touched[z]]->real_sort();
                                if (sx->equals_sort(sy) && sy->equals_sort(sz)) {
                                    coupled_triples[r].insert({touched[x], touched[y], touched[z]});
                                }
                            }
                        }
                    }
                }
            }
        };
        for (const RelApp& b : c.body) record_coupled_for_app(b);
        if (c.head.has_value()) record_coupled_for_app(*c.head);
    }

    // 3. Discover short elementary cycles (length 2..8) in multi-relation SCCs
    //    to capture multi-step loop deltas (e.g. q0->q1->q0, q4->q2->q4, s5->...->s5).
    for (uint32_t r = 0; r < n; ++r) {
        if (!infos[r].is_cyclic) continue;
        const uint32_t sid = infos[r].scc_id;
        if (scc_members[sid].size() <= 1 || scc_members[sid].size() > 24) continue;

        std::vector<bool> vis(n, false);
        uint32_t found_cycles = 0;
        std::function<void(uint32_t, uint32_t, const AffineTransfer&)> dfs_cyc =
            [&](uint32_t u, uint32_t depth, const AffineTransfer& acc) {
                if (depth >= 8 || found_cycles >= 4) return;
                for (const SccEdge& e : scc_edges[u]) {
                    if (infos[e.dst].scc_id != sid) continue;
                    AffineTransfer nxt = (depth == 0) ? e.tf : KarrAffineAnalyzer::compose_transfers(acc, e.tf);
                    if (nxt.head_exprs.empty()) continue;
                    if (e.dst == r && depth >= 1) {
                        auto d = KarrAffineAnalyzer::extract_const_deltas(nxt);
                        if (!d.empty()) {
                            for (const auto& [idx, dv] : d) {
                                if (infos[r].arg_roles[idx] != ArgRole::NonNumeric) {
                                    infos[r].arg_roles[idx] = ArgRole::Modified;
                                }
                            }
                            infos[r].cycle_deltas.push_back(std::move(d));
                            ++found_cycles;
                        }
                        continue;
                    }
                    if (e.dst != r && !vis[e.dst]) {
                        vis[e.dst] = true;
                        dfs_cyc(e.dst, depth + 1, nxt);
                        vis[e.dst] = false;
                    }
                }
            };
        AffineTransfer empty_tf;
        dfs_cyc(r, 0, empty_tf);
    }

    for (uint32_t r = 0; r < n; ++r) {
        infos[r].coupled_pairs.assign(coupled[r].begin(), coupled[r].end());
        infos[r].coupled_triples.assign(coupled_triples[r].begin(), coupled_triples[r].end());
    }
    return infos;
}

// =========================================================================
// AbstractionBuilder
// =========================================================================

std::vector<RelTemplates> AbstractionBuilder::build(const ChcProblem& prob,
                                                    const std::vector<RelLoopInfo>& loop_info) {
    auto karr_invs = KarrAffineAnalyzer::analyze(prob);
    return build(prob, loop_info, karr_invs);
}

std::vector<RelTemplates> AbstractionBuilder::build(
    const ChcProblem& prob,
    const std::vector<RelLoopInfo>& loop_info,
    const std::vector<RelAffineInvariant>& karr_invs) {
    Theory& th = *prob.th;
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelTemplates> out(n);

    // ---------------------------------------------------------------------
    // Global Phase: Mine multi-variable linear expressions from queries &
    // constraints (clearing constant integer `div` denominators like 2*D-E+F)
    // and propagate them across inter-relation call edges!
    // ---------------------------------------------------------------------
    using LinComb = std::vector<std::pair<uint32_t, Rational>>;
    std::vector<std::vector<LinComb>> mined_exprs(n);
    std::vector<std::unordered_set<Term*, TermPtrHash, TermPtrEq>> mined_seen(n);
    std::vector<std::vector<Term*>> mined_bool_guards(n);

    auto add_mined_expr = [&](uint32_t r, const LinComb& lc) -> bool {
        if (r >= n || lc.size() < 2 || lc.size() > 4) return false;
        Term* t = KarrAffineAnalyzer::build_canonical_linear_expr(th, prob.rels[r], lc, 16);
        if (!t) return false;
        if (mined_seen[r].insert(t).second && mined_exprs[r].size() < 16) {
            mined_exprs[r].push_back(lc);
            return true;
        }
        return false;
    };

    for (const HornClause& c : prob.clauses) {
        std::vector<Term*> conjs;
        flatten_conjunction(c.constraint, conjs);

        // Quick local var-to-var equality map inside clause
        std::unordered_map<TermVariable*, TermVariable*> eq_parent;
        std::function<TermVariable*(TermVariable*)> uf_find = [&](TermVariable* v) -> TermVariable* {
            auto it = eq_parent.find(v);
            if (it == eq_parent.end() || it->second == v) return v;
            return it->second = uf_find(it->second);
        };
        for (Term* lit : conjs) {
            lit = strip_double_not(lit);
            if (lit && lit->is_application() && lit->as_app()->function()->name() == smtlib::EQUALS &&
                lit->as_app()->num_params() == 2) {
                Term* a = lit->as_app()->param(0);
                Term* b = lit->as_app()->param(1);
                if (a->is_variable() && b->is_variable()) {
                    TermVariable* ra = uf_find(a->as_var());
                    TermVariable* rb = uf_find(b->as_var());
                    if (ra != rb) eq_parent[ra] = rb;
                }
            }
        }

        auto mine_from_app = [&](const RelApp& app, bool is_query_body) {
            uint32_t r = app.rel_id;
            std::unordered_map<TermVariable*, uint32_t> rep_to_arg;
            for (uint32_t i = 0; i < app.args.size(); ++i) {
                if (app.args[i]->is_variable()) {
                    TermVariable* rep = uf_find(app.args[i]->as_var());
                    if (!rep_to_arg.count(rep)) rep_to_arg[rep] = i;
                }
            }
            for (Term* lit : conjs) {
                Term* inner = strip_double_not(lit);
                bool neg = false;
                if (inner && inner->is_application() &&
                    inner->as_app()->function()->name() == smtlib::NOT &&
                    inner->as_app()->num_params() == 1) {
                    inner = inner->as_app()->param(0);
                    neg = true;
                }
                if (!inner || !inner->is_application() || inner->as_app()->num_params() != 2) continue;
                std::string_view fn = inner->as_app()->function()->name();
                if (fn != smtlib::LEQ && fn != smtlib::LT && fn != smtlib::GEQ &&
                    fn != smtlib::GT && fn != smtlib::EQUALS) continue;
                Term* a = inner->as_app()->param(0);
                Term* b = inner->as_app()->param(1);
                if (!a->sort()->real_sort()->is_numeric_sort()) continue;

                // Mine equality guards from query clauses (e.g. `(= n1 n2)` in eq.smt2!)
                if (is_query_body && fn == smtlib::EQUALS && !neg &&
                    a->is_variable() && b->is_variable()) {
                    auto ia = rep_to_arg.find(uf_find(a->as_var()));
                    auto ib = rep_to_arg.find(uf_find(b->as_var()));
                    if (ia != rep_to_arg.end() && ib != rep_to_arg.end() && ia->second != ib->second) {
                        mined_bool_guards[r].push_back(
                            th.mk_eq(prob.rels[r].canonical_params[ia->second],
                                     prob.rels[r].canonical_params[ib->second]));
                    }
                }

                // Extract div-cleared affine expression for `a - b`
                SMTAffineTerm aa, ab;
                int64_t sa = 1, sb = 1;
                if (!extract_div_cleared_affine(a, aa, sa) ||
                    !extract_div_cleared_affine(b, ab, sb)) continue;
                int64_t s_lcm = std::lcm(sa, sb);
                if (s_lcm > 16) continue;
                aa.mul(Rational::value_of(s_lcm / sa));
                ab.mul(Rational::value_of(s_lcm / sb));
                aa.add(Rational::mone(), ab);

                LinComb lc;
                bool all_mapped = true;
                for (const auto& e : aa.summands()) {
                    auto it = rep_to_arg.find(uf_find(e.key->as_var()));
                    if (it == rep_to_arg.end()) { all_mapped = false; break; }
                    lc.emplace_back(it->second, e.value);
                }
                if (all_mapped && lc.size() >= 2 && lc.size() <= 4) {
                    add_mined_expr(r, lc);
                }
            }
        };

        for (const RelApp& b : c.body) mine_from_app(b, c.is_query());
        if (c.head.has_value()) mine_from_app(*c.head, false);
    }

    // Precompute inter-relation affine transfers once for multi-hop backward propagation
    struct PropEdge {
        uint32_t head_rel = 0;
        uint32_t body_rel = 0;
        AffineTransfer tf;
    };
    std::vector<PropEdge> prop_edges;
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value()) continue;
        uint32_t h = c.head->rel_id;
        for (const RelApp& b : c.body) {
            if (b.rel_id == h) continue;
            AffineTransfer tf = KarrAffineAnalyzer::extract_clause_affine_transfer(th, prob, c, b, &karr_invs);
            if (!tf.head_exprs.empty()) {
                prop_edges.push_back(PropEdge{h, b.rel_id, std::move(tf)});
            }
        }
    }

    // Backward propagation of mined multi-variable linear expressions across clauses (up to 4 hops)
    // e.g. `2*D - E + F` on `main_q2` -> `2*D - C + B` on `palindrome_q4` -> `2*H - B + C` on `palindrome_q2`!
    for (int hop = 0; hop < 4; ++hop) {
        bool changed = false;
        for (const PropEdge& pe : prop_edges) {
            if (mined_exprs[pe.head_rel].empty()) continue;
            for (const LinComb& hlc : mined_exprs[pe.head_rel]) {
                std::map<uint32_t, Rational> blc_map;
                bool ok = true;
                for (const auto& [hidx, coeff] : hlc) {
                    auto it = pe.tf.head_exprs.find(hidx);
                    if (it == pe.tf.head_exprs.end()) { ok = false; break; }
                    for (const auto& [bidx, bcoeff] : it->second.first) {
                        Rational term = coeff.mul(bcoeff);
                        auto bit = blc_map.find(bidx);
                        if (bit == blc_map.end()) blc_map.emplace(bidx, term);
                        else {
                            bit->second = bit->second.add(term);
                            if (bit->second.is_zero()) blc_map.erase(bit);
                        }
                    }
                }
                if (ok && blc_map.size() >= 2 && blc_map.size() <= 4) {
                    LinComb blc(blc_map.begin(), blc_map.end());
                    if (add_mined_expr(pe.body_rel, blc)) changed = true;
                }
            }
        }
        if (!changed) break;
    }

    // ---------------------------------------------------------------------
    // Per-Relation Template Construction & Loop-Invariant Scoring
    // ---------------------------------------------------------------------
    for (uint32_t r = 0; r < n; ++r) {
        const RelSym& rs = prob.rels[r];
        const RelLoopInfo& li = loop_info[r];
        RelTemplates& rt = out[r];

        std::vector<uint32_t> num_args;
        for (uint32_t i = 0; i < rs.arity(); ++i) {
            Sort* s = rs.arg_sorts[i]->real_sort();
            TermVariable* p = rs.canonical_params[i];
            if (s->is_numeric_sort()) {
                num_args.push_back(i);
            } else if (s->is_bool_sort()) {
                rt.boolean.push_back(BoolTemplate{p, 1u});
                rt.boolean.push_back(BoolTemplate{th.mk_not(p), 1u});
            } else if (s->is_datatype_sort()) {
                SortSymbol* dsym = s->symbol();
                if (dsym->dt_constructors().size() >= 2 && dsym->dt_constructors().size() <= 6) {
                    for (const auto& ctor : dsym->dt_constructors()) {
                        FunctionSymbol* tf = th.instantiate_dt_tester(dsym, ctor.name, s);
                        Term* tt = th.term(tf, p);
                        rt.boolean.push_back(BoolTemplate{tt, 1u});
                        rt.boolean.push_back(BoolTemplate{th.mk_not(tt), 1u});
                    }
                }
            }
        }

        // Collect self-loop clauses & extract positive/negative guard signs on loop variables
        struct SelfLoopRec {
            const HornClause* c = nullptr;
            const RelApp* b = nullptr;
            std::unordered_set<TermVariable*> pos_vars; // vars known > 0 in guard
            std::unordered_set<TermVariable*> neg_vars; // vars known < 0 in guard
        };
        std::vector<SelfLoopRec> self_loops;
        if (li.is_cyclic) {
            for (const HornClause& c : prob.clauses) {
                if (!c.head.has_value() || c.head->rel_id != r) continue;
                for (const RelApp& b : c.body) {
                    if (b.rel_id != r) continue;
                    SelfLoopRec rec;
                    rec.c = &c;
                    rec.b = &b;
                    std::vector<Term*> conjs;
                    flatten_conjunction(c.constraint, conjs);
                    for (Term* lit : conjs) {
                        lit = strip_double_not(lit);
                        if (!lit || !lit->is_application()) continue;
                        auto* app = lit->as_app();
                        std::string_view fn = app->function()->name();
                        auto ps = app->parameters();
                        if (fn == smtlib::NOT && ps.size() == 1 && ps[0]->is_application()) {
                            auto* iapp = ps[0]->as_app();
                            std::string_view ifn = iapp->function()->name();
                            auto ips = iapp->parameters();
                            if (ips.size() == 2) {
                                Rational rv;
                                if (ifn == smtlib::LEQ && ips[0]->is_variable() &&
                                    is_const_rational_term(ips[1], rv) && rv >= Rational::zero()) {
                                    rec.pos_vars.insert(ips[0]->as_var());
                                } else if (ifn == smtlib::GEQ && ips[0]->is_variable() &&
                                           is_const_rational_term(ips[1], rv) && rv <= Rational::zero()) {
                                    rec.neg_vars.insert(ips[0]->as_var());
                                }
                            }
                        } else if (ps.size() == 2) {
                            Rational rv;
                            if (fn == smtlib::GT && ps[0]->is_variable() &&
                                is_const_rational_term(ps[1], rv) && rv >= Rational::zero()) {
                                rec.pos_vars.insert(ps[0]->as_var());
                            } else if (fn == smtlib::GEQ && ps[0]->is_variable() &&
                                       is_const_rational_term(ps[1], rv) && rv > Rational::zero()) {
                                rec.pos_vars.insert(ps[0]->as_var());
                            } else if (fn == smtlib::LT && ps[0]->is_variable() &&
                                       is_const_rational_term(ps[1], rv) && rv <= Rational::zero()) {
                                rec.neg_vars.insert(ps[0]->as_var());
                            } else if (fn == smtlib::LEQ && ps[0]->is_variable() &&
                                       is_const_rational_term(ps[1], rv) && rv < Rational::zero()) {
                                rec.neg_vars.insert(ps[0]->as_var());
                            }
                        }
                    }
                    self_loops.push_back(std::move(rec));
                }
            }
        }

        // Map canonical_param -> arg index for cycle-delta evaluation
        std::unordered_map<TermVariable*, uint32_t> param_to_idx;
        for (uint32_t i = 0; i < rs.arity(); ++i) param_to_idx[rs.canonical_params[i]] = i;

        // Drift classification:
        //   0 = strictly invariant across all observed self-loops & elementary cycles
        //   1 = undetermined / conditionally invariant (e.g. delta = n1 - n2)
        //   2 = strictly drifting by a non-zero constant or strictly-signed guard variable
        auto classify_drift = [&](Term* expr) -> int {
            if (!li.is_cyclic || !expr) return 1;
            SMTAffineTerm ea = SMTAffineTerm::from_term(expr);
            bool saw_any_cycle = false;
            bool all_zero_delta = true;

            // Check elementary SCC cycle deltas
            for (const auto& dvec : li.cycle_deltas) {
                saw_any_cycle = true;
                std::unordered_map<uint32_t, Rational> dmap(dvec.begin(), dvec.end());
                Rational total_delta = Rational::zero();
                bool all_known = true;
                for (const auto& e : ea.summands()) {
                    if (!e.key->is_variable()) { all_known = false; break; }
                    auto pit = param_to_idx.find(e.key->as_var());
                    if (pit == param_to_idx.end()) { all_known = false; break; }
                    auto dit = dmap.find(pit->second);
                    if (dit != dmap.end()) {
                        total_delta = total_delta.add(e.value.mul(dit->second));
                    } else if (li.arg_roles[pit->second] == ArgRole::Modified) {
                        all_known = false;
                        break;
                    }
                }
                if (all_known) {
                    if (!total_delta.is_zero()) return 2;
                } else {
                    all_zero_delta = false;
                }
            }

            // Check direct self-loops (including guard-signed symbolic drift!)
            Sort* s = expr->sort()->real_sort();
            Sort* s2[2] = {s, s};
            for (const SelfLoopRec& sl : self_loops) {
                saw_any_cycle = true;
                std::unordered_map<TermVariable*, Term*> hsub, bsub;
                for (uint32_t k = 0; k < rs.arity(); ++k) {
                    hsub[rs.canonical_params[k]] = sl.c->head->args[k];
                    bsub[rs.canonical_params[k]] = sl.b->args[k];
                }
                Term* he = substitute_term(th, expr, hsub);
                Term* be = substitute_term(th, expr, bsub);
                Term* diff = th.term(th.get_function(smtlib::MINUS, s2), he, be);
                SMTAffineTerm aff = SMTAffineTerm::from_term(diff);
                if (aff.is_constant()) {
                    if (!aff.constant().is_zero()) return 2;
                    continue;
                }
                all_zero_delta = false;
                // Check single-variable strictly-signed drift (e.g. delta = +n1 with n1 > 0 -> drifts!)
                if (aff.num_summands() == 1 && aff.constant().is_zero()) {
                    const auto& only = *aff.summands().begin();
                    if (only.key->is_variable()) {
                        TermVariable* dv = only.key->as_var();
                        if (sl.pos_vars.count(dv) || sl.neg_vars.count(dv)) {
                            return 2;
                        }
                    }
                }
            }

            if (saw_any_cycle && all_zero_delta) return 0;
            return 1;
        };

        // Deduplicated numeric template insertion with priority-aware cost update
        constexpr size_t kMaxNumericTemplates = 48;
        std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> seen_num_idx;
        auto add_num = [&](Term* expr, uint32_t cost, bool want_u = true, bool want_l = true) {
            if (!expr || !expr->sort()->real_sort()->is_numeric_sort()) return;
            expr = simplify_chc_term(th, expr);
            if (!expr || expr->is_constant()) return;
            if (auto it = seen_num_idx.find(expr); it != seen_num_idx.end()) {
                rt.numeric[it->second].cost = std::min(rt.numeric[it->second].cost, cost);
                rt.numeric[it->second].want_upper |= want_u;
                rt.numeric[it->second].want_lower |= want_l;
                return;
            }
            if (rt.numeric.size() >= kMaxNumericTemplates) return;
            seen_num_idx[expr] = rt.numeric.size();
            rt.numeric.push_back(NumericTemplate{expr, cost, want_u, want_l});
        };

        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_bool;
        auto add_bool = [&](Term* pred, uint32_t cost) {
            if (!pred) return;
            pred = simplify_chc_term(th, pred);
            if (!pred || pred == th.true_term() || pred == th.false_term()) return;
            if (seen_bool.insert(pred).second) {
                rt.boolean.push_back(BoolTemplate{pred, cost});
            }
        };

        // -----------------------------------------------------------------
        // Priority 1: Karr Affine Equality Invariants (cost 1!)
        // -----------------------------------------------------------------
        if (r < karr_invs.size() && karr_invs[r].reachable) {
            size_t karr_added = 0;
            for (const AffineEquality& eq : karr_invs[r].equalities) {
                if (karr_added >= 12) break;
                add_bool(eq.formula, 1u);
                if (eq.arg_indices.size() >= 2 && eq.lhs_expr) {
                    add_num(eq.lhs_expr, 1u, true, true);
                }
                ++karr_added;
            }
        }

        // -----------------------------------------------------------------
        // Priority 2: Mined & Propagated Multi-Variable Linear Expressions
        //             (e.g. `2*D - E + F` on palindrome, cost 1 if non-drifting!)
        // -----------------------------------------------------------------
        for (const LinComb& lc : mined_exprs[r]) {
            Term* expr = KarrAffineAnalyzer::build_canonical_linear_expr(th, rs, lc, 16);
            if (!expr) continue;
            int drift = classify_drift(expr);
            uint32_t cost = (drift == 2) ? 3u : 1u;
            add_num(expr, cost, true, true);
        }
        for (Term* gb : mined_bool_guards[r]) {
            add_bool(gb, 1u);
        }

        // -----------------------------------------------------------------
        // Priority 3: Exact Step-Delta Kernel Templates (2-var AND 3-var!)
        //             from BOTH direct self-loops and multi-relation SCC cycles
        // -----------------------------------------------------------------
        if (li.is_cyclic) {
            // Combine cycle_deltas with direct self-loop constant deltas
            std::vector<std::vector<std::pair<uint32_t, Rational>>> all_deltas = li.cycle_deltas;
            for (const SelfLoopRec& sl : self_loops) {
                std::vector<std::pair<uint32_t, Rational>> ds;
                for (uint32_t idx : num_args) {
                    Sort* s = rs.arg_sorts[idx]->real_sort();
                    Sort* s2[2] = {s, s};
                    Term* dterm = th.term(th.get_function(smtlib::MINUS, s2),
                                          sl.c->head->args[idx], sl.b->args[idx]);
                    SMTAffineTerm aff = SMTAffineTerm::from_term(dterm);
                    if (aff.is_constant() && !aff.constant().is_zero()) {
                        ds.emplace_back(idx, aff.constant());
                    }
                }
                if (ds.size() >= 2) all_deltas.push_back(std::move(ds));
            }

            // 3a. 2-variable step-delta ratios (dy*x - dx*y = 0 along cycle)
            for (const auto& ds : all_deltas) {
                for (size_t a = 0; a < ds.size(); ++a) {
                    for (size_t b = a + 1; b < ds.size(); ++b) {
                        uint32_t i = ds[a].first, j = ds[b].first;
                        if (!rs.arg_sorts[i]->real_sort()->equals_sort(
                                rs.arg_sorts[j]->real_sort())) continue;
                        Rational dx = ds[a].second, dy = ds[b].second;
                        Term* expr = KarrAffineAnalyzer::build_canonical_linear_expr(
                            th, rs, {{i, dy}, {j, dx.negate()}}, 64);
                        if (expr) {
                            uint32_t cost = (classify_drift(expr) == 2) ? 3u : 1u;
                            add_num(expr, cost, true, true);
                        }
                    }
                }

                // 3b. 3-variable exact step-delta kernel combinations:
                //     c_i * dx + c_j * dy + c_k * dz == 0 with |c| in {1, 2}
                //     (e.g. (-1, +1, +1) -> x - y + 2*z as in palindrome!)
                if (ds.size() >= 3 && ds.size() <= 8) {
                    constexpr int kCoeffs[] = {-2, -1, 1, 2};
                    for (size_t a = 0; a < ds.size(); ++a) {
                        for (size_t b = a + 1; b < ds.size(); ++b) {
                            for (size_t c = b + 1; c < ds.size(); ++c) {
                                uint32_t i = ds[a].first, j = ds[b].first, k = ds[c].first;
                                Sort* si = rs.arg_sorts[i]->real_sort();
                                if (!si->equals_sort(rs.arg_sorts[j]->real_sort()) ||
                                    !si->equals_sort(rs.arg_sorts[k]->real_sort())) continue;
                                const Rational& dx = ds[a].second;
                                const Rational& dy = ds[b].second;
                                const Rational& dz = ds[c].second;
                                for (int ci : {1, 2}) {
                                    for (int cj : kCoeffs) {
                                        for (int ck : kCoeffs) {
                                            if (std::gcd(std::gcd(ci, std::abs(cj)), std::abs(ck)) != 1) continue;
                                            Rational sum = dx.mul(Rational::value_of(ci))
                                                               .add(dy.mul(Rational::value_of(cj)))
                                                               .add(dz.mul(Rational::value_of(ck)));
                                            if (!sum.is_zero()) continue;
                                            Term* expr = KarrAffineAnalyzer::build_canonical_linear_expr(
                                                th, rs,
                                                {{i, Rational::value_of(ci)},
                                                 {j, Rational::value_of(cj)},
                                                 {k, Rational::value_of(ck)}},
                                                4);
                                            if (expr) {
                                                uint32_t cost = (classify_drift(expr) == 2) ? 3u : 1u;
                                                add_num(expr, cost, true, true);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Identify active numeric arguments (Modified or coupled) so high-arity relations
        // (like 38-arg NTS benchmarks) never starve relational templates!
        std::vector<uint32_t> active_args;
        {
            std::unordered_set<uint32_t> act_set;
            for (uint32_t idx : num_args) {
                if (li.arg_roles[idx] == ArgRole::Modified) act_set.insert(idx);
            }
            for (const auto& [i, j] : li.coupled_pairs) {
                act_set.insert(i);
                act_set.insert(j);
            }
            for (const auto& t3 : li.coupled_triples) {
                act_set.insert(t3[0]);
                act_set.insert(t3[1]);
                act_set.insert(t3[2]);
            }
            if (act_set.empty() && num_args.size() <= 8) {
                active_args = num_args;
            } else {
                active_args.assign(act_set.begin(), act_set.end());
                std::sort(active_args.begin(), active_args.end());
            }
        }

        // -----------------------------------------------------------------
        // Priority 4: 2-Variable Octagons (`x - y`, `x + y`) over coupled
        //             and active cyclic pairs (prioritizing non-drifting!)
        // -----------------------------------------------------------------
        auto add_octagon = [&](uint32_t i, uint32_t j, uint32_t base_cost, bool include_sum) {
            if (i == j) return;
            if (i > j) std::swap(i, j);
            if (!rs.arg_sorts[i]->real_sort()->equals_sort(rs.arg_sorts[j]->real_sort())) return;
            add_bool(th.mk_eq(rs.canonical_params[i], rs.canonical_params[j]), base_cost);
            Term* diff = KarrAffineAnalyzer::build_canonical_linear_expr(
                th, rs, {{i, Rational::one()}, {j, Rational::mone()}}, 4);
            if (diff) {
                int drift = classify_drift(diff);
                uint32_t c = (drift == 2) ? 3u : ((drift == 0) ? 1u : base_cost);
                add_num(diff, c, true, true);
            }
            if (include_sum) {
                Term* sum = KarrAffineAnalyzer::build_canonical_linear_expr(
                    th, rs, {{i, Rational::one()}, {j, Rational::one()}}, 4);
                if (sum) {
                    int drift = classify_drift(sum);
                    uint32_t c = (drift == 2) ? 3u : ((drift == 0) ? 1u : (base_cost + 1u));
                    add_num(sum, c, true, true);
                }
            }
        };

        for (const auto& [i, j] : li.coupled_pairs) {
            add_octagon(i, j, 1u, true);
        }
        if (li.is_cyclic && active_args.size() <= 14) {
            for (size_t a = 0; a < active_args.size(); ++a) {
                for (size_t b = a + 1; b < active_args.size(); ++b) {
                    uint32_t i = active_args[a], j = active_args[b];
                    bool inv_mod = (li.arg_roles[i] == ArgRole::Modified ||
                                    li.arg_roles[j] == ArgRole::Modified);
                    add_octagon(i, j, inv_mod ? 1u : 2u, active_args.size() <= 6);
                }
            }
        }

        // -----------------------------------------------------------------
        // Priority 5: 3-Variable Relational Linear Templates
        //             (`x + y - z`, `x - y + z`, `x - y - z`, and `x + y + z`)
        //             over coupled triples & active cyclic triples!
        //             (Handles `r1 + s2 - r2` in eq.smt2, `x + y - z`, etc.!)
        // -----------------------------------------------------------------
        auto add_triple_templates = [&](uint32_t i, uint32_t j, uint32_t k, bool include_all_plus) {
            Sort* si = rs.arg_sorts[i]->real_sort();
            if (!si->equals_sort(rs.arg_sorts[j]->real_sort()) ||
                !si->equals_sort(rs.arg_sorts[k]->real_sort())) return;

            // Canonical sign triples with leading coeff +1:
            //   (1,  1, -1) -> x + y - z
            //   (1, -1,  1) -> x - y + z
            //   (1, -1, -1) -> x - y - z  (equivalent to y + z - x)
            //   (1,  1,  1) -> x + y + z  (optional)
            std::vector<std::array<int, 3>> patterns = {
                {1, 1, -1},
                {1, -1, 1},
                {1, -1, -1},
            };
            if (include_all_plus) patterns.push_back({1, 1, 1});

            for (const auto& pat : patterns) {
                Term* expr = KarrAffineAnalyzer::build_canonical_linear_expr(
                    th, rs,
                    {{i, Rational::value_of(pat[0])},
                     {j, Rational::value_of(pat[1])},
                     {k, Rational::value_of(pat[2])}},
                    4);
                if (!expr) continue;
                int drift = classify_drift(expr);
                if (drift == 2) continue; // Skip strictly-drifting 3-var combinations to stay lean!
                uint32_t cost = (drift == 0) ? 1u : 2u;
                add_num(expr, cost, true, true);
            }
        };

        // 5a. Coupled triples (always prioritized!)
        size_t triples_tried = 0;
        for (const auto& t3 : li.coupled_triples) {
            if (triples_tried >= 10) break;
            add_triple_templates(t3[0], t3[1], t3[2], false);
            ++triples_tried;
        }

        // 5b. Active cyclic triples (e.g. `REC_g_g` in eq.smt2 has 5 numeric args -> active={0..4}!)
        if (li.is_cyclic) {
            const auto& cand_args = (active_args.size() >= 3 && active_args.size() <= 6)
                                        ? active_args
                                        : ((num_args.size() >= 3 && num_args.size() <= 6)
                                               ? num_args
                                               : std::vector<uint32_t>{});
            if (cand_args.size() >= 3) {
                for (size_t a = 0; a < cand_args.size() && rt.numeric.size() + 6 < kMaxNumericTemplates; ++a) {
                    for (size_t b = a + 1; b < cand_args.size() && rt.numeric.size() + 6 < kMaxNumericTemplates; ++b) {
                        for (size_t c = b + 1; c < cand_args.size() && rt.numeric.size() + 6 < kMaxNumericTemplates; ++c) {
                            uint32_t i = cand_args[a], j = cand_args[b], k = cand_args[c];
                            // Require at least one Modified arg in the triple
                            if (li.arg_roles[i] != ArgRole::Modified &&
                                li.arg_roles[j] != ArgRole::Modified &&
                                li.arg_roles[k] != ArgRole::Modified) continue;
                            add_triple_templates(i, j, k, cand_args.size() <= 4);
                        }
                    }
                }
            }
        }

        // -----------------------------------------------------------------
        // Priority 6: Single-Variable Numeric Templates
        //             (Unchanged = cost 1, Modified = cost 4, strictly-drifting = cost 5!)
        // -----------------------------------------------------------------
        // Always include active args first, then remaining unchanged args up to cap
        for (uint32_t idx : active_args) {
            TermVariable* p = rs.canonical_params[idx];
            uint32_t c = 1u;
            if (li.is_cyclic && li.arg_roles[idx] == ArgRole::Modified) {
                c = (classify_drift(p) == 2) ? 5u : 4u;
            }
            add_num(p, c, true, true);
        }
        for (uint32_t idx : num_args) {
            TermVariable* p = rs.canonical_params[idx];
            uint32_t c = 1u;
            if (li.is_cyclic && li.arg_roles[idx] == ArgRole::Modified) {
                c = (classify_drift(p) == 2) ? 5u : 4u;
            }
            add_num(p, c, true, true);
        }

        // -----------------------------------------------------------------
        // Priority 7: Modular / Parity & Scaling-Sign Boolean Templates
        //             for Numeric Self-Loops
        // -----------------------------------------------------------------
        if (!self_loops.empty()) {
            // 7a. Strict sign templates `(> p 0)`, `(< p 0)` for positive-scaling loops
            //     (e.g. `x' = x / 2` or `x' = 2 * x` over Real/Int)!
            for (uint32_t idx : num_args) {
                Sort* s = rs.arg_sorts[idx]->real_sort();
                Sort* s2[2] = {s, s};
                bool has_pos_scale = false;
                for (const SelfLoopRec& sl : self_loops) {
                    Term* ha = sl.c->head->args[idx];
                    Term* ba = sl.b->args[idx];
                    if (!ba->is_variable()) continue;
                    SMTAffineTerm haff = SMTAffineTerm::from_term(ha);
                    if (haff.constant().is_zero() && haff.num_summands() == 1) {
                        const auto& only = *haff.summands().begin();
                        if (only.key == ba && only.value > Rational::zero() && !only.value.is_one()) {
                            has_pos_scale = true;
                            break;
                        }
                    }
                }
                if (has_pos_scale) {
                    Term* p = rs.canonical_params[idx];
                    Term* z = th.constant(Rational::zero(), s);
                    add_bool(th.term(th.get_function(smtlib::GT, s2), p, z), 1u);
                    add_bool(th.term(th.get_function(smtlib::LT, s2), p, z), 1u);
                }
            }

            // 7b. Modular / parity templates for Int self-loops stepping by even/constant stride
            Sort* int_s = th.int_sort();
            Sort* i2[2] = {int_s, int_s};
            for (uint32_t idx : num_args) {
                if (!rs.arg_sorts[idx]->real_sort()->is_int_sort()) continue;
                int64_t step_gcd = 0;
                bool found_step = false;
                for (const SelfLoopRec& sl : self_loops) {
                    Term* ha = sl.c->head->args[idx];
                    Term* ba = sl.b->args[idx];
                    Term* dterm = th.term(th.get_function(smtlib::MINUS, i2), ha, ba);
                    SMTAffineTerm aff = SMTAffineTerm::from_term(dterm);
                    if (aff.is_constant() && aff.constant().is_integral() && !aff.constant().is_zero() &&
                        aff.constant().numerator().fits_i64_abs_safe()) {
                        int64_t d = std::abs(aff.constant().numerator().to_i64());
                        step_gcd = found_step ? std::gcd(step_gcd, d) : d;
                        found_step = true;
                        continue;
                    }
                    // BV-encoded flat ITE implication `(=> cond (= ha (+ ba k)))` in c->constraint
                    if (ha->is_variable() && ba->is_variable()) {
                        std::vector<Term*> conjs;
                        flatten_conjunction(sl.c->constraint, conjs);
                        for (Term* cj : conjs) {
                            Term* eq = cj;
                            if (cj->is_application() && cj->as_app()->function()->name() == smtlib::IMPLIES &&
                                cj->as_app()->num_params() == 2) {
                                eq = cj->as_app()->param(1);
                            }
                            if (eq->is_application() && eq->as_app()->function()->name() == smtlib::EQUALS &&
                                eq->as_app()->num_params() == 2 &&
                                (eq->as_app()->param(0) == ha || eq->as_app()->param(1) == ha)) {
                                Term* rhs = (eq->as_app()->param(0) == ha) ? eq->as_app()->param(1) : eq->as_app()->param(0);
                                Term* dt2 = th.term(th.get_function(smtlib::MINUS, i2), rhs, ba);
                                SMTAffineTerm aff2 = SMTAffineTerm::from_term(dt2);
                                if (aff2.is_constant() && aff2.constant().is_integral() &&
                                    !aff2.constant().is_zero() && aff2.constant().numerator().fits_i64_abs_safe()) {
                                    int64_t d = std::abs(aff2.constant().numerator().to_i64());
                                    step_gcd = found_step ? std::gcd(step_gcd, d) : d;
                                    found_step = true;
                                }
                            }
                        }
                    }
                }
                if (found_step && step_gcd >= 2) {
                    int64_t mod_k = (step_gcd <= 8) ? step_gcd : ((step_gcd % 2 == 0) ? 2 : 0);
                    if (mod_k >= 2) {
                        Term* mterm = th.term(th.get_function(smtlib::MOD, i2),
                                              rs.canonical_params[idx], th.numeral(mod_k, int_s));
                        for (int64_t rem = 0; rem < mod_k; ++rem) {
                            add_bool(th.mk_eq(mterm, th.numeral(rem, int_s)), 1u);
                        }
                    }
                }
            }
        }

        // -----------------------------------------------------------------
        // Priority 8: Pairwise Equality Boolean Templates (works for high arity
        //             via coupled/active pairs, not only arity <= 8!)
        // -----------------------------------------------------------------
        auto add_pair_eq = [&](uint32_t i, uint32_t j) {
            if (i == j) return;
            if (i > j) std::swap(i, j);
            if (!rs.arg_sorts[i]->real_sort()->equals_sort(rs.arg_sorts[j]->real_sort())) return;
            uint32_t eq_cost = 1u;
            if (li.is_cyclic && rs.arg_sorts[i]->real_sort()->is_numeric_sort()) {
                Term* d = KarrAffineAnalyzer::build_canonical_linear_expr(
                    th, rs, {{i, Rational::one()}, {j, Rational::mone()}}, 4);
                if (d && classify_drift(d) == 2) eq_cost = 3u;
            }
            add_bool(th.mk_eq(rs.canonical_params[i], rs.canonical_params[j]), eq_cost);
        };

        for (const auto& [i, j] : li.coupled_pairs) add_pair_eq(i, j);
        if (rs.arity() <= 8) {
            for (uint32_t i = 0; i < rs.arity(); ++i) {
                for (uint32_t j = i + 1; j < rs.arity(); ++j) {
                    add_pair_eq(i, j);
                }
            }
        } else if (active_args.size() <= 10) {
            for (size_t a = 0; a < active_args.size(); ++a) {
                for (size_t b = a + 1; b < active_args.size(); ++b) {
                    add_pair_eq(active_args[a], active_args[b]);
                }
            }
        }

        // Sort numeric templates by ascending cost (so low-cost loop invariants come first)
        std::stable_sort(rt.numeric.begin(), rt.numeric.end(),
                         [](const NumericTemplate& a, const NumericTemplate& b) {
                             return a.cost < b.cost;
                         });
    }

    return out;
}

} // namespace helix::chc
