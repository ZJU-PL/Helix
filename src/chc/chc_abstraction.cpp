#include "chc/chc_abstraction.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

std::vector<RelLoopInfo> LoopDetector::analyze(const ChcProblem& prob) {
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelLoopInfo> infos(n);
    for (uint32_t r = 0; r < n; ++r) {
        infos[r].rel_id = r;
        infos[r].arg_roles.resize(prob.rels[r].arity(), ArgRole::NonNumeric);
        for (uint32_t i = 0; i < prob.rels[r].arity(); ++i) {
            if (prob.rels[r].arg_sorts[i]->is_numeric_sort()) {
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
            ++cur_scc;
        }
    };
    for (uint32_t i = 0; i < n; ++i) {
        if (disc[i] == -1) dfs(i);
    }

    // 2. Analyze modified vs unchanged arguments on intra-SCC clauses
    std::vector<std::set<std::pair<uint32_t, uint32_t>>> coupled(n);
    for (const HornClause& c : prob.clauses) {
        // Detect modified arguments on self-loop or intra-SCC clauses
        if (c.head.has_value()) {
            uint32_t h = c.head->rel_id;
            for (const RelApp& b : c.body) {
                if (b.rel_id == h) {
                    for (uint32_t i = 0; i < prob.rels[h].arity(); ++i) {
                        if (infos[h].arg_roles[i] == ArgRole::NonNumeric) continue;
                        if (c.head->args[i] != b.args[i]) {
                            infos[h].arg_roles[i] = ArgRole::Modified;
                        }
                    }
                } else if (infos[b.rel_id].is_cyclic && infos[b.rel_id].scc_id == infos[h].scc_id) {
                    // For multi-relation SCCs, conservatively mark numeric args whose vars don't match
                    // or appear in arithmetic updates as Modified.
                    std::unordered_set<TermVariable*> body_vars;
                    for (Term* a : b.args) {
                        for (TermVariable* v : a->free_vars()) body_vars.insert(v);
                    }
                    for (uint32_t i = 0; i < prob.rels[h].arity(); ++i) {
                        if (infos[h].arg_roles[i] == ArgRole::NonNumeric) continue;
                        Term* ha = c.head->args[i];
                        if (!ha->is_variable() || !body_vars.count(ha->as_var())) {
                            infos[h].arg_roles[i] = ArgRole::Modified;
                        }
                    }
                }
            }
        }

        // Detect coupled argument pairs appearing in the same atomic constraint literal
        std::vector<Term*> lits;
        flatten_conjunction(c.constraint, lits);
        for (const RelApp& b : c.body) {
            uint32_t r = b.rel_id;
            std::unordered_map<TermVariable*, std::vector<uint32_t>> var_to_args;
            for (uint32_t i = 0; i < b.args.size(); ++i) {
                if (!prob.rels[r].arg_sorts[i]->is_numeric_sort()) continue;
                for (TermVariable* v : b.args[i]->free_vars()) {
                    var_to_args[v].push_back(i);
                }
            }
            for (Term* lit : lits) {
                std::vector<uint32_t> touched;
                for (TermVariable* fv : lit->free_vars()) {
                    auto it = var_to_args.find(fv);
                    if (it != var_to_args.end()) {
                        for (uint32_t idx : it->second) touched.push_back(idx);
                    }
                }
                std::sort(touched.begin(), touched.end());
                touched.erase(std::unique(touched.begin(), touched.end()), touched.end());
                for (size_t x = 0; x < touched.size(); ++x) {
                    for (size_t y = x + 1; y < touched.size(); ++y) {
                        if (prob.rels[r].arg_sorts[touched[x]]->equals_sort(
                                prob.rels[r].arg_sorts[touched[y]])) {
                            coupled[r].emplace(touched[x], touched[y]);
                        }
                    }
                }
            }
        }
    }

    for (uint32_t r = 0; r < n; ++r) {
        infos[r].coupled_pairs.assign(coupled[r].begin(), coupled[r].end());
    }
    return infos;
}

std::vector<RelTemplates> AbstractionBuilder::build(const ChcProblem& prob,
                                                    const std::vector<RelLoopInfo>& loop_info) {
    Theory& th = *prob.th;
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<RelTemplates> out(n);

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
                // Unchanged loop args get cost 1; modified loop counters get cost 4
                // so relational templates (cost 1) + unchanged bounds (cost 1) beat single-var bounds!
                uint32_t c = (li.is_cyclic && li.arg_roles[i] == ArgRole::Modified) ? 4u : 1u;
                rt.numeric.push_back(NumericTemplate{p, c, true, true});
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

        // Track added octagon pairs to avoid duplicates
        std::set<std::pair<uint32_t, uint32_t>> added_diff;
        std::set<std::pair<uint32_t, uint32_t>> added_sum;
        constexpr size_t kMaxNumericTemplates = 24;

        auto add_octagon = [&](uint32_t i, uint32_t j, uint32_t cost, bool include_sum) {
            if (i > j) std::swap(i, j);
            if (i == j) return;
            Sort* si = rs.arg_sorts[i]->real_sort();
            Sort* sj = rs.arg_sorts[j]->real_sort();
            if (!si->equals_sort(sj)) return;
            Sort* s2[2] = {si, si};
            if (added_diff.insert({i, j}).second && rt.numeric.size() < kMaxNumericTemplates) {
                Term* diff = th.term(th.get_function(smtlib::MINUS, s2),
                                     rs.canonical_params[i], rs.canonical_params[j]);
                rt.numeric.push_back(NumericTemplate{diff, cost, true, true});
            }
            if (include_sum && added_sum.insert({i, j}).second && rt.numeric.size() < kMaxNumericTemplates) {
                Term* sum = th.term(th.get_function(smtlib::PLUS, s2),
                                    rs.canonical_params[i], rs.canonical_params[j]);
                rt.numeric.push_back(NumericTemplate{sum, cost + 1u, true, true});
            }
        };

        // Collect self-loop clauses for delta / invariance analysis
        std::vector<std::pair<const HornClause*, const RelApp*>> self_loops;
        if (li.is_cyclic) {
            for (const HornClause& c : prob.clauses) {
                if (!c.head.has_value() || c.head->rel_id != r) continue;
                for (const RelApp& b : c.body) {
                    if (b.rel_id == r) self_loops.emplace_back(&c, &b);
                }
            }
        }

        // Check whether a numeric template `expr` (over canonical_params) is known to drift
        // by a non-zero constant across any self-loop of relation `r`.
        auto drifts_on_self_loop = [&](Term* expr) -> bool {
            if (self_loops.empty()) return false;
            Sort* s = expr->sort()->real_sort();
            Sort* s2[2] = {s, s};
            for (const auto& [c, b] : self_loops) {
                std::unordered_map<TermVariable*, Term*> hsub, bsub;
                for (uint32_t k = 0; k < rs.arity(); ++k) {
                    hsub[rs.canonical_params[k]] = c->head->args[k];
                    bsub[rs.canonical_params[k]] = b->args[k];
                }
                Term* he = substitute_term(th, expr, hsub);
                Term* be = substitute_term(th, expr, bsub);
                Term* diff = th.term(th.get_function(smtlib::MINUS, s2), he, be);
                SMTAffineTerm aff = SMTAffineTerm::from_term(diff);
                if (aff.is_constant() && !aff.constant().is_zero()) return true;
            }
            return false;
        };

        // 1. Step-delta ratio linear templates FIRST (exact loop invariants: cost 1!)
        if (li.is_cyclic && num_args.size() >= 2 && num_args.size() <= 10) {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_ratio_exprs;
            for (const auto& [c, b] : self_loops) {
                std::vector<std::pair<uint32_t, Rational>> deltas;
                for (uint32_t idx : num_args) {
                    Sort* s = rs.arg_sorts[idx]->real_sort();
                    Sort* s2[2] = {s, s};
                    Term* dterm = th.term(th.get_function(smtlib::MINUS, s2),
                                          c->head->args[idx], b->args[idx]);
                    SMTAffineTerm aff = SMTAffineTerm::from_term(dterm);
                    if (aff.is_constant() && !aff.constant().is_zero()) {
                        deltas.emplace_back(idx, aff.constant());
                    }
                }
                for (size_t a = 0; a < deltas.size(); ++a) {
                    for (size_t bb = a + 1; bb < deltas.size(); ++bb) {
                        uint32_t i = deltas[a].first;
                        uint32_t j = deltas[bb].first;
                        Sort* si = rs.arg_sorts[i]->real_sort();
                        if (!si->equals_sort(rs.arg_sorts[j]->real_sort())) continue;
                        Rational dx = deltas[a].second;
                        Rational dy = deltas[bb].second;
                        if (dx == dy || dx == -dy) continue; // Handled by octagon below
                        Rational ratio = dy / dx;
                        if (!ratio.numerator().fits_i64() || !ratio.denominator().fits_i64()) continue;
                        int64_t ci = ratio.numerator().to_i64();
                        int64_t cj = ratio.denominator().to_i64();
                        if (std::abs(ci) > 64 || std::abs(cj) > 64) continue;
                        if (ci < 0) { ci = -ci; cj = -cj; }
                        Sort* s2[2] = {si, si};
                        Term* lhs = (ci == 1)
                                        ? static_cast<Term*>(rs.canonical_params[i])
                                        : th.term(th.get_function(smtlib::MUL, s2),
                                                  th.constant(Rational::value_of(ci), si),
                                                  rs.canonical_params[i]);
                        Term* rhs = (std::abs(cj) == 1)
                                        ? static_cast<Term*>(rs.canonical_params[j])
                                        : th.term(th.get_function(smtlib::MUL, s2),
                                                  th.constant(Rational::value_of(std::abs(cj)), si),
                                                  rs.canonical_params[j]);
                        Term* comb = (cj > 0)
                                         ? th.term(th.get_function(smtlib::MINUS, s2), lhs, rhs)
                                         : th.term(th.get_function(smtlib::PLUS, s2), lhs, rhs);
                        uint32_t cost = drifts_on_self_loop(comb) ? 3u : 1u;
                        if (seen_ratio_exprs.insert(comb).second && rt.numeric.size() < kMaxNumericTemplates) {
                            rt.numeric.push_back(NumericTemplate{comb, cost, true, true});
                        }
                    }
                }
            }
        }

        // 2. Coupled argument pairs (prefer non-drifting octagons at cost 1; drifting ones get cost 3)
        for (const auto& [i, j] : li.coupled_pairs) {
            add_octagon(i, j, 1u, true);
        }

        // 3. For cyclic relations, add octagon differences between Modified args and other numeric args
        if (li.is_cyclic && num_args.size() <= 10) {
            for (size_t a = 0; a < num_args.size(); ++a) {
                for (size_t b = a + 1; b < num_args.size(); ++b) {
                    uint32_t i = num_args[a];
                    uint32_t j = num_args[b];
                    bool involves_mod = (li.arg_roles[i] == ArgRole::Modified ||
                                         li.arg_roles[j] == ArgRole::Modified);
                    uint32_t cost = involves_mod ? 1u : 2u;
                    add_octagon(i, j, cost, num_args.size() <= 5);
                }
            }
        }

        // Demote any multi-variable numeric template that drifts on a self-loop from cost <= 2 to cost 3,
        // so exact loop invariants (cost 1) strictly beat drifting expressions in Tier 1!
        if (!self_loops.empty()) {
            for (NumericTemplate& nt : rt.numeric) {
                if (nt.cost <= 2u && !nt.expr->is_variable() && drifts_on_self_loop(nt.expr)) {
                    nt.cost = 3u;
                }
            }
        }

        // 3b. Modular / parity Boolean templates for Int self-loops stepping by even/constant stride
        //     (detects both direct `x' = x + d` and BV-encoded `(=> ... (= x' (+ x d)))`!).
        if (!self_loops.empty()) {
            Sort* int_s = th.int_sort();
            Sort* i2[2] = {int_s, int_s};
            for (uint32_t idx : num_args) {
                if (!rs.arg_sorts[idx]->real_sort()->is_int_sort()) continue;
                int64_t step_gcd = 0;
                bool found_step = false;
                for (const auto& [c, b] : self_loops) {
                    Term* ha = c->head->args[idx];
                    Term* ba = b->args[idx];
                    // Case 1: direct `ha - ba = const`
                    Term* dterm = th.term(th.get_function(smtlib::MINUS, i2), ha, ba);
                    SMTAffineTerm aff = SMTAffineTerm::from_term(dterm);
                    if (aff.is_constant() && aff.constant().is_integral() && !aff.constant().is_zero() &&
                        aff.constant().numerator().fits_i64()) {
                        int64_t d = std::abs(aff.constant().numerator().to_i64());
                        step_gcd = found_step ? std::gcd(step_gcd, d) : d;
                        found_step = true;
                        continue;
                    }
                    // Case 2: BV-encoded flat ITE implication `(=> cond (= ha (+ ba k)))` in c->constraint
                    if (ha->is_variable() && ba->is_variable()) {
                        std::vector<Term*> conjs;
                        flatten_conjunction(c->constraint, conjs);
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
                                    !aff2.constant().is_zero() && aff2.constant().numerator().fits_i64()) {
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
                            rt.boolean.push_back(BoolTemplate{th.mk_eq(mterm, th.numeral(rem, int_s)), 1u});
                        }
                    }
                }
            }
        }

        // 4. Pairwise equality Boolean templates for same-sort arguments (small arity)
        if (rs.arity() <= 8) {
            for (uint32_t i = 0; i < rs.arity(); ++i) {
                for (uint32_t j = i + 1; j < rs.arity(); ++j) {
                    if (rs.arg_sorts[i]->equals_sort(rs.arg_sorts[j])) {
                        uint32_t eq_cost = 1u;
                        if (!self_loops.empty() && rs.arg_sorts[i]->is_numeric_sort()) {
                            Sort* s2[2] = {rs.arg_sorts[i]->real_sort(), rs.arg_sorts[i]->real_sort()};
                            Term* d = th.term(th.get_function(smtlib::MINUS, s2),
                                              rs.canonical_params[i], rs.canonical_params[j]);
                            if (drifts_on_self_loop(d)) eq_cost = 3u;
                        }
                        rt.boolean.push_back(BoolTemplate{
                            th.mk_eq(rs.canonical_params[i], rs.canonical_params[j]), eq_cost});
                    }
                }
            }
        }
    }

    return out;
}

} // namespace helix::chc
