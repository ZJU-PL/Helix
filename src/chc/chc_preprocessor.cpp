#include "chc/chc_preprocessor.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <set>
#include <unordered_set>

namespace helix::chc {

namespace {

bool is_ground_value_term(const Term* t) {
    if (!t) return false;
    if (t->is_constant()) return true;
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->num_params() == 0) {
            std::string_view fn = app->function()->name();
            if (fn == smtlib::TRUE_SYM || fn == smtlib::FALSE_SYM) return true;
            if (app->function()->is_constructor()) return true;
        }
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1 &&
            app->param(0)->is_constant()) {
            return true;
        }
    }
    return false;
}

// Compute SCCs / recursive relation set via Tarjan's algorithm
std::unordered_set<uint32_t> find_recursive_rels(const ChcProblem& prob) {
    const uint32_t n = static_cast<uint32_t>(prob.rels.size());
    std::vector<std::vector<uint32_t>> adj(n);
    std::unordered_set<uint32_t> self_loops;
    for (const HornClause& c : prob.clauses) {
        if (!c.head.has_value()) continue;
        uint32_t h = c.head->rel_id;
        for (const RelApp& b : c.body) {
            if (b.rel_id == h) self_loops.insert(h);
            adj[b.rel_id].push_back(h);
        }
    }
    std::vector<int> disc(n, -1), low(n, -1);
    std::vector<bool> on_stk(n, false);
    std::vector<uint32_t> stk;
    int timer = 0;
    std::unordered_set<uint32_t> rec = self_loops;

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
            if (comp.size() > 1) {
                for (uint32_t w : comp) rec.insert(w);
            }
        }
    };
    for (uint32_t i = 0; i < n; ++i) {
        if (disc[i] == -1) dfs(i);
    }
    return rec;
}

// Re-index clauses to [0..N-1], keeping a vector of old clause IDs.
void reindex_clauses(ChcProblem& prob) {
    for (uint32_t i = 0; i < prob.clauses.size(); ++i) {
        prob.clauses[i].id = i;
    }
}

// Decompose ADT constructor equalities (`(= (C a...) (C b...))` -> `(= a_i b_i)`),
// detect constructor clashes (`(= (C1 ...) (C2 ...))` -> false), and check ADT acyclicity
// (`(= v (C ... v ...))` -> false). Returns false on contradiction.
bool decompose_adt_eq(Theory& th, Term* lhs, Term* rhs, std::vector<Term*>& out) {
    if (!lhs || !rhs) return true;
    if (lhs == rhs) return true;
    if (lhs->is_application() && rhs->is_application() &&
        lhs->as_app()->function()->is_constructor() &&
        rhs->as_app()->function()->is_constructor()) {
        if (lhs->as_app()->function() != rhs->as_app()->function()) {
            return false;
        }
        auto lp = lhs->as_app()->parameters();
        auto rp = rhs->as_app()->parameters();
        if (lp.size() != rp.size()) return false;
        for (size_t k = 0; k < lp.size(); ++k) {
            if (!decompose_adt_eq(th, lp[k], rp[k], out)) return false;
        }
        return true;
    }
    if (lhs->is_variable() && rhs->is_application() &&
        rhs->as_app()->function()->is_constructor() &&
        term_contains_var(rhs, lhs->as_var())) {
        return false;
    }
    if (rhs->is_variable() && lhs->is_application() &&
        lhs->as_app()->function()->is_constructor() &&
        term_contains_var(lhs, rhs->as_var())) {
        return false;
    }
    out.push_back(th.mk_eq(lhs, rhs));
    return true;
}

// Find constructor index for a constructor application on datatype sort `dt_sort`.
size_t find_ctor_index(const Sort* dt_sort, const FunctionSymbol* ctor_fn) {
    if (!dt_sort || !dt_sort->is_datatype_sort() || !ctor_fn || !ctor_fn->is_constructor()) {
        return SIZE_MAX;
    }
    const auto& ctors = dt_sort->symbol()->dt_constructors();
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        if (ctors[ci].name == ctor_fn->name()) return ci;
    }
    return SIZE_MAX;
}

// Check whether a datatype sort `s` is structurally recursive (references itself via constructors).
bool is_recursive_dt_sort(const Sort* s) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (!rs->is_datatype_sort()) return false;
    const SortSymbol* target = rs->symbol();
    std::unordered_set<const SortSymbol*> vis;
    std::vector<const Sort*> stk;
    for (const auto& c : target->dt_constructors()) {
        for (const Sort* ss : c.selector_sorts) {
            stk.push_back(ss->map_sort(rs->args())->real_sort());
        }
    }
    while (!stk.empty()) {
        const Sort* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        cur = cur->real_sort();
        if (cur->symbol() == target) return true;
        if (cur->is_datatype_sort() && vis.insert(cur->symbol()).second) {
            for (const auto& c : cur->symbol()->dt_constructors()) {
                for (const Sort* ss : c.selector_sorts) {
                    stk.push_back(ss->map_sort(cur->args())->real_sort());
                }
            }
        }
        for (const Sort* a : cur->args()) stk.push_back(a);
    }
    return false;
}

// Eliminates local variables from `conjuncts` by equality substitution while keeping `fixed_vars`
// un-eliminated. Returns the substitution map for eliminated variables and remaining conjuncts.
void eliminate_local_eqs(Theory& th,
                         const std::unordered_set<TermVariable*>& fixed_vars,
                         std::vector<Term*>& conjuncts,
                         std::unordered_map<TermVariable*, Term*>& out_subst) {
    auto all_vars_fixed = [&](const Term* t) -> bool {
        for (TermVariable* fv : t->free_vars()) {
            if (!fixed_vars.count(fv)) return false;
        }
        return true;
    };

    bool progress = true;
    while (progress) {
        progress = false;
        for (size_t i = 0; i < conjuncts.size(); ++i) {
            Term* c = conjuncts[i];
            if (!c) continue;
            if (c == th.false_term()) {
                conjuncts.clear();
                conjuncts.push_back(th.false_term());
                return;
            }
            TermVariable* elim_v = nullptr;
            Term* repl = nullptr;
            if (c->is_variable() && c->sort()->is_bool_sort() && !fixed_vars.count(c->as_var())) {
                elim_v = c->as_var();
                repl = th.true_term();
            } else if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
                       c->as_app()->num_params() == 1 && c->as_app()->param(0)->is_variable() &&
                       !fixed_vars.count(c->as_app()->param(0)->as_var())) {
                elim_v = c->as_app()->param(0)->as_var();
                repl = th.false_term();
            } else if (c->is_application() && c->as_app()->function()->is_tester() &&
                       c->as_app()->num_params() == 1 && c->as_app()->param(0)->is_variable() &&
                       !fixed_vars.count(c->as_app()->param(0)->as_var())) {
                // Nullary constructor tester `((_ is Nil) v)` => `v = Nil`
                TermVariable* tv = c->as_app()->param(0)->as_var();
                Sort* ds = tv->sort()->real_sort();
                if (ds->is_datatype_sort() && c->as_app()->function()->indices().size() == 1) {
                    std::string_view cname = c->as_app()->function()->indices()[0];
                    const auto& ctors = ds->symbol()->dt_constructors();
                    for (size_t ci = 0; ci < ctors.size(); ++ci) {
                        if (ctors[ci].name == cname && ctors[ci].selectors.empty()) {
                            FunctionSymbol* cf = th.instantiate_dt_constructor(ds->symbol(), ci, ds->args());
                            elim_v = tv;
                            repl = th.term(cf);
                            break;
                        }
                    }
                }
            } else if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                       c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                if (a == b) {
                    conjuncts[i] = th.true_term();
                    progress = true;
                    continue;
                }
                // Decompose constructor-constructor equality and check ADT acyclicity
                if ((a->is_application() && a->as_app()->function()->is_constructor()) ||
                    (b->is_application() && b->as_app()->function()->is_constructor())) {
                    std::vector<Term*> decomp;
                    if (!decompose_adt_eq(th, a, b, decomp)) {
                        conjuncts.clear();
                        conjuncts.push_back(th.false_term());
                        return;
                    }
                    if (!(decomp.size() == 1 && decomp[0] == c)) {
                        conjuncts[i] = th.true_term();
                        for (Term* d : decomp) flatten_conjunction(simplify_chc_term(th, d), conjuncts);
                        progress = true;
                        break;
                    }
                }
                bool a_local = a->is_variable() && !fixed_vars.count(a->as_var());
                bool b_local = b->is_variable() && !fixed_vars.count(b->as_var());
                if (a_local && !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                    elim_v = a->as_var();
                    repl = b;
                } else if (b_local && !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                    elim_v = b->as_var();
                    repl = a;
                } else if (!fixed_vars.empty()) {
                    // For QF image reconstruction: `(= fixed_term (C a_0 ... a_{k-1}))` where
                    // `a_j` has local vars -> `((_ is C) fixed_term) /\ (= (sel_j fixed_term) a_j)`!
                    Term* fixed_side = nullptr;
                    Term* ctor_side = nullptr;
                    if (all_vars_fixed(a) && b->is_application() &&
                        b->as_app()->function()->is_constructor() && !all_vars_fixed(b)) {
                        fixed_side = a;
                        ctor_side = b;
                    } else if (all_vars_fixed(b) && a->is_application() &&
                               a->as_app()->function()->is_constructor() && !all_vars_fixed(a)) {
                        fixed_side = b;
                        ctor_side = a;
                    }
                    if (fixed_side && ctor_side) {
                        Sort* ds = fixed_side->sort()->real_sort();
                        size_t ci = find_ctor_index(ds, ctor_side->as_app()->function());
                        if (ci != SIZE_MAX) {
                            SortSymbol* dsym = ds->symbol();
                            const auto& ctor = dsym->dt_constructors()[ci];
                            conjuncts[i] = th.true_term();
                            if (dsym->dt_constructors().size() > 1) {
                                FunctionSymbol* tst = th.instantiate_dt_tester(dsym, ctor.name, ds);
                                conjuncts.push_back(simplify_chc_term(th, th.term(tst, fixed_side)));
                            }
                            for (size_t si = 0; si < ctor.selectors.size() && si < ctor_side->as_app()->num_params(); ++si) {
                                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                                Term* se = th.mk_eq(th.term(sel, fixed_side), ctor_side->as_app()->param(si));
                                conjuncts.push_back(simplify_chc_term(th, se));
                            }
                            progress = true;
                            break;
                        }
                    }
                }
            }
            if (elim_v && repl) {
                std::unordered_map<TermVariable*, Term*> step{{elim_v, repl}};
                for (auto& [k, val] : out_subst) {
                    val = substitute_term(th, val, step);
                }
                out_subst[elim_v] = repl;
                conjuncts[i] = th.true_term();
                std::vector<Term*> next;
                next.reserve(conjuncts.size());
                for (Term* cj : conjuncts) {
                    if (!cj || cj == th.true_term()) continue;
                    Term* sc = simplify_chc_term(th, substitute_term(th, cj, step));
                    if (sc == th.false_term()) {
                        conjuncts.clear();
                        conjuncts.push_back(th.false_term());
                        return;
                    }
                    flatten_conjunction(sc, next);
                }
                conjuncts = std::move(next);
                progress = true;
                break;
            }
        }
    }
}

// Build a BackTranslator that only remaps clause IDs (and optionally body child indices).
std::unique_ptr<BackTranslator> make_clause_remap_bt(
    std::vector<uint32_t> new_to_old_clause,
    std::vector<std::vector<uint32_t>> new_body_to_old_body = {}) {
    return std::make_unique<LambdaBackTranslator>(
        [](Theory&, const ChcSolution& sol) { return sol; },
        [n2o = std::move(new_to_old_clause),
         bmap = std::move(new_body_to_old_body)](Theory&, const ChcCounterexample& cex) {
            if (!cex.valid) return cex;
            ChcCounterexample out = cex;
            for (CexNode& n : out.nodes) {
                uint32_t new_cid = n.clause_id;
                if (new_cid < n2o.size()) {
                    n.clause_id = n2o[new_cid];
                }
                if (new_cid < bmap.size() && !bmap[new_cid].empty()) {
                    std::vector<uint32_t> orig_children(bmap[new_cid].size(), 0);
                    for (size_t oi = 0; oi < bmap[new_cid].size(); ++oi) {
                        uint32_t ni = bmap[new_cid][oi];
                        if (ni < n.children.size()) orig_children[oi] = n.children[ni];
                    }
                    n.children = std::move(orig_children);
                }
            }
            return out;
        });
}

} // namespace

// =========================================================================
// Pass: Simplify & Shorten
// =========================================================================

bool ChcPreprocessor::pass_simplify_and_shorten(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    bool changed = false;
    std::vector<HornClause> next;
    std::vector<uint32_t> n2o;
    std::vector<std::vector<uint32_t>> body_backmap;

    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        HornClause c = prob.clauses[ci];
        Term* sc = simplify_chc_term(th, c.constraint);
        if (sc != c.constraint) {
            c.constraint = sc;
            changed = true;
        }
        if (c.constraint == th.false_term()) {
            changed = true;
            continue;
        }
        // Tautology check: head appears identically in body
        if (c.head.has_value()) {
            bool taut = false;
            for (const RelApp& b : c.body) {
                if (b == *c.head) { taut = true; break; }
            }
            if (taut) {
                changed = true;
                continue;
            }
        }
        // Deduplicate identical body atoms
        std::vector<RelApp> dedup_body;
        std::vector<uint32_t> old_to_new_b(c.body.size(), 0);
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            size_t found = SIZE_MAX;
            for (size_t di = 0; di < dedup_body.size(); ++di) {
                if (dedup_body[di] == c.body[bi]) { found = di; break; }
            }
            if (found != SIZE_MAX) {
                old_to_new_b[bi] = static_cast<uint32_t>(found);
                changed = true;
            } else {
                old_to_new_b[bi] = static_cast<uint32_t>(dedup_body.size());
                dedup_body.push_back(c.body[bi]);
            }
        }
        c.body = std::move(dedup_body);
        prob.refresh_clause_vars(c);
        n2o.push_back(ci);
        body_backmap.push_back(std::move(old_to_new_b));
        next.push_back(std::move(c));
    }

    if (changed) {
        prob.clauses = std::move(next);
        reindex_clauses(prob);
        bts.push(make_clause_remap_bt(std::move(n2o), std::move(body_backmap)));
    }
    return changed;
}

// =========================================================================
// Pass: Equality Propagation (within each clause)
// =========================================================================

bool ChcPreprocessor::pass_equality_prop(ChcProblem& prob) {
    Theory& th = *prob.th;
    bool any_changed = false;

    for (HornClause& c : prob.clauses) {
        std::vector<Term*> conjuncts;
        flatten_conjunction(c.constraint, conjuncts);
        std::unordered_set<TermVariable*> empty_fixed;
        std::unordered_map<TermVariable*, Term*> subst;
        eliminate_local_eqs(th, empty_fixed, conjuncts, subst);
        if (subst.empty()) continue;

        any_changed = true;
        if (c.head.has_value()) {
            for (Term*& a : c.head->args) a = simplify_chc_term(th, substitute_term(th, a, subst));
        }
        for (RelApp& b : c.body) {
            for (Term*& a : b.args) a = simplify_chc_term(th, substitute_term(th, a, subst));
        }
        c.constraint = simplify_chc_term(th, mk_conj(th, conjuncts));
        prob.refresh_clause_vars(c);
    }
    return any_changed;
}

// =========================================================================
// Pass: Reachability Checker (Forward + Backward COI)
// =========================================================================

bool ChcPreprocessor::pass_reachability(ChcProblem& prob, BackTranslatorStack& bts) {
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    // 1. Forward reachability from facts
    std::vector<bool> fwd(num_rels, false);
    bool prog = true;
    while (prog) {
        prog = false;
        for (const HornClause& c : prob.clauses) {
            if (!c.head.has_value()) continue;
            if (fwd[c.head->rel_id]) continue;
            bool ok = true;
            for (const RelApp& b : c.body) {
                if (!fwd[b.rel_id]) { ok = false; break; }
            }
            if (ok) {
                fwd[c.head->rel_id] = true;
                prog = true;
            }
        }
    }

    // 2. Backward reachability from reachable queries
    std::vector<bool> bwd(num_rels, false);
    for (const HornClause& c : prob.clauses) {
        if (!c.is_query()) continue;
        bool body_ok = true;
        for (const RelApp& b : c.body) {
            if (!fwd[b.rel_id]) { body_ok = false; break; }
        }
        if (!body_ok) continue;
        for (const RelApp& b : c.body) bwd[b.rel_id] = true;
    }
    prog = true;
    while (prog) {
        prog = false;
        for (const HornClause& c : prob.clauses) {
            if (!c.head.has_value() || !bwd[c.head->rel_id]) continue;
            bool body_ok = true;
            for (const RelApp& b : c.body) {
                if (!fwd[b.rel_id]) { body_ok = false; break; }
            }
            if (!body_ok) continue;
            for (const RelApp& b : c.body) {
                if (!bwd[b.rel_id]) {
                    bwd[b.rel_id] = true;
                    prog = true;
                }
            }
        }
    }

    std::vector<HornClause> kept;
    std::vector<uint32_t> n2o;
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        bool keep = true;
        for (const RelApp& b : c.body) {
            if (!fwd[b.rel_id]) { keep = false; break; }
        }
        if (keep && c.head.has_value() && !bwd[c.head->rel_id]) {
            keep = false;
        }
        if (keep) {
            n2o.push_back(ci);
            kept.push_back(c);
        }
    }

    if (kept.size() == prob.clauses.size()) return false;

    // Record relation metadata for BackTranslator:
    //  - !fwd[r] -> false
    //  - fwd[r] && !bwd[r] -> true
    struct DeadRelInfo {
        uint32_t rel_id;
        FunctionSymbol* fn;
        std::vector<TermVariable*> params;
        bool assign_true;
    };
    std::vector<DeadRelInfo> dead_rels;
    for (uint32_t r = 0; r < num_rels; ++r) {
        if (!fwd[r]) {
            dead_rels.push_back({r, prob.rels[r].fn, prob.rels[r].canonical_params, false});
        } else if (!bwd[r]) {
            dead_rels.push_back({r, prob.rels[r].fn, prob.rels[r].canonical_params, true});
        }
    }

    prob.clauses = std::move(kept);
    reindex_clauses(prob);

    bts.push(std::make_unique<LambdaBackTranslator>(
        [dead = std::move(dead_rels)](Theory& th, const ChcSolution& sol) {
            ChcSolution out = sol;
            for (const auto& d : dead) {
                out.set(d.rel_id, d.fn, d.params, d.assign_true ? th.true_term() : th.false_term());
            }
            return out;
        },
        [n2o = std::move(n2o)](Theory&, const ChcCounterexample& cex) {
            if (!cex.valid) return cex;
            ChcCounterexample out = cex;
            for (CexNode& n : out.nodes) {
                if (n.clause_id < n2o.size()) n.clause_id = n2o[n.clause_id];
            }
            return out;
        }));
    return true;
}

// =========================================================================
// Pass: Constant & Equal-Argument Propagation
// =========================================================================

bool ChcPreprocessor::pass_constant_and_eq_arg_prop(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    // Group head clauses per relation
    std::vector<std::vector<uint32_t>> head_clauses(num_rels);
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (prob.clauses[ci].head.has_value()) {
            head_clauses[prob.clauses[ci].head->rel_id].push_back(ci);
        }
    }

    struct ArgElimPlan {
        uint32_t rel_id = 0;
        FunctionSymbol* old_fn = nullptr;
        std::vector<TermVariable*> old_params;
        std::vector<uint32_t> kept_indices;
        // (dropped_idx, constant_term)
        std::vector<std::pair<uint32_t, Term*>> const_args;
        // (dropped_idx, kept_rep_orig_idx)
        std::vector<std::pair<uint32_t, uint32_t>> eq_args;
    };

    std::vector<ArgElimPlan> plans;
    std::unordered_map<uint32_t, ArgElimPlan> plan_by_rel;

    for (uint32_t r = 0; r < num_rels; ++r) {
        if (head_clauses[r].empty()) continue;
        const uint32_t ar = prob.rels[r].arity();
        if (ar == 0) continue;

        std::vector<bool> drop(ar, false);
        ArgElimPlan plan;
        plan.rel_id = r;
        plan.old_fn = prob.rels[r].fn;
        plan.old_params = prob.rels[r].canonical_params;

        // 1. Constant arguments across all defining clauses
        for (uint32_t ai = 0; ai < ar; ++ai) {
            Term* first = prob.clauses[head_clauses[r][0]].head->args[ai];
            if (!is_ground_value_term(first)) continue;
            bool all_same = true;
            for (size_t k = 1; k < head_clauses[r].size(); ++k) {
                if (prob.clauses[head_clauses[r][k]].head->args[ai] != first) {
                    all_same = false;
                    break;
                }
            }
            if (all_same) {
                drop[ai] = true;
                plan.const_args.emplace_back(ai, first);
            }
        }

        // 2. Always-equal argument pairs (i < j) among non-constant args
        for (uint32_t i = 0; i < ar; ++i) {
            if (drop[i]) continue;
            for (uint32_t j = i + 1; j < ar; ++j) {
                if (drop[j]) continue;
                if (!prob.rels[r].arg_sorts[i]->equals_sort(prob.rels[r].arg_sorts[j])) continue;
                bool all_eq = true;
                for (uint32_t ci : head_clauses[r]) {
                    if (prob.clauses[ci].head->args[i] != prob.clauses[ci].head->args[j]) {
                        all_eq = false;
                        break;
                    }
                }
                if (all_eq) {
                    drop[j] = true;
                    plan.eq_args.emplace_back(j, i);
                }
            }
        }

        if (plan.const_args.empty() && plan.eq_args.empty()) continue;
        for (uint32_t ai = 0; ai < ar; ++ai) {
            if (!drop[ai]) plan.kept_indices.push_back(ai);
        }
        plan_by_rel[r] = plan;
        plans.push_back(std::move(plan));
    }

    if (plans.empty()) return false;

    // Update RelSym signatures and rewrite clauses
    for (const auto& plan : plans) {
        RelSym& rs = prob.rels[plan.rel_id];
        std::vector<Sort*> new_sorts;
        std::vector<TermVariable*> new_params;
        for (uint32_t idx : plan.kept_indices) {
            new_sorts.push_back(rs.arg_sorts[idx]);
            new_params.push_back(rs.canonical_params[idx]);
        }
        rs.arg_sorts = std::move(new_sorts);
        rs.canonical_params = std::move(new_params);
        rs.fn = th.get_or_create_fresh_aux_fun(
            "@cp_" + rs.name, rs.arg_sorts, th.bool_sort(),
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        prob.fn_to_rel[rs.fn] = rs.id;
    }

    for (HornClause& c : prob.clauses) {
        std::vector<Term*> extra_eqs;
        if (c.head.has_value()) {
            if (auto it = plan_by_rel.find(c.head->rel_id); it != plan_by_rel.end()) {
                std::vector<Term*> new_args;
                for (uint32_t idx : it->second.kept_indices) new_args.push_back(c.head->args[idx]);
                c.head->args = std::move(new_args);
            }
        }
        for (RelApp& b : c.body) {
            if (auto it = plan_by_rel.find(b.rel_id); it != plan_by_rel.end()) {
                const auto& plan = it->second;
                for (const auto& [di, cval] : plan.const_args) {
                    extra_eqs.push_back(th.mk_eq(b.args[di], cval));
                }
                for (const auto& [dj, di] : plan.eq_args) {
                    extra_eqs.push_back(th.mk_eq(b.args[dj], b.args[di]));
                }
                std::vector<Term*> new_args;
                for (uint32_t idx : plan.kept_indices) new_args.push_back(b.args[idx]);
                b.args = std::move(new_args);
            }
        }
        if (!extra_eqs.empty()) {
            extra_eqs.push_back(c.constraint);
            c.constraint = simplify_chc_term(th, mk_conj(th, extra_eqs));
            prob.refresh_clause_vars(c);
        }
    }

    bts.push(std::make_unique<LambdaBackTranslator>(
        [plans = std::move(plans)](Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            for (const auto& plan : plans) {
                const RelInvariant* ninv = sol.find(plan.rel_id);
                Term* body = th_bt.false_term();
                if (ninv && ninv->body) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    for (size_t k = 0; k < plan.kept_indices.size() && k < ninv->params.size(); ++k) {
                        subst[ninv->params[k]] = plan.old_params[plan.kept_indices[k]];
                    }
                    std::vector<Term*> parts;
                    parts.push_back(substitute_term(th_bt, ninv->body, subst));
                    for (const auto& [di, cval] : plan.const_args) {
                        parts.push_back(th_bt.mk_eq(plan.old_params[di], cval));
                    }
                    for (const auto& [dj, di] : plan.eq_args) {
                        parts.push_back(th_bt.mk_eq(plan.old_params[dj], plan.old_params[di]));
                    }
                    body = simplify_chc_term(th_bt, mk_conj(th_bt, parts));
                }
                out.set(plan.rel_id, plan.old_fn, plan.old_params, body);
            }
            return out;
        },
        [](Theory&, const ChcCounterexample& cex) { return cex; }));
    return true;
}

// =========================================================================
// Pass: Slicer (Dead Argument Elimination)
// =========================================================================

bool ChcPreprocessor::pass_slicer(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    std::vector<std::vector<bool>> needed(num_rels);
    for (uint32_t r = 0; r < num_rels; ++r) {
        needed[r].assign(prob.rels[r].arity(), false);
    }

    bool prog = true;
    while (prog) {
        prog = false;
        for (const HornClause& c : prob.clauses) {
            std::unordered_set<TermVariable*> live;
            if (c.constraint && c.constraint != th.true_term()) {
                for (TermVariable* v : c.constraint->free_vars()) live.insert(v);
            }
            if (c.head.has_value()) {
                uint32_t h = c.head->rel_id;
                for (size_t i = 0; i < c.head->args.size(); ++i) {
                    if (needed[h][i]) {
                        for (TermVariable* v : c.head->args[i]->free_vars()) live.insert(v);
                    }
                }
            }
            // Any variable appearing in >= 2 body argument slots is live (joins body atoms!)
            std::unordered_map<TermVariable*, uint32_t> body_occ;
            for (const RelApp& b : c.body) {
                for (Term* a : b.args) {
                    for (TermVariable* v : a->free_vars()) ++body_occ[v];
                }
            }
            for (const auto& [v, cnt] : body_occ) {
                if (cnt >= 2) live.insert(v);
            }

            for (const RelApp& b : c.body) {
                for (size_t i = 0; i < b.args.size(); ++i) {
                    if (needed[b.rel_id][i]) continue;
                    Term* a = b.args[i];
                    if (!a->is_variable() || live.count(a->as_var())) {
                        needed[b.rel_id][i] = true;
                        prog = true;
                    }
                }
            }
        }
    }

    struct SlicePlan {
        uint32_t rel_id = 0;
        FunctionSymbol* old_fn = nullptr;
        std::vector<TermVariable*> old_params;
        std::vector<uint32_t> kept_indices;
    };

    auto apply_keep_mask = [&](const std::vector<std::vector<bool>>& keep) -> bool {
        std::vector<SlicePlan> plans;
        std::unordered_map<uint32_t, SlicePlan> plan_by_rel;

        for (uint32_t r = 0; r < num_rels; ++r) {
            uint32_t ar = prob.rels[r].arity();
            if (ar == 0) continue;
            std::vector<uint32_t> kept;
            for (uint32_t i = 0; i < ar; ++i) {
                if (keep[r][i]) kept.push_back(i);
            }
            if (kept.size() == ar) continue;
            SlicePlan sp{r, prob.rels[r].fn, prob.rels[r].canonical_params, std::move(kept)};
            plan_by_rel[r] = sp;
            plans.push_back(std::move(sp));
        }

        if (plans.empty()) return false;

        for (const auto& sp : plans) {
            RelSym& rs = prob.rels[sp.rel_id];
            std::vector<Sort*> ns;
            std::vector<TermVariable*> np;
            for (uint32_t idx : sp.kept_indices) {
                ns.push_back(rs.arg_sorts[idx]);
                np.push_back(rs.canonical_params[idx]);
            }
            rs.arg_sorts = std::move(ns);
            rs.canonical_params = std::move(np);
            rs.fn = th.get_or_create_fresh_aux_fun(
                "@sl_" + rs.name, rs.arg_sorts, th.bool_sort(),
                FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            prob.fn_to_rel[rs.fn] = rs.id;
        }

        for (HornClause& c : prob.clauses) {
            if (c.head.has_value()) {
                if (auto it = plan_by_rel.find(c.head->rel_id); it != plan_by_rel.end()) {
                    std::vector<Term*> na;
                    for (uint32_t idx : it->second.kept_indices) na.push_back(c.head->args[idx]);
                    c.head->args = std::move(na);
                }
            }
            for (RelApp& b : c.body) {
                if (auto it = plan_by_rel.find(b.rel_id); it != plan_by_rel.end()) {
                    std::vector<Term*> na;
                    for (uint32_t idx : it->second.kept_indices) na.push_back(b.args[idx]);
                    b.args = std::move(na);
                }
            }
            prob.refresh_clause_vars(c);
        }

        bts.push(std::make_unique<LambdaBackTranslator>(
            [plans = std::move(plans)](Theory& th_bt, const ChcSolution& sol) {
                ChcSolution out = sol;
                for (const auto& sp : plans) {
                    const RelInvariant* ninv = sol.find(sp.rel_id);
                    Term* body = th_bt.false_term();
                    if (ninv && ninv->body) {
                        std::unordered_map<TermVariable*, Term*> subst;
                        for (size_t k = 0; k < sp.kept_indices.size() && k < ninv->params.size(); ++k) {
                            subst[ninv->params[k]] = sp.old_params[sp.kept_indices[k]];
                        }
                        body = substitute_term(th_bt, ninv->body, subst);
                    }
                    out.set(sp.rel_id, sp.old_fn, sp.old_params, body);
                }
                return out;
            },
            [](Theory&, const ChcCounterexample& cex) { return cex; }));
        return true;
    };

    bool changed = apply_keep_mask(needed);

    // Forward unconstrained-argument slicing: drop relation parameters whose least fixpoint
    // cannot depend on the parameter (always a fresh unconstrained variable in defining clauses).
    std::vector<std::vector<bool>> constrained(num_rels);
    for (uint32_t r = 0; r < num_rels; ++r) {
        constrained[r].assign(prob.rels[r].arity(), false);
    }
    bool fprog = true;
    while (fprog) {
        fprog = false;
        for (const HornClause& c : prob.clauses) {
            if (!c.head.has_value()) continue;
            uint32_t h = c.head->rel_id;
            std::unordered_set<TermVariable*> c_vars;
            if (c.constraint && c.constraint != th.true_term()) {
                for (TermVariable* v : c.constraint->free_vars()) c_vars.insert(v);
            }
            for (const RelApp& b : c.body) {
                for (size_t bi = 0; bi < b.args.size(); ++bi) {
                    if (constrained[b.rel_id][bi]) {
                        for (TermVariable* v : b.args[bi]->free_vars()) c_vars.insert(v);
                    }
                }
            }
            std::unordered_map<TermVariable*, uint32_t> head_var_cnt;
            for (Term* ha : c.head->args) {
                for (TermVariable* v : ha->free_vars()) ++head_var_cnt[v];
            }
            for (const auto& [v, cnt] : head_var_cnt) {
                if (cnt >= 2) c_vars.insert(v);
            }
            for (size_t i = 0; i < c.head->args.size(); ++i) {
                if (constrained[h][i]) continue;
                Term* ha = c.head->args[i];
                if (!ha->is_variable() || c_vars.count(ha->as_var())) {
                    constrained[h][i] = true;
                    fprog = true;
                }
            }
        }
    }
    changed |= apply_keep_mask(constrained);
    return changed;
}

// =========================================================================
// Pass: Equation Inliner (non-recursive single-fact functional defs)
// =========================================================================

bool ChcPreprocessor::pass_equation_inliner(ChcProblem& prob, BackTranslatorStack& bts) {
    // Handled cleanly as the special case d == 1 && fact of ClauseInliner with zero local vars!
    return pass_clause_inliner(prob, bts, 1, static_cast<uint32_t>(prob.clauses.size()) + 64);
}

// =========================================================================
// Pass: Clause Inliner (non-recursive relation elimination with exact QF BackTranslator)
// =========================================================================

bool ChcPreprocessor::pass_clause_inliner(ChcProblem& prob, BackTranslatorStack& bts,
                                          uint32_t max_prod, uint32_t max_clauses,
                                          const TimeoutHandler* timeout) {
    if (timeout && timeout->is_termination_requested()) return false;
    Theory& th = *prob.th;
    auto rec_rels = find_recursive_rels(prob);
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    std::vector<std::vector<uint32_t>> def_clauses(num_rels);
    std::vector<uint32_t> use_count(num_rels, 0);
    std::vector<bool> has_self_loop(num_rels, false);
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        if (c.head.has_value()) {
            def_clauses[c.head->rel_id].push_back(ci);
            for (const RelApp& b : c.body) {
                if (b.rel_id == c.head->rel_id) has_self_loop[c.head->rel_id] = true;
            }
        }
        for (const RelApp& b : c.body) ++use_count[b.rel_id];
    }

    // Check whether a defining clause allows quantifier-free BackTranslator image reconstruction.
    struct DefImage {
        std::vector<RelApp> body_apps; // expressed over rel.canonical_params ONLY
        Term* constraint = nullptr;    // expressed over rel.canonical_params ONLY
    };

    auto try_build_qf_image = [&](uint32_t rel_id, const HornClause& dc, DefImage& out) -> bool {
        const auto& params = prob.rels[rel_id].canonical_params;
        std::unordered_set<TermVariable*> fixed(params.begin(), params.end());
        // Freshen dc's variables so they cannot collide with params
        std::unordered_map<TermVariable*, Term*> fresh;
        for (TermVariable* v : dc.vars) {
            fresh[v] = th.create_fresh_term_variable("il", v->sort());
        }
        std::vector<Term*> eqs;
        for (size_t i = 0; i < params.size(); ++i) {
            Term* ha = substitute_term(th, dc.head->args[i], fresh);
            eqs.push_back(th.mk_eq(params[i], ha));
        }
        if (dc.constraint && dc.constraint != th.true_term()) {
            flatten_conjunction(substitute_term(th, dc.constraint, fresh), eqs);
        }
        std::unordered_map<TermVariable*, Term*> elim;
        eliminate_local_eqs(th, fixed, eqs, elim);

        Term* rem_c = simplify_chc_term(th, mk_conj(th, eqs));
        for (TermVariable* fv : rem_c->free_vars()) {
            if (!fixed.count(fv)) return false; // existential variable remained!
        }
        std::vector<RelApp> bapps;
        bapps.reserve(dc.body.size());
        for (const RelApp& b : dc.body) {
            RelApp nb;
            nb.rel_id = b.rel_id;
            nb.args.reserve(b.args.size());
            for (Term* a : b.args) {
                Term* na = simplify_chc_term(th, substitute_term(th, substitute_term(th, a, fresh), elim));
                for (TermVariable* fv : na->free_vars()) {
                    if (!fixed.count(fv)) return false;
                }
                nb.args.push_back(na);
            }
            bapps.push_back(std::move(nb));
        }
        out.body_apps = std::move(bapps);
        out.constraint = rem_c;
        return true;
    };

    // Collect eligible candidates FIRST, sort by cheapest score (d*u, arity), and only run
    // `try_build_qf_image` on top candidates until the first valid one is found (avoids O(R^2 * arity)
    // scans on 100+ relation high-arity CFGs like ssh-simplified!).
    struct InlineCand {
        uint64_t score = 0;
        uint32_t arity = 0;
        uint32_t rel = 0;
    };
    std::vector<InlineCand> cands;
    cands.reserve(num_rels);

    // Map each relation to its first consumer clause (for fast linear 1-in/1-out DAG guard)
    std::vector<uint32_t> single_consumer(num_rels, UINT32_MAX);
    std::vector<uint32_t> occ_in_clauses(num_rels, 0);
    std::vector<bool> multi_occ_clause(num_rels, false);
    std::vector<bool> nonlin_consumer(num_rels, false);
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        if (c.body.empty()) continue;
        std::unordered_map<uint32_t, uint32_t> local_occ;
        for (const RelApp& b : c.body) ++local_occ[b.rel_id];
        for (const auto& [rid, cnt] : local_occ) {
            ++occ_in_clauses[rid];
            if (cnt > 1) multi_occ_clause[rid] = true;
            if (c.body.size() != 1 || cnt > 1) nonlin_consumer[rid] = true;
            if (single_consumer[rid] == UINT32_MAX) single_consumer[rid] = ci;
        }
    }

    for (uint32_t r = 0; r < num_rels; ++r) {
        if (has_self_loop[r]) continue;
        if (use_count[r] == 0) continue;
        uint32_t d = static_cast<uint32_t>(def_clauses[r].size());
        if (d == 0) continue; // handled by ReachabilityChecker
        uint32_t u = use_count[r];
        const bool in_scc = (rec_rels.count(r) != 0);
        const uint32_t ar = static_cast<uint32_t>(prob.rels[r].arity());
        // Inside a multi-node SCC (no direct self-loop), compress strictly linear 1-in/1-out
        // chain links (`A -> r -> B`). For linear CFGs, allow up to arity 128 when combined
        // constraint DAG stays compact so straight-line CFG blocks collapse cleanly!
        if (in_scc) {
            if (d != 1 || u != 1 || nonlin_consumer[r] || ar > 16u) continue;
            if (prob.clauses[def_clauses[r][0]].body.size() != 1) continue;
        } else {
            uint32_t eff_max_prod = (ar <= 16 && prob.clauses.size() <= 64)
                                        ? max_prod
                                        : std::min<uint32_t>(max_prod, 4u);
            if (d > 1 && u > 1 && static_cast<uint64_t>(d) * u > eff_max_prod) continue;
            if (ar > 24 && (d > 2 || u > 2)) continue;
        }
        // Estimate clause growth
        uint64_t est = prob.clauses.size() - d + static_cast<uint64_t>(d) * u;
        if (est > max_clauses) continue;
        if (multi_occ_clause[r] && (d > 1 || in_scc)) continue;

        uint64_t score = static_cast<uint64_t>(d) * u + (in_scc ? 1000ull : 0ull);
        cands.push_back(InlineCand{score, ar, r});
    }

    std::stable_sort(cands.begin(), cands.end(), [](const InlineCand& a, const InlineCand& b) {
        if (a.score != b.score) return a.score < b.score;
        return a.arity < b.arity;
    });

    uint32_t target = UINT32_MAX;
    std::vector<DefImage> target_images;
    for (const InlineCand& ic : cands) {
        if (timeout && timeout->is_termination_requested()) break;
        std::vector<DefImage> imgs;
        bool all_qf = true;
        for (uint32_t dci : def_clauses[ic.rel]) {
            DefImage img;
            if (!try_build_qf_image(ic.rel, prob.clauses[dci], img)) {
                all_qf = false;
                break;
            }
            imgs.push_back(std::move(img));
        }
        if (all_qf) {
            target = ic.rel;
            target_images = std::move(imgs);
            break;
        }
    }

    if (target == UINT32_MAX) return false;

    // Inline `target` into every consumer clause
    struct InlineExpansion {
        uint32_t orig_consumer_cid = 0;
        // Ordered list of (orig_body_slot, prod_cid, prod_body_arity) that were expanded
        struct Step {
            uint32_t orig_body_slot = 0;
            uint32_t prod_cid = 0;
            uint32_t prod_arity = 0;
        };
        std::vector<Step> steps;
    };

    std::unordered_set<uint32_t> def_set(def_clauses[target].begin(), def_clauses[target].end());
    std::vector<HornClause> next_clauses;
    std::vector<InlineExpansion> expansions;

    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (def_set.count(ci)) continue;
        const HornClause& orig = prob.clauses[ci];

        // Find all body slots referencing `target`
        std::vector<uint32_t> target_slots;
        for (uint32_t bi = 0; bi < orig.body.size(); ++bi) {
            if (orig.body[bi].rel_id == target) target_slots.push_back(bi);
        }
        if (target_slots.empty()) {
            next_clauses.push_back(orig);
            expansions.push_back(InlineExpansion{ci, {}});
            continue;
        }

        // Expand each slot over all defining clauses of `target`
        struct WorkItem {
            HornClause clause;
            InlineExpansion exp;
        };
        std::vector<WorkItem> cur_items;
        cur_items.push_back({orig, InlineExpansion{ci, {}}});

        for (size_t si = 0; si < target_slots.size(); ++si) {
            std::vector<WorkItem> next_items;
            for (const WorkItem& wi : cur_items) {
                // Find the FIRST remaining occurrence of `target` in wi.clause.body
                uint32_t slot = UINT32_MAX;
                for (uint32_t bi = 0; bi < wi.clause.body.size(); ++bi) {
                    if (wi.clause.body[bi].rel_id == target) { slot = bi; break; }
                }
                if (slot == UINT32_MAX) continue;

                for (uint32_t dci : def_clauses[target]) {
                    const HornClause& prod = prob.clauses[dci];
                    std::unordered_map<TermVariable*, Term*> fresh;
                    for (TermVariable* v : prod.vars) {
                        fresh[v] = th.create_fresh_term_variable("in", v->sort());
                    }

                    HornClause res;
                    res.head = wi.clause.head;
                    res.name = wi.clause.name;
                    std::vector<Term*> cparts;
                    if (wi.clause.constraint && wi.clause.constraint != th.true_term()) {
                        cparts.push_back(wi.clause.constraint);
                    }
                    if (prod.constraint && prod.constraint != th.true_term()) {
                        cparts.push_back(substitute_term(th, prod.constraint, fresh));
                    }
                    // Equate consumer body args to producer head args
                    const auto& bargs = wi.clause.body[slot].args;
                    const auto& hargs = prod.head->args;
                    for (size_t k = 0; k < bargs.size() && k < hargs.size(); ++k) {
                        cparts.push_back(th.mk_eq(bargs[k], substitute_term(th, hargs[k], fresh)));
                    }
                    // Build body: prefix + producer body + suffix
                    for (uint32_t bi = 0; bi < slot; ++bi) res.body.push_back(wi.clause.body[bi]);
                    for (const RelApp& pb : prod.body) {
                        RelApp npb;
                        npb.rel_id = pb.rel_id;
                        for (Term* pa : pb.args) npb.args.push_back(substitute_term(th, pa, fresh));
                        res.body.push_back(std::move(npb));
                    }
                    for (uint32_t bi = slot + 1; bi < wi.clause.body.size(); ++bi) {
                        res.body.push_back(wi.clause.body[bi]);
                    }
                    // Propagate equalities and decompose ADT constructors immediately on moderate
                    // clauses so infeasible branches (e.g. false = true, Ctor1 = Ctor2) are pruned!
                    std::vector<Term*> flat_c;
                    for (Term* cp : cparts) flatten_conjunction(simplify_chc_term(th, cp), flat_c);
                    if (flat_c.size() <= 48) {
                        std::unordered_set<TermVariable*> empty_fixed;
                        std::unordered_map<TermVariable*, Term*> eq_subst;
                        eliminate_local_eqs(th, empty_fixed, flat_c, eq_subst);
                        res.constraint = simplify_chc_term(th, mk_conj(th, flat_c));
                        if (res.constraint == th.false_term()) continue;
                        if (!eq_subst.empty()) {
                            if (res.head.has_value()) {
                                for (Term*& a : res.head->args) {
                                    a = simplify_chc_term(th, substitute_term(th, a, eq_subst));
                                }
                            }
                            for (RelApp& b : res.body) {
                                for (Term*& a : b.args) {
                                    a = simplify_chc_term(th, substitute_term(th, a, eq_subst));
                                }
                            }
                        }
                    } else {
                        res.constraint = simplify_chc_term(th, mk_conj(th, flat_c));
                        if (res.constraint == th.false_term()) continue;
                    }
                    prob.refresh_clause_vars(res);

                    InlineExpansion nexp = wi.exp;
                    nexp.steps.push_back({target_slots[si], dci, static_cast<uint32_t>(prod.body.size())});
                    next_items.push_back({std::move(res), std::move(nexp)});
                }
            }
            cur_items = std::move(next_items);
        }

        for (auto& wi : cur_items) {
            next_clauses.push_back(std::move(wi.clause));
            expansions.push_back(std::move(wi.exp));
        }
    }

    RelSym target_sym = prob.rels[target];
    std::vector<RelSym> all_rels_snap = prob.rels;

    prob.clauses = std::move(next_clauses);
    reindex_clauses(prob);

    bts.push(std::make_unique<LambdaBackTranslator>(
        [target_sym, imgs = std::move(target_images), rels_snap = std::move(all_rels_snap)](
            Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            ChcProblem dummy(th_bt);
            dummy.rels = rels_snap;
            std::vector<Term*> disj;
            for (const auto& img : imgs) {
                std::vector<Term*> conj;
                if (img.constraint && img.constraint != th_bt.true_term()) {
                    conj.push_back(img.constraint);
                }
                for (const RelApp& ba : img.body_apps) {
                    conj.push_back(sol.substitute_app(th_bt, dummy, ba));
                }
                disj.push_back(simplify_chc_term(th_bt, mk_conj(th_bt, conj)));
            }
            Term* inv = simplify_chc_term(th_bt, mk_disj(th_bt, disj));
            out.set(target_sym.id, target_sym.fn, target_sym.canonical_params, inv);
            return out;
        },
        [exps = std::move(expansions)](Theory&, const ChcCounterexample& cex) {
            if (!cex.valid) return cex;
            ChcCounterexample out = cex;
            const size_t orig_nodes = out.nodes.size();
            for (size_t ni = 0; ni < orig_nodes; ++ni) {
                uint32_t new_cid = out.nodes[ni].clause_id;
                if (new_cid >= exps.size()) continue;
                const auto& exp = exps[new_cid];
                out.nodes[ni].clause_id = exp.orig_consumer_cid;
                if (exp.steps.empty()) continue;

                // Reconstruct consumer children by extracting each producer's slice of children.
                std::vector<uint32_t> flat_children = out.nodes[ni].children;
                std::vector<uint32_t> orig_children;
                size_t pos = 0;
                uint32_t orig_slot = 0;
                size_t step_idx = 0;
                while (pos < flat_children.size() || step_idx < exp.steps.size()) {
                    if (step_idx < exp.steps.size() && orig_slot == exp.steps[step_idx].orig_body_slot) {
                        const auto& st = exp.steps[step_idx++];
                        CexNode pnode;
                        pnode.id = static_cast<uint32_t>(out.nodes.size());
                        pnode.clause_id = st.prod_cid;
                        for (uint32_t k = 0; k < st.prod_arity && pos < flat_children.size(); ++k) {
                            pnode.children.push_back(flat_children[pos++]);
                        }
                        uint32_t pid = pnode.id;
                        out.nodes.push_back(std::move(pnode));
                        orig_children.push_back(pid);
                        ++orig_slot;
                    } else if (pos < flat_children.size()) {
                        orig_children.push_back(flat_children[pos++]);
                        ++orig_slot;
                    } else {
                        break;
                    }
                }
                out.nodes[ni].children = std::move(orig_children);
            }
            return out;
        }));
    return true;
}

// =========================================================================
// Pass: Partial Constraint Evaluator (prune UNSAT clause constraints)
// =========================================================================

bool ChcPreprocessor::pass_partial_constraint_eval(ChcProblem& prob, BackTranslatorStack& bts,
                                                   const TimeoutHandler* timeout,
                                                   const std::string& sat_solver) {
    if (prob.clauses.size() > 256) return false;
    Theory& th = *prob.th;
    const bool pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals() && !prob.has_datatypes();

    std::vector<HornClause> kept;
    std::vector<uint32_t> n2o;
    bool changed = false;

    uint32_t stopped_at = static_cast<uint32_t>(prob.clauses.size());
    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        if (timeout && timeout->is_termination_requested()) {
            stopped_at = ci;
            break;
        }
        const HornClause& c = prob.clauses[ci];
        bool unsat = false;
        if (c.constraint && c.constraint != th.true_term() && !term_contains_quantifier(c.constraint)) {
            ChcWorkerSolver w(th, pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard,
                              50, timeout, sat_solver);
            w.assert_formula(c.constraint);
            if (w.check_sat() == LBool::UNSAT) unsat = true;
        }
        if (unsat) {
            changed = true;
        } else {
            n2o.push_back(ci);
            kept.push_back(c);
        }
    }

    if (!changed) return false;
    for (uint32_t ci = stopped_at; ci < prob.clauses.size(); ++ci) {
        n2o.push_back(ci);
        kept.push_back(prob.clauses[ci]);
    }
    prob.clauses = std::move(kept);
    reindex_clauses(prob);
    bts.push(make_clause_remap_bt(std::move(n2o)));
    return true;
}

// =========================================================================
// Pass (Phase 4): Unique Constructor Expander (tuples / records / single-ctor ADTs)
// =========================================================================

bool ChcPreprocessor::pass_unique_ctor_expander(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    auto is_unique_ctor_dt = [](Sort* s) -> bool {
        if (!s) return false;
        Sort* rs = s->real_sort();
        if (!rs->is_datatype_sort()) return false;
        const auto& ctors = rs->symbol()->dt_constructors();
        if (ctors.size() != 1) return false;
        // Skip recursive single-constructor datatypes (impossible in well-founded ADTs, safety guard)
        for (Sort* ss : ctors[0].selector_sorts) {
            if (ss->real_sort()->symbol() == rs->symbol()) return false;
        }
        return true;
    };

    struct ExpandRelPlan {
        uint32_t rel_id = 0;
        FunctionSymbol* old_fn = nullptr;
        std::vector<TermVariable*> old_params;
        struct SlotMap {
            uint32_t orig_idx = 0;
            bool expanded = false;
            std::vector<FunctionSymbol*> sel_syms; // non-empty if expanded
            uint32_t new_start = 0;
            uint32_t new_count = 1;
        };
        std::vector<SlotMap> slots;
    };

    std::vector<ExpandRelPlan> plans;
    std::unordered_map<uint32_t, ExpandRelPlan> plan_by_rel;

    for (uint32_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        bool any = false;
        for (Sort* s : rs.arg_sorts) {
            if (is_unique_ctor_dt(s)) { any = true; break; }
        }
        if (!any) continue;

        ExpandRelPlan plan;
        plan.rel_id = r;
        plan.old_fn = rs.fn;
        plan.old_params = rs.canonical_params;
        uint32_t cur_new = 0;
        for (uint32_t i = 0; i < rs.arg_sorts.size(); ++i) {
            ExpandRelPlan::SlotMap sm;
            sm.orig_idx = i;
            sm.new_start = cur_new;
            Sort* s = rs.arg_sorts[i]->real_sort();
            if (is_unique_ctor_dt(s)) {
                sm.expanded = true;
                SortSymbol* dsym = s->symbol();
                const auto& ctor = dsym->dt_constructors()[0];
                for (size_t si = 0; si < ctor.selectors.size(); ++si) {
                    sm.sel_syms.push_back(th.instantiate_dt_selector(dsym, 0, si, s->args()));
                }
                sm.new_count = static_cast<uint32_t>(sm.sel_syms.size());
            } else {
                sm.expanded = false;
                sm.new_count = 1;
            }
            cur_new += sm.new_count;
            plan.slots.push_back(std::move(sm));
        }
        plan_by_rel[r] = plan;
        plans.push_back(std::move(plan));
    }

    if (plans.empty()) return false;

    for (const auto& plan : plans) {
        RelSym& rs = prob.rels[plan.rel_id];
        std::vector<Sort*> ns;
        std::vector<TermVariable*> np;
        for (const auto& sm : plan.slots) {
            if (!sm.expanded) {
                ns.push_back(rs.arg_sorts[sm.orig_idx]);
                np.push_back(rs.canonical_params[sm.orig_idx]);
            } else {
                for (FunctionSymbol* sel : sm.sel_syms) {
                    Sort* ss = sel->return_sort();
                    ns.push_back(ss);
                    np.push_back(th.create_fresh_term_variable("fld", ss));
                }
            }
        }
        rs.arg_sorts = std::move(ns);
        rs.canonical_params = std::move(np);
        rs.fn = th.get_or_create_fresh_aux_fun(
            "@dt_" + rs.name, rs.arg_sorts, th.bool_sort(),
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        prob.fn_to_rel[rs.fn] = rs.id;
    }

    auto rewrite_app = [&](RelApp& app) {
        auto it = plan_by_rel.find(app.rel_id);
        if (it == plan_by_rel.end()) return;
        std::vector<Term*> na;
        for (const auto& sm : it->second.slots) {
            Term* orig_arg = app.args[sm.orig_idx];
            if (!sm.expanded) {
                na.push_back(orig_arg);
            } else {
                for (FunctionSymbol* sel : sm.sel_syms) {
                    na.push_back(simplify_chc_term(th, th.term(sel, orig_arg)));
                }
            }
        }
        app.args = std::move(na);
    };

    for (HornClause& c : prob.clauses) {
        if (c.head.has_value()) rewrite_app(*c.head);
        for (RelApp& b : c.body) rewrite_app(b);

        // Also unpack unique-ctor clause variables v into (Ctor v_0 ... v_{m-1}) to eliminate selectors!
        std::unordered_map<TermVariable*, Term*> var_unpack;
        for (TermVariable* v : c.vars) {
            if (is_unique_ctor_dt(v->sort())) {
                Sort* rs = v->sort()->real_sort();
                SortSymbol* dsym = rs->symbol();
                FunctionSymbol* ctor_f = th.instantiate_dt_constructor(dsym, 0, rs->args());
                std::vector<Term*> flds;
                for (Sort* ps : ctor_f->param_sorts()) {
                    flds.push_back(th.create_fresh_term_variable("u", ps));
                }
                var_unpack[v] = th.term(ctor_f, flds);
            }
        }
        if (!var_unpack.empty()) {
            if (c.head.has_value()) {
                for (Term*& a : c.head->args) a = simplify_chc_term(th, substitute_term(th, a, var_unpack));
            }
            for (RelApp& b : c.body) {
                for (Term*& a : b.args) a = simplify_chc_term(th, substitute_term(th, a, var_unpack));
            }
            c.constraint = simplify_chc_term(th, substitute_term(th, c.constraint, var_unpack));
            // Also decompose (= (Ctor a1..ak) (Ctor b1..bk)) into (and (= a1 b1) ... (= ak bk))!
            c.constraint = transform_term(th, c.constraint, [&](Term* cur) -> Term* {
                if (!cur->is_application() || cur->as_app()->function()->name() != smtlib::EQUALS ||
                    cur->as_app()->num_params() != 2) return cur;
                Term* l = cur->as_app()->param(0);
                Term* r = cur->as_app()->param(1);
                if (l->is_application() && r->is_application() &&
                    l->as_app()->function()->is_constructor() &&
                    l->as_app()->function() == r->as_app()->function()) {
                    std::vector<Term*> eqs;
                    for (size_t k = 0; k < l->as_app()->num_params(); ++k) {
                        eqs.push_back(th.mk_eq(l->as_app()->param(k), r->as_app()->param(k)));
                    }
                    return mk_conj(th, eqs);
                }
                return cur;
            });
            c.constraint = simplify_chc_term(th, c.constraint);
        }
        prob.refresh_clause_vars(c);
    }

    bts.push(std::make_unique<LambdaBackTranslator>(
        [plans = std::move(plans)](Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            for (const auto& plan : plans) {
                const RelInvariant* ninv = sol.find(plan.rel_id);
                Term* body = th_bt.false_term();
                if (ninv && ninv->body) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    for (const auto& sm : plan.slots) {
                        if (!sm.expanded) {
                            if (sm.new_start < ninv->params.size()) {
                                subst[ninv->params[sm.new_start]] = plan.old_params[sm.orig_idx];
                            }
                        } else {
                            for (uint32_t k = 0; k < sm.new_count; ++k) {
                                uint32_t nidx = sm.new_start + k;
                                if (nidx < ninv->params.size()) {
                                    subst[ninv->params[nidx]] =
                                        th_bt.term(sm.sel_syms[k], plan.old_params[sm.orig_idx]);
                                }
                            }
                        }
                    }
                    body = simplify_chc_term(th_bt, substitute_term(th_bt, ninv->body, subst));
                }
                out.set(plan.rel_id, plan.old_fn, plan.old_params, body);
            }
            return out;
        },
        [](Theory&, const ChcCounterexample& cex) { return cex; }));
    return true;
}

// =========================================================================
// Pass (Phase 4): Multi-Constructor ADT Argument Expander
// =========================================================================

bool ChcPreprocessor::pass_ctor_arg_expander(ChcProblem& prob, BackTranslatorStack& bts,
                                             bool allow_recursive) {
    Theory& th = *prob.th;
    if (prob.clauses.size() > 64) return false;

    // Collect ADT sorts that use `_size` anywhere in the problem (avoid disrupting `_size` proofs)
    std::unordered_set<const Sort*> sized_dt_sorts;
    for (const HornClause& c : prob.clauses) {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk{c.constraint};
        if (c.head.has_value()) for (Term* a : c.head->args) stk.push_back(a);
        for (const RelApp& b : c.body) for (Term* a : b.args) stk.push_back(a);
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                auto* app = t->as_app();
                if (app->function()->name() == "_size" && app->num_params() == 1) {
                    sized_dt_sorts.insert(app->param(0)->sort()->real_sort());
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
    }

    // Pick ONE best (rel_id, arg_slot) candidate to expand per call.
    uint32_t target_rel = UINT32_MAX;
    uint32_t target_slot = UINT32_MAX;
    Sort* target_sort = nullptr;
    size_t best_est_clauses = SIZE_MAX;

    for (uint32_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        for (uint32_t si = 0; si < rs.arity(); ++si) {
            Sort* s = rs.arg_sorts[si]->real_sort();
            if (!s->is_datatype_sort()) continue;
            if (sized_dt_sorts.count(s)) continue;
            const auto& ctors = s->symbol()->dt_constructors();
            const size_t k = ctors.size();
            if (k < 2 || k > 4) continue;

            bool is_rec = is_recursive_dt_sort(s);
            if (is_rec && !allow_recursive) continue;
            if (is_rec && prob.clauses.size() > 32) continue;

            bool has_concrete_ctor = false;
            bool has_occurrence = false;
            bool too_heavy = false;
            size_t est_clauses = 0;
            for (const HornClause& c : prob.clauses) {
                std::unordered_set<TermVariable*> distinct_uninst_vars;
                uint32_t non_var_uninst = 0;
                auto inspect_app = [&](const RelApp& app) {
                    if (app.rel_id != r) return;
                    has_occurrence = true;
                    Term* arg = app.args[si];
                    if (arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        has_concrete_ctor = true;
                    } else if (arg->is_variable()) {
                        distinct_uninst_vars.insert(arg->as_var());
                    } else {
                        ++non_var_uninst;
                    }
                };
                if (c.head.has_value()) inspect_app(*c.head);
                for (const RelApp& b : c.body) inspect_app(b);
                uint32_t splits = static_cast<uint32_t>(distinct_uninst_vars.size()) + non_var_uninst;
                if (splits > 2 || (k > 2 && splits > 1)) {
                    too_heavy = true;
                    break;
                }
                size_t mult = 1;
                for (uint32_t p = 0; p < splits; ++p) mult *= k;
                est_clauses += mult;
                if (est_clauses > 96) {
                    too_heavy = true;
                    break;
                }
            }
            if (too_heavy || !has_occurrence) continue;
            if (is_rec && !has_concrete_ctor) continue;

            size_t score = est_clauses + (is_rec ? 1000 : 0);
            if (score < best_est_clauses) {
                best_est_clauses = score;
                target_rel = r;
                target_slot = si;
                target_sort = s;
            }
        }
    }

    if (target_rel == UINT32_MAX || !target_sort) return false;

    const RelSym old_sym = prob.rels[target_rel];
    SortSymbol* dsym = target_sort->symbol();
    const auto& ctors = dsym->dt_constructors();
    const size_t k = ctors.size();

    struct BranchRelInfo {
        uint32_t rel_id = 0;
        FunctionSymbol* ctor_fn = nullptr;
        FunctionSymbol* tester_fn = nullptr;
        std::vector<FunctionSymbol*> sel_fns;
        std::vector<Sort*> field_sorts;
    };
    std::vector<BranchRelInfo> branches(k);
    for (size_t ci = 0; ci < k; ++ci) {
        auto& br = branches[ci];
        br.ctor_fn = th.instantiate_dt_constructor(dsym, ci, target_sort->args());
        br.tester_fn = th.instantiate_dt_tester(dsym, ctors[ci].name, target_sort);
        std::vector<Sort*> new_sorts;
        for (uint32_t i = 0; i < target_slot; ++i) new_sorts.push_back(old_sym.arg_sorts[i]);
        for (size_t fi = 0; fi < ctors[ci].selectors.size(); ++fi) {
            FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, fi, target_sort->args());
            br.sel_fns.push_back(sel);
            br.field_sorts.push_back(sel->return_sort());
            new_sorts.push_back(sel->return_sort());
        }
        for (uint32_t i = target_slot + 1; i < old_sym.arity(); ++i) {
            new_sorts.push_back(old_sym.arg_sorts[i]);
        }
        br.rel_id = prob.add_fresh_rel("@ce_" + old_sym.name + "_" + std::string(ctors[ci].name), new_sorts);
    }

    auto splice_args = [&](const std::vector<Term*>& orig_args,
                           const std::vector<Term*>& field_args) -> std::vector<Term*> {
        std::vector<Term*> out;
        out.reserve(orig_args.size() - 1 + field_args.size());
        for (uint32_t i = 0; i < target_slot; ++i) out.push_back(orig_args[i]);
        for (Term* fa : field_args) out.push_back(fa);
        for (uint32_t i = target_slot + 1; i < orig_args.size(); ++i) out.push_back(orig_args[i]);
        return out;
    };

    std::vector<HornClause> next_clauses;
    std::vector<uint32_t> n2o;

    for (uint32_t cid = 0; cid < prob.clauses.size(); ++cid) {
        std::vector<HornClause> work{prob.clauses[cid]};
        while (!work.empty()) {
            HornClause cur = std::move(work.back());
            work.pop_back();

            int occ_pos = -2; // -1 = head, >= 0 = body index, -2 = none
            bool occ_is_ctor = false;
            auto consider = [&](int pos, const RelApp& app) {
                if (app.rel_id != target_rel) return;
                bool is_c = app.args[target_slot]->is_application() &&
                            app.args[target_slot]->as_app()->function()->is_constructor();
                if (occ_pos == -2 || (is_c && !occ_is_ctor)) {
                    occ_pos = pos;
                    occ_is_ctor = is_c;
                }
            };
            if (cur.head.has_value()) consider(-1, *cur.head);
            for (size_t bi = 0; bi < cur.body.size(); ++bi) consider(static_cast<int>(bi), cur.body[bi]);

            if (occ_pos == -2) {
                if (cur.constraint != th.false_term()) {
                    prob.refresh_clause_vars(cur);
                    next_clauses.push_back(std::move(cur));
                    n2o.push_back(cid);
                }
                continue;
            }

            RelApp& occ = (occ_pos == -1) ? *cur.head : cur.body[static_cast<size_t>(occ_pos)];
            Term* arg = occ.args[target_slot];

            if (occ_is_ctor) {
                size_t ci = find_ctor_index(target_sort, arg->as_app()->function());
                if (ci == SIZE_MAX) continue;
                std::vector<Term*> fargs(arg->as_app()->parameters().begin(),
                                         arg->as_app()->parameters().end());
                occ.rel_id = branches[ci].rel_id;
                occ.args = splice_args(occ.args, fargs);
                work.push_back(std::move(cur));
                continue;
            }

            for (size_t ci = 0; ci < k; ++ci) {
                HornClause br_c = cur;
                std::vector<Term*> fvars;
                fvars.reserve(branches[ci].field_sorts.size());
                for (Sort* fs : branches[ci].field_sorts) {
                    fvars.push_back(th.create_fresh_term_variable("cf", fs));
                }
                Term* ctor_t = th.term(branches[ci].ctor_fn, fvars);
                RelApp& br_occ = (occ_pos == -1) ? *br_c.head : br_c.body[static_cast<size_t>(occ_pos)];
                br_occ.rel_id = branches[ci].rel_id;
                br_occ.args = splice_args(br_occ.args, fvars);

                if (arg->is_variable()) {
                    std::unordered_map<TermVariable*, Term*> subst{{arg->as_var(), ctor_t}};
                    if (br_c.head.has_value()) {
                        for (Term*& a : br_c.head->args) a = simplify_chc_term(th, substitute_term(th, a, subst));
                    }
                    for (RelApp& b : br_c.body) {
                        for (Term*& a : b.args) a = simplify_chc_term(th, substitute_term(th, a, subst));
                    }
                    br_c.constraint = simplify_chc_term(th, substitute_term(th, br_c.constraint, subst));
                } else {
                    br_c.constraint = simplify_chc_term(th, th.mk_and(br_c.constraint, th.mk_eq(arg, ctor_t)));
                }
                if (br_c.constraint != th.false_term()) {
                    work.push_back(std::move(br_c));
                }
            }
        }
    }

    prob.clauses = std::move(next_clauses);
    reindex_clauses(prob);

    bts.push(std::make_unique<LambdaBackTranslator>(
        [old_sym, target_slot, branches = std::move(branches)](Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            TermVariable* dt_param = old_sym.canonical_params[target_slot];
            auto build_branch_body = [&](size_t ci) -> Term* {
                const auto& br = branches[ci];
                const RelInvariant* ninv = sol.find(br.rel_id);
                if (!ninv || !ninv->body) return th_bt.false_term();
                std::unordered_map<TermVariable*, Term*> subst;
                size_t npos = 0;
                for (uint32_t i = 0; i < target_slot && npos < ninv->params.size(); ++i, ++npos) {
                    subst[ninv->params[npos]] = old_sym.canonical_params[i];
                }
                for (FunctionSymbol* sel : br.sel_fns) {
                    if (npos < ninv->params.size()) {
                        subst[ninv->params[npos++]] = th_bt.term(sel, dt_param);
                    }
                }
                for (uint32_t i = target_slot + 1; i < old_sym.arity() && npos < ninv->params.size(); ++i, ++npos) {
                    subst[ninv->params[npos]] = old_sym.canonical_params[i];
                }
                return simplify_chc_term(th_bt, substitute_term(th_bt, ninv->body, subst));
            };

            Term* acc = build_branch_body(branches.size() - 1);
            for (size_t ci = branches.size() - 1; ci-- > 0;) {
                Term* tst = th_bt.term(branches[ci].tester_fn, dt_param);
                acc = th_bt.mk_ite(tst, build_branch_body(ci), acc);
            }
            out.set(old_sym.id, old_sym.fn, old_sym.canonical_params, simplify_chc_term(th_bt, acc));
            return out;
        },
        [n2o = std::move(n2o)](Theory&, const ChcCounterexample& cex) {
            if (!cex.valid) return cex;
            ChcCounterexample out = cex;
            for (CexNode& n : out.nodes) {
                if (n.clause_id < n2o.size()) n.clause_id = n2o[n.clause_id];
            }
            return out;
        }));
    return true;
}

// =========================================================================
// Pass (Phase 4): Size Argument Extender (for recursive ADTs using `_size`)
// =========================================================================

bool ChcPreprocessor::pass_size_argument_extender(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    // Detect whether any clause uses `_size`
    bool uses_size = false;
    for (const HornClause& c : prob.clauses) {
        std::vector<const Term*> stk{c.constraint};
        std::unordered_set<const Term*> vis;
        while (!stk.empty() && !uses_size) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                if (t->as_app()->function()->name() == "_size") { uses_size = true; break; }
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
        if (uses_size) break;
    }
    if (!uses_size) return false;

    struct SizePlan {
        uint32_t rel_id = 0;
        FunctionSymbol* old_fn = nullptr;
        std::vector<TermVariable*> old_params;
        // (orig_dt_arg_idx, new_size_param_idx)
        std::vector<std::pair<uint32_t, uint32_t>> size_slots;
    };
    std::vector<SizePlan> plans;
    std::unordered_map<uint32_t, SizePlan> plan_by_rel;
    Sort* int_s = th.int_sort();

    for (uint32_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        SizePlan sp;
        sp.rel_id = r;
        sp.old_fn = rs.fn;
        sp.old_params = rs.canonical_params;
        uint32_t next_idx = rs.arity();
        for (uint32_t i = 0; i < rs.arity(); ++i) {
            if (rs.arg_sorts[i]->real_sort()->is_datatype_sort()) {
                sp.size_slots.emplace_back(i, next_idx++);
            }
        }
        if (sp.size_slots.empty()) continue;
        plan_by_rel[r] = sp;
        plans.push_back(std::move(sp));
    }
    if (plans.empty()) return false;

    for (const auto& sp : plans) {
        RelSym& rs = prob.rels[sp.rel_id];
        for (size_t k = 0; k < sp.size_slots.size(); ++k) {
            rs.arg_sorts.push_back(int_s);
            rs.canonical_params.push_back(th.create_fresh_term_variable("sz", int_s));
        }
        rs.fn = th.get_or_create_fresh_aux_fun(
            "@sz_" + rs.name, rs.arg_sorts, th.bool_sort(),
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        prob.fn_to_rel[rs.fn] = rs.id;
    }

    auto mk_size_expr = [&](Term* dt_term, std::vector<Term*>& axioms) -> Term* {
        // Unfold immediate constructors into exact linear sum over `_size` of recursive args!
        std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
            if (t->is_application() && t->as_app()->function()->is_constructor()) {
                Sort* i2[2] = {int_s, int_s};
                FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
                Term* sum = th.numeral(1, int_s);
                for (Term* p : t->as_app()->parameters()) {
                    if (p->sort()->real_sort()->is_datatype_sort()) {
                        sum = th.term(plus_f, sum, go(p));
                    }
                }
                return sum;
            }
            Term* arr[1] = {t};
            Term* sz = th.term("_size", arr);
            Sort* i2[2] = {int_s, int_s};
            axioms.push_back(th.term(th.get_function(smtlib::GEQ, i2), sz, th.numeral(1, int_s)));
            return sz;
        };
        return go(dt_term);
    };

    for (HornClause& c : prob.clauses) {
        std::vector<Term*> extra_axioms;
        auto extend_app = [&](RelApp& app) {
            auto it = plan_by_rel.find(app.rel_id);
            if (it == plan_by_rel.end()) return;
            for (const auto& [dt_idx, _] : it->second.size_slots) {
                app.args.push_back(mk_size_expr(app.args[dt_idx], extra_axioms));
            }
        };
        if (c.head.has_value()) extend_app(*c.head);
        for (RelApp& b : c.body) extend_app(b);

        // Replace `_size(v)` with fresh Int vars when same `_size(x)` occurs in args & constraint!
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sz_to_var;
        auto collect_sz = [&](Term* root) {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> stk{root};
            while (!stk.empty()) {
                Term* t = stk.back();
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_application()) {
                    if (t->as_app()->function()->name() == "_size" && t->as_app()->num_params() == 1) {
                        if (!sz_to_var.count(t)) {
                            TermVariable* sv = th.create_fresh_term_variable("szv", int_s);
                            sz_to_var[t] = sv;
                            Sort* i2[2] = {int_s, int_s};
                            extra_axioms.push_back(th.term(th.get_function(smtlib::GEQ, i2), sv, th.numeral(1, int_s)));
                        }
                    }
                    for (Term* p : t->as_app()->parameters()) stk.push_back(p);
                }
            }
        };
        if (c.head.has_value()) for (Term* a : c.head->args) collect_sz(a);
        for (const RelApp& b : c.body) for (Term* a : b.args) collect_sz(a);
        collect_sz(c.constraint);

        if (!sz_to_var.empty()) {
            // Link size variables for constructor terms:
            //  1) If a key is `_size((Ctor a1..ak))`, assert `szv = 1 + sum(_size(a_i))`.
            //  2) If a conjunct is `(= x (Ctor a1..ak))` (or reversed) and `_size(x)` is tracked,
            //     assert `szv(x) = 1 + sum(mk_size_expr(a_i))`!
            std::vector<Term*> conjs_for_sz;
            flatten_conjunction(c.constraint, conjs_for_sz);
            for (Term* cj : conjs_for_sz) {
                if (!cj || !cj->is_application() ||
                    cj->as_app()->function()->name() != smtlib::EQUALS ||
                    cj->as_app()->num_params() != 2) {
                    continue;
                }
                Term* lhs = cj->as_app()->param(0);
                Term* rhs = cj->as_app()->param(1);
                Term* var_side = nullptr;
                Term* ctor_side = nullptr;
                if (rhs->is_application() && rhs->as_app()->function()->is_constructor()) {
                    var_side = lhs;
                    ctor_side = rhs;
                } else if (lhs->is_application() && lhs->as_app()->function()->is_constructor()) {
                    var_side = rhs;
                    ctor_side = lhs;
                }
                if (var_side && ctor_side && var_side->sort()->real_sort()->is_datatype_sort()) {
                    Term* arr[1] = {var_side};
                    Term* sx = th.term("_size", arr);
                    if (sz_to_var.count(sx)) {
                        Term* csize = mk_size_expr(ctor_side, extra_axioms);
                        collect_sz(csize);
                        extra_axioms.push_back(th.mk_eq(sx, csize));
                    }
                }
            }
            // Also emit direct constructor-size links for any `_size((Ctor ...))` already collected.
            std::vector<Term*> sz_keys;
            sz_keys.reserve(sz_to_var.size());
            for (const auto& [k, _] : sz_to_var) sz_keys.push_back(k);
            for (Term* sk : sz_keys) {
                Term* arg = sk->as_app()->param(0);
                if (arg->is_application() && arg->as_app()->function()->is_constructor()) {
                    Term* csize = mk_size_expr(arg, extra_axioms);
                    collect_sz(csize);
                    extra_axioms.push_back(th.mk_eq(sk, csize));
                }
            }

            if (c.head.has_value()) {
                for (Term*& a : c.head->args) a = substitute_terms_map(th, a, sz_to_var);
            }
            for (RelApp& b : c.body) {
                for (Term*& a : b.args) a = substitute_terms_map(th, a, sz_to_var);
            }
            c.constraint = substitute_terms_map(th, c.constraint, sz_to_var);
            for (Term*& ax : extra_axioms) ax = substitute_terms_map(th, ax, sz_to_var);
        }

        if (!extra_axioms.empty()) {
            extra_axioms.push_back(c.constraint);
            c.constraint = simplify_chc_term(th, mk_conj(th, extra_axioms));
        }
        prob.refresh_clause_vars(c);
    }

    bts.push(std::make_unique<LambdaBackTranslator>(
        [plans = std::move(plans)](Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            for (const auto& sp : plans) {
                const RelInvariant* ninv = sol.find(sp.rel_id);
                Term* body = th_bt.false_term();
                if (ninv && ninv->body) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    for (size_t i = 0; i < sp.old_params.size() && i < ninv->params.size(); ++i) {
                        subst[ninv->params[i]] = sp.old_params[i];
                    }
                    for (const auto& [dt_idx, sz_idx] : sp.size_slots) {
                        if (sz_idx < ninv->params.size()) {
                            Term* arg[1] = {sp.old_params[dt_idx]};
                            subst[ninv->params[sz_idx]] = th_bt.term("_size", arg);
                        }
                    }
                    body = simplify_chc_term(th_bt, substitute_term(th_bt, ninv->body, subst));
                }
                out.set(sp.rel_id, sp.old_fn, sp.old_params, body);
            }
            return out;
        },
        [](Theory&, const ChcCounterexample& cex) { return cex; }));
    return true;
}

// =========================================================================
// Pass (Phase 4): Ctor Type Extender (integer tag for multi-ctor ADTs)
// =========================================================================

bool ChcPreprocessor::pass_ctor_type_extender(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    Sort* int_s = th.int_sort();
    struct TagPlan {
        uint32_t rel_id = 0;
        FunctionSymbol* old_fn = nullptr;
        std::vector<TermVariable*> old_params;
        struct Slot {
            uint32_t dt_idx = 0;
            uint32_t tag_idx = 0;
            Sort* dt_sort = nullptr;
        };
        std::vector<Slot> slots;
    };
    std::vector<TagPlan> plans;
    std::unordered_map<uint32_t, TagPlan> plan_by_rel;

    for (uint32_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        TagPlan tp;
        tp.rel_id = r;
        tp.old_fn = rs.fn;
        tp.old_params = rs.canonical_params;
        uint32_t next_idx = rs.arity();
        for (uint32_t i = 0; i < rs.arity(); ++i) {
            Sort* s = rs.arg_sorts[i]->real_sort();
            if (s->is_datatype_sort() && s->symbol()->dt_constructors().size() >= 2) {
                tp.slots.push_back({i, next_idx++, s});
            }
        }
        if (tp.slots.empty()) continue;
        plan_by_rel[r] = tp;
        plans.push_back(std::move(tp));
    }
    if (plans.empty()) return false;

    for (const auto& tp : plans) {
        RelSym& rs = prob.rels[tp.rel_id];
        for (size_t k = 0; k < tp.slots.size(); ++k) {
            rs.arg_sorts.push_back(int_s);
            rs.canonical_params.push_back(th.create_fresh_term_variable("tag", int_s));
        }
        rs.fn = th.get_or_create_fresh_aux_fun(
            "@tg_" + rs.name, rs.arg_sorts, th.bool_sort(),
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        prob.fn_to_rel[rs.fn] = rs.id;
    }

    auto mk_tag_expr = [&](Term* x, Sort* dt_sort) -> Term* {
        SortSymbol* dsym = dt_sort->symbol();
        const auto& ctors = dsym->dt_constructors();
        if (x->is_application() && x->as_app()->function()->is_constructor()) {
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == x->as_app()->function()->name()) {
                    return th.numeral(static_cast<int64_t>(ci), int_s);
                }
            }
        }
        Term* acc = th.numeral(static_cast<int64_t>(ctors.size() - 1), int_s);
        for (size_t ci = ctors.size() - 1; ci-- > 0;) {
            FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ctors[ci].name, dt_sort);
            acc = th.mk_ite(th.term(tester, x), th.numeral(static_cast<int64_t>(ci), int_s), acc);
        }
        return acc;
    };

    for (HornClause& c : prob.clauses) {
        auto extend_app = [&](RelApp& app) {
            auto it = plan_by_rel.find(app.rel_id);
            if (it == plan_by_rel.end()) return;
            for (const auto& sl : it->second.slots) {
                app.args.push_back(mk_tag_expr(app.args[sl.dt_idx], sl.dt_sort));
            }
        };
        if (c.head.has_value()) extend_app(*c.head);
        for (RelApp& b : c.body) extend_app(b);
        prob.refresh_clause_vars(c);
    }

    bts.push(std::make_unique<LambdaBackTranslator>(
        [plans = std::move(plans)](Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            Sort* is_bt = th_bt.int_sort();
            for (const auto& tp : plans) {
                const RelInvariant* ninv = sol.find(tp.rel_id);
                Term* body = th_bt.false_term();
                if (ninv && ninv->body) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    for (size_t i = 0; i < tp.old_params.size() && i < ninv->params.size(); ++i) {
                        subst[ninv->params[i]] = tp.old_params[i];
                    }
                    for (const auto& sl : tp.slots) {
                        if (sl.tag_idx < ninv->params.size()) {
                            SortSymbol* dsym = sl.dt_sort->symbol();
                            const auto& ctors = dsym->dt_constructors();
                            Term* acc = th_bt.numeral(static_cast<int64_t>(ctors.size() - 1), is_bt);
                            for (size_t ci = ctors.size() - 1; ci-- > 0;) {
                                FunctionSymbol* tester = th_bt.instantiate_dt_tester(
                                    dsym, ctors[ci].name, sl.dt_sort);
                                acc = th_bt.mk_ite(th_bt.term(tester, tp.old_params[sl.dt_idx]),
                                                   th_bt.numeral(static_cast<int64_t>(ci), is_bt), acc);
                            }
                            subst[ninv->params[sl.tag_idx]] = acc;
                        }
                    }
                    body = simplify_chc_term(th_bt, substitute_term(th_bt, ninv->body, subst));
                }
                out.set(tp.rel_id, tp.old_fn, tp.old_params, body);
            }
            return out;
        },
        [](Theory&, const ChcCounterexample& cex) { return cex; }));
    return true;
}

// =========================================================================
// Pass (Phase 4): Array Splitter (augment tracked constant array cells)
// =========================================================================

bool ChcPreprocessor::pass_array_splitter(ChcProblem& prob, BackTranslatorStack& bts) {
    Theory& th = *prob.th;
    if (!prob.has_arrays()) return false;

    // Collect constant indices used in `select` / `store` per array sort.
    std::unordered_map<Sort*, std::vector<Term*>> const_indices_by_sort;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_nodes;
    auto scan_term = [&](Term* root) {
        std::vector<Term*> stk{root};
        while (!stk.empty()) {
            Term* t = stk.back();
            stk.pop_back();
            if (!t || !seen_nodes.insert(t).second) continue;
            if (t->is_application()) {
                auto* app = t->as_app();
                std::string_view fn = app->function()->name();
                if ((fn == smtlib::SELECT && app->num_params() == 2) ||
                    (fn == smtlib::STORE && app->num_params() == 3)) {
                    Sort* as = app->param(0)->sort()->real_sort();
                    Term* idx = app->param(1);
                    if (as->is_array_sort() && is_ground_value_term(idx)) {
                        auto& vec = const_indices_by_sort[as];
                        if (std::find(vec.begin(), vec.end(), idx) == vec.end() && vec.size() < 4) {
                            vec.push_back(idx);
                        }
                    }
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
    };
    for (const HornClause& c : prob.clauses) {
        if (c.constraint) scan_term(c.constraint);
        if (c.head.has_value()) for (Term* a : c.head->args) scan_term(a);
        for (const RelApp& b : c.body) for (Term* a : b.args) scan_term(a);
    }
    if (const_indices_by_sort.empty()) return false;

    struct SplitPlan {
        uint32_t rel_id = 0;
        FunctionSymbol* old_fn = nullptr;
        std::vector<TermVariable*> old_params;
        struct CellSlot {
            uint32_t arr_idx = 0;
            Term* const_idx = nullptr;
            uint32_t cell_param_idx = 0;
            Sort* arr_sort = nullptr;
        };
        std::vector<CellSlot> cells;
    };
    std::vector<SplitPlan> plans;
    std::unordered_map<uint32_t, SplitPlan> plan_by_rel;

    for (uint32_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        SplitPlan sp;
        sp.rel_id = r;
        sp.old_fn = rs.fn;
        sp.old_params = rs.canonical_params;
        uint32_t next_idx = rs.arity();
        for (uint32_t i = 0; i < rs.arity(); ++i) {
            Sort* as = rs.arg_sorts[i]->real_sort();
            if (!as->is_array_sort()) continue;
            auto it = const_indices_by_sort.find(as);
            if (it == const_indices_by_sort.end()) continue;
            for (Term* k : it->second) {
                sp.cells.push_back({i, k, next_idx++, as});
            }
        }
        if (sp.cells.empty()) continue;
        plan_by_rel[r] = sp;
        plans.push_back(std::move(sp));
    }
    if (plans.empty()) return false;

    for (const auto& sp : plans) {
        RelSym& rs = prob.rels[sp.rel_id];
        for (const auto& cell : sp.cells) {
            Sort* elem_s = cell.arr_sort->args()[1];
            rs.arg_sorts.push_back(elem_s);
            rs.canonical_params.push_back(th.create_fresh_term_variable("ac", elem_s));
        }
        rs.fn = th.get_or_create_fresh_aux_fun(
            "@as_" + rs.name, rs.arg_sorts, th.bool_sort(),
            FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
        prob.fn_to_rel[rs.fn] = rs.id;
    }

    // Rewrite read-over-write `(select (store a idx val) k)` -> `(ite (= idx k) val (select a k))`
    // and append `(select arr k)` arguments to relation applications!
    auto eval_select = [&](Term* arr, Term* k) -> Term* {
        std::function<Term*(Term*)> go = [&](Term* a) -> Term* {
            if (a->is_application()) {
                auto* app = a->as_app();
                std::string_view fn = app->function()->name();
                if (fn == smtlib::CONST_SYM && app->num_params() == 1) {
                    return app->param(0);
                }
                if (fn == smtlib::STORE && app->num_params() == 3) {
                    if (app->param(1) == k) return app->param(2);
                    return simplify_chc_term(
                        th, th.mk_ite(th.mk_eq(app->param(1), k), app->param(2), go(app->param(0))));
                }
            }
            return simplify_chc_term(th, th.term(th.get_select_fun(a->sort()), a, k));
        };
        return go(arr);
    };

    for (HornClause& c : prob.clauses) {
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> sel_to_var;
        auto augment_app = [&](RelApp& app, bool is_body) {
            auto it = plan_by_rel.find(app.rel_id);
            if (it == plan_by_rel.end()) return;
            for (const auto& cell : it->second.cells) {
                Term* arr = app.args[cell.arr_idx];
                Term* sv = eval_select(arr, cell.const_idx);
                if (is_body && arr->is_variable()) {
                    // Replace `(select arr k)` consistently with a fresh scalar var in this clause!
                    Term* raw_sel = th.term(th.get_select_fun(arr->sort()), arr, cell.const_idx);
                    if (!sel_to_var.count(raw_sel)) {
                        sel_to_var[raw_sel] = th.create_fresh_term_variable("av", raw_sel->sort());
                    }
                    app.args.push_back(sel_to_var[raw_sel]);
                } else {
                    app.args.push_back(sv);
                }
            }
        };
        for (RelApp& b : c.body) augment_app(b, true);
        if (c.head.has_value()) augment_app(*c.head, false);

        // Also expose read-over-write `(select (store a idx val) k)` and `(select (const v) k)`
        // for tracked constant indices inside `c.constraint` so `sel_to_var` matches cleanly!
        if (c.constraint && c.constraint != th.true_term()) {
            c.constraint = transform_term(th, c.constraint, [&](Term* cur) -> Term* {
                if (!cur->is_application() || cur->as_app()->function()->name() != smtlib::SELECT ||
                    cur->as_app()->num_params() != 2) {
                    return cur;
                }
                Term* arr = cur->as_app()->param(0);
                Term* idx = cur->as_app()->param(1);
                if (!arr->is_application()) return cur;
                std::string_view afn = arr->as_app()->function()->name();
                if (afn != smtlib::STORE && afn != smtlib::CONST_SYM) return cur;
                Sort* as = arr->sort()->real_sort();
                auto cit = const_indices_by_sort.find(as);
                if (cit != const_indices_by_sort.end() &&
                    std::find(cit->second.begin(), cit->second.end(), idx) != cit->second.end()) {
                    return eval_select(arr, idx);
                }
                return cur;
            });
        }

        if (!sel_to_var.empty()) {
            if (c.head.has_value()) {
                for (Term*& a : c.head->args) a = simplify_chc_term(th, substitute_terms_map(th, a, sel_to_var));
            }
            for (RelApp& b : c.body) {
                for (Term*& a : b.args) a = simplify_chc_term(th, substitute_terms_map(th, a, sel_to_var));
            }
            c.constraint = simplify_chc_term(th, substitute_terms_map(th, c.constraint, sel_to_var));
        }
        prob.refresh_clause_vars(c);
    }

    bts.push(std::make_unique<LambdaBackTranslator>(
        [plans = std::move(plans)](Theory& th_bt, const ChcSolution& sol) {
            ChcSolution out = sol;
            for (const auto& sp : plans) {
                const RelInvariant* ninv = sol.find(sp.rel_id);
                Term* body = th_bt.false_term();
                if (ninv && ninv->body) {
                    std::unordered_map<TermVariable*, Term*> subst;
                    for (size_t i = 0; i < sp.old_params.size() && i < ninv->params.size(); ++i) {
                        subst[ninv->params[i]] = sp.old_params[i];
                    }
                    for (const auto& cell : sp.cells) {
                        if (cell.cell_param_idx < ninv->params.size()) {
                            subst[ninv->params[cell.cell_param_idx]] = th_bt.term(
                                th_bt.get_select_fun(cell.arr_sort),
                                sp.old_params[cell.arr_idx], cell.const_idx);
                        }
                    }
                    body = simplify_chc_term(th_bt, substitute_term(th_bt, ninv->body, subst));
                }
                out.set(sp.rel_id, sp.old_fn, sp.old_params, body);
            }
            return out;
        },
        [](Theory&, const ChcCounterexample& cex) { return cex; }));
    return true;
}

// =========================================================================
// Pass (Phase 4): Clause Splitter (split small top-level disjunctive constraints)
// =========================================================================

bool ChcPreprocessor::pass_clause_splitter(ChcProblem& prob, BackTranslatorStack& bts) {
    if (prob.clauses.size() > 128) return false;
    Theory& th = *prob.th;

    std::vector<HornClause> next;
    std::vector<uint32_t> n2o;
    bool changed = false;

    for (uint32_t ci = 0; ci < prob.clauses.size(); ++ci) {
        const HornClause& c = prob.clauses[ci];
        std::vector<Term*> conjs;
        flatten_conjunction(c.constraint, conjs);

        // Look for one small top-level disjunction `(or d1 ... dk)` with 2 <= k <= 4
        size_t disj_idx = SIZE_MAX;
        std::vector<Term*> disj_parts;
        for (size_t i = 0; i < conjs.size(); ++i) {
            if (conjs[i]->is_application() && conjs[i]->as_app()->function()->name() == smtlib::OR) {
                std::vector<Term*> dp;
                flatten_disjunction(conjs[i], dp);
                if (dp.size() >= 2 && dp.size() <= 4) {
                    disj_idx = i;
                    disj_parts = std::move(dp);
                    break;
                }
            }
        }

        if (disj_idx == SIZE_MAX || next.size() + disj_parts.size() > 256) {
            n2o.push_back(ci);
            next.push_back(c);
            continue;
        }

        changed = true;
        for (Term* dp : disj_parts) {
            HornClause sc = c;
            std::vector<Term*> parts = conjs;
            parts[disj_idx] = dp;
            sc.constraint = simplify_chc_term(th, mk_conj(th, parts));
            if (sc.constraint == th.false_term()) continue;
            prob.refresh_clause_vars(sc);
            n2o.push_back(ci);
            next.push_back(std::move(sc));
        }
    }

    if (!changed) return false;
    prob.clauses = std::move(next);
    reindex_clauses(prob);
    bts.push(make_clause_remap_bt(std::move(n2o)));
    return true;
}

// =========================================================================
// Pass (Phase 4): Finite Domain Predicates (Bool & enum DT value predicates)
// =========================================================================

void ChcPreprocessor::pass_finite_domain_predicates(
    const ChcProblem& prob,
    std::unordered_map<uint32_t, std::vector<Term*>>& seed_preds) {
    Theory& th = *prob.th;
    for (const RelSym& rs : prob.rels) {
        auto& preds = seed_preds[rs.id];
        for (size_t i = 0; i < rs.arity(); ++i) {
            Sort* s = rs.arg_sorts[i]->real_sort();
            TermVariable* p = rs.canonical_params[i];
            if (s->is_bool_sort()) {
                preds.push_back(p);
                preds.push_back(th.mk_not(p));
            } else if (s->is_datatype_sort()) {
                SortSymbol* dsym = s->symbol();
                const auto& ctors = dsym->dt_constructors();
                if (ctors.size() >= 2 && ctors.size() <= 8) {
                    for (const auto& c : ctors) {
                        FunctionSymbol* tester = th.instantiate_dt_tester(dsym, c.name, s);
                        Term* tp = th.term(tester, p);
                        preds.push_back(tp);
                        preds.push_back(th.mk_not(tp));
                    }
                }
            }
        }
    }
}

// =========================================================================
// Main Preprocessor Pipeline
// =========================================================================

PreprocResult ChcPreprocessor::run(const ChcProblem& input,
                                   const PreprocConfig& cfg,
                                   const TimeoutHandler* timeout) {
    PreprocResult res;
    res.problem = std::make_unique<ChcProblem>(input);
    ChcProblem& prob = *res.problem;
    Theory& th = *prob.th;

    // Lightweight initial cleanup BEFORE ADT expansion so dead relations/record arguments
    // are pruned before expanding large tuple/record datatypes.
    if (cfg.enable_simplify || cfg.enable_clause_shortener) {
        pass_simplify_and_shorten(prob, res.back_translators);
    }
    if (cfg.enable_equality_prop) {
        pass_equality_prop(prob);
    }
    if (cfg.enable_reachability) {
        pass_reachability(prob, res.back_translators);
    }
    if (cfg.enable_slicing) {
        pass_slicer(prob, res.back_translators);
    }

    // Extended ADT structural passes before compression loop
    if (cfg.enable_unique_ctor_expand) {
        for (int r = 0; r < 4; ++r) {
            if (!pass_unique_ctor_expander(prob, res.back_translators)) break;
            if (cfg.enable_equality_prop) pass_equality_prop(prob);
            if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            if (cfg.enable_slicing) pass_slicer(prob, res.back_translators);
        }
    }
    if (cfg.enable_unique_ctor_expand && cfg.enable_ctor_arg_expand) {
        // First completely eliminate small non-recursive multi-ctor ADTs (e.g., Option/Either/Enum)
        for (int r = 0; r < 4; ++r) {
            if (!pass_ctor_arg_expander(prob, res.back_translators, false)) break;
            if (cfg.enable_equality_prop) pass_equality_prop(prob);
            if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            if (cfg.enable_reachability) pass_reachability(prob, res.back_translators);
            if (cfg.enable_slicing) pass_slicer(prob, res.back_translators);
        }
        // Depth-1 constructor expansion for small recursive multi-ctor ADTs
        if (pass_ctor_arg_expander(prob, res.back_translators, true)) {
            if (cfg.enable_equality_prop) pass_equality_prop(prob);
            if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            if (cfg.enable_reachability) pass_reachability(prob, res.back_translators);
            if (cfg.enable_slicing) pass_slicer(prob, res.back_translators);
        }
    }
    if (cfg.enable_size_extend) {
        pass_size_argument_extender(prob, res.back_translators);
    }
    if (cfg.enable_ctor_type_extend) {
        pass_ctor_type_extender(prob, res.back_translators);
    }

    // Core compression fixed-point loop
    uint32_t partial_eval_runs = 0;
    for (uint32_t round = 0; round < cfg.max_fixpoint_rounds; ++round) {
        if (timeout && timeout->is_termination_requested()) break;
        bool changed = false;
        bool inlined_this_round = false;
        if (cfg.enable_simplify || cfg.enable_clause_shortener) {
            changed |= pass_simplify_and_shorten(prob, res.back_translators);
        }
        if (cfg.enable_equality_prop) {
            changed |= pass_equality_prop(prob);
        }
        if (cfg.enable_simplify) {
            changed |= pass_simplify_and_shorten(prob, res.back_translators);
        }
        if (cfg.enable_reachability) {
            changed |= pass_reachability(prob, res.back_translators);
        }
        if (cfg.enable_constant_prop) {
            changed |= pass_constant_and_eq_arg_prop(prob, res.back_translators);
        }
        if (cfg.enable_slicing) {
            changed |= pass_slicer(prob, res.back_translators);
        }
        if (cfg.enable_equation_inliner) {
            uint32_t eq_inline_steps = 0;
            const uint32_t cleanup_stride = (prob.clauses.size() >= 64) ? 16u : 1u;
            while (eq_inline_steps < 128u &&
                   !(timeout && timeout->is_termination_requested()) &&
                   pass_clause_inliner(prob, res.back_translators, 1u,
                                       static_cast<uint32_t>(prob.clauses.size()) + 64u, timeout)) {
                ++eq_inline_steps;
                changed = true;
                inlined_this_round = true;
                if ((eq_inline_steps % cleanup_stride) == 0) {
                    if (cfg.enable_equality_prop) pass_equality_prop(prob);
                    if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
                }
            }
            if (eq_inline_steps > 0 && (eq_inline_steps % cleanup_stride) != 0) {
                if (cfg.enable_equality_prop) pass_equality_prop(prob);
                if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            }
        }
        if (cfg.enable_inlining) {
            uint32_t inline_steps = 0;
            const uint32_t cleanup_stride = (prob.clauses.size() >= 64) ? 16u : 1u;
            while (inline_steps < 64u &&
                   pass_clause_inliner(prob, res.back_translators,
                                       cfg.max_inline_product, cfg.max_clauses_after_inline,
                                       timeout)) {
                ++inline_steps;
                changed = true;
                inlined_this_round = true;
                if ((inline_steps % cleanup_stride) == 0) {
                    if (cfg.enable_equality_prop) pass_equality_prop(prob);
                    if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
                }
                if (timeout && timeout->is_termination_requested()) break;
            }
            if (inline_steps > 0 && (inline_steps % cleanup_stride) != 0) {
                if (cfg.enable_equality_prop) pass_equality_prop(prob);
                if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            }
        }
        if (cfg.enable_partial_eval && prob.clauses.size() <= 128 &&
            (!timeout || !timeout->is_termination_requested()) &&
            (round == 0 || (inlined_this_round && partial_eval_runs < 2))) {
            ++partial_eval_runs;
            if (pass_partial_constraint_eval(prob, res.back_translators, timeout, cfg.sat_solver)) {
                changed = true;
                if (cfg.enable_reachability) pass_reachability(prob, res.back_translators);
            }
        }
        if (!changed) break;
    }

    // Array cell splitting after constant/equality propagation (so constant indices are exposed!)
    if (cfg.enable_array_split && prob.has_arrays() && prob.has_queries()) {
        if (pass_array_splitter(prob, res.back_translators)) {
            if (cfg.enable_equality_prop) pass_equality_prop(prob);
            if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            if (cfg.enable_reachability) pass_reachability(prob, res.back_translators);
            if (cfg.enable_slicing) pass_slicer(prob, res.back_translators);
        }
    }

    // Optional disjunctive clause splitting
    if (cfg.enable_clause_split && prob.has_queries()) {
        if (pass_clause_splitter(prob, res.back_translators)) {
            if (cfg.enable_equality_prop) pass_equality_prop(prob);
            if (cfg.enable_simplify) pass_simplify_and_shorten(prob, res.back_translators);
            if (cfg.enable_reachability) pass_reachability(prob, res.back_translators);
        }
    }

    // Seed finite-domain predicates
    if (cfg.enable_finite_domain_preds) {
        pass_finite_domain_predicates(prob, res.seed_preds);
    }

    // Check trivial outcomes:
    // 1. No query clauses remain -> trivially SAT (assign `true` to every remaining relation so
    //    all remaining facts and rules hold; dead unreachable relations are mapped to `false` by
    //    `pass_reachability`'s BackTranslator).
    if (!prob.has_queries()) {
        ChcSolution sol;
        for (const RelSym& r : prob.rels) {
            sol.set(r.id, r.fn, r.canonical_params, th.true_term());
        }
        res.solved_trivially_sat = true;
        res.trivial_solution = res.back_translators.translate_solution(th, std::move(sol));
        return res;
    }

    // 2. Ground query clause with empty body and satisfiable constraint -> trivially UNSAT!
    const bool pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals() && !prob.has_datatypes();
    for (const HornClause& c : prob.clauses) {
        if (c.is_query() && c.body.empty()) {
            ChcWorkerSolver w(th, pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard,
                              0, timeout, cfg.sat_solver);
            w.assert_formula(c.constraint);
            std::vector<Term*> sz_axioms;
            Term* one_c[1] = {c.constraint};
            ChcVerifier::collect_dt_size_axioms(th, one_c, sz_axioms);
            for (Term* ax : sz_axioms) w.assert_formula(ax);
            if (w.check_sat() == LBool::SAT) {
                ChcCounterexample cex;
                cex.valid = true;
                cex.root = 0;
                CexNode root_node;
                root_node.id = 0;
                root_node.clause_id = c.id;
                cex.nodes.push_back(std::move(root_node));
                res.solved_trivially_unsat = true;
                res.trivial_cex = res.back_translators.translate_cex(th, std::move(cex));
                return res;
            }
        }
    }

    return res;
}

} // namespace helix::chc
