#include "chc/engines/symex/chc_symex.hpp"

#include "chc/analysis/chc_accel.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <deque>
#include <unordered_set>
#include <vector>

namespace helix::chc {

namespace {

// Eliminate variables not in `keep_vars` via equality substitution so symbolic state formulas
// stay compact across unrolling steps.
Term* compact_state_formula(Theory& th,
                            const std::unordered_set<TermVariable*>& keep_vars,
                            Term* f,
                            bool& out_has_local_vars) {
    std::vector<Term*> conjuncts;
    flatten_conjunction(f, conjuncts);

    bool progress = true;
    while (progress) {
        progress = false;
        for (size_t i = 0; i < conjuncts.size(); ++i) {
            Term* c = conjuncts[i];
            if (!c || c == th.true_term()) continue;
            TermVariable* elim_v = nullptr;
            Term* repl = nullptr;
            if (c->is_variable() && c->sort()->is_bool_sort() && !keep_vars.count(c->as_var())) {
                elim_v = c->as_var();
                repl = th.true_term();
            } else if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
                       c->as_app()->num_params() == 1 && c->as_app()->param(0)->is_variable() &&
                       !keep_vars.count(c->as_app()->param(0)->as_var())) {
                elim_v = c->as_app()->param(0)->as_var();
                repl = th.false_term();
            } else if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                       c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                if (a == b) {
                    conjuncts[i] = th.true_term();
                    progress = true;
                    continue;
                }
                bool a_loc = a->is_variable() && !keep_vars.count(a->as_var());
                bool b_loc = b->is_variable() && !keep_vars.count(b->as_var());
                if (a_loc && !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                    elim_v = a->as_var();
                    repl = b;
                } else if (b_loc && !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                    elim_v = b->as_var();
                    repl = a;
                }
            }
            if (elim_v && repl) {
                std::unordered_map<TermVariable*, Term*> step{{elim_v, repl}};
                conjuncts[i] = th.true_term();
                std::vector<Term*> next;
                next.reserve(conjuncts.size());
                for (Term* cj : conjuncts) {
                    if (!cj || cj == th.true_term()) continue;
                    Term* sc = simplify_chc_term(th, substitute_term(th, cj, step));
                    flatten_conjunction(sc, next);
                }
                conjuncts = std::move(next);
                progress = true;
                break;
            }
        }
    }

    Term* res = simplify_chc_term(th, mk_conj(th, conjuncts));
    out_has_local_vars = false;
    for (TermVariable* fv : res->free_vars()) {
        if (!keep_vars.count(fv)) {
            out_has_local_vars = true;
            break;
        }
    }
    return res;
}

struct UnitState {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t depth = 0;
    uint32_t clause_id = 0;
    std::vector<uint32_t> parents; // UnitState IDs matching clause.body
    Term* formula = nullptr;       // Over prob.rels[rel_id].canonical_params (+ optional local vars)
    bool has_local_vars = false;
};

} // namespace

SymexResult ChcSymex::solve(const ChcProblem& prob,
                            const SymexConfig& cfg,
                            const TimeoutHandler* parent_timeout) {
    SymexResult res;
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    class SymexChildTimeout final : public TimeoutHandler {
    public:
        SymexChildTimeout(const TimeoutHandler* parent, int64_t ms) : parent_(parent) {
            int64_t eff_ms = ms;
            if (parent_ && parent_->has_timeout()) {
                int64_t rem = parent_->remaining_ms();
                eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
            }
            if (eff_ms > 0) set_timeout_ms(eff_ms);
        }
        bool is_cancelled() const noexcept override {
            return TimeoutHandler::is_cancelled() || (parent_ && parent_->is_cancelled());
        }
        bool is_termination_requested() const override {
            return TimeoutHandler::is_termination_requested() ||
                   (parent_ && parent_->is_termination_requested());
        }
    private:
        const TimeoutHandler* parent_ = nullptr;
    };

    SymexChildTimeout local_timeout(parent_timeout, cfg.timeout_ms);
    const TimeoutHandler* eff_timeout = (cfg.timeout_ms > 0) ? static_cast<const TimeoutHandler*>(&local_timeout)
                                                             : parent_timeout;
    auto is_timed_out = [&]() -> bool {
        return eff_timeout && eff_timeout->is_termination_requested();
    };

    // Optional sound closed-form linear loop acceleration (with guaranteed CEX back-expansion)
    AccelResult accel;
    const ChcProblem* work_prob_ptr = &prob;
    if (cfg.use_loop_acceleration && !prob.has_bv() && !prob.has_strings() &&
        !prob.has_quantifiers_in_constraints()) {
        AccelConfig acfg;
        acfg.sat_solver = cfg.sat_solver;
        accel = ChcAccelerator::accelerate(prob, acfg, eff_timeout);
        if (accel.num_accelerated > 0 && accel.problem) {
            work_prob_ptr = accel.problem.get();
            res.accel_clauses_added = accel.num_accelerated;
        }
    }
    const ChcProblem& work_prob = *work_prob_ptr;
    const uint32_t orig_clause_count = static_cast<uint32_t>(prob.clauses.size());
    const bool used_accel = res.accel_clauses_added > 0;

    const bool has_strings = work_prob.has_strings();
    const bool pure_bv = !has_strings && work_prob.has_bv() && !work_prob.has_ints() &&
                         !work_prob.has_reals() && !work_prob.has_datatypes();
    const WorkerMode wmode = has_strings ? WorkerMode::Strings
                                         : (pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard);

    // Precompute clauses triggered by each body relation (queries first, then accel shortcuts)
    std::vector<std::vector<std::pair<uint32_t, uint32_t>>> rel_to_body_uses(num_rels);
    for (uint32_t ci = 0; ci < work_prob.clauses.size(); ++ci) {
        const HornClause& c = work_prob.clauses[ci];
        for (uint32_t bi = 0; bi < c.body.size(); ++bi) {
            rel_to_body_uses[c.body[bi].rel_id].emplace_back(ci, bi);
        }
    }
    for (uint32_t r = 0; r < num_rels; ++r) {
        std::stable_sort(rel_to_body_uses[r].begin(), rel_to_body_uses[r].end(),
                         [&](const auto& a, const auto& b) {
                             auto rank = [&](uint32_t ci) -> int {
                                 if (work_prob.clauses[ci].is_query()) return 0;
                                 if (used_accel && ci >= orig_clause_count) return 1;
                                 return 2;
                             };
                             return rank(a.first) < rank(b.first);
                         });
    }

    std::vector<UnitState> all_states;
    // UnitClauseDB: discovered reachable unit states per relation
    std::vector<std::vector<uint32_t>> unit_db(num_rels);
    std::deque<uint32_t> frontier;
    bool truncated = false;
    bool any_local_vars = false;

    auto is_subsumed = [&](uint32_t rel_id, Term* cand_formula) -> bool {
        if (!cfg.enable_subsumption) return false;
        const auto& db = unit_db[rel_id];
        for (uint32_t sid : db) {
            if (all_states[sid].formula == cand_formula) return true;
        }
        if (db.size() > 16) return false;
        for (uint32_t sid : db) {
            if (is_timed_out()) return false;
            const UnitState& old = all_states[sid];
            if (old.has_local_vars) continue; // Cannot negate existential vars soundly
            if (old.formula == th.true_term()) return true;
            ChcWorkerSolver w(th, wmode, 50, eff_timeout, cfg.sat_solver);
            w.assert_formula(cand_formula);
            w.assert_formula(th.mk_not(old.formula));
            if (prob.has_datatypes()) {
                std::vector<Term*> sz_axioms;
                Term* fs[2] = {cand_formula, old.formula};
                ChcVerifier::collect_dt_size_axioms(th, fs, sz_axioms);
                for (Term* ax : sz_axioms) w.assert_formula(ax);
            }
            if (w.check_sat() == LBool::UNSAT) return true;
        }
        return false;
    };

    auto build_cex_from_state = [&](uint32_t query_cid,
                                    const std::vector<uint32_t>& query_parents) -> ChcCounterexample {
        ChcCounterexample cex;
        cex.valid = true;
        // Map UnitState id -> CexNode id
        std::unordered_map<uint32_t, uint32_t> st_to_node;
        std::function<uint32_t(uint32_t)> add_st = [&](uint32_t sid) -> uint32_t {
            if (auto it = st_to_node.find(sid); it != st_to_node.end()) return it->second;
            const UnitState& st = all_states[sid];
            std::vector<uint32_t> ch;
            ch.reserve(st.parents.size());
            for (uint32_t pid : st.parents) ch.push_back(add_st(pid));
            uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
            CexNode node;
            node.id = nid;
            node.clause_id = st.clause_id;
            node.children = std::move(ch);
            cex.nodes.push_back(std::move(node));
            st_to_node[sid] = nid;
            return nid;
        };
        std::vector<uint32_t> root_ch;
        root_ch.reserve(query_parents.size());
        for (uint32_t pid : query_parents) root_ch.push_back(add_st(pid));
        CexNode rnode;
        rnode.id = static_cast<uint32_t>(cex.nodes.size());
        rnode.clause_id = query_cid;
        rnode.children = std::move(root_ch);
        cex.root = rnode.id;
        cex.nodes.push_back(std::move(rnode));
        return cex;
    };

    auto instantiate_state_for_body = [&](const UnitState& st, const RelApp& bapp) -> Term* {
        const auto& cparams = work_prob.rels[st.rel_id].canonical_params;
        std::unordered_map<TermVariable*, Term*> subst;
        std::unordered_set<TermVariable*> param_set(cparams.begin(), cparams.end());
        for (size_t i = 0; i < cparams.size() && i < bapp.args.size(); ++i) {
            subst[cparams[i]] = bapp.args[i];
        }
        // Freshen any local existential variables of `st.formula` so distinct body slots don't clash
        if (st.has_local_vars) {
            for (TermVariable* fv : st.formula->free_vars()) {
                if (!param_set.count(fv)) {
                    subst[fv] = th.create_fresh_term_variable("sl", fv->sort());
                }
            }
        }
        return substitute_term(th, st.formula, subst);
    };

    auto try_step = [&](uint32_t ci, const std::vector<uint32_t>& parent_sids) -> bool {
        if (is_timed_out()) { truncated = true; return false; }
        const HornClause& c = work_prob.clauses[ci];
        uint32_t new_depth = 0;
        for (uint32_t pid : parent_sids) {
            new_depth = std::max(new_depth, all_states[pid].depth + 1);
        }
        if (c.head.has_value() && cfg.max_depth > 0 && new_depth > cfg.max_depth) {
            truncated = true;
            return false;
        }
        if (c.head.has_value() &&
            ((cfg.max_states > 0 && all_states.size() >= cfg.max_states) ||
             (cfg.max_states_per_rel > 0 && unit_db[c.head->rel_id].size() >= cfg.max_states_per_rel))) {
            truncated = true;
            return false;
        }

        // Freshen clause vars so they don't collide with head canonical params
        std::unordered_map<TermVariable*, Term*> fresh;
        for (TermVariable* v : c.vars) {
            fresh[v] = th.create_fresh_term_variable("sx", v->sort());
        }

        std::vector<Term*> parts;
        if (c.constraint && c.constraint != th.true_term()) {
            parts.push_back(substitute_term(th, c.constraint, fresh));
        }
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            RelApp fb;
            fb.rel_id = c.body[bi].rel_id;
            fb.args.reserve(c.body[bi].args.size());
            for (Term* a : c.body[bi].args) fb.args.push_back(substitute_term(th, a, fresh));
            parts.push_back(instantiate_state_for_body(all_states[parent_sids[bi]], fb));
        }

        if (c.head.has_value()) {
            const auto& hparams = work_prob.rels[c.head->rel_id].canonical_params;
            for (size_t i = 0; i < hparams.size() && i < c.head->args.size(); ++i) {
                Term* ha = substitute_term(th, c.head->args[i], fresh);
                parts.push_back(th.mk_eq(hparams[i], ha));
            }
        }

        Term* combined = simplify_chc_term(th, mk_conj(th, parts));
        if (combined == th.false_term()) return false;

        // Compact by eliminating local vars if head exists
        bool has_loc = false;
        if (c.head.has_value()) {
            const auto& hparams = work_prob.rels[c.head->rel_id].canonical_params;
            std::unordered_set<TermVariable*> keep(hparams.begin(), hparams.end());
            combined = compact_state_formula(th, keep, combined, has_loc);
            if (combined == th.false_term()) return false;
            if (is_subsumed(c.head->rel_id, combined)) return false;
        }

        // Check satisfiability
        ChcWorkerSolver w(th, wmode, 200, eff_timeout, cfg.sat_solver);
        w.assert_formula(combined);
        if (work_prob.has_datatypes()) {
            std::vector<Term*> sz_axioms;
            Term* one_f[1] = {combined};
            ChcVerifier::collect_dt_size_axioms(th, one_f, sz_axioms);
            for (Term* ax : sz_axioms) w.assert_formula(ax);
        }
        LBool r = w.check_sat();
        if (r == LBool::UNKNOWN && term_contains_quantifier(combined)) {
            if (Term* under = try_underapprox_array_foralls_for_sat(th, combined)) {
                ChcWorkerSolver w2(th, wmode, 200, eff_timeout, cfg.sat_solver);
                w2.assert_formula(under);
                if (work_prob.has_datatypes()) {
                    std::vector<Term*> sz_axioms;
                    Term* one_f[1] = {under};
                    ChcVerifier::collect_dt_size_axioms(th, one_f, sz_axioms);
                    for (Term* ax : sz_axioms) w2.assert_formula(ax);
                }
                if (w2.check_sat() == LBool::SAT) r = LBool::SAT;
            }
        }
        if (r == LBool::UNSAT) return false;
        if (r == LBool::UNKNOWN) {
            truncated = true;
            return false;
        }

        if (c.is_query()) {
            ChcCounterexample raw_cex = build_cex_from_state(ci, parent_sids);
            if (used_accel && ChcAccelerator::cex_uses_accelerated(accel, raw_cex)) {
                ChcCounterexample orig_cex;
                if (!ChcAccelerator::expand_cex(prob, accel, raw_cex, orig_cex,
                                                eff_timeout, cfg.sat_solver)) {
                    truncated = true;
                    return false;
                }
                res.status = LBool::UNSAT;
                res.cex = std::move(orig_cex);
                return true;
            }
            res.status = LBool::UNSAT;
            res.cex = std::move(raw_cex);
            return true; // Found counterexample!
        }

        UnitState ns;
        ns.id = static_cast<uint32_t>(all_states.size());
        ns.rel_id = c.head->rel_id;
        ns.depth = new_depth;
        ns.clause_id = ci;
        ns.parents = parent_sids;
        ns.formula = combined;
        ns.has_local_vars = has_loc;
        if (has_loc) any_local_vars = true;
        res.max_depth_reached = std::max(res.max_depth_reached, new_depth);
        uint32_t nsid = ns.id;
        all_states.push_back(std::move(ns));
        unit_db[c.head->rel_id].push_back(nsid);
        frontier.push_back(nsid);
        ++res.states_explored;
        return false;
    };

    // 1. Seed initial states from fact clauses (and check 0-body queries)
    for (uint32_t ci = 0; ci < work_prob.clauses.size(); ++ci) {
        if (is_timed_out()) { truncated = true; break; }
        if (work_prob.clauses[ci].body.empty()) {
            if (try_step(ci, {})) return res;
        }
    }

    // 2. Main BFS/DFS expansion loop
    while (!frontier.empty() && !is_timed_out()) {
        uint32_t sid = cfg.use_dfs ? frontier.back() : frontier.front();
        if (cfg.use_dfs) frontier.pop_back();
        else frontier.pop_front();

        uint32_t rid = all_states[sid].rel_id;
        for (const auto& [ci, slot] : rel_to_body_uses[rid]) {
            if (is_timed_out()) { truncated = true; break; }
            const HornClause& c = work_prob.clauses[ci];
            if (c.body.size() == 1) {
                if (try_step(ci, {sid})) return res;
            } else {
                // Combine `sid` at `slot` with already-discovered states in unit_db for other slots
                // (bounded to avoid combinatorial explosion on nonlinear clauses).
                bool possible = true;
                for (size_t bi = 0; bi < c.body.size(); ++bi) {
                    if (bi != slot && unit_db[c.body[bi].rel_id].empty()) {
                        possible = false;
                        break;
                    }
                }
                if (!possible) continue;

                std::vector<uint32_t> combo(c.body.size(), 0);
                combo[slot] = sid;
                uint32_t combo_budget = 16;

                std::function<bool(size_t)> enum_combos = [&](size_t bi) -> bool {
                    if (combo_budget == 0) { truncated = true; return false; }
                    if (bi == c.body.size()) {
                        --combo_budget;
                        return try_step(ci, combo);
                    }
                    if (bi == slot) return enum_combos(bi + 1);
                    const uint32_t brel = c.body[bi].rel_id;
                    const size_t db_sz = unit_db[brel].size();
                    for (size_t idx = 0; idx < db_sz; ++idx) {
                        uint32_t osid = unit_db[brel][idx];
                        // Avoid duplicate combinations when same rel appears at multiple slots:
                        // for earlier slots of the same rel, only pick states strictly older than `sid`
                        if (bi < slot && brel == rid && osid > sid) continue;
                        combo[bi] = osid;
                        if (enum_combos(bi + 1)) return true;
                        if (combo_budget == 0 || is_timed_out()) return false;
                    }
                    return false;
                };
                if (enum_combos(0)) return res;
            }
        }
    }

    if (frontier.empty() && !truncated && !any_local_vars && !is_timed_out()) {
        // Finite reachability space completely saturated without reaching any query!
        ChcSolution sol;
        for (const RelSym& r : prob.rels) {
            std::vector<Term*> disj;
            for (uint32_t sid : unit_db[r.id]) {
                disj.push_back(all_states[sid].formula);
            }
            sol.set(r.id, r.fn, r.canonical_params, simplify_chc_term(th, mk_disj(th, disj)));
        }
        res.status = LBool::SAT;
        res.solution = std::move(sol);
    }
    return res;
}

} // namespace helix::chc
