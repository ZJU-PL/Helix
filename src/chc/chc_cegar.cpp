#include "chc/chc_cegar.hpp"

#include "chc/chc_abstraction.hpp"
#include "chc/chc_template_interp.hpp"
#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

struct AbstractState {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    std::vector<uint32_t> pred_ids; // sorted predicate indices in PredStore[rel_id]
    uint64_t sig_hash = 0;
    uint32_t depth = 0;
    uint32_t clause_id = 0;
    std::vector<uint32_t> parents;  // parent AbstractState IDs matching clause.body
    bool active = true;
};

uint64_t hash_pred_ids(const std::vector<uint32_t>& ids) noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (uint32_t x : ids) {
        h ^= static_cast<uint64_t>(x) + 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

bool pred_subset(const std::vector<uint32_t>& sub, const std::vector<uint32_t>& sup) noexcept {
    if (sub.size() > sup.size()) return false;
    return std::includes(sup.begin(), sup.end(), sub.begin(), sub.end());
}

struct ExpansionTask {
    uint32_t priority = 0;   // smaller = higher priority
    bool is_query = false;
    uint32_t clause_id = 0;
    std::vector<uint32_t> parent_sids;

    // Max-heap comparator (invert so smallest priority / queries come first)
    bool operator<(const ExpansionTask& o) const noexcept {
        if (is_query != o.is_query) return !is_query; // queries first!
        if (priority != o.priority) return priority > o.priority;
        return clause_id > o.clause_id;
    }
};

struct PostCacheKey {
    uint32_t clause_id = 0;
    std::vector<std::vector<uint32_t>> parent_preds;

    bool operator==(const PostCacheKey& o) const noexcept {
        return clause_id == o.clause_id && parent_preds == o.parent_preds;
    }
};

struct PostCacheKeyHash {
    size_t operator()(const PostCacheKey& k) const noexcept {
        uint64_t h = k.clause_id * 1099511628211ULL;
        for (const auto& v : k.parent_preds) {
            h ^= hash_pred_ids(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct PostCacheVal {
    bool feasible = false;
    std::vector<uint32_t> head_preds;
};

// Persistent incremental worker solver per Horn clause.
struct ClauseWorker {
    std::unique_ptr<ChcWorkerSolver> worker;
    bool initialized = false;
    bool base_unsat = false;

    void ensure_init(Theory& th, const HornClause& c,
                     const TimeoutHandler* timeout, const std::string& sat_solver) {
        if (initialized) return;
        initialized = true;
        worker = std::make_unique<ChcWorkerSolver>(th, WorkerMode::Standard, 0, timeout, sat_solver);
        if (c.constraint && c.constraint != th.true_term()) {
            worker->assert_formula(c.constraint);
        }
        std::vector<Term*> sz_axioms;
        if (c.constraint) {
            Term* one[1] = {c.constraint};
            ChcVerifier::collect_dt_size_axioms(th, one, sz_axioms);
            for (Term* ax : sz_axioms) worker->assert_formula(ax);
        }
    }
};

} // namespace

CegarResult ChcCegar::solve(const ChcProblem& prob,
                            const CegarConfig& cfg,
                            const TimeoutHandler* timeout) {
    CegarResult res;
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    const uint32_t num_clauses = static_cast<uint32_t>(prob.clauses.size());

    // 1. Initialize PredStore + seed initial predicates + Interval Mining
    PredStore store(prob);
    for (const auto& [rid, plist] : cfg.initial_preds) {
        for (Term* p : plist) store.add_predicate(rid, p);
    }
    if (cfg.use_interval_mining && (prob.has_ints() || prob.has_reals())) {
        IntervalPropagator::mine_predicates(prob, store);
    }

    // 2. Analyze loops & build abstraction templates for Phase 3 Template Interpolation
    std::vector<RelLoopInfo> loop_info;
    std::vector<RelTemplates> rel_templates;
    std::unique_ptr<TemplateInterpolator> template_interp;
    if (cfg.use_template_interp) {
        loop_info = LoopDetector::analyze(prob);
        rel_templates = AbstractionBuilder::build(prob, loop_info);
        template_interp = std::make_unique<TemplateInterpolator>(
            prob, loop_info, rel_templates, cfg.sat_solver);
    }

    // 3. Precompute body-relation -> (clause_id, body_slot) index
    std::vector<std::vector<std::pair<uint32_t, uint32_t>>> rel_uses(num_rels);
    std::vector<uint32_t> fact_and_ground_queries;
    for (uint32_t ci = 0; ci < num_clauses; ++ci) {
        const HornClause& c = prob.clauses[ci];
        if (c.body.empty()) {
            fact_and_ground_queries.push_back(ci);
        } else {
            for (uint32_t bi = 0; bi < c.body.size(); ++bi) {
                rel_uses[c.body[bi].rel_id].emplace_back(ci, bi);
            }
        }
    }

    // Persistent per-clause incremental workers & post# memoization cache
    std::vector<ClauseWorker> clause_workers(num_clauses);
    std::vector<std::unordered_map<PostCacheKey, PostCacheVal, PostCacheKeyHash>> post_cache(num_rels);
    // Query feasibility cache (not invalidated when head predicates change — query head is FALSE)
    std::unordered_map<PostCacheKey, bool, PostCacheKeyHash> query_cache;

    auto compute_post = [&](uint32_t ci,
                            const std::vector<AbstractState>& states,
                            const std::vector<uint32_t>& parent_sids,
                            PostCacheVal& out) -> bool {
        const HornClause& c = prob.clauses[ci];
        PostCacheKey key;
        key.clause_id = ci;
        key.parent_preds.reserve(parent_sids.size());
        for (uint32_t sid : parent_sids) {
            key.parent_preds.push_back(states[sid].pred_ids);
        }

        if (c.is_query()) {
            if (auto it = query_cache.find(key); it != query_cache.end()) {
                out.feasible = it->second;
                out.head_preds.clear();
                return true;
            }
        } else {
            auto& cache = post_cache[c.head->rel_id];
            if (auto it = cache.find(key); it != cache.end()) {
                out = it->second;
                return true;
            }
        }

        ClauseWorker& cw = clause_workers[ci];
        cw.ensure_init(th, c, timeout, cfg.sat_solver);
        if (cw.base_unsat) {
            out.feasible = false;
            return true;
        }

        ChcWorkerSolver& w = *cw.worker;
        w.push(1);
        std::vector<Term*> body_insts;
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            const AbstractState& ps = states[parent_sids[bi]];
            if (!ps.pred_ids.empty()) {
                Term* inst = store.instantiate_state(ps.rel_id, ps.pred_ids, c.body[bi].args);
                w.assert_formula(inst);
                if (prob.has_datatypes()) body_insts.push_back(inst);
            }
        }
        if (!body_insts.empty()) {
            std::vector<Term*> sz_axioms;
            ChcVerifier::collect_dt_size_axioms(th, body_insts, sz_axioms);
            for (Term* ax : sz_axioms) w.assert_formula(ax);
        }

        LBool sr = w.check_sat();
        if (sr == LBool::UNSAT) {
            w.pop(1);
            out.feasible = false;
            out.head_preds.clear();
            if (c.is_query()) query_cache.emplace(std::move(key), false);
            else post_cache[c.head->rel_id].emplace(std::move(key), out);
            return true;
        }
        if (sr == LBool::UNKNOWN) {
            w.pop(1);
            if (timeout && timeout->is_termination_requested()) return false;
            // Sound over-approximation: treat unknown transition as feasible with empty pred set
            out.feasible = true;
            out.head_preds.clear();
            return true;
        }

        // SAT!
        out.feasible = true;
        out.head_preds.clear();
        if (c.is_query()) {
            w.pop(1);
            query_cache.emplace(std::move(key), true);
            return true;
        }

        // Compute strongest conjunctive post-image over store.preds(head_rel) using SAT-model filtering!
        const uint32_t head_rel = c.head->rel_id;
        const size_t n_preds = store.num_preds(head_rel);
        std::vector<std::pair<uint32_t, Term*>> remaining;
        remaining.reserve(n_preds);
        for (uint32_t pid = 0; pid < n_preds; ++pid) {
            Term* inst = store.instantiate_pred(head_rel, pid, c.head->args);
            Term* ev = w.eval(inst);
            if (ev != th.false_term()) {
                remaining.emplace_back(pid, inst);
            }
        }

        while (!remaining.empty()) {
            if (timeout && timeout->is_termination_requested()) {
                w.pop(1);
                return false;
            }
            auto [pid, inst] = remaining.back();
            remaining.pop_back();
            w.push(1);
            w.assert_formula(th.mk_not(inst));
            if (prob.has_datatypes()) {
                std::vector<Term*> sz_axioms;
                Term* one_i[1] = {inst};
                ChcVerifier::collect_dt_size_axioms(th, one_i, sz_axioms);
                for (Term* ax : sz_axioms) w.assert_formula(ax);
            }
            LBool ir = w.check_sat();
            if (ir == LBool::UNSAT) {
                out.head_preds.push_back(pid);
                w.pop(1);
            } else if (ir == LBool::SAT) {
                // SAT-model filtering: discard any remaining predicate falsified by this model.
                std::vector<std::pair<uint32_t, Term*>> next_rem;
                next_rem.reserve(remaining.size());
                for (const auto& [opid, oinst] : remaining) {
                    if (w.eval(oinst) != th.false_term()) {
                        next_rem.emplace_back(opid, oinst);
                    }
                }
                remaining = std::move(next_rem);
                w.pop(1);
            } else {
                // Unknown -> conservatively omit pid (sound over-approximation)
                w.pop(1);
            }
        }

        w.pop(1);
        std::sort(out.head_preds.begin(), out.head_preds.end());
        post_cache[head_rel].emplace(std::move(key), out);
        return true;
    };

    // 4. CEGAR outer refinement loop
    while (true) {
        if (timeout && timeout->is_termination_requested()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }
        if (cfg.max_iterations > 0 && res.refinements >= cfg.max_iterations) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "max-iterations";
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }

        std::vector<AbstractState> states;
        std::vector<std::vector<uint32_t>> active_states(num_rels);
        std::vector<std::vector<uint32_t>> children_of; // state_id -> dependent state_ids
        std::priority_queue<ExpansionTask> open_queue;
        std::vector<ExpansionTask> postponed_expansions;
        uint32_t cur_rel_cap = cfg.max_states_per_rel;

        // Seed facts & 0-body queries
        for (uint32_t ci : fact_and_ground_queries) {
            open_queue.push(ExpansionTask{0u, prob.clauses[ci].is_query(), ci, {}});
        }

        auto deactivate_subtree = [&](uint32_t root_sid) {
            std::vector<uint32_t> stk{root_sid};
            while (!stk.empty()) {
                uint32_t sid = stk.back();
                stk.pop_back();
                if (!states[sid].active) continue;
                states[sid].active = false;
                auto& act = active_states[states[sid].rel_id];
                act.erase(std::remove(act.begin(), act.end(), sid), act.end());
                for (uint32_t child : children_of[sid]) {
                    if (states[child].active) stk.push_back(child);
                }
            }
        };

        auto enqueue_successors = [&](uint32_t new_sid) {
            const uint32_t rid = states[new_sid].rel_id;
            const uint32_t d = states[new_sid].depth;
            for (const auto& [ci, slot] : rel_uses[rid]) {
                const HornClause& c = prob.clauses[ci];
                if (c.body.size() == 1) {
                    ExpansionTask task{d + 1, c.is_query(), ci, {new_sid}};
                    if (!c.is_query() && active_states[c.head->rel_id].size() >= cur_rel_cap) {
                        postponed_expansions.push_back(std::move(task));
                    } else {
                        open_queue.push(std::move(task));
                    }
                } else {
                    // Combine new_sid at `slot` with all active states at other body slots
                    bool possible = true;
                    for (size_t bi = 0; bi < c.body.size(); ++bi) {
                        if (bi != slot && active_states[c.body[bi].rel_id].empty()) {
                            possible = false;
                            break;
                        }
                    }
                    if (!possible) continue;

                    std::vector<uint32_t> combo(c.body.size(), 0);
                    combo[slot] = new_sid;
                    std::function<void(size_t, uint32_t)> enum_act = [&](size_t bi, uint32_t max_d) {
                        if (bi == c.body.size()) {
                            ExpansionTask task{max_d + 1, c.is_query(), ci, combo};
                            if (!c.is_query() && active_states[c.head->rel_id].size() >= cur_rel_cap) {
                                postponed_expansions.push_back(std::move(task));
                            } else {
                                open_queue.push(std::move(task));
                            }
                            return;
                        }
                        if (bi == slot) {
                            enum_act(bi + 1, std::max(max_d, d));
                            return;
                        }
                        for (uint32_t osid : active_states[c.body[bi].rel_id]) {
                            if (!states[osid].active) continue;
                            combo[bi] = osid;
                            enum_act(bi + 1, std::max(max_d, states[osid].depth));
                        }
                    };
                    enum_act(0, d);
                }
            }
        };

        bool found_cex = false;
        uint32_t cex_query_cid = 0;
        std::vector<uint32_t> cex_query_parents;
        bool aborted = false;

        // Inner abstract reachability exploration loop
        while (true) {
            if (open_queue.empty()) {
                if (postponed_expansions.empty()) break;
                // Resume postponed expansions (never drop reachable work!)
                cur_rel_cap *= 2;
                for (auto& t : postponed_expansions) open_queue.push(std::move(t));
                postponed_expansions.clear();
            }

            if (timeout && timeout->is_termination_requested()) {
                aborted = true;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                break;
            }
            if (states.size() >= cfg.max_abstract_states) {
                aborted = true;
                res.reason_unknown = "max-abstract-states";
                break;
            }

            ExpansionTask task = open_queue.top();
            open_queue.pop();

            // Skip if any parent was deactivated by backward subsumption
            bool parents_active = true;
            for (uint32_t psid : task.parent_sids) {
                if (!states[psid].active) { parents_active = false; break; }
            }
            if (!parents_active) continue;

            PostCacheVal post;
            if (!compute_post(task.clause_id, states, task.parent_sids, post)) {
                aborted = true;
                res.reason_unknown = (timeout && timeout->is_cancelled()) ? "cancelled" : "timeout";
                break;
            }
            if (!post.feasible) continue;

            if (task.is_query) {
                found_cex = true;
                cex_query_cid = task.clause_id;
                cex_query_parents = std::move(task.parent_sids);
                break;
            }

            const uint32_t head_rel = prob.clauses[task.clause_id].head->rel_id;
            const uint64_t sh = hash_pred_ids(post.head_preds);

            // Forward subsumption check: is there an active state whose preds are a subset of ours?
            bool subsumed = false;
            for (uint32_t osid : active_states[head_rel]) {
                const AbstractState& old = states[osid];
                if (!old.active) continue;
                if (old.sig_hash == sh && old.pred_ids == post.head_preds) {
                    subsumed = true;
                    break;
                }
                if (pred_subset(old.pred_ids, post.head_preds)) {
                    subsumed = true;
                    break;
                }
            }
            if (subsumed) continue;

            // Backward subsumption: deactivate strictly more-specific active states
            std::vector<uint32_t> to_deactivate;
            for (uint32_t osid : active_states[head_rel]) {
                const AbstractState& old = states[osid];
                if (old.active && pred_subset(post.head_preds, old.pred_ids)) {
                    to_deactivate.push_back(osid);
                }
            }
            for (uint32_t osid : to_deactivate) {
                deactivate_subtree(osid);
            }

            // Activate new state
            AbstractState ns;
            ns.id = static_cast<uint32_t>(states.size());
            ns.rel_id = head_rel;
            ns.pred_ids = std::move(post.head_preds);
            ns.sig_hash = sh;
            ns.depth = task.priority;
            ns.clause_id = task.clause_id;
            ns.parents = task.parent_sids;
            ns.active = true;
            uint32_t nsid = ns.id;
            states.push_back(std::move(ns));
            children_of.emplace_back();
            for (uint32_t psid : states[nsid].parents) {
                children_of[psid].push_back(nsid);
            }
            active_states[head_rel].push_back(nsid);
            ++res.states_explored;

            enqueue_successors(nsid);
        }

        if (aborted) {
            res.status = LBool::UNKNOWN;
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }

        if (!found_cex) {
            // Fixed point reached without violating any query -> Synthesize inductive invariant!
            ChcSolution sol;
            for (uint32_t r = 0; r < num_rels; ++r) {
                std::vector<Term*> disj;
                for (uint32_t sid : active_states[r]) {
                    if (states[sid].active) {
                        disj.push_back(store.state_formula(r, states[sid].pred_ids));
                    }
                }
                Term* inv = simplify_chc_term(th, mk_disj(th, disj));
                sol.set(r, prob.rels[r].fn, prob.rels[r].canonical_params, inv);
            }
            res.status = LBool::SAT;
            res.solution = std::move(sol);
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }

        // 5. Refine on shortest abstract counterexample DAG
        CexDag dag;
        std::unordered_map<uint32_t, uint32_t> state_to_dag;
        std::function<uint32_t(uint32_t)> add_dag_node = [&](uint32_t sid) -> uint32_t {
            if (auto it = state_to_dag.find(sid); it != state_to_dag.end()) return it->second;
            const AbstractState& st = states[sid];
            std::vector<uint32_t> ch;
            ch.reserve(st.parents.size());
            for (uint32_t psid : st.parents) ch.push_back(add_dag_node(psid));
            uint32_t did = static_cast<uint32_t>(dag.nodes.size());
            dag.nodes.push_back(CexDagNode{st.clause_id, std::move(ch)});
            state_to_dag[sid] = did;
            return did;
        };
        std::vector<uint32_t> root_ch;
        root_ch.reserve(cex_query_parents.size());
        for (uint32_t psid : cex_query_parents) root_ch.push_back(add_dag_node(psid));
        dag.root = static_cast<uint32_t>(dag.nodes.size());
        dag.nodes.push_back(CexDagNode{cex_query_cid, std::move(root_ch)});

        TreeInterpResult ir = template_interp
                                  ? template_interp->interpolate(dag, timeout)
                                  : ChcTreeInterpolator::interpolate(prob, dag, timeout, cfg.sat_solver);

        if (ir.status == TreeInterpStatus::RealCex) {
            res.status = LBool::UNSAT;
            res.cex = std::move(ir.cex);
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }

        auto add_itps_to_store = [&](const TreeInterpResult& tir,
                                     std::unordered_set<uint32_t>& refined_rels) -> uint32_t {
            uint32_t added = 0;
            for (const auto& [rid, itp] : tir.node_interpolants) {
                if (!itp) continue;
                uint32_t n = store.add_interpolant(rid, itp);
                if (n > 0) {
                    added += n;
                    refined_rels.insert(rid);
                }
            }
            return added;
        };

        std::unordered_set<uint32_t> refined_rels;
        uint32_t newly_added = 0;
        if (ir.status == TreeInterpStatus::Interpolated) {
            newly_added = add_itps_to_store(ir, refined_rels);
            if (newly_added == 0) {
                for (const auto& [rid, itp] : ir.node_interpolants) {
                    if (itp && store.add_predicate(rid, itp)) {
                        ++newly_added;
                        refined_rels.insert(rid);
                    }
                }
            }
        }

        // Fallback to plain tree interpolation if template interpolation added no new predicates
        if (newly_added == 0 && template_interp) {
            TreeInterpResult ir2 = ChcTreeInterpolator::interpolate(prob, dag, timeout, cfg.sat_solver);
            if (ir2.status == TreeInterpStatus::RealCex) {
                res.status = LBool::UNSAT;
                res.cex = std::move(ir2.cex);
                res.total_preds = static_cast<uint32_t>(store.total_preds());
                return res;
            }
            if (ir2.status == TreeInterpStatus::Interpolated) {
                newly_added = add_itps_to_store(ir2, refined_rels);
                if (newly_added == 0) {
                    // Add unsplit interpolants directly as predicates if conjunct splitting collided
                    for (const auto& [rid, itp] : ir2.node_interpolants) {
                        if (itp && store.add_predicate(rid, itp)) {
                            ++newly_added;
                            refined_rels.insert(rid);
                        }
                    }
                }
            }
            if (newly_added == 0) ir = std::move(ir2);
        }

        if (newly_added == 0) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = (ir.status == TreeInterpStatus::Failed)
                                     ? ("interp-failed: " + ir.error)
                                     : "refinement-stalled";
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }

        // Invalidate post# cache ONLY for relations that received new predicates
        for (uint32_t rid : refined_rels) {
            post_cache[rid].clear();
        }
        ++res.refinements;
    }
}

} // namespace helix::chc
