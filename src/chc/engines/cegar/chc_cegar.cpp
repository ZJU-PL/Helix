#include "chc/engines/cegar/chc_cegar.hpp"

#include "chc/engines/cegar/chc_loop_templates.hpp"
#include "chc/analysis/chc_accel.hpp"
#include "chc/engines/cegar/chc_template_interp.hpp"
#include "chc/analysis/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <deque>
#include <functional>
#include <queue>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

// Signed literal encoding over PredStore[rel_id]:
//   lit = (pid << 1) | sign, where sign == 0 => pred[pid], sign == 1 => not(pred[pid]).
inline uint32_t mk_lit(uint32_t pid, bool neg = false) noexcept {
    return (pid << 1) | (neg ? 1u : 0u);
}
inline uint32_t lit_pid(uint32_t lit) noexcept { return lit >> 1; }
inline bool lit_neg(uint32_t lit) noexcept { return (lit & 1u) != 0u; }

struct AbstractState {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    std::vector<uint32_t> lits;     // sorted signed predicate literals over PredStore[rel_id]
    uint64_t sig_hash = 0;
    uint32_t depth = 0;
    uint32_t clause_id = 0;
    std::vector<uint32_t> parents;  // parent AbstractState IDs matching clause.body
    bool active = true;
};

uint64_t hash_u32_vec(const std::vector<uint32_t>& ids) noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (uint32_t x : ids) {
        h ^= static_cast<uint64_t>(x) + 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

bool lit_subset(const std::vector<uint32_t>& sub, const std::vector<uint32_t>& sup) noexcept {
    if (sub.size() > sup.size()) return false;
    return std::includes(sup.begin(), sup.end(), sub.begin(), sub.end());
}

struct ExpansionTask {
    uint32_t priority = 0;   // smaller = higher priority
    bool is_query = false;
    bool is_accel = false;   // accelerated shortcuts pop before 1-step loop clauses at equal depth
    uint32_t clause_id = 0;
    std::vector<uint32_t> parent_sids;

    // Max-heap comparator (invert so smallest priority / queries / accel come first)
    bool operator<(const ExpansionTask& o) const noexcept {
        if (is_query != o.is_query) return !is_query; // queries first!
        if (priority != o.priority) return priority > o.priority;
        if (is_accel != o.is_accel) return !is_accel; // accelerated shortcuts before 1-step loops!
        return clause_id > o.clause_id;
    }
};

struct TaskKey {
    uint32_t clause_id = 0;
    std::vector<uint32_t> parent_sids;

    bool operator==(const TaskKey& o) const noexcept {
        return clause_id == o.clause_id && parent_sids == o.parent_sids;
    }
};

struct TaskKeyHash {
    size_t operator()(const TaskKey& k) const noexcept {
        uint64_t h = k.clause_id * 1099511628211ULL;
        h ^= hash_u32_vec(k.parent_sids) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return static_cast<size_t>(h);
    }
};

struct PostCacheKey {
    uint32_t clause_id = 0;
    std::vector<std::vector<uint32_t>> parent_lits;

    bool operator==(const PostCacheKey& o) const noexcept {
        return clause_id == o.clause_id && parent_lits == o.parent_lits;
    }
};

struct PostCacheKeyHash {
    size_t operator()(const PostCacheKey& k) const noexcept {
        uint64_t h = k.clause_id * 1099511628211ULL;
        for (const auto& v : k.parent_lits) {
            h ^= hash_u32_vec(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct PostCacheVal {
    bool feasible = false;
    bool is_disjunctive_split = false;
    std::vector<std::vector<uint32_t>> head_cubes; // 1 cube (Cartesian) or k cubes (disjunctive)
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

uint64_t hash_cex_dag(const CexDag& dag) noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (const CexDagNode& n : dag.nodes) {
        h ^= static_cast<uint64_t>(n.clause_id) + 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
        for (uint32_t ch : n.children) {
            h ^= static_cast<uint64_t>(ch) + 0x517cc1b727220a95ULL;
            h *= 1099511628211ULL;
        }
    }
    return h;
}

struct StoredCexEntry {
    CexDag dag;
    uint64_t sig = 0;
    std::unordered_set<uint32_t> rels;
};

} // namespace

CegarResult ChcCegar::solve(const ChcProblem& prob,
                            const CegarConfig& cfg,
                            const TimeoutHandler* timeout) {
    CegarResult res;
    Theory& th = *prob.th;

    // 0. Optional closed-form linear loop acceleration (sound shortcut clauses)
    AccelResult accel;
    const ChcProblem* work_prob_ptr = &prob;
    if (cfg.use_loop_acceleration && !prob.has_bv() && !prob.has_quantifiers_in_constraints()) {
        AccelConfig acfg;
        acfg.sat_solver = cfg.sat_solver;
        accel = ChcAccelerator::accelerate(prob, acfg, timeout);
        if (accel.num_accelerated > 0 && accel.problem) {
            work_prob_ptr = accel.problem.get();
            res.accel_clauses_added = accel.num_accelerated;
        }
    }
    const ChcProblem& work_prob = *work_prob_ptr;
    const uint32_t num_rels = static_cast<uint32_t>(work_prob.rels.size());
    const uint32_t num_clauses = static_cast<uint32_t>(work_prob.clauses.size());
    const uint32_t orig_clause_count = static_cast<uint32_t>(prob.clauses.size());
    auto is_accel_clause = [&](uint32_t ci) noexcept -> bool {
        return res.accel_clauses_added > 0 && ci >= orig_clause_count;
    };

    auto finish_real_cex = [&](ChcCounterexample raw_cex) -> CegarResult {
        if (res.accel_clauses_added > 0 && ChcAccelerator::cex_uses_accelerated(accel, raw_cex)) {
            ChcCounterexample orig_cex;
            if (!ChcAccelerator::expand_cex(prob, accel, raw_cex, orig_cex,
                                            timeout, cfg.sat_solver)) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "accel-cex-expansion-limit";
                return res;
            }
            res.status = LBool::UNSAT;
            res.cex = std::move(orig_cex);
            return res;
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(raw_cex);
        return res;
    };

    // 1. Initialize PredStore + seed initial predicates + shared Karr & Interval Mining
    PredStore store(work_prob);
    for (const auto& [rid, plist] : cfg.initial_preds) {
        for (Term* p : plist) store.add_predicate(rid, p);
    }

    std::vector<RelAffineInvariant> local_karr;
    const std::vector<RelAffineInvariant>* karr_ptr = cfg.precomputed_karr;
    if (!karr_ptr && (cfg.use_interval_mining || cfg.use_template_interp) &&
        (prob.has_ints() || prob.has_reals()) && !prob.has_bv() && prob.rels.size() <= 256) {
        local_karr = KarrAffineAnalyzer::analyze(prob, timeout);
        karr_ptr = &local_karr;
    }
    size_t total_arity_sum = 0;
    for (const RelSym& r : prob.rels) total_arity_sum += r.arity();
    if (cfg.use_interval_mining && (prob.has_ints() || prob.has_reals())) {
        // Avoid flooding PredStore with thousands of upfront predicates on huge-arity CFGs
        if (total_arity_sum <= 384) {
            IntervalPropagator::mine_predicates(prob, store, /*run_karr=*/(karr_ptr == nullptr));
        }
        if (karr_ptr) {
            const size_t max_karr_per_rel = (total_arity_sum > 384) ? 6u : ((prob.rels.size() > 48) ? 8u : 24u);
            for (const RelAffineInvariant& inv : *karr_ptr) {
                if (!inv.reachable || inv.rel_id >= num_rels) continue;
                size_t cnt = 0;
                for (const AffineEquality& eq : inv.equalities) {
                    if (cnt >= max_karr_per_rel) break;
                    if (eq.formula && store.add_predicate(inv.rel_id, eq.formula)) ++cnt;
                }
            }
        }
    }

    std::vector<size_t> initial_pred_counts(num_rels, 0);
    for (uint32_t r = 0; r < num_rels; ++r) {
        initial_pred_counts[r] = store.num_preds(r);
    }

    auto harvest_discovered_preds = [&]() {
        res.discovered_preds.clear();
        for (uint32_t r = 0; r < num_rels; ++r) {
            const auto& plist = store.preds(r);
            size_t added = 0;
            for (size_t i = initial_pred_counts[r]; i < plist.size() && added < 6u; ++i) {
                Term* p = plist[i];
                if (!p || dag_size(p) > 24 || term_has_leaked_aux_symbol(p)) continue;
                // Skip trivial single-variable equalities `(= v c)` that typically reflect init constants
                if (p->is_application() && p->as_app()->function()->name() == smtlib::EQUALS &&
                    p->as_app()->num_params() == 2) {
                    Term* a = p->as_app()->param(0);
                    Term* b = p->as_app()->param(1);
                    if ((a->is_variable() && b->is_constant()) ||
                        (b->is_variable() && a->is_constant())) {
                        continue;
                    }
                }
                res.discovered_preds[r].push_back(p);
                ++added;
            }
        }
    };

    auto finish_unknown = [&](std::string reason) -> CegarResult {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = std::move(reason);
        res.total_preds = static_cast<uint32_t>(store.total_preds());
        harvest_discovered_preds();
        return res;
    };

    auto state_formula_lits = [&](uint32_t rel_id, const std::vector<uint32_t>& lits) -> Term* {
        if (lits.empty()) return th.true_term();
        std::vector<Term*> parts;
        parts.reserve(lits.size());
        const auto& plist = store.preds(rel_id);
        for (uint32_t lit : lits) {
            Term* p = plist[lit_pid(lit)];
            parts.push_back(lit_neg(lit) ? th.mk_not(p) : p);
        }
        return mk_conj(th, parts);
    };

    auto instantiate_lits = [&](uint32_t rel_id, const std::vector<uint32_t>& lits,
                                std::span<Term* const> args) -> Term* {
        if (lits.empty()) return th.true_term();
        Term* sf = state_formula_lits(rel_id, lits);
        const auto& params = work_prob.rels[rel_id].canonical_params;
        if (params.empty() || args.empty()) return sf;
        std::unordered_map<TermVariable*, Term*> subst;
        size_t n = std::min(params.size(), args.size());
        subst.reserve(n * 2 + 1);
        for (size_t i = 0; i < n; ++i) subst[params[i]] = args[i];
        return substitute_term(th, sf, subst);
    };

    // 2. Analyze loops & build abstraction templates for Template Interpolation
    std::vector<RelLoopInfo> loop_info;
    std::vector<RelTemplates> rel_templates;
    std::unique_ptr<TemplateInterpolator> template_interp;
    if (cfg.use_template_interp) {
        loop_info = LoopDetector::analyze(prob);
        rel_templates = karr_ptr ? AbstractionBuilder::build(prob, loop_info, *karr_ptr)
                                 : AbstractionBuilder::build(prob, loop_info);
        template_interp = std::make_unique<TemplateInterpolator>(
            work_prob, loop_info, rel_templates, cfg.sat_solver);
    }

    // 3. Precompute body-relation -> (clause_id, body_slot) and head-relation -> producers
    std::vector<std::vector<std::pair<uint32_t, uint32_t>>> rel_uses(num_rels);
    std::vector<std::vector<uint32_t>> rel_producers(num_rels);
    std::vector<uint32_t> fact_and_ground_queries;
    for (uint32_t ci = 0; ci < num_clauses; ++ci) {
        const HornClause& c = work_prob.clauses[ci];
        if (c.head.has_value()) {
            rel_producers[c.head->rel_id].push_back(ci);
        }
        if (c.body.empty()) {
            fact_and_ground_queries.push_back(ci);
        } else {
            for (uint32_t bi = 0; bi < c.body.size(); ++bi) {
                rel_uses[c.body[bi].rel_id].emplace_back(ci, bi);
            }
        }
    }

    // Per-relation disjunctive abstraction enablement flag
    std::vector<bool> disjunctive_rel(num_rels, cfg.force_disjunctive_abstraction);

    // Persistent per-clause incremental workers & post# memoization cache
    std::vector<ClauseWorker> clause_workers(num_clauses);
    std::vector<std::unordered_map<PostCacheKey, PostCacheVal, PostCacheKeyHash>> post_cache(num_rels);
    // Query feasibility cache (never invalidated: query head is FALSE)
    std::unordered_map<PostCacheKey, bool, PostCacheKeyHash> query_cache;

    auto compute_post = [&](uint32_t ci,
                            const std::vector<AbstractState>& states,
                            const std::vector<uint32_t>& parent_sids,
                            PostCacheVal& out) -> bool {
        const HornClause& c = work_prob.clauses[ci];
        PostCacheKey key;
        key.clause_id = ci;
        key.parent_lits.reserve(parent_sids.size());
        for (uint32_t sid : parent_sids) {
            key.parent_lits.push_back(states[sid].lits);
        }

        if (c.is_query()) {
            if (auto it = query_cache.find(key); it != query_cache.end()) {
                out.feasible = it->second;
                out.is_disjunctive_split = false;
                out.head_cubes.clear();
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
            out.is_disjunctive_split = false;
            out.head_cubes.clear();
            return true;
        }

        ChcWorkerSolver& w = *cw.worker;
        w.push(1);
        std::vector<Term*> body_insts;
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            const AbstractState& ps = states[parent_sids[bi]];
            if (!ps.lits.empty()) {
                Term* inst = instantiate_lits(ps.rel_id, ps.lits, c.body[bi].args);
                w.assert_formula(inst);
                if (work_prob.has_datatypes()) body_insts.push_back(inst);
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
            out.is_disjunctive_split = false;
            out.head_cubes.clear();
            if (c.is_query()) query_cache.emplace(std::move(key), false);
            else post_cache[c.head->rel_id].emplace(std::move(key), out);
            return true;
        }
        if (sr == LBool::UNKNOWN) {
            w.pop(1);
            if (timeout && timeout->is_termination_requested()) return false;
            out.feasible = true;
            out.is_disjunctive_split = false;
            out.head_cubes = {{}};
            return true;
        }

        // SAT!
        out.feasible = true;
        out.is_disjunctive_split = false;
        out.head_cubes.clear();
        if (c.is_query()) {
            w.pop(1);
            query_cache.emplace(std::move(key), true);
            return true;
        }

        // Compute strongest conjunctive post-image over store.preds(head_rel) using SAT-model filtering
        const uint32_t head_rel = c.head->rel_id;
        const size_t n_preds = store.num_preds(head_rel);
        std::vector<Term*> inst_preds(n_preds, nullptr);
        std::vector<std::pair<uint32_t, Term*>> remaining;
        remaining.reserve(n_preds);
        for (uint32_t pid = 0; pid < n_preds; ++pid) {
            Term* inst = store.instantiate_pred(head_rel, pid, c.head->args);
            inst_preds[pid] = inst;
            Term* ev = w.eval(inst);
            if (ev != th.false_term()) {
                remaining.emplace_back(pid, inst);
            }
        }

        std::vector<uint32_t> base_pos_lits;
        std::vector<bool> is_base_pos(n_preds, false);
        while (!remaining.empty()) {
            if (timeout && timeout->is_termination_requested()) {
                w.pop(1);
                return false;
            }
            auto [pid, inst] = remaining.back();
            remaining.pop_back();
            w.push(1);
            w.assert_formula(th.mk_not(inst));
            if (work_prob.has_datatypes()) {
                std::vector<Term*> sz_axioms;
                Term* one_i[1] = {inst};
                ChcVerifier::collect_dt_size_axioms(th, one_i, sz_axioms);
                for (Term* ax : sz_axioms) w.assert_formula(ax);
            }
            LBool ir = w.check_sat();
            if (ir == LBool::UNSAT) {
                base_pos_lits.push_back(mk_lit(pid, false));
                is_base_pos[pid] = true;
                w.pop(1);
            } else if (ir == LBool::SAT) {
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
                w.pop(1);
            }
        }
        std::sort(base_pos_lits.begin(), base_pos_lits.end());

        // Optional bounded disjunctive post-image (AllSAT cover over indeterminate predicates)
        if (disjunctive_rel[head_rel] && n_preds > 0 && cfg.max_disjuncts_per_post >= 2) {
            // Pick up to max_disj_split_preds non-entailed predicates (newest first)
            std::vector<uint32_t> split_pids;
            for (size_t idx = n_preds; idx-- > 0 && split_pids.size() < cfg.max_disj_split_preds;) {
                uint32_t pid = static_cast<uint32_t>(idx);
                if (!is_base_pos[pid]) split_pids.push_back(pid);
            }

            if (!split_pids.empty()) {
                w.push(1);
                if (work_prob.has_datatypes()) {
                    std::vector<Term*> split_terms;
                    split_terms.reserve(split_pids.size());
                    for (uint32_t spid : split_pids) split_terms.push_back(inst_preds[spid]);
                    std::vector<Term*> sz_axioms;
                    ChcVerifier::collect_dt_size_axioms(th, split_terms, sz_axioms);
                    for (Term* ax : sz_axioms) w.assert_formula(ax);
                }

                std::vector<std::vector<uint32_t>> cubes;
                bool covered = false;
                for (uint32_t diter = 0; diter < cfg.max_disjuncts_per_post; ++diter) {
                    if (timeout && timeout->is_termination_requested()) {
                        w.pop(2);
                        return false;
                    }
                    LBool dr = w.check_sat();
                    if (dr == LBool::UNSAT) {
                        covered = true;
                        break;
                    }
                    if (dr != LBool::SAT) break;

                    std::vector<uint32_t> cube = base_pos_lits;
                    std::vector<Term*> block_disj;
                    block_disj.reserve(split_pids.size());
                    for (uint32_t spid : split_pids) {
                        Term* inst = inst_preds[spid];
                        Term* ev = w.eval(inst);
                        bool is_true = (ev == th.true_term());
                        cube.push_back(mk_lit(spid, !is_true));
                        block_disj.push_back(is_true ? th.mk_not(inst) : inst);
                    }
                    std::sort(cube.begin(), cube.end());
                    cubes.push_back(std::move(cube));
                    w.assert_formula(mk_disj(th, block_disj));
                }
                if (!covered && !cubes.empty()) {
                    if (w.check_sat() == LBool::UNSAT) covered = true;
                }
                w.pop(1);

                if (covered && !cubes.empty()) {
                    out.head_cubes = std::move(cubes);
                    out.is_disjunctive_split = (out.head_cubes.size() > 1);
                    w.pop(1);
                    post_cache[head_rel].emplace(std::move(key), out);
                    return true;
                }
            }
        }

        w.pop(1);
        out.head_cubes.push_back(std::move(base_pos_lits));
        post_cache[head_rel].emplace(std::move(key), out);
        return true;
    };

    // 4. Persistent ARG state for Incremental Local Invalidation (E2b)
    std::vector<AbstractState> states;
    std::vector<std::vector<uint32_t>> active_states(num_rels);
    std::vector<std::vector<uint32_t>> children_of;
    std::priority_queue<ExpansionTask> open_queue;
    std::vector<ExpansionTask> postponed_expansions;
    uint32_t active_state_count = 0;
    uint32_t cur_rel_cap = cfg.max_states_per_rel;

    auto reset_arg_full = [&]() {
        states.clear();
        for (auto& v : active_states) v.clear();
        children_of.clear();
        while (!open_queue.empty()) open_queue.pop();
        postponed_expansions.clear();
        active_state_count = 0;
        cur_rel_cap = cfg.max_states_per_rel;
        for (uint32_t ci : fact_and_ground_queries) {
            open_queue.push(ExpansionTask{0u, work_prob.clauses[ci].is_query(), is_accel_clause(ci), ci, {}});
        }
    };

    auto enqueue_successors = [&](uint32_t new_sid) {
        const uint32_t rid = states[new_sid].rel_id;
        const uint32_t d = states[new_sid].depth;
        for (const auto& [ci, slot] : rel_uses[rid]) {
            const HornClause& c = work_prob.clauses[ci];
            const bool acc_c = is_accel_clause(ci);
            if (c.body.size() == 1) {
                ExpansionTask task{d + 1, c.is_query(), acc_c, ci, {new_sid}};
                if (!c.is_query() && active_states[c.head->rel_id].size() >= cur_rel_cap) {
                    postponed_expansions.push_back(std::move(task));
                } else {
                    open_queue.push(std::move(task));
                }
            } else {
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
                        ExpansionTask task{max_d + 1, c.is_query(), acc_c, ci, combo};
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

    auto invalidate_local = [&](const std::unordered_set<uint32_t>& refined_rels,
                                uint32_t cex_query_cid,
                                const std::vector<uint32_t>& cex_query_parents) {
        // Fallback to clean full rebuild if incremental ARG disabled or tombstone bloat reached
        const size_t max_total_alloc =
            cfg.max_abstract_states > 0
                ? static_cast<size_t>(cfg.max_abstract_states) * 6u
                : std::max<size_t>(24576u, static_cast<size_t>(active_state_count) * 6u);
        if (!cfg.use_incremental_arg || states.size() >= max_total_alloc) {
            reset_arg_full();
            return;
        }

        // 1. Collect all states (active OR inactive backward-subsumed intermediates) whose
        //    relation is in `refined_rels`, plus ALL their downstream reachable descendants.
        //    Seeding all historical states of `refined_rels` guarantees that an active state
        //    derived through a backward-subsumed inactive intermediate of `r in refined_rels`
        //    is NEVER left stale!
        std::vector<uint32_t> stk;
        std::vector<bool> vis(states.size(), false);
        for (uint32_t sid = 0; sid < static_cast<uint32_t>(states.size()); ++sid) {
            if (refined_rels.count(states[sid].rel_id)) {
                vis[sid] = true;
                stk.push_back(sid);
            }
        }

        std::unordered_set<uint32_t> affected_rels = refined_rels;
        while (!stk.empty()) {
            uint32_t sid = stk.back();
            stk.pop_back();
            if (states[sid].active) {
                states[sid].active = false;
                --active_state_count;
                uint32_t rid = states[sid].rel_id;
                affected_rels.insert(rid);
                auto& act = active_states[rid];
                act.erase(std::remove(act.begin(), act.end(), sid), act.end());
            }
            for (uint32_t child : children_of[sid]) {
                if (!vis[child]) {
                    vis[child] = true;
                    stk.push_back(child);
                }
            }
        }

        ++res.incremental_invalidations;
        res.states_preserved += active_state_count;

        // 3. Filter surviving tasks from open_queue & postponed_expansions with deduplication
        std::unordered_set<TaskKey, TaskKeyHash> queued_keys;
        std::vector<ExpansionTask> kept_open;
        while (!open_queue.empty()) {
            ExpansionTask t = open_queue.top();
            open_queue.pop();
            bool ok = true;
            for (uint32_t psid : t.parent_sids) {
                if (!states[psid].active) { ok = false; break; }
            }
            if (ok && queued_keys.insert(TaskKey{t.clause_id, t.parent_sids}).second) {
                kept_open.push_back(std::move(t));
            }
        }
        std::vector<ExpansionTask> kept_postponed;
        for (auto& t : postponed_expansions) {
            bool ok = true;
            for (uint32_t psid : t.parent_sids) {
                if (!states[psid].active) { ok = false; break; }
            }
            if (ok && queued_keys.insert(TaskKey{t.clause_id, t.parent_sids}).second) {
                kept_postponed.push_back(std::move(t));
            }
        }
        for (auto& t : kept_open) open_queue.push(std::move(t));
        postponed_expansions = std::move(kept_postponed);

        auto push_dedup = [&](ExpansionTask task) {
            if (!queued_keys.insert(TaskKey{task.clause_id, task.parent_sids}).second) return;
            const HornClause& c = work_prob.clauses[task.clause_id];
            if (!c.is_query() && active_states[c.head->rel_id].size() >= cur_rel_cap) {
                postponed_expansions.push_back(std::move(task));
            } else {
                open_queue.push(std::move(task));
            }
        };

        // 4. Re-enqueue every clause producing into an affected relation for all surviving body tuples.
        //    (Guarantees previously forward/backward-subsumed transitions into affected_rels are
        //     never dropped, while unaffected relations reuse surviving subgraphs and caches!)
        for (uint32_t ar : affected_rels) {
            for (uint32_t ci : rel_producers[ar]) {
                const HornClause& c = work_prob.clauses[ci];
                const bool acc_c = is_accel_clause(ci);
                if (c.body.empty()) {
                    push_dedup(ExpansionTask{0u, false, acc_c, ci, {}});
                } else if (c.body.size() == 1) {
                    for (uint32_t psid : active_states[c.body[0].rel_id]) {
                        if (!states[psid].active) continue;
                        push_dedup(ExpansionTask{states[psid].depth + 1, false, acc_c, ci, {psid}});
                    }
                } else {
                    bool possible = true;
                    for (const RelApp& b : c.body) {
                        if (active_states[b.rel_id].empty()) { possible = false; break; }
                    }
                    if (!possible) continue;
                    std::vector<uint32_t> combo(c.body.size(), 0);
                    std::function<void(size_t, uint32_t)> enum_all = [&](size_t bi, uint32_t max_d) {
                        if (bi == c.body.size()) {
                            push_dedup(ExpansionTask{max_d + 1, false, acc_c, ci, combo});
                            return;
                        }
                        for (uint32_t osid : active_states[c.body[bi].rel_id]) {
                            if (!states[osid].active) continue;
                            combo[bi] = osid;
                            enum_all(bi + 1, std::max(max_d, states[osid].depth));
                        }
                    };
                    enum_all(0, 0);
                }
            }
        }

        // Defensively re-enqueue the triggering query if all its parents somehow survived
        bool q_parents_alive = true;
        uint32_t q_max_d = 0;
        for (uint32_t psid : cex_query_parents) {
            if (!states[psid].active) { q_parents_alive = false; break; }
            q_max_d = std::max(q_max_d, states[psid].depth + 1);
        }
        if (q_parents_alive) {
            push_dedup(ExpansionTask{q_max_d, true, false, cex_query_cid, cex_query_parents});
        }
    };

    auto build_cex_dag = [&](uint32_t q_cid,
                             const std::vector<uint32_t>& q_parents,
                             std::unordered_set<uint32_t>& out_rels) -> CexDag {
        CexDag dag;
        std::unordered_map<uint32_t, uint32_t> state_to_dag;
        std::function<uint32_t(uint32_t)> add_dag_node = [&](uint32_t sid) -> uint32_t {
            if (auto it = state_to_dag.find(sid); it != state_to_dag.end()) return it->second;
            const AbstractState& st = states[sid];
            out_rels.insert(st.rel_id);
            std::vector<uint32_t> ch;
            ch.reserve(st.parents.size());
            for (uint32_t psid : st.parents) ch.push_back(add_dag_node(psid));
            uint32_t did = static_cast<uint32_t>(dag.nodes.size());
            dag.nodes.push_back(CexDagNode{st.clause_id, std::move(ch)});
            state_to_dag[sid] = did;
            return did;
        };
        std::vector<uint32_t> root_ch;
        root_ch.reserve(q_parents.size());
        for (uint32_t psid : q_parents) root_ch.push_back(add_dag_node(psid));
        dag.root = static_cast<uint32_t>(dag.nodes.size());
        dag.nodes.push_back(CexDagNode{q_cid, std::move(root_ch)});
        return dag;
    };

    // Tracking for multi-CEX joint refinement & oscillation detection
    std::deque<StoredCexEntry> recent_cex_history;
    std::unordered_map<uint64_t, uint32_t> cex_sig_counts;
    std::vector<uint32_t> rel_refine_hits(num_rels, 0);

    // Seed initial ARG once before entering outer CEGAR loop
    reset_arg_full();

    // 5. CEGAR outer refinement loop
    while (true) {
        if (timeout && timeout->is_termination_requested()) {
            return finish_unknown(timeout->is_cancelled() ? "cancelled" : "timeout");
        }
        if (cfg.max_iterations > 0 && res.refinements >= cfg.max_iterations) {
            return finish_unknown("max-iterations");
        }

        bool found_cex = false;
        uint32_t cex_query_cid = 0;
        std::vector<uint32_t> cex_query_parents;
        bool aborted = false;

        // Inner abstract reachability exploration loop
        while (true) {
            if (open_queue.empty()) {
                if (postponed_expansions.empty()) break;
                cur_rel_cap *= 2;
                for (auto& t : postponed_expansions) open_queue.push(std::move(t));
                postponed_expansions.clear();
            }

            if (timeout && timeout->is_termination_requested()) {
                aborted = true;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                break;
            }
            if (cfg.max_abstract_states > 0 && active_state_count >= cfg.max_abstract_states) {
                aborted = true;
                res.reason_unknown = "max-abstract-states";
                break;
            }

            ExpansionTask task = open_queue.top();
            open_queue.pop();

            // Skip if any parent was deactivated by backward subsumption or invalidation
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

            if (post.is_disjunctive_split) {
                ++res.disjunctive_splits;
            }

            const uint32_t head_rel = work_prob.clauses[task.clause_id].head->rel_id;
            for (std::vector<uint32_t>& head_lits : post.head_cubes) {
                const uint64_t sh = hash_u32_vec(head_lits);

                // Forward subsumption check: is there an active state whose lits are a subset?
                bool subsumed = false;
                for (uint32_t osid : active_states[head_rel]) {
                    const AbstractState& old = states[osid];
                    if (!old.active) continue;
                    if (old.sig_hash == sh && old.lits == head_lits) {
                        subsumed = true;
                        break;
                    }
                    if (lit_subset(old.lits, head_lits)) {
                        subsumed = true;
                        break;
                    }
                }
                if (subsumed) continue;

                // Backward subsumption: deactivate strictly more-specific active states in-place.
                // Do NOT deactivate their descendants: `new` strictly generalizes `old`, so
                // descendants remain valid over-approximations and any sibling edge they
                // forward-subsumed is never orphaned! (Full invalidation walks all historical
                // states via `children_of` regardless of `.active`.)
                std::vector<uint32_t> to_deactivate;
                for (uint32_t osid : active_states[head_rel]) {
                    const AbstractState& old = states[osid];
                    if (old.active && lit_subset(head_lits, old.lits)) {
                        to_deactivate.push_back(osid);
                    }
                }
                for (uint32_t osid : to_deactivate) {
                    if (states[osid].active) {
                        states[osid].active = false;
                        --active_state_count;
                        auto& act = active_states[head_rel];
                        act.erase(std::remove(act.begin(), act.end(), osid), act.end());
                    }
                }

                // Activate new state
                AbstractState ns;
                ns.id = static_cast<uint32_t>(states.size());
                ns.rel_id = head_rel;
                ns.lits = std::move(head_lits);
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
                ++active_state_count;
                ++res.states_explored;

                enqueue_successors(nsid);
            }
        }

        if (aborted) {
            return finish_unknown(res.reason_unknown.empty() ? "aborted" : res.reason_unknown);
        }

        if (!found_cex) {
            // Fixed point reached without violating any query -> Synthesize inductive invariant!
            ChcSolution sol;
            for (uint32_t r = 0; r < num_rels; ++r) {
                std::vector<Term*> disj;
                for (uint32_t sid : active_states[r]) {
                    if (states[sid].active) {
                        disj.push_back(state_formula_lits(r, states[sid].lits));
                    }
                }
                Term* inv = simplify_chc_term(th, mk_disj(th, disj));
                sol.set(r, work_prob.rels[r].fn, work_prob.rels[r].canonical_params, inv);
            }
            res.status = LBool::SAT;
            res.solution = std::move(sol);
            res.total_preds = static_cast<uint32_t>(store.total_preds());
            return res;
        }

        // 6. Build primary CEX DAG (+ optional additional simultaneous/historical CEXs for E2a)
        std::unordered_set<uint32_t> primary_rels;
        CexDag primary_dag = build_cex_dag(cex_query_cid, cex_query_parents, primary_rels);
        const uint64_t primary_sig = hash_cex_dag(primary_dag);
        const uint32_t prev_sig_hits = cex_sig_counts[primary_sig]++;

        bool is_oscillating = (prev_sig_hits > 0);
        for (uint32_t rid : primary_rels) {
            if (++rel_refine_hits[rid] >= 2) is_oscillating = true;
        }

        std::vector<CexDag> batch_dags;
        batch_dags.push_back(primary_dag);
        std::unordered_set<uint64_t> batch_sigs{primary_sig};

        if (cfg.use_multi_cex_refinement && cfg.max_multi_cex_batch >= 2) {
            // Peek additional ready query tasks sitting at the top of open_queue
            std::vector<ExpansionTask> popped_queries;
            while (!open_queue.empty() && open_queue.top().is_query &&
                   batch_dags.size() < cfg.max_multi_cex_batch &&
                   popped_queries.size() < 6) {
                ExpansionTask qt = open_queue.top();
                open_queue.pop();
                popped_queries.push_back(qt);

                bool q_alive = true;
                for (uint32_t psid : qt.parent_sids) {
                    if (!states[psid].active) { q_alive = false; break; }
                }
                if (!q_alive) continue;

                PostCacheVal qpost;
                if (!compute_post(qt.clause_id, states, qt.parent_sids, qpost)) break;
                if (!qpost.feasible) continue;

                std::unordered_set<uint32_t> qrels;
                CexDag qdag = build_cex_dag(qt.clause_id, qt.parent_sids, qrels);
                uint64_t qsig = hash_cex_dag(qdag);
                if (batch_sigs.insert(qsig).second) {
                    batch_dags.push_back(std::move(qdag));
                }
            }
            // Restore popped query tasks so incremental invalidation drops/keeps them soundly
            for (auto& qt : popped_queries) open_queue.push(std::move(qt));

            // If oscillating, also pair with recent spurious CEX DAGs sharing a relation
            if (is_oscillating && batch_dags.size() < cfg.max_multi_cex_batch) {
                for (auto it = recent_cex_history.rbegin();
                     it != recent_cex_history.rend() && batch_dags.size() < cfg.max_multi_cex_batch;
                     ++it) {
                    if (batch_sigs.count(it->sig)) continue;
                    bool shares_rel = false;
                    for (uint32_t r : it->rels) {
                        if (primary_rels.count(r)) { shares_rel = true; break; }
                    }
                    if (shares_rel) {
                        batch_sigs.insert(it->sig);
                        batch_dags.push_back(it->dag);
                    }
                }
            }
        }

        // Helper to insert interpolants into PredStore without inserting redundant AND-wrappers
        auto add_itp_pairs = [&](const std::vector<std::pair<uint32_t, Term*>>& pairs,
                                 bool fallback_unsplit_if_zero,
                                 std::unordered_set<uint32_t>& refined_rels) -> uint32_t {
            uint32_t added = 0;
            for (const auto& [rid, itp] : pairs) {
                if (!itp) continue;
                uint32_t n = store.add_interpolant(rid, itp);
                if (n > 0) {
                    added += n;
                    refined_rels.insert(rid);
                }
            }
            if (added == 0 && fallback_unsplit_if_zero) {
                for (const auto& [rid, itp] : pairs) {
                    if (!itp) continue;
                    // Only add unsplit non-AND formulas (e.g. disjunctive clauses) if splitting collided
                    if (itp->is_application() && itp->as_app()->function()->name() == smtlib::AND) {
                        continue;
                    }
                    if (store.add_predicate(rid, itp)) {
                        ++added;
                        refined_rels.insert(rid);
                    }
                }
            }
            return added;
        };

        std::unordered_set<uint32_t> refined_rels;
        uint32_t newly_added = 0;
        std::string last_interp_error;

        // 7a. Primary interpolation: template interpolation first unless exact CEX is stuck repeating
        if (template_interp && prev_sig_hits < 2) {
            TreeInterpResult tir = template_interp->interpolate(primary_dag, timeout);
            if (tir.status == TreeInterpStatus::RealCex) {
                res.total_preds = static_cast<uint32_t>(store.total_preds());
                return finish_real_cex(std::move(tir.cex));
            }
            if (tir.status == TreeInterpStatus::Interpolated) {
                newly_added += add_itp_pairs(tir.node_interpolants, true, refined_rels);
            } else if (!tir.error.empty()) {
                last_interp_error = tir.error;
            }
        }

        // 7b. Multi-CEX joint refinement when primary interpolation stalled, exact CEX repeated
        //     multiple times (oscillation), or when running without template interpolation on an
        //     alternating multi-path relation. Prefer compact joint predicates first to avoid
        //     bloating PredStore with redundant per-tree predicates.
        bool heavy_oscillation = false;
        for (uint32_t rid : primary_rels) {
            if (rel_refine_hits[rid] >= 4) { heavy_oscillation = true; break; }
        }
        const bool run_multi =
            cfg.use_multi_cex_refinement && batch_dags.size() >= 2 &&
            (newly_added == 0 || prev_sig_hits >= 2 ||
             (heavy_oscillation && !template_interp));
        if (run_multi) {
            ++res.multi_cex_refinements;
            MultiCexInterpResult mir = ChcTreeInterpolator::interpolate_multi(
                work_prob, batch_dags, timeout, cfg.sat_solver);
            if (mir.status == TreeInterpStatus::RealCex) {
                res.total_preds = static_cast<uint32_t>(store.total_preds());
                return finish_real_cex(std::move(mir.cex));
            }
            if (mir.status == TreeInterpStatus::Interpolated) {
                uint32_t j_added = add_itp_pairs(mir.joint_interpolants, true, refined_rels);
                newly_added += j_added;
                if (newly_added == 0) {
                    newly_added += add_itp_pairs(mir.rel_interpolants, true, refined_rels);
                }
            } else if (!mir.error.empty()) {
                last_interp_error = mir.error;
            }
        }

        // 7c. Plain tree interpolation fallback if no new predicates were added yet
        if (newly_added == 0) {
            TreeInterpResult ir2 = ChcTreeInterpolator::interpolate(
                work_prob, primary_dag, timeout, cfg.sat_solver);
            if (ir2.status == TreeInterpStatus::RealCex) {
                res.total_preds = static_cast<uint32_t>(store.total_preds());
                return finish_real_cex(std::move(ir2.cex));
            }
            if (ir2.status == TreeInterpStatus::Interpolated) {
                newly_added += add_itp_pairs(ir2.node_interpolants, true, refined_rels);
            } else if (!ir2.error.empty()) {
                last_interp_error = ir2.error;
            }
        }

        // 7d. Bounded disjunctive abstraction promotion when Cartesian post# stalls or oscillates
        bool promoted_disj = false;
        if (cfg.use_disjunctive_abstraction) {
            if (newly_added == 0) {
                for (uint32_t rid : primary_rels) {
                    if (!disjunctive_rel[rid] && store.num_preds(rid) > 0) {
                        disjunctive_rel[rid] = true;
                        refined_rels.insert(rid);
                        promoted_disj = true;
                    }
                }
            } else if (prev_sig_hits >= 2) {
                for (uint32_t rid : primary_rels) {
                    if (!disjunctive_rel[rid] && rel_refine_hits[rid] >= 4 &&
                        store.num_preds(rid) >= 2 && store.num_preds(rid) <= 16) {
                        disjunctive_rel[rid] = true;
                        refined_rels.insert(rid);
                        promoted_disj = true;
                    }
                }
            }
        }

        if (newly_added == 0 && !promoted_disj) {
            return finish_unknown(!last_interp_error.empty()
                                      ? ("interp-failed: " + last_interp_error)
                                      : "refinement-stalled");
        }

        // Record primary DAG in rolling history for future multi-CEX joint refinement
        recent_cex_history.push_back(StoredCexEntry{std::move(primary_dag), primary_sig, primary_rels});
        if (recent_cex_history.size() > 6) recent_cex_history.pop_front();

        // Invalidate ONLY feasible post# cache entries for relations in `refined_rels`
        // (infeasible entries remain permanently valid; unaffected relations keep all entries!)
        for (uint32_t rid : refined_rels) {
            auto& pc = post_cache[rid];
            for (auto it = pc.begin(); it != pc.end();) {
                if (it->second.feasible) it = pc.erase(it);
                else ++it;
            }
        }

        // E2b: Incremental local ARG invalidation (preserving unaffected subgraphs!)
        invalidate_local(refined_rels, cex_query_cid, cex_query_parents);
        ++res.refinements;
    }
}

} // namespace helix::chc
