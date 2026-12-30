#include "chc/engines/spacer/chc_spacer.hpp"
#include "chc/engines/spacer/chc_spacer_internal.hpp"

#include "chc/analysis/chc_karr.hpp"
#include "chc/engines/spacer/chc_spacer_iuc.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <chrono>
#include <functional>
#include <unordered_set>

namespace helix::chc {

namespace spacer_detail {

SpacerEngine::SpacerEngine(const ChcProblem& prob_in, const SpacerConfig& cfg_in,
                           const TimeoutHandler* timeout_in)
    : prob(prob_in),
      cfg(cfg_in),
      timeout(timeout_in),
      th(*prob_in.th),
      num_rels(static_cast<uint32_t>(prob_in.rels.size())),
      prop(prob_in, timeout_in, cfg_in.sat_solver),
      problem_int_consts(collect_problem_int_constants(prob_in)),
      problem_rat_consts(collect_problem_rational_constants(prob_in, 96u)),
      rel_lemmas(num_rels),
      lemma_idx_map(num_rels),
      drift_buckets(num_rels),
      gg_enabled(cfg_in.use_global_guidance && (prob_in.has_ints() || prob_in.has_reals()) && !prob_in.has_bv()),
      prob_is_linear(prob_in.is_linear()),
      guide(prob_in, make_gg_cfg(cfg_in)),
      rel_max_clause_dag(num_rels, 0),
      rel_total_clause_dag(num_rels, 0),
      rel_has_body_clause(num_rels, false),
      rel_nonfact_clauses(num_rels),
      rel_body_rels_uniq(num_rels),
      gg_failed_cache(num_rels),
      rel_nonneg_seeded(num_rels, false),
      seeded_hint_seen(num_rels) {
    for (uint32_t r = 0; r < num_rels; ++r) {
        std::unordered_set<uint32_t> brels;
        max_problem_arity = std::max<size_t>(max_problem_arity, prob.rels[r].arity());
        for (uint32_t ci : prop.head_clauses(r)) {
            const HornClause& c = prob.clauses[ci];
            size_t d = c.constraint ? dag_size(c.constraint) : 1u;
            rel_max_clause_dag[r] = std::max(rel_max_clause_dag[r], d);
            rel_total_clause_dag[r] += d;
            if (!c.body.empty()) {
                rel_has_body_clause[r] = true;
                rel_nonfact_clauses[r].push_back(ci);
                for (const RelApp& b : c.body) brels.insert(b.rel_id);
            }
        }
        max_problem_rel_dag = std::max(max_problem_rel_dag, rel_total_clause_dag[r]);
        rel_body_rels_uniq[r].assign(brels.begin(), brels.end());
    }
    compact_linear =
        prob_is_linear && max_problem_rel_dag <= 150 && max_problem_arity <= 8;
}

bool SpacerEngine::can_fire_nonfact_must(uint32_t r) const {
    for (uint32_t ci : rel_nonfact_clauses[r]) {
        const HornClause& c = prob.clauses[ci];
        bool ok = true;
        for (const RelApp& b : c.body) {
            if (prop.reach_facts_for(b.rel_id).empty()) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}

uint64_t SpacerEngine::rel_body_rf_epoch(uint32_t r) const {
    uint64_t sum = 0;
    for (uint32_t br : rel_body_rels_uniq[r]) {
        sum += static_cast<uint64_t>(prop.reach_facts_for(br).size());
    }
    return sum;
}

uint8_t SpacerEngine::gg_rel_tier(uint32_t r) const {
    size_t nhc = prop.head_clauses(r).size();
    size_t cost = rel_total_clause_dag[r];
    size_t maxd = rel_max_clause_dag[r];
    size_t ar = prob.rels[r].arity();
    if (nhc == 0 || ar == 0 || ar > 24) return 3;
    if (!prob_is_linear) {
        if (nhc <= 6 && maxd <= 80 && cost <= 200 && ar <= 6) return 0;
        return 3;
    }
    if (nhc <= 6 && cost <= 400 && ar <= 12) return 0;
    if (nhc <= 24 && cost <= 1200 && ar <= 16) return 1;
    if (nhc <= 64 && cost <= 3000 && ar <= 20) return 2;
    return 3;
}

bool SpacerEngine::gg_budget_ok() const {
    uint32_t dyn_max_ver =
        compact_linear
            ? (480u + 48u * std::min<uint32_t>(gg_lemmas_absorbed, 12u))
            : (prob_is_linear ? 256u : (96u + 24u * std::min<uint32_t>(gg_lemmas_absorbed, 6u)));
    uint64_t dyn_max_cc = compact_linear ? 4096u : (prob_is_linear ? 1536u : 1024u);
    if (gg_verifications >= dyn_max_ver || gg_clause_checks >= dyn_max_cc) {
        return false;
    }
    if (!prob_is_linear) {
        int64_t nl_cap = (gg_lemmas_absorbed >= 2) ? 250000 : 80000;
        return gg_elapsed_us < nl_cap;
    }
    if (!compact_linear) {
        // Large-arity / large-DAG linear state machines (e.g. VMT Lustre): strict cap so
        // GG never steals time from core PDR while still capturing quick Subsume/Conjecture wins.
        if (gg_elapsed_us >= 120000 && gg_lemmas_absorbed == 0) return false;
        int64_t max_big_us = 250000;
        if (timeout && timeout->has_timeout()) {
            max_big_us = std::min<int64_t>(max_big_us, std::max<int64_t>(120000, timeout->remaining_ms() * 120));
        }
        return gg_elapsed_us < max_big_us;
    }
    int64_t max_gg_us = (gg_lemmas_absorbed > 0 || max_problem_rel_dag <= 120) ? 1800000 : 900000;
    if (timeout && timeout->has_timeout()) {
        max_gg_us = std::min<int64_t>(max_gg_us, std::max<int64_t>(300000, timeout->remaining_ms() * 600));
    }
    return gg_elapsed_us < max_gg_us;
}

std::vector<std::vector<std::vector<Term*>>> SpacerEngine::export_frames(uint32_t max_lvl) const {
    std::vector<std::vector<std::vector<Term*>>> out(num_rels);
    for (uint32_t r = 0; r < num_rels; ++r) {
        out[r].resize(max_lvl + 2);
        for (const LemmaEntry& le : rel_lemmas[r]) {
            uint32_t hi = (le.max_level == ChcPropSolver::INF_LEVEL)
                              ? (max_lvl + 1)
                              : std::min<uint32_t>(le.max_level, max_lvl + 1);
            for (uint32_t lv = 1; lv <= hi; ++lv) {
                out[r][lv].push_back(le.formula);
            }
        }
    }
    return out;
}

bool SpacerEngine::add_lemma_up_to(uint32_t r, uint32_t lvl, Term* lemma) {
    lemma = simplify_chc_term(th, lemma);
    if (!lemma || lemma == th.true_term() || term_has_leaked_aux_symbol(lemma)) return false;
    if (lvl == 0) return false;
    auto& idx_map = lemma_idx_map[r];
    auto it = idx_map.find(lemma);
    if (it != idx_map.end()) {
        LemmaEntry& existing = rel_lemmas[r][it->second];
        if (existing.max_level == ChcPropSolver::INF_LEVEL ||
            (lvl != ChcPropSolver::INF_LEVEL && lvl <= existing.max_level)) {
            return false;
        }
        existing.max_level = lvl;
        prop.add_lemma(r, lvl, lemma);
        if (lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
        return true;
    }
    size_t pos = rel_lemmas[r].size();
    rel_lemmas[r].push_back(LemmaEntry{lemma, lvl});
    idx_map[lemma] = pos;
    prop.add_lemma(r, lvl, lemma);
    if (lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
    ++res.lemmas_learned;
    return true;
}

std::vector<Term*> SpacerEngine::active_lemmas_at(uint32_t r, uint32_t lvl) const {
    std::vector<Term*> out;
    if (lvl == 0) {
        out.push_back(th.false_term());
        return out;
    }
    for (const LemmaEntry& le : rel_lemmas[r]) {
        if (le.max_level == ChcPropSolver::INF_LEVEL || le.max_level >= lvl) {
            out.push_back(le.formula);
        }
    }
    return out;
}

Term* SpacerEngine::frame_formula(uint32_t r, uint32_t lvl, std::span<Term* const> args) const {
    if (lvl == 0) return th.false_term();
    auto ls = active_lemmas_at(r, lvl);
    if (ls.empty()) return th.true_term();
    Term* conj = mk_conj(th, ls);
    const auto& params = prob.rels[r].canonical_params;
    if (params.empty() || args.empty()) return conj;
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(params.size() * 2 + 1);
    for (size_t i = 0; i < params.size() && i < args.size(); ++i) subst[params[i]] = args[i];
    return substitute_term(th, conj, subst);
}

ChcCounterexample SpacerEngine::build_cex_from_reach(uint32_t query_cid, const std::vector<uint32_t>& body_rids) const {
    ChcCounterexample cex;
    cex.valid = true;
    const auto& all_rf = prop.all_reach_facts();
    std::unordered_map<uint32_t, uint32_t> r2n;
    std::function<uint32_t(uint32_t)> add_r = [&](uint32_t rid) -> uint32_t {
        if (auto it = r2n.find(rid); it != r2n.end()) return it->second;
        const ReachFact& rf = all_rf[rid];
        std::vector<uint32_t> ch;
        for (uint32_t cr : rf.child_reach_ids) ch.push_back(add_r(cr));
        uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
        CexNode node;
        node.id = nid;
        node.clause_id = rf.clause_id;
        node.head_instance = RelApp{rf.rel_id, rf.concrete_args};
        node.children = std::move(ch);
        cex.nodes.push_back(std::move(node));
        r2n[rid] = nid;
        return nid;
    };
    std::vector<uint32_t> rch;
    for (uint32_t br : body_rids) rch.push_back(add_r(br));
    CexNode root;
    root.id = static_cast<uint32_t>(cex.nodes.size());
    root.clause_id = query_cid;
    root.children = std::move(rch);
    cex.root = root.id;
    cex.nodes.push_back(std::move(root));
    return cex;
}

void SpacerEngine::verify_and_seed_initial(uint32_t rid, Term* l, bool inductive_only) {
    if (rid >= num_rels || !l || l == th.true_term() || term_has_leaked_aux_symbol(l)) return;
    if (timeout && timeout->is_termination_requested()) return;
    const auto& cparams = prob.rels[rid].canonical_params;
    std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
    for (TermVariable* fv : l->free_vars()) {
        if (!allowed.count(fv)) return;
    }
    std::vector<Term*> neg_lits;
    negate_lemma_to_cube_lits(th, l, neg_lits);
    PropCheckResult cr = prop.check_rel_transition(rid, 0, neg_lits, false);
    if (cr.status != LBool::UNSAT) return;
    uint32_t seed_lvl = cr.block_level > 0 ? cr.block_level : 1u;
    if (inductive_only) {
        if (seed_lvl != ChcPropSolver::INF_LEVEL) {
            if (prop.head_clauses(rid).size() > 16 || cparams.size() > 16 ||
                rel_total_clause_dag[rid] > 600) {
                return;
            }
            PropCheckResult ir = prop.check_rel_transition(
                rid, ChcPropSolver::INF_LEVEL, neg_lits, /*use_self_inductive=*/true);
            if (ir.status != LBool::UNSAT) return;
            seed_lvl = ChcPropSolver::INF_LEVEL;
        }
        add_lemma_up_to(rid, ChcPropSolver::INF_LEVEL, l);
        return;
    }
    if (seed_lvl != ChcPropSolver::INF_LEVEL && gg_enabled && prob_is_linear &&
        init_inf_checks < 24u && prop.head_clauses(rid).size() <= 6 &&
        cparams.size() <= 10 && rel_total_clause_dag[rid] <= 400) {
        ++init_inf_checks;
        PropCheckResult ir = prop.check_rel_transition(
            rid, ChcPropSolver::INF_LEVEL, neg_lits, /*use_self_inductive=*/true);
        if (ir.status == LBool::UNSAT) {
            seed_lvl = ChcPropSolver::INF_LEVEL;
        }
    }
    add_lemma_up_to(rid, seed_lvl, l);
}

Term* SpacerEngine::project_clause_slot_mbp(const HornClause& c,
                                            size_t target_bi,
                                            uint32_t body_lvl,
                                            Term* head_cube,
                                            std::span<const int8_t> slot_modes,
                                            std::span<const uint32_t> must_rids,
                                            const mbp::EvalFn& raw_eval_fn,
                                            bool force_no_mbp) {
    mbp::EvalFn eval_fn = make_cached_eval(th, raw_eval_fn);
    const RelApp& tb = c.body[target_bi];
    const auto& bparams = prob.rels[tb.rel_id].canonical_params;
    std::vector<Term*> pforms;
    if (c.constraint && c.constraint != th.true_term()) {
        pforms.push_back(c.constraint);
    }
    if (head_cube && head_cube != th.true_term() && c.head.has_value()) {
        const auto& hparams = prob.rels[c.head->rel_id].canonical_params;
        std::unordered_map<TermVariable*, Term*> hsub;
        hsub.reserve(hparams.size() * 2 + 1);
        for (size_t i = 0; i < hparams.size() && i < c.head->args.size(); ++i) {
            hsub[hparams[i]] = c.head->args[i];
        }
        pforms.push_back(substitute_term(th, head_cube, hsub));
    }

    // Constrain all OTHER body slots (MUST -> exact concrete ReachFact; MAY -> F[body_lvl]).
    const auto& all_rf = prop.all_reach_facts();
    for (size_t j = 0; j < c.body.size(); ++j) {
        if (j == target_bi) continue;
        int8_t mode = (j < slot_modes.size()) ? slot_modes[j] : ChcPropSolver::SLOT_MAY;
        if (mode == ChcPropSolver::SLOT_MUST && j < must_rids.size() &&
            must_rids[j] < all_rf.size()) {
            const ReachFact& rf = all_rf[must_rids[j]];
            for (size_t a = 0; a < c.body[j].args.size() && a < rf.concrete_args.size(); ++a) {
                pforms.push_back(th.mk_eq(c.body[j].args[a], rf.concrete_args[a]));
            }
        }
    }
    for (size_t j = 0; j < c.body.size(); ++j) {
        if (j == target_bi) continue;
        int8_t mode = (j < slot_modes.size()) ? slot_modes[j] : ChcPropSolver::SLOT_MAY;
        if (mode == ChcPropSolver::SLOT_MUST) continue;
        if (body_lvl == 0) continue;

        uint32_t jrel = c.body[j].rel_id;
        auto ls = active_lemmas_at(jrel, body_lvl);
        if (ls.empty()) continue;

        // Keep full F[body_lvl](B_j) on compact frames (preserves complete MBP guidance!);
        // only compress into model-true implicants when a relation accumulates > 48 lemmas.
        if (ls.size() <= 48) {
            Term* ff = frame_formula(jrel, body_lvl, c.body[j].args);
            if (ff && ff != th.true_term()) pforms.push_back(ff);
            continue;
        }

        const auto& jparams = prob.rels[jrel].canonical_params;
        std::unordered_map<TermVariable*, Term*> jsub;
        jsub.reserve(jparams.size() * 2 + 1);
        for (size_t i = 0; i < jparams.size() && i < c.body[j].args.size(); ++i) {
            jsub[jparams[i]] = c.body[j].args[i];
        }

        std::vector<std::pair<size_t, Term*>> picked;
        picked.reserve(std::min<size_t>(ls.size(), 48));
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_imp;
        for (Term* lem : ls) {
            if (!lem || lem == th.true_term() || dag_size(lem) > 96) continue;
            Term* inst = jsub.empty() ? lem : substitute_term(th, lem, jsub);
            if (!inst || inst == th.true_term()) continue;

            std::vector<Term*> disjs;
            flatten_disjunction(inst, disjs);
            Term* chosen = nullptr;
            if (disjs.size() == 1) {
                if (eval_fn(disjs[0]) != th.false_term()) chosen = disjs[0];
            } else {
                size_t best_sz = SIZE_MAX;
                for (Term* d : disjs) {
                    size_t dsz = dag_size(d);
                    if (dsz >= best_sz) continue;
                    if (eval_fn(d) == th.true_term()) {
                        best_sz = dsz;
                        chosen = d;
                    }
                }
                if (!chosen && dag_size(inst) <= 48) chosen = inst;
            }
            if (chosen && seen_imp.insert(chosen).second) {
                picked.emplace_back(dag_size(chosen), chosen);
            }
        }
        if (picked.size() > 48) {
            std::nth_element(picked.begin(), picked.begin() + 48, picked.end(),
                             [](const auto& a, const auto& b) { return a.first < b.first; });
            picked.resize(48);
        }
        for (const auto& [_, t] : picked) pforms.push_back(t);
    }

    for (size_t a = 0; a < bparams.size() && a < tb.args.size(); ++a) {
        pforms.push_back(th.mk_eq(bparams[a], tb.args[a]));
    }

    Term* cube = project_cube_mbp(th, eval_fn, pforms, bparams, c.vars,
                                  cfg.use_mbp && !force_no_mbp);
    if (c.body.size() > 1) {
        cube = separate_from_reach_facts(th, prob, prop, tb.rel_id, cube, eval_fn);
    }
    return cube;
}

uint32_t SpacerEngine::enqueue_persistent_pob(
    uint32_t rel_id,
    uint32_t lvl,
    uint32_t depth,
    Term* cube,
    uint32_t parent_id,
    bool is_conj,
    uint8_t conj_gen,
    std::vector<Term*> mvals,
    std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>& pq,
    uint32_t& wave_pob_steps) {
    if (!is_conj) {
        PersistentPobKey key{rel_id, cube};
        auto it = persistent_pob_table.find(key);
        if (it != persistent_pob_table.end()) {
            uint32_t eid = it->second;
            Pob& ep = persistent_pobs[eid];
            // Already proven blocked at >= target level?
            if (ep.blocked_level == ChcPropSolver::INF_LEVEL ||
                (lvl > 0 && ep.blocked_level >= lvl)) {
                ++wave_pob_steps;
                return UINT32_MAX;
            }
            // Already waiting in priority queue at <= target level?
            if (ep.in_queue && ep.level <= lvl) {
                ++wave_pob_steps;
                return eid;
            }
            // Reuse existing POB in place when not currently inside the heap!
            if (!ep.in_queue) {
                ep.parent_id = parent_id;
                ep.level = lvl;
                ep.depth = depth;
                ep.closed = false;
                ep.in_queue = true;
                if (!mvals.empty()) ep.model_vals = std::move(mvals);
                pq.push(eid);
                ++wave_pob_steps;
                return eid;
            }
            // Otherwise `ep` is already queued at a strictly higher level: allocate a lower-level
            // node without mutating heap keys in place, and point the table at it.
        }
        uint32_t npid = static_cast<uint32_t>(persistent_pobs.size());
        Pob np;
        np.id = npid;
        np.parent_id = parent_id;
        np.rel_id = rel_id;
        np.level = lvl;
        np.depth = depth;
        np.cube = cube;
        np.closed = false;
        np.is_conjecture = false;
        np.conj_gen = 0;
        np.last_must_rf_epoch = UINT64_MAX;
        np.model_vals = std::move(mvals);
        np.blocked_level = 0;
        np.in_queue = true;
        persistent_pobs.push_back(std::move(np));
        persistent_pob_table[key] = npid;
        pq.push(npid);
        ++wave_pob_steps;
        return npid;
    }
    uint32_t npid = static_cast<uint32_t>(persistent_pobs.size());
    Pob np;
    np.id = npid;
    np.parent_id = parent_id;
    np.rel_id = rel_id;
    np.level = lvl;
    np.depth = depth;
    np.cube = cube;
    np.closed = false;
    np.is_conjecture = true;
    np.conj_gen = conj_gen;
    np.last_must_rf_epoch = UINT64_MAX;
    np.model_vals = std::move(mvals);
    np.blocked_level = 0;
    np.in_queue = true;
    persistent_pobs.push_back(std::move(np));
    pq.push(npid);
    ++wave_pob_steps;
    return npid;
}

bool SpacerEngine::expand_nonlinear_predecessor(
    bool is_query,
    uint32_t rel_or_qidx,
    uint32_t clause_local_idx,
    uint32_t clause_id,
    uint32_t body_lvl,
    Term* head_cube,
    const std::vector<Term*>& head_cube_lits,
    uint32_t parent_pob_id,
    uint32_t child_depth,
    bool child_is_conjecture,
    uint8_t child_conj_gen,
    std::vector<Pob>& /*pobs*/,
    std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>& pq,
    uint32_t& total_pobs_created) {
    const HornClause& c = prob.clauses[clause_id];
    const size_t m = c.body.size();

    auto run_split = [&](const std::vector<int8_t>& modes) -> PropCheckResult {
        if (is_query) {
            return prop.check_query_may_must(rel_or_qidx, body_lvl, modes);
        }
        return prop.check_rel_clause_may_must(
            rel_or_qidx, clause_local_idx, body_lvl, modes, head_cube_lits);
    };

    auto push_for_slot = [&](size_t target_k,
                             const std::vector<int8_t>& modes,
                             const std::vector<uint32_t>& must_rids) {
        uint32_t target_rel = c.body[target_k].rel_id;
        mbp::EvalFn ev = is_query
                             ? prop.make_query_model_eval(rel_or_qidx, static_cast<int>(target_k))
                             : prop.make_rel_model_eval(rel_or_qidx, clause_local_idx, static_cast<int>(target_k));
        Term* pred_cube = project_clause_slot_mbp(
            c, target_k, body_lvl, head_cube, modes, must_rids, ev);
        // Safeguard against any MBP corner case producing an over-strong cube already blocked
        // in F[body_lvl]: cleanly fall back to the exact model-value cube!
        if (body_lvl > 0 && pred_cube && pred_cube != th.true_term()) {
            std::vector<Term*> plits;
            flatten_conjunction(pred_cube, plits);
            if (!plits.empty() &&
                prop.is_blocked_in_frame(target_rel, body_lvl, plits) == LBool::UNSAT) {
                pred_cube = project_clause_slot_mbp(
                    c, target_k, body_lvl, head_cube, modes, must_rids, ev, /*force_no_mbp=*/true);
            }
        }
        std::vector<Term*> mvals = (gg_enabled && gg_budget_ok() && gg_rel_tier(target_rel) < 3)
                                       ? extract_rel_model_vals(prob, target_rel, ev)
                                       : std::vector<Term*>{};
        enqueue_persistent_pob(target_rel, body_lvl, child_depth, pred_cube, parent_pob_id,
                               child_is_conjecture, child_conj_gen, std::move(mvals),
                               pq, total_pobs_created);
    };

    // Pass 1: Prefer (m - 1) MUST slots + 1 (MAY & !MUST) slot so MBP fixes m-1 slots to ReachFacts!
    // Preserves natural clause order `0..m-1` by default, switching to ascending ReachFact
    // count ONLY on severe starvation (`max_rf >= 8 && max_rf >= 4 * min_rf`).
    std::vector<size_t> pass1_order(m);
    size_t min_rf = SIZE_MAX, max_rf = 0;
    for (size_t k = 0; k < m; ++k) {
        pass1_order[k] = k;
        size_t rfs = prop.reach_facts_for(c.body[k].rel_id).size();
        if (rfs < min_rf) min_rf = rfs;
        if (rfs > max_rf) max_rf = rfs;
    }
    if (max_rf >= 8 && max_rf >= 4 * std::max<size_t>(1u, min_rf)) {
        std::stable_sort(pass1_order.begin(), pass1_order.end(), [&](size_t a, size_t b) {
            return prop.reach_facts_for(c.body[a].rel_id).size() <
                   prop.reach_facts_for(c.body[b].rel_id).size();
        });
    }
    for (size_t k : pass1_order) {
        if (timeout && timeout->is_termination_requested()) return false;
        bool others_have_rf = true;
        for (size_t j = 0; j < m; ++j) {
            if (j != k && prop.reach_facts_for(c.body[j].rel_id).empty()) {
                others_have_rf = false;
                break;
            }
        }
        if (!others_have_rf) continue;
        std::vector<int8_t> modes(m, ChcPropSolver::SLOT_MUST);
        modes[k] = ChcPropSolver::SLOT_MAY_NOT_MUST;
        PropCheckResult sr = run_split(modes);
        if (sr.status == LBool::SAT) {
            push_for_slot(k, modes, sr.must_reach_ids);
            return true;
        }
    }

    // Pass 2: Complete deterministic partition scan: prefix [0..k-1] MUST, slot k (MAY & !MUST),
    // suffix [k+1..m-1] MAY. Try largest k first to maximize ReachFact reuse in clause order.
    for (size_t k = m; k-- > 0;) {
        if (timeout && timeout->is_termination_requested()) return false;
        bool prefix_ok = true;
        for (size_t j = 0; j < k; ++j) {
            if (prop.reach_facts_for(c.body[j].rel_id).empty()) {
                prefix_ok = false;
                break;
            }
        }
        if (!prefix_ok) continue;
        std::vector<int8_t> modes(m, ChcPropSolver::SLOT_MAY);
        for (size_t j = 0; j < k; ++j) modes[j] = ChcPropSolver::SLOT_MUST;
        modes[k] = ChcPropSolver::SLOT_MAY_NOT_MUST;
        PropCheckResult sr = run_split(modes);
        if (sr.status == LBool::SAT) {
            push_for_slot(k, modes, sr.must_reach_ids);
            return true;
        }
    }

    return false;
}

bool SpacerEngine::try_commit_unsat(uint32_t qci,
                                    const std::vector<uint32_t>& body_rids,
                                    uint32_t cur_N) {
    ChcCounterexample cand_cex = build_cex_from_reach(qci, body_rids);
    if (!prob.bg_funs.empty()) {
        std::string verr;
        if (!ChcVerifier::verify_counterexample(prob, cand_cex, verr)) {
            return false;
        }
    }
    res.status = LBool::UNSAT;
    res.cex = std::move(cand_cex);
    res.frames = export_frames(cur_N);
    return true;
}

void SpacerEngine::seed_verified_hints(
    const std::unordered_map<uint32_t, std::vector<Term*>>& hints,
    bool inductive_only) {
    for (const auto& [rid, llist] : hints) {
        if (rid >= num_rels) continue;
        for (Term* l : llist) {
            if (timeout && timeout->is_termination_requested()) return;
            if (!l || !seeded_hint_seen[rid].insert(l).second) continue;
            verify_and_seed_initial(rid, l, inductive_only);
        }
    }
}

SpacerResult SpacerEngine::solve() {
    if (terminal) return res;
    res.status = LBool::UNKNOWN;
    res.reason_unknown.clear();

    // Seed Karr affine equality invariants once (bounded sub-timeout; verified on base facts).
    if (!karr_seeded && cfg.use_karr_invariants && (prob.has_ints() || prob.has_reals()) &&
        !prob.has_bv() && num_rels <= 256 &&
        (!timeout || !timeout->is_termination_requested())) {
        class KarrSubTimeout final : public TimeoutHandler {
        public:
            KarrSubTimeout(const TimeoutHandler* parent, int64_t ms) : parent_(parent) {
                int64_t eff = ms;
                if (parent_ && parent_->has_timeout()) {
                    eff = std::min(eff, parent_->remaining_ms());
                }
                if (eff > 0) set_timeout_ms(eff);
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
        KarrSubTimeout karr_tmo(timeout, 150);
        auto karr_invs = KarrAffineAnalyzer::analyze(prob, &karr_tmo);
        auto karr_lemmas = KarrAffineAnalyzer::export_invariants(
            prob, karr_invs, /*include_unreachable_false=*/true);
        const size_t max_karr_per_rel = (num_rels > 48) ? 8u : 24u;
        for (const auto& [rid, llist] : karr_lemmas) {
            size_t cnt = 0;
            for (Term* l : llist) {
                if (cnt >= max_karr_per_rel) break;
                if (timeout && timeout->is_termination_requested()) break;
                if (seeded_hint_seen[rid].insert(l).second) {
                    verify_and_seed_initial(rid, l);
                }
                ++cnt;
            }
        }
        karr_seeded = true;
    }

    // Seed caller-provided initial cover lemmas at level 1 (or INF if inductive) ONLY if verified sound!
    if (!initial_lemmas_seeded) {
        seed_verified_hints(cfg.initial_lemmas);
        if (!timeout || !timeout->is_termination_requested()) {
            initial_lemmas_seeded = true;
        }
    }

    // 1. Main Spacer/PDR frontier loop: resume from `cur_frontier_N` up to `cfg.max_level`
    const auto& qclauses = prop.query_clauses();
    for (; cur_frontier_N <= cfg.max_level; ++cur_frontier_N) {
        const uint32_t N = cur_frontier_N;
        if (timeout && timeout->is_termination_requested()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
            res.frames = export_frames(N);
            return res;
        }
        res.max_level_reached = std::max(res.max_level_reached, N);

        uint32_t total_pobs_created = 0;

        while (true) {
            if (timeout && timeout->is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                res.frames = export_frames(N);
                return res;
            }
            if (cfg.max_pobs > 0 && total_pobs_created >= cfg.max_pobs) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "max-pobs";
                res.frames = export_frames(N);
                return res;
            }

            bool any_query_sat = false;
            for (uint32_t qi = 0; qi < qclauses.size(); ++qi) {
                uint32_t qci = qclauses[qi];
                const HornClause& qc = prob.clauses[qci];

                // Fast incremental concrete reachability check (MUST) first!
                std::vector<uint32_t> r_children;
                if (prop.check_query_must(qi, r_children) && try_commit_unsat(qci, r_children, N)) {
                    return res;
                }

                PropCheckResult qr = prop.check_query_may(qi, N);
                if (qr.status == LBool::UNSAT) continue;
                if (qr.status == LBool::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = (timeout && timeout->is_termination_requested())
                                             ? (timeout->is_cancelled() ? "cancelled" : "timeout")
                                             : "solver-unknown";
                    res.frames = export_frames(N);
                    return res;
                }

                any_query_sat = true;
                if (qc.body.empty()) {
                    res.status = LBool::UNSAT;
                    res.cex = build_cex_from_reach(qci, {});
                    res.frames = export_frames(N);
                    return res;
                }

                // Keep `persistent_pobs` intact across waves & frontier levels N!
                auto& pobs = persistent_pobs;
                std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp> pq(PobCmp{&pobs});
                auto drain_pq = [&]() {
                    while (!pq.empty()) {
                        pobs[pq.top()].in_queue = false;
                        pq.pop();
                    }
                    active_pobs_ptr = nullptr;
                    active_pq_ptr = nullptr;
                    active_total_pobs_ptr = nullptr;
                };
                active_pobs_ptr = &pobs;
                active_pq_ptr = &pq;
                active_total_pobs_ptr = &total_pobs_created;
                active_frontier_N = N;

                if (qc.body.size() == 1) {
                    mbp::EvalFn qev = prop.make_query_model_eval(qi, 0);
                    std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                    Term* cube = project_clause_slot_mbp(qc, 0, N, nullptr, one_may, {}, qev);
                    uint32_t qrel = qc.body[0].rel_id;
                    if (N > 0 && cube && cube != th.true_term()) {
                        std::vector<Term*> qlits;
                        flatten_conjunction(cube, qlits);
                        if (!qlits.empty() &&
                            prop.is_blocked_in_frame(qrel, N, qlits) == LBool::UNSAT) {
                            cube = project_clause_slot_mbp(
                                qc, 0, N, nullptr, one_may, {}, qev, /*force_no_mbp=*/true);
                        }
                    }
                    std::vector<Term*> qmvals = (gg_enabled && gg_budget_ok() && gg_rel_tier(qrel) < 3)
                                                    ? extract_rel_model_vals(prob, qrel, qev)
                                                    : std::vector<Term*>{};
                    enqueue_persistent_pob(qrel, N, 1, cube, UINT32_MAX, false, 0,
                                           std::move(qmvals), pq, total_pobs_created);
                } else {
                    if (!expand_nonlinear_predecessor(
                            true, qi, 0, qci, N, nullptr, {}, UINT32_MAX, 1, false, 0, pobs, pq, total_pobs_created)) {
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "nonlinear-query-split-failed";
                        res.frames = export_frames(N);
                        return res;
                    }
                }

                // Close a speculative conjecture POB and all conjecture ancestors waiting on it
                // so aborting a conjecture branch never causes its parent to re-expand in a loop!
                auto abort_conj_chain = [&](uint32_t start_pid) {
                    uint32_t cur_id = start_pid;
                    while (cur_id != UINT32_MAX && cur_id < pobs.size() && pobs[cur_id].is_conjecture) {
                        pobs[cur_id].closed = true;
                        cur_id = pobs[cur_id].parent_id;
                    }
                };

                bool progressed = false;
                while (!pq.empty()) {
                    if (timeout && timeout->is_termination_requested()) {
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                        res.frames = export_frames(N);
                        return res;
                    }
                    if (cfg.max_pobs > 0 && total_pobs_created >= cfg.max_pobs) {
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "max-pobs";
                        res.frames = export_frames(N);
                        return res;
                    }

                    uint32_t pid = pq.top();
                    pq.pop();
                    pobs[pid].in_queue = false;
                    if (pobs[pid].closed) continue;

                    const uint32_t rel_id = pobs[pid].rel_id;
                    const uint32_t lvl = pobs[pid].level;
                    Term* cube = pobs[pid].cube;
                    const uint32_t depth = pobs[pid].depth;
                    const bool is_conj = pobs[pid].is_conjecture;
                    const uint8_t conj_gen = pobs[pid].conj_gen;
                    const std::vector<Term*> pob_mvals = pobs[pid].model_vals;

                    if (lvl == 0) {
                        pobs[pid].closed = true;
                        continue;
                    }

                    std::vector<Term*> cube_lits;
                    flatten_conjunction(cube, cube_lits);

                    // Already blocked by existing frame lemmas at `lvl`?
                    uint32_t frame_blk_lvl = lvl;
                    if (prop.is_blocked_in_frame(rel_id, lvl, cube_lits, &frame_blk_lvl) == LBool::UNSAT) {
                        if (frame_blk_lvl == ChcPropSolver::INF_LEVEL ||
                            (pobs[pid].blocked_level != ChcPropSolver::INF_LEVEL &&
                             frame_blk_lvl > pobs[pid].blocked_level)) {
                            pobs[pid].blocked_level = frame_blk_lvl;
                        }
                        pobs[pid].closed = true;
                        continue;
                    }

                    // Global Guidance POB observation: detect drifting backward POB chains
                    // on linear relations (including bounded conjecture POB chains!) before
                    // local UNSAT cores strip multi-variable relations. On nonlinear CHCs,
                    // GG triggers from verified learned-lemma clusters (`observe_lemma`) cleanly.
                    if (gg_enabled && prob_is_linear && gg_budget_ok() &&
                        gg_rel_tier(rel_id) <= 1u &&
                        (!is_conj || (conj_gen < 2 && depth <= 5))) {
                        const auto pob_t0 = std::chrono::steady_clock::now();
                        std::vector<GuidanceCandidate> pob_cands;
                        std::string pob_trig_key;
                        guide.observe_pob(rel_id, lvl, cube_lits, pob_mvals,
                                          pob_cands, &pob_trig_key);
                        gg_elapsed_us += std::chrono::duration_cast<std::chrono::microseconds>(
                                             std::chrono::steady_clock::now() - pob_t0)
                                             .count();
                        if (!pob_cands.empty()) {
                            run_global_guidance(rel_id, lvl > 0 ? lvl - 1 : 0u, lvl, pob_cands,
                                                pob_trig_key, cube_lits, pob_mvals, conj_gen);
                            // Check if Global Guidance already blocked this POB!
                            if (prop.is_blocked_in_frame(rel_id, lvl, cube_lits, &frame_blk_lvl) == LBool::UNSAT) {
                                if (frame_blk_lvl == ChcPropSolver::INF_LEVEL ||
                                    (pobs[pid].blocked_level != ChcPropSolver::INF_LEVEL &&
                                     frame_blk_lvl > pobs[pid].blocked_level)) {
                                    pobs[pid].blocked_level = frame_blk_lvl;
                                }
                                pobs[pid].closed = true;
                                progressed = true;
                                continue;
                            }
                        }
                    }

                    // Incremental concrete MUST check: skip if no non-fact clause can fire on ReachFacts
                    // (fact clauses are checked first inside check_rel_transition!) or epoch unchanged.
                    // Never harvest ReachFacts from speculative conjecture POBs when background symbols exist.
                    if ((!is_conj || prob.bg_funs.empty()) && can_fire_nonfact_must(rel_id)) {
                        uint64_t rf_epoch = rel_body_rf_epoch(rel_id);
                        if (pobs[pid].last_must_rf_epoch != rf_epoch) {
                            pobs[pid].last_must_rf_epoch = rf_epoch;
                            uint32_t reached_cid = UINT32_MAX;
                            std::vector<uint32_t> ch_rids;
                            std::vector<Term*> hvals;
                            if (prop.check_rel_must(rel_id, cube_lits, reached_cid, ch_rids, hvals)) {
                                prop.add_reach_fact(rel_id, reached_cid, std::move(hvals), std::move(ch_rids));
                                pobs[pid].closed = true;
                                if (!is_conj) progressed = true;

                                // Immediately check if REAL query is now concretely reachable!
                                std::vector<uint32_t> qr_ch;
                                if (prop.check_query_must(qi, qr_ch) && try_commit_unsat(qci, qr_ch, N)) {
                                    drain_pq();
                                    return res;
                                }
                                continue;
                            }
                        }
                    }

                    // Persistent per-relation transition check across ALL defining clauses at `lvl - 1`
                    PropCheckResult tr = prop.check_rel_transition(
                        rel_id, lvl - 1, cube_lits, /*use_self_inductive=*/false, /*extract_farkas=*/true);
                    if (tr.status == LBool::UNKNOWN) {
                        if (is_conj) {
                            abort_conj_chain(pid);
                            continue;
                        }
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = (timeout && timeout->is_termination_requested())
                                                 ? (timeout->is_cancelled() ? "cancelled" : "timeout")
                                                 : "solver-unknown";
                        res.frames = export_frames(N);
                        return res;
                    }

                    if (tr.status == LBool::UNSAT) {
                        const bool do_expand_bnd = pobs[pid].expand_bnd_enabled;
                        pobs[pid].expand_bnd_enabled = false;
                        auto [lemma, block_lvl] = generalize_blocked_cube(
                            rel_id, lvl - 1, cube_lits, tr.core_indices, tr.block_level, 0,
                            pob_mvals, tr.farkas_lits, do_expand_bnd);
                        uint32_t eff_lvl = (block_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(block_lvl, lvl);
                        add_lemma_up_to(rel_id, eff_lvl, lemma);
                        if (eff_lvl == ChcPropSolver::INF_LEVEL ||
                            (pobs[pid].blocked_level != ChcPropSolver::INF_LEVEL &&
                             eff_lvl > pobs[pid].blocked_level)) {
                            pobs[pid].blocked_level = eff_lvl;
                        }
                        pobs[pid].closed = true;
                        progressed = true;

                        // Reuse persistent POB in place when lifting to `eff_lvl + 1 <= N`!
                        // For huge multi-location CFGs (num_rels >= 16), restrict eager lifting
                        // to root POBs to prevent O(N^2) intermediate-location POB blowup.
                        const bool lift_allowed = (num_rels < 16u) || (pobs[pid].parent_id == UINT32_MAX);
                        if (!is_conj && lift_allowed &&
                            eff_lvl != ChcPropSolver::INF_LEVEL && eff_lvl < N) {
                            pobs[pid].level = eff_lvl + 1;
                            pobs[pid].closed = false;
                            pobs[pid].in_queue = true;
                            pq.push(pid);
                            ++total_pobs_created;
                        }
                    } else {
                        // Defining clause `tr.sat_clause_id` fired at `lvl - 1`!
                        const HornClause& hc = prob.clauses[tr.sat_clause_id];
                        auto try_concretize_conj = [&](std::span<Term* const> ref_mvals) {
                            if (!is_conj || !gg_enabled || pobs[pid].split_vars.empty() ||
                                pobs[pid].concretize_count >= 2u ||
                                gg_may_pobs_spawned >= cfg.gg_max_may_pobs ||
                                (cfg.max_pobs > 0 && total_pobs_created >= cfg.max_pobs) ||
                                ref_mvals.empty()) {
                                return;
                            }
                            std::vector<Term*> conc_lits;
                            if (!guide.concretize_pob_cube(rel_id, cube_lits, pobs[pid].split_vars,
                                                           ref_mvals, conc_lits)) {
                                return;
                            }
                            Term* conc_cube = simplify_chc_term(th, mk_conj(th, conc_lits));
                            if (!conc_cube || conc_cube == th.true_term() || conc_cube == th.false_term() ||
                                conc_cube == cube) {
                                return;
                            }
                            if (prop.is_blocked_in_frame(rel_id, lvl, conc_lits) == LBool::UNSAT) return;
                            uint32_t cid = static_cast<uint32_t>(pobs.size());
                            Pob cp;
                            cp.id = cid;
                            cp.parent_id = UINT32_MAX;
                            cp.rel_id = rel_id;
                            cp.level = lvl;
                            cp.depth = 1u;
                            cp.cube = conc_cube;
                            cp.closed = false;
                            cp.is_conjecture = true;
                            cp.conj_gen = conj_gen;
                            cp.last_must_rf_epoch = UINT64_MAX;
                            cp.model_vals.assign(ref_mvals.begin(), ref_mvals.end());
                            cp.blocked_level = 0u;
                            cp.in_queue = true;
                            cp.expand_bnd_enabled = true;
                            cp.concretize_count = static_cast<uint8_t>(pobs[pid].concretize_count + 1u);
                            cp.split_vars = pobs[pid].split_vars;
                            pobs.push_back(std::move(cp));
                            pq.push(cid);
                            ++total_pobs_created;
                            ++gg_may_pobs_spawned;
                        };
                        if (hc.body.empty()) {
                            if (is_conj && !prob.bg_funs.empty()) {
                                try_concretize_conj(pob_mvals);
                                abort_conj_chain(pid);
                                continue;
                            }
                            std::vector<Term*> fvals;
                            if (prop.eval_rel_head_ground(rel_id, tr.sat_clause_local_idx, fvals)) {
                                if (is_conj) try_concretize_conj(fvals);
                                prop.add_reach_fact(rel_id, tr.sat_clause_id, std::move(fvals), {});
                                pobs[pid].closed = true;
                                if (!is_conj) progressed = true;
                                std::vector<uint32_t> qr_ch;
                                if (prop.check_query_must(qi, qr_ch) && try_commit_unsat(qci, qr_ch, N)) {
                                    drain_pq();
                                    return res;
                                }
                                continue;
                            }
                            if (is_conj) {
                                try_concretize_conj(pob_mvals);
                                abort_conj_chain(pid);
                                continue;
                            }
                            drain_pq();
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = "non-ground-fact-eval";
                            res.frames = export_frames(N);
                            return res;
                        }

                        // Bound conjecture may-POB expansion depth (deep enough to trigger 3-step clusters
                        // across phase boundaries, concretizing multi-var inequalities on cutoff before
                        // aborting the speculative chain!).
                        if (is_conj && depth >= 6) {
                            try_concretize_conj(pob_mvals);
                            abort_conj_chain(pid);
                            continue;
                        }

                        // Re-enqueue current POB after predecessor(s) are processed.
                        pobs[pid].in_queue = true;
                        pq.push(pid);

                        if (hc.body.size() == 1) {
                            mbp::EvalFn hev = prop.make_rel_model_eval(rel_id, tr.sat_clause_local_idx, 0);
                            std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                            uint32_t brel = hc.body[0].rel_id;
                            Term* pred_cube = project_clause_slot_mbp(
                                hc, 0, lvl - 1, cube, one_may, {}, hev);
                            if (lvl > 1 && pred_cube && pred_cube != th.true_term()) {
                                std::vector<Term*> plits;
                                flatten_conjunction(pred_cube, plits);
                                if (!plits.empty() &&
                                    prop.is_blocked_in_frame(brel, lvl - 1, plits) == LBool::UNSAT) {
                                    pred_cube = project_clause_slot_mbp(
                                        hc, 0, lvl - 1, cube, one_may, {}, hev, /*force_no_mbp=*/true);
                                }
                            }
                            std::vector<Term*> pmvals = (gg_enabled && gg_budget_ok() && gg_rel_tier(brel) < 3)
                                                            ? extract_rel_model_vals(prob, brel, hev)
                                                            : std::vector<Term*>{};
                            enqueue_persistent_pob(brel, lvl - 1, depth + 1, pred_cube, pid,
                                                   is_conj, conj_gen, std::move(pmvals),
                                                   pq, total_pobs_created);
                        } else {
                            if (!expand_nonlinear_predecessor(
                                    false, rel_id, tr.sat_clause_local_idx, tr.sat_clause_id,
                                    lvl - 1, cube, cube_lits, pid, depth + 1, is_conj, conj_gen,
                                    pobs, pq, total_pobs_created)) {
                                if (is_conj) {
                                    abort_conj_chain(pid);
                                    continue;
                                }
                                drain_pq();
                                res.status = LBool::UNKNOWN;
                                res.reason_unknown = "nonlinear-split-failed";
                                res.frames = export_frames(N);
                                return res;
                            }
                        }
                    }
                }
                drain_pq();
                active_pobs_ptr = nullptr;
                active_pq_ptr = nullptr;
                active_total_pobs_ptr = nullptr;

                if (!progressed) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "spacer-stalled";
                    res.frames = export_frames(N);
                    return res;
                }
                break; // Re-check queries from start after making progress
            }

            if (!any_query_sat) break; // All queries blocked at frontier N!
        }

        // Fast INF_LEVEL fixed-point check: whenever any new INF_LEVEL lemma was learned,
        // cascade-promote any downstream lemmas (e.g., 0-ary `fail = false`, sequential phases,
        // or compact nonlinear relations) that are now inductive modulo F[INF_LEVEL], then check
        // if F[INF_LEVEL] blocks all queries!
        auto check_inf_fixed_point = [&]() -> bool {
            if (!has_new_inf_lemma) return false;
            has_new_inf_lemma = false;
            // Bounded fixed-point promotion pass at INF_LEVEL for compact relations / 0-ary `fail`.
            for (uint32_t pass = 0; pass < std::min<uint32_t>(num_rels + 1, 6u); ++pass) {
                bool promoted = false;
                for (uint32_t r = 0; r < num_rels; ++r) {
                    if (prob.rels[r].arity() > 0 &&
                        (prop.head_clauses(r).size() > 6 || prob.rels[r].arity() > 12 ||
                         rel_total_clause_dag[r] > 400)) {
                        continue;
                    }
                    for (LemmaEntry& le : rel_lemmas[r]) {
                        if (le.max_level == ChcPropSolver::INF_LEVEL) continue;
                        if (timeout && timeout->is_termination_requested()) return false;
                        if (prob.rels[r].arity() > 0 && le.max_level < N) continue;
                        std::vector<Term*> neg_lits;
                        negate_lemma_to_cube_lits(th, le.formula, neg_lits);
                        PropCheckResult pr = prop.check_rel_transition(
                            r, ChcPropSolver::INF_LEVEL, neg_lits, /*use_self_inductive=*/true);
                        if (pr.status == LBool::UNSAT) {
                            le.max_level = ChcPropSolver::INF_LEVEL;
                            prop.add_lemma(r, ChcPropSolver::INF_LEVEL, le.formula);
                            promoted = true;
                        }
                    }
                }
                if (!promoted) break;
            }
            for (uint32_t qi = 0; qi < qclauses.size(); ++qi) {
                if (timeout && timeout->is_termination_requested()) return false;
                if (prop.check_query_may(qi, ChcPropSolver::INF_LEVEL).status != LBool::UNSAT) {
                    return false;
                }
            }
            ChcSolution sol;
            for (uint32_t r = 0; r < num_rels; ++r) {
                auto inv_lits = active_lemmas_at(r, ChcPropSolver::INF_LEVEL);
                Term* inv = inv_lits.empty()
                                ? static_cast<Term*>(th.true_term())
                                : simplify_chc_term(th, mk_conj(th, inv_lits));
                sol.set(r, prob.rels[r].fn, prob.rels[r].canonical_params, inv);
            }
            res.status = LBool::SAT;
            res.solution = std::move(sol);
            res.frames = export_frames(N);
            return true;
        };

        if (check_inf_fixed_point()) return res;

        // 2. Incremental frame propagation with frame-subsumption short-circuit,
        //    multi-step recursive CTP (depth <= 3), and inductive fixed-point detection!
        for (uint32_t k = 1; k <= N; ++k) {
            if (timeout && timeout->is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                res.frames = export_frames(N);
                return res;
            }
            bool all_pushed = true;
            uint32_t ctp_budget_level = 128u;

            // Bounded multi-step recursive Counterexample-To-Pushing (depth <= 3) over cross-location
            // single-body CFG edges. Maintains exact fixed-point soundness via `all_pushed = false`
            // whenever a newly discovered CTP lemma lands at level <= k!
            std::function<bool(uint32_t, uint32_t, const std::vector<Term*>&, uint32_t)> try_block_ctp =
                [&](uint32_t target_rel, uint32_t target_lvl,
                    const std::vector<Term*>& ctp_lits, uint32_t depth) -> bool {
                if (ctp_lits.empty() || target_lvl == 0) return false;
                if (timeout && timeout->is_termination_requested()) return false;
                if (prop.is_blocked_in_frame(target_rel, target_lvl, ctp_lits) == LBool::UNSAT) {
                    return true;
                }
                for (uint32_t attempt = 0; attempt < 2u; ++attempt) {
                    if (timeout && timeout->is_termination_requested()) return false;
                    PropCheckResult cpr = prop.check_rel_transition(
                        target_rel, target_lvl - 1, ctp_lits, /*use_self_inductive=*/true, /*extract_farkas=*/true);
                    if (cpr.status == LBool::UNSAT) {
                        auto [ctp_lem, ctp_lvl] = generalize_blocked_cube(
                            target_rel, target_lvl - 1, ctp_lits, cpr.core_indices, cpr.block_level,
                            1, {}, cpr.farkas_lits, /*allow_expand_bnd=*/false);
                        uint32_t eff_ctp_lvl = (ctp_lvl == ChcPropSolver::INF_LEVEL)
                                                   ? ChcPropSolver::INF_LEVEL
                                                   : std::max<uint32_t>(ctp_lvl, target_lvl);
                        if (add_lemma_up_to(target_rel, eff_ctp_lvl, ctp_lem)) {
                            if (eff_ctp_lvl != ChcPropSolver::INF_LEVEL && eff_ctp_lvl <= k) {
                                all_pushed = false;
                            }
                        }
                        return true;
                    }
                    if (cpr.status == LBool::SAT && target_lvl >= 2u && depth < 3u &&
                        ctp_budget_level > 0u && cpr.sat_clause_id < prob.clauses.size()) {
                        const HornClause& sub_c = prob.clauses[cpr.sat_clause_id];
                        if (sub_c.body.size() == 1 && sub_c.body[0].rel_id != target_rel) {
                            --ctp_budget_level;
                            uint32_t sub_rel = sub_c.body[0].rel_id;
                            mbp::EvalFn sub_ev = prop.make_rel_model_eval(
                                target_rel, cpr.sat_clause_local_idx, 0);
                            std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                            Term* sub_cube = project_clause_slot_mbp(
                                sub_c, 0, target_lvl - 1, mk_conj(th, ctp_lits), one_may, {}, sub_ev);
                            if (sub_cube && sub_cube != th.true_term() && sub_cube != th.false_term()) {
                                std::vector<Term*> sub_lits;
                                flatten_conjunction(sub_cube, sub_lits);
                                if (!sub_lits.empty() &&
                                    try_block_ctp(sub_rel, target_lvl - 1, sub_lits, depth + 1u)) {
                                    continue; // Retry blocking `target_rel` at `target_lvl`!
                                }
                            }
                        }
                    }
                    break;
                }
                return false;
            };

            for (uint32_t r = 0; r < num_rels; ++r) {
                const size_t orig_lem_cnt = rel_lemmas[r].size();
                for (size_t li = 0; li < orig_lem_cnt; ++li) {
                    if (rel_lemmas[r][li].max_level != k) continue; // Already pushed to >= k+1 or INF_LEVEL!
                    if (timeout && timeout->is_termination_requested()) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                        res.frames = export_frames(N);
                        return res;
                    }
                    Term* lem_form = rel_lemmas[r][li].formula;
                    std::vector<Term*> neg_lits;
                    negate_lemma_to_cube_lits(th, lem_form, neg_lits);

                    // Fast frame-subsumption short-circuit: if stronger lemmas already in F[k+1]
                    // block `neg_lits`, promote `lem_form` immediately without transition queries!
                    uint32_t sub_lvl = k + 1;
                    if (!neg_lits.empty() &&
                        prop.is_blocked_in_frame(r, k + 1, neg_lits, &sub_lvl) == LBool::UNSAT) {
                        uint32_t new_lvl = (sub_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(sub_lvl, k + 1);
                        rel_lemmas[r][li].max_level = new_lvl;
                        prop.add_lemma(r, new_lvl, lem_form);
                        if (new_lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
                        continue;
                    }

                    bool pushed = false;
                    uint32_t ctp_tries = 0;
                    while (true) {
                        PropCheckResult pr = prop.check_rel_transition(
                            r, k, neg_lits, /*use_self_inductive=*/true);
                        if (pr.status == LBool::UNSAT) {
                            uint32_t new_lvl = (pr.block_level == ChcPropSolver::INF_LEVEL)
                                                   ? ChcPropSolver::INF_LEVEL
                                                   : std::max<uint32_t>(pr.block_level, k + 1);
                            rel_lemmas[r][li].max_level = new_lvl;
                            prop.add_lemma(r, new_lvl, lem_form);
                            if (new_lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
                            pushed = true;
                            break;
                        }
                        // Multi-step recursive CTP over cross-location CFG edges
                        if (pr.status == LBool::SAT && ctp_tries < 2u && ctp_budget_level > 0u &&
                            num_rels >= 3u && pr.sat_clause_id < prob.clauses.size()) {
                            const HornClause& ctp_c = prob.clauses[pr.sat_clause_id];
                            if (ctp_c.body.size() == 1 && ctp_c.body[0].rel_id != r) {
                                --ctp_budget_level;
                                ++ctp_tries;
                                uint32_t brel = ctp_c.body[0].rel_id;
                                mbp::EvalFn ctp_ev = prop.make_rel_model_eval(r, pr.sat_clause_local_idx, 0);
                                std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                                Term* neg_cube = mk_conj(th, neg_lits);
                                Term* ctp_cube = project_clause_slot_mbp(
                                    ctp_c, 0, k, neg_cube, one_may, {}, ctp_ev);
                                if (ctp_cube && ctp_cube != th.true_term() && ctp_cube != th.false_term()) {
                                    std::vector<Term*> ctp_lits;
                                    flatten_conjunction(ctp_cube, ctp_lits);
                                    if (!ctp_lits.empty() && try_block_ctp(brel, k, ctp_lits, 0u)) {
                                        continue; // Retry pushing `lem_form` to k + 1!
                                    }
                                }
                            }
                        }
                        break;
                    }
                    if (!pushed) {
                        all_pushed = false;
                    }
                }
            }
            if (all_pushed && N >= 1) {
                // Fixed point F[k] == F[k+1] across ALL relations -> INDUCTIVE INVARIANT FOUND!
                ChcSolution sol;
                for (uint32_t r = 0; r < num_rels; ++r) {
                    auto inv_lits = active_lemmas_at(r, k + 1);
                    Term* inv = inv_lits.empty()
                                    ? static_cast<Term*>(th.true_term())
                                    : simplify_chc_term(th, mk_conj(th, inv_lits));
                    sol.set(r, prob.rels[r].fn, prob.rels[r].canonical_params, inv);
                }
                res.status = LBool::SAT;
                res.solution = std::move(sol);
                res.frames = export_frames(N);
                return res;
            }
        }
        if (check_inf_fixed_point()) return res;
    }

    res.status = LBool::UNKNOWN;
    res.reason_unknown = "max-level";
    res.frames = export_frames(res.max_level_reached);
    return res;
}

} // namespace spacer_detail

struct ChcSpacerSession::Impl {
    SessionTimeoutProxy timeout_proxy;
    spacer_detail::SpacerEngine engine;
    bool has_run = false;

    Impl(const ChcProblem& prob, const SpacerConfig& cfg)
        : engine(prob, cfg, &timeout_proxy) {}
};

ChcSpacerSession::ChcSpacerSession(const ChcProblem& prob, const SpacerConfig& cfg)
    : impl_(std::make_unique<Impl>(prob, cfg)) {}

ChcSpacerSession::~ChcSpacerSession() = default;

void ChcSpacerSession::add_hints(const std::unordered_map<uint32_t, std::vector<Term*>>& lemmas,
                                 const TimeoutHandler* timeout,
                                 bool inductive_only) {
    if (!impl_ || impl_->engine.terminal || lemmas.empty()) return;
    SessionTimeoutGuard guard(impl_->timeout_proxy, timeout);
    impl_->engine.seed_verified_hints(lemmas, inductive_only);
}

SpacerResult ChcSpacerSession::run(uint32_t max_level,
                                   uint32_t max_pobs,
                                   const TimeoutHandler* timeout) {
    if (!impl_) return {};
    if (impl_->engine.terminal) return impl_->engine.res;
    SessionTimeoutGuard guard(impl_->timeout_proxy, timeout);
    if (impl_->has_run) {
        impl_->engine.cfg.max_level = std::max(impl_->engine.cfg.max_level, max_level);
        impl_->engine.cfg.max_pobs =
            (impl_->engine.cfg.max_pobs == 0u || max_pobs == 0u)
                ? 0u
                : std::max(impl_->engine.cfg.max_pobs, max_pobs);
        // Refresh per-slice Global Guidance time/check budgets on escalation rounds.
        impl_->engine.gg_elapsed_us = 0;
        impl_->engine.gg_verifications /= 2;
        impl_->engine.gg_clause_checks /= 2;
    } else {
        impl_->engine.cfg.max_level = max_level;
        impl_->engine.cfg.max_pobs = max_pobs;
        impl_->has_run = true;
    }
    SpacerResult r = impl_->engine.solve();
    if (r.status == LBool::SAT || r.status == LBool::UNSAT) {
        impl_->engine.terminal = true;
    }
    return r;
}

SpacerResult ChcSpacer::solve(const ChcProblem& prob,
                              const SpacerConfig& cfg,
                              const TimeoutHandler* timeout) {
    ChcSpacerSession session(prob, cfg);
    return session.run(cfg.max_level, cfg.max_pobs, timeout);
}

} // namespace helix::chc
