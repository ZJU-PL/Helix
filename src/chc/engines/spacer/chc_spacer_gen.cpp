#include "chc/engines/spacer/chc_spacer_internal.hpp"

#include "chc/engines/spacer/chc_spacer_iuc.hpp"
#include "chc/analysis/chc_tree_interp.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbi.hpp"

#include <algorithm>
#include <chrono>
#include <functional>
#include <sstream>
#include <unordered_set>

namespace helix::chc::spacer_detail {

void SpacerEngine::try_constant_drift_widening(uint32_t rel_id,
                                               uint32_t body_lvl,
                                               uint32_t learned_lvl,
                                               const std::vector<Term*>& cube_lits) {
    if (!cfg.use_drift_widening) return;
    if (!prob.has_ints() && !prob.has_reals()) return;
    if (cube_lits.empty() || cube_lits.size() > 8) return;
    const uint32_t probe_body_lvl =
        (learned_lvl == ChcPropSolver::INF_LEVEL) ? ChcPropSolver::INF_LEVEL : body_lvl;

    std::vector<NormCubeLit> nlits;
    nlits.reserve(cube_lits.size() + 2);
    for (Term* l : cube_lits) decompose_cube_literal(l, nlits);
    if (nlits.empty() || nlits.size() > 10) return;

    bool any_linear = false;
    for (const auto& nl : nlits) {
        if (nl.is_linear) { any_linear = true; break; }
    }
    if (!any_linear) return;

    std::sort(nlits.begin(), nlits.end(),
              [](const NormCubeLit& a, const NormCubeLit& b) { return a.lhs_key < b.lhs_key; });

    std::string sig;
    std::vector<Rational> rhs_vec;
    for (const auto& nl : nlits) {
        sig += nl.lhs_key;
        sig += "|";
        if (nl.is_linear) rhs_vec.push_back(nl.rhs);
    }

    auto& bmap = drift_buckets[rel_id];
    if (!bmap.count(sig) && bmap.size() >= 64) return;
    DriftBucket& bucket = bmap[sig];
    if (bucket.template_lits.empty()) {
        bucket.template_lits = nlits;
    }
    for (const auto& ob : bucket.obs) {
        if (ob.rhs_vec == rhs_vec) return; // Already recorded identical constant tuple
    }
    bucket.obs.push_back(DriftObservation{learned_lvl, rhs_vec});
    if (bucket.obs.size() > 6) bucket.obs.pop_front();
    if (bucket.obs.size() < 3) return;

    const size_t nobs = bucket.obs.size();
    const auto& v0 = bucket.obs[nobs - 3].rhs_vec;
    const auto& v1 = bucket.obs[nobs - 2].rhs_vec;
    const auto& v2 = bucket.obs[nobs - 1].rhs_vec;
    const size_t nlin = v2.size();

    std::vector<Rational> d1(nlin), d2(nlin);
    bool consistent = true;
    bool any_drifting = false;
    for (size_t i = 0; i < nlin; ++i) {
        d1[i] = v1[i].sub(v0[i]);
        d2[i] = v2[i].sub(v1[i]);
        int s1 = d1[i].signum();
        int s2 = d2[i].signum();
        if (s1 != s2) {
            consistent = false;
            break;
        }
        if (s2 != 0) any_drifting = true;
    }
    if (!consistent || !any_drifting) return;

    // Map linear indices back to template_lits indices
    std::vector<size_t> lin_to_tpl;
    lin_to_tpl.reserve(nlin);
    for (size_t ti = 0; ti < bucket.template_lits.size(); ++ti) {
        if (bucket.template_lits[ti].is_linear) lin_to_tpl.push_back(ti);
    }

    // Collect stationary literals (opaque or linear with d2 == 0)
    std::vector<Term*> stationary;
    std::vector<size_t> pos_drift, neg_drift, all_drift;
    size_t li = 0;
    for (size_t ti = 0; ti < bucket.template_lits.size(); ++ti) {
        const auto& tpl = bucket.template_lits[ti];
        if (!tpl.is_linear) {
            stationary.push_back(tpl.orig_lit);
        } else {
            int s = d2[li].signum();
            if (s == 0) {
                stationary.push_back(halfspace_to_term(th, tpl.lhs, v2[li], tpl.is_int));
            } else {
                all_drift.push_back(li);
                if (s > 0) pos_drift.push_back(li);
                else neg_drift.push_back(li);
            }
            ++li;
        }
    }

    auto probe_and_accept = [&](std::vector<Term*> cand) -> bool {
        if (cand.empty() || (timeout && timeout->is_termination_requested())) return false;

        // Try probing `cand` with up to 4 cross-relation CTG propagation hops (cycle-free)!
        // If `cand` fails on `rel_id` solely because an upstream relation `b_rel` lacks the
        // projected invariant (e.g. `itp1 -> itp2` multi-phase loops), prove it on `b_rel`
        // first and retry `cand` on `rel_id`.
        std::unordered_set<uint32_t> active_rels;
        std::function<bool(uint32_t, const std::vector<Term*>&, uint32_t, PropCheckResult&)>
            probe_rel_with_ctg = [&](uint32_t cur_rel,
                                     const std::vector<Term*>& cur_cand,
                                     uint32_t hop_depth,
                                     PropCheckResult& out_pr) -> bool {
            active_rels.insert(cur_rel);
            bool ok = false;
            for (uint32_t tries = 0; tries < 2; ++tries) {
                if (timeout && timeout->is_termination_requested()) break;
                out_pr = prop.check_rel_transition(cur_rel, probe_body_lvl, cur_cand, /*use_self_inductive=*/true);
                if (out_pr.status == LBool::UNSAT) {
                    ok = true;
                    break;
                }
                if (out_pr.status != LBool::SAT || hop_depth == 0) break;
                const HornClause& sc = prob.clauses[out_pr.sat_clause_id];
                if (sc.body.size() != 1) break;
                uint32_t b_rel = sc.body[0].rel_id;
                if (active_rels.count(b_rel)) break; // Avoid cycles and self-loops

                mbp::EvalFn pev = prop.make_rel_model_eval(cur_rel, out_pr.sat_clause_local_idx, 0);
                std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                Term* up_cube = project_clause_slot_mbp(
                    sc, 0, probe_body_lvl, mk_conj(th, cur_cand), one_may, {}, pev);
                std::vector<Term*> up_lits;
                flatten_conjunction(up_cube, up_lits);
                if (up_lits.empty()) break;

                PropCheckResult up_pr;
                if (!probe_rel_with_ctg(b_rel, up_lits, hop_depth - 1, up_pr)) break;

                std::vector<Term*> up_core;
                up_core.reserve(up_pr.core_indices.size());
                for (size_t idx : up_pr.core_indices) {
                    if (idx < up_lits.size()) up_core.push_back(up_lits[idx]);
                }
                Term* up_lem = simplify_chc_term(th, th.mk_not(mk_conj(th, up_core)));
                uint32_t up_lvl = (up_pr.block_level == ChcPropSolver::INF_LEVEL ||
                                   probe_body_lvl == ChcPropSolver::INF_LEVEL)
                                      ? ChcPropSolver::INF_LEVEL
                                      : std::max<uint32_t>(up_pr.block_level, probe_body_lvl + 1);
                if (!add_lemma_up_to(b_rel, up_lvl, up_lem)) break;
            }
            active_rels.erase(cur_rel);
            return ok;
        };

        PropCheckResult pr;
        if (!probe_rel_with_ctg(rel_id, cand, 4, pr)) return false;

        // Shrink using core + quick literal dropping
        std::vector<Term*> cur;
        cur.reserve(pr.core_indices.size());
        for (size_t idx : pr.core_indices) cur.push_back(cand[idx]);
        uint32_t cur_lvl = pr.block_level;

        for (size_t i = 0; i < cur.size();) {
            if (timeout && timeout->is_termination_requested()) break;
            std::vector<Term*> sub;
            sub.reserve(cur.size() - 1);
            for (size_t j = 0; j < cur.size(); ++j) {
                if (j != i) sub.push_back(cur[j]);
            }
            PropCheckResult sr = prop.check_rel_transition(rel_id, probe_body_lvl, sub, /*use_self_inductive=*/true);
            if (sr.status == LBool::UNSAT) {
                std::vector<Term*> shrunk;
                shrunk.reserve(sr.core_indices.size());
                for (size_t idx : sr.core_indices) shrunk.push_back(sub[idx]);
                cur = std::move(shrunk);
                cur_lvl = sr.block_level;
            } else {
                ++i;
            }
        }
        Term* wlem = simplify_chc_term(th, th.mk_not(mk_conj(th, cur)));
        uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL ||
                            probe_body_lvl == ChcPropSolver::INF_LEVEL)
                               ? ChcPropSolver::INF_LEVEL
                               : std::max<uint32_t>(cur_lvl, probe_body_lvl + 1);
        if (add_lemma_up_to(rel_id, eff_lvl, wlem)) {
            bucket.obs.clear();
            return true;
        }
        return false;
    };

    // 1. Probe dropping all drifting bounds (keeping stationary bounds)
    if (!stationary.empty()) {
        if (probe_and_accept(stationary)) return;
    }

    // 2. Opposite-drift Fourier-Motzkin linear-combination probes!
    //    For d2[pi] > 0 and d2[ni] < 0, (-d2[ni])*(L_pi <= v[pi]) + d2[pi]*(L_ni <= v[ni])
    //    cancels the scalar drift parameter completely!
    uint32_t pairs_tried = 0;
    for (size_t pi : pos_drift) {
        for (size_t ni : neg_drift) {
            if (pairs_tried >= 6) break;
            const auto& t_pos = bucket.template_lits[lin_to_tpl[pi]];
            const auto& t_neg = bucket.template_lits[lin_to_tpl[ni]];
            if (t_pos.is_int != t_neg.is_int) continue;
            ++pairs_tried;

            Rational wp = -d2[ni]; // > 0
            Rational wn = d2[pi];  // > 0
            SMTAffineTerm comb = t_pos.lhs;
            comb.mul(wp);
            comb.add(wn, t_neg.lhs);
            if (comb.is_constant()) continue;

            // Ensure the combined bound covers all 3 observations safely.
            Rational r0 = wp.mul(v0[pi]).add(wn.mul(v0[ni]));
            Rational r1 = wp.mul(v1[pi]).add(wn.mul(v1[ni]));
            Rational r2 = wp.mul(v2[pi]).add(wn.mul(v2[ni]));
            Rational r_max = r0;
            if (r1 > r_max) r_max = r1;
            if (r2 > r_max) r_max = r2;

            comb.set_constant(-r_max);
            NormCubeLit norm_comb;
            if (!finish_halfspace(std::move(comb), t_pos.is_int, false, norm_comb)) continue;
            Term* comb_lit = halfspace_to_term(th, norm_comb.lhs, norm_comb.rhs, norm_comb.is_int);

            // Probe 2a: combined linear bound alone (discovers global invariants like A >= B, 2A+C >= 0)
            if (probe_and_accept(std::vector<Term*>{comb_lit})) return;

            // Probe 2b: stationary bounds + combined linear bound (discovers phased invariants like A >= 5000 => B <= A)
            if (!stationary.empty()) {
                std::vector<Term*> with_stat = stationary;
                with_stat.push_back(comb_lit);
                if (probe_and_accept(std::move(with_stat))) return;
            }
        }
    }

    // 3. Fallback: probe dropping individual drifting bounds (when <= 3 drifting bounds).
    //    Use the widest observed RHS `max(v0, v2)` first to generalize over all drifted points at once!
    if (all_drift.size() >= 2 && all_drift.size() <= 3) {
        for (size_t drop_li : all_drift) {
            std::vector<Term*> cand_wide = stationary;
            std::vector<Term*> cand_cur = stationary;
            bool differs = false;
            for (size_t keep_li : all_drift) {
                if (keep_li == drop_li) continue;
                const auto& tpl = bucket.template_lits[lin_to_tpl[keep_li]];
                Rational wide_rhs = (v0[keep_li] > v2[keep_li]) ? v0[keep_li] : v2[keep_li];
                if (wide_rhs != v2[keep_li]) differs = true;
                cand_wide.push_back(halfspace_to_term(th, tpl.lhs, wide_rhs, tpl.is_int));
                cand_cur.push_back(halfspace_to_term(th, tpl.lhs, v2[keep_li], tpl.is_int));
            }
            if (probe_and_accept(std::move(cand_wide))) return;
            if (differs && probe_and_accept(std::move(cand_cur))) return;
        }
    }
}

bool SpacerEngine::run_global_guidance(uint32_t rel_id,
                                       uint32_t body_lvl,
                                       uint32_t learned_lvl,
                                       const std::vector<GuidanceCandidate>& candidates,
                                       const std::string& triggered_key,
                                       std::span<Term* const> bad_cube_lits,
                                       std::span<Term* const> bad_model_vals,
                                       uint8_t source_conj_gen) {
    if (candidates.empty() || !gg_budget_ok()) return false;
    if (timeout && timeout->is_termination_requested()) return false;
    const uint8_t tier = gg_rel_tier(rel_id);
    if (tier >= 3) return false;
    const uint32_t max_cands_here = (tier == 0) ? 10u : ((tier == 1) ? 4u : 2u);
    const uint32_t max_refine_here = (tier == 0) ? 3u : ((tier == 1) ? 2u : 1u);
    const uint8_t max_prio_here = (tier == 0) ? 3u : ((tier == 1) ? 1u : 0u);
    const uint32_t max_leap_depth = (tier == 0) ? 1u : 0u;
    const bool allow_may_pob_tier =
        compact_linear && (tier == 0) && (source_conj_gen < 2);

    const auto gg_t0 = std::chrono::steady_clock::now();
    struct GgTimerGuard {
        std::chrono::steady_clock::time_point t0;
        int64_t& acc;
        ~GgTimerGuard() {
            acc += std::chrono::duration_cast<std::chrono::microseconds>(
                       std::chrono::steady_clock::now() - t0)
                       .count();
        }
    } gg_timer{gg_t0, gg_elapsed_us};

    auto charge_rel_check = [&](uint32_t r) {
        ++gg_verifications;
        gg_clause_checks += std::max<uint64_t>(1u, prop.head_clauses(r).size());
    };

    // Helper: cascade-probe coordinate non-negativity (`v >= 0`, i.e., `not(v <= -1)`) at
    // INF_LEVEL once per compact Tier-0 linear relation (captures chains like `A>=0 => B>=0 => C>=0 => D>=0`).
    auto try_seed_nonneg_once = [&]() -> bool {
        if (!prob_is_linear || tier != 0 || rel_nonneg_seeded[rel_id] || !gg_budget_ok()) {
            return false;
        }
        rel_nonneg_seeded[rel_id] = true;
        const auto& cparams = prob.rels[rel_id].canonical_params;
        Sort* i2[2] = {th.int_sort(), th.int_sort()};
        FunctionSymbol* leq_i = th.get_function(smtlib::LEQ, i2);
        Term* neg_one = th.constant(Rational::mone(), th.int_sort());
        std::vector<Term*> neg_probes;
        for (TermVariable* p : cparams) {
            if (p->sort()->real_sort()->is_int_sort() && neg_probes.size() < 6) {
                neg_probes.push_back(th.term(leq_i, p, neg_one));
            }
        }
        if (neg_probes.empty()) return false;
        bool seeded_any = false;
        std::vector<bool> done(neg_probes.size(), false);
        for (uint32_t pass = 0; pass < neg_probes.size() && gg_budget_ok(); ++pass) {
            bool learned_any = false;
            for (size_t pi = 0; pi < neg_probes.size() && gg_budget_ok(); ++pi) {
                if (done[pi]) continue;
                if (timeout && timeout->is_termination_requested()) break;
                Term* one[1] = {neg_probes[pi]};
                if (prop.is_blocked_in_frame(rel_id, ChcPropSolver::INF_LEVEL, one) == LBool::UNSAT) {
                    done[pi] = true;
                    continue;
                }
                charge_rel_check(rel_id);
                PropCheckResult nr = prop.check_rel_transition(
                    rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                if (nr.status == LBool::UNSAT) {
                    done[pi] = true;
                    if (add_lemma_up_to(rel_id, ChcPropSolver::INF_LEVEL,
                                        simplify_chc_term(th, th.mk_not(neg_probes[pi])))) {
                        ++gg_lemmas_absorbed;
                        learned_any = true;
                        seeded_any = true;
                    }
                }
            }
            if (!learned_any) break;
        }
        return seeded_any;
    };

    // Eagerly seed non-negativity ONLY if `bad_cube_lits` explicitly involves a small negative-RHS
    // positive-sum bound (e.g., `D <= -1` or `A+B+C+D <= -2`); otherwise defer until needed!
    if (prob_is_linear && tier == 0 && !rel_nonneg_seeded[rel_id] && !bad_cube_lits.empty()) {
        std::vector<NormAtom> bnas;
        if (decompose_cube_atoms(bad_cube_lits, bnas)) {
            bool wants_nonneg = false;
            for (const NormAtom& na : bnas) {
                if (na.kind == GuideAtomKind::LinLeq && na.is_int &&
                    na.rhs.signum() < 0 && na.rhs >= Rational::value_of(-64)) {
                    bool all_pos = true;
                    for (const auto& se : na.lhs.summands()) {
                        if (se.value.signum() <= 0) { all_pos = false; break; }
                    }
                    if (all_pos) { wants_nonneg = true; break; }
                }
            }
            if (wants_nonneg) (void)try_seed_nonneg_once();
        }
    }

    auto make_cand_key = [](const std::vector<Term*>& lits, uint32_t plvl) -> std::string {
        std::vector<uint32_t> ids;
        ids.reserve(lits.size());
        for (Term* t : lits) {
            if (t) ids.push_back(t->id());
        }
        std::sort(ids.begin(), ids.end());
        ids.erase(std::unique(ids.begin(), ids.end()), ids.end());
        std::ostringstream oss;
        oss << plvl << ":";
        for (uint32_t id : ids) oss << id << ",";
        return oss.str();
    };

    auto shrink_and_absorb = [&](uint32_t target_rel,
                                 uint32_t probe_lvl,
                                 const std::vector<Term*>& cand,
                                 const PropCheckResult& pr) -> bool {
        std::vector<Term*> cur;
        cur.reserve(pr.core_indices.size());
        for (size_t idx : pr.core_indices) {
            if (idx < cand.size()) cur.push_back(cand[idx]);
        }
        uint32_t cur_lvl = pr.block_level;
        // Split linear equalities `lhs = rhs` in `cur` into `{lhs <= rhs, lhs >= rhs}`
        // per-element without ever dropping any other literal, and re-verify `expanded`
        // before replacing `cur`.
        if (cur.size() <= 4) {
            std::vector<Term*> expanded;
            expanded.reserve(cur.size() * 2);
            bool split_any = false;
            for (Term* lit : cur) {
                if (!lit) continue;
                std::vector<NormAtom> one;
                if (decompose_cube_atoms(std::span<Term* const>(&lit, 1), one) &&
                    one.size() == 1 && one[0].kind == GuideAtomKind::LinEq &&
                    one[0].lhs.num_summands() <= 2) {
                    NormAtom le_a = one[0];
                    le_a.kind = GuideAtomKind::LinLeq;
                    NormAtom ge_a = one[0];
                    ge_a.kind = GuideAtomKind::LinLeq;
                    ge_a.lhs.negate();
                    ge_a.rhs = ge_a.rhs.negate();
                    Term* t1 = norm_atom_to_term(th, le_a);
                    Term* t2 = norm_atom_to_term(th, ge_a);
                    if (t1 && t2) {
                        expanded.push_back(t1);
                        expanded.push_back(t2);
                        split_any = true;
                        continue;
                    }
                }
                expanded.push_back(lit);
            }
            if (split_any && !expanded.empty()) {
                PropCheckResult chk = prop.check_rel_transition(
                    target_rel, probe_lvl, expanded, /*use_self_inductive=*/true);
                if (chk.status == LBool::UNSAT) {
                    cur.clear();
                    cur.reserve(chk.core_indices.size());
                    for (size_t idx : chk.core_indices) {
                        if (idx < expanded.size()) cur.push_back(expanded[idx]);
                    }
                    cur_lvl = chk.block_level;
                }
            }
        }
        for (size_t i = 0; i < cur.size();) {
            if (timeout && timeout->is_termination_requested()) break;
            std::vector<Term*> sub;
            sub.reserve(cur.size() - 1);
            for (size_t j = 0; j < cur.size(); ++j) {
                if (j != i) sub.push_back(cur[j]);
            }
            PropCheckResult sr = prop.check_rel_transition(
                target_rel, probe_lvl, sub, /*use_self_inductive=*/true);
            if (sr.status == LBool::UNSAT) {
                std::vector<Term*> shrunk;
                shrunk.reserve(sr.core_indices.size());
                for (size_t idx : sr.core_indices) {
                    if (idx < sub.size()) shrunk.push_back(sub[idx]);
                }
                cur = std::move(shrunk);
                cur_lvl = sr.block_level;
            } else {
                ++i;
            }
        }
        uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL ||
                            probe_lvl == ChcPropSolver::INF_LEVEL)
                               ? ChcPropSolver::INF_LEVEL
                               : std::max<uint32_t>(cur_lvl, probe_lvl + 1);
        // Reject tautological/contradictory cubes and lemmas already implied by F[eff_lvl]!
        if (!cur.empty() &&
            prop.is_blocked_in_frame(target_rel, eff_lvl, cur) == LBool::UNSAT) {
            return false;
        }
        Term* wlem = simplify_chc_term(th, th.mk_not(mk_conj(th, cur)));
        if (add_lemma_up_to(target_rel, eff_lvl, wlem)) {
            ++gg_lemmas_absorbed;
            return true;
        }
        return false;
    };

    // Cycle-free cross-relation CTG propagation across linear AND multi-body nonlinear clauses!
    std::unordered_set<uint32_t> active_rels;
    std::function<bool(uint32_t, const std::vector<Term*>&, uint32_t, uint32_t, PropCheckResult&)>
        probe_cross_rel = [&](uint32_t cur_rel,
                              const std::vector<Term*>& cur_cand,
                              uint32_t probe_lvl,
                              uint32_t hop_depth,
                              PropCheckResult& out_pr) -> bool {
        active_rels.insert(cur_rel);
        bool ok = false;
        for (uint32_t tries = 0; tries < 2; ++tries) {
            if (timeout && timeout->is_termination_requested()) break;
            if (!gg_budget_ok()) break;
            charge_rel_check(cur_rel);
            out_pr = prop.check_rel_transition(
                cur_rel, probe_lvl, cur_cand, /*use_self_inductive=*/true);
            if (out_pr.status == LBool::UNSAT) {
                ok = true;
                break;
            }
            if (out_pr.status != LBool::SAT || hop_depth == 0) break;
            const HornClause& sc = prob.clauses[out_pr.sat_clause_id];
            if (sc.body.empty()) break;

            // Extract ALL body-slot MBP projections FIRST while `cur_rel`'s SAT model is active!
            const size_t nslots = std::min<size_t>(sc.body.size(), 4u);
            std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
            Term* cur_conj = mk_conj(th, cur_cand);
            std::vector<std::pair<uint32_t, std::vector<Term*>>> upstream_slots;
            std::vector<std::vector<Term*>> self_slots;
            for (size_t bi = 0; bi < nslots; ++bi) {
                uint32_t b_rel = sc.body[bi].rel_id;
                mbp::EvalFn pev = prop.make_rel_model_eval(
                    cur_rel, out_pr.sat_clause_local_idx, static_cast<int>(bi));
                Term* up_cube = project_clause_slot_mbp(
                    sc, bi, probe_lvl, cur_conj, all_may, {}, pev);
                std::vector<Term*> up_lits;
                flatten_conjunction(up_cube, up_lits);
                if (up_lits.empty() || up_lits.size() > 8) continue;
                if (b_rel == cur_rel) {
                    self_slots.push_back(std::move(up_lits));
                } else if (!active_rels.count(b_rel) && gg_rel_tier(b_rel) < 3 &&
                           rel_has_body_clause[b_rel]) {
                    upstream_slots.emplace_back(b_rel, std::move(up_lits));
                }
            }

            // Prefer upstream non-self slots first (blocking ANY one slot blocks the multi-body clause!).
            bool helped = false;
            for (const auto& [b_rel, up_lits] : upstream_slots) {
                if (timeout && timeout->is_termination_requested()) break;
                if (!gg_budget_ok()) break;
                PropCheckResult up_pr;
                if (probe_cross_rel(b_rel, up_lits, probe_lvl, hop_depth - 1, up_pr)) {
                    if (shrink_and_absorb(b_rel, probe_lvl, up_lits, up_pr)) {
                        helped = true;
                        break;
                    }
                }
            }
            if (helped) continue;

            // If self-loop slot(s) fired on an intermediate relation, check single-literal INF
            // helpers from `pre_ls` & `cur_cand` (plus strict-side splits of `!=` and
            // phase-guard scoping!) so sequential loops like `FUN -> SAD -> WEE` close cleanly!
            std::vector<Term*> up_helpers;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_uh;
            auto add_uh = [&](Term* t) {
                if (t && seen_uh.insert(t).second) up_helpers.push_back(t);
            };
            for (const auto& pre_ls : self_slots) {
                for (Term* pl : pre_ls) add_uh(pl);
            }
            {
                std::vector<NormAtom> cnas;
                if (decompose_cube_atoms(cur_cand, cnas)) {
                    for (const NormAtom& na : cnas) {
                        if (na.kind == GuideAtomKind::LinLeq && na.is_int) {
                            // Also try tightened strict bound `lhs <= rhs - 1` (e.g. `a >= c /\ a != c` -> `a >= c + 1`!)
                            NormAtom strict_na = na;
                            strict_na.rhs = strict_na.rhs.sub(Rational::one());
                            if (Term* st = norm_atom_to_term(th, strict_na)) add_uh(st);
                        } else if (na.kind == GuideAtomKind::LinNeq && na.is_int) {
                            NormAtom lt_a = na;
                            lt_a.kind = GuideAtomKind::LinLeq;
                            lt_a.rhs = lt_a.rhs.sub(Rational::one());
                            if (Term* t1 = norm_atom_to_term(th, lt_a)) add_uh(t1);
                            NormAtom gt_a = na;
                            gt_a.kind = GuideAtomKind::LinLeq;
                            gt_a.lhs.negate();
                            gt_a.rhs = gt_a.rhs.negate().sub(Rational::one());
                            if (Term* t2 = norm_atom_to_term(th, gt_a)) add_uh(t2);
                        }
                    }
                }
            }
            for (Term* pl : up_helpers) {
                if (timeout && timeout->is_termination_requested()) break;
                if (!gg_budget_ok()) break;
                if (std::find(cur_cand.begin(), cur_cand.end(), pl) != cur_cand.end()) continue;
                Term* one[1] = {pl};
                if (prop.is_blocked_in_frame(cur_rel, ChcPropSolver::INF_LEVEL, one) == LBool::UNSAT) {
                    continue;
                }
                charge_rel_check(cur_rel);
                PropCheckResult hr = prop.check_rel_transition(
                    cur_rel, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                if (hr.status == LBool::UNSAT) {
                    if (add_lemma_up_to(cur_rel, ChcPropSolver::INF_LEVEL,
                                        simplify_chc_term(th, th.mk_not(pl)))) {
                        ++gg_lemmas_absorbed;
                        helped = true;
                    }
                }
            }
            if (helped) continue;
            // Also try scoping `cur_cand` with a non-contradictory phase guard of `cur_rel` at INF_LEVEL!
            if (!self_slots.empty() && cur_cand.size() <= 4 && gg_budget_ok()) {
                uint32_t g_tried = 0;
                for (Term* pg : guide.phase_guards(cur_rel)) {
                    if (g_tried >= 4 || !gg_budget_ok()) break;
                    if (std::find(cur_cand.begin(), cur_cand.end(), pg) != cur_cand.end()) continue;
                    std::vector<Term*> ext = cur_cand;
                    ext.push_back(pg);
                    if (prop.is_blocked_in_frame(cur_rel, ChcPropSolver::INF_LEVEL, ext) == LBool::UNSAT) {
                        continue;
                    }
                    ++g_tried;
                    charge_rel_check(cur_rel);
                    PropCheckResult gr = prop.check_rel_transition(
                        cur_rel, ChcPropSolver::INF_LEVEL, ext, /*use_self_inductive=*/true);
                    if (gr.status == LBool::UNSAT &&
                        shrink_and_absorb(cur_rel, ChcPropSolver::INF_LEVEL, ext, gr)) {
                        helped = true;
                        break;
                    }
                }
            }
            if (helped) continue;
            break;
        }
        active_rels.erase(cur_rel);
        return ok;
    };

    // Try verifying a single candidate cube at `probe_lvl` with bounded CEG refinement:
    //  (1) Init counterexample separation (phase guards + variable bounds)
    //  (2) Upstream multi-body cross-relation CTG propagation
    //  (3) Self-loop single-literal INF helpers + 2-clause mutual inductiveness +
    //      GSpacer Phase-Leap `Project` (backward 3..4-step self-loop unroll -> ConvexClosure -> recurse!)
    std::function<bool(const std::vector<Term*>&, uint32_t, bool&, std::vector<Term*>&, uint32_t)>
        verify_cand_at_level = [&](const std::vector<Term*>& init_cand,
                                   uint32_t probe_lvl,
                                   bool& out_passed_init,
                                   std::vector<Term*>& out_best_init_safe,
                                   uint32_t leap_depth) -> bool {
        out_passed_init = false;
        std::string ck = make_cand_key(init_cand, probe_lvl);
        auto& fcache = gg_failed_cache[rel_id];
        if (auto it = fcache.find(ck); it != fcache.end() &&
            res.lemmas_learned < it->second + 2u) {
            return false;
        }

        // Skip if already blocked at probe_lvl (or INF_LEVEL).
        uint32_t check_lvl = (probe_lvl == ChcPropSolver::INF_LEVEL)
                                 ? ChcPropSolver::INF_LEVEL
                                 : (probe_lvl + 1);
        uint32_t already_lvl = 0;
        if (prop.is_blocked_in_frame(rel_id, check_lvl, init_cand, &already_lvl) == LBool::UNSAT &&
            (already_lvl == ChcPropSolver::INF_LEVEL ||
             (check_lvl != ChcPropSolver::INF_LEVEL && already_lvl >= check_lvl))) {
            return false;
        }

        std::vector<Term*> cur = init_cand;
        for (uint32_t refine_iter = 0; refine_iter < max_refine_here; ++refine_iter) {
            if (timeout && timeout->is_termination_requested()) return false;
            if (!gg_budget_ok()) return false;
            charge_rel_check(rel_id);

            PropCheckResult pr = prop.check_rel_transition(
                rel_id, probe_lvl, cur, /*use_self_inductive=*/true);
            if (pr.status == LBool::UNSAT) {
                if (shrink_and_absorb(rel_id, probe_lvl, cur, pr)) return true;
                return false;
            }
            if (pr.status != LBool::SAT) return false;

            const HornClause& sc = prob.clauses[pr.sat_clause_id];

            // Case A: Refuted by a BASE FACT clause -> refine using Init counterexample separation!
            if (sc.body.empty()) {
                std::vector<Term*> init_vals;
                if (!prop.eval_rel_head_ground(rel_id, pr.sat_clause_local_idx, init_vals)) {
                    break;
                }
                auto seps = guide.refine_against_init(
                    rel_id, cur, init_vals, bad_model_vals, bad_cube_lits);
                if (seps.empty()) break;

                const std::vector<Term*> base_cur = cur;
                std::vector<Term*> next_cur;
                bool adopted_next = false;
                for (Term* sep : seps) {
                    if (timeout && timeout->is_termination_requested()) return false;
                    if (!gg_budget_ok()) return false;
                    std::vector<Term*> ext = base_cur;
                    ext.push_back(sep);
                    if (prop.is_blocked_in_frame(rel_id, check_lvl, ext) == LBool::UNSAT) {
                        continue;
                    }
                    charge_rel_check(rel_id);
                    PropCheckResult er = prop.check_rel_transition(
                        rel_id, probe_lvl, ext, /*use_self_inductive=*/true);
                    if (er.status == LBool::UNSAT) {
                        if (shrink_and_absorb(rel_id, probe_lvl, ext, er)) return true;
                        continue;
                    }
                    if (er.status == LBool::SAT && !adopted_next &&
                        !prob.clauses[er.sat_clause_id].body.empty()) {
                        // Separator eliminated the base-fact counterexample! Keep for Trans refinement.
                        next_cur = std::move(ext);
                        out_passed_init = true;
                        out_best_init_safe = next_cur;
                        adopted_next = true;
                    }
                }
                if (!adopted_next) break;
                cur = std::move(next_cur);
                continue;
            }

            // Fact clauses were checked first by ChcPropSolver, so reaching here means `cur` passed Init!
            out_passed_init = true;
            if (out_best_init_safe.empty()) out_best_init_safe = cur;

            // Extract head-state ground values AND all body-slot projections while
            // `rel_id`'s SAT model is active (handles linear & nonlinear clauses!).
            std::vector<Term*> self_head_mvals;
            (void)prop.eval_rel_head_ground(rel_id, pr.sat_clause_local_idx, self_head_mvals);
            const size_t nslots = std::min<size_t>(sc.body.size(), 4u);
            std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
            Term* cur_conj = mk_conj(th, cur);
            std::vector<std::pair<uint32_t, std::vector<Term*>>> upstream_slots;
            std::vector<std::pair<size_t, std::vector<Term*>>> self_slots;
            std::vector<Term*> first_self_mvals;
            for (size_t bi = 0; bi < nslots; ++bi) {
                mbp::EvalFn pev = prop.make_rel_model_eval(
                    rel_id, pr.sat_clause_local_idx, static_cast<int>(bi));
                Term* pre_cube = project_clause_slot_mbp(
                    sc, bi, probe_lvl, cur_conj, all_may, {}, pev);
                std::vector<Term*> pre_ls;
                flatten_conjunction(pre_cube, pre_ls);
                if (pre_ls.empty() || pre_ls.size() > 8) continue;
                if (sc.body[bi].rel_id == rel_id) {
                    if (first_self_mvals.empty()) {
                        first_self_mvals = extract_rel_model_vals(prob, rel_id, pev);
                    }
                    self_slots.emplace_back(bi, std::move(pre_ls));
                } else if (gg_rel_tier(sc.body[bi].rel_id) < 3 &&
                           rel_has_body_clause[sc.body[bi].rel_id]) {
                    upstream_slots.emplace_back(sc.body[bi].rel_id, std::move(pre_ls));
                }
            }

            // Case B: Upstream relation slot(s) (linear chain OR nonlinear helper call) -> cross-rel CTG!
            if (!upstream_slots.empty()) {
                bool blocked_upstream = false;
                for (const auto& [b_rel, up_lits] : upstream_slots) {
                    if (timeout && timeout->is_termination_requested()) return false;
                    if (!gg_budget_ok()) break;
                    PropCheckResult up_pr;
                    if (probe_cross_rel(b_rel, up_lits, probe_lvl, 6, up_pr)) {
                        if (shrink_and_absorb(b_rel, probe_lvl, up_lits, up_pr)) {
                            blocked_upstream = true;
                            break;
                        }
                    }
                }
                if (blocked_upstream) continue; // Retry `cur` immediately with new upstream lemma!
                if (self_slots.empty()) break;
            }

            // Case C: Self-loop counterexample(s) -> extract predecessor cube `pre_lits`!
            if (self_slots.empty()) break;
            const std::vector<Term*>& pre_lits = self_slots[0].second;

            // C0 (Phase-Guard Scoping): If `cur` passed Init and failed a self-loop in ONE
            //     phase branch (e.g. `c < a` in s_split_54 failing at head `a' = 8001`, or `c != 400`
            //     in s_split_02 failing at head `a' = 201`), try scoping `cur` with a non-contradictory
            //     transition phase guard `pg` that is FALSE on the failing HEAD state `self_head_mvals`!
            if (tier == 0 && cur.size() <= 4 && !self_head_mvals.empty() && gg_budget_ok()) {
                const auto& cparams = prob.rels[rel_id].canonical_params;
                std::unordered_map<TermVariable*, Term*> smap;
                smap.reserve(cparams.size() * 2 + 1);
                for (size_t i = 0; i < cparams.size() && i < self_head_mvals.size(); ++i) {
                    if (self_head_mvals[i]) smap[cparams[i]] = self_head_mvals[i];
                }
                if (!smap.empty()) {
                    uint32_t g_tried = 0;
                    bool scoped_ok = false;
                    for (Term* pg : guide.phase_guards(rel_id)) {
                        if (g_tried >= 6 || !gg_budget_ok()) break;
                        if (timeout && timeout->is_termination_requested()) return false;
                        if (std::find(cur.begin(), cur.end(), pg) != cur.end()) continue;
                        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> gmemo;
                        Term* ev_head = eval_term_at_ground(th, pg, smap, gmemo);
                        if (ev_head != th.false_term()) continue;
                        std::vector<Term*> ext = cur;
                        ext.push_back(pg);
                        // Never emit tautologies or already-implied scoped cubes!
                        if (prop.is_blocked_in_frame(rel_id, check_lvl, ext) == LBool::UNSAT) {
                            continue;
                        }
                        ++g_tried;
                        charge_rel_check(rel_id);
                        PropCheckResult gr = prop.check_rel_transition(
                            rel_id, probe_lvl, ext, /*use_self_inductive=*/true);
                        if (gr.status == LBool::UNSAT) {
                            if (shrink_and_absorb(rel_id, probe_lvl, ext, gr)) {
                                scoped_ok = true;
                                break;
                            }
                        }
                    }
                    if (scoped_ok) continue; // Learned phase-scoped invariant -> retry `cur`!
                }
            }

            // C1: Check if any single literal of `pre_lits` (or a 1-step FM/transitivity
            //     consequence of two linear literals in `pre_lits`) is self-inductive at INF_LEVEL!
            std::vector<Term*> helper_cands = pre_lits;
            if (tier == 0 && pre_lits.size() >= 2 && pre_lits.size() <= 5) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_h(
                    helper_cands.begin(), helper_cands.end());
                std::vector<NormAtom> pnas;
                if (decompose_cube_atoms(pre_lits, pnas)) {
                    for (size_t i = 0; i < pnas.size(); ++i) {
                        if (pnas[i].kind != GuideAtomKind::LinLeq && pnas[i].kind != GuideAtomKind::LinLt) continue;
                        for (size_t j = i + 1; j < pnas.size(); ++j) {
                            if (pnas[j].kind != GuideAtomKind::LinLeq && pnas[j].kind != GuideAtomKind::LinLt) continue;
                            if (pnas[i].is_int != pnas[j].is_int) continue;
                            for (const auto& se : pnas[i].lhs.summands()) {
                                const Rational* cj = pnas[j].lhs.summands().find_ptr(se.key);
                                if (!cj || se.value.signum() == cj->signum()) continue;
                                Rational wi = cj->abs();
                                Rational wj = se.value.abs();
                                SMTAffineTerm comb = pnas[i].lhs;
                                comb.mul(wi);
                                comb.add(wj, pnas[j].lhs);
                                if (comb.is_constant() || comb.num_summands() > 2) continue;
                                Rational crhs = wi.mul(pnas[i].rhs).add(wj.mul(pnas[j].rhs));
                                comb.set_constant(crhs.negate());
                                bool is_strict = (pnas[i].kind == GuideAtomKind::LinLt ||
                                                  pnas[j].kind == GuideAtomKind::LinLt);
                                GuideAtomKind ck_k = (!pnas[i].is_int && is_strict)
                                                         ? GuideAtomKind::LinLt
                                                         : GuideAtomKind::LinLeq;
                                NormAtom cna;
                                if (normalize_linear_atom(std::move(comb), ck_k, pnas[i].is_int, false, cna)) {
                                    if (Term* ct = norm_atom_to_term(th, cna);
                                        ct && seen_h.insert(ct).second) {
                                        helper_cands.push_back(ct);
                                    }
                                }
                                break;
                            }
                        }
                    }
                }
            }
            bool learned_helper = false;
            for (Term* pl : helper_cands) {
                if (timeout && timeout->is_termination_requested()) return false;
                if (!gg_budget_ok()) break;
                if (std::find(cur.begin(), cur.end(), pl) != cur.end()) continue;
                Term* one[1] = {pl};
                if (prop.is_blocked_in_frame(rel_id, ChcPropSolver::INF_LEVEL, one) == LBool::UNSAT) {
                    continue;
                }
                charge_rel_check(rel_id);
                PropCheckResult hr = prop.check_rel_transition(
                    rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                if (hr.status == LBool::UNSAT) {
                    Term* hlem = simplify_chc_term(th, th.mk_not(pl));
                    if (add_lemma_up_to(rel_id, ChcPropSolver::INF_LEVEL, hlem)) {
                        ++gg_lemmas_absorbed;
                        learned_helper = true;
                    }
                }
            }
            if (learned_helper) continue;

            // C2: 2-clause Mutual Inductiveness check `not(cur \/ pre_cube)`!
            if (tier == 0 && cur.size() <= 4 && pre_lits.size() <= 4 && gg_budget_ok()) {
                Term* disj_bad = simplify_chc_term(
                    th, th.mk_or(mk_conj(th, cur), mk_conj(th, pre_lits)));
                if (disj_bad && disj_bad != th.true_term() && disj_bad != th.false_term()) {
                    Term* one_disj[1] = {disj_bad};
                    charge_rel_check(rel_id);
                    PropCheckResult mr = prop.check_rel_transition(
                        rel_id, probe_lvl, one_disj, /*use_self_inductive=*/true);
                    if (mr.status == LBool::UNSAT) {
                        uint32_t eff_lvl = (mr.block_level == ChcPropSolver::INF_LEVEL ||
                                            probe_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(mr.block_level, probe_lvl + 1);
                        bool a1 = add_lemma_up_to(rel_id, eff_lvl,
                                                  simplify_chc_term(th, th.mk_not(mk_conj(th, cur))));
                        bool a2 = add_lemma_up_to(rel_id, eff_lvl,
                                                  simplify_chc_term(th, th.mk_not(mk_conj(th, pre_lits))));
                        if (a1 || a2) {
                            ++gg_lemmas_absorbed;
                            return true;
                        }
                    }
                }
            }

            // C3 (True GSpacer Phase-Leap `Project` Rule):
            // When `cur` passed Init and failed a self-loop with predecessor `pre_1`, unroll
            // up to 3 additional backward MBP steps `pre_1 -> pre_2 -> pre_3 -> pre_4` along
            // the failing self-loop, cluster them via exact ConvexClosure + Project, and prove
            // the earlier-phase invariant recursively (`leap_depth < max_leap_depth`)!
            if (leap_depth < max_leap_depth && sc.body.size() <= 2 &&
                pre_lits.size() <= 6 && gg_budget_ok()) {
                LemmaCluster leap_cl;
                leap_cl.rel_id = rel_id;
                leap_cl.source = ClusterSource::Pob;
                std::string leap_sig;
                bool leap_absorbed = false;

                auto record_leap_step = [&](const std::vector<Term*>& step_lits,
                                            std::span<Term* const> step_mvals) -> bool {
                    std::vector<NormAtom> nas;
                    if (!decompose_cube_atoms(step_lits, nas) || nas.empty() || nas.size() > 8) {
                        return false;
                    }
                    std::vector<size_t> lin_idx;
                    std::vector<Rational> rhs_v;
                    std::string sig;
                    for (size_t i = 0; i < nas.size(); ++i) {
                        sig += nas[i].lhs_key;
                        sig += "|";
                        if (nas[i].is_linear()) {
                            lin_idx.push_back(i);
                            rhs_v.push_back(nas[i].rhs);
                        }
                    }
                    if (lin_idx.empty()) return false;
                    if (leap_cl.template_atoms.empty()) {
                        leap_sig = sig;
                        leap_cl.template_atoms = std::move(nas);
                        leap_cl.linear_indices = std::move(lin_idx);
                    } else if (sig != leap_sig) {
                        return false;
                    }
                    for (const auto& ob : leap_cl.obs) {
                        if (ob.rhs_vec == rhs_v) return false;
                    }
                    ClusterObservation ob;
                    ob.level = probe_lvl;
                    ob.rhs_vec = std::move(rhs_v);
                    ob.model_point = guide.extract_model_point(rel_id, step_mvals);
                    ob.orig_pob_lits = step_lits;
                    leap_cl.obs.push_back(std::move(ob));
                    return true;
                };

                std::vector<Term*> step_cur = pre_lits;
                std::vector<Term*> last_step_mvals = first_self_mvals;
                (void)record_leap_step(step_cur, last_step_mvals);

                for (uint32_t unroll = 0; unroll < 3 && gg_budget_ok(); ++unroll) {
                    if (timeout && timeout->is_termination_requested()) return false;
                    charge_rel_check(rel_id);
                    PropCheckResult ur = prop.check_rel_transition(
                        rel_id, probe_lvl, step_cur, /*use_self_inductive=*/true);
                    if (ur.status == LBool::UNSAT) {
                        if (shrink_and_absorb(rel_id, probe_lvl, step_cur, ur)) {
                            leap_absorbed = true;
                        }
                        break;
                    }
                    if (ur.status != LBool::SAT) break;
                    const HornClause& usc = prob.clauses[ur.sat_clause_id];
                    if (usc.body.empty()) break; // Reached base fact: stop phase leap!
                    size_t self_bi = usc.body.size();
                    for (size_t bi = 0; bi < usc.body.size(); ++bi) {
                        if (usc.body[bi].rel_id == rel_id) { self_bi = bi; break; }
                    }
                    if (self_bi >= usc.body.size()) break;

                    mbp::EvalFn uev = prop.make_rel_model_eval(
                        rel_id, ur.sat_clause_local_idx, static_cast<int>(self_bi));
                    std::vector<int8_t> umay(usc.body.size(), ChcPropSolver::SLOT_MAY);
                    Term* next_cube = project_clause_slot_mbp(
                        usc, self_bi, probe_lvl, mk_conj(th, step_cur), umay, {}, uev);
                    std::vector<Term*> next_lits;
                    flatten_conjunction(next_cube, next_lits);
                    if (next_lits.empty() || next_lits.size() > 6) break;
                    last_step_mvals = extract_rel_model_vals(prob, rel_id, uev);
                    if (!record_leap_step(next_lits, last_step_mvals)) break;
                    step_cur = std::move(next_lits);
                }

                if (!leap_absorbed && leap_cl.obs.size() >= 3 && gg_budget_ok()) {
                    auto leap_cands = guide.synthesize_subsume_candidates(leap_cl);
                    auto leap_proj = guide.synthesize_project_pobs(rel_id, step_cur, last_step_mvals);
                    for (auto& pc : leap_proj) leap_cands.push_back(std::move(pc));
                    std::stable_sort(leap_cands.begin(), leap_cands.end(),
                                     [](const GuidanceCandidate& a, const GuidanceCandidate& b) {
                                         return a.priority < b.priority;
                                     });
                    uint32_t leap_tried = 0;
                    for (const GuidanceCandidate& lc : leap_cands) {
                        if (leap_tried >= 4 || !gg_budget_ok()) break;
                        if (lc.priority > 1) continue;
                        if (timeout && timeout->is_termination_requested()) return false;
                        ++leap_tried;
                        bool l_init = false;
                        std::vector<Term*> l_safe;
                        if (verify_cand_at_level(lc.cube_lits, probe_lvl, l_init, l_safe, leap_depth + 1)) {
                            leap_absorbed = true;
                            break;
                        }
                    }
                }
                if (leap_absorbed) continue; // Earlier-phase invariant learned -> retry `cur`!
            }

            // C4: If probing at finite level `body_lvl >= 1`, try blocking `pre_lits` at `body_lvl - 1`!
            if (tier == 0 && probe_lvl != ChcPropSolver::INF_LEVEL && probe_lvl >= 1 &&
                gg_budget_ok()) {
                charge_rel_check(rel_id);
                PropCheckResult br = prop.check_rel_transition(
                    rel_id, probe_lvl - 1, pre_lits, /*use_self_inductive=*/true);
                if (br.status == LBool::UNSAT) {
                    if (shrink_and_absorb(rel_id, probe_lvl - 1, pre_lits, br)) {
                        continue;
                    }
                }
            }
            break;
        }

        if (fcache.size() < 256) fcache[ck] = res.lemmas_learned;
        return false;
    };

    auto enqueue_may_pob = [&](const std::vector<Term*>& spawn_vec, uint32_t spawn_lvl,
                               const std::vector<TermVariable*>& svars = {}) {
        if (!allow_may_pob_tier || active_pobs_ptr == nullptr || active_pq_ptr == nullptr ||
            active_total_pobs_ptr == nullptr ||
            gg_may_pobs_spawned >= cfg.gg_max_may_pobs ||
            (cfg.max_pobs > 0 && *active_total_pobs_ptr >= cfg.max_pobs) || spawn_vec.empty()) {
            return;
        }
        Term* spawn_cube = simplify_chc_term(th, mk_conj(th, spawn_vec));
        if (spawn_cube && spawn_cube != th.true_term() && spawn_cube != th.false_term() &&
            prop.is_blocked_in_frame(rel_id, spawn_lvl, spawn_vec) != LBool::UNSAT) {
            uint32_t mpid = static_cast<uint32_t>(active_pobs_ptr->size());
            std::vector<Term*> mvals(bad_model_vals.begin(), bad_model_vals.end());
            Pob mp;
            mp.id = mpid;
            mp.parent_id = UINT32_MAX;
            mp.rel_id = rel_id;
            mp.level = spawn_lvl;
            mp.depth = 1;
            mp.cube = spawn_cube;
            mp.closed = false;
            mp.is_conjecture = true;
            mp.conj_gen = static_cast<uint8_t>(source_conj_gen + 1);
            mp.last_must_rf_epoch = UINT64_MAX;
            mp.model_vals = std::move(mvals);
            mp.blocked_level = 0u;
            mp.in_queue = true;
            mp.expand_bnd_enabled = true;
            mp.concretize_count = 0u;
            mp.split_vars = svars;
            active_pobs_ptr->push_back(std::move(mp));
            active_pq_ptr->push(mpid);
            ++(*active_total_pobs_ptr);
            ++gg_may_pobs_spawned;
        }
    };

    bool any_absorbed = false;
    uint32_t cands_tried = 0;
    const uint32_t primary_probe_lvl =
        (tier == 0 || learned_lvl == ChcPropSolver::INF_LEVEL) ? ChcPropSolver::INF_LEVEL
                                                               : body_lvl;
    for (const GuidanceCandidate& gc : candidates) {
        if (cands_tried >= max_cands_here || !gg_budget_ok()) break;
        if (gc.priority > max_prio_here) continue;
        if (timeout && timeout->is_termination_requested()) break;
        ++cands_tried;

        bool passed_init = false;
        std::vector<Term*> best_init_safe;
        if (verify_cand_at_level(gc.cube_lits, primary_probe_lvl, passed_init, best_init_safe, 0)) {
            any_absorbed = true;
            if (!triggered_key.empty()) guide.mark_cluster_subsumed(rel_id, triggered_key);
            uint32_t blk_check_lvl = (primary_probe_lvl == ChcPropSolver::INF_LEVEL)
                                         ? ChcPropSolver::INF_LEVEL
                                         : (primary_probe_lvl + 1);
            if (bad_cube_lits.empty() ||
                prop.is_blocked_in_frame(rel_id, blk_check_lvl, bad_cube_lits) == LBool::UNSAT) {
                break;
            }
            continue;
        }

        // If INF_LEVEL passed Init but failed Trans, try absorbing at finite `body_lvl` on linear problems.
        if (prob_is_linear && primary_probe_lvl == ChcPropSolver::INF_LEVEL && passed_init &&
            body_lvl >= 1 && body_lvl != ChcPropSolver::INF_LEVEL && gg_budget_ok()) {
            const auto& probe_vec = best_init_safe.empty() ? gc.cube_lits : best_init_safe;
            bool dummy_init = false;
            std::vector<Term*> dummy_safe;
            if (verify_cand_at_level(probe_vec, body_lvl, dummy_init, dummy_safe, 0)) {
                any_absorbed = true;
                if (!triggered_key.empty()) guide.mark_cluster_subsumed(rel_id, triggered_key);
                if (bad_cube_lits.empty() ||
                    prop.is_blocked_in_frame(rel_id, body_lvl + 1, bad_cube_lits) == LBool::UNSAT) {
                    break;
                }
                continue;
            }
        }

        // Targeted GSpacer Conjecture / Project May-POB fallback:
        // If a high-priority conjecture passed Init cleanly but needs multi-step backward
        // refinement, enqueue it (and any Init-safe MBP-projected Global POB) as a bounded May-POB!
        if (allow_may_pob_tier && passed_init && gc.allow_may_pob && gc.priority <= 1 &&
            gg_may_pobs_spawned < cfg.gg_max_may_pobs) {
            const auto& spawn_vec = best_init_safe.empty() ? gc.cube_lits : best_init_safe;
            uint32_t spawn_lvl = std::min<uint32_t>(
                std::max<uint32_t>(1u, active_frontier_N),
                std::max<uint32_t>(1u, body_lvl + 1));
            enqueue_may_pob(spawn_vec, spawn_lvl, gc.split_vars);

            if (tier == 0 && !bad_model_vals.empty() && gg_budget_ok() &&
                gg_may_pobs_spawned < cfg.gg_max_may_pobs) {
                auto proj_pobs = guide.synthesize_project_pobs(
                    rel_id, spawn_vec, bad_model_vals, triggered_key);
                for (const auto& pp : proj_pobs) {
                    if (gg_may_pobs_spawned >= cfg.gg_max_may_pobs || !gg_budget_ok()) break;
                    charge_rel_check(rel_id);
                    PropCheckResult p_init = prop.check_rel_transition(rel_id, 0, pp.cube_lits, false);
                    if (p_init.status == LBool::UNSAT) {
                        enqueue_may_pob(pp.cube_lits, spawn_lvl);
                        break;
                    }
                }
            }
        }
    }
    // Deferred non-negativity seeding if standard candidates could not absorb yet!
    if (!any_absorbed && try_seed_nonneg_once()) {
        any_absorbed = true;
    }
    return any_absorbed;
}

std::pair<Term*, uint32_t> SpacerEngine::generalize_blocked_cube(
    uint32_t rel_id,
    uint32_t body_lvl,
    const std::vector<Term*>& orig_lits,
    const std::vector<size_t>& init_core_indices,
    uint32_t init_block_lvl,
    uint32_t ctg_depth,
    std::span<Term* const> pob_model_vals,
    std::span<Term* const> proof_farkas_lits,
    bool allow_expand_bnd) {
    // 0. Fast inductive-literal check at body_lvl == 0: before Init's arbitrary UNSAT core
    //    discards a multi-variable relational literal in favor of a transient loop-bound literal
    //    (e.g. `D >= 2*E` vs `A + B < D`), test whether any single literal in `orig_lits` is
    //    already self-inductive at INF_LEVEL!
    std::vector<Term*> lits;
    uint32_t cur_lvl = (init_block_lvl == 0) ? (body_lvl + 1) : init_block_lvl;
    bool found_single_ind = false;
    if (ctg_depth == 0 && body_lvl == 0 && orig_lits.size() >= 2 && orig_lits.size() <= 6 &&
        init_block_lvl != ChcPropSolver::INF_LEVEL && rel_max_clause_dag[rel_id] <= 256) {
        std::vector<Term*> sorted_single = orig_lits;
        std::stable_sort(sorted_single.begin(), sorted_single.end(),
                         [](const Term* a, const Term* b) {
                             return a->free_vars().size() > b->free_vars().size();
                         });
        for (Term* sl : sorted_single) {
            if (timeout && timeout->is_termination_requested()) break;
            Term* one[1] = {sl};
            PropCheckResult ir = prop.check_rel_transition(
                rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
            if (ir.status == LBool::UNSAT) {
                lits = {sl};
                cur_lvl = ChcPropSolver::INF_LEVEL;
                found_single_ind = true;
                break;
            }
        }
    }

    // 1. Otherwise start from the UNSAT core subset of cube literals!
    //    For pure Int/Real relations, split `(= a b)` in the compact core into
    //    `(<= a b) /\ (>= a b)` BEFORE MIC so MIC can drop one side and learn half-spaces
    //    (`x > c` or `x < c`) in a single step instead of enumerating disequalities `x != c`!
    const bool pure_arith_rel = !prob.has_bv() && !prob.has_datatypes() && !prob.has_arrays() &&
                                (prob.has_ints() || prob.has_reals());
    bool proof_farkas_used = false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> proof_farkas_set;
    if (!found_single_ind) {
        lits.reserve(init_core_indices.size());
        for (size_t idx : init_core_indices) {
            if (idx < orig_lits.size()) lits.push_back(orig_lits[idx]);
        }
        // 1a. Native Simplex Proof-Based Farkas IUC: test exact Farkas half-spaces extracted
        //     directly from LAAnnotation conflict proofs before running MIC!
        if (pure_arith_rel && !proof_farkas_lits.empty() &&
            !(timeout && timeout->is_termination_requested())) {
            std::vector<Term*> pf_vec;
            pf_vec.reserve(proof_farkas_lits.size());
            for (Term* fl : proof_farkas_lits) {
                if (fl && proof_farkas_set.insert(fl).second) pf_vec.push_back(fl);
            }
            if (!pf_vec.empty()) {
                PropCheckResult pfr = prop.check_rel_transition(
                    rel_id, body_lvl, pf_vec, /*use_self_inductive=*/true);
                if (pfr.status == LBool::UNSAT && !pfr.core_indices.empty()) {
                    uint32_t pf_lvl = (pfr.block_level == 0) ? (body_lvl + 1) : pfr.block_level;
                    bool lvl_ok = (pf_lvl == ChcPropSolver::INF_LEVEL) ||
                                  (cur_lvl != ChcPropSolver::INF_LEVEL && pf_lvl >= cur_lvl);
                    if (lvl_ok || pfr.core_indices.size() <= lits.size()) {
                        std::vector<Term*> shrunk;
                        shrunk.reserve(pfr.core_indices.size());
                        for (size_t idx : pfr.core_indices) {
                            if (idx < pf_vec.size()) shrunk.push_back(pf_vec[idx]);
                        }
                        if (!shrunk.empty()) {
                            lits = std::move(shrunk);
                            // Soundness: a generalized cube `pf_vec` is ONLY proven up to `pf_lvl`,
                            // never inherit `orig_lits`'s higher `cur_lvl`!
                            cur_lvl = pf_lvl;
                            proof_farkas_used = true;
                        }
                    }
                }
                // Mixed/multi-clause fallback: append exact proof Farkas half-spaces to `lits`
                // with lowest drop priority so MIC immediately drops redundant point bounds
                // while retaining the exact Simplex-derived thresholds/differences!
                if (!proof_farkas_used && pf_vec.size() <= 8 && lits.size() + pf_vec.size() <= 24) {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> cur_set(lits.begin(), lits.end());
                    for (Term* fl : pf_vec) {
                        if (cur_set.insert(fl).second) lits.push_back(fl);
                    }
                }
            }
        }
        if (!proof_farkas_used && pure_arith_rel && lits.size() <= 32) {
            lits = split_arith_equalities_for_mic(th, lits);
        }
        // Order literals so concrete/single-var/large-DAG literals are tried for dropping FIRST,
        // preserving proof-derived Farkas half-spaces and compact relational & DT tester literals!
        if (lits.size() >= 2) {
            auto drop_priority = [&](const Term* t) -> int {
                if (!t) return 0;
                const size_t nv = t->free_vars().size();
                const size_t sz = dag_size(t);
                int sc = 0;
                if (proof_farkas_set.count(const_cast<Term*>(t))) sc -= 60;
                if (nv <= 1) sc += 40;
                if (t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS) sc += 20;
                if (t->is_application() && t->as_app()->function()->is_tester()) sc -= 25;
                sc += static_cast<int>(std::min<size_t>(sz, 32));
                return sc;
            };
            std::stable_sort(lits.begin(), lits.end(), [&](const Term* a, const Term* b) {
                return drop_priority(a) > drop_priority(b);
            });
        }
    }
    if (lits.empty()) {
        return {th.false_term(), cur_lvl};
    }

    // 2. MIC + CTG literal dropping with relative-inductiveness checks
    const bool heavy_rel = (rel_max_clause_dag[rel_id] > 256 || prob.rels[rel_id].arity() > 12);
    const uint32_t eff_max_ctgs = heavy_rel ? 1u : (prob.has_datatypes() ? 2u : 3u);
    const uint32_t eff_max_ctg_depth =
        heavy_rel ? std::min<uint32_t>(cfg.max_ctg_depth, 1u) : cfg.max_ctg_depth;
    for (size_t i = 0; !found_single_ind && i < lits.size();) {
        if (timeout && timeout->is_termination_requested()) break;
        std::vector<Term*> cand;
        cand.reserve(lits.size() - 1);
        for (size_t j = 0; j < lits.size(); ++j) {
            if (j != i) cand.push_back(lits[j]);
        }

        bool dropped = false;
        uint32_t ctg_tries = 0;
        while (true) {
            if (timeout && timeout->is_termination_requested()) break;
            PropCheckResult dr = prop.check_rel_transition(rel_id, body_lvl, cand, /*use_self_inductive=*/true);
            if (dr.status == LBool::UNSAT) {
                std::vector<Term*> shrunk;
                shrunk.reserve(dr.core_indices.size());
                for (size_t idx : dr.core_indices) {
                    if (idx < cand.size()) shrunk.push_back(cand[idx]);
                }
                lits = std::move(shrunk);
                cur_lvl = (dr.block_level == 0) ? (body_lvl + 1) : dr.block_level;
                dropped = true;
                break;
            }
            if (dr.status != LBool::SAT) break;

            // CTG: try blocking the counterexample predecessor at `body_lvl - 1`!
            if (!cfg.use_ctg || ctg_depth >= eff_max_ctg_depth ||
                body_lvl == 0 || ctg_tries >= eff_max_ctgs) {
                break;
            }
            const HornClause& sc = prob.clauses[dr.sat_clause_id];
            if (sc.body.empty()) break; // Fact counterexample cannot be blocked

            // Extract ALL CTG predecessor cubes FIRST while `rel_id`'s SAT model is still active!
            // Prioritize non-self / smaller-arity slots on nonlinear clauses.
            Term* cand_cube = mk_conj(th, cand);
            std::vector<size_t> slot_order(sc.body.size());
            for (size_t bi = 0; bi < sc.body.size(); ++bi) slot_order[bi] = bi;
            if (sc.body.size() > 1) {
                std::stable_sort(slot_order.begin(), slot_order.end(), [&](size_t a, size_t b) {
                    bool sa = (sc.body[a].rel_id != rel_id);
                    bool sb = (sc.body[b].rel_id != rel_id);
                    if (sa != sb) return sa;
                    return prob.rels[sc.body[a].rel_id].arity() < prob.rels[sc.body[b].rel_id].arity();
                });
            }
            size_t slots_to_try = (sc.body.size() == 1) ? 1u : std::min<size_t>(sc.body.size(), 3u);
            std::vector<std::pair<uint32_t, std::vector<Term*>>> ctg_candidates;
            ctg_candidates.reserve(slots_to_try);
            std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
            for (size_t si = 0; si < slots_to_try; ++si) {
                size_t bi = slot_order[si];
                mbp::EvalFn ctg_eval = prop.make_rel_model_eval(
                    rel_id, dr.sat_clause_local_idx, static_cast<int>(bi));
                Term* ctg_cube = project_clause_slot_mbp(
                    sc, bi, body_lvl, cand_cube, all_may, {}, ctg_eval);
                std::vector<Term*> ctg_lits;
                flatten_conjunction(ctg_cube, ctg_lits);
                if (!ctg_lits.empty()) {
                    ctg_candidates.emplace_back(sc.body[bi].rel_id, std::move(ctg_lits));
                }
            }

            bool blocked_any_ctg = false;
            for (const auto& [b_rel, ctg_lits] : ctg_candidates) {
                PropCheckResult cr = prop.check_rel_transition(
                    b_rel, body_lvl - 1, ctg_lits, /*use_self_inductive=*/true, /*extract_farkas=*/true);
                if (cr.status == LBool::UNSAT) {
                    auto [ctg_lem, ctg_lvl] = generalize_blocked_cube(
                        b_rel, body_lvl - 1, ctg_lits, cr.core_indices, cr.block_level,
                        ctg_depth + 1, {}, cr.farkas_lits, /*allow_expand_bnd=*/false);
                    uint32_t eff_ctg_lvl = (ctg_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(ctg_lvl, body_lvl);
                    if (add_lemma_up_to(b_rel, eff_ctg_lvl, ctg_lem)) {
                        blocked_any_ctg = true;
                        break;
                    }
                }
            }
            if (!blocked_any_ctg) break;
            ++ctg_tries;
        }

        if (!dropped) ++i;
        // If dropped, `lits` shrank (possibly by more than 1 via UNSAT core), so re-check from `i` (clamped).
        if (dropped && i > lits.size()) i = lits.size();
    }

    // 2b. Datatype Constructor Generalization (ADT-LIA / ADT-Spacer):
    //     Weaken concrete constructor equalities `(= x (C a_1 ... a_k))` (k >= 1) to:
    //       (a) just constructor tester `((_ is C) x)` if already blocked (blocks ALL `C(...)` at once!)
    //       (b) tester + selector unfolding `((_ is C) x) /\ (= (sel_j x) a_j)` with MIC literal
    //           dropping of irrelevant payload fields (e.g. drops `(= (head x) 2)` while keeping
    //           `((_ is cons) x) /\ (= (tail x) nil)`, preventing infinite payload enumeration!).
    if (prob.has_datatypes() && ctg_depth == 0 && !lits.empty() && lits.size() <= 8) {
        uint32_t dt_gen_steps = 0;
        for (size_t i = 0; i < lits.size() && dt_gen_steps < 6;) {
            if (timeout && timeout->is_termination_requested()) break;
            Term* lhs = nullptr;
            ApplicationTerm* ctor_app = nullptr;
            if (!match_dt_ctor_eq(lits[i], lhs, ctor_app)) {
                ++i;
                continue;
            }
            Sort* ds = lhs->sort()->real_sort();
            SortSymbol* dsym = ds->symbol();
            if (dsym->dt_constructors().size() < 2) {
                ++i;
                continue;
            }
            size_t ci = 0;
            if (!find_dt_ctor_idx(dsym, ctor_app->function()->name(), ci)) {
                ++i;
                continue;
            }
            ++dt_gen_steps;
            FunctionSymbol* tst_fn = th.instantiate_dt_tester(dsym, ctor_app->function()->name(), ds);
            Term* tst_lit = simplify_chc_term(th, th.term(tst_fn, lhs));

            // (a) Direct tester weakening `(= lhs (C ...))` -> `((_ is C) lhs)` for payloaded ADTs
            //     (e.g. `conslistOfInt(Int, list)`, `node(Int, tree, tree)`) so irrelevant concrete
            //     payloads are generalized immediately without slowing pure unary Peano `Nat` UNSAT.
            bool has_non_dt_payload = false;
            for (Term* p : ctor_app->parameters()) {
                if (!p->sort()->real_sort()->is_datatype_sort()) {
                    has_non_dt_payload = true;
                    break;
                }
            }
            if (has_non_dt_payload) {
                std::vector<Term*> cand = lits;
                cand[i] = tst_lit;
                PropCheckResult tr = prop.check_rel_transition(
                    rel_id, body_lvl, cand, /*use_self_inductive=*/true);
                if (tr.status == LBool::UNSAT) {
                    std::vector<Term*> shrunk;
                    shrunk.reserve(tr.core_indices.size());
                    for (size_t idx : tr.core_indices) {
                        if (idx < cand.size()) shrunk.push_back(cand[idx]);
                    }
                    lits = std::move(shrunk);
                    cur_lvl = (tr.block_level == 0) ? (body_lvl + 1) : tr.block_level;
                    if (i > lits.size()) i = lits.size();
                    continue;
                }
            }

            // (b) 1-level selector unfolding ONLY for payloaded constructors (e.g. `cons(Int, list)`,
            //     `node(Int, tree, tree)`) so irrelevant concrete payloads like `head = 2` are dropped
            //     without injecting nested selectors on pure unary Peano `Nat` terms!
            const size_t ar = ctor_app->num_params();
            if (has_non_dt_payload && ar >= 2 && ar <= 4 && lits.size() + ar <= 12) {
                std::vector<Term*> unfolded;
                unfolded.reserve(lits.size() + ar);
                for (size_t j = 0; j < lits.size(); ++j) {
                    if (j != i) unfolded.push_back(lits[j]);
                }
                unfolded.push_back(tst_lit);
                // Put non-datatype payload fields (Int/Bool/Real) FIRST so they are tried for dropping first!
                std::vector<size_t> sel_order(ar);
                for (size_t s = 0; s < ar; ++s) sel_order[s] = s;
                std::stable_sort(sel_order.begin(), sel_order.end(), [&](size_t a, size_t b) {
                    bool da = ctor_app->param(a)->sort()->real_sort()->is_datatype_sort();
                    bool db = ctor_app->param(b)->sort()->real_sort()->is_datatype_sort();
                    return !da && db;
                });
                size_t sel_start = unfolded.size();
                for (size_t s : sel_order) {
                    FunctionSymbol* sel_fn = th.instantiate_dt_selector(dsym, ci, s, ds->args());
                    Term* sel_eq = simplify_chc_term(
                        th, th.mk_eq(th.term(sel_fn, lhs), ctor_app->param(s)));
                    unfolded.push_back(sel_eq);
                }

                bool any_sel_generalized = false;
                uint32_t uf_lvl = cur_lvl;
                for (size_t k = sel_start; k < unfolded.size();) {
                    if (timeout && timeout->is_termination_requested()) break;
                    // Try dropping selector equality `unfolded[k]` completely.
                    std::vector<Term*> drop_cand;
                    drop_cand.reserve(unfolded.size() - 1);
                    for (size_t j = 0; j < unfolded.size(); ++j) {
                        if (j != k) drop_cand.push_back(unfolded[j]);
                    }
                    PropCheckResult dr = prop.check_rel_transition(
                        rel_id, body_lvl, drop_cand, /*use_self_inductive=*/true);
                    if (dr.status == LBool::UNSAT) {
                        unfolded.erase(unfolded.begin() + static_cast<std::ptrdiff_t>(k));
                        uf_lvl = (dr.block_level == 0) ? (body_lvl + 1) : dr.block_level;
                        any_sel_generalized = true;
                        continue;
                    }
                    // Otherwise, if `unfolded[k]` is itself `(= (sel lhs) (C2 ...))`, try weakening to tester!
                    Term* sub_lhs = nullptr;
                    ApplicationTerm* sub_ctor = nullptr;
                    if (match_dt_ctor_eq(unfolded[k], sub_lhs, sub_ctor)) {
                        Sort* sds = sub_lhs->sort()->real_sort();
                        FunctionSymbol* stst = th.instantiate_dt_tester(
                            sds->symbol(), sub_ctor->function()->name(), sds);
                        Term* stst_lit = simplify_chc_term(th, th.term(stst, sub_lhs));
                        std::vector<Term*> weak_cand = unfolded;
                        weak_cand[k] = stst_lit;
                        PropCheckResult wr = prop.check_rel_transition(
                            rel_id, body_lvl, weak_cand, /*use_self_inductive=*/true);
                        if (wr.status == LBool::UNSAT) {
                            unfolded[k] = stst_lit;
                            uf_lvl = (wr.block_level == 0) ? (body_lvl + 1) : wr.block_level;
                            any_sel_generalized = true;
                        }
                    }
                    ++k;
                }
                if (any_sel_generalized) {
                    lits = std::move(unfolded);
                    cur_lvl = uf_lvl;
                    continue; // Re-scan from `i` in case more DT equalities can be generalized!
                }
            }
            ++i;
        }
    }

    if (pure_arith_rel) {
        remerge_arith_equalities_after_mic(th, lits);
        // 2c. Fast algebraic Farkas linear-combination + problem-constant bound weakening (IUC):
        //     skip heuristic Farkas enumeration when native proof-based Farkas already succeeded!
        if (ctg_depth == 0 && !found_single_ind && !lits.empty() && lits.size() <= 14 &&
            !(timeout && timeout->is_termination_requested())) {
            FarkasIucOutcome iuc = generalize_farkas_and_weaken(
                th, prop, prob, rel_id, body_lvl, lits, cur_lvl, timeout,
                &problem_int_consts, /*enable_farkas=*/!proof_farkas_used,
                &problem_rat_consts, /*enable_expand_bnd=*/allow_expand_bnd);
            if (iuc.improved && !iuc.lits.empty()) {
                lits = std::move(iuc.lits);
                cur_lvl = iuc.block_level;
            }
        }
    }

    Term* mic_lemma = simplify_chc_term(th, th.mk_not(mk_conj(th, lits)));

    // 3. Optional IUC / Craig + Model-Based Interpolation (MBI) over ALL defining clauses of
    //    `rel_id` at `body_lvl` when MIC left >= 2 literals.
    //    Uses proof-based Craig interpolation + MBI fallback on LIA/LRA, and direct MBI
    //    (multi-theory MBP over DT/Array/LIA) on ADT/Array relations! Rate-limited with
    //    exponential backoff so misses never stall Spacer.
    const bool mbi_dt_arr_mode = !prob.has_bv() && (prob.has_datatypes() || prob.has_arrays());
    bool try_interp = cfg.use_interp_gen && ctg_depth == 0 && lits.size() >= 2 &&
                      cur_lvl != ChcPropSolver::INF_LEVEL &&
                      !prob.has_bv() &&
                      (prob.has_ints() || prob.has_reals() || mbi_dt_arr_mode) &&
                      prob.rels[rel_id].arity() <= (mbi_dt_arr_mode ? 8u : 10u) &&
                      prop.head_clauses(rel_id).size() <= 6 &&
                      rel_max_clause_dag[rel_id] <= 180 &&
                      interp_calls_total < 24;
    if (try_interp && interp_skip_countdown > 0) {
        --interp_skip_countdown;
        try_interp = false;
    }
    if (try_interp) {
        const auto& hcs = prop.head_clauses(rel_id);
        const auto& params = prob.rels[rel_id].canonical_params;
        std::vector<Term*> branches;
        branches.reserve(hcs.size());
        size_t total_frame_lits = 0;
        size_t total_branch_nodes = 0;

        for (uint32_t ci : hcs) {
            const HornClause& c = prob.clauses[ci];
            if (body_lvl == 0 && !c.body.empty()) continue;
            if (c.constraint && dag_size(c.constraint) > 180) {
                branches.clear();
                break;
            }
            std::unordered_map<TermVariable*, Term*> fresh;
            for (TermVariable* v : c.vars) {
                fresh[v] = th.create_fresh_term_variable("ig", v->sort());
            }
            std::vector<Term*> a_parts;
            if (c.constraint && c.constraint != th.true_term()) {
                a_parts.push_back(substitute_term(th, c.constraint, fresh));
            }
            for (const RelApp& b : c.body) {
                auto b_ls = active_lemmas_at(b.rel_id, body_lvl);
                total_frame_lits += b_ls.size();
                std::vector<Term*> fa;
                fa.reserve(b.args.size());
                for (Term* a : b.args) fa.push_back(substitute_term(th, a, fresh));
                Term* ff = frame_formula(b.rel_id, body_lvl, fa);
                if (ff != th.true_term()) a_parts.push_back(ff);
            }
            for (size_t k = 0; k < params.size() && k < c.head->args.size(); ++k) {
                a_parts.push_back(th.mk_eq(params[k], substitute_term(th, c.head->args[k], fresh)));
            }
            Term* br = mk_conj(th, a_parts);
            total_branch_nodes += dag_size(br);
            branches.push_back(br);
        }

        if (!branches.empty() && total_frame_lits <= 20 && total_branch_nodes <= 240 &&
            (!timeout || !timeout->is_termination_requested())) {
            ++interp_calls_total;
            TimeoutHandler itp_to;
            int64_t budget_ms = mbi_dt_arr_mode ? 20 : 15;
            if (timeout && timeout->has_timeout()) {
                budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(1, timeout->remaining_ms() / 10));
            }
            itp_to.set_timeout_ms(budget_ms);

            Term* fa = mk_disj(th, branches);
            Term* fb = mk_conj(th, lits);
            Term* itp = nullptr;
            if (!mbi_dt_arr_mode) {
                itp = ChcTreeInterpolator::compute_binary_cut_interpolant(
                    th, fa, fb, params, &itp_to, cfg.sat_solver);
            }
            // Model-Based Interpolation (MBI) on ADT/Array or when proof interpolation fails!
            // Reverse polarity (`B` vs `A`, negated) yields CNF clauses directly suited for Spacer.
            if (!itp && !itp_to.is_termination_requested()) {
                mbp::MbiConfig mcfg;
                mcfg.max_iters = 8;
                mcfg.max_disjuncts = 6;
                mcfg.use_dual_implicant = true;
                mcfg.reverse_polarity = true;
                mcfg.sat_solver = cfg.sat_solver;
                mbp::MbiResult mr = mbp::compute_mbi_interpolant(
                    th, fa, fb, params, {}, mcfg, &itp_to);
                if (mr.status == mbp::MbiStatus::INTERPOLATED && mr.interpolant) {
                    itp = mr.interpolant;
                }
            }
            if (itp && itp != th.true_term() && itp != th.false_term() &&
                !term_has_leaked_aux_symbol(itp) && dag_size(itp) <= 48) {
                Term* simp_itp = simplify_chc_term(th, itp);
                std::vector<Term*> itp_neg_lits;
                negate_lemma_to_cube_lits(th, simp_itp, itp_neg_lits);
                PropCheckResult ir = prop.check_rel_transition(
                    rel_id, body_lvl, itp_neg_lits, /*use_self_inductive=*/true);
                if (ir.status == LBool::UNSAT) {
                    uint32_t itp_lvl = (ir.block_level == 0) ? (body_lvl + 1) : ir.block_level;
                    bool strictly_higher = (itp_lvl == ChcPropSolver::INF_LEVEL) ||
                                           (cur_lvl != ChcPropSolver::INF_LEVEL && itp_lvl > cur_lvl);
                    bool strictly_simpler = count_lemma_disjuncts(simp_itp) < lits.size();
                    if (strictly_higher || strictly_simpler) {
                        interp_fail_streak = 0;
                        return {simp_itp, itp_lvl};
                    }
                }
            }
            ++interp_fail_streak;
            interp_skip_countdown = std::min<uint32_t>(24u, 1u << std::min<uint32_t>(interp_fail_streak, 4u));
        }
    }

    // Record for Global Guidance (with lightweight constant-drift fallback when GG skips
    // a Tier-3 relation, exhausts budget, or does not absorb on a nonlinear relation!).
    if (ctg_depth == 0) {
        uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL)
                               ? ChcPropSolver::INF_LEVEL
                               : std::max<uint32_t>(cur_lvl, body_lvl + 1);
        add_lemma_up_to(rel_id, eff_lvl, mic_lemma);
        bool gg_absorbed_here = false;
        if (gg_enabled && gg_budget_ok() && gg_rel_tier(rel_id) < 3) {
            const auto obs_t0 = std::chrono::steady_clock::now();
            std::vector<GuidanceCandidate> gg_cands;
            std::string trig_key;
            guide.observe_lemma(rel_id, eff_lvl, lits, orig_lits, pob_model_vals,
                                gg_cands, &trig_key);
            gg_elapsed_us += std::chrono::duration_cast<std::chrono::microseconds>(
                                 std::chrono::steady_clock::now() - obs_t0)
                                 .count();
            if (!gg_cands.empty()) {
                gg_absorbed_here = run_global_guidance(
                    rel_id, body_lvl, eff_lvl, gg_cands, trig_key, orig_lits, pob_model_vals);
            }
        }
        if (!gg_absorbed_here &&
            (!gg_enabled || (!prob_is_linear && rel_max_clause_dag[rel_id] <= 256))) {
            try_constant_drift_widening(rel_id, body_lvl, eff_lvl, lits);
        }
    }

    return {mic_lemma, cur_lvl};
}

} // namespace helix::chc::spacer_detail
