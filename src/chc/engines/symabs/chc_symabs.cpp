#include "chc/engines/symabs/chc_symabs.hpp"

#include "chc/chc_verifier.hpp"
#include "chc/engines/symabs/chc_symabs_alpha.hpp"
#include "chc/engines/symabs/chc_symabs_lbe.hpp"
#include "chc/engines/symabs/chc_symabs_wto.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <optional>
#include <unordered_set>

namespace helix::chc {

SymAbsDomainKind parse_symabs_domain(std::string_view name) noexcept {
    if (name == "interval") return SymAbsDomainKind::Interval;
    if (name == "zone") return SymAbsDomainKind::Zone;
    if (name == "octagon" || name == "oct") return SymAbsDomainKind::Octagon;
    if (name == "poly" || name == "polytemplate" || name == "template") {
        return SymAbsDomainKind::PolyTemplate;
    }
    return SymAbsDomainKind::Auto;
}

std::string_view symabs_domain_name(SymAbsDomainKind kind) noexcept {
    switch (kind) {
        case SymAbsDomainKind::Auto: return "auto";
        case SymAbsDomainKind::Interval: return "interval";
        case SymAbsDomainKind::Zone: return "zone";
        case SymAbsDomainKind::Octagon: return "octagon";
        case SymAbsDomainKind::PolyTemplate: return "poly";
    }
    return "auto";
}

bool ChcSymAbs::is_applicable(const ChcProblem& prob, std::string* out_reason) {
    if (prob.rels.empty() || prob.clauses.empty()) {
        if (out_reason) *out_reason = "no-active-relations";
        return false;
    }
    if (prob.has_quantifiers_in_constraints()) {
        if (out_reason) *out_reason = "quantified-constraint-not-supported";
        return false;
    }
    if (prob.has_bv()) {
        if (out_reason) *out_reason = "bv-not-supported";
        return false;
    }
    bool any_num_or_bool = false;
    for (const RelSym& rs : prob.rels) {
        for (Sort* s : rs.arg_sorts) {
            if (!s) continue;
            const Sort* rs_s = s->real_sort();
            if (rs_s->is_int_sort() || rs_s->is_real_sort() || rs_s->is_bool_sort()) {
                any_num_or_bool = true;
                break;
            }
        }
        if (any_num_or_bool) break;
    }
    if (!any_num_or_bool) {
        if (out_reason) *out_reason = "no-numeric-or-bool-params";
        return false;
    }
    return true;
}

struct ChcSymAbsSession::Impl {
    const ChcProblem& orig_prob;
    SymAbsConfig cfg;
    SessionTimeoutProxy timeout_proxy;

    bool applicable = true;
    bool initialized = false;
    std::string inapp_reason;

    SymAbsLbeResult lbe;
    const ChcProblem* work_prob = nullptr;
    SymAbsWto wto;
    std::vector<RelAffineInvariant> owned_karr;
    const std::vector<RelAffineInvariant>* karr_ptr = nullptr;
    SymAbsThresholds thresholds;
    SymAbsPacking packing;

    SymAbsDomainKind cur_domain = SymAbsDomainKind::Interval;
    std::vector<RelDomainLayout> layouts;
    std::vector<PartitionedRelState> states;
    std::vector<uint32_t> head_widen_iters;
    std::vector<std::map<uint8_t, uint32_t>> part_widen_iters;
    std::vector<uint32_t> inner_reset_budget;
    std::vector<std::optional<ClauseAlphaContext>> clause_ctxs;
    std::vector<std::optional<PartitionedRelState>> fact_posts;

    bool facts_seeded = false;
    bool ascending_converged = false;
    bool narrowing_done = false;
    bool restarted_domain = false;
    bool finished_domain = false;
    bool solved_sat = false;
    std::vector<PartitionedRelState> ascending_snapshot;
    ChcSolution cached_sat_solution;
    std::unordered_map<uint32_t, std::vector<Term*>> cached_invariants;

    uint32_t total_iterations = 0;
    uint32_t total_alpha_calls = 0;

    Impl(const ChcProblem& p, const SymAbsConfig& c)
        : orig_prob(p), cfg(c) {
        applicable = ChcSymAbs::is_applicable(orig_prob, &inapp_reason);
        cur_domain = (cfg.domain == SymAbsDomainKind::Auto)
                         ? SymAbsDomainKind::Interval
                         : cfg.domain;
    }

    bool ensure_initialized() {
        if (initialized) return true;
        if (!applicable) return false;
        if (terminated()) return false;

        // 1. Optional controlled cutpoint LBE (respects active timeout_proxy)
        if (cfg.enable_lbe) {
            SymAbsLbeConfig lcfg;
            lcfg.max_lbe_dag_nodes = cfg.max_lbe_dag_nodes;
            lcfg.max_lbe_clauses = cfg.max_lbe_clauses;
            lbe = ChcSymAbsLbe::run(orig_prob, lcfg, &timeout_proxy);
            work_prob = lbe.problem ? lbe.problem.get() : &orig_prob;
        } else {
            work_prob = &orig_prob;
        }
        if (terminated()) return false;

        // 2. Bourdoncle WTO
        wto = SymAbsWto::build(*work_prob);

        // 3. Karr affine invariant pre-analysis (for thresholds, clustering & PolyTemplate)
        if (cfg.use_karr_seed) {
            if (cfg.precomputed_karr && !lbe.modified) {
                karr_ptr = cfg.precomputed_karr;
            } else if (!work_prob->has_bv() && work_prob->rels.size() <= 256) {
                owned_karr = KarrAffineAnalyzer::analyze(*work_prob, &timeout_proxy);
                karr_ptr = &owned_karr;
            }
        }
        if (terminated()) return false;

        // 4. Threshold mining & variable packing
        thresholds = SymAbsThresholds::mine(*work_prob, karr_ptr);
        packing = SymAbsPacking::build(*work_prob, cfg.max_oct_cluster,
                                       cfg.max_extra_templates, karr_ptr);

        init_domain(cur_domain);
        initialized = true;
        return true;
    }

    void init_domain(SymAbsDomainKind dom) {
        cur_domain = (dom == SymAbsDomainKind::Auto) ? SymAbsDomainKind::Interval : dom;
        const size_t R = work_prob->rels.size();
        const size_t C = work_prob->clauses.size();

        layouts.clear();
        layouts.reserve(R);
        states.clear();
        states.reserve(R);
        for (size_t r = 0; r < R; ++r) {
            layouts.push_back(RelDomainLayout::build(
                work_prob->rels[r], packing.rels[r], cur_domain, cfg.max_bool_partition_bits));
            states.push_back(PartitionedRelState::bottom(layouts.back()));
        }
        head_widen_iters.assign(R, 0);
        part_widen_iters.clear();
        part_widen_iters.resize(R);
        inner_reset_budget.assign(R, 2u);
        clause_ctxs.clear();
        clause_ctxs.resize(C);
        fact_posts.clear();
        fact_posts.resize(C);

        facts_seeded = false;
        ascending_converged = false;
        narrowing_done = false;
        restarted_domain = false;
        finished_domain = false;
        solved_sat = false;
        ascending_snapshot.clear();
        cached_invariants.clear();
    }

    // Softly refresh threshold-widening budgets of strict inner WTO heads when an outer loop
    // head ascends (never resetting below `widening_delay`, preserving Mine's unclosed-left
    // invariant and strictly capping resets to `inner_reset_budget`).
    void refresh_inner_threshold_budgets(const std::vector<WtoElement>& elems) {
        for (const WtoElement& el : elems) {
            if (!el.is_component) continue;
            const uint32_t ih = el.head;
            if (ih < inner_reset_budget.size() && inner_reset_budget[ih] > 0) {
                bool refreshed = false;
                if (head_widen_iters[ih] > cfg.widening_delay) {
                    head_widen_iters[ih] = cfg.widening_delay;
                    refreshed = true;
                }
                for (auto& [mask, cnt] : part_widen_iters[ih]) {
                    (void)mask;
                    if (cnt > cfg.widening_delay) {
                        cnt = cfg.widening_delay;
                        refreshed = true;
                    }
                }
                if (refreshed) --inner_reset_budget[ih];
            }
            if (!el.body.empty()) refresh_inner_threshold_budgets(el.body);
        }
    }

    bool domain_has_new_templates(SymAbsDomainKind cand) const noexcept {
        if (cand == SymAbsDomainKind::Zone || cand == SymAbsDomainKind::Octagon) {
            for (const auto& rp : packing.rels) {
                for (const auto& cl : rp.clusters) {
                    if (cl.size() >= 2) return true;
                }
            }
            return false;
        }
        if (cand == SymAbsDomainKind::PolyTemplate) {
            for (const auto& rp : packing.rels) {
                if (!rp.extra_templates.empty()) return true;
            }
            return false;
        }
        return true;
    }

    bool escalate() {
        if (!applicable || solved_sat) return false;
        if (!ensure_initialized()) return false;
        SymAbsDomainKind next = cur_domain;
        while (true) {
            if (next == SymAbsDomainKind::Interval) next = SymAbsDomainKind::Zone;
            else if (next == SymAbsDomainKind::Zone) next = SymAbsDomainKind::Octagon;
            else if (next == SymAbsDomainKind::Octagon) next = SymAbsDomainKind::PolyTemplate;
            else return false;

            if (domain_has_new_templates(next)) {
                init_domain(next);
                return true;
            }
        }
    }

    bool terminated() const noexcept {
        return timeout_proxy.is_termination_requested();
    }

    ClauseAlphaContext& get_clause_ctx(uint32_t ci) {
        if (!clause_ctxs[ci].has_value()) {
            const uint32_t h = work_prob->clauses[ci].head->rel_id;
            clause_ctxs[ci] = ClauseAlphaContext::build(
                *work_prob, ci, layouts[h], &timeout_proxy, cfg.sat_solver);
        }
        return *clause_ctxs[ci];
    }

    // Evaluate all incoming clauses to `rel_id` and return their joined postcondition.
    bool eval_incoming(uint32_t rel_id,
                       bool is_narrowing,
                       bool use_head_hint,
                       PartitionedRelState& out_cand) {
        out_cand = PartitionedRelState::bottom(layouts[rel_id]);
        for (uint32_t ci : wto.incoming[rel_id]) {
            if (terminated()) return false;
            const HornClause& c = work_prob->clauses[ci];
            if (c.body.empty()) {
                if (!fact_posts[ci].has_value()) {
                    ClauseAlphaContext& ctx = get_clause_ctx(ci);
                    AlphaClauseResult ar = compute_clause_post(
                        *work_prob, ctx, layouts, states, nullptr, &timeout_proxy);
                    total_alpha_calls += ar.symba_calls;
                    if (!ar.ok) return false;
                    fact_posts[ci] = std::move(ar.post);
                }
                if (!fact_posts[ci]->is_bottom()) {
                    out_cand = PartitionedRelState::join(layouts[rel_id], out_cand, *fact_posts[ci]);
                }
                continue;
            }
            const PartitionedRelState* hint =
                (!is_narrowing && use_head_hint && !states[rel_id].is_bottom())
                    ? &states[rel_id]
                    : nullptr;
            ClauseAlphaContext& ctx = get_clause_ctx(ci);
            AlphaClauseResult ar = compute_clause_post(
                *work_prob, ctx, layouts, states, hint, &timeout_proxy);
            total_alpha_calls += ar.symba_calls;
            if (!ar.ok) return false;
            if (!ar.infeasible && !ar.post.is_bottom()) {
                out_cand = PartitionedRelState::join(layouts[rel_id], out_cand, ar.post);
            }
        }
        if (!out_cand.is_bottom()) {
            out_cand.close_all(layouts[rel_id]);
        }
        return true;
    }

    // Stabilize a Bourdoncle WTO element list. Returns false if aborted by timeout/iter cap.
    bool stabilize_list(const std::vector<WtoElement>& elems,
                        uint32_t max_iters,
                        bool* out_changed = nullptr) {
        for (const WtoElement& el : elems) {
            if (terminated()) return false;
            if (max_iters > 0 && total_iterations >= max_iters) return false;

            if (!el.is_component) {
                ++total_iterations;
                PartitionedRelState cand;
                if (!eval_incoming(el.head, /*is_narrowing=*/false, /*use_head_hint=*/true, cand)) {
                    return false;
                }
                if (!cand.is_leq(states[el.head])) {
                    states[el.head] = PartitionedRelState::join(layouts[el.head], states[el.head], cand);
                    states[el.head].close_all(layouts[el.head]);
                    if (out_changed) *out_changed = true;
                }
                continue;
            }

            // Component(head, body): iterate until BOTH head AND body are stable.
            // In CHC hypergraphs, an SCC may have entry edges entering a body node rather
            // than `head`, so `states[head]` can initially be BOTTOM while `el.body` is
            // reachable; therefore we must evaluate `el.body` at least once on `first_pass`
            // even if `states[head]` is currently BOTTOM.
            const uint32_t h = el.head;
            bool first_pass = true;
            while (true) {
                if (terminated()) return false;
                if (max_iters > 0 && total_iterations >= max_iters) return false;
                ++total_iterations;

                PartitionedRelState cand;
                if (!eval_incoming(h, /*is_narrowing=*/false, /*use_head_hint=*/true, cand)) {
                    return false;
                }

                const bool stable = cand.is_leq(states[h]);
                if (stable) {
                    if (first_pass && !el.body.empty()) {
                        first_pass = false;
                        bool body_changed = false;
                        if (!stabilize_list(el.body, max_iters, &body_changed)) return false;
                        if (body_changed) {
                            if (out_changed) *out_changed = true;
                            continue;
                        }
                    }
                    break;
                }

                // Per-partition delayed threshold widening (never consumes delay on BOTTOM;
                // preserves Mine 2006 unclosed-left discipline once widening starts).
                const bool was_bottom = states[h].is_bottom();
                states[h] = PartitionedRelState::widen_with_counters(
                    layouts[h], states[h], cand, &thresholds,
                    cfg.widening_delay, cfg.max_threshold_widening_steps,
                    head_widen_iters[h], part_widen_iters[h]);
                if (out_changed) *out_changed = true;
                first_pass = false;

                if (!el.body.empty()) {
                    if (!was_bottom) refresh_inner_threshold_budgets(el.body);
                    if (!stabilize_list(el.body, max_iters, out_changed)) return false;
                }
            }
        }
        return true;
    }

    // Collect WTO vertices in traversal order (for narrowing passes).
    void collect_wto_order(const std::vector<WtoElement>& elems, std::vector<uint32_t>& out) const {
        for (const WtoElement& el : elems) {
            out.push_back(el.head);
            if (el.is_component) collect_wto_order(el.body, out);
        }
    }

    ChcSolution build_work_solution(const std::vector<PartitionedRelState>& st) const {
        Theory& th = *work_prob->th;
        ChcSolution sol;
        for (size_t r = 0; r < work_prob->rels.size(); ++r) {
            const RelSym& rs = work_prob->rels[r];
            Term* inv = st[r].concretize(th, rs, layouts[r]);
            sol.set(rs.id, rs.fn, rs.canonical_params, inv);
        }
        return sol;
    }

    // Independently check that `sol` satisfies every non-query Horn clause of `work_prob`.
    bool verify_non_query_inductiveness(const ChcSolution& sol) {
        Theory& th = *work_prob->th;
        for (const HornClause& c : work_prob->clauses) {
            if (c.is_query()) continue;
            if (terminated()) return false;
            std::vector<Term*> parts;
            if (c.constraint && c.constraint != th.true_term()) parts.push_back(c.constraint);
            for (const RelApp& b : c.body) {
                Term* bt = sol.substitute_app(th, *work_prob, b);
                if (bt == th.false_term()) {
                    parts.clear();
                    parts.push_back(th.false_term());
                    break;
                }
                if (bt != th.true_term()) parts.push_back(bt);
            }
            if (parts.size() == 1 && parts[0] == th.false_term()) continue;
            Term* ht = sol.substitute_app(th, *work_prob, *c.head);
            if (ht == th.true_term()) continue;
            parts.push_back(th.mk_not(ht));

            if (work_prob->has_datatypes()) {
                std::vector<Term*> dt_ax;
                ChcVerifier::collect_dt_size_axioms(th, parts, dt_ax);
                for (Term* ax : dt_ax) parts.push_back(ax);
            }

            ChcWorkerSolver worker(th, WorkerMode::Standard, 0, &timeout_proxy, cfg.sat_solver);
            for (Term* p : parts) worker.assert_formula(p);
            LBool r = worker.check_sat();
            if (r != LBool::UNSAT) return false;
        }
        return true;
    }

    // Check all query clauses under `sol`. Returns true iff every query is UNSAT.
    // On any SAT query, mines extra linear templates for PolyTemplate escalation.
    bool check_queries(const ChcSolution& sol) {
        Theory& th = *work_prob->th;
        bool all_unsat = true;
        for (uint32_t ci : wto.query_clauses) {
            if (terminated()) return false;
            const HornClause& c = work_prob->clauses[ci];
            std::vector<Term*> parts;
            if (c.constraint && c.constraint != th.true_term()) parts.push_back(c.constraint);
            for (const RelApp& b : c.body) {
                Term* bt = sol.substitute_app(th, *work_prob, b);
                if (bt == th.false_term()) {
                    parts.clear();
                    parts.push_back(th.false_term());
                    break;
                }
                if (bt != th.true_term()) parts.push_back(bt);
            }
            if (parts.size() == 1 && parts[0] == th.false_term()) continue;
            if (work_prob->has_datatypes()) {
                std::vector<Term*> dt_ax;
                ChcVerifier::collect_dt_size_axioms(th, parts, dt_ax);
                for (Term* ax : dt_ax) parts.push_back(ax);
            }
            ChcWorkerSolver worker(th, WorkerMode::Standard, 0, &timeout_proxy, cfg.sat_solver);
            for (Term* p : parts) worker.assert_formula(p);
            LBool r = worker.check_sat();
            if (r != LBool::UNSAT) {
                all_unsat = false;
                // Mine extra linear templates from violated query guard for PolyTemplate escalation.
                if (cfg.max_extra_templates > 0 && c.constraint) {
                    for (const RelApp& b : c.body) {
                        std::unordered_map<TermVariable*, uint32_t> vmap;
                        for (uint32_t pi = 0; pi < b.args.size(); ++pi) {
                            if (b.args[pi] && b.args[pi]->is_variable()) {
                                vmap.emplace(b.args[pi]->as_var(), pi);
                            }
                        }
                        SymAbsPacking::add_extra_templates_from_term(
                            *work_prob, b.rel_id, c.constraint, vmap,
                            packing.rels[b.rel_id].extra_templates, cfg.max_extra_templates);
                    }
                }
                break;
            }
        }
        return all_unsat;
    }

    // Export compact, globally 1-inductive invariants on all original relations
    // (back-translating through LBE when LBE eliminated intermediate predicates so
    // the full exported invariant set remains jointly 1-inductive on `orig_prob`).
    void extract_inductive_hints(const std::vector<PartitionedRelState>& st,
                                 const ChcSolution& work_sol) {
        cached_invariants.clear();
        Theory& th = *orig_prob.th;
        ChcSolution orig_sol = lbe.modified
                                   ? lbe.back_translators.translate_solution(th, work_sol)
                                   : work_sol;
        for (size_t r = 0; r < orig_prob.rels.size(); ++r) {
            std::vector<Term*> atoms;
            if (!lbe.eliminated_rels.count(static_cast<uint32_t>(r)) && r < st.size()) {
                st[r].collect_inductive_atoms(th, work_prob->rels[r], layouts[r], atoms);
            } else if (const RelInvariant* inv = orig_sol.find(static_cast<uint32_t>(r));
                       inv && inv->body) {
                flatten_conjunction(inv->body, atoms);
            }
            std::vector<Term*> clean;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
            for (Term* a : atoms) {
                if (clean.size() >= 16u) break;
                if (!a || a == th.true_term() || term_has_leaked_aux_symbol(a)) continue;
                if (dag_size(a) > 32u) continue;
                if (seen.insert(a).second) clean.push_back(a);
            }
            if (!clean.empty()) {
                cached_invariants[static_cast<uint32_t>(r)] = std::move(clean);
            }
        }
    }

    SymAbsResult run_impl(uint32_t max_iters, const TimeoutHandler* active_timeout) {
        SessionTimeoutGuard guard(timeout_proxy, active_timeout);
        SymAbsResult res;
        res.final_domain = cur_domain;

        if (!applicable) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = inapp_reason;
            return res;
        }
        if (!ensure_initialized()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = terminated() ? "timeout" : inapp_reason;
            return res;
        }
        if (solved_sat) {
            res.status = LBool::SAT;
            res.solution = cached_sat_solution;
            res.iterations = total_iterations;
            res.alpha_calls = total_alpha_calls;
            return res;
        }
        if (finished_domain) {
            res.status = LBool::UNKNOWN;
            res.iterations = total_iterations;
            res.alpha_calls = total_alpha_calls;
            res.inductive_invariants = cached_invariants;
            res.reason_unknown = "imprecise-abstract-domain";
            return res;
        }

        // 1..5 wrapped in a loop allowing at most 1 Halbwachs-Henry guided restart when
        // descending narrowing strictly tightened bounds yet safety query still failed.
        while (true) {
            // 1. Seed initial states from fact clauses once per pass (reuses cached fact_posts!).
            if (!facts_seeded) {
                for (uint32_t ci : wto.fact_clauses) {
                    if (terminated()) {
                        res.reason_unknown = "timeout";
                        res.iterations = total_iterations;
                        res.alpha_calls = total_alpha_calls;
                        return res;
                    }
                    const uint32_t h = work_prob->clauses[ci].head->rel_id;
                    if (!fact_posts[ci].has_value()) {
                        ClauseAlphaContext& ctx = get_clause_ctx(ci);
                        AlphaClauseResult ar = compute_clause_post(
                            *work_prob, ctx, layouts, states, nullptr, &timeout_proxy);
                        total_alpha_calls += ar.symba_calls;
                        if (!ar.ok) {
                            res.reason_unknown = "timeout";
                            res.iterations = total_iterations;
                            res.alpha_calls = total_alpha_calls;
                            return res;
                        }
                        fact_posts[ci] = ar.post;
                    }
                    if (!fact_posts[ci]->is_bottom()) {
                        states[h] = PartitionedRelState::join(layouts[h], states[h], *fact_posts[ci]);
                        states[h].close_all(layouts[h]);
                    }
                }
                facts_seeded = true;
            }

            // 2. Bourdoncle WTO ascending fixpoint iteration.
            if (!ascending_converged) {
                if (!stabilize_list(wto.elements, max_iters)) {
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    res.reason_unknown = terminated() ? "timeout" : "iteration-limit";
                    // CRITICAL SOUNDNESS: NEVER export inductive_invariants before convergence!
                    return res;
                }
                // Close all converged states (preserves concretization gamma(I) identically).
                for (size_t r = 0; r < states.size(); ++r) {
                    if (!states[r].is_bottom()) states[r].close_all(layouts[r]);
                }
                ascending_snapshot = states;
                ascending_converged = true;
            }

            // 3. Descending narrowing passes (bounded, early-exit on fixpoint, post-verified).
            bool narrowed_changed = false;
            if (!narrowing_done && cfg.narrowing_iters > 0 && !terminated()) {
                std::vector<uint32_t> order;
                collect_wto_order(wto.elements, order);
                bool aborted_narrow = false;
                for (uint32_t pass = 0; pass < cfg.narrowing_iters && !terminated(); ++pass) {
                    bool pass_changed = false;
                    for (uint32_t r : order) {
                        if (terminated()) {
                            aborted_narrow = true;
                            break;
                        }
                        if (states[r].is_bottom()) continue;
                        PartitionedRelState cand;
                        if (!eval_incoming(r, /*is_narrowing=*/true, /*use_head_hint=*/false, cand)) {
                            aborted_narrow = true;
                            break;
                        }
                        PartitionedRelState nxt = PartitionedRelState::narrow(layouts[r], states[r], cand);
                        if (!nxt.equals(states[r])) {
                            states[r] = std::move(nxt);
                            pass_changed = true;
                            narrowed_changed = true;
                        }
                    }
                    if (aborted_narrow || !pass_changed) break;
                }
                if (!aborted_narrow) {
                    narrowing_done = true;
                } else {
                    // Restore verified ascending post-fixpoint before resuming or exiting!
                    states = ascending_snapshot;
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    res.reason_unknown = "timeout";
                    return res;
                }
            }

            // 4. Verify post-fixpoint inductiveness (reverts to ascending snapshot if narrowing
            //    lost inductiveness due to incomplete nonlinear queries).
            ChcSolution work_sol = build_work_solution(states);
            bool inductive_ok = verify_non_query_inductiveness(work_sol);
            if (!inductive_ok && narrowed_changed && !terminated()) {
                states = ascending_snapshot;
                narrowed_changed = false;
                work_sol = build_work_solution(states);
                inductive_ok = verify_non_query_inductiveness(work_sol);
            }

            if (!inductive_ok) {
                res.iterations = total_iterations;
                res.alpha_calls = total_alpha_calls;
                res.reason_unknown = terminated() ? "timeout" : "inductiveness-unverified";
                return res;
            }

            // 5. Check safety queries!
            if (check_queries(work_sol)) {
                ChcSolution orig_sol = lbe.modified
                                           ? lbe.back_translators.translate_solution(*orig_prob.th, work_sol)
                                           : work_sol;
                bool verified = true;
                std::string verr;
                if (cfg.verify_solution) {
                    verified = ChcVerifier::verify_solution(
                        orig_prob, orig_sol, verr, &timeout_proxy, cfg.sat_solver);
                }
                if (verified) {
                    solved_sat = true;
                    finished_domain = true;
                    cached_sat_solution = orig_sol;
                    res.status = LBool::SAT;
                    res.solution = std::move(orig_sol);
                    res.iterations = total_iterations;
                    res.alpha_calls = total_alpha_calls;
                    return res;
                }
                res.reason_unknown = "verification-failed: " + verr;
                break;
            }

            // 5b. Halbwachs-Henry 1-shot Guided Restart: if narrowing strictly tightened bounds
            //     yet query still failed (e.g., an upstream loop narrowed cleanly after widening
            //     overshot into a downstream loop), inject all finite narrowed bounds as landmarks
            //     and perform one fast guided restart (reusing cached workers & fact posts!).
            if (cfg.enable_guided_restart && narrowed_changed && !restarted_domain && !terminated() &&
                (max_iters == 0 || total_iterations < max_iters)) {
                restarted_domain = true;
                for (size_t r = 0; r < states.size(); ++r) {
                    std::vector<std::pair<uint32_t, Rational>> u_marks;
                    std::vector<Rational> r_marks;
                    states[r].collect_finite_landmarks(layouts[r], u_marks, r_marks);
                    for (const auto& [pidx, val] : u_marks) {
                        thresholds.add_landmark(static_cast<uint32_t>(r), pidx, val);
                    }
                    for (const auto& val : r_marks) {
                        thresholds.add_landmark(static_cast<uint32_t>(r), UINT32_MAX, val);
                    }
                }
                // Save current verified hints in case the restart hits timeout/iteration limit.
                extract_inductive_hints(states, work_sol);
                for (size_t r = 0; r < states.size(); ++r) {
                    states[r] = PartitionedRelState::bottom(layouts[r]);
                    head_widen_iters[r] = 0;
                    part_widen_iters[r].clear();
                    inner_reset_budget[r] = 2u;
                }
                facts_seeded = false;
                ascending_converged = false;
                narrowing_done = false;
                continue;
            }

            res.reason_unknown = terminated() ? "timeout" : "imprecise-abstract-domain";
            // 6. Safety not yet proven, but we HAVE a verified globally 1-inductive invariant!
            if (!terminated()) {
                extract_inductive_hints(states, work_sol);
                finished_domain = true;
                res.inductive_invariants = cached_invariants;
            }
            break;
        }
        res.iterations = total_iterations;
        res.alpha_calls = total_alpha_calls;
        return res;
    }
};

ChcSymAbsSession::ChcSymAbsSession(const ChcProblem& prob, const SymAbsConfig& cfg)
    : impl_(std::make_unique<Impl>(prob, cfg)) {}

ChcSymAbsSession::~ChcSymAbsSession() = default;

SymAbsResult ChcSymAbsSession::run(uint32_t max_iterations, const TimeoutHandler* timeout) {
    return impl_->run_impl(max_iterations, timeout);
}

bool ChcSymAbsSession::escalate_domain() {
    return impl_->escalate();
}

SymAbsDomainKind ChcSymAbsSession::current_domain() const noexcept {
    return impl_->cur_domain;
}

SymAbsResult ChcSymAbs::solve(const ChcProblem& prob,
                              const SymAbsConfig& cfg,
                              const TimeoutHandler* timeout) {
    ChcSymAbsSession sess(prob, cfg);
    SymAbsResult best = sess.run(cfg.max_iterations, timeout);
    if (best.status == LBool::SAT || cfg.domain != SymAbsDomainKind::Auto) {
        return best;
    }
    if (timeout && timeout->is_termination_requested()) {
        return best;
    }
    if (best.reason_unknown == "no-active-relations" ||
        best.reason_unknown == "quantified-constraint-not-supported" ||
        best.reason_unknown == "bv-not-supported" ||
        best.reason_unknown == "no-numeric-or-bool-params") {
        return best;
    }

    // Auto domain escalation: Interval -> Zone -> Octagon -> PolyTemplate
    while (sess.escalate_domain()) {
        if (timeout && timeout->is_termination_requested()) break;
        if (cfg.max_iterations > 0 && best.iterations >= cfg.max_iterations) break;
        SymAbsResult cur = sess.run(cfg.max_iterations, timeout);
        best.iterations = cur.iterations;
        best.alpha_calls = cur.alpha_calls;
        best.final_domain = cur.final_domain;
        if (!cur.inductive_invariants.empty()) {
            best.inductive_invariants = std::move(cur.inductive_invariants);
        }
        if (cur.status == LBool::SAT) {
            best.status = LBool::SAT;
            best.solution = std::move(cur.solution);
            best.reason_unknown.clear();
            return best;
        }
        if (!cur.reason_unknown.empty()) {
            best.reason_unknown = cur.reason_unknown;
        }
    }
    return best;
}

} // namespace helix::chc
