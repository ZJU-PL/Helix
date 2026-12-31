#include "chc/engines/symabs/chc_symabs_alpha.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "opt/optsmt.hpp"

#include <algorithm>
#include <climits>

namespace helix::chc {

namespace {

struct ScopedWorkerPop {
    ChcWorkerSolver& w;
    explicit ScopedWorkerPop(ChcWorkerSolver& worker) : w(worker) { w.push(1); }
    ~ScopedWorkerPop() { w.pop(1); }
    ScopedWorkerPop(const ScopedWorkerPop&) = delete;
    ScopedWorkerPop& operator=(const ScopedWorkerPop&) = delete;
};

Term* mk_worker_mask_eq(Theory& wth, std::span<Term* const> bool_terms, uint8_t mask) {
    std::vector<Term*> parts;
    parts.reserve(bool_terms.size());
    for (size_t k = 0; k < bool_terms.size(); ++k) {
        bool bit = ((mask >> k) & 1u) != 0u;
        parts.push_back(bit ? bool_terms[k] : wth.mk_not(bool_terms[k]));
    }
    return mk_conj(wth, parts);
}

bool read_worker_bool_mask(ChcWorkerSolver& worker,
                           std::span<Term* const> bool_terms,
                           uint8_t& out_mask) {
    Theory& pth = worker.parent_theory();
    uint8_t mask = 0;
    for (size_t k = 0; k < bool_terms.size(); ++k) {
        Term* val = worker.eval_worker(bool_terms[k]);
        if (val == pth.true_term()) {
            mask = static_cast<uint8_t>(mask | (1u << k));
        } else if (val == pth.false_term()) {
            // bit stays 0
        } else {
            return false;
        }
    }
    out_mask = mask;
    return true;
}

// Compute the best numeric abstraction inside the currently-pushed scope of `ctx.worker`.
NumericState abstract_numeric_in_scope(ClauseAlphaContext& ctx,
                                       const RelDomainLayout& head_layout,
                                       const NumericState* hint_num,
                                       const TimeoutHandler* timeout,
                                       bool& out_ok,
                                       bool& out_infeasible,
                                       uint32_t& out_symba_calls) {
    out_ok = true;
    out_infeasible = false;

    if (timeout && timeout->is_termination_requested()) {
        out_ok = false;
        return NumericState::bottom(head_layout);
    }

    const size_t n_tmpls = head_layout.templates.size();
    if (n_tmpls == 0) {
        // Zero numeric parameters: only reachability matters.
        if (hint_num != nullptr && !hint_num->is_bottom()) {
            return NumericState::top(head_layout);
        }
        LBool r = ctx.worker->check_sat();
        if (r == LBool::UNSAT) {
            out_infeasible = true;
            return NumericState::bottom(head_layout);
        }
        if (r == LBool::UNKNOWN) {
            if (timeout && timeout->is_termination_requested()) {
                out_ok = false;
                return NumericState::bottom(head_layout);
            }
            return NumericState::top(head_layout);
        }
        return NumericState::top(head_layout);
    }

    NumericState res = NumericState::top(head_layout);
    std::vector<opt::BoxObjectiveSpec> specs;
    std::vector<size_t> active_tids;
    specs.reserve(n_tmpls);
    active_tids.reserve(n_tmpls);

    const bool use_hint = (hint_num != nullptr && !hint_num->is_bottom());
    for (size_t tid = 0; tid < n_tmpls; ++tid) {
        opt::BoxObjectiveSpec sp;
        sp.term = ctx.head_template_terms[tid];
        sp.is_max = true;
        sp.pure_linear_safe = ctx.is_pure_linear_arith;
        if (use_hint) {
            opt::OptValue hb = hint_num->get_template_bound(head_layout, tid);
            if (hb.is_pos_inf()) {
                // Already widened to +oo: skip completely!
                continue;
            }
            if (hb.is_finite()) {
                sp.initial_bound = hb;
            }
        }
        specs.push_back(std::move(sp));
        active_tids.push_back(tid);
    }

    if (specs.empty()) {
        return res; // All templates already +oo
    }

    if (!ctx.worker->prepare_budget()) {
        out_ok = false;
        return NumericState::bottom(head_layout);
    }

    opt::OptSmtConfig ocfg;
    ocfg.engine = "symba";
    ocfg.capture_models = false;
    ocfg.bisect_rounds = ctx.is_pure_linear_arith ? 32u : 12u;
    if (timeout && timeout->has_timeout()) {
        ocfg.timeout_ms = std::max<int64_t>(1, timeout->remaining_ms());
    }
    if (timeout && timeout->has_resource_limit()) {
        uint64_t rem_r = timeout->remaining_resource();
        if (rem_r == 0) {
            out_ok = false;
            return NumericState::bottom(head_layout);
        }
        ocfg.rlimit = static_cast<int64_t>(std::min<uint64_t>(rem_r, static_cast<uint64_t>(INT64_MAX)));
    }

    opt::SymbaBoxResult sres = opt::optimize_box_symba(ctx.worker->solver(), specs, ocfg);
    ctx.worker->charge_external_resource(sres.resource_used);
    ++out_symba_calls;

    if (timeout && timeout->is_termination_requested()) {
        out_ok = false;
        return NumericState::bottom(head_layout);
    }

    if (sres.overall == LBool::UNSAT) {
        out_infeasible = true;
        return NumericState::bottom(head_layout);
    }

    for (size_t k = 0; k < active_tids.size(); ++k) {
        const size_t tid = active_tids[k];
        const auto& br = sres.results[k];
        if (br.status == LBool::SAT) {
            res.set_template_bound(head_layout, tid, br.upper);
        } else {
            // Sound over-approximation on UNKNOWN: use proven finite upper bound if any, else +oo.
            if (br.upper.is_finite()) {
                res.set_template_bound(head_layout, tid, br.upper);
            } else {
                res.set_template_bound(head_layout, tid, opt::OptValue::pos_inf());
            }
        }
    }

    res.close(head_layout);
    return res;
}

} // namespace

ClauseAlphaContext ClauseAlphaContext::build(const ChcProblem& prob,
                                             uint32_t clause_id,
                                             const RelDomainLayout& head_layout,
                                             const TimeoutHandler* timeout,
                                             const std::string& sat_solver) {
    ClauseAlphaContext ctx;
    ctx.clause_id = clause_id;
    const HornClause& c = prob.clauses[clause_id];
    ctx.head_rel = c.head->rel_id;
    Theory& th = *prob.th;

    ctx.worker = std::make_unique<ChcWorkerSolver>(
        th, WorkerMode::Standard, 0, timeout, sat_solver);

    // Skolemize all clause variables once at level 0.
    for (TermVariable* v : c.vars) {
        ctx.worker->skolemize_var(v);
    }

    // Collect ADT `_size` axioms if any, and assert permanent clause constraint at level 0.
    std::vector<Term*> base_terms;
    if (c.constraint && c.constraint != th.true_term()) {
        base_terms.push_back(c.constraint);
    }
    std::vector<Term*> dt_axioms;
    if (prob.has_datatypes() && !base_terms.empty()) {
        ChcVerifier::collect_dt_size_axioms(th, base_terms, dt_axioms);
    }

    bool pure_lin = true;
    auto check_lin = [&](Term* wt) {
        if (pure_lin && wt && !opt::is_pure_linear_term(wt)) {
            pure_lin = false;
        }
    };

    if (c.constraint && c.constraint != th.true_term()) {
        Term* wc = ctx.worker->to_worker(c.constraint);
        check_lin(wc);
        ctx.worker->assert_worker_formula(wc);
    }
    for (Term* ax : dt_axioms) {
        Term* wax = ctx.worker->to_worker(ax);
        check_lin(wax);
        ctx.worker->assert_worker_formula(wax);
    }
    for (const RelApp& b : c.body) {
        for (Term* a : b.args) {
            check_lin(ctx.worker->to_worker(a));
        }
    }

    // Pre-translate head template expressions and head Bool arguments into worker Theory.
    const RelSym& hrs = prob.rels[ctx.head_rel];
    ctx.head_template_terms.reserve(head_layout.templates.size());
    for (const LinearTemplate& tmpl : head_layout.templates) {
        Term* expr = RelDomainLayout::build_template_expr(th, hrs, tmpl, c.head->args);
        Term* wexpr = ctx.worker->to_worker(expr);
        check_lin(wexpr);
        ctx.head_template_terms.push_back(wexpr);
    }
    if (head_layout.use_bool_partition) {
        const size_t nbits = head_layout.partition_bit_count();
        ctx.head_bool_terms.reserve(nbits);
        for (size_t k = 0; k < nbits; ++k) {
            Term* bt = head_layout.build_partition_bit_term(th, hrs, k, c.head->args);
            Term* wbt = ctx.worker->to_worker(bt);
            check_lin(wbt);
            ctx.head_bool_terms.push_back(wbt);
        }
    } else {
        ctx.head_bool_terms.reserve(head_layout.bool_params.size());
        for (uint32_t bp : head_layout.bool_params) {
            Term* wbt = ctx.worker->to_worker(c.head->args[bp]);
            check_lin(wbt);
            ctx.head_bool_terms.push_back(wbt);
        }
    }

    ctx.is_pure_linear_arith = pure_lin;
    return ctx;
}

AlphaClauseResult compute_clause_post(const ChcProblem& prob,
                                      ClauseAlphaContext& ctx,
                                      const std::vector<RelDomainLayout>& layouts,
                                      const std::vector<PartitionedRelState>& cur_states,
                                      const PartitionedRelState* existing_head_hint,
                                      const TimeoutHandler* timeout) {
    AlphaClauseResult out;
    const HornClause& c = prob.clauses[ctx.clause_id];
    const RelDomainLayout& head_layout = layouts[ctx.head_rel];
    out.post = PartitionedRelState::bottom(head_layout);

    if (timeout && timeout->is_termination_requested()) {
        out.ok = false;
        return out;
    }

    // Fast path 1: any bottom body relation makes clause trivially unreachable.
    for (const RelApp& b : c.body) {
        if (cur_states[b.rel_id].is_bottom()) {
            out.infeasible = true;
            return out;
        }
    }

    // Fast path 2: existing head state is already TOP during ascending iteration.
    if (existing_head_hint && existing_head_hint->is_top(head_layout)) {
        out.post = *existing_head_hint;
        return out;
    }

    Theory& th = *prob.th;
    Theory& wth = ctx.worker->worker_theory();

    ScopedWorkerPop body_scope(*ctx.worker);
    for (const RelApp& b : c.body) {
        Term* b_conc = cur_states[b.rel_id].concretize(
            th, prob.rels[b.rel_id], layouts[b.rel_id], b.args);
        if (b_conc == th.false_term()) {
            out.infeasible = true;
            return out;
        }
        if (b_conc != th.true_term()) {
            ctx.worker->assert_formula(b_conc);
        }
    }

    if (head_layout.use_bool_partition) {
        const uint32_t nmasks = 1u << head_layout.partition_bit_count();
        std::vector<bool> mask_done(nmasks, false);

        ScopedWorkerPop block_scope(*ctx.worker);
        // Upfront skip masks that are already TOP in existing_head_hint.
        if (existing_head_hint) {
            for (const auto& [m, ns] : existing_head_hint->partitions()) {
                if (m < nmasks && ns.is_top(head_layout)) {
                    mask_done[m] = true;
                    out.post.partitions().emplace(m, ns);
                    ctx.worker->assert_worker_formula(
                        wth.mk_not(mk_worker_mask_eq(wth, ctx.head_bool_terms, m)));
                }
            }
        }

        bool any_reachable = !out.post.partitions().empty();
        for (uint32_t iter = 0; iter < nmasks; ++iter) {
            if (timeout && timeout->is_termination_requested()) {
                out.ok = false;
                return out;
            }
            LBool mr = ctx.worker->check_sat();
            if (mr == LBool::UNSAT) {
                break;
            }
            if (mr == LBool::UNKNOWN) {
                if (timeout && timeout->is_termination_requested()) {
                    out.ok = false;
                    return out;
                }
                // Sound over-approximation: every remaining unblocked mask gets TOP.
                for (uint32_t m = 0; m < nmasks; ++m) {
                    if (!mask_done[m]) {
                        out.post.partitions()[static_cast<uint8_t>(m)] = NumericState::top(head_layout);
                        any_reachable = true;
                    }
                }
                break;
            }

            uint8_t mask = 0;
            if (!read_worker_bool_mask(*ctx.worker, ctx.head_bool_terms, mask) ||
                mask >= nmasks || mask_done[mask]) {
                // Unexpected non-concrete Bool eval: soundly mark all remaining masks TOP.
                for (uint32_t m = 0; m < nmasks; ++m) {
                    if (!mask_done[m]) {
                        out.post.partitions()[static_cast<uint8_t>(m)] = NumericState::top(head_layout);
                        any_reachable = true;
                    }
                }
                break;
            }
            mask_done[mask] = true;
            any_reachable = true;

            const NumericState* part_hint = nullptr;
            if (existing_head_hint) {
                auto pit = existing_head_hint->partitions().find(mask);
                if (pit != existing_head_hint->partitions().end() && !pit->second.is_bottom()) {
                    part_hint = &pit->second;
                }
            }

            Term* meq = mk_worker_mask_eq(wth, ctx.head_bool_terms, mask);
            {
                ScopedWorkerPop part_scope(*ctx.worker);
                ctx.worker->assert_worker_formula(meq);
                bool ok = true, infeas = false;
                NumericState ns = abstract_numeric_in_scope(
                    ctx, head_layout, part_hint, timeout, ok, infeas, out.symba_calls);
                if (!ok) {
                    out.ok = false;
                    return out;
                }
                if (!infeas && !ns.is_bottom()) {
                    out.post.partitions()[mask] = std::move(ns);
                }
            }
            // Block this mask for subsequent AllSAT iterations.
            ctx.worker->assert_worker_formula(wth.mk_not(meq));
        }

        if (!any_reachable) out.infeasible = true;
        return out;
    }

    // Unpartitioned mode: abstract numeric templates + 3-valued Bool tracking.
    const NumericState* num_hint =
        (existing_head_hint && !existing_head_hint->is_bottom())
            ? &existing_head_hint->single_num()
            : nullptr;
    bool ok = true, infeas = false;
    NumericState ns = abstract_numeric_in_scope(
        ctx, head_layout, num_hint, timeout, ok, infeas, out.symba_calls);
    if (!ok) {
        out.ok = false;
        return out;
    }
    if (infeas || ns.is_bottom()) {
        out.infeasible = true;
        return out;
    }
    out.post.single_num() = std::move(ns);

    // 3-valued Bool parameter tracking (skipping any Bool param already Top in hint!).
    const size_t n_bools = head_layout.bool_params.size();
    out.post.bool_vals().assign(n_bools, BoolVal3::Bottom);
    for (size_t k = 0; k < n_bools; ++k) {
        if (timeout && timeout->is_termination_requested()) {
            out.ok = false;
            return out;
        }
        BoolVal3 prev = (existing_head_hint && k < existing_head_hint->bool_vals().size())
                            ? existing_head_hint->bool_vals()[k]
                            : BoolVal3::Bottom;
        if (prev == BoolVal3::Top) {
            out.post.bool_vals()[k] = BoolVal3::Top;
            continue;
        }
        Term* bt = ctx.head_bool_terms[k];
        Term* nbt = wth.mk_not(bt);
        BoolVal3 cur = prev;
        if (cur != BoolVal3::True) {
            Term* assumps[1] = {bt};
            LBool r = ctx.worker->check_sat_assuming_worker(assumps);
            if (r == LBool::SAT) cur = bool3_join(cur, BoolVal3::True);
            else if (r == LBool::UNKNOWN) {
                if (timeout && timeout->is_termination_requested()) {
                    out.ok = false;
                    return out;
                }
                cur = BoolVal3::Top;
            }
        }
        if (cur != BoolVal3::Top && cur != BoolVal3::False) {
            Term* assumps[1] = {nbt};
            LBool r = ctx.worker->check_sat_assuming_worker(assumps);
            if (r == LBool::SAT) cur = bool3_join(cur, BoolVal3::False);
            else if (r == LBool::UNKNOWN) {
                if (timeout && timeout->is_termination_requested()) {
                    out.ok = false;
                    return out;
                }
                cur = BoolVal3::Top;
            }
        }
        if (cur == BoolVal3::Bottom) {
            // Clause was actually infeasible (e.g. when num_hint skipped initial check_sat).
            out.infeasible = true;
            out.post = PartitionedRelState::bottom(head_layout);
            return out;
        }
        out.post.bool_vals()[k] = cur;
    }

    return out;
}

} // namespace helix::chc
