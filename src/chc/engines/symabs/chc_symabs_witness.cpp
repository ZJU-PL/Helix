#include "chc/engines/symabs/chc_symabs_witness.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

constexpr size_t kMaxSamplesPerRel = 40u;
constexpr size_t kBaseFactSeedCap = 3u;
constexpr uint32_t kMaxNegReseeds = 4u;
constexpr uint32_t kMaxDeltaDrainPerClause = 4u;

struct ScopedPop {
    ChcWorkerSolver& w;
    explicit ScopedPop(ChcWorkerSolver& worker) : w(worker) { w.push(1); }
    ~ScopedPop() { w.pop(1); }
    ScopedPop(const ScopedPop&) = delete;
    ScopedPop& operator=(const ScopedPop&) = delete;
};

} // namespace

SymAbsWitnessProber::SymAbsWitnessProber(const ChcProblem& orig_prob, std::string sat_solver)
    : prob_(orig_prob),
      sat_solver_(std::move(sat_solver)),
      data_(static_cast<uint32_t>(orig_prob.rels.size())),
      facts_by_rel_(orig_prob.rels.size()),
      simple_facts_(orig_prob.rels.size()),
      has_imp_head_(orig_prob.rels.size(), false),
      workers_(orig_prob.clauses.size()),
      expanded_pos_idx_(orig_prob.rels.size(), 0u),
      expanded_neg_idx_(orig_prob.rels.size(), 0u) {
    Theory& th = *prob_.th;
    for (uint32_t ci = 0; ci < prob_.clauses.size(); ++ci) {
        const HornClause& c = prob_.clauses[ci];
        if (c.is_query()) {
            query_clauses_.push_back(ci);
        } else if (c.body.empty()) {
            fact_clauses_.push_back(ci);
            if (c.head.has_value() && c.head->rel_id < prob_.rels.size()) {
                facts_by_rel_[c.head->rel_id].push_back(ci);
                // Identify existential-free fact clauses whose head args are either distinct
                // variables or closed ground terms (such as preprocessed boolean flags) and cover
                // all free variables of the constraint.
                std::vector<TermVariable*> hvars(c.head->args.size(), nullptr);
                std::vector<Term*> hconsts(c.head->args.size(), nullptr);
                std::unordered_set<TermVariable*> hset;
                bool ok_head = true;
                for (size_t i = 0; i < c.head->args.size(); ++i) {
                    Term* a = c.head->args[i];
                    if (!a) {
                        ok_head = false;
                        break;
                    }
                    if (a->is_variable()) {
                        auto* tv = static_cast<TermVariable*>(a);
                        if (!hset.insert(tv).second) {
                            ok_head = false;
                            break;
                        }
                        hvars[i] = tv;
                    } else {
                        compute_free_vars(a);
                        if (is_closed(a)) {
                            hconsts[i] = a;
                        } else {
                            ok_head = false;
                            break;
                        }
                    }
                }
                if (ok_head) {
                    Term* constr = c.constraint ? c.constraint : th.true_term();
                    compute_free_vars(constr);
                    bool closed_over_head = true;
                    for (TermVariable* fv : constr->free_vars()) {
                        if (hset.find(fv) == hset.end()) {
                            closed_over_head = false;
                            break;
                        }
                    }
                    if (closed_over_head) {
                        simple_facts_[c.head->rel_id].push_back(
                            SimpleFact{ci, std::move(hvars), std::move(hconsts), constr});
                    }
                }
            }
        } else {
            imp_clauses_.push_back(ci);
            if (c.head.has_value() && c.head->rel_id < prob_.rels.size()) {
                has_imp_head_[c.head->rel_id] = true;
            }
        }
    }
}

SymAbsWitnessProber::ClauseWorker& SymAbsWitnessProber::get_clause_worker(
    uint32_t ci, const TimeoutHandler* timeout) {
    if (!workers_[ci].has_value()) {
        ClauseWorker cw;
        const HornClause& c = prob_.clauses[ci];
        Theory& th = *prob_.th;

        cw.worker = std::make_unique<ChcWorkerSolver>(
            th, WorkerMode::Standard, 0, timeout, sat_solver_);
        for (TermVariable* v : c.vars) {
            cw.worker->skolemize_var(v);
        }
        if (c.constraint && c.constraint != th.true_term()) {
            cw.worker->assert_formula(c.constraint);
        }
        if (prob_.has_datatypes() && c.constraint && c.constraint != th.true_term()) {
            std::vector<Term*> base{c.constraint};
            std::vector<Term*> dt_ax;
            ChcVerifier::collect_dt_size_axioms(th, base, dt_ax);
            for (Term* ax : dt_ax) cw.worker->assert_formula(ax);
        }

        cw.body_wargs.resize(c.body.size());
        for (size_t i = 0; i < c.body.size(); ++i) {
            cw.body_wargs[i].reserve(c.body[i].args.size());
            for (Term* a : c.body[i].args) {
                cw.body_wargs[i].push_back(cw.worker->to_worker(a));
            }
        }
        if (c.head.has_value()) {
            cw.head_wargs.reserve(c.head->args.size());
            for (Term* a : c.head->args) {
                cw.head_wargs.push_back(cw.worker->to_worker(a));
            }
        }
        workers_[ci] = std::move(cw);
    }
    return *workers_[ci];
}

ice_detail::SampleId SymAbsWitnessProber::eval_app_sample(ClauseWorker& cw,
                                                          const RelApp& app,
                                                          const std::vector<Term*>& wargs) {
    if (app.rel_id >= prob_.rels.size()) return ice_detail::INVALID_SAMPLE;
    const RelSym& rs = prob_.rels[app.rel_id];
    Theory& th = *prob_.th;
    std::vector<Term*> vals;
    vals.reserve(wargs.size());
    for (size_t i = 0; i < wargs.size() && i < rs.arg_sorts.size(); ++i) {
        Term* raw = cw.worker->eval_worker(wargs[i]);
        Term* canon = ice_detail::canonicalize_ground_val(th, raw, rs.arg_sorts[i]);
        if (!canon) return ice_detail::INVALID_SAMPLE;
        vals.push_back(canon);
    }
    return data_.intern_sample(app.rel_id, std::move(vals));
}

Term* SymAbsWitnessProber::instantiate_simple_fact(const SimpleFact& sf, const RelApp& app) const {
    Theory& th = *prob_.th;
    std::unordered_map<TermVariable*, Term*> subst;
    std::vector<Term*> parts;
    subst.reserve(sf.head_vars.size());
    for (size_t i = 0; i < sf.head_vars.size() && i < app.args.size(); ++i) {
        if (sf.head_vars[i]) {
            subst.emplace(sf.head_vars[i], app.args[i]);
        } else if (sf.head_consts[i]) {
            parts.push_back(th.mk_eq(app.args[i], sf.head_consts[i]));
        }
    }
    if (sf.constraint && sf.constraint != th.true_term()) {
        Term* cinst = subst.empty() ? sf.constraint : substitute_term(th, sf.constraint, subst);
        if (cinst != th.true_term()) parts.push_back(cinst);
    }
    return parts.empty() ? th.true_term() : mk_conj(th, parts);
}

Term* SymAbsWitnessProber::mk_simple_facts_disj_in_parent(const RelApp& app) const {
    const auto& sfs = simple_facts_[app.rel_id];
    if (sfs.empty()) return nullptr;
    Theory& th = *prob_.th;
    std::vector<Term*> disj;
    disj.reserve(sfs.size());
    for (const SimpleFact& sf : sfs) {
        Term* inst = instantiate_simple_fact(sf, app);
        if (inst == th.true_term()) return th.true_term();
        disj.push_back(inst);
    }
    return mk_disj(th, disj);
}

Term* SymAbsWitnessProber::mk_body_pos_or_fact_in_parent(const RelApp& app,
                                                         bool allow_mixed_facts,
                                                         size_t start_idx) const {
    Theory& th = *prob_.th;
    const bool use_facts = is_pure_simple_fact(app.rel_id) ||
                           (allow_mixed_facts && !simple_facts_[app.rel_id].empty());
    Term* fact_t = use_facts ? mk_simple_facts_disj_in_parent(app) : nullptr;
    if (fact_t == th.true_term()) return th.true_term();
    const auto& pos = data_.pos_of(app.rel_id);
    Term* pos_t = (start_idx < pos.size()) ? mk_samples_disj_in_parent(app, pos, start_idx) : nullptr;
    if (fact_t && pos_t) {
        Term* pair[2] = {fact_t, pos_t};
        return mk_disj(th, pair);
    }
    if (fact_t) return fact_t;
    if (pos_t) return pos_t;
    return th.false_term();
}

Term* SymAbsWitnessProber::mk_diverse_head_in_parent(
    const RelApp& head,
    const std::vector<ice_detail::SampleId>& existing) const {
    if (existing.empty() || head.args.empty()) return nullptr;
    Theory& th = *prob_.th;
    std::vector<Term*> neqs;
    for (size_t k = 0; k < head.args.size(); ++k) {
        if (head.args[k]->sort() == th.bool_sort()) continue;
        std::unordered_set<Term*> seen_vals;
        for (ice_detail::SampleId sid : existing) {
            const auto& smp = data_.sample(sid);
            if (k < smp.vals.size() && seen_vals.insert(smp.vals[k]).second) {
                neqs.push_back(th.mk_not(th.mk_eq(head.args[k], smp.vals[k])));
            }
        }
    }
    if (neqs.empty()) return nullptr;
    return mk_conj(th, neqs);
}

Term* SymAbsWitnessProber::mk_sample_eq_in_parent(const RelApp& app,
                                                  ice_detail::SampleId sid) const {
    Theory& th = *prob_.th;
    const auto& smp = data_.sample(sid);
    if (app.args.empty()) return th.true_term();
    std::vector<Term*> eqs;
    eqs.reserve(app.args.size());
    for (size_t i = 0; i < app.args.size() && i < smp.vals.size(); ++i) {
        eqs.push_back(th.mk_eq(app.args[i], smp.vals[i]));
    }
    return mk_conj(th, eqs);
}

Term* SymAbsWitnessProber::mk_samples_disj_in_parent(
    const RelApp& app,
    const std::vector<ice_detail::SampleId>& sids,
    size_t start_idx) const {
    Theory& th = *prob_.th;
    if (start_idx >= sids.size()) return th.false_term();
    std::vector<Term*> disj;
    disj.reserve(sids.size() - start_idx);
    for (size_t i = start_idx; i < sids.size(); ++i) {
        disj.push_back(mk_sample_eq_in_parent(app, sids[i]));
    }
    return mk_disj(th, disj);
}

bool SymAbsWitnessProber::try_build_verified_cex(bool verify_cex,
                                                 const TimeoutHandler* timeout,
                                                 ChcCounterexample& out_cex) const {
    if (!data_.is_unsat()) return false;
    ChcCounterexample cex;
    if (!data_.build_counterexample(prob_, cex)) return false;
    if (verify_cex) {
        std::string verr;
        if (!ChcVerifier::verify_counterexample(prob_, cex, verr, timeout, sat_solver_)) {
            return false;
        }
    }
    out_cex = std::move(cex);
    return true;
}

bool SymAbsWitnessProber::probe(const ChcSolution& orig_sol,
                                uint32_t max_steps,
                                uint32_t max_probes,
                                bool verify_cex,
                                const TimeoutHandler* timeout,
                                ChcCounterexample& out_cex) {
    // Skip array/quantified problems where ground sample canonicalization isn't applicable.
    if (prob_.has_arrays() || prob_.has_quantifiers_in_constraints()) return false;
    if (data_.is_unsat()) {
        return try_build_verified_cex(verify_cex, timeout, out_cex);
    }

    auto aborted = [&]() -> bool {
        return timeout && timeout->is_termination_requested();
    };

    Theory& th = *prob_.th;
    uint32_t probes = 0;

    // HoIce Assistant check: test an unclassified sample against all fact clauses of its relation
    // (handles existential variables and non-variable head terms cleanly).
    auto check_assistant_fact = [&](ice_detail::SampleId sid) {
        if (aborted() || probes >= max_probes || data_.is_unsat()) return;
        if (data_.classification(sid) != ice_detail::SampleClass::Unclassified) return;
        if (!assistant_tested_.insert(sid).second) return;
        const uint32_t rid = data_.sample(sid).rel_id;
        for (uint32_t fci : facts_by_rel_[rid]) {
            if (aborted() || probes >= max_probes || data_.is_unsat()) break;
            const HornClause& fc = prob_.clauses[fci];
            if (!fc.head.has_value()) continue;
            ClauseWorker& fcw = get_clause_worker(fci, timeout);
            ScopedPop sp(*fcw.worker);
            fcw.worker->assert_formula(mk_sample_eq_in_parent(*fc.head, sid));
            ++probes;
            if (fcw.worker->check_sat() == LBool::SAT) {
                data_.add_ground_rule(fci, {}, sid);
                data_.propagate();
                break;
            }
        }
    };

    auto record_model_rule = [&](uint32_t ci, ClauseWorker& cw, bool allow_fact_body,
                                 bool run_assistant = false) -> bool {
        const HornClause& c = prob_.clauses[ci];
        std::vector<ice_detail::SampleId> bsids;
        bsids.reserve(c.body.size());
        for (size_t i = 0; i < c.body.size(); ++i) {
            ice_detail::SampleId sid = eval_app_sample(cw, c.body[i], cw.body_wargs[i]);
            if (sid == ice_detail::INVALID_SAMPLE) return false;
            bsids.push_back(sid);
            // If this body atom was satisfied via a relaxed simple fact clause, record its ground
            // fact derivation first so `IceData` builds a complete, verifiable proof tree.
            const uint32_t br = c.body[i].rel_id;
            if ((allow_fact_body || is_pure_simple_fact(br)) &&
                data_.classification(sid) != ice_detail::SampleClass::Positive &&
                !simple_facts_[br].empty()) {
                for (const SimpleFact& sf : simple_facts_[br]) {
                    Term* inst = instantiate_simple_fact(sf, c.body[i]);
                    if (inst == th.true_term() || cw.worker->eval(inst) == th.true_term()) {
                        data_.add_ground_rule(sf.clause_idx, {}, sid);
                        break;
                    }
                }
            }
        }
        ice_detail::SampleId hsid = ice_detail::INVALID_SAMPLE;
        if (c.head.has_value()) {
            hsid = eval_app_sample(cw, *c.head, cw.head_wargs);
            if (hsid == ice_detail::INVALID_SAMPLE) return false;
        }
        data_.add_ground_rule(ci, bsids, hsid);
        data_.propagate();
        if (run_assistant && !data_.is_unsat()) {
            for (ice_detail::SampleId bsid : bsids) {
                if (data_.classification(bsid) == ice_detail::SampleClass::Unclassified) {
                    check_assistant_fact(bsid);
                    if (data_.is_unsat()) break;
                }
            }
        }
        return true;
    };

    auto seed_query_neg = [&]() -> bool {
        bool added_any = false;
        for (uint32_t ci : query_clauses_) {
            if (aborted() || probes >= max_probes) break;
            const HornClause& c = prob_.clauses[ci];
            ClauseWorker& cw = get_clause_worker(ci, timeout);

            // Direct 0-body or all-(Pos/Fact) collision check!
            bool all_have_pos = true;
            for (const RelApp& b : c.body) {
                if (!is_pure_simple_fact(b.rel_id) && simple_facts_[b.rel_id].empty() &&
                    data_.pos_of(b.rel_id).empty()) {
                    all_have_pos = false;
                    break;
                }
            }
            if (all_have_pos) {
                ScopedPop sp(*cw.worker);
                for (const RelApp& b : c.body) {
                    Term* bt = mk_body_pos_or_fact_in_parent(b, /*allow_mixed_facts=*/true);
                    if (bt != th.true_term()) cw.worker->assert_formula(bt);
                }
                ++probes;
                if (cw.worker->check_sat() == LBool::SAT) {
                    record_model_rule(ci, cw, /*allow_fact_body=*/true);
                    if (data_.is_unsat()) return true;
                }
            }

            if (aborted() || probes >= max_probes || c.body.empty()) continue;

            // Seed a fresh Neg sample guided by the proven over-approximation `orig_sol`.
            if (c.body.size() == 1 && data_.neg_of(c.body[0].rel_id).size() >= kMaxSamplesPerRel) {
                continue;
            }
            bool inv_false = false;
            std::vector<Term*> inv_parts;
            inv_parts.reserve(c.body.size());
            for (const RelApp& b : c.body) {
                Term* bt = orig_sol.substitute_app(th, prob_, b);
                if (bt == th.false_term()) {
                    inv_false = true;
                    break;
                }
                if (bt != th.true_term()) inv_parts.push_back(bt);
            }
            if (inv_false) continue;

            const size_t before_neg = data_.total_neg();
            ScopedPop sp(*cw.worker);
            for (Term* p : inv_parts) cw.worker->assert_formula(p);
            if (c.body.size() == 1 && !data_.neg_of(c.body[0].rel_id).empty()) {
                cw.worker->assert_formula(
                    th.mk_not(mk_samples_disj_in_parent(c.body[0], data_.neg_of(c.body[0].rel_id))));
            }
            ++probes;
            if (cw.worker->check_sat() == LBool::SAT) {
                record_model_rule(ci, cw, /*allow_fact_body=*/false, /*run_assistant=*/true);
                if (data_.is_unsat()) return true;
                if (data_.total_neg() > before_neg) added_any = true;
            }
        }
        return added_any;
    };

    // Re-seed a fresh Neg sample from any implication clause whose head already has a Neg sample
    // (critical when the query clause is a nullary error predicate whose sole `()` tuple was
    // already expanded, e.g. `f91(B, C) ∧ bad(B, C) => main@entry.split`).
    auto reseed_neg_from_neg_heads = [&]() -> bool {
        bool added_any = false;
        for (uint32_t ci : imp_clauses_) {
            if (aborted() || probes >= max_probes || data_.is_unsat()) break;
            const HornClause& c = prob_.clauses[ci];
            const uint32_t hr = c.head->rel_id;
            if (data_.neg_of(hr).empty()) continue;

            std::vector<size_t> missing_pos;
            for (size_t i = 0; i < c.body.size(); ++i) {
                const uint32_t br = c.body[i].rel_id;
                if (data_.pos_of(br).empty() && simple_facts_[br].empty()) {
                    missing_pos.push_back(i);
                }
            }
            if (missing_pos.size() > 1u) continue;
            const size_t skip_i = missing_pos.empty() ? 0u : missing_pos[0];
            const uint32_t br = c.body[skip_i].rel_id;
            if (data_.neg_of(br).size() >= kMaxSamplesPerRel) continue;

            Term* binv = orig_sol.substitute_app(th, prob_, c.body[skip_i]);
            if (binv == th.false_term()) continue;

            const size_t before_neg = data_.total_neg();
            ClauseWorker& cw = get_clause_worker(ci, timeout);
            ScopedPop sp(*cw.worker);
            cw.worker->assert_formula(mk_samples_disj_in_parent(*c.head, data_.neg_of(hr)));
            for (size_t j = 0; j < c.body.size(); ++j) {
                if (j == skip_i) continue;
                Term* bt = mk_body_pos_or_fact_in_parent(c.body[j], /*allow_mixed_facts=*/true);
                if (bt != th.true_term()) cw.worker->assert_formula(bt);
            }
            if (binv != th.true_term()) cw.worker->assert_formula(binv);
            if (!data_.neg_of(br).empty()) {
                cw.worker->assert_formula(
                    th.mk_not(mk_samples_disj_in_parent(c.body[skip_i], data_.neg_of(br))));
            }
            ++probes;
            if (cw.worker->check_sat() == LBool::SAT) {
                record_model_rule(ci, cw, /*allow_fact_body=*/true, /*run_assistant=*/true);
                if (data_.is_unsat()) return true;
                if (data_.total_neg() > before_neg) {
                    added_any = true;
                    break; // One fresh re-seed per stall round keeps probing focused.
                }
            }
        }
        return added_any;
    };

    // 0. Seed concrete Pos samples from fact clauses (once per session; skip pure-simple-fact
    //    relations because they are directly relaxed in-place on demand).
    if (!facts_seeded_) {
        facts_seeded_ = true;
        for (uint32_t ci : fact_clauses_) {
            if (aborted() || probes >= max_probes) break;
            const HornClause& c = prob_.clauses[ci];
            const uint32_t hr = c.head->rel_id;
            if (is_pure_simple_fact(hr)) continue;
            if (data_.pos_of(hr).size() >= kMaxSamplesPerRel) continue;
            ClauseWorker& cw = get_clause_worker(ci, timeout);
            ScopedPop sp(*cw.worker);
            if (!data_.pos_of(hr).empty()) {
                cw.worker->assert_formula(
                    th.mk_not(mk_samples_disj_in_parent(*c.head, data_.pos_of(hr))));
            }
            ++probes;
            if (cw.worker->check_sat() == LBool::SAT) {
                record_model_rule(ci, cw, /*allow_fact_body=*/false);
                if (data_.is_unsat()) {
                    return try_build_verified_cex(verify_cex, timeout, out_cex);
                }
            }
        }
    }

    // 1. Seed concrete Neg samples from violated query clauses under `orig_sol`.
    seed_query_neg();
    if (data_.is_unsat()) {
        return try_build_verified_cex(verify_cex, timeout, out_cex);
    }

    // 2. Bounded meet-in-the-middle bidirectional propagation:
    //    - Semi-naive forward Pos push (with Fact-Body Relaxation + coordinate-diverse base seeding)
    //    - Backward Neg pull (HoIce Bias-Right pruned by `orig_sol` + Assistant + Fact-Body Relaxation)
    const size_t R = prob_.rels.size();
    uint32_t neg_reseeds = 0;
    for (uint32_t step = 0; step < max_steps && probes < max_probes && !aborted(); ++step) {
        std::vector<size_t> cur_pos_sz(R, 0u);
        std::vector<size_t> cur_neg_sz(R, 0u);
        bool any_new_pos = false;
        bool any_new_neg = false;
        for (size_t r = 0; r < R; ++r) {
            cur_pos_sz[r] = data_.pos_of(static_cast<uint32_t>(r)).size();
            cur_neg_sz[r] = data_.neg_of(static_cast<uint32_t>(r)).size();
            if (cur_pos_sz[r] > expanded_pos_idx_[r]) any_new_pos = true;
            if (cur_neg_sz[r] > expanded_neg_idx_[r]) any_new_neg = true;
        }
        bool need_base_fact_seed = false;
        if (step < kBaseFactSeedCap) {
            for (uint32_t ci : imp_clauses_) {
                const HornClause& c = prob_.clauses[ci];
                const uint32_t hr = c.head->rel_id;
                if (data_.pos_of(hr).size() >= kBaseFactSeedCap) continue;
                bool has_fact_body = false;
                bool all_ready = true;
                for (const RelApp& b : c.body) {
                    if (!simple_facts_[b.rel_id].empty()) has_fact_body = true;
                    if (simple_facts_[b.rel_id].empty() && cur_pos_sz[b.rel_id] == 0) {
                        all_ready = false;
                        break;
                    }
                }
                if (has_fact_body && all_ready) {
                    need_base_fact_seed = true;
                    break;
                }
            }
        }
        if (!any_new_pos && !any_new_neg && !need_base_fact_seed) {
            if (neg_reseeds < kMaxNegReseeds) {
                const bool seeded = seed_query_neg() || reseed_neg_from_neg_heads();
                if (data_.is_unsat()) {
                    return try_build_verified_cex(verify_cex, timeout, out_cex);
                }
                if (seeded) {
                    ++neg_reseeds;
                    continue;
                }
            }
            break;
        }

        // 2a. Direct Neg -> Fact collision check (Assistant).
        if (any_new_neg) {
            for (uint32_t ci : fact_clauses_) {
                if (aborted() || probes >= max_probes) break;
                const HornClause& c = prob_.clauses[ci];
                const uint32_t hr = c.head->rel_id;
                if (cur_neg_sz[hr] <= expanded_neg_idx_[hr]) continue;
                ClauseWorker& cw = get_clause_worker(ci, timeout);
                ScopedPop sp(*cw.worker);
                cw.worker->assert_formula(
                    mk_samples_disj_in_parent(*c.head, data_.neg_of(hr), expanded_neg_idx_[hr]));
                ++probes;
                if (cw.worker->check_sat() == LBool::SAT) {
                    record_model_rule(ci, cw, /*allow_fact_body=*/false);
                    if (data_.is_unsat()) {
                        return try_build_verified_cex(verify_cex, timeout, out_cex);
                    }
                }
            }
        }

        // 2b. Semi-naive forward Pos push (and direct Pos -> Neg bridge check!).
        if (any_new_pos || need_base_fact_seed) {
            for (uint32_t ci : imp_clauses_) {
                if (aborted() || probes >= max_probes) break;
                const HornClause& c = prob_.clauses[ci];
                const uint32_t hr = c.head->rel_id;

                bool all_pure_pos = true;
                bool has_fresh_nonfact = false;
                bool all_body_pure_facts = !c.body.empty();
                for (const RelApp& b : c.body) {
                    if (is_pure_simple_fact(b.rel_id)) continue;
                    all_body_pure_facts = false;
                    if (cur_pos_sz[b.rel_id] == 0) {
                        all_pure_pos = false;
                        break;
                    }
                    if (cur_pos_sz[b.rel_id] > expanded_pos_idx_[b.rel_id]) {
                        has_fresh_nonfact = true;
                    }
                }

                bool can_base_fact_seed = false;
                if (step < kBaseFactSeedCap && data_.pos_of(hr).size() < kBaseFactSeedCap) {
                    bool has_any_sf = false;
                    bool all_ready = true;
                    for (const RelApp& b : c.body) {
                        if (!simple_facts_[b.rel_id].empty()) has_any_sf = true;
                        if (simple_facts_[b.rel_id].empty() && cur_pos_sz[b.rel_id] == 0) {
                            all_ready = false;
                            break;
                        }
                    }
                    can_base_fact_seed = has_any_sf && all_ready;
                }

                const bool run_pure =
                    all_pure_pos && (has_fresh_nonfact || (step == 0 && all_body_pure_facts));
                if (!run_pure && !can_base_fact_seed) continue;

                ClauseWorker& cw = get_clause_worker(ci, timeout);

                // First try direct 1-step bridge to known Neg of `hr`!
                if (!data_.neg_of(hr).empty()) {
                    ScopedPop sp(*cw.worker);
                    for (const RelApp& b : c.body) {
                        Term* bt = mk_body_pos_or_fact_in_parent(b, /*allow_mixed_facts=*/can_base_fact_seed);
                        if (bt != th.true_term()) cw.worker->assert_formula(bt);
                    }
                    cw.worker->assert_formula(
                        mk_samples_disj_in_parent(*c.head, data_.neg_of(hr)));
                    ++probes;
                    if (cw.worker->check_sat() == LBool::SAT) {
                        record_model_rule(ci, cw, /*allow_fact_body=*/can_base_fact_seed);
                        if (data_.is_unsat()) {
                            return try_build_verified_cex(verify_cex, timeout, out_cex);
                        }
                    }
                }

                if (aborted() || probes >= max_probes) break;
                if (data_.pos_of(hr).size() >= kMaxSamplesPerRel) continue;

                // Sub-pass 1: Pure semi-naive Pos push. Drain up to kMaxDeltaDrainPerClause fresh
                // head tuples per clause so multiple fresh body samples added in the previous step
                // are not dropped when `expanded_pos_idx_` advances.
                bool pushed_pure = false;
                if (run_pure) {
                    for (uint32_t rep = 0;
                         rep < kMaxDeltaDrainPerClause && !aborted() && probes < max_probes &&
                         data_.pos_of(hr).size() < kMaxSamplesPerRel;
                         ++rep) {
                        ScopedPop sp(*cw.worker);
                        std::vector<Term*> delta_disj;
                        for (const RelApp& b : c.body) {
                            Term* bt = mk_body_pos_or_fact_in_parent(b, /*allow_mixed_facts=*/false);
                            if (bt != th.true_term()) cw.worker->assert_formula(bt);
                            if (!is_pure_simple_fact(b.rel_id) &&
                                cur_pos_sz[b.rel_id] > expanded_pos_idx_[b.rel_id]) {
                                delta_disj.push_back(mk_samples_disj_in_parent(
                                    b, data_.pos_of(b.rel_id), expanded_pos_idx_[b.rel_id]));
                            }
                        }
                        if (!delta_disj.empty()) {
                            cw.worker->assert_formula(mk_disj(th, delta_disj));
                        }
                        if (!data_.pos_of(hr).empty()) {
                            cw.worker->assert_formula(
                                th.mk_not(mk_samples_disj_in_parent(*c.head, data_.pos_of(hr))));
                        }
                        ++probes;
                        if (cw.worker->check_sat() == LBool::SAT) {
                            pushed_pure = record_model_rule(ci, cw, /*allow_fact_body=*/false) || pushed_pure;
                            if (data_.is_unsat()) {
                                return try_build_verified_cex(verify_cex, timeout, out_cex);
                            }
                        } else {
                            break;
                        }
                    }
                }

                // Sub-pass 2: Fact-assisted coordinate-diverse base seeding (populates distinct
                // base cases before semi-naive recursion takes over).
                if (!pushed_pure && can_base_fact_seed && !aborted() && probes < max_probes &&
                    data_.pos_of(hr).size() < kBaseFactSeedCap) {
                    bool seeded = false;
                    Term* diverse_t = mk_diverse_head_in_parent(*c.head, data_.pos_of(hr));
                    if (diverse_t) {
                        ScopedPop sp(*cw.worker);
                        for (const RelApp& b : c.body) {
                            Term* bt = mk_body_pos_or_fact_in_parent(b, /*allow_mixed_facts=*/true);
                            if (bt != th.true_term()) cw.worker->assert_formula(bt);
                        }
                        cw.worker->assert_formula(diverse_t);
                        ++probes;
                        if (cw.worker->check_sat() == LBool::SAT) {
                            seeded = record_model_rule(ci, cw, /*allow_fact_body=*/true);
                            if (data_.is_unsat()) {
                                return try_build_verified_cex(verify_cex, timeout, out_cex);
                            }
                        }
                    }
                    if (!seeded && !aborted() && probes < max_probes) {
                        ScopedPop sp(*cw.worker);
                        for (const RelApp& b : c.body) {
                            Term* bt = mk_body_pos_or_fact_in_parent(b, /*allow_mixed_facts=*/true);
                            if (bt != th.true_term()) cw.worker->assert_formula(bt);
                        }
                        if (!data_.pos_of(hr).empty()) {
                            cw.worker->assert_formula(
                                th.mk_not(mk_samples_disj_in_parent(*c.head, data_.pos_of(hr))));
                        }
                        ++probes;
                        if (cw.worker->check_sat() == LBool::SAT) {
                            record_model_rule(ci, cw, /*allow_fact_body=*/true);
                            if (data_.is_unsat()) {
                                return try_build_verified_cex(verify_cex, timeout, out_cex);
                            }
                        }
                    }
                }
            }

            // Direct Pos -> Query collision check after forward push.
            for (uint32_t ci : query_clauses_) {
                if (aborted() || probes >= max_probes) break;
                const HornClause& c = prob_.clauses[ci];
                if (c.body.empty()) continue;
                bool all_pos = true;
                bool has_fresh = false;
                for (const RelApp& b : c.body) {
                    if (is_pure_simple_fact(b.rel_id)) continue;
                    if (data_.pos_of(b.rel_id).empty() && simple_facts_[b.rel_id].empty()) {
                        all_pos = false;
                        break;
                    }
                    if (data_.pos_of(b.rel_id).size() > expanded_pos_idx_[b.rel_id]) {
                        has_fresh = true;
                    }
                }
                if (!all_pos || !has_fresh) continue;
                ClauseWorker& cw = get_clause_worker(ci, timeout);
                ScopedPop sp(*cw.worker);
                for (const RelApp& b : c.body) {
                    Term* bt = mk_body_pos_or_fact_in_parent(b, /*allow_mixed_facts=*/true);
                    if (bt != th.true_term()) cw.worker->assert_formula(bt);
                }
                ++probes;
                if (cw.worker->check_sat() == LBool::SAT) {
                    record_model_rule(ci, cw, /*allow_fact_body=*/true);
                    if (data_.is_unsat()) {
                        return try_build_verified_cex(verify_cex, timeout, out_cex);
                    }
                }
            }
        }

        // 2c. Backward Neg pull (HoIce Bias-Right pruned by `orig_sol` + Assistant + Fact Relaxation).
        if (any_new_neg) {
            for (uint32_t ci : imp_clauses_) {
                if (aborted() || probes >= max_probes) break;
                const HornClause& c = prob_.clauses[ci];
                const uint32_t hr = c.head->rel_id;
                if (cur_neg_sz[hr] <= expanded_neg_idx_[hr]) continue;

                std::vector<size_t> missing_pos;
                for (size_t i = 0; i < c.body.size(); ++i) {
                    const uint32_t br = c.body[i].rel_id;
                    if (data_.pos_of(br).empty() && simple_facts_[br].empty()) {
                        missing_pos.push_back(i);
                    }
                }
                if (missing_pos.size() > 1u) {
                    // Non-linear clause where >= 2 body slots lack Pos: record an unbiased
                    // `orig_sol`-pruned ground implication and test its body tuples via Assistant.
                    bool inv_false = false;
                    std::vector<Term*> inv_parts;
                    inv_parts.reserve(c.body.size());
                    for (const RelApp& b : c.body) {
                        Term* bt = orig_sol.substitute_app(th, prob_, b);
                        if (bt == th.false_term()) {
                            inv_false = true;
                            break;
                        }
                        if (bt != th.true_term()) inv_parts.push_back(bt);
                    }
                    if (!inv_false) {
                        ClauseWorker& cw = get_clause_worker(ci, timeout);
                        ScopedPop sp(*cw.worker);
                        cw.worker->assert_formula(mk_samples_disj_in_parent(
                            *c.head, data_.neg_of(hr), expanded_neg_idx_[hr]));
                        for (Term* p : inv_parts) cw.worker->assert_formula(p);
                        ++probes;
                        if (cw.worker->check_sat() == LBool::SAT) {
                            record_model_rule(ci, cw, /*allow_fact_body=*/false,
                                              /*run_assistant=*/true);
                            if (data_.is_unsat()) {
                                return try_build_verified_cex(verify_cex, timeout, out_cex);
                            }
                        }
                    }
                    continue;
                }

                std::vector<size_t> target_slots;
                if (missing_pos.size() == 1u) {
                    target_slots.push_back(missing_pos[0]);
                } else {
                    const size_t lim = std::min<size_t>(c.body.size(), 2u);
                    for (size_t i = 0; i < lim; ++i) target_slots.push_back(i);
                }

                ClauseWorker& cw = get_clause_worker(ci, timeout);
                for (size_t skip_i : target_slots) {
                    if (aborted() || probes >= max_probes) break;
                    const uint32_t br = c.body[skip_i].rel_id;
                    if (data_.neg_of(br).size() >= kMaxSamplesPerRel) continue;

                    Term* binv = orig_sol.substitute_app(th, prob_, c.body[skip_i]);
                    if (binv == th.false_term()) continue;

                    ScopedPop sp(*cw.worker);
                    cw.worker->assert_formula(mk_samples_disj_in_parent(
                        *c.head, data_.neg_of(hr), expanded_neg_idx_[hr]));
                    for (size_t j = 0; j < c.body.size(); ++j) {
                        if (j == skip_i) continue;
                        Term* bt = mk_body_pos_or_fact_in_parent(
                            c.body[j], /*allow_mixed_facts=*/true);
                        if (bt != th.true_term()) cw.worker->assert_formula(bt);
                    }
                    if (binv != th.true_term()) cw.worker->assert_formula(binv);
                    if (!data_.neg_of(br).empty()) {
                        cw.worker->assert_formula(
                            th.mk_not(mk_samples_disj_in_parent(c.body[skip_i], data_.neg_of(br))));
                    }
                    ++probes;
                    if (cw.worker->check_sat() == LBool::SAT) {
                        record_model_rule(ci, cw, /*allow_fact_body=*/true, /*run_assistant=*/true);
                        if (data_.is_unsat()) {
                            return try_build_verified_cex(verify_cex, timeout, out_cex);
                        }
                    }
                }
            }
        }

        // Advance frontier watermarks to what was present at the start of this step.
        for (size_t r = 0; r < R; ++r) {
            expanded_pos_idx_[r] = cur_pos_sz[r];
            expanded_neg_idx_[r] = cur_neg_sz[r];
        }
    }

    return false;
}

} // namespace helix::chc
