#include "chc/engines/ice/chc_ice.hpp"
#include "chc/engines/ice/chc_ice_internal.hpp"
#include "chc/engines/ice/chc_ice_pcp.hpp"
#include "chc/engines/ice/chc_ice_sfa.hpp"
#include "chc/engines/ice/chc_ice_str_teacher.hpp"
#include "chc/engines/ice/chc_ice_weq_diseq.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/strings/unicode_string.hpp"

#include <algorithm>
#include <cmath>
#include <memory>
#include <random>
#include <unordered_set>

namespace helix::chc {

namespace {

using namespace ice_detail;

bool is_timed_out(const TimeoutHandler* t) noexcept {
    return t && t->is_termination_requested();
}

bool is_ice_supported_sort(const Sort* s, std::unordered_set<const SortSymbol*>& vis) {
    if (!s) return false;
    const Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort() || rs->is_string_sort()) {
        return true;
    }
    if (rs->is_datatype_sort()) {
        const SortSymbol* sym = rs->symbol();
        if (!vis.insert(sym).second) return true;
        for (const auto& c : sym->dt_constructors()) {
            for (const Sort* ss : c.selector_sorts) {
                if (!ss) continue;
                Sort* resolved = ss->map_sort(rs->args());
                if (!is_ice_supported_sort(resolved, vis)) return false;
            }
        }
        return true;
    }
    return false;
}

bool prob_mentions_dt_size(const ChcProblem& prob) {
    std::unordered_set<const Term*> vis;
    auto scan = [&](const Term* root) -> bool {
        if (!root) return false;
        std::vector<const Term*> stk{root};
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                auto* app = t->as_app();
                if (app->function()->name() == "_size" && app->num_params() == 1) return true;
                for (Term* p : app->parameters()) stk.push_back(p);
            } else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            } else if (t->is_annotated()) {
                stk.push_back(t->as_annot()->subterm());
            }
        }
        return false;
    };
    for (const HornClause& c : prob.clauses) {
        if (scan(c.constraint)) return true;
        if (c.head.has_value()) {
            for (Term* a : c.head->args) if (scan(a)) return true;
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) if (scan(a)) return true;
        }
    }
    return false;
}

// Build disjunction matching `args` against a bounded selection of concrete samples.
Term* mk_sample_disj(Theory& th,
                     std::span<Term* const> args,
                     const IceData& data,
                     const std::vector<SampleId>& sids,
                     size_t max_samples = 24u) {
    if (sids.empty()) return th.false_term();
    std::vector<Term*> disj;
    const size_t n = sids.size();
    const size_t take = std::min(n, max_samples);
    disj.reserve(take);

    auto add_idx = [&](size_t idx) {
        const IceSample& smp = data.sample(sids[idx]);
        if (smp.vals.size() != args.size()) return;
        std::vector<Term*> eqs;
        eqs.reserve(args.size());
        for (size_t k = 0; k < args.size(); ++k) {
            eqs.push_back(th.mk_eq(args[k], smp.vals[k]));
        }
        disj.push_back(mk_conj(th, eqs));
    };

    if (n <= max_samples) {
        for (size_t i = 0; i < n; ++i) add_idx(i);
    } else {
        // Mix earliest (base facts / entry points) and most recent samples
        const size_t head_n = max_samples / 2;
        const size_t tail_n = max_samples - head_n;
        for (size_t i = 0; i < head_n; ++i) add_idx(i);
        for (size_t i = n - tail_n; i < n; ++i) add_idx(i);
    }
    return mk_disj(th, disj);
}

// =========================================================================
// IceTeacher: Persistent SMT Clause Checker + CexBias + Assistant
// =========================================================================

class IceTeacher {
public:
    enum class CheckStatus : uint8_t {
        AllSatisfied = 0,
        FoundCexs = 1,
        Unsat = 2,
        Unknown = 3,
        Timeout = 4,
    };

    IceTeacher(const ChcProblem& prob, const IceConfig& cfg, const TimeoutHandler* timeout)
        : prob_(prob),
          th_(*prob.th),
          cfg_(cfg),
          timeout_(timeout),
          has_size_(prob_mentions_dt_size(prob)),
          has_strings_(prob.has_strings()),
          wmode_(has_strings_ ? WorkerMode::Strings : WorkerMode::Standard),
          facts_by_rel_(prob.rels.size()),
          strict_queries_by_rel_(prob.rels.size()) {
        if (has_strings_ && cfg_.enable_str_exact_teacher) {
            exact_teacher_ = std::make_unique<ChcStrExactTeacher>(prob, cfg_.str_exact_max_product_states);
        }
        for (uint32_t cid = 0; cid < prob.clauses.size(); ++cid) {
            const HornClause& c = prob.clauses[cid];
            if (c.is_query()) {
                if (c.body.empty()) {
                    ground_query_clauses_.push_back(cid);
                } else if (c.body.size() == 1) {
                    strict_query_clauses_.push_back(cid);
                    strict_queries_by_rel_[c.body[0].rel_id].push_back(cid);
                } else {
                    non_strict_query_clauses_.push_back(cid);
                }
            } else if (c.body.empty()) {
                fact_clauses_.push_back(cid);
                facts_by_rel_[c.head->rel_id].push_back(cid);
            } else {
                imp_clauses_.push_back(cid);
            }
        }
        reset_teacher_worker();
    }

    // Check ground query clauses (`body.empty() && is_query()`) once before learning.
    // Returns true if immediately UNSAT (and fills `out_cex`).
    bool check_ground_queries(ChcCounterexample& out_cex) {
        for (uint32_t cid : ground_query_clauses_) {
            if (is_timed_out(timeout_)) return false;
            const HornClause& c = prob_.clauses[cid];
            Term* f = c.constraint ? simplify_chc_term(th_, c.constraint) : th_.true_term();
            if (f == th_.false_term()) continue;
            ChcWorkerSolver w(th_, wmode_, 0, timeout_, cfg_.sat_solver);
            w.assert_formula(f);
            if (has_size_) {
                std::vector<Term*> ax;
                Term* one[1] = {f};
                ChcVerifier::collect_dt_size_axioms(th_, one, ax);
                for (Term* a : ax) w.assert_formula(a);
            }
            if (w.check_sat() == LBool::SAT) {
                out_cex = ChcCounterexample{};
                CexNode n;
                n.id = 0;
                n.clause_id = cid;
                out_cex.nodes.push_back(std::move(n));
                out_cex.root = 0;
                out_cex.valid = true;
                return true;
            }
        }
        return false;
    }

    CheckStatus check_candidates(const ChcSolution& sol,
                                 IceData& data,
                                 bool& out_added_data) {
        out_added_data = false;
        ++check_rounds_;
        if (check_rounds_ % 80 == 0 || prob_.has_datatypes()) {
            reset_teacher_worker();
        }
        deferred_clauses_.clear();
        cand_rel_res_.clear();
        if (exact_teacher_) {
            cand_rel_res_.assign(prob_.rels.size(), strings::kInvalidRe);
            for (const RelSym& r : prob_.rels) {
                if (const RelInvariant* inv = sol.find(r.id)) {
                    cand_rel_res_[r.id] = exact_teacher_->compile_rel_invariant(r.id, inv->body);
                } else {
                    cand_rel_res_[r.id] = strings::kReNone;
                }
            }
        }

        bool any_cex = false;
        bool any_unknown = false;
        uint32_t cexs_this_round = 0;
        constexpr uint32_t kMaxCexsPerRound = 32u;
        std::vector<SampleId> new_cstr_samples;

        auto run_group = [&](const std::vector<uint32_t>& group, bool allow_bias) -> bool {
            for (uint32_t cid : group) {
                if (is_timed_out(timeout_)) return false;
                if (data.is_unsat()) return true;
                if (cexs_this_round >= kMaxCexsPerRound) break;

                ClauseOutcome co = check_clause(cid, sol, data, allow_bias, new_cstr_samples, out_added_data);
                if (co == ClauseOutcome::FoundCex) {
                    any_cex = true;
                    ++cexs_this_round;
                } else if (co == ClauseOutcome::Unknown) {
                    any_unknown = true;
                    deferred_clauses_.push_back(cid);
                } else if (co == ClauseOutcome::Timeout) {
                    return false;
                }
                if (data.is_unsat()) return true;
            }
            return true;
        };

        // HoIce clause checking order: positive facts -> strict negative -> non-strict negative -> implications.
        // Propagate after facts and strict queries so CexBias immediately sees fresh pos/neg samples!
        std::vector<SampleId> modded_samples;
        if (!run_group(fact_clauses_, /*allow_bias=*/false)) return CheckStatus::Timeout;
        if (!data.propagate(&modded_samples)) return CheckStatus::Unsat;

        if (!run_group(strict_query_clauses_, /*allow_bias=*/false)) return CheckStatus::Timeout;
        if (!data.propagate(&modded_samples)) return CheckStatus::Unsat;

        if (!run_group(non_strict_query_clauses_, cfg_.use_cex_bias)) return CheckStatus::Timeout;
        if (data.is_unsat()) return CheckStatus::Unsat;

        if (!run_group(imp_clauses_, cfg_.use_cex_bias)) return CheckStatus::Timeout;
        if (data.is_unsat()) return CheckStatus::Unsat;

        if (!any_cex) {
            if (is_timed_out(timeout_)) return CheckStatus::Timeout;
            if (any_unknown) return CheckStatus::Unknown;
            return CheckStatus::AllSatisfied;
        }

        // Propagate remaining implications and optionally run HoIce Assistant
        if (!data.propagate(&modded_samples)) {
            return CheckStatus::Unsat;
        }

        if (cfg_.use_assistant && (!new_cstr_samples.empty() || !modded_samples.empty())) {
            new_cstr_samples.insert(new_cstr_samples.end(), modded_samples.begin(), modded_samples.end());
            if (!run_assistant(data, new_cstr_samples, out_added_data)) {
                return CheckStatus::Unsat;
            }
        }

        return data.is_unsat() ? CheckStatus::Unsat : CheckStatus::FoundCexs;
    }

private:
    enum class ClauseOutcome : uint8_t {
        Satisfied = 0,
        FoundCex = 1,
        Unknown = 2,
        Timeout = 3,
    };

    void reset_teacher_worker() {
        teacher_worker_ = std::make_unique<ChcWorkerSolver>(
            th_, wmode_, 0, timeout_, cfg_.sat_solver);
        teacher_worker_->solver().set_option(":global-declarations", true);
        for (const HornClause& c : prob_.clauses) {
            for (TermVariable* v : c.vars) {
                teacher_worker_->skolemize_var(v);
            }
        }
    }

    void ensure_assistant_worker() {
        if (assistant_worker_) return;
        assistant_worker_ = std::make_unique<ChcWorkerSolver>(
            th_, wmode_, 0, timeout_, cfg_.sat_solver);
        assistant_worker_->solver().set_option(":global-declarations", true);
        for (const HornClause& c : prob_.clauses) {
            for (TermVariable* v : c.vars) {
                assistant_worker_->skolemize_var(v);
            }
        }
    }

    struct ExtractedCex {
        std::vector<SampleId> body_samples;
        SampleId head_sample = INVALID_SAMPLE;
        bool ok = false;
    };

    ExtractedCex extract_model_cex(ChcWorkerSolver& worker,
                                   const HornClause& c,
                                   IceData& data) {
        ExtractedCex out;
        out.body_samples.reserve(c.body.size());
        for (const RelApp& b : c.body) {
            const RelSym& rel = prob_.rels[b.rel_id];
            std::vector<Term*> vals;
            vals.reserve(b.args.size());
            for (size_t i = 0; i < b.args.size() && i < rel.arg_sorts.size(); ++i) {
                Term* raw = worker.eval(b.args[i]);
                Term* cv = canonicalize_ground_val(th_, raw, rel.arg_sorts[i]);
                if (!cv) return out;
                vals.push_back(cv);
            }
            out.body_samples.push_back(data.intern_sample(b.rel_id, std::move(vals)));
        }
        if (c.head.has_value()) {
            const RelSym& rel = prob_.rels[c.head->rel_id];
            std::vector<Term*> vals;
            vals.reserve(c.head->args.size());
            for (size_t i = 0; i < c.head->args.size() && i < rel.arg_sorts.size(); ++i) {
                Term* raw = worker.eval(c.head->args[i]);
                Term* cv = canonicalize_ground_val(th_, raw, rel.arg_sorts[i]);
                if (!cv) return out;
                vals.push_back(cv);
            }
            out.head_sample = data.intern_sample(c.head->rel_id, std::move(vals));
        }
        out.ok = true;
        return out;
    }

    ClauseOutcome check_clause(uint32_t cid,
                               const ChcSolution& sol,
                               IceData& data,
                               bool allow_bias,
                               std::vector<SampleId>& out_new_cstr_samples,
                               bool& out_added_data) {
        const HornClause& c = prob_.clauses[cid];

        // Exact automata/SFT/concat/rewrite fast path (zero SMT calls, zero UNKNOWNs!)
        if (exact_teacher_ && exact_teacher_->is_exact(cid)) {
            auto er = exact_teacher_->check_clause(cid, cand_rel_res_, cfg_.str_exact_max_product_states);
            if (er.status == ChcStrExactTeacher::CheckResult::Status::Included) {
                return ClauseOutcome::Satisfied;
            }
            if (er.status == ChcStrExactTeacher::CheckResult::Status::Counterexample) {
                std::vector<SampleId> b_sids;
                b_sids.reserve(c.body.size());
                bool ok = (er.body_words.size() == c.body.size());
                for (size_t i = 0; ok && i < c.body.size(); ++i) {
                    Term* sv = th_.string_lit(strings::to_utf8(er.body_words[i]));
                    b_sids.push_back(data.intern_sample(c.body[i].rel_id, {sv}));
                }
                SampleId h_sid = INVALID_SAMPLE;
                if (ok && c.head.has_value()) {
                    if (!er.head_word.has_value()) {
                        ok = false;
                    } else {
                        Term* hv = th_.string_lit(strings::to_utf8(*er.head_word));
                        h_sid = data.intern_sample(c.head->rel_id, {hv});
                    }
                }
                if (ok) {
                    if (data.add_ground_rule(cid, b_sids, h_sid, &out_new_cstr_samples)) {
                        out_added_data = true;
                        return ClauseOutcome::FoundCex;
                    }
                    // Duplicate exact CEX means candidate failed to exclude a known violation.
                    return ClauseOutcome::FoundCex;
                }
            }
            // Unknown or Fallback falls through to StringTheory SMT worker.
        }

        // Quick trivial check (HoIce register_trivial)
        Term* hi = c.head.has_value() ? sol.substitute_app(th_, prob_, *c.head) : th_.false_term();
        if (hi == th_.true_term()) return ClauseOutcome::Satisfied;

        std::vector<Term*> conj;
        conj.reserve(c.body.size() + 2);
        for (const RelApp& b : c.body) {
            Term* bi = sol.substitute_app(th_, prob_, b);
            if (bi == th_.false_term()) return ClauseOutcome::Satisfied;
            if (bi != th_.true_term()) conj.push_back(bi);
        }
        if (c.constraint && c.constraint != th_.true_term()) {
            conj.push_back(c.constraint);
        }
        if (hi && hi != th_.false_term()) {
            conj.push_back(th_.mk_not(hi));
        }

        Term* neg_clause = simplify_chc_term(th_, mk_conj(th_, conj));
        if (neg_clause == th_.false_term()) return ClauseOutcome::Satisfied;
        if (has_strings_ && WeqDiseqProver::try_refute_clause_conjuncts(th_, neg_clause)) {
            return ClauseOutcome::Satisfied;
        }

        std::vector<Term*> size_axioms;
        if (has_size_) {
            Term* one[1] = {neg_clause};
            ChcVerifier::collect_dt_size_axioms(th_, one, size_axioms);
        }

        auto solve_in = [&](ChcWorkerSolver& w, bool scoped) -> LBool {
            if (scoped) w.push(1);
            w.assert_formula(neg_clause);
            for (Term* ax : size_axioms) w.assert_formula(ax);
            return w.check_sat();
        };

        ChcWorkerSolver* active_w = teacher_worker_.get();
        std::unique_ptr<ChcWorkerSolver> fresh_w;
        bool scoped = true;
        LBool st = solve_in(*active_w, true);
        if (st == LBool::UNKNOWN && !is_timed_out(timeout_)) {
            if (has_strings_) {
                st = active_w->check_sat_with_fmf(150);
            }
        }
        if (st == LBool::UNKNOWN && !is_timed_out(timeout_)) {
            active_w->pop(1);
            reset_teacher_worker();
            fresh_w = std::make_unique<ChcWorkerSolver>(
                th_, wmode_, 0, timeout_, cfg_.sat_solver);
            fresh_w->solver().set_option(":global-declarations", true);
            active_w = fresh_w.get();
            scoped = false;
            st = solve_in(*active_w, false);
            if (st == LBool::UNKNOWN && has_strings_ && !is_timed_out(timeout_)) {
                st = active_w->check_sat_with_fmf(200);
            }
        }

        auto cleanup = [&]() {
            if (scoped) active_w->pop(1);
        };

        if (is_timed_out(timeout_)) {
            cleanup();
            return ClauseOutcome::Timeout;
        }
        if (st == LBool::UNSAT) {
            cleanup();
            return ClauseOutcome::Satisfied;
        }
        if (st != LBool::SAT) {
            cleanup();
            return ClauseOutcome::Unknown;
        }

        // Extract unbiased model before biased sub-checks mutate solver model
        ExtractedCex unbiased = extract_model_cex(*active_w, c, data);
        bool added_biased = false;

        if (allow_bias && !c.body.empty() && !is_timed_out(timeout_)) {
            // 1. Bias-Left (HoIce CexBias::bias_left): force all body atoms to known positive samples
            //    so an implication clause directly produces a positive sample for the head!
            if (c.head.has_value()) {
                bool all_body_have_pos = true;
                for (const RelApp& b : c.body) {
                    if (data.pos_of(b.rel_id).empty()) {
                        all_body_have_pos = false;
                        break;
                    }
                }
                if (all_body_have_pos) {
                    active_w->push(1);
                    for (const RelApp& b : c.body) {
                        active_w->assert_formula(mk_sample_disj(th_, b.args, data, data.pos_of(b.rel_id)));
                    }
                    if (active_w->check_sat() == LBool::SAT) {
                        ExtractedCex bcex = extract_model_cex(*active_w, c, data);
                        if (bcex.ok && data.add_ground_rule(cid, bcex.body_samples, bcex.head_sample, &out_new_cstr_samples)) {
                            out_added_data = true;
                            added_biased = true;
                        }
                    }
                    active_w->pop(1);
                }
            }

            // 2. Bias-Right (HoIce CexBias::partial_bias_right / exhaustive_bias_right):
            //    force head to a known negative sample (if present) and all-but-one body atom to known
            //    positive samples so the remaining body atom directly yields a negative sample!
            if (!data.is_unsat() && !is_timed_out(timeout_) &&
                (!c.head.has_value() || !data.neg_of(c.head->rel_id).empty())) {
                std::vector<size_t> missing_pos_slots;
                for (size_t i = 0; i < c.body.size(); ++i) {
                    if (data.pos_of(c.body[i].rel_id).empty()) {
                        missing_pos_slots.push_back(i);
                    }
                }
                std::vector<size_t> target_slots;
                if (missing_pos_slots.size() == 1) {
                    target_slots.push_back(missing_pos_slots[0]);
                } else if (missing_pos_slots.empty()) {
                    const size_t max_slots = std::min<size_t>(c.body.size(), 4u);
                    for (size_t i = 0; i < max_slots; ++i) target_slots.push_back(i);
                }

                for (size_t skip_i : target_slots) {
                    if (is_timed_out(timeout_) || data.is_unsat()) break;
                    active_w->push(1);
                    if (c.head.has_value()) {
                        active_w->assert_formula(
                            mk_sample_disj(th_, c.head->args, data, data.neg_of(c.head->rel_id)));
                    }
                    for (size_t j = 0; j < c.body.size(); ++j) {
                        if (j == skip_i) continue;
                        active_w->assert_formula(
                            mk_sample_disj(th_, c.body[j].args, data, data.pos_of(c.body[j].rel_id)));
                    }
                    if (active_w->check_sat() == LBool::SAT) {
                        ExtractedCex bcex = extract_model_cex(*active_w, c, data);
                        if (bcex.ok && data.add_ground_rule(cid, bcex.body_samples, bcex.head_sample, &out_new_cstr_samples)) {
                            out_added_data = true;
                            added_biased = true;
                        }
                    }
                    active_w->pop(1);
                }
            }
        }

        cleanup();

        // Always add the unbiased CEX if biased checks didn't yield new data
        if (!added_biased) {
            if (!unbiased.ok) return ClauseOutcome::Unknown;
            if (data.add_ground_rule(cid, unbiased.body_samples, unbiased.head_sample, &out_new_cstr_samples)) {
                out_added_data = true;
            }
        }
        return ClauseOutcome::FoundCex;
    }

    // HoIce Assistant: test unclassified samples from newly added/modified implication constraints
    // against fact clauses and strict query clauses to directly classify them pos/neg.
    bool run_assistant(IceData& data,
                       const std::vector<SampleId>& candidates,
                       bool& out_added_data) {
        if (candidates.empty() || is_timed_out(timeout_)) return !data.is_unsat();

        uint32_t probes = 0;
        constexpr uint32_t kMaxProbesPerRound = 32u;

        for (SampleId sid : candidates) {
            if (probes >= kMaxProbesPerRound || is_timed_out(timeout_) || data.is_unsat()) break;
            if (data.classification(sid) != SampleClass::Unclassified) continue;
            if (!assistant_tested_.insert(sid).second) continue;

            const IceSample& smp = data.sample(sid);
            const uint32_t rid = smp.rel_id;
            const auto& fcs = facts_by_rel_[rid];
            const auto& sqs = strict_queries_by_rel_[rid];
            if (fcs.empty() && sqs.empty()) continue;

            ++probes;
            ensure_assistant_worker();
            if (++assistant_checks_ % 100 == 0 || prob_.has_datatypes()) {
                assistant_worker_.reset();
                ensure_assistant_worker();
            }

            bool forced = false;
            // Try forcing positive via fact clauses
            for (uint32_t fcid : fcs) {
                if (is_timed_out(timeout_)) break;
                const HornClause& fc = prob_.clauses[fcid];
                if (!fc.head.has_value() || fc.head->args.size() != smp.vals.size()) continue;
                std::vector<Term*> eqs;
                eqs.reserve(smp.vals.size() + 1);
                if (fc.constraint && fc.constraint != th_.true_term()) eqs.push_back(fc.constraint);
                for (size_t k = 0; k < smp.vals.size(); ++k) {
                    eqs.push_back(th_.mk_eq(fc.head->args[k], smp.vals[k]));
                }
                Term* conj = simplify_chc_term(th_, mk_conj(th_, eqs));
                if (conj == th_.false_term()) continue;

                assistant_worker_->push(1);
                assistant_worker_->assert_formula(conj);
                if (has_size_) {
                    std::vector<Term*> ax;
                    Term* one[1] = {conj};
                    ChcVerifier::collect_dt_size_axioms(th_, one, ax);
                    for (Term* a : ax) assistant_worker_->assert_formula(a);
                }
                LBool r = assistant_worker_->check_sat();
                assistant_worker_->pop(1);
                if (r == LBool::SAT) {
                    if (data.add_ground_rule(fcid, {}, sid)) out_added_data = true;
                    forced = true;
                    break;
                }
            }

            if (!forced && !data.is_unsat()) {
                // Try forcing negative via strict query clauses
                for (uint32_t qcid : sqs) {
                    if (is_timed_out(timeout_)) break;
                    const HornClause& qc = prob_.clauses[qcid];
                    if (qc.body.size() != 1 || qc.body[0].args.size() != smp.vals.size()) continue;
                    std::vector<Term*> eqs;
                    eqs.reserve(smp.vals.size() + 1);
                    if (qc.constraint && qc.constraint != th_.true_term()) eqs.push_back(qc.constraint);
                    for (size_t k = 0; k < smp.vals.size(); ++k) {
                        eqs.push_back(th_.mk_eq(qc.body[0].args[k], smp.vals[k]));
                    }
                    Term* conj = simplify_chc_term(th_, mk_conj(th_, eqs));
                    if (conj == th_.false_term()) continue;

                    assistant_worker_->push(1);
                    assistant_worker_->assert_formula(conj);
                    if (has_size_) {
                        std::vector<Term*> ax;
                        Term* one[1] = {conj};
                        ChcVerifier::collect_dt_size_axioms(th_, one, ax);
                        for (Term* a : ax) assistant_worker_->assert_formula(a);
                    }
                    LBool r = assistant_worker_->check_sat();
                    assistant_worker_->pop(1);
                    if (r == LBool::SAT) {
                        if (data.add_ground_rule(qcid, {sid}, INVALID_SAMPLE)) out_added_data = true;
                        break;
                    }
                }
            }
        }

        return data.propagate();
    }

    const ChcProblem& prob_;
    Theory& th_;
    const IceConfig& cfg_;
    const TimeoutHandler* timeout_ = nullptr;
    bool has_size_ = false;
    bool has_strings_ = false;
    WorkerMode wmode_ = WorkerMode::Standard;
    std::unique_ptr<ChcStrExactTeacher> exact_teacher_;
    std::vector<strings::ReId> cand_rel_res_;
    std::vector<uint32_t> deferred_clauses_;

    std::vector<uint32_t> ground_query_clauses_;
    std::vector<uint32_t> fact_clauses_;
    std::vector<uint32_t> strict_query_clauses_;
    std::vector<uint32_t> non_strict_query_clauses_;
    std::vector<uint32_t> imp_clauses_;
    std::vector<std::vector<uint32_t>> facts_by_rel_;
    std::vector<std::vector<uint32_t>> strict_queries_by_rel_;

    std::unique_ptr<ChcWorkerSolver> teacher_worker_;
    std::unique_ptr<ChcWorkerSolver> assistant_worker_;
    std::unordered_set<SampleId> assistant_tested_;
    uint32_t check_rounds_ = 0;
    uint32_t assistant_checks_ = 0;
};

// =========================================================================
// IceLearner: HoIce Decision-Tree Learner with Exact Horn-SAT Legality
// =========================================================================

class IceLearner {
public:
    IceLearner(const ChcProblem& prob,
               const IceConfig& cfg,
               IceQualStore& qual_store,
               IceSynth& synth,
               const TimeoutHandler* timeout)
        : prob_(prob),
          th_(*prob.th),
          cfg_(cfg),
          qual_store_(qual_store),
          synth_(synth),
          timeout_(timeout),
          rng_(cfg.rng_seed) {}

    bool learn(const IceData& teacher_data,
               ChcSolution& out_sol,
               std::string& out_reason,
               uint32_t& out_synth_count) {
        if (teacher_data.is_unsat()) return false;
        IceData work = teacher_data;

        std::uniform_real_distribution<double> u01(0.0, 1.0);
        const bool simple_mode = (u01(rng_) < cfg_.simple_gain_ratio);
        const bool sort_preds = (u01(rng_) < cfg_.sort_preds_ratio);
        const bool skip_prelim = (u01(rng_) < 0.20);

        const uint32_t n_rels = static_cast<uint32_t>(prob_.rels.size());
        std::vector<Term*> cand(n_rels, nullptr);

        // 1. Preliminary constant forcing (HoIce predicate_stats)
        if (!skip_prelim) {
            bool changed = true;
            while (changed && !is_timed_out(timeout_)) {
                changed = false;
                for (uint32_t r = 0; r < n_rels; ++r) {
                    if (cand[r]) continue;
                    const size_t n_pos = work.pos_of(r).size();
                    const size_t n_neg = work.neg_of(r).size();
                    if (n_pos == 0 && n_neg > 0) {
                        if (work.try_force_all_pred(r, false)) {
                            cand[r] = th_.false_term();
                            changed = true;
                        }
                    } else if (n_neg == 0 && n_pos > 0) {
                        if (work.try_force_all_pred(r, true)) {
                            cand[r] = th_.true_term();
                            changed = true;
                        }
                    }
                }
            }
        }

        // 2. Order remaining predicates (HoIce sort_predicates)
        std::vector<uint32_t> order;
        order.reserve(n_rels);
        for (uint32_t r = 0; r < n_rels; ++r) {
            if (!cand[r]) order.push_back(r);
        }
        if (sort_preds) {
            std::sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
                const size_t cla_a = work.pos_of(a).size() + work.neg_of(a).size();
                const size_t unc_a = work.unc_of(a).size();
                const size_t cla_b = work.pos_of(b).size() + work.neg_of(b).size();
                const size_t unc_b = work.unc_of(b).size();
                int cmp = cmp_data_metrics(cla_a, unc_a, cla_b, unc_b);
                if (cmp != 0) return cmp > 0; // Best (most classified, least unclassified) first
                return a < b;
            });
        } else {
            std::shuffle(order.begin(), order.end(), rng_);
        }

        // 3. Learn decision tree for each remaining predicate
        for (uint32_t r : order) {
            if (is_timed_out(timeout_)) {
                out_reason = "timeout";
                return false;
            }
            Term* pred_body = learn_predicate(r, work, simple_mode, out_reason, out_synth_count);
            if (!pred_body) return false;
            cand[r] = pred_body;
        }

        out_sol = ChcSolution{};
        for (uint32_t r = 0; r < n_rels; ++r) {
            const RelSym& rel = prob_.rels[r];
            Term* body = cand[r] ? simplify_chc_term(th_, cand[r]) : th_.true_term();
            out_sol.set(r, rel.fn, rel.canonical_params, body);
        }
        return true;
    }

private:
    using Branch = std::vector<std::pair<Term*, bool>>;

    struct PendingBranch {
        Branch branch;
        IceCData cdata;
        uint32_t depth = 0;
    };

    Term* learn_predicate(uint32_t rel_id,
                          IceData& work,
                          bool simple_mode,
                          std::string& out_reason,
                          uint32_t& out_synth_count) {
        const RelSym& rel = prob_.rels[rel_id];
        IceCData root = project_cdata(work, rel_id);

        std::vector<Branch> finished;
        std::vector<PendingBranch> unfinished;
        unfinished.push_back(PendingBranch{{}, std::move(root), 0});

        while (!unfinished.empty()) {
            if (is_timed_out(timeout_)) {
                out_reason = "timeout";
                return nullptr;
            }

            // Reclassify all pending branches against updated `work` and choose best (HoIce choose_branch)
            size_t best_idx = 0;
            for (size_t i = 0; i < unfinished.size(); ++i) {
                unfinished[i].cdata.reclassify(work);
                if (i == 0) continue;
                const size_t cla_i = unfinished[i].cdata.pos.size() + unfinished[i].cdata.neg.size();
                const size_t unc_i = unfinished[i].cdata.unc.size();
                const size_t cla_b = unfinished[best_idx].cdata.pos.size() + unfinished[best_idx].cdata.neg.size();
                const size_t unc_b = unfinished[best_idx].cdata.unc.size();
                if (cmp_data_metrics(cla_i, unc_i, cla_b, unc_b) > 0) {
                    best_idx = i;
                }
            }

            PendingBranch cur = std::move(unfinished[best_idx]);
            unfinished[best_idx] = std::move(unfinished.back());
            unfinished.pop_back();

            const bool is_root = cur.branch.empty();

            // Try closing leaf as TRUE (all neg empty + forcing unc positive is Horn-SAT consistent)
            if (cur.cdata.neg.empty() && work.can_force(cur.cdata.unc, true)) {
                if (!work.commit_force(cur.cdata.unc, true)) {
                    out_reason = "ice-horn-force-failed";
                    return nullptr;
                }
                if (is_root) return th_.true_term();
                finished.push_back(std::move(cur.branch));
                continue;
            }

            // Try closing leaf as FALSE (all pos empty + forcing unc negative is Horn-SAT consistent)
            if (cur.cdata.pos.empty() && work.can_force(cur.cdata.unc, false)) {
                if (!work.commit_force(cur.cdata.unc, false)) {
                    out_reason = "ice-horn-force-failed";
                    return nullptr;
                }
                if (is_root) return th_.false_term();
                continue;
            }

            if (cur.depth >= cfg_.max_tree_depth) {
                out_reason = "ice-tree-depth-limit";
                return nullptr;
            }

            // Decide simple vs ICE entropy gain (HoIce IceLearner::get_qualifier)
            const bool use_simple =
                cur.cdata.unc.empty() ||
                (!cur.cdata.pos.empty() && !cur.cdata.neg.empty() &&
                 (simple_mode ||
                  cur.cdata.unc.size() > 3u * (cur.cdata.pos.size() + cur.cdata.neg.size())));

            Term* chosen = pick_splitting_qual(rel_id, work, cur.cdata, use_simple, out_synth_count);
            if (!chosen) {
                out_reason = "ice-no-separating-qualifier";
                return nullptr;
            }

            bool strict_progress = false;
            auto [q_data, nq_data] = split_cdata(th_, rel, work, cur.cdata, chosen, strict_progress);
            if (!strict_progress && use_simple) {
                // Retry with full ICE gain (including unc) when simple split stalled
                chosen = pick_splitting_qual(rel_id, work, cur.cdata, /*use_simple=*/false, out_synth_count);
                if (chosen) {
                    std::tie(q_data, nq_data) = split_cdata(th_, rel, work, cur.cdata, chosen, strict_progress);
                }
            }
            if (!chosen || !strict_progress) {
                out_reason = "ice-non-progress-split";
                return nullptr;
            }

            Branch nq_branch = cur.branch;
            nq_branch.emplace_back(chosen, false);
            cur.branch.emplace_back(chosen, true);

            unfinished.push_back(PendingBranch{std::move(nq_branch), std::move(nq_data), cur.depth + 1});
            unfinished.push_back(PendingBranch{std::move(cur.branch), std::move(q_data), cur.depth + 1});
        }

        if (finished.empty()) return th_.false_term();

        std::vector<Term*> disj_args;
        disj_args.reserve(finished.size());
        for (const Branch& br : finished) {
            std::vector<Term*> conj_args;
            conj_args.reserve(br.size());
            for (const auto& [q, polarity] : br) {
                conj_args.push_back(polarity ? q : th_.mk_not(q));
            }
            disj_args.push_back(mk_conj(th_, conj_args));
        }
        return simplify_chc_term(th_, mk_disj(th_, disj_args));
    }

    Term* pick_splitting_qual(uint32_t rel_id,
                              const IceData& work,
                              const IceCData& cdata,
                              bool use_simple,
                              uint32_t& out_synth_count) {
        auto best_mined = qual_store_.find_best_qual(
            rel_id, work, cdata, use_simple, cfg_.gain_pivot, rng_, timeout_);

        if (best_mined.has_value() && best_mined->second >= cfg_.gain_pivot && best_mined->second > 0.0) {
            return best_mined->first;
        }

        std::optional<std::pair<Term*, double>> best_synth;
        if (cfg_.synthesize_qualifiers && !is_timed_out(timeout_)) {
            best_synth = synth_.synthesize(
                rel_id, work, cdata, use_simple, cfg_.gain_pivot_synth,
                qual_store_, out_synth_count, timeout_);
        }

        if (best_mined.has_value() && best_synth.has_value()) {
            return (best_synth->second > best_mined->second) ? best_synth->first : best_mined->first;
        }
        if (best_synth.has_value()) return best_synth->first;
        if (best_mined.has_value()) return best_mined->first;
        return nullptr;
    }

    const ChcProblem& prob_;
    Theory& th_;
    const IceConfig& cfg_;
    IceQualStore& qual_store_;
    IceSynth& synth_;
    const TimeoutHandler* timeout_ = nullptr;
    std::mt19937_64 rng_;
};

// Harvest compact learned predicates from the latest candidate / synthesized qualifiers
// for cross-engine sharing with CEGAR and Spacer.
void collect_discovered_quals(const ChcProblem& prob,
                              const ChcSolution& last_sol,
                              const IceQualStore& qual_store,
                              std::unordered_map<uint32_t, std::vector<Term*>>& out) {
    Theory& th = *prob.th;
    for (uint32_t r = 0; r < prob.rels.size(); ++r) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        auto add_atom = [&](Term* t) {
            if (out[r].size() >= 16u) return;
            if (!t || t == th.true_term() || t == th.false_term() ||
                term_has_leaked_aux_symbol(t) || dag_size(t) > 32) {
                return;
            }
            if (seen.insert(t).second) out[r].push_back(t);
        };

        if (const RelInvariant* inv = last_sol.find(r); inv && inv->body) {
            std::vector<Term*> parts;
            flatten_conjunction(inv->body, parts);
            for (Term* p : parts) add_atom(p);
        }
        // Also share tail qualifiers (most recently synthesized high-gain qualifiers)
        const auto& qs = qual_store.quals_of(r);
        for (size_t i = qs.size(); i-- > 0 && out[r].size() < 16u;) {
            add_atom(qs[i]);
        }
    }
}

} // namespace

// =========================================================================
// ChcIce Public Entry Points
// =========================================================================

bool ChcIce::is_applicable(const ChcProblem& prob, std::string* out_reason) {
    auto reject = [&](std::string msg) -> bool {
        if (out_reason) *out_reason = std::move(msg);
        return false;
    };
    if (prob.has_quantifiers_in_constraints()) {
        return reject("quantified-constraint-not-supported");
    }
    if (prob.has_bv()) {
        return reject("bv-not-supported");
    }
    if (prob.has_arrays()) {
        return reject("array-not-supported");
    }
    for (FunctionSymbol* bf : prob.bg_funs) {
        if (bf && bf->name() != "_size") {
            return reject("uninterpreted-bg-fun-not-supported");
        }
    }
    for (const RelSym& r : prob.rels) {
        for (const Sort* s : r.arg_sorts) {
            std::unordered_set<const SortSymbol*> vis;
            if (!is_ice_supported_sort(s, vis)) {
                return reject("unsupported-sort");
            }
        }
    }
    return true;
}

struct ChcIceSession::Impl {
    const ChcProblem& prob;
    IceConfig cfg;
    SessionTimeoutProxy timeout_proxy;

    bool initialized = false;
    bool initial_mined = false;
    bool inapplicable = false;
    std::string inapp_reason;
    bool finished = false;
    IceResult terminal_res;

    std::unique_ptr<IceTeacher> teacher;
    std::unique_ptr<IceData> data;
    std::unique_ptr<IceQualStore> qual_store;
    std::unique_ptr<IceSynth> synth;
    std::unique_ptr<IceLearner> learner;
    ChcSolution candidate;

    // CHC(Strings) V2 SFA-ICE state
    bool has_strings = false;
    bool all_unary_strings = false;
    std::vector<uint32_t> unary_str_rels;
    std::vector<strings::CharSet> seed_charsets;
    strings::SymbolicDerive sfa_derive;
    std::unordered_map<uint32_t, std::vector<strings::ReId>> seen_sfa_res;
    std::vector<strings::ReId> last_joint_sfa_res;
    bool sfa_joint_exhausted = false;
    std::string non_regular_hint;
    uint32_t fin_closure_tries = 0;
    size_t last_fin_pos_total = 0;

    uint32_t iterations = 0;
    uint32_t quals_mined = 0;
    uint32_t quals_synthesized = 0;

    Impl(const ChcProblem& p, const IceConfig& c) : prob(p), cfg(c) {}

    void fill_stats(IceResult& res) const {
        res.iterations = iterations;
        res.quals_mined = quals_mined;
        res.quals_synthesized = quals_synthesized;
        if (data) {
            res.pos_samples = static_cast<uint32_t>(data->total_pos());
            res.neg_samples = static_cast<uint32_t>(data->total_neg());
            res.constraints_added = static_cast<uint32_t>(data->total_constraints_added());
        }
    }

    bool try_return_unsat(IceResult& res) {
        ChcCounterexample cex;
        if (!data || !data->build_counterexample(prob, cex)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "ice-cex-reconstruction-failed";
            return false;
        }
        if (cfg.verify_solution) {
            std::string verr;
            if (!ChcVerifier::verify_counterexample(prob, cex, verr, &timeout_proxy, cfg.sat_solver, &cex)) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "cex-verification-failed: " + verr;
                return false;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(cex);
        return true;
    }

    IceResult run_slice(uint32_t max_iterations,
                        uint32_t max_samples,
                        const TimeoutHandler* timeout) {
        if (finished) return terminal_res;

        SessionTimeoutGuard guard(timeout_proxy, timeout);
        const TimeoutHandler* tmo = &timeout_proxy;
        cfg.max_iterations = max_iterations;
        cfg.max_samples = max_samples;

        IceResult res;
        if (!initialized) {
            if (!ChcIce::is_applicable(prob, &inapp_reason)) {
                inapplicable = true;
                finished = true;
                terminal_res.status = LBool::UNKNOWN;
                terminal_res.reason_unknown = inapp_reason;
                return terminal_res;
            }

            Theory& th = *prob.th;

            if (!prob.has_queries()) {
                ChcSolution sol;
                for (const RelSym& r : prob.rels) {
                    sol.set(r.id, r.fn, r.canonical_params, th.true_term());
                }
                std::string verr;
                if (!cfg.verify_solution ||
                    ChcVerifier::verify_solution(prob, sol, verr, tmo, cfg.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = std::move(sol);
                    finished = true;
                    terminal_res = res;
                } else {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "verification-failed: " + verr;
                }
                return res;
            }

            teacher = std::make_unique<IceTeacher>(prob, cfg, tmo);
            ChcCounterexample ground_cex;
            if (teacher->check_ground_queries(ground_cex)) {
                std::string verr;
                if (!cfg.verify_solution ||
                    ChcVerifier::verify_counterexample(prob, ground_cex, verr, tmo, cfg.sat_solver, &ground_cex)) {
                    res.status = LBool::UNSAT;
                    res.cex = std::move(ground_cex);
                    finished = true;
                    terminal_res = res;
                } else {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "cex-verification-failed: " + verr;
                }
                return res;
            }

            if (prob.rels.empty()) {
                res.status = LBool::SAT;
                finished = true;
                terminal_res = res;
                return res;
            }

            data = std::make_unique<IceData>(static_cast<uint32_t>(prob.rels.size()));
            qual_store = std::make_unique<IceQualStore>(prob, cfg);
            synth = std::make_unique<IceSynth>(prob, cfg);
            learner = std::make_unique<IceLearner>(prob, cfg, *qual_store, *synth, tmo);

            for (const RelSym& r : prob.rels) {
                candidate.set(r.id, r.fn, r.canonical_params, th.true_term());
            }

            has_strings = prob.has_strings();
            if (has_strings) {
                // V2 CHC(Strings): Sound algebraic fast paths for PCP block-language
                // incomparability and Lyndon-word suffix closure (Lothaire Theorem 9).
                ChcSolution alg_sol;
                if (ChcPcpSolver::try_solve_pcp(prob, alg_sol) ||
                    ChcPcpSolver::try_solve_lyndon(prob, alg_sol)) {
                    std::string verr;
                    if (!cfg.verify_solution ||
                        ChcVerifier::verify_solution(prob, alg_sol, verr, tmo, cfg.sat_solver)) {
                        res.status = LBool::SAT;
                        res.solution = std::move(alg_sol);
                        fill_stats(res);
                        finished = true;
                        terminal_res = res;
                        return res;
                    }
                }
                all_unary_strings = !prob.rels.empty();
                for (const RelSym& r : prob.rels) {
                    if (r.arg_sorts.size() == 1 && r.arg_sorts[0]->real_sort()->is_string_sort()) {
                        unary_str_rels.push_back(r.id);
                    } else {
                        all_unary_strings = false;
                    }
                }
                if (cfg.enable_sfa_learning) {
                    seed_charsets = JointSfaIceLearner::collect_seed_charsets(prob);
                }
            }
            initialized = true;
        }

        if (inapplicable) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = inapp_reason;
            return res;
        }

        if (!initial_mined) {
            qual_store->mine_initial(cfg.precomputed_karr, tmo);
            quals_mined = static_cast<uint32_t>(qual_store->total_quals());
            if (is_timed_out(tmo)) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "timeout";
                fill_stats(res);
                return res;
            }
            initial_mined = true;
        }

        const uint32_t max_iters = cfg.max_iterations;

        while (!is_timed_out(tmo)) {
            if (max_iters > 0 && iterations >= max_iters) {
                res.reason_unknown = "ice-iteration-limit";
                break;
            }

            bool added_data = false;
            auto st = teacher->check_candidates(candidate, *data, added_data);

            if (st == IceTeacher::CheckStatus::AllSatisfied) {
                std::string verr;
                if (!cfg.verify_solution ||
                    ChcVerifier::verify_solution(prob, candidate, verr, tmo, cfg.sat_solver)) {
                    res.status = LBool::SAT;
                    res.solution = candidate;
                    fill_stats(res);
                    finished = true;
                    terminal_res = res;
                    return res;
                }
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "verification-failed: " + verr;
                fill_stats(res);
                return res;
            }

            if (st == IceTeacher::CheckStatus::Unsat || data->is_unsat()) {
                if (try_return_unsat(res)) {
                    fill_stats(res);
                    finished = true;
                    terminal_res = res;
                } else {
                    fill_stats(res);
                }
                return res;
            }

            if (st == IceTeacher::CheckStatus::Timeout) {
                res.reason_unknown = "timeout";
                break;
            }

            if (st == IceTeacher::CheckStatus::Unknown) {
                res.reason_unknown = "ice-teacher-unknown";
                break;
            }

            if (!added_data) {
                res.reason_unknown = "ice-no-new-data";
                break;
            }

            if (cfg.max_samples > 0 && data->num_samples() >= cfg.max_samples) {
                res.reason_unknown = "ice-sample-limit";
                break;
            }

            ++iterations;

            // V2 CHC(Strings): Fast finite-language closure probe for small reachable sets
            // (e.g., we51.smt2 with 6 concrete strings that would otherwise need > 6 DFA states).
            if (has_strings && cfg.enable_str_exact_teacher && all_unary_strings &&
                !unary_str_rels.empty() && fin_closure_tries < 12u) {
                const size_t cur_pos = data->total_pos();
                bool all_small = (cur_pos > last_fin_pos_total);
                for (uint32_t rid : unary_str_rels) {
                    if (data->pos_of(rid).size() > 16u) { all_small = false; break; }
                }
                if (all_small) {
                    last_fin_pos_total = cur_pos;
                    ++fin_closure_tries;
                    Theory& th = *prob.th;
                    ChcSolution fin_cand;
                    for (uint32_t rid : unary_str_rels) {
                        const RelSym& r = prob.rels[rid];
                        Term* pvar = r.canonical_params[0];
                        std::vector<Term*> eqs;
                        for (SampleId sid : data->pos_of(rid)) {
                            const auto& smp = data->sample(sid);
                            if (!smp.vals.empty()) eqs.push_back(th.mk_eq(pvar, smp.vals[0]));
                        }
                        fin_cand.set(rid, r.fn, r.canonical_params,
                                     eqs.empty() ? th.false_term() : mk_disj(th, eqs));
                    }
                    bool dummy_added = false;
                    if (teacher->check_candidates(fin_cand, *data, dummy_added) ==
                        IceTeacher::CheckStatus::AllSatisfied) {
                        std::string verr;
                        if (!cfg.verify_solution ||
                            ChcVerifier::verify_solution(prob, fin_cand, verr, tmo, cfg.sat_solver)) {
                            res.status = LBool::SAT;
                            res.solution = std::move(fin_cand);
                            fill_stats(res);
                            finished = true;
                            terminal_res = res;
                            return res;
                        }
                    }
                    if (data->is_unsat()) {
                        if (try_return_unsat(res)) {
                            fill_stats(res);
                            finished = true;
                            terminal_res = res;
                        } else {
                            fill_stats(res);
                        }
                        return res;
                    }
                }
            }

            // V2 CHC(Strings): Joint multi-predicate minimal-K SFA synthesis fast path
            if (has_strings && cfg.enable_sfa_learning && cfg.enable_sfa_joint &&
                all_unary_strings && !unary_str_rels.empty() && !sfa_joint_exhausted) {
                SfaLearnerConfig scfg;
                scfg.max_states_per_rel = cfg.sfa_max_states_per_rel;
                scfg.max_total_states = cfg.sfa_max_total_states;
                scfg.max_minterms = cfg.sfa_max_minterms;
                scfg.max_re_nodes = cfg.sfa_max_re_nodes;
                scfg.conflict_limit = cfg.sfa_conflict_limit;
                SfaLearnResult sr = JointSfaIceLearner::solve_joint(
                    prob, *data, unary_str_rels, seed_charsets, sfa_derive, scfg, tmo);
                if (sr.status == SfaLearnResult::Status::Found &&
                    sr.rel_quals.size() == unary_str_rels.size()) {
                    std::vector<strings::ReId> cur_tuple;
                    cur_tuple.reserve(unary_str_rels.size());
                    for (uint32_t rid : unary_str_rels) {
                        auto it = sr.rel_regexes.find(rid);
                        cur_tuple.push_back(it != sr.rel_regexes.end() ? it->second : strings::kInvalidRe);
                    }
                    // Register semantically distinct regex qualifiers in qual_store.
                    for (uint32_t rid : unary_str_rels) {
                        auto re_it = sr.rel_regexes.find(rid);
                        auto q_it = sr.rel_quals.find(rid);
                        if (re_it != sr.rel_regexes.end() && q_it != sr.rel_quals.end() &&
                            !JointSfaIceLearner::is_semantically_redundant(
                                sfa_derive, seen_sfa_res[rid], re_it->second)) {
                            seen_sfa_res[rid].push_back(re_it->second);
                            if (qual_store->insert(rid, q_it->second)) ++quals_synthesized;
                        }
                    }
                    if (cur_tuple != last_joint_sfa_res) {
                        ChcSolution sfa_cand;
                        Theory& th = *prob.th;
                        for (uint32_t rid : unary_str_rels) {
                            const RelSym& r = prob.rels[rid];
                            sfa_cand.set(rid, r.fn, r.canonical_params, sr.rel_quals.at(rid));
                        }
                        // Ensure unused relations (if any) stay defined.
                        for (const RelSym& r : prob.rels) {
                            if (!sfa_cand.find(r.id)) {
                                sfa_cand.set(r.id, r.fn, r.canonical_params, th.true_term());
                            }
                        }
                        last_joint_sfa_res = std::move(cur_tuple);
                        candidate = std::move(sfa_cand);
                        continue;
                    }
                } else if (sr.status == SfaLearnResult::Status::Unsat &&
                           sr.attribution == SfaLearnResult::Attribution::SuspectedNonRegular) {
                    non_regular_hint = sr.note;
                    sfa_joint_exhausted = true;
                }
            }

            ChcSolution next_cand;
            std::string lrn_err;
            bool learned = learner->learn(*data, next_cand, lrn_err, quals_synthesized);

            // Unary / mixed-column SFA-ICE fallback (also runs in ablation mode enable_sfa_joint=false)
            if (!learned && !data->is_unsat() && has_strings && cfg.enable_sfa_learning) {
                SfaLearnerConfig scfg;
                scfg.max_states_per_rel = cfg.sfa_max_states_per_rel;
                scfg.max_total_states = cfg.sfa_max_total_states;
                scfg.max_minterms = cfg.sfa_max_minterms;
                scfg.max_re_nodes = cfg.sfa_max_re_nodes;
                scfg.conflict_limit = cfg.sfa_conflict_limit;
                bool added_sfa_qual = false;
                for (const RelSym& r : prob.rels) {
                    if (is_timed_out(tmo)) break;
                    if (data->pos_of(r.id).empty() || data->neg_of(r.id).empty()) continue;
                    IceCData cdata = project_cdata(*data, r.id);
                    for (uint32_t col = 0; col < r.arg_sorts.size(); ++col) {
                        if (!r.arg_sorts[col]->real_sort()->is_string_sort()) continue;
                        SfaLearnResult sr = JointSfaIceLearner::solve_column(
                            prob, *data, cdata, r.id, col, seed_charsets, sfa_derive, scfg, tmo);
                        if (sr.status == SfaLearnResult::Status::Found) {
                            auto re_it = sr.rel_regexes.find(r.id);
                            auto q_it = sr.rel_quals.find(r.id);
                            if (re_it != sr.rel_regexes.end() && q_it != sr.rel_quals.end() &&
                                !JointSfaIceLearner::is_semantically_redundant(
                                    sfa_derive, seen_sfa_res[r.id], re_it->second)) {
                                seen_sfa_res[r.id].push_back(re_it->second);
                                if (qual_store->insert(r.id, q_it->second)) {
                                    ++quals_synthesized;
                                    added_sfa_qual = true;
                                }
                            }
                        } else if (sr.attribution == SfaLearnResult::Attribution::SuspectedNonRegular) {
                            non_regular_hint = sr.note;
                        }
                    }
                }
                if (added_sfa_qual) {
                    lrn_err.clear();
                    learned = learner->learn(*data, next_cand, lrn_err, quals_synthesized);
                }
            }

            if (!learned) {
                if (data->is_unsat()) {
                    if (try_return_unsat(res)) {
                        fill_stats(res);
                        finished = true;
                        terminal_res = res;
                    } else {
                        fill_stats(res);
                    }
                    return res;
                }
                res.reason_unknown = lrn_err.empty() ? "ice-learner-failed" : std::move(lrn_err);
                if (!non_regular_hint.empty() &&
                    res.reason_unknown.find(non_regular_hint) == std::string::npos) {
                    res.reason_unknown += " (" + non_regular_hint + ")";
                }
                break;
            }
            candidate = std::move(next_cand);
        }

        if (res.status == LBool::UNKNOWN) {
            if (is_timed_out(tmo) && res.reason_unknown.empty()) {
                res.reason_unknown = "timeout";
            }
            collect_discovered_quals(prob, candidate, *qual_store, res.discovered_quals);
        }
        fill_stats(res);
        return res;
    }
};

ChcIceSession::ChcIceSession(const ChcProblem& prob, const IceConfig& cfg)
    : impl_(std::make_unique<Impl>(prob, cfg)) {}

ChcIceSession::~ChcIceSession() = default;

void ChcIceSession::add_qualifiers(
    const std::unordered_map<uint32_t, std::vector<Term*>>& quals) {
    if (!impl_ || impl_->finished || quals.empty()) return;
    for (const auto& [rid, qlist] : quals) {
        if (impl_->qual_store) {
            for (Term* q : qlist) {
                impl_->qual_store->insert(rid, q);
            }
            impl_->quals_mined = static_cast<uint32_t>(impl_->qual_store->total_quals());
        } else {
            auto& dst = impl_->cfg.initial_quals[rid];
            dst.insert(dst.end(), qlist.begin(), qlist.end());
        }
    }
}

IceResult ChcIceSession::run(uint32_t max_iterations,
                             uint32_t max_samples,
                             const TimeoutHandler* timeout) {
    if (!impl_) return {};
    return impl_->run_slice(max_iterations, max_samples, timeout);
}

IceResult ChcIce::solve(const ChcProblem& prob,
                        const IceConfig& cfg,
                        const TimeoutHandler* timeout) {
    ChcIceSession session(prob, cfg);
    return session.run(cfg.max_iterations, cfg.max_samples, timeout);
}

} // namespace helix::chc
