#include "opt/maxsmt.hpp"
#include "opt/lp_relaxation.hpp"
#include "opt/maxsmt_common.hpp"
#include "opt/optsmt.hpp"
#include "opt/sat_maxsat.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <functional>
#include <memory>
#include <random>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

using namespace maxsmt_detail;

namespace {

MaxSmtResult solve_linear(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          bool commit_optimal,
                          const MaxSmtConfig& cfg,
                          bool use_bv_cost,
                          bool use_pb_cost) {
    MaxSmtResult res;
    Theory& th = s.theory();
    Rational total_w = Rational::zero();
    for (const auto& sc : softs) total_w = total_w.add(sc.weight);
    Rational best = total_w;
    bool have_model = false;
    uint64_t aux_ctr = 0;
    std::vector<Term*> persisted_extra;

    {
        ScopedPop scope(s);
        bool cost_scope_open = false;
        struct CostScopeGuard {
            HelixSolver& s;
            bool& open;
            ~CostScopeGuard() {
                if (open) {
                    s.pop(1);
                    open = false;
                }
            }
        } cost_guard{s, cost_scope_open};

        bool any_unver = false;
        for (const auto& sc : softs) {
            if (contains_unverifiable_term(sc.formula)) {
                any_unver = true;
                break;
            }
        }
        std::vector<Term*> orig_sels;
        std::vector<SoftConstraint> sel_softs;
        if (any_unver) {
            orig_sels.reserve(softs.size());
            sel_softs.reserve(softs.size());
            for (const auto& sc : softs) {
                if (contains_unverifiable_term(sc.formula)) {
                    Term* r = mk_fresh_bool(th, "@lin_r_", aux_ctr);
                    s.assert_term(th.mk_implies(r, sc.formula));
                    orig_sels.push_back(r);
                    sel_softs.push_back({r, sc.weight});
                } else {
                    orig_sels.push_back(sc.formula);
                    sel_softs.push_back(sc);
                }
            }
        }
        const auto& active_softs = any_unver ? sel_softs : softs;
        Term* cost_term = (use_bv_cost || use_pb_cost) ? nullptr : build_cost_term(th, active_softs);
        std::unique_ptr<BvCostSum> bv_cost = (use_bv_cost && !use_pb_cost)
            ? std::make_unique<BvCostSum>(th, active_softs)
            : nullptr;
        const std::vector<Term*>* sel_ptr = any_unver ? &orig_sels : nullptr;
        while (true) {
            LBool r = s.check_sat();
            if (r == LBool::UNKNOWN) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::zero();
                res.upper = OptValue::from_rational(have_model ? best : total_w);
                res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                return res;
            }
            if (r == LBool::UNSAT) {
                if (!have_model) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(best);
                res.upper = OptValue::from_rational(best);
                break;
            }
            Rational cur = eval_penalty(s, softs, sel_ptr);
            if (have_model && !(cur < best)) {
                res.status = LBool::UNKNOWN;
                res.lower = OptValue::zero();
                res.upper = OptValue::from_rational(best);
                res.reason_unknown = "linear MaxSMT progress stalled";
                return res;
            }
            best = cur;
            have_model = true;
            capture_solver_model(s, res.const_model, res.model_string,
                                 res.func_interps, res.sort_universes, res.div_zero_interps,
                                 res.fp_partial_interps, res.unmaterialized_strings);
            bool extra_added = false;
            std::vector<Term*> newly_added;
            fire_on_model(s, cfg, res, extra_added, &newly_added, /*assert_into_solver=*/!cost_scope_open);
            if (extra_added) {
                if (cost_scope_open) {
                    s.pop(1);
                    cost_scope_open = false;
                    for (Term* ef : newly_added) s.assert_term(ef);
                }
                persisted_extra.insert(persisted_extra.end(), newly_added.begin(), newly_added.end());
                have_model = false;
                res.const_model.clear();
                res.model_string.clear();
                res.func_interps.clear();
                res.sort_universes.clear();
                res.div_zero_interps.clear();
                res.fp_partial_interps.clear();
                res.unmaterialized_strings.clear();
                continue;
            }
            if (best.is_zero()) {
                res.status = LBool::SAT;
                res.lower = OptValue::zero();
                res.upper = OptValue::zero();
                break;
            }
            if (cfg.on_model && !cost_scope_open) {
                s.push(1);
                cost_scope_open = true;
            }
            if (use_pb_cost) {
                s.assert_term(build_pb_cost_bound(th, active_softs, best, true));
            } else if (use_bv_cost) {
                s.assert_term(bv_cost->mk_bound(th, best, true));
            } else {
                assert_cost_lt(s, cost_term, best);
            }
        }
    }

    persist_extra_hard(s, persisted_extra);
    if (commit_optimal && res.status == LBool::SAT) {
        assert_soft_cost_le(s, softs, best, use_bv_cost, use_pb_cost);
    }
    return res;
}

// Unified stratified core-guided MaxSMT solver supporting:
//   "maxres", "rc2", "maxresw", "maxres-bin", "rc2bin", "pd-maxres"
// with generalized LP relaxation + rounding seed, hardening, disjoint-core batching,
// RC2 core exhaustion, real core rotation (MSS/MCS rotation), LNS, and on_model callbacks.
MaxSmtResult solve_core_guided(HelixSolver& s,
                               const std::vector<SoftConstraint>& softs,
                               std::string_view engine,
                               bool commit_optimal,
                               const MaxSmtConfig& cfg,
                               bool use_bv_cost,
                               bool use_pb_cost) {
    MaxSmtResult res;
    Theory& th = s.theory();

    const bool is_rc2 = (engine == "rc2");
    const bool is_rc2bin = (engine == "rc2bin");
    const bool is_maxresw = (engine == "maxresw");
    const bool is_maxres_bin = (engine == "maxres-bin");
    const bool is_pd = (engine == "pd-maxres");

    struct ActiveSoft {
        Term* lit = nullptr;
        Rational weight;
        Totalizer* tot = nullptr;
        size_t out_idx = 0;
    };

    Rational core_lower = Rational::zero();
    Rational lp_lower = Rational::zero();
    auto best_lb = [&]() { return core_lower > lp_lower ? core_lower : lp_lower; };

    Rational total_weight = Rational::zero();
    for (const auto& sc : softs) total_weight = total_weight.add(sc.weight);
    Rational upper = total_weight;
    bool have_model = false;
    bool cs_blocked = false;
    uint64_t aux_ctr = 0;

    std::vector<std::unique_ptr<Totalizer>> totalizers;
    std::vector<ActiveSoft> active;
    active.reserve(softs.size());
    std::vector<Term*> orig_sels;
    orig_sels.reserve(softs.size());

    std::vector<Term*> persisted_extra;
    std::mt19937_64 rng(cfg.random_seed == 0 ? 0x501c0deULL : static_cast<uint64_t>(cfg.random_seed));

    // Match Z3's `scoped_lex() == false`: when preserving clauses across lexicographic
    // `maxres` objectives, avoid popping conservative auxiliary definitions/learned clauses
    // (the caller's outer lex scope still protects the base solver).
    const bool keep_clauses =
        cfg.preserve_clauses && engine == "maxres" &&
        !cfg.on_model && !cfg.incremental;

    {
        ScopedPop scope(s, !keep_clauses);

        for (const auto& sc : softs) {
            Term* r = mk_fresh_bool(th, "@opt_maxcore_r_", aux_ctr);
            s.assert_term(th.mk_implies(r, sc.formula));
            orig_sels.push_back(r);
            active.push_back({r, sc.weight, nullptr, 0});
        }

        auto accept_sat_model = [&](bool& out_extra_added, const Rational* clamp_cur = nullptr) -> bool {
            out_extra_added = false;
            Rational cur = eval_penalty(s, softs, &orig_sels);
            if (clamp_cur && *clamp_cur < cur) cur = *clamp_cur;
            if (have_model && !(cur < upper)) return false;
            upper = cur;
            have_model = true;
            capture_solver_model(s, res.const_model, res.model_string,
                                 res.func_interps, res.sort_universes, res.div_zero_interps,
                                 res.fp_partial_interps, res.unmaterialized_strings);
            fire_on_model(s, cfg, res, out_extra_added, &persisted_extra);
            if (out_extra_added) {
                have_model = false;
                res.const_model.clear();
                res.model_string.clear();
                res.func_interps.clear();
                res.sort_universes.clear();
                res.div_zero_interps.clear();
                res.fp_partial_interps.clear();
                res.unmaterialized_strings.clear();
                upper = total_weight;
                lp_lower = Rational::zero();
            }
            return true;
        };

        auto harden = [&]() {
            if (!have_model || cfg.incremental || cfg.on_model) return;
            size_t dst = 0;
            for (size_t i = 0; i < active.size(); ++i) {
                if (core_lower.add(active[i].weight) > upper) {
                    s.assert_term(active[i].lit);
                } else {
                    if (dst != i) active[dst] = active[i];
                    ++dst;
                }
            }
            active.resize(dst);
        };

        // Generalized LP relaxation + rounding model seed.
        if (cfg.lp_relaxation && !cfg.incremental && !cfg.on_model && softs.size() >= 2) {
            auto hard_asserts = s.get_assertions();
            auto lp_res = compute_lp_relaxation(hard_asserts, softs,
                                                cfg.lp_relaxation_rlimit, cfg.timeout_ms);
            if (lp_res.valid) {
                lp_lower = lp_res.lower;
                if (!lp_res.rounding.empty()) {
                    std::vector<Term*> round_assumps;
                    round_assumps.reserve(lp_res.rounding.size());
                    for (const auto& [idx, val] : lp_res.rounding) {
                        if (val && idx < orig_sels.size()) {
                            round_assumps.push_back(orig_sels[idx]);
                        }
                    }
                    if (!round_assumps.empty() && s.check_sat_assuming(round_assumps) == LBool::SAT) {
                        bool extra = false;
                        accept_sat_model(extra);
                        harden();
                    }
                }
            }
        }

        // Core trimming (subset minimization) while harvesting free SAT models.
        auto trim_core = [&](std::vector<Term*> core, bool& extra_added) -> std::vector<Term*> {
            extra_added = false;
            if (core.size() <= 2 || core.size() > 12) return core;
            std::vector<Term*> trial;
            trial.reserve(core.size());
            size_t i = 0;
            uint32_t budget = 12;
            while (i < core.size() && core.size() > 1 && budget > 0) {
                trial.clear();
                for (size_t j = 0; j < core.size(); ++j) {
                    if (j != i) trial.push_back(core[j]);
                }
                --budget;
                LBool r = s.check_sat_assuming(trial);
                if (r == LBool::UNSAT) {
                    auto smaller = s.get_unsat_assumptions();
                    core = (!smaller.empty() && smaller.size() < trial.size()) ? std::move(smaller) : trial;
                } else {
                    if (r == LBool::SAT) {
                        accept_sat_model(extra_added);
                        if (extra_added) return core;
                    }
                    ++i;
                }
            }
            return core;
        };

        // Real Core Rotation (hitting-set cores + MSS extension + backbone resolution + plateau rotation).
        struct WeightedSmtCore {
            std::vector<Term*> lits;
            Rational weight;
        };
        auto collect_rotated_cores = [&](const std::vector<Term*>& tier_assumps,
                                         std::vector<Term*> first_core,
                                         bool& out_extra_added) -> std::vector<WeightedSmtCore> {
            out_extra_added = false;
            std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> rem_w;
            rem_w.reserve(active.size() * 2 + 1);
            for (const auto& a : active) rem_w[a.lit] = a.weight;

            std::vector<std::vector<Term*>> found_cores;
            auto add_core = [&](std::vector<Term*> c) {
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                std::vector<Term*> dedup;
                for (Term* t : c) {
                    if (seen.insert(t).second) dedup.push_back(t);
                }
                found_cores.push_back(std::move(dedup));
            };

            first_core = trim_core(std::move(first_core), out_extra_added);
            add_core(std::move(first_core));
            if (out_extra_added || found_cores[0].empty()) {
                return {{found_cores[0], Rational::zero()}};
            }

            std::vector<Term*> work = tier_assumps;
            auto drop_lit = [](std::vector<Term*>& v, Term* t) {
                v.erase(std::remove(v.begin(), v.end(), t), v.end());
            };
            drop_lit(work, found_cores.back()[0]);

            uint32_t probes = 0;
            constexpr uint32_t kMaxProbes = 16;
            constexpr size_t kMaxCores = 12;
            bool did_mss = false;

            while (probes < kMaxProbes && found_cores.size() < kMaxCores && !work.empty()) {
                if (have_model && best_lb() >= upper) break;
                ++probes;
                LBool r = s.check_sat_assuming(work);
                if (r == LBool::UNSAT) {
                    auto c = s.get_unsat_assumptions();
                    if (c.empty()) return {{{}, Rational::zero()}};
                    c = trim_core(std::move(c), out_extra_added);
                    if (out_extra_added) break;
                    Term* victim = c[rng() % c.size()];
                    add_core(std::move(c));
                    drop_lit(work, victim);
                } else if (r == LBool::SAT) {
                    accept_sat_model(out_extra_added);
                    if (out_extra_added || (have_model && best_lb() >= upper) || did_mss) break;
                    did_mss = true;

                    // MSS extension with backbone-to-core resolution.
                    auto tvals = s.get_value(tier_assumps);
                    Term* tt = th.true_term();
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> mss;
                    std::vector<Term*> ps;
                    for (size_t i = 0; i < tier_assumps.size(); ++i) {
                        if (tvals[i].value == tt) mss.insert(tier_assumps[i]);
                        else ps.push_back(tier_assumps[i]);
                    }
                    std::vector<Term*> backbones;
                    std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> bb2core;
                    std::unordered_map<Term*, uint32_t, TermPtrHash, TermPtrEq> mss_hits;

                    size_t pi = 0;
                    while (pi < ps.size() && probes < kMaxProbes && found_cores.size() < kMaxCores) {
                        Term* p = ps[pi++];
                        if (mss.count(p)) continue;
                        ++probes;
                        std::vector<Term*> asms;
                        asms.reserve(backbones.size() + mss.size() + 1);
                        asms.insert(asms.end(), backbones.begin(), backbones.end());
                        for (Term* m : mss) asms.push_back(m);
                        asms.push_back(p);
                        LBool mr = s.check_sat_assuming(asms);
                        if (mr == LBool::SAT) {
                            accept_sat_model(out_extra_added);
                            if (out_extra_added) break;
                            mss.insert(p);
                            if (pi < ps.size()) {
                                std::vector<Term*> rem_ps(ps.begin() + static_cast<ptrdiff_t>(pi), ps.end());
                                auto rv = s.get_value(rem_ps);
                                for (size_t k = 0; k < rem_ps.size(); ++k) {
                                    if (rv[k].value == tt) mss.insert(rem_ps[k]);
                                }
                            }
                        } else if (mr == LBool::UNSAT) {
                            auto uc = s.get_unsat_assumptions();
                            std::unordered_set<Term*, TermPtrHash, TermPtrEq> resolved;
                            for (Term* f : uc) {
                                auto bit = bb2core.find(f);
                                if (bit != bb2core.end()) {
                                    for (Term* bc : bit->second) resolved.insert(bc);
                                } else {
                                    resolved.insert(f);
                                }
                            }
                            std::vector<Term*> rc(resolved.begin(), resolved.end());
                            if (!rc.empty()) {
                                add_core(rc);
                                Term* neg_p = th.mk_not(p);
                                backbones.push_back(neg_p);
                                std::vector<Term*> rest;
                                for (Term* x : rc) {
                                    if (x != p) {
                                        rest.push_back(x);
                                        ++mss_hits[x];
                                    }
                                }
                                bb2core[neg_p] = std::move(rest);
                            }
                        }
                    }

                    // Plateau rotation: temporarily drop highest-contention MSS member.
                    if (!out_extra_added && probes < kMaxProbes && !ps.empty()) {
                        Term* hot = nullptr;
                        uint32_t best_h = 1;
                        for (const auto& [m, h] : mss_hits) {
                            if (h > best_h) { best_h = h; hot = m; }
                        }
                        if (hot) {
                            mss.erase(hot);
                            for (Term* p : ps) {
                                if (mss.count(p) || probes >= kMaxProbes) continue;
                                ++probes;
                                std::vector<Term*> asms;
                                asms.reserve(mss.size() + 1);
                                for (Term* m : mss) asms.push_back(m);
                                asms.push_back(p);
                                if (s.check_sat_assuming(asms) == LBool::SAT) {
                                    accept_sat_model(out_extra_added);
                                    break;
                                }
                            }
                        }
                    }
                    break;
                } else {
                    break;
                }
            }

            std::sort(found_cores.begin(), found_cores.end(),
                      [](const auto& a, const auto& b) { return a.size() < b.size(); });
            std::vector<WeightedSmtCore> out;
            for (auto& c : found_cores) {
                if (c.empty()) {
                    out.clear();
                    out.push_back({{}, Rational::zero()});
                    return out;
                }
                Rational w = rem_w[c[0]];
                for (size_t i = 1; i < c.size(); ++i) {
                    if (rem_w[c[i]] < w) w = rem_w[c[i]];
                }
                if (w.is_zero()) continue;
                for (Term* t : c) rem_w[t] = rem_w[t].sub(w);
                out.push_back({std::move(c), w});
            }
            return out;
        };

        // LNS neighborhood climb on SMT solver (hardens satisfied softs, probes violated ones).
        auto run_smt_lns = [&](std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq>& sat_vals,
                               bool& extra_added) {
            extra_added = false;
            if (!cfg.enable_lns || !have_model || best_lb() >= upper || active.empty()) return;
            std::vector<Term*> hardened;
            std::vector<Term*> violated;
            for (const auto& a : active) {
                auto it = sat_vals.find(a.lit);
                if (it != sat_vals.end() && it->second) hardened.push_back(a.lit);
                else violated.push_back(a.lit);
            }
            std::shuffle(violated.begin(), violated.end(), rng);
            size_t cap = std::min<size_t>(violated.size(), 12);
            Term* tt = th.true_term();
            for (size_t pi = 0; pi < cap; ++pi) {
                Term* cand = violated[pi];
                hardened.push_back(cand);
                LBool r = s.check_sat_assuming(hardened);
                if (r == LBool::SAT) {
                    accept_sat_model(extra_added);
                    if (extra_added) break;
                    // Refresh snapshot while solver model is live SAT.
                    std::vector<Term*> all_lits;
                    all_lits.reserve(active.size());
                    for (const auto& a : active) all_lits.push_back(a.lit);
                    auto vals = s.get_value(all_lits);
                    for (size_t k = 0; k < all_lits.size(); ++k) {
                        sat_vals[all_lits[k]] = (vals[k].value == tt);
                    }
                    if (best_lb() >= upper) break;
                } else {
                    hardened.pop_back();
                    if (r == LBool::UNSAT) hardened.push_back(th.mk_not(cand));
                }
            }
            harden();
        };

        // Binary core resolution helper.
        auto bin_resolve = [&](const std::vector<Term*>& core_lits, std::vector<Term*>& out_us) {
            std::vector<Term*> q = core_lits;
            out_us.clear();
            for (size_t i = 0; i + 1 < q.size(); i += 2) {
                Term* a = q[i];
                Term* b = q[i + 1];
                Term* u = mk_fresh_bool(th, "@bin_u_", aux_ctr);
                Term* v = mk_fresh_bool(th, "@bin_v_", aux_ctr);
                s.assert_term(th.mk_implies(u, th.mk_or(std::vector<Term*>{a, b})));
                s.assert_term(th.mk_implies(v, a));
                s.assert_term(th.mk_implies(v, b));
                s.assert_term(th.mk_or(std::vector<Term*>{th.mk_not(a), th.mk_not(b), v}));
                out_us.push_back(u);
                q.push_back(v);
            }
            if (!q.empty()) {
                s.assert_term(th.mk_not(q.back()));
            }
        };

        // RC2 core exhaustion helper.
        auto exhaust_totalizer = [&](Totalizer* tot, const Rational& w_min, size_t& k_idx, bool& extra_added) -> bool {
            extra_added = false;
            while (k_idx < tot->size()) {
                Term* neg_ok = th.mk_not(tot->output(k_idx));
                Term* arr[1] = {neg_ok};
                LBool er = s.check_sat_assuming(arr);
                if (er == LBool::UNSAT) {
                    core_lower = core_lower.add(w_min);
                    ++k_idx;
                    if (have_model && best_lb() >= upper) return true;
                } else if (er == LBool::SAT) {
                    accept_sat_model(extra_added);
                    if (extra_added) return true;
                    if (have_model && best_lb() >= upper) return true;
                    break;
                } else {
                    break;
                }
            }
            return false;
        };

        Rational cur_weight = Rational::zero();
        bool stratified = max_weight_below(active, false, Rational::zero(), cur_weight);
        uint32_t lns_rounds = 0;

        while (!active.empty()) {
            harden();
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
                break;
            }
            if (active.empty()) break;

            if (stratified) {
                Rational min_w = min_weight_of(active);
                if (cur_weight < min_w) cur_weight = min_w;
            }

            std::vector<Term*> tier_assumps;
            tier_assumps.reserve(active.size());
            for (const auto& a : active) {
                if (!stratified || !(a.weight < cur_weight)) {
                    tier_assumps.push_back(a.lit);
                }
            }
            if (tier_assumps.empty()) {
                if (!max_weight_below(active, true, cur_weight, cur_weight)) {
                    stratified = false;
                }
                continue;
            }

            std::vector<WeightedSmtCore> batch_cores;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> blocked_lits;
            bool aborted = false;
            bool did_cs_pivot = false;

            while (true) {
                std::vector<Term*> assumps;
                assumps.reserve(tier_assumps.size());
                for (Term* t : tier_assumps) {
                    if (!blocked_lits.count(t)) assumps.push_back(t);
                }
                if (assumps.empty()) break;

                LBool r = s.check_sat_assuming(assumps);
                if (r == LBool::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.lower = OptValue::from_rational(best_lb());
                    res.upper = OptValue::from_rational(upper);
                    res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    return res;
                }
                if (r == LBool::SAT) {
                    const bool all_active_assumed = (assumps.size() == active.size());
                    bool extra = false;
                    const Rational* clamp_ptr = all_active_assumed ? &core_lower : nullptr;
                    accept_sat_model(extra, clamp_ptr);
                    if (extra) {
                        batch_cores.clear();
                        break;
                    }
                    // Snapshot active literal valuations BEFORE harden() asserts into `s`.
                    std::unordered_map<Term*, bool, TermPtrHash, TermPtrEq> active_sat_vals;
                    if (batch_cores.empty() && !all_active_assumed &&
                        ((cfg.enable_lns && lns_rounds < 3) ||
                         (is_pd && !cfg.incremental && !cfg.on_model))) {
                        std::vector<Term*> alits;
                        alits.reserve(active.size());
                        for (const auto& a : active) alits.push_back(a.lit);
                        auto avals = s.get_value(alits);
                        Term* tt = th.true_term();
                        active_sat_vals.reserve(alits.size() * 2 + 1);
                        for (size_t i = 0; i < alits.size(); ++i) {
                            active_sat_vals[alits[i]] = (avals[i].value == tt);
                        }
                    }
                    harden();
                    if (have_model && best_lb() >= upper) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        aborted = true;
                        break;
                    }
                    if (cfg.enable_lns && lns_rounds < 3 && batch_cores.empty() && !all_active_assumed) {
                        ++lns_rounds;
                        bool lextra = false;
                        run_smt_lns(active_sat_vals, lextra);
                        if (lextra) break;
                        if (have_model && best_lb() >= upper) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::from_rational(upper);
                            res.upper = OptValue::from_rational(upper);
                            aborted = true;
                            break;
                        }
                    }
                    if (batch_cores.empty()) {
                        if (all_active_assumed) {
                            const Rational opt_c = (core_lower < upper) ? core_lower : upper;
                            res.status = LBool::SAT;
                            res.lower = OptValue::from_rational(opt_c);
                            res.upper = OptValue::from_rational(opt_c);
                            aborted = true;
                            break;
                        }
                        // Primal-dual correction-set pivoting (`pd-maxres`).
                        if (is_pd && !cfg.incremental && !cfg.on_model) {
                            std::vector<size_t> cs_idxs;
                            Rational cs_sum = Rational::zero();
                            for (size_t i = 0; i < active.size(); ++i) {
                                auto it = active_sat_vals.find(active[i].lit);
                                if (it == active_sat_vals.end() || !it->second) {
                                    cs_idxs.push_back(i);
                                    cs_sum = cs_sum.add(active[i].weight);
                                }
                            }
                            if (cs_idxs.empty()) {
                                res.status = LBool::SAT;
                                res.lower = OptValue::from_rational(upper);
                                res.upper = OptValue::from_rational(upper);
                                aborted = true;
                                break;
                            }
                            if (cs_idxs.size() <= 10 && core_lower.add(cs_sum) >= upper) {
                                Rational w_min = active[cs_idxs[0]].weight;
                                std::vector<Term*> cs_lits;
                                cs_lits.reserve(cs_idxs.size());
                                for (size_t ci : cs_idxs) {
                                    if (active[ci].weight < w_min) w_min = active[ci].weight;
                                    cs_lits.push_back(active[ci].lit);
                                }
                                for (size_t ci : cs_idxs) {
                                    active[ci].weight = active[ci].weight.sub(w_min);
                                }
                                std::sort(cs_idxs.begin(), cs_idxs.end(), std::greater<size_t>());
                                for (size_t ci : cs_idxs) {
                                    if (active[ci].weight.is_zero()) {
                                        active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                                    }
                                }
                                s.assert_term(cs_lits.size() == 1 ? cs_lits[0] : th.mk_or(cs_lits));
                                cs_blocked = true;
                                Term* prev_or = cs_lits[0];
                                for (size_t j = 1; j < cs_lits.size(); ++j) {
                                    Term* aj = mk_fresh_bool(th, "@pd_a_", aux_ctr);
                                    s.assert_term(th.mk_implies(aj, cs_lits[j]));
                                    s.assert_term(th.mk_implies(aj, prev_or));
                                    s.assert_term(th.mk_or(std::vector<Term*>{
                                        th.mk_not(cs_lits[j]), th.mk_not(prev_or), aj}));
                                    active.push_back({aj, w_min, nullptr, 0});
                                    if (j + 1 < cs_lits.size()) {
                                        Term* next_or = mk_fresh_bool(th, "@pd_d_", aux_ctr);
                                        Term* disj = th.mk_or(std::vector<Term*>{prev_or, cs_lits[j]});
                                        s.assert_term(th.mk_implies(next_or, disj));
                                        s.assert_term(th.mk_implies(prev_or, next_or));
                                        s.assert_term(th.mk_implies(cs_lits[j], next_or));
                                        prev_or = next_or;
                                    }
                                }
                                did_cs_pivot = true;
                                break;
                            }
                        }
                        Rational next_w;
                        if (max_weight_below(active, true, cur_weight, next_w)) {
                            cur_weight = next_w;
                        } else {
                            res.status = LBool::SAT;
                            res.lower = OptValue::from_rational(upper);
                            res.upper = OptValue::from_rational(upper);
                            aborted = true;
                        }
                    }
                    break;
                }

                // UNSAT: extract core.
                std::vector<Term*> core = s.get_unsat_assumptions();
                if (core.empty()) {
                    if (cs_blocked && have_model) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        aborted = true;
                        break;
                    }
                    res.status = LBool::UNSAT;
                    return res;
                }

                if (cfg.enable_core_rotate && !is_maxresw && batch_cores.empty() &&
                    !cfg.incremental && !cfg.on_model) {
                    bool extra = false;
                    batch_cores = collect_rotated_cores(tier_assumps, std::move(core), extra);
                    if (extra) { batch_cores.clear(); break; }
                    if (have_model && best_lb() >= upper) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        aborted = true;
                    }
                    break;
                }

                bool extra = false;
                if (core.size() > 2 && core.size() <= 12) {
                    core = trim_core(std::move(core), extra);
                    if (extra) { batch_cores.clear(); break; }
                }
                if (have_model && best_lb() >= upper) {
                    res.status = LBool::SAT;
                    res.lower = OptValue::from_rational(upper);
                    res.upper = OptValue::from_rational(upper);
                    aborted = true;
                    break;
                }
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
                std::vector<Term*> dedup;
                for (Term* ct : core) {
                    if (seen.insert(ct).second) {
                        dedup.push_back(ct);
                        blocked_lits.insert(ct);
                    }
                }
                batch_cores.push_back({std::move(dedup), Rational::zero()});
                if (batch_cores.size() >= 64) break;
            }

            if (aborted && res.status == LBool::SAT) break;
            if (did_cs_pivot || batch_cores.empty()) continue;

            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> lit_to_idx;
            auto rebuild_map = [&]() {
                lit_to_idx.clear();
                lit_to_idx.reserve(active.size() * 2 + 1);
                for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;
            };
            rebuild_map();

            for (const auto& wc : batch_cores) {
                if (wc.lits.empty()) {
                    if (cs_blocked && have_model) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        aborted = true;
                        break;
                    }
                    res.status = LBool::UNSAT;
                    return res;
                }
                std::vector<size_t> core_idxs;
                core_idxs.reserve(wc.lits.size());
                for (Term* ct : wc.lits) {
                    auto it = lit_to_idx.find(ct);
                    if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
                }
                if (core_idxs.empty()) continue;

                if (core_idxs.size() == 1) {
                    size_t ci = core_idxs[0];
                    Rational w_use = wc.weight.signum() > 0 ? std::min(wc.weight, active[ci].weight) : active[ci].weight;
                    Totalizer* old_tot = active[ci].tot;
                    size_t old_idx = active[ci].out_idx;
                    core_lower = core_lower.add(w_use);
                    active[ci].weight = active[ci].weight.sub(w_use);
                    if (active[ci].weight.is_zero()) {
                        active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                    }
                    if (old_tot && old_idx + 1 < old_tot->size()) {
                        size_t next_idx = old_idx + 1;
                        Term* relaxed = th.mk_not(old_tot->output(next_idx));
                        bool merged = false;
                        for (auto& a : active) {
                            if (a.lit == relaxed) { a.weight = a.weight.add(w_use); merged = true; break; }
                        }
                        if (!merged) active.push_back({relaxed, w_use, old_tot, next_idx});
                    }
                    rebuild_map();
                    continue;
                }

                // Weighted MaxRes (`maxresw`).
                if (is_maxresw) {
                    std::sort(core_idxs.begin(), core_idxs.end(), [&](size_t a, size_t b) {
                        return active[a].weight > active[b].weight;
                    });
                    std::vector<std::pair<Term*, Rational>> ws;
                    ws.reserve(core_idxs.size());
                    for (size_t ci : core_idxs) ws.emplace_back(active[ci].lit, active[ci].weight);
                    std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
                    for (size_t ci : core_idxs) active.erase(active.begin() + static_cast<ptrdiff_t>(ci));

                    Term* cur_s = ws[0].first;
                    Rational cur_w = ws[0].second;
                    for (size_t j = 1; j < ws.size(); ++j) {
                        Term* nxt_s = ws[j].first;
                        Rational nxt_w = ws[j].second;
                        if (cur_w > nxt_w) {
                            active.push_back({cur_s, cur_w.sub(nxt_w), nullptr, 0});
                        }
                        Term* a = mk_fresh_bool(th, "@mrw_a_", aux_ctr);
                        Term* c = mk_fresh_bool(th, "@mrw_c_", aux_ctr);
                        s.assert_term(th.mk_implies(a, th.mk_or(std::vector<Term*>{cur_s, nxt_s})));
                        s.assert_term(th.mk_implies(c, cur_s));
                        s.assert_term(th.mk_implies(c, nxt_s));
                        s.assert_term(th.mk_or(std::vector<Term*>{th.mk_not(cur_s), th.mk_not(nxt_s), c}));
                        active.push_back({a, nxt_w, nullptr, 0});
                        cur_s = c;
                        cur_w = nxt_w;
                    }
                    s.assert_term(th.mk_not(cur_s));
                    core_lower = core_lower.add(cur_w);
                    rebuild_map();
                    continue;
                }

                Rational w_min = active[core_idxs[0]].weight;
                for (size_t i = 1; i < core_idxs.size(); ++i) {
                    if (active[core_idxs[i]].weight < w_min) w_min = active[core_idxs[i]].weight;
                }
                if (wc.weight.signum() > 0 && wc.weight < w_min) w_min = wc.weight;
                if (w_min.is_zero()) continue;

                core_lower = core_lower.add(w_min);

                struct CoreItem {
                    Term* lit;
                    Totalizer* tot;
                    size_t out_idx;
                };
                std::vector<CoreItem> items;
                items.reserve(core_idxs.size());
                for (size_t ci : core_idxs) {
                    items.push_back({active[ci].lit, active[ci].tot, active[ci].out_idx});
                    active[ci].weight = active[ci].weight.sub(w_min);
                }

                std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
                for (size_t ci : core_idxs) {
                    if (active[ci].weight.is_zero()) {
                        active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                    }
                }

                if (is_rc2 || is_rc2bin) {
                    for (const auto& ci : items) {
                        if (ci.tot && ci.out_idx + 1 < ci.tot->size()) {
                            size_t next_idx = ci.out_idx + 1;
                            Term* relaxed = th.mk_not(ci.tot->output(next_idx));
                            bool merged = false;
                            for (auto& a : active) {
                                if (a.lit == relaxed) { a.weight = a.weight.add(w_min); merged = true; break; }
                            }
                            if (!merged) active.push_back({relaxed, w_min, ci.tot, next_idx});
                        }
                    }
                    if (is_rc2) {
                        std::vector<Term*> violated;
                        violated.reserve(items.size());
                        for (const auto& ci : items) violated.push_back(th.mk_not(ci.lit));
                        auto tot = std::make_unique<Totalizer>(s, violated, aux_ctr);
                        Totalizer* raw_tot = tot.get();
                        totalizers.push_back(std::move(tot));
                        size_t k_idx = 1;
                        bool extra = false;
                        if (exhaust_totalizer(raw_tot, w_min, k_idx, extra) && !extra &&
                            have_model && best_lb() >= upper) {
                            res.status = LBool::SAT;
                            res.lower = OptValue::from_rational(upper);
                            res.upper = OptValue::from_rational(upper);
                            aborted = true;
                            break;
                        }
                        if (k_idx < raw_tot->size()) {
                            Term* next_assump = th.mk_not(raw_tot->output(k_idx));
                            active.push_back({next_assump, w_min, raw_tot, k_idx});
                        }
                    } else {
                        std::vector<Term*> clits;
                        clits.reserve(items.size());
                        for (const auto& ci : items) clits.push_back(ci.lit);
                        std::vector<Term*> us;
                        bin_resolve(clits, us);
                        if (us.size() <= 15) {
                            for (Term* u : us) active.push_back({u, w_min, nullptr, 0});
                        } else {
                            std::vector<Term*> violated;
                            violated.reserve(us.size());
                            for (Term* u : us) violated.push_back(th.mk_not(u));
                            auto tot = std::make_unique<Totalizer>(s, violated, aux_ctr);
                            Totalizer* raw_tot = tot.get();
                            totalizers.push_back(std::move(tot));
                            size_t k_idx = 0;
                            bool extra = false;
                            if (exhaust_totalizer(raw_tot, w_min, k_idx, extra) && !extra &&
                                have_model && best_lb() >= upper) {
                                res.status = LBool::SAT;
                                res.lower = OptValue::from_rational(upper);
                                res.upper = OptValue::from_rational(upper);
                                aborted = true;
                                break;
                            }
                            if (k_idx < raw_tot->size()) {
                                Term* next_assump = th.mk_not(raw_tot->output(k_idx));
                                active.push_back({next_assump, w_min, raw_tot, k_idx});
                            }
                        }
                    }
                } else if (is_maxres_bin) {
                    std::vector<Term*> clits;
                    clits.reserve(items.size());
                    for (const auto& ci : items) clits.push_back(ci.lit);
                    std::vector<Term*> us;
                    bin_resolve(clits, us);
                    for (Term* u : us) active.push_back({u, w_min, nullptr, 0});
                } else {
                    // Narodytska & Bacchus 2014 compensation clauses.
                    Term* prev_q = items[0].lit;
                    for (size_t j = 1; j < items.size(); ++j) {
                        Term* dj = mk_fresh_bool(th, "@maxres_d_", aux_ctr);
                        s.assert_term(th.mk_implies(dj, th.mk_or(std::vector<Term*>{items[j].lit, prev_q})));
                        active.push_back({dj, w_min, nullptr, 0});
                        if (j + 1 < items.size()) {
                            Term* next_q = mk_fresh_bool(th, "@maxres_q_", aux_ctr);
                            s.assert_term(th.mk_implies(next_q, prev_q));
                            s.assert_term(th.mk_implies(next_q, items[j].lit));
                            s.assert_term(th.mk_or(std::vector<Term*>{
                                th.mk_not(prev_q), th.mk_not(items[j].lit), next_q}));
                            prev_q = next_q;
                        }
                    }
                }
                rebuild_map();
            }
            if (aborted && res.status == LBool::SAT) break;
        }

        if (res.status != LBool::SAT && res.status != LBool::UNSAT) {
            if (have_model && best_lb() >= upper) {
                res.status = LBool::SAT;
                res.lower = OptValue::from_rational(upper);
                res.upper = OptValue::from_rational(upper);
            } else if (active.empty()) {
                while (true) {
                    LBool fr = s.check_sat();
                    if (fr == LBool::SAT) {
                        Rational cur = eval_penalty(s, softs, &orig_sels);
                        if (core_lower < cur) cur = core_lower;
                        capture_solver_model(s, res.const_model, res.model_string,
                                             res.func_interps, res.sort_universes, res.div_zero_interps,
                                             res.fp_partial_interps, res.unmaterialized_strings);
                        bool extra = false;
                        fire_on_model(s, cfg, res, extra, &persisted_extra);
                        if (extra) continue;
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(cur);
                        res.upper = OptValue::from_rational(cur);
                        break;
                    }
                    if (fr == LBool::UNSAT && cs_blocked && have_model) {
                        res.status = LBool::SAT;
                        res.lower = OptValue::from_rational(upper);
                        res.upper = OptValue::from_rational(upper);
                        break;
                    }
                    res.status = fr;
                    if (fr == LBool::UNKNOWN) {
                        res.lower = OptValue::from_rational(best_lb());
                        res.upper = OptValue::from_rational(upper);
                        res.reason_unknown = opt_reason_to_string(s.reason_unknown());
                    }
                    break;
                }
            } else if (res.status == LBool::UNKNOWN) {
                res.lower = OptValue::from_rational(best_lb());
                res.upper = OptValue::from_rational(upper);
            }
        }
    }

    persist_extra_hard(s, persisted_extra);
    if (commit_optimal && res.status == LBool::SAT) {
        assert_soft_cost_le(s, softs, res.upper.finite, use_bv_cost, use_pb_cost);
    }
    return res;
}

MaxSmtResult solve_engine(HelixSolver& s,
                          const std::vector<SoftConstraint>& softs,
                          std::string_view engine,
                          bool commit_optimal,
                          const MaxSmtConfig& cfg,
                          bool use_bv_cost,
                          bool use_pb_cost) {
    if (engine == "linear") return solve_linear(s, softs, commit_optimal, cfg, use_bv_cost, use_pb_cost);
    return solve_core_guided(s, softs, engine, commit_optimal, cfg, use_bv_cost, use_pb_cost);
}

// Lexicographic decomposition (maxlex): when a weight tier strictly dominates the sum
// of all strictly lower tiers, solve higher tiers first and commit their exact optimal cost.
bool try_solve_maxlex(HelixSolver& s,
                      const std::vector<SoftConstraint>& softs,
                      std::string_view engine,
                      const MaxSmtConfig& cfg,
                      bool use_bv_cost,
                      bool use_pb_cost,
                      MaxSmtResult& out) {
    if (softs.size() < 2 || cfg.incremental || cfg.on_model) return false;
    std::vector<Rational> weights;
    weights.reserve(softs.size());
    for (const auto& sc : softs) weights.push_back(sc.weight);
    std::sort(weights.begin(), weights.end(), std::greater<Rational>());
    weights.erase(std::unique(weights.begin(), weights.end()), weights.end());
    if (weights.size() < 2) return false;

    std::vector<Rational> tier_sum(weights.size(), Rational::zero());
    for (const auto& sc : softs) {
        for (size_t t = 0; t < weights.size(); ++t) {
            if (sc.weight == weights[t]) {
                tier_sum[t] = tier_sum[t].add(sc.weight);
                break;
            }
        }
    }
    std::vector<Rational> suffix(weights.size(), Rational::zero());
    for (size_t t = weights.size(); t-- > 1;) {
        suffix[t - 1] = suffix[t].add(tier_sum[t]);
    }

    std::vector<std::vector<SoftConstraint>> blocks;
    std::vector<SoftConstraint> cur_block;
    bool cur_all_int = true;
    BigInt cur_gcd(0);
    bool cur_single_tier = true;
    for (size_t t = 0; t < weights.size(); ++t) {
        if (!cur_block.empty()) cur_single_tier = false;
        if (weights[t].is_integral()) {
            BigInt wi = weights[t].numerator().abs();
            cur_gcd = cur_gcd.is_zero() ? wi : BigInt::gcd(cur_gcd, wi);
        } else {
            cur_all_int = false;
        }
        for (const auto& sc : softs) {
            if (sc.weight == weights[t]) cur_block.push_back(sc);
        }
        bool can_split = false;
        if (t + 1 < weights.size()) {
            if (cur_single_tier) {
                can_split = (weights[t] > suffix[t]);
            } else if (cur_all_int && !cur_gcd.is_zero()) {
                can_split = (Rational::value_of(cur_gcd) > suffix[t]);
            }
        }
        if (can_split) {
            blocks.push_back(std::move(cur_block));
            cur_block.clear();
            cur_all_int = true;
            cur_gcd = BigInt(0);
            cur_single_tier = true;
        }
    }
    if (blocks.empty()) return false;
    if (!cur_block.empty()) blocks.push_back(std::move(cur_block));

    Rational total_cost = Rational::zero();
    ScopedPop sc(s);
    MaxSmtConfig sub_cfg = cfg;
    sub_cfg.maxlex_enable = false;
    sub_cfg.preserve_clauses = false;
    for (size_t b = 0; b < blocks.size(); ++b) {
        bool is_last = (b + 1 == blocks.size());
        MaxSmtResult br = solve_engine(s, blocks[b], engine, false, sub_cfg, use_bv_cost, use_pb_cost);
        if (br.status == LBool::UNSAT) {
            out = br;
            return true;
        }
        if (br.status == LBool::UNKNOWN) {
            Rational lo_add = br.lower.is_finite() ? br.lower.finite : Rational::zero();
            Rational rem_sum = Rational::zero();
            if (br.upper.is_finite()) {
                rem_sum = br.upper.finite;
            } else {
                for (const auto& sc_item : blocks[b]) rem_sum = rem_sum.add(sc_item.weight);
            }
            for (size_t nb = b + 1; nb < blocks.size(); ++nb) {
                for (const auto& sc_item : blocks[nb]) rem_sum = rem_sum.add(sc_item.weight);
            }
            out.status = LBool::UNKNOWN;
            out.reason_unknown = std::move(br.reason_unknown);
            out.lower = OptValue::from_rational(total_cost.add(lo_add));
            out.upper = OptValue::from_rational(total_cost.add(rem_sum));
            if (!br.const_model.empty() || !br.model_string.empty()) {
                out.const_model = std::move(br.const_model);
                out.model_string = std::move(br.model_string);
                out.func_interps = std::move(br.func_interps);
                out.sort_universes = std::move(br.sort_universes);
                out.div_zero_interps = std::move(br.div_zero_interps);
                out.fp_partial_interps = std::move(br.fp_partial_interps);
                out.unmaterialized_strings = std::move(br.unmaterialized_strings);
            }
            return true;
        }
        if (!is_last) {
            Rational block_sum = Rational::zero();
            for (const auto& sc_item : blocks[b]) block_sum = block_sum.add(sc_item.weight);
            if (br.upper.finite < block_sum) {
                assert_soft_cost_le(s, blocks[b], br.upper.finite, use_bv_cost, use_pb_cost);
            }
        }
        total_cost = total_cost.add(br.upper.finite);
        out.const_model = std::move(br.const_model);
        out.model_string = std::move(br.model_string);
        out.func_interps = std::move(br.func_interps);
        out.sort_universes = std::move(br.sort_universes);
        out.div_zero_interps = std::move(br.div_zero_interps);
        out.fp_partial_interps = std::move(br.fp_partial_interps);
        out.unmaterialized_strings = std::move(br.unmaterialized_strings);
    }
    out.status = LBool::SAT;
    out.lower = OptValue::from_rational(total_cost);
    out.upper = OptValue::from_rational(total_cost);
    return true;
}

} // namespace

MaxSmtResult solve_maxsmt(HelixSolver& base_solver,
                          const std::vector<SoftConstraint>& raw_softs,
                          std::string_view engine,
                          bool commit_optimal,
                          const OptValue* max_cost_bound,
                          const MaxSmtConfig& cfg) {
    auto hard_asserts = base_solver.get_assertions();
    bool pure_prop = is_pure_propositional_problem(hard_asserts, raw_softs);
    bool use_bv_cost = !pure_prop && terms_use_bv_cost(base_solver.theory(), hard_asserts, raw_softs);
    bool use_pb_cost = pure_prop;

    // Fast path: route pure propositional / PB MaxSAT directly to external SAT backend (CaDiCaL/Kissat/CMS)!
    if (cfg.enable_sat && cfg.rlimit == 0 && pure_prop && !raw_softs.empty()) {
        std::vector<Term*> eff_hard = hard_asserts;
        if (max_cost_bound && max_cost_bound->is_finite()) {
            eff_hard.push_back(build_pb_cost_bound(base_solver.theory(), raw_softs, max_cost_bound->finite, false));
        }
        bool fallback_to_smt = false;
        std::vector<Term*> extra_hard;
        MaxSmtResult sr = solve_sat_maxsmt(base_solver.theory(), eff_hard, raw_softs, engine, cfg,
                                           fallback_to_smt, extra_hard);
        if (!fallback_to_smt) {
            persist_extra_hard(base_solver, extra_hard);
            if (commit_optimal && sr.status == LBool::SAT) {
                assert_soft_cost_le(base_solver, raw_softs, sr.upper.finite, false, true);
            }
            return sr;
        }
        // Callback injected a non-propositional constraint; apply all drained extra constraints to base_solver and fall through.
        persist_extra_hard(base_solver, extra_hard);
        hard_asserts = base_solver.get_assertions();
        pure_prop = is_pure_propositional_problem(hard_asserts, raw_softs);
        use_bv_cost = !pure_prop && terms_use_bv_cost(base_solver.theory(), hard_asserts, raw_softs);
        use_pb_cost = pure_prop;
    }

    Rational base_cost = Rational::zero();
    auto softs = merge_softs(base_solver.theory(), raw_softs, cfg.elim_01 && !cfg.incremental && !cfg.on_model, base_cost);
    if (cfg.elim_01 && !cfg.incremental && !cfg.on_model && engine != "linear") {
        preprocess_smt_mutexes(base_solver, softs, base_cost);
    }

    auto finish = [&](MaxSmtResult res) {
        if (res.status == LBool::SAT) {
            res.lower = OptValue::from_rational(res.lower.finite.add(base_cost));
            res.upper = OptValue::from_rational(res.upper.finite.add(base_cost));
            if (commit_optimal) {
                assert_soft_cost_le(base_solver, raw_softs, res.upper.finite, use_bv_cost, use_pb_cost);
            }
        } else if (res.status == LBool::UNKNOWN && !base_cost.is_zero()) {
            if (res.lower.is_finite()) res.lower = OptValue::from_rational(res.lower.finite.add(base_cost));
            if (res.upper.is_finite()) res.upper = OptValue::from_rational(res.upper.finite.add(base_cost));
        }
        return res;
    };

    if (softs.empty()) {
        MaxSmtResult res;
        while (true) {
            LBool r = base_solver.check_sat();
            res.status = r;
            if (r == LBool::SAT) {
                res.lower = OptValue::zero();
                res.upper = OptValue::zero();
                capture_solver_model(base_solver, res.const_model, res.model_string,
                                     res.func_interps, res.sort_universes, res.div_zero_interps,
                                     res.fp_partial_interps, res.unmaterialized_strings);
                bool extra = false;
                fire_on_model(base_solver, cfg, res, extra);
                if (extra) continue;
            } else if (r == LBool::UNKNOWN) {
                res.reason_unknown = opt_reason_to_string(base_solver.reason_unknown());
            }
            break;
        }
        return finish(std::move(res));
    }

    if (max_cost_bound && max_cost_bound->is_finite()) {
        ScopedPop sc(base_solver);
        assert_soft_cost_le(base_solver, raw_softs, max_cost_bound->finite, use_bv_cost, use_pb_cost);
        MaxSmtResult r;
        if (cfg.maxlex_enable && try_solve_maxlex(base_solver, softs, engine, cfg, use_bv_cost, use_pb_cost, r)) {
            return finish(std::move(r));
        }
        return finish(solve_engine(base_solver, softs, engine, false, cfg, use_bv_cost, use_pb_cost));
    }

    MaxSmtResult r;
    if (cfg.maxlex_enable && try_solve_maxlex(base_solver, softs, engine, cfg, use_bv_cost, use_pb_cost, r)) {
        return finish(std::move(r));
    }
    return finish(solve_engine(base_solver, softs, engine, false, cfg, use_bv_cost, use_pb_cost));
}


} // namespace helix::opt
