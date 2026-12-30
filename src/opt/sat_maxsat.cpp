#include "opt/sat_maxsat.hpp"
#include "opt/lp_relaxation.hpp"
#include "opt/sat_cnf_encoder.hpp"
#include "logic/exceptions.hpp"
#include "sat/sat_solver_factory.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <chrono>
#include <memory>
#include <random>
#include <unordered_map>
#include <unordered_set>

namespace helix::opt {

using namespace sat_detail;

MaxSmtResult solve_sat_maxsmt(Theory& th,
                              std::span<Term* const> hard_constraints,
                              const std::vector<SoftConstraint>& raw_softs,
                              std::string_view engine,
                              const MaxSmtConfig& cfg,
                              bool& out_fallback_to_smt,
                              std::vector<Term*>& out_extra_hard) {
    out_fallback_to_smt = false;
    out_extra_hard.clear();
    MaxSmtResult res;

    NullLogger nlog;
    auto sat = make_sat_solver(cfg.sat_solver, th, nlog);
    sat->set_profile(cfg.sat_profile);
    DeadlineState dl(cfg.timeout_ms);
    if (cfg.timeout_ms > 0) sat->set_terminate(&dl, DeadlineState::terminate_cb);

    SatCnfEncoder enc(th, *sat, cfg.enable_sls);
    for (Term* hf : hard_constraints) {
        enc.assert_formula(hf);
    }

    // Encode all original soft constraints as exact bidirectional Tseitin literals.
    std::vector<std::pair<int32_t, Rational>> orig_lits;
    orig_lits.reserve(raw_softs.size());
    for (const auto& sc : raw_softs) {
        if (sc.weight.is_zero()) continue;
        if (sc.weight.is_negative()) {
            throw SMTLIBException("Soft constraint weight must be non-negative");
        }
        orig_lits.emplace_back(enc.encode(sc.formula), sc.weight);
    }

    auto eval_assign_penalty = [&](const std::vector<int8_t>& assign) -> Rational {
        Rational cost = Rational::zero();
        for (const auto& [l, w] : orig_lits) {
            int32_t v = std::abs(l);
            bool sat_l = (v > 0 && static_cast<size_t>(v) < assign.size())
                ? ((l > 0) ? (assign[static_cast<size_t>(v)] > 0) : (assign[static_cast<size_t>(v)] < 0))
                : false;
            if (!sat_l) cost = cost.add(w);
        }
        return cost;
    };

    // elim_01: fold constants, merge duplicate literals, cancel complementary pairs (l, w1) + (-l, w2).
    Rational base_cost = Rational::zero();
    std::vector<SatActiveSoft> active;
    if (cfg.elim_01) {
        struct SignedW {
            int32_t var = 0;
            Rational pos_w = Rational::zero();
            Rational neg_w = Rational::zero();
        };
        std::vector<SignedW> entries;
        std::unordered_map<int32_t, size_t> vidx;
        for (const auto& [l, w] : orig_lits) {
            if (l == enc.true_lit()) continue;
            if (l == enc.false_lit()) {
                base_cost = base_cost.add(w);
                continue;
            }
            int32_t v = std::abs(l);
            bool neg = (l < 0);
            auto it = vidx.find(v);
            if (it == vidx.end()) {
                vidx.emplace(v, entries.size());
                SignedW sw;
                sw.var = v;
                if (neg) sw.neg_w = w;
                else sw.pos_w = w;
                entries.push_back(std::move(sw));
            } else {
                if (neg) entries[it->second].neg_w = entries[it->second].neg_w.add(w);
                else entries[it->second].pos_w = entries[it->second].pos_w.add(w);
            }
        }
        for (const auto& sw : entries) {
            if (sw.pos_w.is_zero() && sw.neg_w.is_zero()) continue;
            if (sw.pos_w.is_zero()) {
                active.push_back({-sw.var, sw.neg_w, nullptr, 0});
            } else if (sw.neg_w.is_zero()) {
                active.push_back({sw.var, sw.pos_w, nullptr, 0});
            } else if (sw.pos_w >= sw.neg_w) {
                base_cost = base_cost.add(sw.neg_w);
                Rational rem = sw.pos_w.sub(sw.neg_w);
                if (!rem.is_zero()) active.push_back({sw.var, rem, nullptr, 0});
            } else {
                base_cost = base_cost.add(sw.pos_w);
                Rational rem = sw.neg_w.sub(sw.pos_w);
                if (!rem.is_zero()) active.push_back({-sw.var, rem, nullptr, 0});
            }
        }
    } else {
        std::unordered_map<int32_t, size_t> lidx;
        for (const auto& [l, w] : orig_lits) {
            auto it = lidx.find(l);
            if (it == lidx.end()) {
                lidx.emplace(l, active.size());
                active.push_back({l, w, nullptr, 0});
            } else {
                active[it->second].weight = active[it->second].weight.add(w);
            }
        }
    }

    Rational core_lower = base_cost;
    Rational lp_lower = Rational::zero();
    auto best_lb = [&]() { return core_lower > lp_lower ? core_lower : lp_lower; };

    auto push_active = [&](int32_t lit, const Rational& w,
                           SatTotalizer* tot = nullptr, size_t out_idx = 0) {
        if (w.is_zero() || lit == enc.true_lit()) return;
        if (lit == enc.false_lit()) {
            core_lower = core_lower.add(w);
            return;
        }
        for (auto& a : active) {
            if (a.lit == lit) {
                a.weight = a.weight.add(w);
                if (!a.tot && tot) {
                    a.tot = tot;
                    a.out_idx = out_idx;
                }
                return;
            }
        }
        active.push_back({lit, w, tot, out_idx});
    };

    Rational total_orig_weight = Rational::zero();
    for (const auto& [_, w] : orig_lits) total_orig_weight = total_orig_weight.add(w);
    Rational upper = total_orig_weight;
    bool have_model = false;
    std::vector<int8_t> best_assign;
    OptModelSnapshot best_snap;
    bool cs_blocked = false;
    bool extra_hard_added = false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_hard(
        hard_constraints.begin(), hard_constraints.end());

    auto record_model = [&](const std::vector<int8_t>& assign, const Rational& cost) -> bool {
        if (have_model && !(cost < upper)) return false;
        upper = cost;
        have_model = true;
        best_assign = assign;
        best_snap = enc.extract_model(best_assign);
        if (cfg.on_model) {
            cfg.on_model(best_snap);
            if (cfg.drain_extra_hard) {
                auto extra = cfg.drain_extra_hard();
                bool added_new = false;
                bool non_prop = false;
                for (Term* ef : extra) {
                    if (!seen_hard.insert(ef).second) continue;
                    added_new = true;
                    out_extra_hard.push_back(ef);
                    if (!is_pure_prop_term(ef)) {
                        non_prop = true;
                    } else if (!non_prop) {
                        enc.assert_formula(ef);
                    }
                }
                if (non_prop) {
                    out_fallback_to_smt = true;
                    extra_hard_added = true;
                    return true;
                }
                if (added_new) {
                    extra_hard_added = true;
                    // Old model may violate newly injected constraint; reset upper bound.
                    have_model = false;
                    best_snap = OptModelSnapshot{};
                    upper = total_orig_weight;
                    lp_lower = Rational::zero();
                    return true;
                }
            }
        }
        return true;
    };

    auto finalize_sat = [&](const Rational& opt_cost) -> MaxSmtResult {
        res.status = LBool::SAT;
        res.lower = OptValue::from_rational(opt_cost);
        res.upper = OptValue::from_rational(opt_cost);
        res.const_model = std::move(best_snap.const_interps);
        res.model_string = std::move(best_snap.model_string);
        res.func_interps = std::move(best_snap.func_interps);
        res.sort_universes = std::move(best_snap.sort_universes);
        res.div_zero_interps = std::move(best_snap.div_zero_interps);
        res.fp_partial_interps = std::move(best_snap.fp_partial_interps);
        res.unmaterialized_strings = std::move(best_snap.unmaterialized_strings);
        return res;
    };

    auto finalize_unknown = [&]() -> MaxSmtResult {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = dl.timed_out ? "timeout" : "incomplete";
        res.lower = OptValue::from_rational(best_lb());
        res.upper = OptValue::from_rational(upper);
        if (have_model) {
            res.const_model = std::move(best_snap.const_interps);
            res.model_string = std::move(best_snap.model_string);
            res.func_interps = std::move(best_snap.func_interps);
            res.sort_universes = std::move(best_snap.sort_universes);
            res.div_zero_interps = std::move(best_snap.div_zero_interps);
            res.fp_partial_interps = std::move(best_snap.fp_partial_interps);
            res.unmaterialized_strings = std::move(best_snap.unmaterialized_strings);
        }
        return res;
    };

    // Handle trivial empty active set.
    if (active.empty()) {
        while (!dl.expired()) {
            int r = sat->solve();
            if (r == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                Rational c = eval_assign_penalty(a);
                extra_hard_added = false;
                record_model(a, c);
                if (out_fallback_to_smt) return res;
                if (extra_hard_added) continue;
                return finalize_sat(c);
            }
            if (r == SatSolver::UNSAT) {
                res.status = LBool::UNSAT;
                return res;
            }
            return finalize_unknown();
        }
        return finalize_unknown();
    }

    // 1. Generalized LP relaxation + rounding seed (skip if incremental/callbacks may add constraints).
    if (cfg.lp_relaxation && !cfg.incremental && !cfg.on_model && raw_softs.size() >= 2) {
        auto lp_res = compute_lp_relaxation(hard_constraints, raw_softs,
                                            cfg.lp_relaxation_rlimit, cfg.timeout_ms);
        if (lp_res.valid) {
            lp_lower = lp_res.lower;
            if (!lp_res.rounding.empty()) {
                for (const auto& [idx, val] : lp_res.rounding) {
                    if (val && idx < raw_softs.size()) {
                        sat->assume(enc.encode(raw_softs[idx].formula));
                    }
                }
                if (sat->solve() == SatSolver::SAT) {
                    auto a = enc.snapshot_sat_assign();
                    Rational c = eval_assign_penalty(a);
                    record_model(a, c);
                    if (out_fallback_to_smt) return res;
                    if (have_model && best_lb() >= upper) {
                        return finalize_sat(upper);
                    }
                }
            }
        }
    }

    // 2. Primal & dual mutex preprocessing (skip in incremental mode).
    if (cfg.elim_01 && !cfg.incremental && !cfg.on_model && engine != "linear") {
        preprocess_sat_mutexes(*sat, enc, active, core_lower, dl);
        if (have_model && best_lb() >= upper) {
            return finalize_sat(upper);
        }
    }

    // 3. Optional SLS initial upper-bound seeding.
    if (cfg.enable_sls && !dl.expired()) {
        std::vector<int8_t> sls_assign = best_assign;
        Rational sls_cost = Rational::zero();
        if (run_sat_sls(sat->num_vars(), enc.hard_clauses(), orig_lits, cfg.random_seed,
                        dl, sls_assign, sls_cost)) {
            record_model(sls_assign, sls_cost);
            if (out_fallback_to_smt) return res;
            if (have_model && best_lb() >= upper) {
                return finalize_sat(upper);
            }
        }
    }

    // Engine: "linear" (exact PB cost bound search directly on SatSolver).
    if (engine == "linear") {
        // Scale rational weights to exact BigInt for binary-adder PB cost bound.
        BigInt scale_lcm = BigInt::one();
        for (const auto& [_, w] : orig_lits) {
            BigInt d = w.denominator();
            BigInt g = BigInt::gcd(scale_lcm, d);
            scale_lcm = BigInt::smt_div(scale_lcm, g) * d;
        }
        std::vector<int32_t> viol_lits;
        std::vector<BigInt> scaled_w;
        BigInt total_w = BigInt::zero();
        viol_lits.reserve(orig_lits.size());
        scaled_w.reserve(orig_lits.size());
        for (const auto& [l, w] : orig_lits) {
            BigInt wi = w.mul(Rational::value_of(scale_lcm)).numerator();
            if (wi.signum() <= 0) continue;
            viol_lits.push_back(-l);
            scaled_w.push_back(wi);
            total_w += wi;
        }

        // When on_model is active, assume reified cost bounds rather than asserting them
        // permanently so dynamically injected hard constraints can backtrack to higher costs.
        int32_t cur_bound_lit = 0;
        while (true) {
            if (cur_bound_lit != 0) sat->assume(cur_bound_lit);
            int r = sat->solve();
            if (r == SatSolver::UNKNOWN) return finalize_unknown();
            if (r == SatSolver::UNSAT) {
                if (!have_model) {
                    res.status = LBool::UNSAT;
                    return res;
                }
                return finalize_sat(upper);
            }
            auto a = enc.snapshot_sat_assign();
            Rational cur = eval_assign_penalty(a);
            extra_hard_added = false;
            record_model(a, cur);
            if (out_fallback_to_smt) return res;
            if (extra_hard_added) {
                cur_bound_lit = 0;
                continue;
            }
            if (upper.is_zero() || (have_model && best_lb() >= upper)) {
                return finalize_sat(upper);
            }
            // Assert/assume scaled cost <= ceil(upper * scale_lcm) - 1.
            BigInt max_allowed = upper.mul(Rational::value_of(scale_lcm)).ceil().numerator() - BigInt::one();
            if (cfg.on_model) {
                cur_bound_lit = enc.encode_pb_le_bidir(viol_lits, scaled_w, max_allowed, total_w);
            } else {
                enc.assert_pb_le_top(viol_lits, scaled_w, max_allowed, total_w, false);
            }
        }
    }

    // Hardening helper: if core_lower + a.weight > upper, a MUST be TRUE in every model of cost <= upper.
    auto harden = [&]() {
        if (!have_model || cfg.incremental || cfg.on_model) return;
        size_t dst = 0;
        for (size_t i = 0; i < active.size(); ++i) {
            if (core_lower.add(active[i].weight) > upper) {
                sat->add_clause({active[i].lit});
            } else {
                if (dst != i) active[dst] = active[i];
                ++dst;
            }
        }
        active.resize(dst);
    };

    // LNS helper (phase saving + conflict-limited neighborhood climb).
    std::mt19937_64 lns_rng(cfg.random_seed == 0 ? 0x1a5c0deULL : static_cast<uint64_t>(cfg.random_seed));
    auto run_lns = [&]() {
        if (!cfg.enable_lns || !have_model || best_lb() >= upper || active.empty() || dl.expired()) return;
        // Apply phase saving from best model.
        int32_t nv = std::min<int32_t>(sat->num_vars(), static_cast<int32_t>(best_assign.size()) - 1);
        for (int32_t v = 1; v <= nv; ++v) {
            sat->set_phase(best_assign[static_cast<size_t>(v)] > 0 ? v : -v);
        }
        std::vector<int32_t> hardened;
        std::vector<int32_t> violated;
        hardened.reserve(active.size());
        violated.reserve(active.size());
        for (const auto& a : active) {
            int32_t v = std::abs(a.lit);
            bool is_t = (v > 0 && static_cast<size_t>(v) < best_assign.size())
                ? ((a.lit > 0) ? (best_assign[static_cast<size_t>(v)] > 0)
                               : (best_assign[static_cast<size_t>(v)] < 0))
                : false;
            if (is_t) hardened.push_back(a.lit);
            else violated.push_back(a.lit);
        }
        std::shuffle(violated.begin(), violated.end(), lns_rng);
        size_t limit_probes = std::min<size_t>(violated.size(), 24);
        for (size_t pi = 0; pi < limit_probes && !dl.expired(); ++pi) {
            int32_t cand = violated[pi];
            // Check if cand is already satisfied in updated best_assign.
            int32_t cv = std::abs(cand);
            if (cv > 0 && static_cast<size_t>(cv) < best_assign.size()) {
                bool is_t = (cand > 0) ? (best_assign[static_cast<size_t>(cv)] > 0)
                                       : (best_assign[static_cast<size_t>(cv)] < 0);
                if (is_t) {
                    hardened.push_back(cand);
                    continue;
                }
            }
            for (int32_t hl : hardened) sat->assume(hl);
            sat->assume(cand);
            sat->set_conflict_limit(static_cast<int64_t>(cfg.lns_conflicts));
            int r = sat->solve();
            if (r == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                Rational c = eval_assign_penalty(a);
                hardened.push_back(cand);
                if (record_model(a, c)) {
                    if (out_fallback_to_smt || extra_hard_added) break;
                    // Refresh phase hints on improvement.
                    int32_t nv2 = std::min<int32_t>(sat->num_vars(), static_cast<int32_t>(best_assign.size()) - 1);
                    for (int32_t v = 1; v <= nv2; ++v) {
                        sat->set_phase(best_assign[static_cast<size_t>(v)] > 0 ? v : -v);
                    }
                    if (best_lb() >= upper) break;
                }
            } else if (r == SatSolver::UNSAT) {
                hardened.push_back(-cand);
            }
        }
        sat->set_conflict_limit(-1);
        for (int32_t v = 1; v <= nv; ++v) sat->unphase(v);
        harden();
    };

    // Trim small cores (subset minimization) while harvesting any free SAT models.
    auto trim_core = [&](std::vector<int32_t> core) -> std::vector<int32_t> {
        if (core.size() <= 2 || core.size() > 16) return core;
        std::vector<int32_t> trial;
        trial.reserve(core.size());
        size_t i = 0;
        uint32_t budget = 16;
        while (i < core.size() && core.size() > 1 && budget > 0 && !dl.expired()) {
            trial.clear();
            for (size_t j = 0; j < core.size(); ++j) {
                if (j != i) trial.push_back(core[j]);
            }
            --budget;
            for (int32_t l : trial) sat->assume(l);
            int r = sat->solve();
            if (r == SatSolver::UNSAT) {
                std::vector<int32_t> smaller;
                for (int32_t l : trial) {
                    if (sat->failed(l)) smaller.push_back(l);
                }
                core = smaller.empty() ? trial : std::move(smaller);
            } else {
                if (r == SatSolver::SAT) {
                    auto a = enc.snapshot_sat_assign();
                    Rational c = eval_assign_penalty(a);
                    record_model(a, c);
                    if (out_fallback_to_smt || extra_hard_added) return core;
                }
                ++i;
            }
        }
        return core;
    };

    // Real Core Rotation (MSS/MCS rotation + hitting-set core discovery).
    // Returns weighted disjoint cores (each core + its allocated weight) ready for relaxation.
    struct WeightedSatCore {
        std::vector<int32_t> lits;
        Rational weight;
    };
    auto collect_rotated_cores = [&](const std::vector<int32_t>& tier_assumps,
                                     std::vector<int32_t> first_core) -> std::vector<WeightedSatCore> {
        std::unordered_map<int32_t, Rational> rem_w;
        rem_w.reserve(active.size() * 2 + 1);
        for (const auto& a : active) rem_w[a.lit] = a.weight;

        std::vector<std::vector<int32_t>> found_cores;
        auto add_core = [&](std::vector<int32_t> c) {
            std::sort(c.begin(), c.end());
            c.erase(std::unique(c.begin(), c.end()), c.end());
            found_cores.push_back(std::move(c));
        };
        add_core(trim_core(std::move(first_core)));
        if (out_fallback_to_smt || extra_hard_added || found_cores[0].empty()) {
            return {{found_cores[0], Rational::zero()}};
        }

        // Hitting-set core collection + local MSS extension & plateau rotation.
        std::vector<int32_t> work = tier_assumps;
        uint32_t probes = 0;
        constexpr uint32_t kMaxProbes = 24;
        constexpr size_t kMaxCores = 16;

        auto drop_from_vec = [](std::vector<int32_t>& v, int32_t lit) {
            v.erase(std::remove(v.begin(), v.end(), lit), v.end());
        };
        drop_from_vec(work, found_cores.back()[0]);

        bool did_mss = false;
        while (probes < kMaxProbes && found_cores.size() < kMaxCores && !work.empty() && !dl.expired()) {
            if (have_model && best_lb() >= upper) break;
            ++probes;
            for (int32_t l : work) sat->assume(l);
            sat->set_conflict_limit(2000);
            int r = sat->solve();
            if (r == SatSolver::UNSAT) {
                std::vector<int32_t> c;
                for (int32_t l : work) {
                    if (sat->failed(l)) c.push_back(l);
                }
                sat->set_conflict_limit(-1);
                if (c.empty()) {
                    return {{{}, Rational::zero()}};
                }
                c = trim_core(std::move(c));
                if (out_fallback_to_smt || extra_hard_added) break;
                int32_t victim = c[lns_rng() % c.size()];
                add_core(std::move(c));
                drop_from_vec(work, victim);
            } else if (r == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                sat->set_conflict_limit(-1);
                Rational cost = eval_assign_penalty(a);
                record_model(a, cost);
                if (out_fallback_to_smt || extra_hard_added) break;
                if (have_model && best_lb() >= upper) break;
                if (did_mss) break;
                did_mss = true;

                // Local MSS extension + backbone-to-core resolution.
                std::unordered_set<int32_t> mss;
                std::vector<int32_t> ps;
                for (int32_t l : tier_assumps) {
                    int32_t v = std::abs(l);
                    bool sat_l = (v > 0 && static_cast<size_t>(v) < a.size())
                        ? ((l > 0) ? (a[static_cast<size_t>(v)] > 0) : (a[static_cast<size_t>(v)] < 0))
                        : false;
                    if (sat_l) mss.insert(l);
                    else ps.push_back(l);
                }
                std::vector<int32_t> backbones;
                std::unordered_map<int32_t, std::vector<int32_t>> bb2core;
                std::unordered_map<int32_t, uint32_t> mss_core_hits;

                size_t p_idx = 0;
                while (p_idx < ps.size() && probes < kMaxProbes && found_cores.size() < kMaxCores && !dl.expired()) {
                    int32_t p = ps[p_idx++];
                    if (mss.count(p)) continue;
                    ++probes;
                    for (int32_t b : backbones) sat->assume(b);
                    for (int32_t m : mss) sat->assume(m);
                    sat->assume(p);
                    sat->set_conflict_limit(1000);
                    int mr = sat->solve();
                    if (mr == SatSolver::SAT) {
                        auto ma = enc.snapshot_sat_assign();
                        sat->set_conflict_limit(-1);
                        Rational mc = eval_assign_penalty(ma);
                        record_model(ma, mc);
                        if (out_fallback_to_smt || extra_hard_added) break;
                        mss.insert(p);
                        for (size_t k = p_idx; k < ps.size(); ++k) {
                            int32_t q = ps[k];
                            int32_t qv = std::abs(q);
                            bool qt = (qv > 0 && static_cast<size_t>(qv) < ma.size())
                                ? ((q > 0) ? (ma[static_cast<size_t>(qv)] > 0) : (ma[static_cast<size_t>(qv)] < 0))
                                : false;
                            if (qt) mss.insert(q);
                        }
                    } else if (mr == SatSolver::UNSAT) {
                        std::unordered_set<int32_t> resolved;
                        if (sat->failed(p)) resolved.insert(p);
                        for (int32_t m : mss) {
                            if (sat->failed(m)) resolved.insert(m);
                        }
                        for (int32_t b : backbones) {
                            if (sat->failed(b)) {
                                for (int32_t bc : bb2core[b]) resolved.insert(bc);
                            }
                        }
                        sat->set_conflict_limit(-1);
                        std::vector<int32_t> rc(resolved.begin(), resolved.end());
                        if (!rc.empty()) {
                            add_core(rc);
                            int32_t neg_p = -p;
                            backbones.push_back(neg_p);
                            std::vector<int32_t> rest;
                            for (int32_t x : rc) {
                                if (x != p) {
                                    rest.push_back(x);
                                    ++mss_core_hits[x];
                                }
                            }
                            bb2core[neg_p] = std::move(rest);
                        }
                    } else {
                        sat->set_conflict_limit(-1);
                    }
                }

                // One-step plateau rotation: drop a high-contention MSS member and retry one violated lit.
                if (!out_fallback_to_smt && !extra_hard_added && probes < kMaxProbes && !ps.empty()) {
                    int32_t hot = 0;
                    uint32_t best_hits = 1;
                    for (const auto& [m, hits] : mss_core_hits) {
                        if (hits > best_hits) { best_hits = hits; hot = m; }
                    }
                    if (hot != 0) {
                        mss.erase(hot);
                        for (int32_t p : ps) {
                            if (mss.count(p) || probes >= kMaxProbes) continue;
                            ++probes;
                            for (int32_t m : mss) sat->assume(m);
                            sat->assume(p);
                            sat->set_conflict_limit(1000);
                            int pr = sat->solve();
                            if (pr == SatSolver::SAT) {
                                auto pa = enc.snapshot_sat_assign();
                                sat->set_conflict_limit(-1);
                                Rational pc = eval_assign_penalty(pa);
                                record_model(pa, pc);
                                break;
                            }
                            sat->set_conflict_limit(-1);
                        }
                    }
                }
                break;
            } else {
                sat->set_conflict_limit(-1);
                break;
            }
        }

        // Select weighted disjoint cores (smallest cores first).
        std::sort(found_cores.begin(), found_cores.end(),
                  [](const auto& a, const auto& b) { return a.size() < b.size(); });
        std::vector<WeightedSatCore> out;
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
            for (int32_t l : c) rem_w[l] = rem_w[l].sub(w);
            out.push_back({std::move(c), w});
        }
        return out;
    };

    std::vector<std::unique_ptr<SatTotalizer>> totalizers;
    const bool is_rc2 = (engine == "rc2");
    const bool is_rc2bin = (engine == "rc2bin");
    const bool is_maxresw = (engine == "maxresw");
    const bool is_maxres_bin = (engine == "maxres-bin");
    const bool is_pd = (engine == "pd-maxres");

    // Helper: binary core resolution: pairs literals (a, b) -> u = a|b, v = a&b.
    auto bin_resolve = [&](const std::vector<int32_t>& core_lits, std::vector<int32_t>& out_us) {
        std::vector<int32_t> q = core_lits;
        out_us.clear();
        for (size_t i = 0; i + 1 < q.size(); i += 2) {
            int32_t a = q[i];
            int32_t b = q[i + 1];
            int32_t u = enc.mk_or(a, b);
            int32_t v = enc.mk_and(a, b);
            out_us.push_back(u);
            q.push_back(v);
        }
        if (!q.empty()) {
            sat->add_clause({-q.back()});
        }
    };

    // Helper: RC2 core exhaustion on a freshly built Totalizer starting at `start_k` (default 1 for rc2, 0 for rc2bin).
    auto exhaust_totalizer = [&](SatTotalizer* tot, const Rational& w_min, size_t& k_idx) -> bool {
        // Returns true if search already reached optimality or hit fallback.
        while (k_idx < tot->size() && !dl.expired()) {
            int32_t out_k = tot->output(k_idx);
            sat->assume(-out_k);
            int er = sat->solve();
            if (er == SatSolver::UNSAT) {
                core_lower = core_lower.add(w_min);
                ++k_idx;
                if (have_model && best_lb() >= upper) return true;
            } else if (er == SatSolver::SAT) {
                auto a = enc.snapshot_sat_assign();
                Rational c = eval_assign_penalty(a);
                record_model(a, c);
                if (out_fallback_to_smt || extra_hard_added) return true;
                if (have_model && best_lb() >= upper) return true;
                break;
            } else {
                sat->set_conflict_limit(-1);
                break;
            }
        }
        return false;
    };

    // Main stratified core-guided loop.
    Rational cur_weight = Rational::zero();
    bool stratified = sat_max_weight_below(active, false, Rational::zero(), cur_weight);
    uint32_t lns_rounds = 0;

    while (!active.empty()) {
        if (dl.expired()) return finalize_unknown();
        harden();
        if (have_model && best_lb() >= upper) {
            return finalize_sat(upper);
        }
        if (active.empty()) break;

        if (stratified) {
            Rational min_w = sat_min_weight(active);
            if (cur_weight < min_w) cur_weight = min_w;
        }

        std::vector<int32_t> tier_assumps;
        tier_assumps.reserve(active.size());
        for (const auto& a : active) {
            if (!stratified || !(a.weight < cur_weight)) {
                tier_assumps.push_back(a.lit);
            }
        }
        if (tier_assumps.empty()) {
            if (!sat_max_weight_below(active, true, cur_weight, cur_weight)) {
                stratified = false;
            }
            continue;
        }

        // Disjoint-core batching (or core rotation on first core) within current stratification tier.
        std::vector<WeightedSatCore> batch_cores;
        std::unordered_set<int32_t> blocked_lits;
        bool solved_now = false;
        bool did_cs_pivot = false;

        while (!dl.expired()) {
            extra_hard_added = false;
            std::vector<int32_t> assumps;
            assumps.reserve(tier_assumps.size());
            for (int32_t l : tier_assumps) {
                if (!blocked_lits.count(l)) assumps.push_back(l);
            }
            if (assumps.empty()) break;

            for (int32_t l : assumps) sat->assume(l);
            int r = sat->solve();
            if (r == SatSolver::UNKNOWN) return finalize_unknown();

            if (r == SatSolver::SAT) {
                const bool all_active_assumed = (assumps.size() == active.size());
                auto a = enc.snapshot_sat_assign();
                Rational cur = eval_assign_penalty(a);
                record_model(a, cur);
                if (out_fallback_to_smt) return res;
                if (extra_hard_added) {
                    batch_cores.clear();
                    break;
                }
                harden();
                if (have_model && best_lb() >= upper) {
                    return finalize_sat(upper);
                }
                if (cfg.enable_lns && lns_rounds < 4 && batch_cores.empty()) {
                    ++lns_rounds;
                    run_lns();
                    if (out_fallback_to_smt) return res;
                    if (extra_hard_added) break;
                    if (have_model && best_lb() >= upper) return finalize_sat(upper);
                }
                if (batch_cores.empty()) {
                    if (all_active_assumed) {
                        solved_now = true;
                        return finalize_sat(upper);
                    }
                    // Primal-dual correction-set pivoting (`pd-maxres`):
                    // if the current model falsifies a small set `cs` of active assumptions, pivot on `cs`!
                    if (is_pd && !cfg.incremental && !cfg.on_model) {
                        std::vector<size_t> cs_idxs;
                        Rational cs_sum = Rational::zero();
                        for (size_t i = 0; i < active.size(); ++i) {
                            int32_t l = active[i].lit;
                            int32_t v = std::abs(l);
                            bool sat_l = (v > 0 && static_cast<size_t>(v) < a.size())
                                ? ((l > 0) ? (a[static_cast<size_t>(v)] > 0) : (a[static_cast<size_t>(v)] < 0))
                                : false;
                            if (!sat_l) {
                                cs_idxs.push_back(i);
                                cs_sum = cs_sum.add(active[i].weight);
                            }
                        }
                        if (cs_idxs.empty()) {
                            return finalize_sat(upper);
                        }
                        if (cs_idxs.size() <= 12 && core_lower.add(cs_sum) >= upper) {
                            Rational w_min = active[cs_idxs[0]].weight;
                            std::vector<int32_t> cs_lits;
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
                            // Assert hard clause (cs_0 | ... | cs_{m-1}) and add m-1 compensation softs.
                            sat->add_clause(cs_lits);
                            cs_blocked = true;
                            int32_t prev_or = cs_lits[0];
                            for (size_t j = 1; j < cs_lits.size(); ++j) {
                                int32_t aj = enc.mk_and(cs_lits[j], prev_or);
                                push_active(aj, w_min);
                                if (j + 1 < cs_lits.size()) {
                                    prev_or = enc.mk_or(prev_or, cs_lits[j]);
                                }
                            }
                            did_cs_pivot = true;
                            break;
                        }
                    }
                    Rational next_w;
                    if (sat_max_weight_below(active, true, cur_weight, next_w)) {
                        cur_weight = next_w;
                    } else {
                        return finalize_sat(upper);
                    }
                }
                break;
            }

            // UNSAT: extract core via sat->failed().
            std::vector<int32_t> core;
            for (int32_t l : assumps) {
                if (sat->failed(l)) core.push_back(l);
            }
            if (core.empty()) {
                if (cs_blocked && have_model) {
                    return finalize_sat(upper);
                }
                res.status = LBool::UNSAT;
                return res;
            }

            // Use real core rotation when enabled (not for maxresw which needs multi-weight core intact).
            if (cfg.enable_core_rotate && !is_maxresw && batch_cores.empty() && !cfg.incremental && !cfg.on_model) {
                extra_hard_added = false;
                batch_cores = collect_rotated_cores(tier_assumps, std::move(core));
                if (out_fallback_to_smt) return res;
                if (extra_hard_added) {
                    extra_hard_added = false;
                    batch_cores.clear();
                    break;
                }
                if (have_model && best_lb() >= upper) return finalize_sat(upper);
                break;
            }

            extra_hard_added = false;
            core = trim_core(std::move(core));
            if (out_fallback_to_smt) return res;
            if (extra_hard_added) {
                extra_hard_added = false;
                batch_cores.clear();
                break;
            }
            if (have_model && best_lb() >= upper) return finalize_sat(upper);

            std::unordered_set<int32_t> seen;
            std::vector<int32_t> dedup;
            for (int32_t l : core) {
                if (seen.insert(l).second) {
                    dedup.push_back(l);
                    blocked_lits.insert(l);
                }
            }
            batch_cores.push_back({std::move(dedup), Rational::zero()});
            if (batch_cores.size() >= 64) break;
        }

        if (solved_now || did_cs_pivot || batch_cores.empty()) continue;

        // Transform every harvested disjoint core according to the selected engine.
        std::unordered_map<int32_t, size_t> lit_to_idx;
        auto rebuild_map = [&]() {
            lit_to_idx.clear();
            lit_to_idx.reserve(active.size() * 2 + 1);
            for (size_t i = 0; i < active.size(); ++i) lit_to_idx[active[i].lit] = i;
        };
        rebuild_map();

        for (const auto& wc : batch_cores) {
            if (wc.lits.empty()) {
                if (cs_blocked && have_model) return finalize_sat(upper);
                res.status = LBool::UNSAT;
                return res;
            }
            std::vector<size_t> core_idxs;
            core_idxs.reserve(wc.lits.size());
            for (int32_t l : wc.lits) {
                auto it = lit_to_idx.find(l);
                if (it != lit_to_idx.end()) core_idxs.push_back(it->second);
            }
            if (core_idxs.empty()) continue;

            if (core_idxs.size() == 1) {
                size_t ci = core_idxs[0];
                Rational w_use = wc.weight.signum() > 0 ? std::min(wc.weight, active[ci].weight) : active[ci].weight;
                SatTotalizer* old_tot = active[ci].tot;
                size_t old_idx = active[ci].out_idx;
                core_lower = core_lower.add(w_use);
                active[ci].weight = active[ci].weight.sub(w_use);
                if (active[ci].weight.is_zero()) {
                    if (!old_tot) sat->add_clause({-active[ci].lit});
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
                if (old_tot && old_idx + 1 < old_tot->size()) {
                    size_t next_idx = old_idx + 1;
                    int32_t relaxed = -old_tot->output(next_idx);
                    push_active(relaxed, w_use, old_tot, next_idx);
                }
                rebuild_map();
                if (have_model && best_lb() >= upper) return finalize_sat(upper);
                continue;
            }

            // Weighted MaxRes (`maxresw`): folds core sorted by descending weight without duplicate splits!
            if (is_maxresw) {
                std::sort(core_idxs.begin(), core_idxs.end(), [&](size_t a, size_t b) {
                    return active[a].weight > active[b].weight;
                });
                std::vector<std::pair<int32_t, Rational>> ws;
                ws.reserve(core_idxs.size());
                for (size_t ci : core_idxs) {
                    ws.emplace_back(active[ci].lit, active[ci].weight);
                }
                std::sort(core_idxs.begin(), core_idxs.end(), std::greater<size_t>());
                for (size_t ci : core_idxs) {
                    active.erase(active.begin() + static_cast<ptrdiff_t>(ci));
                }
                int32_t cur_s = ws[0].first;
                Rational cur_w = ws[0].second;
                for (size_t j = 1; j < ws.size(); ++j) {
                    int32_t nxt_s = ws[j].first;
                    Rational nxt_w = ws[j].second;
                    if (cur_w > nxt_w) {
                        push_active(cur_s, cur_w.sub(nxt_w));
                    }
                    int32_t a = enc.mk_or(cur_s, nxt_s);
                    int32_t c = enc.mk_and(cur_s, nxt_s);
                    push_active(a, nxt_w);
                    cur_s = c;
                    cur_w = nxt_w;
                }
                sat->add_clause({-cur_s});
                core_lower = core_lower.add(cur_w);
                rebuild_map();
                if (have_model && best_lb() >= upper) return finalize_sat(upper);
                continue;
            }

            // Compute w_min for this core.
            Rational w_min = active[core_idxs[0]].weight;
            for (size_t i = 1; i < core_idxs.size(); ++i) {
                if (active[core_idxs[i]].weight < w_min) w_min = active[core_idxs[i]].weight;
            }
            if (wc.weight.signum() > 0 && wc.weight < w_min) w_min = wc.weight;
            if (w_min.is_zero()) continue;

            core_lower = core_lower.add(w_min);

            struct CoreItem {
                int32_t lit;
                SatTotalizer* tot;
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

            // Add blocking clause for the core (always implied by hard constraints!).
            if (!is_rc2) {
                std::vector<int32_t> blk;
                blk.reserve(items.size());
                for (const auto& ci : items) blk.push_back(-ci.lit);
                sat->add_clause(blk);
            }

            if (is_rc2 || is_rc2bin) {
                // Relax existing totalizer outputs that participated in the core.
                for (const auto& ci : items) {
                    if (ci.tot && ci.out_idx + 1 < ci.tot->size()) {
                        size_t next_idx = ci.out_idx + 1;
                        int32_t relaxed = -ci.tot->output(next_idx);
                        push_active(relaxed, w_min, ci.tot, next_idx);
                    }
                }
                if (is_rc2) {
                    std::vector<int32_t> violated;
                    violated.reserve(items.size());
                    for (const auto& ci : items) violated.push_back(-ci.lit);
                    auto tot = std::make_unique<SatTotalizer>(*sat, violated);
                    SatTotalizer* raw_tot = tot.get();
                    totalizers.push_back(std::move(tot));
                    size_t k_idx = 1;
                    // Core Exhaustion!
                    extra_hard_added = false;
                    if (exhaust_totalizer(raw_tot, w_min, k_idx)) {
                        if (out_fallback_to_smt) return res;
                        if (have_model && best_lb() >= upper) return finalize_sat(upper);
                    }
                    extra_hard_added = false;
                    if (k_idx < raw_tot->size()) {
                        int32_t next_assump = -raw_tot->output(k_idx);
                        push_active(next_assump, w_min, raw_tot, k_idx);
                    }
                } else {
                    // rc2bin: binary resolve; if > 15 outputs wrap in lazy Totalizer + exhaustion!
                    std::vector<int32_t> clits;
                    clits.reserve(items.size());
                    for (const auto& ci : items) clits.push_back(ci.lit);
                    std::vector<int32_t> us;
                    bin_resolve(clits, us);
                    if (us.size() <= 15) {
                        for (int32_t u : us) push_active(u, w_min);
                    } else {
                        std::vector<int32_t> violated;
                        violated.reserve(us.size());
                        for (int32_t u : us) violated.push_back(-u);
                        auto tot = std::make_unique<SatTotalizer>(*sat, violated);
                        SatTotalizer* raw_tot = tot.get();
                        totalizers.push_back(std::move(tot));
                        size_t k_idx = 0;
                        extra_hard_added = false;
                        if (exhaust_totalizer(raw_tot, w_min, k_idx)) {
                            if (out_fallback_to_smt) return res;
                            if (have_model && best_lb() >= upper) return finalize_sat(upper);
                        }
                        extra_hard_added = false;
                        if (k_idx < raw_tot->size()) {
                            int32_t next_assump = -raw_tot->output(k_idx);
                            push_active(next_assump, w_min, raw_tot, k_idx);
                        }
                    }
                }
            } else if (is_maxres_bin) {
                std::vector<int32_t> clits;
                clits.reserve(items.size());
                for (const auto& ci : items) clits.push_back(ci.lit);
                std::vector<int32_t> us;
                bin_resolve(clits, us);
                for (int32_t u : us) push_active(u, w_min);
            } else {
                // Standard MaxRes / pd-maxres Narodytska-Bacchus compensation clauses.
                int32_t prev_q = items[0].lit;
                for (size_t j = 1; j < items.size(); ++j) {
                    int32_t dj = sat->new_var();
                    sat->add_clause({-dj, items[j].lit, prev_q});
                    active.push_back({dj, w_min, nullptr, 0});
                    if (j + 1 < items.size()) {
                        prev_q = enc.mk_and(prev_q, items[j].lit);
                    }
                }
            }

            rebuild_map();
            if (have_model && best_lb() >= upper) return finalize_sat(upper);
        }
    }

    // Active set exhausted: verify feasibility / return optimal model.
    if (have_model && best_lb() >= upper) {
        return finalize_sat(upper);
    }
    while (!dl.expired()) {
        int fr = sat->solve();
        if (fr == SatSolver::SAT) {
            auto a = enc.snapshot_sat_assign();
            Rational cur = eval_assign_penalty(a);
            extra_hard_added = false;
            record_model(a, cur);
            if (out_fallback_to_smt) return res;
            if (extra_hard_added) continue;
            return finalize_sat(upper);
        }
        if (fr == SatSolver::UNSAT) {
            if (cs_blocked && have_model) return finalize_sat(upper);
            res.status = LBool::UNSAT;
            return res;
        }
        return finalize_unknown();
    }
    return finalize_unknown();
}

} // namespace helix::opt
