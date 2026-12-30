#include "chc/engines/bit_ic3/chc_bit_ic3_internal.hpp"

#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::bit_ic3_detail {

namespace {

// Collect BV constants (up to 64-bit) appearing in clauses, grouped by width.
std::unordered_map<uint32_t, std::vector<uint64_t>> collect_problem_bv_constants(
    const ChcProblem& prob) {
    std::unordered_map<uint32_t, std::unordered_set<uint64_t>> by_w;
    std::unordered_set<const Term*> visited;
    std::vector<const Term*> stk;

    auto push_term = [&](const Term* t) {
        if (t) stk.push_back(t);
    };
    for (const HornClause& c : prob.clauses) {
        push_term(c.constraint);
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) push_term(a);
        }
        if (c.head.has_value()) {
            for (Term* a : c.head->args) push_term(a);
        }
    }

    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !visited.insert(t).second) continue;
        if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        } else if (t->is_constant() && t->as_const()->is_bitvec()) {
            const uint32_t w = t->sort()->real_sort()->bitvec_width();
            if (w >= 2 && w <= 64) {
                const BigInt& bi = t->as_const()->as_bigint();
                if (bi.signum() >= 0 && bi.fits_u64()) {
                    uint64_t v = bi.to_u64() & bv_mask_u64(w);
                    auto& s = by_w[w];
                    if (s.size() < 24) {
                        s.insert(v);
                        if (v > 0) s.insert((v - 1u) & bv_mask_u64(w));
                        if (v < bv_mask_u64(w)) s.insert((v + 1u) & bv_mask_u64(w));
                    }
                }
            }
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        } else if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) stk.push_back(p);
        }
    }

    std::unordered_map<uint32_t, std::vector<uint64_t>> out;
    for (auto& [w, s] : by_w) {
        s.insert(0u);
        s.insert(1u);
        std::vector<uint64_t> vec(s.begin(), s.end());
        std::sort(vec.begin(), vec.end());
        if (vec.size() > 12) vec.resize(12);
        out[w] = std::move(vec);
    }
    return out;
}

} // namespace

// =========================================================================
// BitIc3Engine: Unit, Equivalence, PC-Mode & Word Houdini + Witness Rollout
// =========================================================================

bool BitIc3Engine::run_unit_houdini(BitIc3Result& res) {
    if (!cfg_.use_unit_houdini || rels_.empty() || total_state_bits_ > 4096) {
        return false;
    }

    const size_t nrels = rels_.size();
    constexpr uint32_t kMaxHoudiniSatCalls = 320;
    constexpr double kMaxUnitHoudiniMs = 150.0;
    const auto h_start = std::chrono::steady_clock::now();
    auto h_budget_ok = [&]() -> bool {
        if (check_timed_out()) return false;
        double ms = std::chrono::duration<double, std::milli>(
                        std::chrono::steady_clock::now() - h_start)
                        .count();
        return ms < kMaxUnitHoudiniMs;
    };
    uint32_t h_calls = 0;

    // Opposite-phase hinting helper: tells CaDiCaL to prefer the UNSEEN polarity for
    // every currently-fixed bit so a single SAT call flips hundreds of free bits at once!
    std::vector<int32_t> phased_lits;
    auto clear_phases = [&]() {
        for (int32_t l : phased_lits) sat_->unphase(l);
        phased_lits.clear();
    };
    struct PhaseGuard {
        std::function<void()> fn;
        ~PhaseGuard() { fn(); }
    } phase_guard{clear_phases};

    // domain[r][b]: 0 = unreached, 1 = may_be_0, 2 = may_be_1, 3 = may_be_0_or_1
    std::vector<bool> reachable(nrels, false);
    std::vector<std::vector<uint8_t>> domain(nrels);
    for (size_t r = 0; r < nrels; ++r) {
        domain[r].assign(rels_[r].num_bits, 0u);
    }

    auto record_init_sample = [&](size_t r) {
        const RelLayout& rl = rels_[r];
        std::vector<uint8_t> st(rl.num_bits, 0u);
        for (uint32_t b = 0; b < rl.num_bits; ++b) {
            uint8_t v = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
            st[b] = v;
            domain[r][b] |= v ? 2u : 1u;
        }
        if (init_samples_[r].size() < 16) {
            init_samples_[r].push_back(std::move(st));
        }
    };

    // Phase 1: Exact bit-level Init backbone for each relation.
    for (size_t r = 0; r < nrels; ++r) {
        RelLayout& rl = rels_[r];
        if (rl.fact_subs.empty()) continue;
        if (!h_budget_ok() || ++h_calls > kMaxHoudiniSatCalls) return false;

        sat_->assume(rl.slot_init_any_lit[0]);
        int sr = sat_solve();
        if (sr == SatSolver::UNKNOWN) return false;
        if (sr == SatSolver::UNSAT) continue;

        reachable[r] = true;
        rl.has_sat_fact = true;
        record_init_sample(r);
        sat_->release_model();

        while (true) {
            std::vector<int32_t> flip_lits;
            clear_phases();
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                if (domain[r][b] == 1u) {
                    flip_lits.push_back(rl.slot_sat[0][b]);
                    sat_->set_phase(rl.slot_sat[0][b]);
                    phased_lits.push_back(rl.slot_sat[0][b]);
                } else if (domain[r][b] == 2u) {
                    flip_lits.push_back(-rl.slot_sat[0][b]);
                    sat_->set_phase(-rl.slot_sat[0][b]);
                    phased_lits.push_back(rl.slot_sat[0][b]);
                }
            }
            if (flip_lits.empty()) break;
            if (!h_budget_ok() || ++h_calls > kMaxHoudiniSatCalls) return false;

            int32_t tmp = sat_->new_var();
            ++tmp_vars_since_simplify_;
            flip_lits.push_back(-tmp);
            sat_->add_clause(flip_lits);
            sat_->assume(rl.slot_init_any_lit[0]);
            sat_->assume(tmp);
            int r2 = sat_solve();
            clear_phases();
            if (r2 == SatSolver::SAT) {
                record_init_sample(r);
                sat_->release_model();
                sat_->add_clause({-tmp});
            } else {
                sat_->add_clause({-tmp});
                if (r2 == SatSolver::UNKNOWN) return false;
                break;
            }
        }
        init_domain_[r] = domain[r];
    }

    // Precompute distinct incoming (rel_id, slot) pairs per target relation h.
    std::vector<std::vector<BodySlotRef>> incoming_slots(nrels);
    for (size_t h = 0; h < nrels; ++h) {
        auto& srcs = incoming_slots[h];
        for (uint32_t ti : rels_[h].incoming_trans) {
            for (const BodySlotRef& bs : trans_subs_[ti].body_slots) {
                srcs.push_back(bs);
            }
        }
        std::sort(srcs.begin(), srcs.end(), [](const BodySlotRef& a, const BodySlotRef& b) {
            return a.rel_id != b.rel_id ? a.rel_id < b.rel_id : a.slot < b.slot;
        });
        srcs.erase(
            std::unique(srcs.begin(), srcs.end(),
                        [](const BodySlotRef& a, const BodySlotRef& b) {
                            return a.rel_id == b.rel_id && a.slot == b.slot;
                        }),
            srcs.end());
    }

    // Phase 2: Multi-body monotone transition greatest fixedpoint.
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t h = 0; h < nrels; ++h) {
            const RelLayout& hrl = rels_[h];
            if (hrl.incoming_trans.empty()) continue;

            // At least one incoming transition must have ALL body relations reachable!
            bool any_trans_enabled = false;
            for (uint32_t ti : hrl.incoming_trans) {
                bool all_r = true;
                for (const BodySlotRef& bs : trans_subs_[ti].body_slots) {
                    if (!reachable[bs.rel_id]) {
                        all_r = false;
                        break;
                    }
                }
                if (all_r) {
                    any_trans_enabled = true;
                    break;
                }
            }
            if (!any_trans_enabled) continue;

            std::vector<int32_t> flip_lits;
            clear_phases();
            if (reachable[h]) {
                for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                    if (domain[h][b] == 1u) {
                        flip_lits.push_back(hrl.nxt_sat[b]);
                        sat_->set_phase(hrl.nxt_sat[b]);
                        phased_lits.push_back(hrl.nxt_sat[b]);
                    } else if (domain[h][b] == 2u) {
                        flip_lits.push_back(-hrl.nxt_sat[b]);
                        sat_->set_phase(-hrl.nxt_sat[b]);
                        phased_lits.push_back(hrl.nxt_sat[b]);
                    }
                }
                if (flip_lits.empty()) continue;
            }

            if (!h_budget_ok() || ++h_calls > kMaxHoudiniSatCalls) return false;

            int32_t h_act = 0;
            const bool single_src = (incoming_slots[h].size() == 1);
            if (single_src) {
                const BodySlotRef bs = incoming_slots[h][0];
                const RelLayout& srl = rels_[bs.rel_id];
                for (uint32_t b = 0; b < srl.num_bits; ++b) {
                    if (domain[bs.rel_id][b] == 1u) sat_->assume(-srl.slot_sat[bs.slot][b]);
                    else if (domain[bs.rel_id][b] == 2u) sat_->assume(srl.slot_sat[bs.slot][b]);
                }
                if (reachable[h]) {
                    h_act = sat_->new_var();
                    ++tmp_vars_since_simplify_;
                    flip_lits.push_back(-h_act);
                    sat_->add_clause(flip_lits);
                    sat_->assume(h_act);
                }
            } else {
                h_act = sat_->new_var();
                ++tmp_vars_since_simplify_;
                for (const BodySlotRef& bs : incoming_slots[h]) {
                    const RelLayout& srl = rels_[bs.rel_id];
                    if (!reachable[bs.rel_id]) {
                        sat_->add_clause({-h_act, -srl.slot_active_lit[bs.slot]});
                    } else {
                        for (uint32_t b = 0; b < srl.num_bits; ++b) {
                            if (domain[bs.rel_id][b] == 1u) {
                                sat_->add_clause({-h_act, -srl.slot_active_lit[bs.slot],
                                                  -srl.slot_sat[bs.slot][b]});
                            } else if (domain[bs.rel_id][b] == 2u) {
                                sat_->add_clause({-h_act, -srl.slot_active_lit[bs.slot],
                                                  srl.slot_sat[bs.slot][b]});
                            }
                        }
                    }
                }
                if (reachable[h]) {
                    flip_lits.push_back(-h_act);
                    sat_->add_clause(flip_lits);
                }
                sat_->assume(h_act);
            }

            sat_->assume(hrl.trans_to_lit);
            int sr = sat_solve();
            clear_phases();
            if (sr == SatSolver::SAT) {
                if (!reachable[h]) {
                    reachable[h] = true;
                    changed = true;
                    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                        domain[h][b] |= (sat_->value(hrl.nxt_sat[b]) > 0) ? 2u : 1u;
                    }
                } else {
                    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                        uint8_t flag = (sat_->value(hrl.nxt_sat[b]) > 0) ? 2u : 1u;
                        if ((domain[h][b] & flag) == 0u) {
                            domain[h][b] |= flag;
                            changed = true;
                        }
                    }
                }
                sat_->release_model();
            }
            if (h_act != 0) sat_->add_clause({-h_act});
            if (sr == SatSolver::UNKNOWN) return false;
        }
    }

    // Phase 3: Exact fixedpoint reached! Commit unreachable rels & unit bits permanently to F_inf.
    bool added_any = false;
    bool added_level0_unit = false;
    houdini_reachable_ = reachable;
    houdini_unit_domain_ = domain;

    for (size_t r = 0; r < nrels; ++r) {
        const uint32_t rid = static_cast<uint32_t>(r);
        if (!reachable[r]) {
            add_lemma(kInfLevel, rid, Clause{}, /*bump_activity=*/false);
            added_any = true;
        } else {
            for (uint32_t b = 0; b < rels_[r].num_bits; ++b) {
                if (domain[r][b] == 1u) {
                    add_lemma(kInfLevel, rid, Clause{mk_bit_lit(b, true)}, /*bump_activity=*/false);
                    added_any = true;
                    if (rels_[r].has_sat_fact) added_level0_unit = true;
                } else if (domain[r][b] == 2u) {
                    add_lemma(kInfLevel, rid, Clause{mk_bit_lit(b, false)}, /*bump_activity=*/false);
                    added_any = true;
                    if (rels_[r].has_sat_fact) added_level0_unit = true;
                }
            }
        }
    }

    if (added_level0_unit) {
        tmp_vars_since_simplify_ = 0;
        (void)sat_->simplify();
    } else {
        maybe_simplify_sat();
    }

    if (added_any && !check_timed_out()) {
        sat_->assume(bad_any_lit_);
        int bres = sat_solve();
        if (bres == SatSolver::UNSAT) {
            build_solution_from_fixedpoint(max_frame_, res);
            return true;
        }
        if (bres == SatSolver::SAT) {
            sat_->release_model();
        }
    }
    return false;
}

bool BitIc3Engine::run_equiv_houdini(BitIc3Result& res) {
    if (!cfg_.use_word_houdini || rels_.empty() || total_state_bits_ > 1024 ||
        aig_.num_nodes() > 40000 || rels_.size() > 24 || check_timed_out()) {
        return false;
    }
    const auto eq_start = std::chrono::steady_clock::now();
    auto eq_budget_ok = [&]() -> bool {
        if (check_timed_out()) return false;
        double ms = std::chrono::duration<double, std::milli>(
                        std::chrono::steady_clock::now() - eq_start)
                        .count();
        return ms < 80.0;
    };

    const size_t nrels = rels_.size();
    // Per-relation equivalence classes of signed BitLits (star representation).
    // Each class has >= 2 literals; class[0] is the representative.
    std::vector<std::vector<std::vector<BitLit>>> classes(nrels);
    bool any_cand = false;

    auto refine_classes_with_state = [&](size_t r, const std::vector<uint8_t>& st) -> bool {
        auto& rcls = classes[r];
        std::vector<std::vector<BitLit>> next;
        next.reserve(rcls.size());
        bool split = false;
        for (auto& cls : rcls) {
            std::vector<BitLit> g0, g1;
            for (BitLit l : cls) {
                uint8_t v = st[bit_lit_var(l)];
                bool holds = bit_lit_is_neg(l) ? (v == 0u) : (v == 1u);
                if (holds) g1.push_back(l);
                else g0.push_back(l);
            }
            if (!g0.empty() && !g1.empty()) split = true;
            if (g0.size() >= 2) next.push_back(std::move(g0));
            if (g1.size() >= 2) next.push_back(std::move(g1));
        }
        rcls.swap(next);
        return split;
    };

    // Initialize candidate classes from non-constant bits of relations with verified Init samples.
    for (size_t r = 0; r < nrels; ++r) {
        const RelLayout& rl = rels_[r];
        if (!rl.has_sat_fact || rl.num_bits < 2 || rl.num_bits > 512) continue;
        if (init_samples_[r].empty()) continue;
        // Skip VMT init-PC relations where all BV bits are unconstrained in Init (0 init equivs).
        if (r < init_domain_.size() && init_domain_[r].size() == rl.num_bits) {
            uint32_t free_bits = 0;
            for (uint8_t d : init_domain_[r]) {
                if (d == 3u) ++free_bits;
            }
            if (free_bits >= 64u && init_samples_[r].size() >= 2) continue;
        }

        const auto& first = init_samples_[r][0];
        std::vector<BitLit> init_cls;
        for (uint32_t b = 0; b < rl.num_bits; ++b) {
            if (r < houdini_unit_domain_.size() && b < houdini_unit_domain_[r].size() &&
                houdini_unit_domain_[r][b] != 3u) {
                continue; // Already constant bit
            }
            init_cls.push_back(mk_bit_lit(b, first[b] == 0u));
        }
        if (init_cls.size() < 2) continue;
        classes[r].push_back(std::move(init_cls));
        for (size_t si = 1; si < init_samples_[r].size(); ++si) {
            refine_classes_with_state(r, init_samples_[r][si]);
        }
        if (!classes[r].empty()) any_cand = true;
    }
    if (!any_cand) return false;

    constexpr uint32_t kMaxEquivSatCalls = 120;
    uint32_t e_calls = 0;

    // Phase 1: Exact Init verification for all candidate 2-bit equivalences.
    for (size_t r = 0; r < nrels; ++r) {
        const RelLayout& rl = rels_[r];
        while (!classes[r].empty()) {
            if (!eq_budget_ok() || ++e_calls > kMaxEquivSatCalls) return false;
            int32_t tmp = sat_->new_var();
            ++tmp_vars_since_simplify_;
            std::vector<int32_t> disj;
            disj.push_back(-tmp);

            for (const auto& cls : classes[r]) {
                int32_t rep_s = to_slot_sat(static_cast<uint32_t>(r), 0, cls[0]);
                for (size_t j = 1; j < cls.size(); ++j) {
                    int32_t cur_s = to_slot_sat(static_cast<uint32_t>(r), 0, cls[j]);
                    // d <=> (rep_s XOR cur_s)
                    int32_t d = sat_->new_var();
                    ++tmp_vars_since_simplify_;
                    sat_->add_clause({-d, -rep_s, -cur_s});
                    sat_->add_clause({-d, rep_s, cur_s});
                    disj.push_back(d);
                }
            }
            sat_->add_clause(disj);
            sat_->assume(rl.slot_init_any_lit[0]);
            sat_->assume(tmp);
            int sr = sat_solve();
            if (sr == SatSolver::SAT) {
                std::vector<uint8_t> st(rl.num_bits, 0u);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    st[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                }
                sat_->release_model();
                sat_->add_clause({-tmp});
                if (!refine_classes_with_state(r, st)) {
                    classes[r].clear();
                    break;
                }
            } else {
                sat_->add_clause({-tmp});
                if (sr == SatSolver::UNKNOWN) return false;
                break;
            }
        }
    }

    // Check if any candidates survived Init.
    any_cand = false;
    for (size_t r = 0; r < nrels; ++r) {
        if (!classes[r].empty()) {
            any_cand = true;
            break;
        }
    }
    if (!any_cand) return false;

    // Precompute incoming body slots per target h.
    std::vector<std::vector<BodySlotRef>> incoming_slots(nrels);
    for (size_t h = 0; h < nrels; ++h) {
        auto& srcs = incoming_slots[h];
        for (uint32_t ti : rels_[h].incoming_trans) {
            for (const BodySlotRef& bs : trans_subs_[ti].body_slots) srcs.push_back(bs);
        }
        std::sort(srcs.begin(), srcs.end(), [](const BodySlotRef& a, const BodySlotRef& b) {
            return a.rel_id != b.rel_id ? a.rel_id < b.rel_id : a.slot < b.slot;
        });
        srcs.erase(
            std::unique(srcs.begin(), srcs.end(),
                        [](const BodySlotRef& a, const BodySlotRef& b) {
                            return a.rel_id == b.rel_id && a.slot == b.slot;
                        }),
            srcs.end());
    }

    // Phase 2: Monotone transition greatest fixedpoint.
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t h = 0; h < nrels; ++h) {
            if (classes[h].empty()) continue;
            const RelLayout& hrl = rels_[h];
            if (hrl.incoming_trans.empty()) continue;
            if (!eq_budget_ok() || ++e_calls > kMaxEquivSatCalls) return false;

            int32_t h_act = sat_->new_var();
            ++tmp_vars_since_simplify_;

            // Assume surviving equivalence classes on every incoming body slot.
            for (const BodySlotRef& bs : incoming_slots[h]) {
                const uint32_t sr_id = bs.rel_id;
                if (classes[sr_id].empty()) continue;
                int32_t act_b = rels_[sr_id].slot_active_lit[bs.slot];
                for (const auto& cls : classes[sr_id]) {
                    int32_t rep_s = to_slot_sat(sr_id, bs.slot, cls[0]);
                    for (size_t j = 1; j < cls.size(); ++j) {
                        int32_t cur_s = to_slot_sat(sr_id, bs.slot, cls[j]);
                        sat_->add_clause({-h_act, -act_b, -rep_s, cur_s});
                        sat_->add_clause({-h_act, -act_b, rep_s, -cur_s});
                    }
                }
            }

            // Require at least one equivalence in h to be violated in nxt_sat.
            std::vector<int32_t> disj;
            disj.push_back(-h_act);
            for (const auto& cls : classes[h]) {
                int32_t rep_n = to_nxt_sat(static_cast<uint32_t>(h), cls[0]);
                for (size_t j = 1; j < cls.size(); ++j) {
                    int32_t cur_n = to_nxt_sat(static_cast<uint32_t>(h), cls[j]);
                    int32_t d = sat_->new_var();
                    ++tmp_vars_since_simplify_;
                    sat_->add_clause({-d, -rep_n, -cur_n});
                    sat_->add_clause({-d, rep_n, cur_n});
                    disj.push_back(d);
                }
            }
            sat_->add_clause(disj);
            sat_->assume(h_act);
            sat_->assume(hrl.trans_to_lit);
            int sr = sat_solve();
            if (sr == SatSolver::SAT) {
                std::vector<uint8_t> st(hrl.num_bits, 0u);
                for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                    st[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
                }
                sat_->release_model();
                sat_->add_clause({-h_act});
                if (refine_classes_with_state(h, st)) {
                    changed = true;
                } else {
                    classes[h].clear();
                    changed = true;
                }
            } else {
                sat_->add_clause({-h_act});
                if (sr == SatSolver::UNKNOWN) return false;
            }
        }
    }

    // Phase 3: Genuine fixedpoint reached! Commit all proven 2-bit equivalences to F_inf!
    bool added_any = false;
    for (size_t r = 0; r < nrels; ++r) {
        const uint32_t rid = static_cast<uint32_t>(r);
        for (const auto& cls : classes[r]) {
            BitLit rep = cls[0];
            for (size_t j = 1; j < cls.size(); ++j) {
                BitLit cur = cls[j];
                Clause c1 = {bit_lit_neg(rep), cur};
                Clause c2 = {rep, bit_lit_neg(cur)};
                std::sort(c1.begin(), c1.end());
                std::sort(c2.begin(), c2.end());
                add_lemma(kInfLevel, rid, c1, /*bump_activity=*/false);
                add_lemma(kInfLevel, rid, c2, /*bump_activity=*/false);
                added_any = true;
            }
        }
    }
    maybe_simplify_sat();

    if (added_any && !check_timed_out()) {
        sat_->assume(bad_any_lit_);
        int bres = sat_solve();
        if (bres == SatSolver::UNSAT) {
            build_solution_from_fixedpoint(max_frame_, res);
            return true;
        }
        if (bres == SatSolver::SAT) {
            sat_->release_model();
        }
    }
    return false;
}


Bits BitIc3Engine::extract_param_aig_bits(uint32_t r,
                            uint32_t p,
                            const std::vector<AigLit>& state_aig) const {
    const RelLayout& rl = rels_[r];
    const ParamLayout& pl = rl.params[p];
    Bits out;
    out.reserve(pl.width);
    for (uint32_t lb = 0; lb < pl.width; ++lb) {
        uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
        out.push_back(state_aig[cb]);
    }
    return out;
}

uint64_t BitIc3Engine::eval_param_u64(uint32_t r,
                        uint32_t p,
                        const std::vector<uint8_t>& live_state) const noexcept {
    const RelLayout& rl = rels_[r];
    const ParamLayout& pl = rl.params[p];
    uint64_t val = 0;
    for (uint32_t lb = 0; lb < pl.width; ++lb) {
        uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
        if (live_state[cb]) val |= (uint64_t{1} << lb);
    }
    return val;
}

bool BitIc3Engine::eval_word_lemma_on_state(uint32_t r,
                              const WordLemma& wl,
                              const std::vector<uint8_t>& live_state) const noexcept {
    if (wl.pc_mode == PcGuardMode::ExcludePc && !wl.pc_cube.empty() &&
        state_satisfies_cube(live_state, wl.pc_cube)) {
        return true;
    }
    if (wl.pc_mode == PcGuardMode::RequirePc && !wl.pc_cube.empty() &&
        !state_satisfies_cube(live_state, wl.pc_cube)) {
        return true;
    }
    uint64_t v1 = eval_param_u64(r, wl.param1, live_state);
    switch (wl.kind) {
        case WordPredKind::Eq:
            return v1 == eval_param_u64(r, wl.param2, live_state);
        case WordPredKind::Ule:
            return v1 <= eval_param_u64(r, wl.param2, live_state);
        case WordPredKind::Sle:
            return bv_sle_u64(v1, eval_param_u64(r, wl.param2, live_state), wl.width);
        case WordPredKind::ConstUle:
            return v1 <= wl.bound;
        case WordPredKind::ConstUge:
            return wl.bound <= v1;
        case WordPredKind::ConstSle:
            return bv_sle_u64(v1, wl.bound, wl.width);
        case WordPredKind::ConstSge:
            return bv_sle_u64(wl.bound, v1, wl.width);
        case WordPredKind::AddEq: {
            uint64_t s = (v1 + eval_param_u64(r, wl.param2, live_state)) & bv_mask_u64(wl.width);
            return s == eval_param_u64(r, wl.param3, live_state);
        }
        case WordPredKind::AddSle: {
            uint64_t s = (v1 + eval_param_u64(r, wl.param2, live_state)) & bv_mask_u64(wl.width);
            return bv_sle_u64(s, eval_param_u64(r, wl.param3, live_state), wl.width);
        }
        case WordPredKind::SleAdd: {
            uint64_t s = (v1 + eval_param_u64(r, wl.param2, live_state)) & bv_mask_u64(wl.width);
            return bv_sle_u64(eval_param_u64(r, wl.param3, live_state), s, wl.width);
        }
    }
    return true;
}

AigLit BitIc3Engine::build_word_lemma_aig(uint32_t r,
                            const WordLemma& wl,
                            const std::vector<AigLit>& state_aig) {
    Bits b1 = extract_param_aig_bits(r, wl.param1, state_aig);
    AigLit pred = AIG_TRUE;
    switch (wl.kind) {
        case WordPredKind::Eq:
            pred = bb_.bv_eq(b1, extract_param_aig_bits(r, wl.param2, state_aig));
            break;
        case WordPredKind::Ule:
            pred = bb_.bv_ule(b1, extract_param_aig_bits(r, wl.param2, state_aig));
            break;
        case WordPredKind::Sle:
            pred = bb_.bv_sle(b1, extract_param_aig_bits(r, wl.param2, state_aig));
            break;
        case WordPredKind::ConstUle:
            pred = bb_.bv_ule(b1, bb_.bv_const(BigInt(wl.bound), wl.width));
            break;
        case WordPredKind::ConstUge:
            pred = bb_.bv_ule(bb_.bv_const(BigInt(wl.bound), wl.width), b1);
            break;
        case WordPredKind::ConstSle:
            pred = bb_.bv_sle(b1, bb_.bv_const(BigInt(wl.bound), wl.width));
            break;
        case WordPredKind::ConstSge:
            pred = bb_.bv_sle(bb_.bv_const(BigInt(wl.bound), wl.width), b1);
            break;
        case WordPredKind::AddEq: {
            Bits s = bb_.bv_add(b1, extract_param_aig_bits(r, wl.param2, state_aig));
            pred = bb_.bv_eq(s, extract_param_aig_bits(r, wl.param3, state_aig));
            break;
        }
        case WordPredKind::AddSle: {
            Bits s = bb_.bv_add(b1, extract_param_aig_bits(r, wl.param2, state_aig));
            pred = bb_.bv_sle(s, extract_param_aig_bits(r, wl.param3, state_aig));
            break;
        }
        case WordPredKind::SleAdd: {
            Bits s = bb_.bv_add(b1, extract_param_aig_bits(r, wl.param2, state_aig));
            pred = bb_.bv_sle(extract_param_aig_bits(r, wl.param3, state_aig), s);
            break;
        }
    }
    if (wl.pc_mode == PcGuardMode::None || wl.pc_cube.empty()) return pred;

    AigLit pc_holds = AIG_TRUE;
    for (BitLit l : wl.pc_cube) {
        AigLit bit = state_aig[bit_lit_var(l)];
        pc_holds = aig_.mk_and(pc_holds, bit_lit_is_neg(l) ? aig_not(bit) : bit);
    }
    if (wl.pc_mode == PcGuardMode::ExcludePc) {
        return aig_.mk_or(pc_holds, pred);
    }
    return aig_.mk_or(aig_not(pc_holds), pred);
}

// Per-PC-Mode Word-Level & Reachability Houdini for VMT-style BV transition systems:
// Simultaneously discovers reachable Bool PC modes and per-mode word-level invariants
// ((pc == m) => W_m), proving unreachable error-sink PCs and multi-phase BV invariants!
bool BitIc3Engine::run_pc_mode_word_houdini(BitIc3Result& res, std::vector<bool>& handled_rels) {
    handled_rels.assign(rels_.size(), false);
    if (!cfg_.use_word_houdini || rels_.size() != 1 || total_state_bits_ > 2048 ||
        aig_.num_nodes() > 55000 || check_timed_out()) {
        return false;
    }

    const uint32_t r = 0;
    const RelLayout& rl = rels_[r];
    if (!rl.has_sat_fact || !rl.has_self_loop || rl.max_body_mult != 1 ||
        rl.incoming_trans.empty() || init_domain_[r].size() != rl.num_bits) {
        return false;
    }

    // Collect all live Bool PC bits fixed in Init(r).
    std::vector<uint32_t> pc_bits;
    uint32_t init_mode = 0;
    for (size_t p = 0; p < rl.params.size(); ++p) {
        if (!rl.params[p].is_bool) continue;
        uint32_t cb = rl.orig_to_live[rl.params[p].orig_bit_offset];
        if (cb == UINT32_MAX) continue;
        uint8_t dom = init_domain_[r][cb];
        if (dom != 1u && dom != 2u) return false; // Bool param not fixed at Init
        if (pc_bits.size() >= 10) return false;
        if (dom == 2u) init_mode |= (uint32_t{1} << pc_bits.size());
        pc_bits.push_back(cb);
    }
    if (pc_bits.empty()) return false;

    // Collect live full-width BV params (2..64 bits).
    std::vector<uint32_t> bv_params;
    bool any_free_bv = false;
    for (size_t p = 0; p < rl.params.size(); ++p) {
        const ParamLayout& pl = rl.params[p];
        if (!pl.is_bool && pl.width >= 2 && pl.width <= 64 &&
            param_all_bits_live(r, static_cast<uint32_t>(p))) {
            bv_params.push_back(static_cast<uint32_t>(p));
            bool all_free = true;
            for (uint32_t lb = 0; lb < pl.width; ++lb) {
                uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
                if (init_domain_[r][cb] != 3u) {
                    all_free = false;
                    break;
                }
            }
            if (all_free) any_free_bv = true;
            if (bv_params.size() >= 20) break;
        }
    }
    if (bv_params.empty() || !any_free_bv) return false;

    // Scan prob_ to see whether signed vs unsigned BV comparisons occur (avoids unused comparators).
    bool has_signed_cmp = false;
    bool has_unsigned_cmp = false;
    {
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk;
        for (const HornClause& c : prob_.clauses) {
            if (c.constraint) stk.push_back(c.constraint);
        }
        while (!stk.empty()) {
            const Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_annotated()) {
                stk.push_back(t->as_annot()->subterm());
            } else if (t->is_let()) {
                for (Term* v : t->as_let()->values()) stk.push_back(v);
                stk.push_back(t->as_let()->subterm());
            } else if (t->is_application()) {
                std::string_view nm = t->as_app()->function()->name();
                if (nm == smtlib::BVSLT || nm == smtlib::BVSLE ||
                    nm == smtlib::BVSGT || nm == smtlib::BVSGE) {
                    has_signed_cmp = true;
                } else if (nm == smtlib::BVULT || nm == smtlib::BVULE ||
                           nm == smtlib::BVUGT || nm == smtlib::BVUGE) {
                    has_unsigned_cmp = true;
                }
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
        if (!has_signed_cmp && !has_unsigned_cmp) {
            has_signed_cmp = true;
            has_unsigned_cmp = true;
        }
    }

    const auto prob_consts = collect_problem_bv_constants(prob_);
    const auto pc_start = std::chrono::steady_clock::now();
    auto pc_budget_ok = [&]() -> bool {
        if (check_timed_out()) return false;
        double ms = std::chrono::duration<double, std::milli>(
                        std::chrono::steady_clock::now() - pc_start)
                        .count();
        return ms < 300.0;
    };

    // Shared predicate templates (Stage 1: zero adders; lazily encoded ONCE across all modes!).
    struct SharedPred {
        WordLemma wl; // pc_mode == None
        int32_t cur_sat = 0;
        int32_t nxt_sat = 0;
    };
    std::vector<SharedPred> preds;
    auto add_pred = [&](WordLemma wl) {
        if (preds.size() >= 180) return;
        preds.push_back({std::move(wl), 0, 0});
    };

    // Pairwise: Eq, Sle (if signed), Ule (if unsigned)
    for (size_t i = 0; i < bv_params.size(); ++i) {
        uint32_t p1 = bv_params[i];
        uint32_t w1 = rl.params[p1].width;
        for (size_t j = i + 1; j < bv_params.size(); ++j) {
            uint32_t p2 = bv_params[j];
            if (rl.params[p2].width != w1) continue;
            add_pred({WordPredKind::Eq, p1, p2, w1, 0, PcGuardMode::None, {}, 0});
            if (has_signed_cmp) {
                add_pred({WordPredKind::Sle, p1, p2, w1, 0, PcGuardMode::None, {}, 0});
                add_pred({WordPredKind::Sle, p2, p1, w1, 0, PcGuardMode::None, {}, 0});
            }
            if (has_unsigned_cmp) {
                add_pred({WordPredKind::Ule, p1, p2, w1, 0, PcGuardMode::None, {}, 0});
                add_pred({WordPredKind::Ule, p2, p1, w1, 0, PcGuardMode::None, {}, 0});
            }
        }
    }
    // Per-param bounds: non-negativity, positivity, 0, -1, problem constants
    for (uint32_t p : bv_params) {
        const uint32_t w = rl.params[p].width;
        const uint64_t mask = bv_mask_u64(w);
        const uint64_t sbit = bv_sign_bit_u64(w);
        const uint64_t smax = sbit - 1u;
        if (has_signed_cmp) {
            add_pred({WordPredKind::ConstSge, p, 0, w, 0u, PcGuardMode::None, {}, 0});
            if (smax >= 1u) add_pred({WordPredKind::ConstSge, p, 0, w, 1u, PcGuardMode::None, {}, 0});
            add_pred({WordPredKind::ConstSle, p, 0, w, 0u, PcGuardMode::None, {}, 0});
            add_pred({WordPredKind::ConstSle, p, 0, w, mask, PcGuardMode::None, {}, 0});
        }
        if (auto it = prob_consts.find(w); it != prob_consts.end()) {
            size_t cnt = 0;
            for (uint64_t cv : it->second) {
                if (++cnt > 6) break;
                if (has_signed_cmp) {
                    if (cv != 0u && cv != 1u && cv != sbit) {
                        add_pred({WordPredKind::ConstSge, p, 0, w, cv, PcGuardMode::None, {}, 0});
                    }
                    if (cv != 0u && cv != mask && cv != smax) {
                        add_pred({WordPredKind::ConstSle, p, 0, w, cv, PcGuardMode::None, {}, 0});
                    }
                }
                if (has_unsigned_cmp) {
                    if (cv != mask) {
                        add_pred({WordPredKind::ConstUle, p, 0, w, cv, PcGuardMode::None, {}, 0});
                    }
                    if (cv != 0u) {
                        add_pred({WordPredKind::ConstUge, p, 0, w, cv, PcGuardMode::None, {}, 0});
                    }
                }
            }
        }
    }
    if (preds.empty()) return false;

    auto ensure_pred_encoded = [&](size_t pid) {
        SharedPred& sp = preds[pid];
        if (sp.cur_sat == 0) {
            sp.cur_sat = enc_->encode(build_word_lemma_aig(r, sp.wl, rl.slot_aig[0]));
            sp.nxt_sat = enc_->encode(build_word_lemma_aig(r, sp.wl, rl.nxt_aig));
        }
    };

    auto make_mode_cube = [&](uint32_t mode) -> Cube {
        Cube c;
        c.reserve(pc_bits.size());
        for (size_t i = 0; i < pc_bits.size(); ++i) {
            bool bit1 = ((mode >> i) & 1u) != 0u;
            c.push_back(mk_bit_lit(pc_bits[i], !bit1));
        }
        std::sort(c.begin(), c.end());
        return c;
    };

    auto decode_mode = [&](const std::vector<uint8_t>& st) -> uint32_t {
        uint32_t m = 0;
        for (size_t i = 0; i < pc_bits.size(); ++i) {
            if (st[pc_bits[i]]) m |= (uint32_t{1} << i);
        }
        return m;
    };

    struct ModeInfo {
        uint32_t mode = 0;
        int32_t cur_lit = 0; // cur_lit <=> (pc(cur) == mode)
        int32_t nxt_lit = 0; // nxt_lit <=> (pc(nxt) == mode)
        std::vector<uint32_t> alive_preds;
    };
    std::vector<ModeInfo> modes;
    std::unordered_map<uint32_t, size_t> mode_to_idx;

    auto encode_mode_lit = [&](uint32_t mode, const std::vector<int32_t>& state_sat) -> int32_t {
        if (pc_bits.size() == 1) {
            int32_t v = state_sat[pc_bits[0]];
            return (mode & 1u) ? v : -v;
        }
        int32_t m_lit = sat_->new_var();
        std::vector<int32_t> rev;
        rev.reserve(pc_bits.size() + 1);
        rev.push_back(m_lit);
        for (size_t i = 0; i < pc_bits.size(); ++i) {
            int32_t bl = ((mode >> i) & 1u) ? state_sat[pc_bits[i]] : -state_sat[pc_bits[i]];
            sat_->add_clause({-m_lit, bl});
            rev.push_back(-bl);
        }
        sat_->add_clause(rev);
        return m_lit;
    };

    auto add_mode = [&](uint32_t mode, const std::vector<uint8_t>* seed_state) -> size_t {
        size_t idx = modes.size();
        ModeInfo mi;
        mi.mode = mode;
        mi.cur_lit = encode_mode_lit(mode, rl.slot_sat[0]);
        mi.nxt_lit = encode_mode_lit(mode, rl.nxt_sat);
        if (seed_state) {
            for (size_t pid = 0; pid < preds.size(); ++pid) {
                if (eval_word_lemma_on_state(r, preds[pid].wl, *seed_state)) {
                    ensure_pred_encoded(pid);
                    mi.alive_preds.push_back(static_cast<uint32_t>(pid));
                }
            }
        }
        modes.push_back(std::move(mi));
        mode_to_idx[mode] = idx;
        return idx;
    };

    add_mode(init_mode, nullptr); // Mode 0 is init_mode with unconstrained BV vars

    constexpr uint32_t kMaxModes = 32;
    constexpr uint32_t kMaxPcCalls = 220;
    uint32_t pc_calls = 0;

    auto assert_cur_invariants = [&](int32_t h_act) {
        std::vector<int32_t> reach_cl;
        reach_cl.reserve(modes.size() + 1);
        reach_cl.push_back(-h_act);
        for (const ModeInfo& mi : modes) reach_cl.push_back(mi.cur_lit);
        sat_->add_clause(reach_cl);

        for (const ModeInfo& mi : modes) {
            for (uint32_t pid : mi.alive_preds) {
                sat_->add_clause({-h_act, -mi.cur_lit, preds[pid].cur_sat});
            }
        }
    };

    bool changed = true;
    while (changed) {
        changed = false;

        // Step 1: Discover any newly reachable PC mode from current reachable modes + invariants!
        while (true) {
            if (!pc_budget_ok() || ++pc_calls > kMaxPcCalls) return false;
            int32_t h_act = sat_->new_var();
            ++tmp_vars_since_simplify_;
            assert_cur_invariants(h_act);
            for (const ModeInfo& mi : modes) {
                sat_->add_clause({-h_act, -mi.nxt_lit});
            }
            sat_->assume(h_act);
            sat_->assume(rl.trans_to_lit);
            int sr = sat_solve();
            if (sr == SatSolver::SAT) {
                std::vector<uint8_t> st(rl.num_bits, 0u);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                }
                sat_->release_model();
                sat_->add_clause({-h_act});
                uint32_t m_new = decode_mode(st);
                if (mode_to_idx.count(m_new) || modes.size() >= kMaxModes) {
                    return false; // Mode cap exceeded
                }
                add_mode(m_new, &st);
                changed = true;
            } else {
                sat_->add_clause({-h_act});
                if (sr == SatSolver::UNKNOWN) return false;
                break;
            }
        }

        // Step 2: Refine alive word predicates in each non-init reachable mode!
        for (size_t mi_idx = 1; mi_idx < modes.size(); ++mi_idx) {
            while (!modes[mi_idx].alive_preds.empty()) {
                if (!pc_budget_ok() || ++pc_calls > kMaxPcCalls) return false;
                int32_t h_act = sat_->new_var();
                ++tmp_vars_since_simplify_;
                assert_cur_invariants(h_act);
                sat_->add_clause({-h_act, modes[mi_idx].nxt_lit});
                std::vector<int32_t> viol;
                viol.reserve(modes[mi_idx].alive_preds.size() + 1);
                viol.push_back(-h_act);
                for (uint32_t pid : modes[mi_idx].alive_preds) {
                    int32_t nl = -preds[pid].nxt_sat;
                    viol.push_back(nl);
                    sat_->set_phase(nl);
                }
                sat_->add_clause(viol);
                sat_->assume(h_act);
                sat_->assume(rl.trans_to_lit);
                int sr = sat_solve();
                for (uint32_t pid : modes[mi_idx].alive_preds) {
                    sat_->unphase(preds[pid].nxt_sat);
                }
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(rl.num_bits, 0u);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    sat_->add_clause({-h_act});
                    auto& ap = modes[mi_idx].alive_preds;
                    size_t before = ap.size();
                    ap.erase(std::remove_if(ap.begin(), ap.end(),
                                            [&](uint32_t pid) {
                                                return !eval_word_lemma_on_state(
                                                    r, preds[pid].wl, st);
                                            }),
                             ap.end());
                    if (ap.size() == before) {
                        ap.clear();
                    }
                    changed = true;
                } else {
                    sat_->add_clause({-h_act});
                    if (sr == SatSolver::UNKNOWN) return false;
                    break;
                }
            }
        }
    }

    // Fixedpoint reached cleanly! Commit reachable PC modes + per-mode WordLemmas into F_inf!
    handled_rels[r] = true;
    bool added_any = false;
    const uint32_t total_possible_modes = uint32_t{1} << pc_bits.size();
    if (modes.size() < total_possible_modes) {
        std::vector<int32_t> reach_cl;
        reach_cl.reserve(modes.size());
        pc_reach_modes_[r].reachable_mode_cubes.clear();
        for (const ModeInfo& mi : modes) {
            reach_cl.push_back(mi.cur_lit);
            pc_reach_modes_[r].reachable_mode_cubes.push_back(make_mode_cube(mi.mode));
        }
        sat_->add_clause(reach_cl);
        added_any = true;
    }

    for (size_t mi_idx = 1; mi_idx < modes.size(); ++mi_idx) {
        const ModeInfo& mi = modes[mi_idx];
        if (mi.alive_preds.empty()) continue;

        std::set<std::pair<uint32_t, uint32_t>> eq_set;
        std::unordered_map<uint32_t, uint64_t> min_ule, max_uge, min_sle, max_sge;
        for (uint32_t pid : mi.alive_preds) {
            const WordLemma& wl = preds[pid].wl;
            if (wl.kind == WordPredKind::Eq) {
                eq_set.insert({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)});
            } else if (wl.kind == WordPredKind::ConstUle) {
                auto [it, ins] = min_ule.emplace(wl.param1, wl.bound);
                if (!ins && wl.bound < it->second) it->second = wl.bound;
            } else if (wl.kind == WordPredKind::ConstUge) {
                auto [it, ins] = max_uge.emplace(wl.param1, wl.bound);
                if (!ins && wl.bound > it->second) it->second = wl.bound;
            } else if (wl.kind == WordPredKind::ConstSle) {
                auto [it, ins] = min_sle.emplace(wl.param1, wl.bound);
                if (!ins && bv_sle_u64(wl.bound, it->second, wl.width)) it->second = wl.bound;
            } else if (wl.kind == WordPredKind::ConstSge) {
                auto [it, ins] = max_sge.emplace(wl.param1, wl.bound);
                if (!ins && bv_sle_u64(it->second, wl.bound, wl.width)) it->second = wl.bound;
            }
        }

        // Prune AddSle/SleAdd when AddEq holds on the same (p1, p2, p3).
        std::set<std::tuple<uint32_t, uint32_t, uint32_t>> add_eq_set;
        for (uint32_t pid : mi.alive_preds) {
            const WordLemma& wl = preds[pid].wl;
            if (wl.kind == WordPredKind::AddEq) {
                add_eq_set.insert({wl.param1, wl.param2, wl.param3});
            }
        }

        Cube mcube = make_mode_cube(mi.mode);
        for (uint32_t pid : mi.alive_preds) {
            WordLemma wl = preds[pid].wl;
            if (wl.kind == WordPredKind::Ule || wl.kind == WordPredKind::Sle) {
                if (eq_set.count({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)})) {
                    continue;
                }
            } else if (wl.kind == WordPredKind::AddSle || wl.kind == WordPredKind::SleAdd) {
                if (add_eq_set.count({wl.param1, wl.param2, wl.param3})) continue;
            } else if (wl.kind == WordPredKind::ConstUle && wl.bound != min_ule[wl.param1]) {
                continue;
            } else if (wl.kind == WordPredKind::ConstUge && wl.bound != max_uge[wl.param1]) {
                continue;
            } else if (wl.kind == WordPredKind::ConstSle && wl.bound != min_sle[wl.param1]) {
                continue;
            } else if (wl.kind == WordPredKind::ConstSge && wl.bound != max_sge[wl.param1]) {
                continue;
            }
            wl.pc_mode = PcGuardMode::RequirePc;
            wl.pc_cube = mcube;
            sat_->add_clause({-mi.cur_lit, preds[pid].cur_sat});
            word_inf_lemmas_[r].push_back(std::move(wl));
            ++word_lemmas_learned_;
            added_any = true;
        }
    }

    if (added_any) {
        tmp_vars_since_simplify_ = 0;
        (void)sat_->simplify();
        if (!check_timed_out()) {
            sat_->assume(bad_any_lit_);
            int bres = sat_solve();
            if (bres == SatSolver::UNSAT) {
                build_solution_from_fixedpoint(max_frame_, res);
                return true;
            }
            if (bres == SatSolver::SAT) {
                sat_->release_model();
            }
        }
    }

    // Stage 2 (Additive 3-var per-mode Houdini on top of committed Stage 1 F_inf!):
    // Runs ONLY for compact VMT loops (3..5 BV params, <= 12 modes) where Stage 1 did not
    // yet prove safety (e.g. two-phase counter loops needing `p1 + p2 >=s p3` / `p1 + p2 == p3`).
    if (has_signed_cmp && bv_params.size() >= 3 && bv_params.size() <= 5 &&
        modes.size() >= 2 && modes.size() <= 12 && !check_timed_out()) {
        const auto st2_start = std::chrono::steady_clock::now();
        auto st2_budget_ok = [&]() -> bool {
            if (check_timed_out()) return false;
            double ms = std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - st2_start)
                            .count();
            return ms < 220.0;
        };

        std::vector<SharedPred> add_preds;
        for (size_t i = 0; i < bv_params.size(); ++i) {
            uint32_t p1 = bv_params[i];
            uint32_t w1 = rl.params[p1].width;
            for (size_t j = i + 1; j < bv_params.size(); ++j) {
                uint32_t p2 = bv_params[j];
                if (rl.params[p2].width != w1) continue;
                for (size_t k = 0; k < bv_params.size(); ++k) {
                    if (k == i || k == j) continue;
                    uint32_t p3 = bv_params[k];
                    if (rl.params[p3].width != w1) continue;
                    add_preds.push_back(
                        {{WordPredKind::AddEq, p1, p2, w1, 0, PcGuardMode::None, {}, p3}, 0, 0});
                    add_preds.push_back(
                        {{WordPredKind::AddSle, p1, p2, w1, 0, PcGuardMode::None, {}, p3}, 0, 0});
                    add_preds.push_back(
                        {{WordPredKind::SleAdd, p1, p2, w1, 0, PcGuardMode::None, {}, p3}, 0, 0});
                }
            }
        }
        if (!add_preds.empty()) {
            auto ensure_add_enc = [&](size_t pid) {
                if (add_preds[pid].cur_sat == 0) {
                    add_preds[pid].cur_sat =
                        enc_->encode(build_word_lemma_aig(r, add_preds[pid].wl, rl.slot_aig[0]));
                    add_preds[pid].nxt_sat =
                        enc_->encode(build_word_lemma_aig(r, add_preds[pid].wl, rl.nxt_aig));
                }
            };

            // Re-discover reachable modes starting from init_mode (so Stage 2 can prune modes
            // that become unreachable once additive invariants are known!).
            std::vector<ModeInfo> m2;
            std::unordered_map<uint32_t, size_t> m2_idx;
            auto add_m2 = [&](uint32_t mode, const std::vector<uint8_t>* seed) {
                size_t idx = m2.size();
                ModeInfo mi;
                mi.mode = mode;
                mi.cur_lit = encode_mode_lit(mode, rl.slot_sat[0]);
                mi.nxt_lit = encode_mode_lit(mode, rl.nxt_sat);
                if (seed) {
                    for (size_t pid = 0; pid < add_preds.size(); ++pid) {
                        if (eval_word_lemma_on_state(r, add_preds[pid].wl, *seed)) {
                            ensure_add_enc(pid);
                            mi.alive_preds.push_back(static_cast<uint32_t>(pid));
                        }
                    }
                }
                m2.push_back(std::move(mi));
                m2_idx[mode] = idx;
            };
            add_m2(init_mode, nullptr);

            uint32_t st2_calls = 0;
            bool st2_ok = true;
            bool st2_changed = true;
            while (st2_changed && st2_ok) {
                st2_changed = false;
                // Discover reachable modes under Stage 1 (already in SAT) + Stage 2 candidates.
                while (true) {
                    if (!st2_budget_ok() || ++st2_calls > 120u) {
                        st2_ok = false;
                        break;
                    }
                    int32_t h_act = sat_->new_var();
                    ++tmp_vars_since_simplify_;
                    std::vector<int32_t> rc;
                    rc.push_back(-h_act);
                    for (const ModeInfo& mi : m2) rc.push_back(mi.cur_lit);
                    sat_->add_clause(rc);
                    for (const ModeInfo& mi : m2) {
                        for (uint32_t pid : mi.alive_preds) {
                            sat_->add_clause({-h_act, -mi.cur_lit, add_preds[pid].cur_sat});
                        }
                        sat_->add_clause({-h_act, -mi.nxt_lit});
                    }
                    sat_->assume(h_act);
                    sat_->assume(rl.trans_to_lit);
                    int sr = sat_solve();
                    if (sr == SatSolver::SAT) {
                        std::vector<uint8_t> st(rl.num_bits, 0u);
                        for (uint32_t b = 0; b < rl.num_bits; ++b) {
                            st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                        }
                        sat_->release_model();
                        sat_->add_clause({-h_act});
                        uint32_t mn = decode_mode(st);
                        if (m2_idx.count(mn) || m2.size() >= 16u) {
                            st2_ok = false;
                            break;
                        }
                        add_m2(mn, &st);
                        st2_changed = true;
                    } else {
                        sat_->add_clause({-h_act});
                        if (sr == SatSolver::UNKNOWN) st2_ok = false;
                        break;
                    }
                }
                if (!st2_ok) break;

                for (size_t mi_idx = 1; mi_idx < m2.size() && st2_ok; ++mi_idx) {
                    while (!m2[mi_idx].alive_preds.empty()) {
                        if (!st2_budget_ok() || ++st2_calls > 120u) {
                            st2_ok = false;
                            break;
                        }
                        int32_t h_act = sat_->new_var();
                        ++tmp_vars_since_simplify_;
                        std::vector<int32_t> rc;
                        rc.push_back(-h_act);
                        for (const ModeInfo& mi : m2) rc.push_back(mi.cur_lit);
                        sat_->add_clause(rc);
                        for (const ModeInfo& mi : m2) {
                            for (uint32_t pid : mi.alive_preds) {
                                sat_->add_clause({-h_act, -mi.cur_lit, add_preds[pid].cur_sat});
                            }
                        }
                        sat_->add_clause({-h_act, m2[mi_idx].nxt_lit});
                        std::vector<int32_t> viol;
                        viol.push_back(-h_act);
                        for (uint32_t pid : m2[mi_idx].alive_preds) {
                            int32_t nl = -add_preds[pid].nxt_sat;
                            viol.push_back(nl);
                            sat_->set_phase(nl);
                        }
                        sat_->add_clause(viol);
                        sat_->assume(h_act);
                        sat_->assume(rl.trans_to_lit);
                        int sr = sat_solve();
                        for (uint32_t pid : m2[mi_idx].alive_preds) {
                            sat_->unphase(add_preds[pid].nxt_sat);
                        }
                        if (sr == SatSolver::SAT) {
                            std::vector<uint8_t> st(rl.num_bits, 0u);
                            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                                st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                            }
                            sat_->release_model();
                            sat_->add_clause({-h_act});
                            auto& ap = m2[mi_idx].alive_preds;
                            size_t before = ap.size();
                            ap.erase(std::remove_if(ap.begin(), ap.end(),
                                                    [&](uint32_t pid) {
                                                        return !eval_word_lemma_on_state(
                                                            r, add_preds[pid].wl, st);
                                                    }),
                                     ap.end());
                            if (ap.size() == before) ap.clear();
                            st2_changed = true;
                        } else {
                            sat_->add_clause({-h_act});
                            if (sr == SatSolver::UNKNOWN) st2_ok = false;
                            break;
                        }
                    }
                }
            }

            if (st2_ok) {
                bool st2_added = false;
                if (m2.size() < modes.size()) {
                    std::vector<int32_t> rc;
                    pc_reach_modes_[r].reachable_mode_cubes.clear();
                    for (const ModeInfo& mi : m2) {
                        rc.push_back(mi.cur_lit);
                        pc_reach_modes_[r].reachable_mode_cubes.push_back(
                            make_mode_cube(mi.mode));
                    }
                    sat_->add_clause(rc);
                    st2_added = true;
                }
                for (size_t mi_idx = 1; mi_idx < m2.size(); ++mi_idx) {
                    const ModeInfo& mi = m2[mi_idx];
                    if (mi.alive_preds.empty()) continue;
                    std::set<std::tuple<uint32_t, uint32_t, uint32_t>> eq3;
                    for (uint32_t pid : mi.alive_preds) {
                        const WordLemma& wl = add_preds[pid].wl;
                        if (wl.kind == WordPredKind::AddEq) {
                            eq3.insert({wl.param1, wl.param2, wl.param3});
                        }
                    }
                    Cube mcube = make_mode_cube(mi.mode);
                    for (uint32_t pid : mi.alive_preds) {
                        WordLemma wl = add_preds[pid].wl;
                        if ((wl.kind == WordPredKind::AddSle ||
                             wl.kind == WordPredKind::SleAdd) &&
                            eq3.count({wl.param1, wl.param2, wl.param3})) {
                            continue;
                        }
                        wl.pc_mode = PcGuardMode::RequirePc;
                        wl.pc_cube = mcube;
                        sat_->add_clause({-mi.cur_lit, add_preds[pid].cur_sat});
                        word_inf_lemmas_[r].push_back(std::move(wl));
                        ++word_lemmas_learned_;
                        st2_added = true;
                    }
                }
                if (st2_added && !check_timed_out()) {
                    tmp_vars_since_simplify_ = 0;
                    (void)sat_->simplify();
                    sat_->assume(bad_any_lit_);
                    int bres = sat_solve();
                    if (bres == SatSolver::UNSAT) {
                        build_solution_from_fixedpoint(max_frame_, res);
                        return true;
                    }
                    if (bres == SatSolver::SAT) sat_->release_model();
                }
            }
        }
    }
    return false;
}

// Fast bounded concrete forward witness rollout (<= 15ms):
// Catches deterministic / shallow BV UNSAT loops (e.g. modular multiplication wrap-around)
// and pre-populates `witnesses_` for IC3 reuse.
bool BitIc3Engine::run_forward_witness_rollout(BitIc3Result& res) {
    if (rels_.empty() || aig_.num_nodes() > 60000 || check_timed_out()) return false;
    const auto start = std::chrono::steady_clock::now();
    auto budget_ok = [&]() -> bool {
        if (check_timed_out()) return false;
        double ms = std::chrono::duration<double, std::milli>(
                        std::chrono::steady_clock::now() - start)
                        .count();
        return ms < 20.0;
    };

    // Seed 1 concrete Init witness per has_sat_fact relation.
    std::vector<uint32_t> frontier;
    for (size_t r = 0; r < rels_.size(); ++r) {
        const RelLayout& rl = rels_[r];
        if (rl.fact_subs.empty() || !budget_ok()) continue;
        int32_t fired_fi = -1;
        std::vector<uint8_t> st;
        int sr = check_init_intersects(static_cast<uint32_t>(r), {}, &fired_fi, &st);
        if (sr == SatSolver::SAT && fired_fi >= 0) {
            int32_t wi = add_witness(
                static_cast<uint32_t>(r),
                fact_subs_[static_cast<size_t>(fired_fi)].orig_clause_id,
                std::move(st), {});
            frontier.push_back(static_cast<uint32_t>(wi));
        }
    }
    if (frontier.empty()) return false;

    // Precompute outgoing single-body transitions per relation.
    std::vector<std::vector<uint32_t>> out_lin_trans(rels_.size());
    for (size_t ti = 0; ti < trans_subs_.size(); ++ti) {
        if (trans_subs_[ti].body_slots.size() == 1) {
            out_lin_trans[trans_subs_[ti].body_slots[0].rel_id].push_back(
                static_cast<uint32_t>(ti));
        }
    }

    uint32_t rollout_calls = 0;
    constexpr uint32_t kMaxRolloutCalls = 64;
    for (uint32_t step = 0; step < 24 && !frontier.empty() && rollout_calls < kMaxRolloutCalls;
         ++step) {
        if (!budget_ok()) break;
        std::vector<uint32_t> next_frontier;
        const size_t lim = std::min<size_t>(frontier.size(), 2);
        for (size_t fi = 0; fi < lim && rollout_calls < kMaxRolloutCalls; ++fi) {
            if (!budget_ok()) break;
            const uint32_t wi = frontier[fi];
            const uint32_t r = witnesses_[wi].rel_id;
            const RelLayout& rl = rels_[r];
            const std::vector<uint8_t> st = witnesses_[wi].state;

            // Check if any single-body query on `r` fires directly on `st`!
            for (uint32_t qi : rl.query_subs) {
                const QuerySub& qs = query_subs_[qi];
                if (qs.body_slots.size() != 1) continue;
                if (!budget_ok() || ++rollout_calls > kMaxRolloutCalls) break;
                sat_->assume(qs.sel_lit);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    sat_->assume(st[b] ? rl.slot_sat[0][b] : -rl.slot_sat[0][b]);
                }
                int qr = sat_solve();
                if (qr == SatSolver::SAT) {
                    sat_->release_model();
                    return finish_cex_from_query_witnesses(
                        qi, {static_cast<int32_t>(wi)}, res);
                }
            }

            // Take 1 concrete step along outgoing linear transitions (try up to 2).
            size_t tried = 0;
            for (uint32_t ti : out_lin_trans[r]) {
                if (tried >= 2 || rollout_calls >= kMaxRolloutCalls || !budget_ok()) break;
                ++rollout_calls;
                const size_t before_w = witnesses_.size();
                int32_t nwi = replay_trans_witness(ti, {static_cast<int32_t>(wi)}, {});
                if (nwi >= 0 && static_cast<size_t>(nwi) >= before_w) {
                    next_frontier.push_back(static_cast<uint32_t>(nwi));
                    ++tried;
                }
            }
        }
        frontier.swap(next_frontier);
    }
    return false;
}

bool BitIc3Engine::run_word_houdini(BitIc3Result& res, const std::vector<bool>& skip_rels) {
    if (!cfg_.use_word_houdini || rels_.empty() || total_state_bits_ > 1024 ||
        aig_.num_nodes() > 35000 || rels_.size() > 16 || check_timed_out()) {
        return false;
    }
    const auto w_start = std::chrono::steady_clock::now();
    auto w_budget_ok = [&]() -> bool {
        if (check_timed_out()) return false;
        double ms = std::chrono::duration<double, std::milli>(
                        std::chrono::steady_clock::now() - w_start)
                        .count();
        return ms < 150.0;
    };

    const size_t nrels = rels_.size();
    const auto prob_consts = collect_problem_bv_constants(prob_);

    // 1. Identify candidate live BV params, PC-guards (for VMT), and initial samples per rel.
    std::vector<std::vector<uint32_t>> bv_params(nrels);
    std::vector<Cube> excluded_pc(nrels);
    std::vector<std::vector<std::vector<uint8_t>>> samples(nrels);
    bool any_bv_rel = false;

    for (size_t r = 0; r < nrels; ++r) {
        if (r < skip_rels.size() && skip_rels[r]) continue;
        const RelLayout& rl = rels_[r];
        if (!rl.reaches_query || !rl.fwd_reachable) continue;
        if (r < houdini_reachable_.size() && !houdini_reachable_[r]) continue;

        for (size_t p = 0; p < rl.params.size(); ++p) {
            const ParamLayout& pl = rl.params[p];
            if (!pl.is_bool && pl.width >= 2 && pl.width <= 64 &&
                param_all_bits_live(static_cast<uint32_t>(r), static_cast<uint32_t>(p))) {
                bv_params[r].push_back(static_cast<uint32_t>(p));
                if (bv_params[r].size() >= 16) break;
            }
        }
        if (bv_params[r].empty()) continue;
        any_bv_rel = true;

        // Detect VMT init-PC pattern: all live Bool params fixed in Init, while at least one
        // BV param is unconstrained across all bits in Init!
        if (rl.has_sat_fact && r < init_domain_.size() &&
            init_domain_[r].size() == rl.num_bits) {
            Cube pc_cube;
            bool all_bools_fixed = true;
            uint32_t n_live_bools = 0;
            for (size_t p = 0; p < rl.params.size(); ++p) {
                if (!rl.params[p].is_bool) continue;
                uint32_t cb = rl.orig_to_live[rl.params[p].orig_bit_offset];
                if (cb == UINT32_MAX) continue;
                ++n_live_bools;
                uint8_t dom = init_domain_[r][cb];
                if (dom == 1u) pc_cube.push_back(mk_bit_lit(cb, true));
                else if (dom == 2u) pc_cube.push_back(mk_bit_lit(cb, false));
                else {
                    all_bools_fixed = false;
                    break;
                }
            }
            bool any_free_bv = false;
            for (uint32_t p : bv_params[r]) {
                const ParamLayout& pl = rl.params[p];
                bool all_free = true;
                for (uint32_t lb = 0; lb < pl.width; ++lb) {
                    uint32_t cb = rl.orig_to_live[pl.orig_bit_offset + lb];
                    if (init_domain_[r][cb] != 3u) {
                        all_free = false;
                        break;
                    }
                }
                if (all_free) {
                    any_free_bv = true;
                    break;
                }
            }
            if (all_bools_fixed && n_live_bools >= 1 && n_live_bools <= 10 &&
                any_free_bv && rl.has_self_loop) {
                std::sort(pc_cube.begin(), pc_cube.end());
                excluded_pc[r] = std::move(pc_cube);
            }
        }

        if (excluded_pc[r].empty()) {
            samples[r] = init_samples_[r];
        } else if (!rl.incoming_trans.empty()) {
            // Collect up to 8 concrete 1-step post-init_pc sample states!
            int32_t tmp = sat_->new_var();
            ++tmp_vars_since_simplify_;
            std::vector<int32_t> not_pc;
            not_pc.reserve(excluded_pc[r].size() + 1);
            not_pc.push_back(-tmp);
            for (BitLit l : excluded_pc[r]) {
                not_pc.push_back(to_nxt_sat(static_cast<uint32_t>(r), bit_lit_neg(l)));
            }
            sat_->add_clause(not_pc);

            for (int si = 0; si < 6 && !check_timed_out(); ++si) {
                sat_->assume(act_f_[0]);
                sat_->assume(rl.trans_to_lit);
                sat_->assume(tmp);
                int sr = sat_solve();
                if (sr != SatSolver::SAT) break;
                std::vector<uint8_t> st(rl.num_bits, 0u);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    st[b] = (sat_->value(rl.nxt_sat[b]) > 0) ? 1u : 0u;
                }
                sat_->release_model();
                // Block exact state on next sample for diversity
                std::vector<int32_t> blk;
                blk.reserve(rl.num_bits + 1);
                blk.push_back(-tmp);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    blk.push_back(st[b] ? -rl.nxt_sat[b] : rl.nxt_sat[b]);
                }
                sat_->add_clause(blk);
                samples[r].push_back(std::move(st));
            }
            sat_->add_clause({-tmp});
        }
    }
    if (!any_bv_rel) return false;

    // 2. Binary-search tight Init BV interval discovery (for unconditional has_sat_fact rels).
    std::vector<std::unordered_map<uint32_t, std::vector<uint64_t>>> bs_bounds(nrels);
    uint32_t bs_calls = 0;
    constexpr uint32_t kMaxBsCalls = 96;

    for (size_t r = 0; r < nrels && bs_calls < kMaxBsCalls; ++r) {
        const RelLayout& rl = rels_[r];
        if (!rl.has_sat_fact || !excluded_pc[r].empty() || samples[r].empty()) continue;
        const size_t n_bs = std::min<size_t>(bv_params[r].size(), 6);
        for (size_t pi = 0; pi < n_bs && bs_calls < kMaxBsCalls; ++pi) {
            if (check_timed_out()) return false;
            const uint32_t p = bv_params[r][pi];
            const uint32_t w = rl.params[p].width;
            const uint64_t mask = bv_mask_u64(w);
            const uint64_t sbit = bv_sign_bit_u64(w);
            const uint64_t smax = sbit - 1u;

            uint64_t u_lo_s = mask, u_hi_s = 0;
            uint64_t s_lo_s = smax, s_hi_s = sbit;
            for (const auto& st : samples[r]) {
                uint64_t v = eval_param_u64(static_cast<uint32_t>(r), p, st);
                if (v < u_lo_s) u_lo_s = v;
                if (v > u_hi_s) u_hi_s = v;
                if (bv_sle_u64(v, s_lo_s, w)) s_lo_s = v;
                if (bv_sle_u64(s_hi_s, v, w)) s_hi_s = v;
            }

            Bits pbits = extract_param_aig_bits(static_cast<uint32_t>(r), p, rl.slot_aig[0]);
            auto check_init_gt_u = [&](uint64_t thresh, uint64_t& out_val) -> int {
                AigLit gt = bb_.bv_ult(bb_.bv_const(BigInt(thresh), w), pbits);
                int32_t gsat = enc_->encode(gt);
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(gsat);
                ++bs_calls;
                int sr = sat_solve();
                if (sr == SatSolver::SAT) {
                    std::vector<uint8_t> st(rl.num_bits, 0u);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        st[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                    }
                    sat_->release_model();
                    out_val = eval_param_u64(static_cast<uint32_t>(r), p, st);
                    if (samples[r].size() < 24) samples[r].push_back(std::move(st));
                }
                return sr;
            };

            // Binary search tight unsigned upper bound in Init (fast 1-call skip if unbounded!).
            if (u_hi_s < mask && bs_calls + 2 < kMaxBsCalls) {
                // Quick check: is max value `mask` achievable in Init?
                AigLit eq_max = bb_.bv_eq(pbits, bb_.bv_const(BigInt(mask), w));
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(enc_->encode(eq_max));
                ++bs_calls;
                int rmax = sat_solve();
                if (rmax == SatSolver::SAT) {
                    sat_->release_model();
                } else if (rmax == SatSolver::UNSAT) {
                    uint64_t lo = u_hi_s;
                    uint64_t hi = mask - 1u;
                    uint64_t got = 0;
                    // First check if lo is ALREADY exact max!
                    int r0 = check_init_gt_u(lo, got);
                    if (r0 == SatSolver::UNSAT) {
                        hi = lo;
                    } else if (r0 == SatSolver::SAT) {
                        lo = std::max(lo + 1u, got);
                        for (int step = 0; step < 12 && lo < hi && bs_calls < kMaxBsCalls; ++step) {
                            uint64_t mid = lo + (hi - lo) / 2u;
                            int rm = check_init_gt_u(mid, got);
                            if (rm == SatSolver::UNSAT) {
                                hi = mid;
                            } else if (rm == SatSolver::SAT) {
                                lo = std::max(mid + 1u, got);
                            } else {
                                break;
                            }
                        }
                    }
                    if (hi < mask) {
                        bs_bounds[r][p].push_back(hi);
                        if (hi + 1u < mask) bs_bounds[r][p].push_back(hi + 1u);
                    }
                }
            }

            // Quick unsigned lower bound check if u_lo_s > 0.
            if (u_lo_s > 0 && bs_calls + 2 < kMaxBsCalls) {
                AigLit lt = bb_.bv_ult(pbits, bb_.bv_const(BigInt(u_lo_s), w));
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(enc_->encode(lt));
                ++bs_calls;
                int rlt = sat_solve();
                if (rlt == SatSolver::UNSAT) {
                    bs_bounds[r][p].push_back(u_lo_s);
                } else if (rlt == SatSolver::SAT) {
                    sat_->release_model();
                }
            }

            // Quick signed lower/upper bound check if tight on samples.
            if (s_lo_s != sbit && bs_calls + 2 < kMaxBsCalls) {
                AigLit slt = bb_.bv_slt(pbits, bb_.bv_const(BigInt(s_lo_s), w));
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(enc_->encode(slt));
                ++bs_calls;
                int rslt = sat_solve();
                if (rslt == SatSolver::UNSAT) {
                    bs_bounds[r][p].push_back(s_lo_s);
                } else if (rslt == SatSolver::SAT) {
                    sat_->release_model();
                }
            }
            if (s_hi_s != smax && bs_calls + 2 < kMaxBsCalls) {
                AigLit sgt = bb_.bv_slt(bb_.bv_const(BigInt(s_hi_s), w), pbits);
                sat_->assume(rl.slot_init_any_lit[0]);
                sat_->assume(enc_->encode(sgt));
                ++bs_calls;
                int rsgt = sat_solve();
                if (rsgt == SatSolver::UNSAT) {
                    bs_bounds[r][p].push_back(s_hi_s);
                } else if (rsgt == SatSolver::SAT) {
                    sat_->release_model();
                }
            }
        }
    }

    // 3. Build sample-filtered WordLemma candidate pool per relation.
    struct CandEntry {
        WordLemma wl;
        bool alive = true;
        std::vector<int32_t> slot_sat; // per slot s
        int32_t nxt_sat = 0;
    };
    std::vector<std::vector<CandEntry>> cands(nrels);
    bool any_cand = false;

    for (size_t r = 0; r < nrels; ++r) {
        if (bv_params[r].empty()) continue;
        const RelLayout& rl = rels_[r];
        const auto& smps = samples[r];
        auto try_add = [&](WordLemma wl) {
            if (cands[r].size() >= 140) return;
            for (const auto& st : smps) {
                if (!eval_word_lemma_on_state(static_cast<uint32_t>(r), wl, st)) return;
            }
            cands[r].push_back({std::move(wl), true, {}, 0});
        };

        const Cube& pc = excluded_pc[r];
        const PcGuardMode pmode = pc.empty() ? PcGuardMode::None : PcGuardMode::ExcludePc;
        // Pairwise relational candidates: Eq, Ule, Sle
        for (size_t i = 0; i < bv_params[r].size(); ++i) {
            uint32_t p1 = bv_params[r][i];
            uint32_t w1 = rl.params[p1].width;
            for (size_t j = i + 1; j < bv_params[r].size(); ++j) {
                uint32_t p2 = bv_params[r][j];
                if (rl.params[p2].width != w1) continue;
                try_add({WordPredKind::Eq, p1, p2, w1, 0, pmode, pc});
                try_add({WordPredKind::Sle, p1, p2, w1, 0, pmode, pc});
                try_add({WordPredKind::Sle, p2, p1, w1, 0, pmode, pc});
                try_add({WordPredKind::Ule, p1, p2, w1, 0, pmode, pc});
                try_add({WordPredKind::Ule, p2, p1, w1, 0, pmode, pc});
            }
        }

        // Per-parameter constant/interval bounds (sign/non-negativity, problem consts, BS bounds)
        for (uint32_t p : bv_params[r]) {
            const uint32_t w = rl.params[p].width;
            const uint64_t mask = bv_mask_u64(w);
            const uint64_t sbit = bv_sign_bit_u64(w);
            const uint64_t smax = sbit - 1u;

            std::vector<uint64_t> cvals = {0u, 1u};
            if (auto it = prob_consts.find(w); it != prob_consts.end()) {
                cvals.insert(cvals.end(), it->second.begin(), it->second.end());
            }
            if (auto it = bs_bounds[r].find(p); it != bs_bounds[r].end()) {
                cvals.insert(cvals.end(), it->second.begin(), it->second.end());
            }
            std::sort(cvals.begin(), cvals.end());
            cvals.erase(std::unique(cvals.begin(), cvals.end()), cvals.end());
            if (cvals.size() > 10) cvals.resize(10);

            // Prioritize signed non-negativity (p >=s 0) and positivity (p >=s 1) first!
            try_add({WordPredKind::ConstSge, p, 0, w, 0u, pmode, pc});
            if (smax >= 1u) try_add({WordPredKind::ConstSge, p, 0, w, 1u, pmode, pc});
            for (uint64_t cv : cvals) {
                if (cv != 0u && cv != 1u && cv != sbit) {
                    try_add({WordPredKind::ConstSge, p, 0, w, cv, pmode, pc});
                }
                if (cv != smax) try_add({WordPredKind::ConstSle, p, 0, w, cv, pmode, pc});
                if (cv != mask) try_add({WordPredKind::ConstUle, p, 0, w, cv, pmode, pc});
                if (cv != 0u) try_add({WordPredKind::ConstUge, p, 0, w, cv, pmode, pc});
            }
        }

        if (!cands[r].empty()) any_cand = true;
    }
    if (!any_cand) return false;

    constexpr uint32_t kMaxWordSatCalls = 180;
    uint32_t w_calls = 0;

    // 4. Phase W-Init: verify unconditional candidates against Init(r).
    for (size_t r = 0; r < nrels; ++r) {
        if (cands[r].empty() || !excluded_pc[r].empty()) continue;
        const RelLayout& rl = rels_[r];
        if (!rl.has_sat_fact) continue;

        for (CandEntry& ce : cands[r]) {
            ce.slot_sat.assign(rl.max_body_mult, 0);
            AigLit a0 = build_word_lemma_aig(static_cast<uint32_t>(r), ce.wl, rl.slot_aig[0]);
            ce.slot_sat[0] = enc_->encode(a0);
        }

        while (true) {
            std::vector<int32_t> viol;
            for (const CandEntry& ce : cands[r]) {
                if (ce.alive) viol.push_back(-ce.slot_sat[0]);
            }
            if (viol.empty()) break;
            if (!w_budget_ok() || ++w_calls > kMaxWordSatCalls) return false;

            int32_t tmp = sat_->new_var();
            ++tmp_vars_since_simplify_;
            viol.push_back(-tmp);
            sat_->add_clause(viol);
            sat_->assume(rl.slot_init_any_lit[0]);
            sat_->assume(tmp);
            int sr = sat_solve();
            if (sr == SatSolver::SAT) {
                std::vector<uint8_t> st(rl.num_bits, 0u);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    st[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
                }
                sat_->release_model();
                sat_->add_clause({-tmp});
                bool dropped = false;
                for (CandEntry& ce : cands[r]) {
                    if (ce.alive &&
                        !eval_word_lemma_on_state(static_cast<uint32_t>(r), ce.wl, st)) {
                        ce.alive = false;
                        dropped = true;
                    }
                }
                if (!dropped) {
                    // Defensive fallback against unexpected model discrepancy.
                    for (CandEntry& ce : cands[r]) ce.alive = false;
                    break;
                }
            } else {
                sat_->add_clause({-tmp});
                if (sr == SatSolver::UNKNOWN) return false;
                break;
            }
        }
    }

    // Encode surviving candidates on all body slots and nxt_aig.
    any_cand = false;
    for (size_t r = 0; r < nrels; ++r) {
        const RelLayout& rl = rels_[r];
        for (CandEntry& ce : cands[r]) {
            if (!ce.alive) continue;
            any_cand = true;
            if (ce.slot_sat.size() < rl.max_body_mult) {
                ce.slot_sat.assign(rl.max_body_mult, 0);
            }
            for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                if (ce.slot_sat[s] == 0) {
                    AigLit as = build_word_lemma_aig(
                        static_cast<uint32_t>(r), ce.wl, rl.slot_aig[s]);
                    ce.slot_sat[s] = enc_->encode(as);
                }
            }
            AigLit an = build_word_lemma_aig(static_cast<uint32_t>(r), ce.wl, rl.nxt_aig);
            ce.nxt_sat = enc_->encode(an);
        }
    }
    if (!any_cand) return false;

    // Precompute incoming body slots per target h.
    std::vector<std::vector<BodySlotRef>> incoming_slots(nrels);
    for (size_t h = 0; h < nrels; ++h) {
        auto& srcs = incoming_slots[h];
        for (uint32_t ti : rels_[h].incoming_trans) {
            for (const BodySlotRef& bs : trans_subs_[ti].body_slots) srcs.push_back(bs);
        }
        std::sort(srcs.begin(), srcs.end(), [](const BodySlotRef& a, const BodySlotRef& b) {
            return a.rel_id != b.rel_id ? a.rel_id < b.rel_id : a.slot < b.slot;
        });
        srcs.erase(
            std::unique(srcs.begin(), srcs.end(),
                        [](const BodySlotRef& a, const BodySlotRef& b) {
                            return a.rel_id == b.rel_id && a.slot == b.slot;
                        }),
            srcs.end());
    }

    // 5. Phase W-Trans: Unified monotone transition greatest fixedpoint!
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t h = 0; h < nrels; ++h) {
            const RelLayout& hrl = rels_[h];
            if (hrl.incoming_trans.empty()) continue;

            std::vector<int32_t> viol;
            for (const CandEntry& ce : cands[h]) {
                if (ce.alive) viol.push_back(-ce.nxt_sat);
            }
            if (viol.empty()) continue;
            if (!w_budget_ok() || ++w_calls > kMaxWordSatCalls) return false;

            int32_t w_act = sat_->new_var();
            ++tmp_vars_since_simplify_;
            for (const BodySlotRef& bs : incoming_slots[h]) {
                const uint32_t sr_id = bs.rel_id;
                int32_t act_b = rels_[sr_id].slot_active_lit[bs.slot];
                for (const CandEntry& ce : cands[sr_id]) {
                    if (ce.alive) {
                        sat_->add_clause({-w_act, -act_b, ce.slot_sat[bs.slot]});
                    }
                }
            }
            for (int32_t vl : viol) sat_->set_phase(vl);
            viol.push_back(-w_act);
            sat_->add_clause(viol);
            sat_->assume(w_act);
            sat_->assume(hrl.trans_to_lit);
            int sr = sat_solve();
            for (size_t vi = 0; vi + 1 < viol.size(); ++vi) {
                sat_->unphase(std::abs(viol[vi]));
            }
            if (sr == SatSolver::SAT) {
                std::vector<uint8_t> st(hrl.num_bits, 0u);
                for (uint32_t b = 0; b < hrl.num_bits; ++b) {
                    st[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
                }
                sat_->release_model();
                sat_->add_clause({-w_act});
                bool dropped = false;
                for (CandEntry& ce : cands[h]) {
                    if (ce.alive &&
                        !eval_word_lemma_on_state(static_cast<uint32_t>(h), ce.wl, st)) {
                        ce.alive = false;
                        dropped = true;
                        changed = true;
                    }
                }
                if (!dropped) {
                    for (CandEntry& ce : cands[h]) ce.alive = false;
                    changed = true;
                }
            } else {
                sat_->add_clause({-w_act});
                if (sr == SatSolver::UNKNOWN) return false;
            }
        }
    }

    // 6. Phase W-Commit: Fixedpoint reached! Prune redundant bounds & commit to F_inf!
    bool added_any = false;
    for (size_t r = 0; r < nrels; ++r) {
        const RelLayout& rl = rels_[r];
        std::vector<CandEntry*> kept;
        for (CandEntry& ce : cands[r]) {
            if (ce.alive) kept.push_back(&ce);
        }
        if (kept.empty()) continue;

        // Track equalities and tightest constant bounds per param.
        std::set<std::pair<uint32_t, uint32_t>> eq_set;
        std::unordered_map<uint32_t, uint64_t> min_ule, max_uge, min_sle, max_sge;
        std::unordered_map<uint32_t, uint32_t> p_width;

        for (const CandEntry* ce : kept) {
            const WordLemma& wl = ce->wl;
            p_width[wl.param1] = wl.width;
            if (wl.kind == WordPredKind::Eq) {
                eq_set.insert({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)});
            } else if (wl.kind == WordPredKind::ConstUle) {
                auto [it, ins] = min_ule.emplace(wl.param1, wl.bound);
                if (!ins && wl.bound < it->second) it->second = wl.bound;
            } else if (wl.kind == WordPredKind::ConstUge) {
                auto [it, ins] = max_uge.emplace(wl.param1, wl.bound);
                if (!ins && wl.bound > it->second) it->second = wl.bound;
            } else if (wl.kind == WordPredKind::ConstSle) {
                auto [it, ins] = min_sle.emplace(wl.param1, wl.bound);
                if (!ins && bv_sle_u64(wl.bound, it->second, wl.width)) it->second = wl.bound;
            } else if (wl.kind == WordPredKind::ConstSge) {
                auto [it, ins] = max_sge.emplace(wl.param1, wl.bound);
                if (!ins && bv_sle_u64(it->second, wl.bound, wl.width)) it->second = wl.bound;
            }
        }

        for (const CandEntry* ce : kept) {
            const WordLemma& wl = ce->wl;
            if (wl.kind == WordPredKind::Ule || wl.kind == WordPredKind::Sle) {
                if (eq_set.count({std::min(wl.param1, wl.param2), std::max(wl.param1, wl.param2)})) {
                    continue;
                }
            } else if (wl.kind == WordPredKind::ConstUle && wl.bound != min_ule[wl.param1]) {
                continue;
            } else if (wl.kind == WordPredKind::ConstUge && wl.bound != max_uge[wl.param1]) {
                continue;
            } else if (wl.kind == WordPredKind::ConstSle && wl.bound != min_sle[wl.param1]) {
                continue;
            } else if (wl.kind == WordPredKind::ConstSge && wl.bound != max_sge[wl.param1]) {
                continue;
            }

            // Assert permanently in SAT on every body slot of r!
            for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                if (rl.has_sat_fact) {
                    sat_->add_clause({ce->slot_sat[s]});
                } else {
                    sat_->add_clause({-rl.slot_active_lit[s], ce->slot_sat[s]});
                }
            }
            word_inf_lemmas_[r].push_back(wl);
            ++word_lemmas_learned_;
            added_any = true;
        }
    }

    if (added_any) {
        tmp_vars_since_simplify_ = 0;
        (void)sat_->simplify();
        if (!check_timed_out()) {
            sat_->assume(bad_any_lit_);
            int bres = sat_solve();
            if (bres == SatSolver::UNSAT) {
                build_solution_from_fixedpoint(max_frame_, res);
                return true;
            }
            if (bres == SatSolver::SAT) {
                sat_->release_model();
            }
        }
    }
    return false;
}


} // namespace helix::chc::bit_ic3_detail
