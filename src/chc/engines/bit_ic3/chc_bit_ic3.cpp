#include "chc/engines/bit_ic3/chc_bit_ic3.hpp"

#include "chc/engines/bit_ic3/chc_bit_ic3_internal.hpp"
#include "chc/chc_verifier.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <memory>
#include <queue>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::bit_ic3_detail {

BitIc3Engine::BitIc3Engine(const ChcProblem& prob,
             const BitIc3Config& cfg,
             const TimeoutHandler* timeout)
    : prob_(prob),
      th_(*prob.th),
      cfg_(cfg),
      timeout_(timeout),
      bb_(aig_) {}


BitIc3Result BitIc3Engine::run() {
    BitIc3Result res;
    if (!prob_.has_queries()) {
        res.status = LBool::SAT;
        for (const RelSym& r : prob_.rels) {
            res.solution.set(r.id, r.fn, r.canonical_params, th_.true_term());
        }
        return res;
    }

    NullLogger null_logger;
    sat_ = make_sat_solver(cfg_.sat_solver, th_, null_logger,
                           const_cast<TimeoutHandler*>(timeout_));
    if (!sat_) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "no-sat-backend";
        return res;
    }
    if (timeout_) {
        sat_->set_terminate(
            const_cast<TimeoutHandler*>(timeout_),
            [](void* st) -> int {
                const auto* thp = static_cast<const TimeoutHandler*>(st);
                return (thp && thp->is_termination_requested()) ? 1 : 0;
            });
    }
    enc_ = std::make_unique<AigCnfEncoder>(aig_, *sat_);
    enc_->set_term_req(const_cast<TimeoutHandler*>(timeout_));

    try {
        if (!encode_problem(res)) {
            res.total_state_bits = total_state_bits_;
            res.pruned_state_bits = pruned_state_bits_;
            res.aig_nodes_merged = aig_nodes_merged_;
            res.aig_nodes = aig_.num_nodes();
            res.sat_calls = sat_calls_;
            return res;
        }
    } catch (const bv::BvTimeout&) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        res.total_state_bits = total_state_bits_;
        res.pruned_state_bits = pruned_state_bits_;
        res.aig_nodes_merged = aig_nodes_merged_;
        res.aig_nodes = aig_.num_nodes();
        res.sat_calls = sat_calls_;
        return res;
    } catch (const AigLimitExceeded&) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "aig-limit";
        res.total_state_bits = total_state_bits_;
        res.pruned_state_bits = pruned_state_bits_;
        res.aig_nodes_merged = aig_nodes_merged_;
        res.aig_nodes = aig_.num_nodes();
        res.sat_calls = sat_calls_;
        return res;
    }

    res.total_state_bits = total_state_bits_;
    res.pruned_state_bits = pruned_state_bits_;
    res.aig_nodes_merged = aig_nodes_merged_;
    res.aig_nodes = aig_.num_nodes();

    if (res.status != LBool::UNKNOWN) {
        res.sat_calls = sat_calls_;
        return res;
    }

    try {
        run_ic3(res);
    } catch (const bv::BvTimeout&) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
    } catch (const AigLimitExceeded&) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "aig-limit";
    }

    res.max_level_reached = max_frame_;
    res.lemmas_learned = lemmas_learned_;
    res.word_lemmas_learned = word_lemmas_learned_;
    res.sat_calls = sat_calls_;
    res.aig_nodes = aig_.num_nodes();
    return res;
}


// =========================================================================
// BitIc3Engine: Ternary Simulation, Core SAT Queries & MIC/CTG
// =========================================================================

void BitIc3Engine::extract_reduced_cubes_multi(const std::vector<BodySlotRef>& body_slots,
                                 AigLit guard_aig,
                                 const std::vector<AigLit>* head_bits,
                                 const Cube* target_cube,
                                 std::vector<Cube>& out_cubes,
                                 std::vector<std::vector<uint8_t>>* out_full_states) {
    const size_t m = body_slots.size();
    out_cubes.assign(m, Cube{});

    std::vector<std::vector<uint8_t>> full_states(m);
    size_t total_live_bits = 0;
    for (size_t k = 0; k < m; ++k) {
        const RelLayout& rl = rels_[body_slots[k].rel_id];
        const uint32_t s = body_slots[k].slot;
        full_states[k].resize(rl.num_bits, 0);
        for (uint32_t b = 0; b < rl.num_bits; ++b) {
            full_states[k][b] = (sat_->value(rl.slot_sat[s][b]) > 0) ? 1u : 0u;
        }
        total_live_bits += rl.num_bits;
    }
    if (out_full_states) *out_full_states = full_states;

    auto fill_full_cubes = [&]() {
        for (size_t k = 0; k < m; ++k) {
            const uint32_t nb = static_cast<uint32_t>(full_states[k].size());
            out_cubes[k].clear();
            out_cubes[k].reserve(nb);
            for (uint32_t b = 0; b < nb; ++b) {
                out_cubes[k].push_back(mk_bit_lit(b, full_states[k][b] == 0u));
            }
        }
    };

    if (!cfg_.use_ternary_sim || total_live_bits == 0) {
        fill_full_cubes();
        return;
    }

    // 1. Collect target roots that must evaluate to 1.
    std::vector<AigLit> roots;
    if (guard_aig == AIG_FALSE) {
        fill_full_cubes();
        return;
    }
    if (guard_aig != AIG_TRUE) roots.push_back(guard_aig);
    if (head_bits && target_cube) {
        for (BitLit tl : *target_cube) {
            AigLit hb = (*head_bits)[bit_lit_var(tl)];
            AigLit req = bit_lit_is_neg(tl) ? aig_not(hb) : hb;
            if (req == AIG_FALSE) {
                fill_full_cubes();
                return;
            }
            if (req != AIG_TRUE) roots.push_back(req);
        }
    }
    if (roots.empty()) {
        return; // Empty cubes: holds unconditionally for all states of all body slots!
    }

    // Map (rel_id, slot) -> body index k in [0 .. m-1] for O(1) lookup.
    auto find_body_pos = [&](uint32_t r, uint32_t s) -> int32_t {
        for (size_t k = 0; k < m; ++k) {
            if (body_slots[k].rel_id == r && body_slots[k].slot == s) {
                return static_cast<int32_t>(k);
            }
        }
        return -1;
    };

    // 2. Collect Cone-of-Influence (COI) in topological order.
    const size_t total_nodes = aig_.num_nodes();
    if (coi_mark_.size() < total_nodes) {
        coi_mark_.resize(total_nodes, 0);
        node_to_coi_.resize(total_nodes, 0);
    }
    ++coi_gen_;
    if (coi_gen_ == 0) {
        std::fill(coi_mark_.begin(), coi_mark_.end(), 0);
        coi_gen_ = 1;
    }
    const uint32_t gen = coi_gen_;

    std::vector<AigLit> coi_nodes;
    struct WalkFrame {
        AigLit pos;
        bool post;
    };
    std::vector<WalkFrame> stk;
    stk.reserve(roots.size() * 2);
    for (AigLit r : roots) {
        AigLit rp = aig_var(r);
        size_t idx = static_cast<size_t>(rp - 2);
        if (coi_mark_[idx] != gen) stk.push_back({rp, false});
    }
    while (!stk.empty()) {
        auto [p, post] = stk.back();
        stk.pop_back();
        size_t idx = static_cast<size_t>(p - 2);
        if (coi_mark_[idx] == gen) continue;
        const auto& nd = aig_.node(p);
        if (nd.is_input() || post) {
            coi_mark_[idx] = gen;
            node_to_coi_[idx] = static_cast<uint32_t>(coi_nodes.size());
            coi_nodes.push_back(p);
        } else {
            stk.push_back({p, true});
            if (!aig_is_const(nd.right)) {
                AigLit rp = aig_var(nd.right);
                if (coi_mark_[static_cast<size_t>(rp - 2)] != gen) stk.push_back({rp, false});
            }
            if (!aig_is_const(nd.left)) {
                AigLit lp = aig_var(nd.left);
                if (coi_mark_[static_cast<size_t>(lp - 2)] != gen) stk.push_back({lp, false});
            }
        }
    }

    const uint32_t n_coi = static_cast<uint32_t>(coi_nodes.size());
    struct CoiGate {
        int32_t l_ci = -1;
        int32_t r_ci = -1;
        uint8_t l_const = 0;
        uint8_t r_const = 0;
        bool l_neg = false;
        bool r_neg = false;
        bool is_input = true;
        bool has_state_dep = false;
        int32_t body_pos = -1;
        uint32_t state_bit = 0;
    };
    std::vector<CoiGate> gates(n_coi);
    std::vector<uint8_t> val2(n_coi, 0);
    struct CoiStateBit {
        uint32_t body_pos;
        uint32_t rel_id;
        uint32_t bit_idx;
        uint32_t coi_idx;
    };
    std::vector<CoiStateBit> coi_state_bits;

    auto lit_val2 = [&](AigLit a) -> uint8_t {
        if (a == AIG_TRUE) return 1u;
        if (a == AIG_FALSE) return 0u;
        uint8_t v = val2[node_to_coi_[static_cast<size_t>(aig_var(a) - 2)]];
        return aig_is_neg(a) ? static_cast<uint8_t>(v ^ 1u) : v;
    };

    for (uint32_t ci = 0; ci < n_coi; ++ci) {
        AigLit p = coi_nodes[ci];
        const auto& nd = aig_.node(p);
        CoiGate& g = gates[ci];
        if (nd.is_input()) {
            g.is_input = true;
            size_t nid = static_cast<size_t>(p - 2);
            int32_t bpos = -1;
            if (nid < aig_node_owner_.size() && aig_node_owner_[nid].rel_id != UINT32_MAX) {
                bpos = find_body_pos(aig_node_owner_[nid].rel_id, aig_node_owner_[nid].slot);
            }
            if (bpos >= 0) {
                uint32_t sb = aig_node_owner_[nid].bit_idx;
                g.body_pos = bpos;
                g.state_bit = sb;
                g.has_state_dep = true;
                val2[ci] = full_states[static_cast<size_t>(bpos)][sb];
                coi_state_bits.push_back({static_cast<uint32_t>(bpos),
                                          aig_node_owner_[nid].rel_id, sb, ci});
            } else {
                int32_t sv = enc_->encoded_sat_lit(p);
                val2[ci] = (sv != 0 && sat_->value(sv) > 0) ? 1u : 0u;
                g.has_state_dep = false;
            }
        } else {
            g.is_input = false;
            if (aig_is_const(nd.left)) {
                g.l_ci = -1;
                g.l_const = (nd.left == AIG_TRUE) ? 1u : 0u;
            } else {
                g.l_ci = static_cast<int32_t>(node_to_coi_[static_cast<size_t>(aig_var(nd.left) - 2)]);
                g.l_neg = aig_is_neg(nd.left);
            }
            if (aig_is_const(nd.right)) {
                g.r_ci = -1;
                g.r_const = (nd.right == AIG_TRUE) ? 1u : 0u;
            } else {
                g.r_ci = static_cast<int32_t>(node_to_coi_[static_cast<size_t>(aig_var(nd.right) - 2)]);
                g.r_neg = aig_is_neg(nd.right);
            }
            uint8_t lv = (g.l_ci < 0) ? g.l_const
                                      : (g.l_neg ? static_cast<uint8_t>(val2[g.l_ci] ^ 1u)
                                                 : val2[g.l_ci]);
            uint8_t rv = (g.r_ci < 0) ? g.r_const
                                      : (g.r_neg ? static_cast<uint8_t>(val2[g.r_ci] ^ 1u)
                                                 : val2[g.r_ci]);
            val2[ci] = static_cast<uint8_t>(lv & rv);
            g.has_state_dep = (g.l_ci >= 0 && gates[g.l_ci].has_state_dep) ||
                              (g.r_ci >= 0 && gates[g.r_ci].has_state_dep);
        }
    }

    for (AigLit r : roots) {
        if (lit_val2(r) != 1u) {
            fill_full_cubes();
            return;
        }
    }
    if (coi_state_bits.empty()) {
        return;
    }

    // 3. Linear-time top-down justification pass over joint COI.
    std::vector<uint8_t> justified(n_coi, 0);
    std::vector<uint32_t> jstk;
    jstk.reserve(roots.size() * 2);
    for (AigLit r : roots) {
        uint32_t rci = node_to_coi_[static_cast<size_t>(aig_var(r) - 2)];
        if (!justified[rci]) {
            justified[rci] = 1;
            jstk.push_back(rci);
        }
    }
    while (!jstk.empty()) {
        uint32_t ci = jstk.back();
        jstk.pop_back();
        const CoiGate& g = gates[ci];
        if (g.is_input) continue;

        if (val2[ci] == 1u) {
            if (g.l_ci >= 0 && !justified[g.l_ci]) {
                justified[g.l_ci] = 1;
                jstk.push_back(static_cast<uint32_t>(g.l_ci));
            }
            if (g.r_ci >= 0 && !justified[g.r_ci]) {
                justified[g.r_ci] = 1;
                jstk.push_back(static_cast<uint32_t>(g.r_ci));
            }
        } else {
            uint8_t lv = (g.l_ci < 0) ? g.l_const
                                      : (g.l_neg ? static_cast<uint8_t>(val2[g.l_ci] ^ 1u)
                                                 : val2[g.l_ci]);
            uint8_t rv = (g.r_ci < 0) ? g.r_const
                                      : (g.r_neg ? static_cast<uint8_t>(val2[g.r_ci] ^ 1u)
                                                 : val2[g.r_ci]);
            bool l0 = (lv == 0u);
            bool r0 = (rv == 0u);
            int32_t pick = -1;
            if (l0 && !r0) {
                pick = g.l_ci;
            } else if (!l0 && r0) {
                pick = g.r_ci;
            } else if (l0 && r0) {
                auto child_cost = [&](int32_t cci) -> int {
                    if (cci < 0) return 0;
                    if (justified[cci]) return 1;
                    if (!gates[cci].has_state_dep) return 2;
                    return 3;
                };
                pick = (child_cost(g.l_ci) <= child_cost(g.r_ci)) ? g.l_ci : g.r_ci;
            }
            if (pick >= 0 && !justified[pick]) {
                justified[pick] = 1;
                jstk.push_back(static_cast<uint32_t>(pick));
            }
        }
    }

    // 4. Greedy 3-valued ternary simulation refinement across all body slots jointly.
    std::vector<uint8_t> accepted_v3(n_coi, 0);
    std::vector<CoiStateBit> kept_bits;
    kept_bits.reserve(coi_state_bits.size());

    for (uint32_t ci = 0; ci < n_coi; ++ci) {
        const CoiGate& g = gates[ci];
        if (g.is_input) {
            if (g.body_pos >= 0) {
                if (justified[ci]) {
                    accepted_v3[ci] = val2[ci];
                    uint32_t bpos = static_cast<uint32_t>(g.body_pos);
                    kept_bits.push_back({bpos, body_slots[bpos].rel_id, g.state_bit, ci});
                } else {
                    accepted_v3[ci] = 2u;
                }
            } else {
                accepted_v3[ci] = val2[ci];
            }
        }
    }

    auto eval3_all = [&](std::vector<uint8_t>& v3, uint32_t start_ci) -> bool {
        for (uint32_t ci = start_ci; ci < n_coi; ++ci) {
            const CoiGate& g = gates[ci];
            if (g.is_input) continue;
            uint8_t lv = (g.l_ci < 0) ? g.l_const
                                      : (g.l_neg ? not3(v3[g.l_ci]) : v3[g.l_ci]);
            if (lv == 0u) {
                v3[ci] = 0u;
                continue;
            }
            uint8_t rv = (g.r_ci < 0) ? g.r_const
                                      : (g.r_neg ? not3(v3[g.r_ci]) : v3[g.r_ci]);
            v3[ci] = and3(lv, rv);
        }
        for (AigLit r : roots) {
            uint32_t rci = node_to_coi_[static_cast<size_t>(aig_var(r) - 2)];
            uint8_t rv = aig_is_neg(r) ? not3(v3[rci]) : v3[rci];
            if (rv != 1u) return false;
        }
        return true;
    };

    if (!eval3_all(accepted_v3, 0)) {
        fill_full_cubes();
        return;
    }

    std::sort(kept_bits.begin(), kept_bits.end(), [&](const CoiStateBit& a, const CoiStateBit& b) {
        uint32_t aa = rels_[a.rel_id].bit_activity[a.bit_idx];
        uint32_t ab = rels_[b.rel_id].bit_activity[b.bit_idx];
        if (aa != ab) return aa < ab;
        if (a.body_pos != b.body_pos) return a.body_pos > b.body_pos;
        return a.bit_idx > b.bit_idx;
    });

    constexpr size_t kMaxTernaryTrials = 256;
    if (n_coi <= 16384 && kept_bits.size() > 1) {
        std::vector<uint8_t> trial_v3(n_coi);
        const size_t limit = std::min(kept_bits.size(), kMaxTernaryTrials);
        for (size_t t = 0; t < limit; ++t) {
            uint32_t ci = kept_bits[t].coi_idx;
            trial_v3 = accepted_v3;
            trial_v3[ci] = 2u;
            if (eval3_all(trial_v3, ci + 1)) {
                accepted_v3.swap(trial_v3);
            }
        }
    }

    for (const CoiStateBit& sb : kept_bits) {
        uint8_t v = accepted_v3[sb.coi_idx];
        if (v != 2u) {
            out_cubes[sb.body_pos].push_back(mk_bit_lit(sb.bit_idx, v == 0u));
        }
    }
    for (Cube& cb : out_cubes) {
        std::sort(cb.begin(), cb.end());
    }
}


int32_t BitIc3Engine::find_cached_witness(uint32_t r, const Cube& cube) const noexcept {
    const auto& ws = rel_witnesses_[r];
    for (size_t i = ws.size(); i-- > 0;) {
        if (state_satisfies_cube(witnesses_[ws[i]].state, cube)) {
            return static_cast<int32_t>(ws[i]);
        }
    }
    return -1;
}

int32_t BitIc3Engine::add_witness(uint32_t r,
                    uint32_t orig_clause_id,
                    std::vector<uint8_t> state,
                    std::vector<uint32_t> children) {
    // Deduplicate identical states for the same relation to keep witness cache compact.
    for (uint32_t wi : rel_witnesses_[r]) {
        if (witnesses_[wi].state == state) return static_cast<int32_t>(wi);
    }
    uint32_t idx = static_cast<uint32_t>(witnesses_.size());
    witnesses_.push_back({r, orig_clause_id, std::move(state), std::move(children)});
    if (rel_witnesses_[r].size() < 256) {
        rel_witnesses_[r].push_back(idx);
    }
    return static_cast<int32_t>(idx);
}

// Returns SAT (10) if Init(r) /\ cube is SAT (populating out_fired_fact & out_state),
// UNSAT (20) otherwise, UNKNOWN (0) on timeout.
int BitIc3Engine::check_init_intersects(uint32_t r,
                          const Cube& cube,
                          int32_t* out_fired_fact,
                          std::vector<uint8_t>* out_state) {
    if (rels_[r].fact_subs.empty()) return SatSolver::UNSAT;
    sat_->assume(rels_[r].slot_init_any_lit[0]);
    for (BitLit l : cube) sat_->assume(to_cur_sat(r, l));
    int res = sat_solve();
    if (res == SatSolver::SAT) {
        if (out_fired_fact) {
            *out_fired_fact = -1;
            for (uint32_t fi : rels_[r].fact_subs) {
                if (sat_->value(fact_subs_[fi].sel_lit) > 0) {
                    *out_fired_fact = static_cast<int32_t>(fi);
                    break;
                }
            }
        }
        if (out_state) {
            const RelLayout& rl = rels_[r];
            out_state->resize(rl.num_bits);
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                (*out_state)[b] = (sat_->value(rl.slot_sat[0][b]) > 0) ? 1u : 0u;
            }
        }
        sat_->release_model();
    }
    return res;
}

// Check if (r, cube) is already reachable via cached witness or Init(r).
// Returns witness_idx >= 0 if reachable, -1 if not reachable, -2 on timeout.
int32_t BitIc3Engine::try_find_reach_witness(uint32_t r, const Cube& cube) {
    if (int32_t cw = find_cached_witness(r, cube); cw >= 0) return cw;
    int32_t fired_fi = -1;
    std::vector<uint8_t> st;
    int ires = check_init_intersects(r, cube, &fired_fi, &st);
    if (ires == SatSolver::UNKNOWN) return -2;
    if (ires == SatSolver::SAT && fired_fi >= 0) {
        return add_witness(r, fact_subs_[static_cast<size_t>(fired_fi)].orig_clause_id,
                           std::move(st), {});
    }
    return -1;
}

bool BitIc3Engine::fix_init_disjoint(uint32_t r, Cube& core, const Cube& full_cube) {
    if (rels_[r].fact_subs.empty()) return true;
    while (true) {
        if (check_timed_out()) return false;
        sat_->assume(rels_[r].slot_init_any_lit[0]);
        for (BitLit l : core) sat_->assume(to_cur_sat(r, l));
        int res = sat_solve();
        if (res == SatSolver::UNSAT) return true;
        if (res == SatSolver::UNKNOWN) return false;
        BitLit chosen = UINT32_MAX;
        for (BitLit l : full_cube) {
            if (std::binary_search(core.begin(), core.end(), l)) continue;
            if (sat_->value(to_cur_sat(r, l)) < 0) {
                chosen = l;
                break;
            }
        }
        sat_->release_model();
        if (chosen == UINT32_MAX) {
            core = full_cube;
            return false;
        }
        core.insert(std::lower_bound(core.begin(), core.end(), chosen), chosen);
    }
}

// Check relative inductiveness (linear & multi-body nonlinear):
//   (forall body slots s: F_level /\ F_inf /\ (self-loop ? ~cube : true)) /\ T_{\to r} /\ cube'
int BitIc3Engine::check_rel_ind(uint32_t level,
                  uint32_t r,
                  const Cube& cube,
                  bool assume_neg_cube,
                  Cube* out_core,
                  Predecessor* out_pred) {
    if (rels_[r].incoming_trans.empty()) {
        if (out_core) out_core->clear();
        return SatSolver::UNSAT;
    }

    const RelLayout& rl = rels_[r];
    int32_t tmp_act = 0;
    std::vector<int32_t> direct_assumes;
    if (assume_neg_cube && rl.has_self_loop) {
        if (cube.empty()) {
            for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                direct_assumes.push_back(-rl.slot_active_lit[s]);
            }
        } else if (cube.size() == 1 && rels_.size() == 1 && rl.max_body_mult == 1) {
            direct_assumes.push_back(to_slot_sat(r, 0, bit_lit_neg(cube[0])));
        } else {
            tmp_act = sat_->new_var();
            ++tmp_vars_since_simplify_;
            for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
                std::vector<int32_t> cl;
                cl.reserve(cube.size() + 2);
                cl.push_back(-tmp_act);
                cl.push_back(-rl.slot_active_lit[s]);
                for (BitLit l : cube) {
                    cl.push_back(to_slot_sat(r, s, bit_lit_neg(l)));
                }
                sat_->add_clause(cl);
            }
        }
    }

    sat_->assume(rl.trans_to_lit);
    if (level != kInfLevel) {
        for (uint32_t j = level; j <= max_frame_; ++j) {
            sat_->assume(act_f_[j]);
        }
    }
    for (int32_t da : direct_assumes) sat_->assume(da);
    if (tmp_act != 0) sat_->assume(tmp_act);
    for (BitLit l : cube) sat_->assume(to_nxt_sat(r, l));

    int res = sat_solve();
    if (res == SatSolver::UNSAT) {
        if (out_core) {
            out_core->clear();
            out_core->reserve(cube.size());
            for (BitLit l : cube) {
                if (sat_->failed(to_nxt_sat(r, l))) {
                    out_core->push_back(l);
                }
            }
        }
    } else if (res == SatSolver::SAT) {
        if (out_pred) {
            uint32_t fired_ti = rl.incoming_trans[0];
            for (uint32_t ti : rl.incoming_trans) {
                if (sat_->value(trans_subs_[ti].sel_lit) > 0) {
                    fired_ti = ti;
                    break;
                }
            }
            const TransSub& ts = trans_subs_[fired_ti];
            const size_t m = ts.body_slots.size();
            out_pred->orig_clause_id = ts.orig_clause_id;
            out_pred->trans_sub_idx = fired_ti;
            out_pred->rel_ids.resize(m);
            out_pred->slots.resize(m);
            out_pred->fired_fact_subs.assign(m, -1);
            for (size_t k = 0; k < m; ++k) {
                uint32_t br = ts.body_slots[k].rel_id;
                uint32_t bs = ts.body_slots[k].slot;
                out_pred->rel_ids[k] = br;
                out_pred->slots[k] = bs;
                if (level == 0) {
                    for (const SlotFactEntry& sf : rels_[br].slot_facts[bs]) {
                        if (sat_->value(sf.sel_lit) > 0) {
                            out_pred->fired_fact_subs[k] =
                                static_cast<int32_t>(sf.primary_fact_idx);
                            break;
                        }
                    }
                }
            }
            extract_reduced_cubes_multi(ts.body_slots, ts.guard_aig, &ts.head_bits, &cube,
                                        out_pred->cubes, &out_pred->full_states);
        }
        sat_->release_model();
    }

    if (tmp_act != 0) {
        sat_->add_clause({-tmp_act});
        maybe_simplify_sat();
    }
    return res;
}

uint32_t BitIc3Engine::highest_syntactically_blocked_level(uint32_t level, uint32_t r, const Cube& cube) const {
    Clause target_cl = negate_cube(cube);
    uint64_t target_sig = compute_sig(target_cl);
    for (const ClauseEntry& ce : inf_clauses_[r]) {
        if (clause_subsumes(ce.lits, ce.sig, target_cl, target_sig)) return kInfLevel;
    }
    for (uint32_t j = max_frame_; j >= level; --j) {
        for (const ClauseEntry& ce : frames_[j][r]) {
            if (clause_subsumes(ce.lits, ce.sig, target_cl, target_sig)) return j;
        }
        if (j == 0) break;
    }
    return 0;
}

bool BitIc3Engine::is_clause_subsumed_at_or_above(uint32_t min_level,
                                    uint32_t r,
                                    const Clause& cl,
                                    uint64_t sig) const {
    for (const ClauseEntry& ce : inf_clauses_[r]) {
        if (clause_subsumes(ce.lits, ce.sig, cl, sig)) return true;
    }
    if (min_level == kInfLevel) return false;
    for (uint32_t j = min_level; j <= max_frame_; ++j) {
        for (const ClauseEntry& ce : frames_[j][r]) {
            if (clause_subsumes(ce.lits, ce.sig, cl, sig)) return true;
        }
    }
    return false;
}

void BitIc3Engine::add_clause_to_sat(uint32_t level, uint32_t r, const Clause& cl) {
    const RelLayout& rl = rels_[r];
    // For globally inductive F_inf clauses on relations with verified satisfiable Init,
    // assert directly without guard literals so CaDiCaL propagates level-0 units!
    const bool unguarded_inf = (level == kInfLevel && rl.has_sat_fact && !cl.empty());
    for (uint32_t s = 0; s < rl.max_body_mult; ++s) {
        std::vector<int32_t> sat_cl;
        sat_cl.reserve(cl.size() + 2);
        if (!unguarded_inf) {
            if (level != kInfLevel) sat_cl.push_back(-act_f_[level]);
            sat_cl.push_back(-rl.slot_active_lit[s]);
        }
        for (BitLit l : cl) sat_cl.push_back(to_slot_sat(r, s, l));
        sat_->add_clause(sat_cl);
    }
}

void BitIc3Engine::add_lemma(uint32_t level, uint32_t r, const Clause& cl, bool bump_activity) {
    const uint64_t sig = compute_sig(cl);
    if (is_clause_subsumed_at_or_above(level, r, cl, sig)) return;

    const uint32_t sweep_hi = (level == kInfLevel) ? max_frame_ : level;
    for (uint32_t j = 1; j <= sweep_hi; ++j) {
        auto& bucket = frames_[j][r];
        bucket.erase(
            std::remove_if(bucket.begin(), bucket.end(),
                           [&](const ClauseEntry& ce) {
                               return clause_subsumes(cl, sig, ce.lits, ce.sig);
                           }),
            bucket.end());
    }
    if (level == kInfLevel) {
        auto& ib = inf_clauses_[r];
        ib.erase(
            std::remove_if(ib.begin(), ib.end(),
                           [&](const ClauseEntry& ce) {
                               return clause_subsumes(cl, sig, ce.lits, ce.sig);
                           }),
            ib.end());
        ib.push_back({cl, sig});
    } else {
        frames_[level][r].push_back({cl, sig});
    }

    add_clause_to_sat(level, r, cl);
    ++lemmas_learned_;

    if (bump_activity) {
        auto& act = rels_[r].bit_activity;
        for (BitLit l : cl) {
            uint32_t b = bit_lit_var(l);
            if (b < act.size() && act[b] < UINT32_MAX) ++act[b];
        }
    }
}

uint32_t BitIc3Engine::push_blocked_cube(uint32_t base_level, uint32_t r, Cube& cube) {
    uint32_t lvl = base_level;
    while (lvl < max_frame_) {
        if (check_timed_out()) return lvl;
        Cube core;
        int res = check_rel_ind(lvl, r, cube, /*assume_neg_cube=*/true, &core, nullptr);
        if (res == SatSolver::UNSAT) {
            if (fix_init_disjoint(r, core, cube)) {
                cube = std::move(core);
            }
            ++lvl;
        } else {
            break;
        }
    }
    if (lvl == max_frame_ && !check_timed_out()) {
        Cube core;
        int res = check_rel_ind(kInfLevel, r, cube, /*assume_neg_cube=*/true, &core, nullptr);
        if (res == SatSolver::UNSAT) {
            if (fix_init_disjoint(r, core, cube)) {
                cube = std::move(core);
            }
            return kInfLevel;
        }
    }
    return lvl;
}

bool BitIc3Engine::down_ctg(uint32_t level, uint32_t r, Cube& trial, uint32_t depth) {
    uint32_t ctg_count = 0;
    while (true) {
        if (check_timed_out()) return false;
        Cube core;
        Predecessor pred;
        int res = check_rel_ind(level, r, trial, /*assume_neg_cube=*/true, &core, &pred);
        if (res == SatSolver::UNKNOWN) return false;
        if (res == SatSolver::UNSAT) {
            if (!fix_init_disjoint(r, core, trial)) return false;
            trial = std::move(core);
            return true;
        }

        // SAT: try blocking any one body slot of the CTG at level - 1.
        bool tried_ctg = false;
        if (cfg_.use_ctg && depth < cfg_.max_ctg_depth &&
            ctg_count < cfg_.max_ctgs && level > 0) {
            for (size_t k = 0; k < pred.rel_ids.size(); ++k) {
                const uint32_t pr = pred.rel_ids[k];
                const Cube& pc = pred.cubes[k];
                int init_r = check_init_intersects(pr, pc);
                if (init_r == SatSolver::UNSAT) {
                    Cube ctg_core;
                    int ctg_res = check_rel_ind(
                        level - 1, pr, pc, /*assume_neg_cube=*/true, &ctg_core, nullptr);
                    if (ctg_res == SatSolver::UNSAT) {
                        if (fix_init_disjoint(pr, ctg_core, pc)) {
                            generalize_mic(level - 1, pr, ctg_core, depth + 1);
                            uint32_t ctg_lvl = push_blocked_cube(level, pr, ctg_core);
                            add_lemma(ctg_lvl, pr, negate_cube(ctg_core));
                            ++ctg_count;
                            tried_ctg = true;
                            break;
                        }
                    }
                }
            }
        }
        if (tried_ctg) continue;

        // Standard `down` join on any self-loop body slot of relation r:
        int32_t self_k = -1;
        for (size_t k = 0; k < pred.rel_ids.size(); ++k) {
            if (pred.rel_ids[k] == r && pred.full_states[k].size() == rels_[r].num_bits) {
                self_k = static_cast<int32_t>(k);
                break;
            }
        }
        if (self_k < 0) return false;

        const auto& fst = pred.full_states[static_cast<size_t>(self_k)];
        Cube joined;
        joined.reserve(trial.size());
        for (BitLit l : trial) {
            uint8_t bit_val = fst[bit_lit_var(l)];
            bool holds = bit_lit_is_neg(l) ? (bit_val == 0u) : (bit_val == 1u);
            if (holds) joined.push_back(l);
        }
        if (joined.size() >= trial.size()) return false;
        if (check_init_intersects(r, joined) != SatSolver::UNSAT) return false;
        trial = std::move(joined);
    }
}

void BitIc3Engine::generalize_mic(uint32_t level, uint32_t r, Cube& cube, uint32_t depth) {
    if (cube.size() <= 1 || check_timed_out()) return;

    std::vector<BitLit> order = cube;
    const auto& act = rels_[r].bit_activity;
    std::sort(order.begin(), order.end(), [&](BitLit a, BitLit b) {
        uint32_t aa = act[bit_lit_var(a)];
        uint32_t ab = act[bit_lit_var(b)];
        if (aa != ab) return aa < ab;
        return a > b;
    });

    uint32_t consecutive_fails = 0;
    const uint32_t fail_cap = (depth > 0 && cfg_.max_mic_attempts > 0)
                                  ? cfg_.max_mic_attempts
                                  : (cube.size() > 32 && cfg_.max_mic_attempts > 0
                                         ? cfg_.max_mic_attempts * 2u
                                         : UINT32_MAX);

    for (BitLit lit : order) {
        if (check_timed_out()) return;
        if (!std::binary_search(cube.begin(), cube.end(), lit)) continue;
        Cube trial;
        trial.reserve(cube.size() - 1);
        for (BitLit l : cube) {
            if (l != lit) trial.push_back(l);
        }
        if (check_init_intersects(r, trial) != SatSolver::UNSAT) {
            if (++consecutive_fails >= fail_cap) break;
            continue;
        }
        if (down_ctg(level, r, trial, depth)) {
            cube = std::move(trial);
            consecutive_fails = 0;
            if (cube.empty()) break;
        } else {
            if (++consecutive_fails >= fail_cap) break;
        }
    }
}


// =========================================================================
// BitIc3Engine: Nonlinear BMC & Main IC3 / PDR Loop
// =========================================================================

bool BitIc3Engine::run_nonlinear_bmc(BitIc3Result& res) {
    if (prob_.is_linear() || rels_.size() > 24 || aig_.num_nodes() > 200000 ||
        query_subs_.empty() || check_timed_out()) {
        return false;
    }

    const size_t nrels = rels_.size();
    std::vector<uint32_t> min_depth(nrels, UINT32_MAX);
    for (const FactSub& fs : fact_subs_) min_depth[fs.head_rel] = 0;
    bool changed = true;
    while (changed) {
        changed = false;
        for (const TransSub& ts : trans_subs_) {
            uint32_t mx = 0;
            bool ok = true;
            for (const BodySlotRef& bs : ts.body_slots) {
                if (min_depth[bs.rel_id] == UINT32_MAX) {
                    ok = false;
                    break;
                }
                mx = std::max(mx, min_depth[bs.rel_id]);
            }
            if (ok && mx + 1u < min_depth[ts.head_rel]) {
                min_depth[ts.head_rel] = mx + 1u;
                changed = true;
            }
        }
    }

    uint32_t q_min_depth = UINT32_MAX;
    for (const QuerySub& qs : query_subs_) {
        uint32_t mx = 0;
        bool ok = true;
        for (const BodySlotRef& bs : qs.body_slots) {
            if (min_depth[bs.rel_id] == UINT32_MAX) {
                ok = false;
                break;
            }
            mx = std::max(mx, min_depth[bs.rel_id]);
        }
        if (ok) q_min_depth = std::min(q_min_depth, mx);
    }
    if (q_min_depth == UINT32_MAX || q_min_depth > 4u) return false;

    const auto bmc_deadline =
        std::chrono::steady_clock::now() + std::chrono::milliseconds(1200);
    struct BmcTermState {
        const TimeoutHandler* parent = nullptr;
        std::chrono::steady_clock::time_point deadline;
    };
    BmcTermState term_state{timeout_, bmc_deadline};
    auto bmc_timed_out = [&]() -> bool {
        if (timeout_ && timeout_->is_termination_requested()) {
            timed_out_ = true;
            return true;
        }
        return std::chrono::steady_clock::now() >= bmc_deadline;
    };

    const uint32_t max_d = std::min<uint32_t>(q_min_depth + 1u, 4u);
    std::vector<AigLit> memo(aig_.num_nodes(), AIG_NULL);
    std::vector<uint32_t> memo_touched;
    memo_touched.reserve(4096);
    auto clear_memo = [&]() {
        for (uint32_t idx : memo_touched) memo[idx] = AIG_NULL;
        memo_touched.clear();
    };
    auto set_memo = [&](AigLit pos, AigLit mapped) {
        const uint32_t idx = static_cast<uint32_t>(aig_var(pos) - 2);
        if (memo[idx] == AIG_NULL) memo_touched.push_back(idx);
        memo[idx] = mapped;
    };

    for (uint32_t target_d = q_min_depth; target_d <= max_d; ++target_d) {
        if (bmc_timed_out()) break;

        AigMgr bmc_aig;
        NullLogger null_logger;
        auto bmc_sat = make_sat_solver(cfg_.sat_solver, th_, null_logger,
                                       const_cast<TimeoutHandler*>(timeout_));
        if (!bmc_sat) return false;
        bmc_sat->set_terminate(
            &term_state,
            [](void* st) -> int {
                const auto* ts = static_cast<const BmcTermState*>(st);
                if (ts->parent && ts->parent->is_termination_requested()) return 1;
                return (std::chrono::steady_clock::now() >= ts->deadline) ? 1 : 0;
            });
        AigCnfEncoder bmc_enc(bmc_aig, *bmc_sat);
        bmc_enc.set_term_req(const_cast<TimeoutHandler*>(timeout_));

        struct CloneFrame {
            AigLit p;
            bool post;
        };
        std::vector<CloneFrame> clone_stk;
        clone_stk.reserve(1024);

        auto clone_to_bmc = [&](AigLit root) -> AigLit {
            if (aig_is_const(root) || root == AIG_NULL) return root;
            const AigLit pos = aig_var(root);
            const uint32_t ridx = static_cast<uint32_t>(pos - 2);
            if (memo[ridx] != AIG_NULL) {
                return aig_is_neg(root) ? aig_not(memo[ridx]) : memo[ridx];
            }
            clone_stk.clear();
            clone_stk.push_back({pos, false});
            while (!clone_stk.empty()) {
                const auto [p, post] = clone_stk.back();
                clone_stk.pop_back();
                const uint32_t pidx = static_cast<uint32_t>(p - 2);
                if (memo[pidx] != AIG_NULL) continue;
                const auto& nd = aig_.node(p);
                if (nd.is_input()) {
                    set_memo(p, bmc_aig.mk_var());
                    continue;
                }
                if (!post) {
                    clone_stk.push_back({p, true});
                    if (!aig_is_const(nd.right)) {
                        const AigLit rp = aig_var(nd.right);
                        if (memo[static_cast<uint32_t>(rp - 2)] == AIG_NULL) {
                            clone_stk.push_back({rp, false});
                        }
                    }
                    if (!aig_is_const(nd.left)) {
                        const AigLit lp = aig_var(nd.left);
                        if (memo[static_cast<uint32_t>(lp - 2)] == AIG_NULL) {
                            clone_stk.push_back({lp, false});
                        }
                    }
                } else {
                    auto ml = [&](AigLit a) -> AigLit {
                        if (aig_is_const(a)) return a;
                        AigLit m = memo[static_cast<uint32_t>(aig_var(a) - 2)];
                        return aig_is_neg(a) ? aig_not(m) : m;
                    };
                    set_memo(p, bmc_aig.mk_and(ml(nd.left), ml(nd.right)));
                }
            }
            AigLit rlit = memo[ridx];
            return aig_is_neg(root) ? aig_not(rlit) : rlit;
        };

        auto bmc_guarded_eq = [&](int32_t sel, int32_t dst_sat, AigLit val) {
            if (val == AIG_TRUE) {
                bmc_sat->add_clause({-sel, dst_sat});
            } else if (val == AIG_FALSE) {
                bmc_sat->add_clause({-sel, -dst_sat});
            } else {
                int32_t sv = bmc_enc.encode(val);
                if (sv == dst_sat) return;
                if (sv == -dst_sat) {
                    bmc_sat->add_clause({-sel});
                    return;
                }
                bmc_sat->add_clause({-sel, -dst_sat, sv});
                bmc_sat->add_clause({-sel, dst_sat, -sv});
            }
        };

        struct BmcTransChoice {
            uint32_t trans_sub_idx = 0;
            int32_t sel_lit = 0;
            std::vector<uint32_t> child_nodes;
        };
        struct BmcNode {
            uint32_t rel_id = 0;
            int32_t active_lit = 0;
            std::vector<AigLit> state_aig;
            std::vector<int32_t> state_sat;
            std::vector<std::pair<uint32_t, int32_t>> fact_choices;
            std::vector<BmcTransChoice> trans_choices;
        };
        std::vector<BmcNode> nodes;
        bool aborted = false;

        std::function<int32_t(uint32_t, uint32_t)> build_node =
            [&](uint32_t r, uint32_t d) -> int32_t {
            if (min_depth[r] > d) return -1;
            if (nodes.size() >= 200 || bmc_aig.num_nodes() >= 900000 || bmc_timed_out()) {
                aborted = true;
                return -1;
            }
            const uint32_t nid = static_cast<uint32_t>(nodes.size());
            nodes.emplace_back();
            const RelLayout& rl = rels_[r];
            nodes[nid].rel_id = r;
            nodes[nid].active_lit = bmc_sat->new_var();
            nodes[nid].state_aig.resize(rl.num_bits);
            nodes[nid].state_sat.resize(rl.num_bits);
            for (uint32_t b = 0; b < rl.num_bits; ++b) {
                nodes[nid].state_aig[b] = bmc_aig.mk_var();
                nodes[nid].state_sat[b] = bmc_enc.encode(nodes[nid].state_aig[b]);
            }

            std::vector<int32_t> any_disj;
            any_disj.push_back(-nodes[nid].active_lit);

            // Fact choices (available at any depth >= 0)
            for (uint32_t fi : rl.fact_subs) {
                if (bmc_aig.num_nodes() >= 900000 || bmc_timed_out()) {
                    aborted = true;
                    return -1;
                }
                const FactSub& fs = fact_subs_[fi];
                clear_memo();
                AigLit cg = clone_to_bmc(fs.guard_aig);
                if (cg == AIG_FALSE) continue;
                int32_t sel = bmc_sat->new_var();
                bmc_enc.assert_aig(cg, sel);
                for (uint32_t b = 0; b < rl.num_bits; ++b) {
                    bmc_guarded_eq(sel, nodes[nid].state_sat[b],
                                   clone_to_bmc(fs.head_bits[b]));
                }
                nodes[nid].fact_choices.emplace_back(fi, sel);
                any_disj.push_back(sel);
            }

            // Transition choices (only when d >= 1, sharing child BmcNodes per (rel, slot)!)
            if (d >= 1u) {
                std::vector<uint32_t> enabled_ts;
                std::map<std::pair<uint32_t, uint32_t>, uint32_t> slot_to_child;
                for (uint32_t ti : rl.incoming_trans) {
                    const TransSub& ts = trans_subs_[ti];
                    bool all_ok = true;
                    for (const BodySlotRef& bs : ts.body_slots) {
                        if (min_depth[bs.rel_id] > d - 1u) {
                            all_ok = false;
                            break;
                        }
                    }
                    if (!all_ok) continue;
                    enabled_ts.push_back(ti);
                    for (const BodySlotRef& bs : ts.body_slots) {
                        auto key = std::make_pair(bs.rel_id, bs.slot);
                        if (!slot_to_child.count(key)) {
                            int32_t cid = build_node(bs.rel_id, d - 1u);
                            if (aborted || cid < 0) return -1;
                            slot_to_child[key] = static_cast<uint32_t>(cid);
                        }
                    }
                }

                for (uint32_t ti : enabled_ts) {
                    if (bmc_aig.num_nodes() >= 900000 || bmc_timed_out()) {
                        aborted = true;
                        return -1;
                    }
                    const TransSub& ts = trans_subs_[ti];
                    clear_memo();
                    std::vector<uint32_t> cids;
                    cids.reserve(ts.body_slots.size());
                    for (const BodySlotRef& bs : ts.body_slots) {
                        uint32_t cid = slot_to_child[{bs.rel_id, bs.slot}];
                        cids.push_back(cid);
                        const RelLayout& brl = rels_[bs.rel_id];
                        for (uint32_t b = 0; b < brl.num_bits; ++b) {
                            set_memo(aig_var(brl.slot_aig[bs.slot][b]),
                                     nodes[cid].state_aig[b]);
                        }
                    }
                    AigLit cg = clone_to_bmc(ts.guard_aig);
                    if (cg == AIG_FALSE) continue;
                    int32_t sel = bmc_sat->new_var();
                    for (uint32_t cid : cids) {
                        bmc_sat->add_clause({-sel, nodes[cid].active_lit});
                    }
                    bmc_enc.assert_aig(cg, sel);
                    for (uint32_t b = 0; b < rl.num_bits; ++b) {
                        bmc_guarded_eq(sel, nodes[nid].state_sat[b],
                                       clone_to_bmc(ts.head_bits[b]));
                    }
                    nodes[nid].trans_choices.push_back({ti, sel, std::move(cids)});
                    any_disj.push_back(sel);
                }
            }

            bmc_sat->add_clause(any_disj);
            return static_cast<int32_t>(nid);
        };

        // Build query layer at target_d.
        std::map<std::pair<uint32_t, uint32_t>, uint32_t> q_slot_to_child;
        struct BmcQueryChoice {
            uint32_t qi = 0;
            int32_t sel_lit = 0;
            std::vector<uint32_t> child_nodes;
        };
        std::vector<BmcQueryChoice> q_choices;
        std::vector<int32_t> q_any;

        for (size_t qi = 0; qi < query_subs_.size() && !aborted; ++qi) {
            const QuerySub& qs = query_subs_[qi];
            bool all_ok = true;
            for (const BodySlotRef& bs : qs.body_slots) {
                if (min_depth[bs.rel_id] > target_d) {
                    all_ok = false;
                    break;
                }
            }
            if (!all_ok) continue;
            std::vector<uint32_t> cids;
            cids.reserve(qs.body_slots.size());
            // Build any needed children first (build_node resets memo).
            for (const BodySlotRef& bs : qs.body_slots) {
                auto key = std::make_pair(bs.rel_id, bs.slot);
                auto it = q_slot_to_child.find(key);
                uint32_t cid = 0;
                if (it == q_slot_to_child.end()) {
                    int32_t built = build_node(bs.rel_id, target_d);
                    if (aborted || built < 0) break;
                    cid = static_cast<uint32_t>(built);
                    q_slot_to_child[key] = cid;
                } else {
                    cid = it->second;
                }
                cids.push_back(cid);
            }
            if (aborted) break;
            clear_memo();
            for (size_t bi = 0; bi < qs.body_slots.size(); ++bi) {
                const BodySlotRef& bs = qs.body_slots[bi];
                const uint32_t cid = cids[bi];
                const RelLayout& brl = rels_[bs.rel_id];
                for (uint32_t b = 0; b < brl.num_bits; ++b) {
                    set_memo(aig_var(brl.slot_aig[bs.slot][b]),
                             nodes[cid].state_aig[b]);
                }
            }
            AigLit cg = clone_to_bmc(qs.guard_aig);
            if (cg == AIG_FALSE) continue;
            int32_t qsel = bmc_sat->new_var();
            for (uint32_t cid : cids) bmc_sat->add_clause({-qsel, nodes[cid].active_lit});
            bmc_enc.assert_aig(cg, qsel);
            q_choices.push_back({static_cast<uint32_t>(qi), qsel, std::move(cids)});
            q_any.push_back(qsel);
        }

        if (aborted || q_any.empty()) continue;
        bmc_sat->add_clause(q_any);
        ++sat_calls_;
        int sr = bmc_sat->solve();
        if (sr == SatSolver::SAT) {
            // Reconstruct verified tree ChcCounterexample directly from bmc_sat model!
            const BmcQueryChoice* fired_q = nullptr;
            for (const BmcQueryChoice& qc : q_choices) {
                if (bmc_sat->value(qc.sel_lit) > 0) {
                    fired_q = &qc;
                    break;
                }
            }
            if (fired_q) {
                ChcCounterexample cex;
                std::unordered_map<uint32_t, uint32_t> bmc_to_cex;
                bool ok_tree = true;

                std::function<uint32_t(uint32_t)> emit_bmc = [&](uint32_t b_nid) -> uint32_t {
                    if (auto it = bmc_to_cex.find(b_nid); it != bmc_to_cex.end()) {
                        return it->second;
                    }
                    const BmcNode& bn = nodes[b_nid];
                    // Prefer fact choice if satisfied (shortest derivation!)
                    for (const auto& [fi, fsel] : bn.fact_choices) {
                        if (bmc_sat->value(fsel) > 0) {
                            uint32_t cid = static_cast<uint32_t>(cex.nodes.size());
                            CexNode cn;
                            cn.id = cid;
                            cn.clause_id = fact_subs_[fi].orig_clause_id;
                            cex.nodes.push_back(std::move(cn));
                            bmc_to_cex[b_nid] = cid;
                            return cid;
                        }
                    }
                    for (const BmcTransChoice& tc : bn.trans_choices) {
                        if (bmc_sat->value(tc.sel_lit) > 0) {
                            std::vector<uint32_t> kids;
                            kids.reserve(tc.child_nodes.size());
                            for (uint32_t kc : tc.child_nodes) kids.push_back(emit_bmc(kc));
                            uint32_t cid = static_cast<uint32_t>(cex.nodes.size());
                            CexNode cn;
                            cn.id = cid;
                            cn.clause_id = trans_subs_[tc.trans_sub_idx].orig_clause_id;
                            cn.children = std::move(kids);
                            cex.nodes.push_back(std::move(cn));
                            bmc_to_cex[b_nid] = cid;
                            return cid;
                        }
                    }
                    ok_tree = false;
                    return 0;
                };

                std::vector<uint32_t> qkids;
                qkids.reserve(fired_q->child_nodes.size());
                for (uint32_t kc : fired_q->child_nodes) qkids.push_back(emit_bmc(kc));
                bmc_sat->release_model();

                if (ok_tree) {
                    uint32_t qid = static_cast<uint32_t>(cex.nodes.size());
                    CexNode qn;
                    qn.id = qid;
                    qn.clause_id = query_subs_[fired_q->qi].orig_clause_id;
                    qn.children = std::move(qkids);
                    cex.nodes.push_back(std::move(qn));
                    cex.root = qid;
                    cex.valid = true;

                    if (cfg_.verify_result) {
                        std::string verr;
                        if (ChcVerifier::verify_counterexample(
                                prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
                            res.status = LBool::UNSAT;
                            res.cex = std::move(cex);
                            return true;
                        }
                    } else {
                        res.status = LBool::UNSAT;
                        res.cex = std::move(cex);
                        return true;
                    }
                }
            } else {
                bmc_sat->release_model();
            }
        } else if (sr == SatSolver::UNKNOWN) {
            break; // Hit BMC budget or parent timeout -> hand over to IC3 cleanly!
        }
    }
    return false;
}

void BitIc3Engine::run_ic3(BitIc3Result& res) {
    // 0. Pre-seed F_inf with exact bit-level Houdini unit invariants & reachability.
    if (run_unit_houdini(res)) {
        return;
    }
    if (check_timed_out()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        return;
    }

    // 1. Check 0-step safety: F_0 /\ Bad (handles multi-body queries directly!).
    {
        sat_->assume(bad_any_lit_);
        sat_->assume(act_f_[0]);
        int r = sat_solve();
        if (r == SatSolver::UNKNOWN) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }
        if (r == SatSolver::SAT) {
            uint32_t fired_qi = 0;
            for (size_t qi = 0; qi < query_subs_.size(); ++qi) {
                if (sat_->value(query_subs_[qi].sel_lit) > 0) {
                    fired_qi = static_cast<uint32_t>(qi);
                    break;
                }
            }
            const QuerySub& qs = query_subs_[fired_qi];
            std::vector<int32_t> child_ws;
            child_ws.reserve(qs.body_slots.size());
            for (const BodySlotRef& bs : qs.body_slots) {
                const RelLayout& brl = rels_[bs.rel_id];
                uint32_t fired_fi = brl.slot_facts[bs.slot][0].primary_fact_idx;
                for (const SlotFactEntry& sf : brl.slot_facts[bs.slot]) {
                    if (sat_->value(sf.sel_lit) > 0) {
                        fired_fi = sf.primary_fact_idx;
                        break;
                    }
                }
                std::vector<uint8_t> st(brl.num_bits, 0u);
                for (uint32_t b = 0; b < brl.num_bits; ++b) {
                    st[b] = (sat_->value(brl.slot_sat[bs.slot][b]) > 0) ? 1u : 0u;
                }
                child_ws.push_back(add_witness(
                    bs.rel_id, fact_subs_[fired_fi].orig_clause_id, std::move(st), {}));
            }
            sat_->release_model();
            finish_cex_from_query_witnesses(fired_qi, child_ws, res);
            return;
        }
    }

    // Allocate frame 1.
    act_f_.push_back(sat_->new_var());
    frames_.emplace_back(rels_.size());
    max_frame_ = 1;

    // 1a. Fast concrete forward witness rollout (<= 20ms) for deterministic/shallow UNSAT!
    if (run_forward_witness_rollout(res)) {
        return;
    }
    if (check_timed_out()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        return;
    }

    // 1a-ii. Bounded exact nonlinear tree/DAG BMC (<= 1200ms) for shallow nonlinear BV UNSAT!
    if (run_nonlinear_bmc(res)) {
        return;
    }
    if (check_timed_out()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        return;
    }

    // 1b. Relational 2-bit equivalence + Per-PC-mode & Word-level Houdini -> F_inf!
    if (run_equiv_houdini(res)) {
        return;
    }
    if (check_timed_out()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        return;
    }
    std::vector<bool> pc_handled;
    if (run_pc_mode_word_houdini(res, pc_handled)) {
        return;
    }
    if (check_timed_out()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        return;
    }
    if (run_word_houdini(res, pc_handled)) {
        return;
    }
    if (check_timed_out()) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = timeout_reason();
        return;
    }

    uint32_t pobs_processed = 0;
    uint32_t next_prio = 0;

    // 2. Main frontier loop: k = 1 .. cfg_.max_level
    for (uint32_t k = 1; k <= cfg_.max_level; ++k) {
        if (check_timed_out()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout_reason();
            return;
        }

        // Phase A: Strengthen F_k until F_k /\ Bad is UNSAT.
        while (true) {
            if (check_timed_out()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout_reason();
                return;
            }
            if (cfg_.max_pobs > 0 && pobs_processed >= cfg_.max_pobs) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "pob-limit";
                return;
            }

            // Query F_k /\ Bad (max_frame_ == k, F_inf permanently active).
            sat_->assume(bad_any_lit_);
            sat_->assume(act_f_[k]);
            int qres = sat_solve();
            if (qres == SatSolver::UNKNOWN) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout_reason();
                return;
            }
            if (qres == SatSolver::UNSAT) {
                break; // Frontier F_k is safe!
            }

            uint32_t fired_qi = 0;
            for (size_t qi = 0; qi < query_subs_.size(); ++qi) {
                if (sat_->value(query_subs_[qi].sel_lit) > 0) {
                    fired_qi = static_cast<uint32_t>(qi);
                    break;
                }
            }
            const QuerySub& qs = query_subs_[fired_qi];
            std::vector<Cube> bad_cubes;
            extract_reduced_cubes_multi(qs.body_slots, qs.guard_aig, nullptr, nullptr,
                                        bad_cubes, nullptr);
            sat_->release_model();

            pobs_.clear();
            branches_.clear();
            using PobPQ = std::priority_queue<PobQueueItem, std::vector<PobQueueItem>,
                                              std::greater<PobQueueItem>>;
            PobPQ pq;

            // Helper: advance/resolve a BranchWait after checking/setting witnesses.
            // Returns true if UNSAT (or error/timeout) terminated the search.
            auto resolve_branch = [&](uint32_t br_idx) -> bool {
                int32_t cur_br = static_cast<int32_t>(br_idx);
                while (cur_br >= 0) {
                    BranchWait& br = branches_[static_cast<size_t>(cur_br)];
                    if (br.cancelled) return false;

                    // Check for any remaining unresolved child slot.
                    int32_t next_slot = -1;
                    for (size_t j = 0; j < br.child_rels.size(); ++j) {
                        if (br.child_witnesses[j] >= 0) continue;
                        int32_t wi = try_find_reach_witness(br.child_rels[j], br.child_cubes[j]);
                        if (wi == -2) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return true;
                        }
                        if (wi >= 0) {
                            br.child_witnesses[j] = wi;
                        } else {
                            next_slot = static_cast<int32_t>(j);
                            break;
                        }
                    }

                    if (next_slot >= 0) {
                        uint32_t child_lvl = br.is_query ? br.target_level : (br.target_level - 1u);
                        uint32_t sj = static_cast<uint32_t>(next_slot);
                        uint32_t pid = static_cast<uint32_t>(pobs_.size());
                        PobNode pn;
                        pn.level = child_lvl;
                        pn.rel_id = br.child_rels[sj];
                        pn.cube = br.child_cubes[sj];
                        pn.prio = next_prio++;
                        pn.parent_branch = cur_br;
                        pn.branch_slot = sj;
                        pobs_.push_back(std::move(pn));
                        pq.push({child_lvl, static_cast<uint32_t>(pobs_[pid].cube.size()),
                                 pobs_[pid].prio, pid});
                        return false;
                    }

                    // ALL children of this branch have concrete ReachWitnesses!
                    if (br.is_query) {
                        finish_cex_from_query_witnesses(br.sub_idx, br.child_witnesses, res);
                        return true;
                    }
                    const uint32_t ppob = static_cast<uint32_t>(br.parent_pob);
                    int32_t pw = replay_trans_witness(
                        br.sub_idx, br.child_witnesses, pobs_[ppob].cube);
                    if (pw < 0) {
                        if (check_timed_out()) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return true;
                        }
                        br.cancelled = true;
                        return false;
                    }

                    // Propagate witness upward to ppob's parent branch!
                    int32_t up_br = pobs_[ppob].parent_branch;
                    if (up_br < 0) return false;
                    branches_[static_cast<size_t>(up_br)]
                        .child_witnesses[pobs_[ppob].branch_slot] = pw;
                    cur_br = up_br;
                }
                return false;
            };

            auto on_pob_blocked = [&](uint32_t cur_idx, uint32_t blocked_lvl) {
                const int32_t pbr = pobs_[cur_idx].parent_branch;
                if (pbr >= 0) {
                    BranchWait& br = branches_[static_cast<size_t>(pbr)];
                    if (!br.cancelled) {
                        br.cancelled = true;
                        if (!br.is_query && br.parent_pob >= 0) {
                            uint32_t pp = static_cast<uint32_t>(br.parent_pob);
                            pq.push({br.target_level,
                                     static_cast<uint32_t>(pobs_[pp].cube.size()),
                                     next_prio++, pp});
                        }
                    }
                }
                // Frontier reuse: re-push detached copy at blocked_lvl + 1 if < k.
                if (blocked_lvl != kInfLevel && blocked_lvl < k &&
                    !branches_[0].cancelled) {
                    uint32_t det_id = static_cast<uint32_t>(pobs_.size());
                    PobNode det;
                    det.level = blocked_lvl + 1u;
                    det.rel_id = pobs_[cur_idx].rel_id;
                    det.cube = pobs_[cur_idx].cube;
                    det.prio = next_prio++;
                    det.parent_branch = -1;
                    pobs_.push_back(std::move(det));
                    pq.push({blocked_lvl + 1u, static_cast<uint32_t>(pobs_[det_id].cube.size()),
                             pobs_[det_id].prio, det_id});
                }
            };

            // Seed root BranchWait for fired query!
            {
                BranchWait root_br;
                root_br.parent_pob = -1;
                root_br.is_query = true;
                root_br.sub_idx = fired_qi;
                root_br.target_level = k;
                root_br.child_rels.reserve(qs.body_slots.size());
                for (const BodySlotRef& bs : qs.body_slots) {
                    root_br.child_rels.push_back(bs.rel_id);
                }
                root_br.child_cubes = std::move(bad_cubes);
                root_br.child_witnesses.assign(qs.body_slots.size(), -1);
                branches_.push_back(std::move(root_br));
                if (resolve_branch(0)) return;
            }

            while (!pq.empty()) {
                if (branches_[0].cancelled) break;
                if (check_timed_out()) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = timeout_reason();
                    return;
                }
                ++pobs_processed;
                if (cfg_.max_pobs > 0 && pobs_processed > cfg_.max_pobs) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "pob-limit";
                    return;
                }

                PobQueueItem top = pq.top();
                pq.pop();
                const uint32_t cur_idx = top.pob_idx;
                const uint32_t lvl = top.level;
                const int32_t pbr = pobs_[cur_idx].parent_branch;
                if (pbr >= 0 && branches_[static_cast<size_t>(pbr)].cancelled) {
                    continue;
                }

                const uint32_t r = pobs_[cur_idx].rel_id;
                const Cube c = pobs_[cur_idx].cube;

                if (uint32_t blk_lvl = highest_syntactically_blocked_level(lvl, r, c);
                    blk_lvl > 0) {
                    on_pob_blocked(cur_idx, blk_lvl);
                    continue;
                }

                // Check if (r, c) is already reachable via witness cache or Init!
                {
                    int32_t wi = try_find_reach_witness(r, c);
                    if (wi == -2) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout_reason();
                        return;
                    }
                    if (wi >= 0) {
                        if (pbr >= 0) {
                            branches_[static_cast<size_t>(pbr)]
                                .child_witnesses[pobs_[cur_idx].branch_slot] = wi;
                            if (resolve_branch(static_cast<uint32_t>(pbr))) return;
                        }
                        continue;
                    }
                }

                assert(lvl >= 1);
                Cube core;
                Predecessor pred;
                int rres = check_rel_ind(lvl - 1, r, c, /*assume_neg_cube=*/true, &core, &pred);
                if (rres == SatSolver::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = timeout_reason();
                    return;
                }
                if (rres == SatSolver::UNSAT) {
                    if (!fix_init_disjoint(r, core, c)) {
                        if (check_timed_out()) {
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = timeout_reason();
                            return;
                        }
                        core = c;
                    }
                    generalize_mic(lvl - 1, r, core, /*depth=*/0);
                    if (check_timed_out()) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout_reason();
                        return;
                    }
                    uint32_t push_lvl = push_blocked_cube(lvl, r, core);
                    add_lemma(push_lvl, r, negate_cube(core));
                    on_pob_blocked(cur_idx, push_lvl);
                } else {
                    // SAT: predecessor tuple exists at lvl - 1!
                    const size_t m = pred.rel_ids.size();
                    BranchWait nbr;
                    nbr.parent_pob = static_cast<int32_t>(cur_idx);
                    nbr.is_query = false;
                    nbr.sub_idx = pred.trans_sub_idx;
                    nbr.target_level = lvl;
                    nbr.child_rels = std::move(pred.rel_ids);
                    nbr.child_cubes = std::move(pred.cubes);
                    nbr.child_witnesses.assign(m, -1);

                    // At lvl == 1, F_0 == Init, so every slot ALREADY has a concrete Init witness!
                    if (lvl == 1) {
                        for (size_t j = 0; j < m; ++j) {
                            int32_t fi = pred.fired_fact_subs[j];
                            if (fi >= 0) {
                                nbr.child_witnesses[j] = add_witness(
                                    nbr.child_rels[j],
                                    fact_subs_[static_cast<size_t>(fi)].orig_clause_id,
                                    std::move(pred.full_states[j]), {});
                            }
                        }
                    }

                    uint32_t br_idx = static_cast<uint32_t>(branches_.size());
                    branches_.push_back(std::move(nbr));
                    if (resolve_branch(br_idx)) return;
                }
            }
        }

        // Phase B: Advance frontier to k + 1 and propagate clauses forward.
        act_f_.push_back(sat_->new_var());
        frames_.emplace_back(rels_.size());
        max_frame_ = k + 1;

        for (uint32_t i = 1; i <= k; ++i) {
            for (size_t r = 0; r < rels_.size(); ++r) {
                const uint32_t rid = static_cast<uint32_t>(r);
                std::vector<ClauseEntry> cur = std::move(frames_[i][r]);
                frames_[i][r].clear();

                for (ClauseEntry& ce : cur) {
                    if (check_timed_out()) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout_reason();
                        return;
                    }
                    if (is_clause_subsumed_at_or_above(i + 1, rid, ce.lits, ce.sig)) {
                        continue;
                    }
                    Cube neg_cl = negate_clause(ce.lits);
                    Cube core;
                    int pres = check_rel_ind(i, rid, neg_cl, /*assume_neg_cube=*/false,
                                             &core, nullptr);
                    if (pres == SatSolver::UNKNOWN) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout_reason();
                        return;
                    }
                    if (pres == SatSolver::UNSAT) {
                        if (!fix_init_disjoint(rid, core, neg_cl)) {
                            core = std::move(neg_cl);
                        }
                        Clause pushed = negate_cube(core);
                        add_lemma(i + 1, rid, pushed, /*bump_activity=*/false);
                    } else {
                        frames_[i][r].push_back(std::move(ce));
                    }
                }
            }

            // Syntactic fixedpoint check: F_i == F_{i+1} iff frames_[i][r] is empty for all r!
            bool all_empty = true;
            for (size_t r = 0; r < rels_.size(); ++r) {
                if (!frames_[i][r].empty()) {
                    all_empty = false;
                    break;
                }
            }
            if (all_empty) {
                build_solution_from_fixedpoint(i, res);
                return;
            }
        }
    }

    res.status = LBool::UNKNOWN;
    res.reason_unknown = "max-level";
}


} // namespace helix::chc::bit_ic3_detail

namespace helix::chc {

// =========================================================================
// Public Entrypoints
// =========================================================================

bool ChcBitIc3::is_applicable(const ChcProblem& prob,
                              const BitIc3Config& cfg,
                              std::string* reason) {
    using namespace bit_ic3_detail;
    if (!prob.th) {
        if (reason) *reason = "null-theory";
        return false;
    }
    for (FunctionSymbol* bg : prob.bg_funs) {
        if (bg && !bg->is_defined()) {
            if (reason) *reason = "uninterpreted-bg-fun:" + std::string(bg->name());
            return false;
        }
    }

    for (const RelSym& r : prob.rels) {
        for (Sort* s : r.arg_sorts) {
            if (!is_pure_bv_bool_sort(s)) {
                if (reason) *reason = "non-bv-bool-rel-param";
                return false;
            }
        }
    }

    std::unordered_set<const Term*> visited;
    std::unordered_set<const FunctionSymbol*> visited_defs;
    for (const HornClause& c : prob.clauses) {
        if (c.constraint &&
            !validate_pure_bv_bool_term(c.constraint, visited, visited_defs, reason)) {
            return false;
        }
        for (const RelApp& b : c.body) {
            for (Term* a : b.args) {
                if (!validate_pure_bv_bool_term(a, visited, visited_defs, reason)) {
                    return false;
                }
            }
        }
        if (c.head.has_value()) {
            for (Term* a : c.head->args) {
                if (!validate_pure_bv_bool_term(a, visited, visited_defs, reason)) {
                    return false;
                }
            }
        }
    }

    // Check COI-pruned live parameter bit budgets when COI is enabled.
    std::vector<std::vector<bool>> live_params;
    if (cfg.use_coi_pruning) {
        live_params = compute_live_params(prob, cfg.max_or_branches);
    }

    uint64_t total_bits = 0;
    for (size_t r = 0; r < prob.rels.size(); ++r) {
        const RelSym& rs = prob.rels[r];
        uint64_t rel_bits = 0;
        for (size_t p = 0; p < rs.arg_sorts.size(); ++p) {
            if (cfg.use_coi_pruning && !live_params[r][p]) continue;
            const Sort* s = rs.arg_sorts[p]->real_sort();
            rel_bits += s->is_bool_sort() ? 1u : s->bitvec_width();
        }
        if (rel_bits > cfg.max_state_bits) {
            if (reason) *reason = "max-state-bits-exceeded";
            return false;
        }
        total_bits += rel_bits;
        if (total_bits > cfg.max_total_state_bits) {
            if (reason) *reason = "max-total-state-bits-exceeded";
            return false;
        }
    }
    return true;
}

BitIc3Result ChcBitIc3::solve(const ChcProblem& prob,
                              const BitIc3Config& cfg,
                              const TimeoutHandler* timeout) {
    using namespace bit_ic3_detail;
    BitIc3Result res;
    std::string why;
    if (!is_applicable(prob, cfg, &why)) {
        res.status = LBool::UNKNOWN;
        res.reason_unknown = "inapplicable:" + why;
        return res;
    }

    BitIc3Engine engine(prob, cfg, timeout);
    return engine.run();
}

} // namespace helix::chc
