#include "chc/engines/bit_ic3/chc_bit_ic3_internal.hpp"

#include "chc/chc_verifier.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc::bit_ic3_detail {

// =========================================================================
// BitIc3Engine: CEX Replay, Bit-Clause Simplification & Invariant Synthesis
// =========================================================================

std::vector<Term*> BitIc3Engine::decode_live_state_to_ground_args(uint32_t r,
                                                    const std::vector<uint8_t>& live_bits) {
    const RelLayout& rl = rels_[r];
    std::vector<uint8_t> orig_bits(rl.orig_num_bits, 0);
    for (uint32_t cb = 0; cb < rl.num_bits && cb < live_bits.size(); ++cb) {
        orig_bits[rl.live_to_orig[cb]] = live_bits[cb];
    }
    std::vector<Term*> args;
    args.reserve(rl.params.size());
    for (const ParamLayout& pl : rl.params) {
        if (pl.is_bool) {
            args.push_back(orig_bits[pl.orig_bit_offset] ? th_.true_term() : th_.false_term());
        } else {
            BigInt val(0);
            for (uint32_t b = 0; b < pl.width; ++b) {
                if (orig_bits[pl.orig_bit_offset + b]) {
                    mpz_setbit(val.raw(), b);
                }
            }
            args.push_back(th_.bitvec_const(val, pl.width));
        }
    }
    return args;
}

// Concrete single-step replay for a multi-body transition `trans_sub_idx`:
// Pins every body slot k to `witnesses_[child_witnesses[k]].state` and `nxt` to `target_cube`.
// Returns new ReachWitness index (>= 0) on success, -1 on failure/timeout.
int32_t BitIc3Engine::replay_trans_witness(uint32_t trans_sub_idx,
                             const std::vector<int32_t>& child_witnesses,
                             const Cube& target_cube) {
    const TransSub& ts = trans_subs_[trans_sub_idx];
    const uint32_t h = ts.head_rel;
    const RelLayout& hrl = rels_[h];
    assert(child_witnesses.size() == ts.body_slots.size());

    sat_->assume(ts.sel_lit);
    for (size_t k = 0; k < ts.body_slots.size(); ++k) {
        const uint32_t br = ts.body_slots[k].rel_id;
        const uint32_t bs = ts.body_slots[k].slot;
        const RelLayout& brl = rels_[br];
        const auto& cst = witnesses_[static_cast<size_t>(child_witnesses[k])].state;
        for (uint32_t b = 0; b < brl.num_bits; ++b) {
            sat_->assume(cst[b] ? brl.slot_sat[bs][b] : -brl.slot_sat[bs][b]);
        }
    }
    for (BitLit l : target_cube) sat_->assume(to_nxt_sat(h, l));

    int r = sat_solve();
    if (r != SatSolver::SAT) return -1;

    std::vector<uint8_t> head_state(hrl.num_bits, 0);
    for (uint32_t b = 0; b < hrl.num_bits; ++b) {
        head_state[b] = (sat_->value(hrl.nxt_sat[b]) > 0) ? 1u : 0u;
    }
    sat_->release_model();

    std::vector<uint32_t> kids;
    kids.reserve(child_witnesses.size());
    for (int32_t cw : child_witnesses) kids.push_back(static_cast<uint32_t>(cw));
    return add_witness(h, ts.orig_clause_id, std::move(head_state), std::move(kids));
}

bool BitIc3Engine::finish_cex_from_query_witnesses(uint32_t query_sub_idx,
                                     const std::vector<int32_t>& child_witnesses,
                                     BitIc3Result& res) {
    const QuerySub& qs = query_subs_[query_sub_idx];
    assert(child_witnesses.size() == qs.body_slots.size());

    ChcCounterexample cex;
    std::unordered_map<uint32_t, uint32_t> w_to_node;

    std::function<uint32_t(uint32_t)> emit_witness = [&](uint32_t wi) -> uint32_t {
        if (auto it = w_to_node.find(wi); it != w_to_node.end()) return it->second;
        const ReachWitness& w = witnesses_[wi];
        std::vector<uint32_t> child_ids;
        child_ids.reserve(w.child_witnesses.size());
        for (uint32_t cwi : w.child_witnesses) {
            child_ids.push_back(emit_witness(cwi));
        }
        uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
        CexNode cn;
        cn.id = nid;
        cn.clause_id = w.orig_clause_id;
        cn.children = std::move(child_ids);
        cn.head_instance = RelApp{w.rel_id, decode_live_state_to_ground_args(w.rel_id, w.state)};
        cex.nodes.push_back(std::move(cn));
        w_to_node[wi] = nid;
        return nid;
    };

    std::vector<uint32_t> q_children;
    q_children.reserve(child_witnesses.size());
    for (int32_t cw : child_witnesses) {
        q_children.push_back(emit_witness(static_cast<uint32_t>(cw)));
    }

    uint32_t qid = static_cast<uint32_t>(cex.nodes.size());
    CexNode qn;
    qn.id = qid;
    qn.clause_id = qs.orig_clause_id;
    qn.children = std::move(q_children);
    cex.nodes.push_back(std::move(qn));
    cex.root = qid;
    cex.valid = true;

    if (cfg_.verify_result) {
        std::string verr;
        // Populate exact ground instances on original parameters (including COI-pruned bits).
        if (!ChcVerifier::verify_counterexample(
                prob_, cex, verr, timeout_, cfg_.sat_solver, &cex)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "cex-verify-failed: " + verr;
            return false;
        }
    }
    res.status = LBool::UNSAT;
    res.cex = std::move(cex);
    return true;
}

uint64_t BitIc3Engine::compute_var_sig(const Clause& cl) noexcept {
    uint64_t s = 0;
    for (BitLit l : cl) s |= (uint64_t{1} << (bit_lit_var(l) & 63u));
    return s;
}

// Check if clause `a` resolves with clause `b` on a single literal `l in a`, `~l in b`
// such that `(a \ {l}) subseteq (b \ {~l})`. If so, writes `~l` into `out_neg_lit`.
bool BitIc3Engine::check_self_subsuming_res(const Clause& a,
                                     const Clause& b,
                                     BitLit& out_neg_lit) noexcept {
    if (a.empty() || a.size() > b.size()) return false;
    size_t i = 0;
    size_t j = 0;
    uint32_t flips = 0;
    BitLit flipped_in_b = 0;
    while (i < a.size() && j < b.size()) {
        uint32_t va = bit_lit_var(a[i]);
        uint32_t vb = bit_lit_var(b[j]);
        if (va == vb) {
            if (a[i] != b[j]) {
                if (++flips > 1) return false;
                flipped_in_b = b[j];
            }
            ++i;
            ++j;
        } else if (va > vb) {
            ++j;
        } else {
            return false;
        }
    }
    if (i != a.size() || flips != 1) return false;
    out_neg_lit = flipped_in_b;
    return true;
}

void BitIc3Engine::simplify_bit_clauses(std::vector<Clause>& clauses) {
    if (clauses.empty()) return;

    // 1. Canonicalize each clause: sort, deduplicate, drop tautologies.
    std::vector<Clause> clean;
    clean.reserve(clauses.size());
    for (Clause& cl : clauses) {
        std::sort(cl.begin(), cl.end());
        cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
        bool taut = false;
        for (size_t i = 0; i + 1 < cl.size(); ++i) {
            if (cl[i] == bit_lit_neg(cl[i + 1])) {
                taut = true;
                break;
            }
        }
        if (!taut) clean.push_back(std::move(cl));
    }
    clauses.swap(clean);
    if (clauses.empty()) return;

    auto drop_dups_and_subsumed = [&]() -> bool {
        std::sort(clauses.begin(), clauses.end(), [](const Clause& a, const Clause& b) {
            if (a.size() != b.size()) return a.size() < b.size();
            return a < b;
        });
        clauses.erase(std::unique(clauses.begin(), clauses.end()), clauses.end());
        if (!clauses.empty() && clauses[0].empty()) {
            clauses.resize(1);
            return false;
        }
        std::vector<uint64_t> sigs(clauses.size());
        for (size_t i = 0; i < clauses.size(); ++i) sigs[i] = compute_sig(clauses[i]);
        std::vector<uint8_t> dead(clauses.size(), 0);
        bool any_removed = false;
        const size_t n = clauses.size();
        if (n <= 2048) {
            for (size_t i = 0; i < n; ++i) {
                if (dead[i]) continue;
                for (size_t j = i + 1; j < n; ++j) {
                    if (dead[j]) continue;
                    if (clause_subsumes(clauses[i], sigs[i], clauses[j], sigs[j])) {
                        dead[j] = 1;
                        any_removed = true;
                    }
                }
            }
        }
        if (any_removed) {
            std::vector<Clause> kept;
            kept.reserve(n);
            for (size_t i = 0; i < n; ++i) {
                if (!dead[i]) kept.push_back(std::move(clauses[i]));
            }
            clauses.swap(kept);
        }
        return any_removed;
    };

    // 2. Bounded fixpoint: unit propagation + subsumption + self-subsuming resolution.
    for (int round = 0; round < 4; ++round) {
        bool changed = false;

        // Unit propagation
        std::unordered_set<BitLit> units;
        for (const Clause& cl : clauses) {
            if (cl.empty()) {
                clauses.assign(1, Clause{});
                return;
            }
            if (cl.size() == 1) units.insert(cl[0]);
        }
        for (BitLit u : units) {
            if (units.count(bit_lit_neg(u))) {
                clauses.assign(1, Clause{});
                return;
            }
        }
        if (!units.empty()) {
            std::vector<Clause> next;
            next.reserve(clauses.size());
            for (Clause& cl : clauses) {
                if (cl.size() == 1) {
                    next.push_back(std::move(cl));
                    continue;
                }
                bool satisfied = false;
                Clause shrunk;
                shrunk.reserve(cl.size());
                for (BitLit l : cl) {
                    if (units.count(l)) {
                        satisfied = true;
                        break;
                    }
                    if (units.count(bit_lit_neg(l))) {
                        changed = true;
                        continue;
                    }
                    shrunk.push_back(l);
                }
                if (satisfied) {
                    changed = true;
                    continue;
                }
                if (shrunk.empty()) {
                    clauses.assign(1, Clause{});
                    return;
                }
                next.push_back(std::move(shrunk));
            }
            clauses.swap(next);
        }

        if (drop_dups_and_subsumed()) changed = true;
        if (clauses.size() == 1 && clauses[0].empty()) return;

        // Self-subsuming resolution & complementary pair merging (on compact clause sets).
        const size_t n = clauses.size();
        if (n <= 512) {
            std::vector<uint64_t> vsigs(n);
            for (size_t i = 0; i < n; ++i) vsigs[i] = compute_var_sig(clauses[i]);
            std::vector<uint8_t> dead(n, 0);
            bool ssr_changed = false;

            for (size_t i = 0; i < n; ++i) {
                if (dead[i] || clauses[i].empty()) continue;
                for (size_t j = i + 1; j < n; ++j) {
                    if (dead[j] || clauses[j].empty()) continue;
                    if ((vsigs[i] & ~vsigs[j]) != 0ULL) continue;
                    BitLit neg_lit = 0;
                    if (check_self_subsuming_res(clauses[i], clauses[j], neg_lit)) {
                        const bool exact_pair = (clauses[i].size() == clauses[j].size());
                        auto it = std::lower_bound(clauses[j].begin(), clauses[j].end(), neg_lit);
                        if (it != clauses[j].end() && *it == neg_lit) {
                            clauses[j].erase(it);
                            vsigs[j] = compute_var_sig(clauses[j]);
                            ssr_changed = true;
                            if (exact_pair) dead[i] = 1;
                            if (clauses[j].empty()) {
                                clauses.assign(1, Clause{});
                                return;
                            }
                        }
                    }
                }
            }
            if (ssr_changed) {
                std::vector<Clause> kept;
                kept.reserve(n);
                for (size_t i = 0; i < n; ++i) {
                    if (!dead[i]) kept.push_back(std::move(clauses[i]));
                }
                clauses.swap(kept);
                changed = true;
            }
        }

        if (!changed) break;
    }
    drop_dups_and_subsumed();
}

Term* BitIc3Engine::mk_extract_term(Term* bv_var, uint32_t hi, uint32_t lo) {
    std::string hi_s = std::to_string(hi);
    std::string lo_s = std::to_string(lo);
    std::string_view idxs[2] = {hi_s, lo_s};
    Term* args[1] = {bv_var};
    return th_.term(smtlib::EXTRACT, idxs, nullptr, args);
}

Term* BitIc3Engine::mk_bv_not_term(Term* bv_term) {
    Term* args[1] = {bv_term};
    return th_.term(smtlib::BVNOT, args);
}

Term* BitIc3Engine::reconstruct_bv_param_group(TermVariable* var,
                                 uint32_t width,
                                 const std::vector<std::pair<uint32_t, bool>>& bit_reqs,
                                 bool is_conj) {
    assert(!bit_reqs.empty());
    if (bit_reqs.size() == 1) {
        uint32_t b = bit_reqs[0].first;
        bool want = bit_reqs[0].second;
        Term* target_const = th_.bitvec_const(BigInt(want ? 1 : 0), 1);
        if (width == 1) {
            return th_.mk_eq(var, target_const);
        }
        return th_.mk_eq(mk_extract_term(var, b, b), target_const);
    }

    auto eq_val = [&](bool want) -> bool { return is_conj ? want : !want; };

    uint32_t lo = bit_reqs.front().first;
    uint32_t hi = bit_reqs.back().first;
    bool contiguous = (hi - lo + 1u == static_cast<uint32_t>(bit_reqs.size()));

    Term* eq_atom = nullptr;
    if (contiguous) {
        uint32_t slice_w = hi - lo + 1u;
        BigInt pattern(0);
        for (const auto& [b, want] : bit_reqs) {
            if (eq_val(want)) {
                mpz_setbit(pattern.raw(), b - lo);
            }
        }
        Term* rhs = th_.bitvec_const(pattern, slice_w);
        if (lo == 0 && hi + 1u == width) {
            eq_atom = th_.mk_eq(var, rhs);
        } else {
            eq_atom = th_.mk_eq(mk_extract_term(var, hi, lo), rhs);
        }
    } else {
        BigInt mask(0);
        BigInt pattern(0);
        for (const auto& [b, want] : bit_reqs) {
            mpz_setbit(mask.raw(), b);
            if (eq_val(want)) {
                mpz_setbit(pattern.raw(), b);
            }
        }
        Term* and_args[2] = {var, th_.bitvec_const(mask, width)};
        Term* masked = th_.term(smtlib::BVAND, and_args);
        eq_atom = th_.mk_eq(masked, th_.bitvec_const(pattern, width));
    }

    return is_conj ? eq_atom : th_.mk_not(eq_atom);
}

Term* BitIc3Engine::reconstruct_cube_conj(uint32_t r, const Cube& cube) {
    if (cube.empty()) return th_.true_term();
    const RelLayout& rl = rels_[r];
    const auto& params = prob_.rels[r].canonical_params;

    std::vector<std::vector<std::pair<uint32_t, bool>>> by_param(rl.params.size());
    for (BitLit l : cube) {
        uint32_t ob = rl.live_to_orig[bit_lit_var(l)];
        const OrigBitInfo& bi = rl.orig_bit_info[ob];
        by_param[bi.param_idx].emplace_back(bi.local_bit, !bit_lit_is_neg(l));
    }
    std::vector<Term*> conj;
    for (size_t p = 0; p < rl.params.size(); ++p) {
        auto& reqs = by_param[p];
        if (reqs.empty()) continue;
        std::sort(reqs.begin(), reqs.end());
        const ParamLayout& pl = rl.params[p];
        TermVariable* var = params[p];
        if (pl.is_bool) {
            conj.push_back(reqs[0].second ? static_cast<Term*>(var) : th_.mk_not(var));
        } else {
            conj.push_back(reconstruct_bv_param_group(var, pl.width, reqs, /*is_conj=*/true));
        }
    }
    return mk_conj(th_, conj);
}

Term* BitIc3Engine::reconstruct_clause(uint32_t r, const Clause& cl) {
    if (cl.empty()) return th_.false_term();

    const RelLayout& rl = rels_[r];
    const auto& params = prob_.rels[r].canonical_params;

    std::vector<std::vector<std::pair<uint32_t, bool>>> by_param(rl.params.size());
    for (BitLit l : cl) {
        uint32_t ob = rl.live_to_orig[bit_lit_var(l)];
        const OrigBitInfo& bi = rl.orig_bit_info[ob];
        by_param[bi.param_idx].emplace_back(bi.local_bit, !bit_lit_is_neg(l));
    }

    std::vector<Term*> disj;
    for (size_t p = 0; p < rl.params.size(); ++p) {
        if (by_param[p].empty()) continue;
        const ParamLayout& pl = rl.params[p];
        TermVariable* var = params[p];
        if (pl.is_bool) {
            bool want = by_param[p][0].second;
            disj.push_back(want ? static_cast<Term*>(var) : th_.mk_not(var));
        } else {
            auto& reqs = by_param[p];
            std::sort(reqs.begin(), reqs.end());
            disj.push_back(reconstruct_bv_param_group(var, pl.width, reqs, /*is_conj=*/false));
        }
    }
    return mk_disj(th_, disj);
}

Term* BitIc3Engine::reconstruct_word_pred(uint32_t r, const WordLemma& wl) {
    const auto& params = prob_.rels[r].canonical_params;
    Term* v1 = params[wl.param1];
    auto mk_bin = [&](const char* op, Term* a, Term* b) -> Term* {
        Term* args[2] = {a, b};
        return th_.term(op, args);
    };
    switch (wl.kind) {
        case WordPredKind::Eq:
            return th_.mk_eq(v1, params[wl.param2]);
        case WordPredKind::Ule:
            return mk_bin(smtlib::BVULE, v1, params[wl.param2]);
        case WordPredKind::Sle:
            return mk_bin(smtlib::BVSLE, v1, params[wl.param2]);
        case WordPredKind::ConstUle:
            return mk_bin(smtlib::BVULE, v1, th_.bitvec_const(BigInt(wl.bound), wl.width));
        case WordPredKind::ConstUge:
            return mk_bin(smtlib::BVULE, th_.bitvec_const(BigInt(wl.bound), wl.width), v1);
        case WordPredKind::ConstSle:
            return mk_bin(smtlib::BVSLE, v1, th_.bitvec_const(BigInt(wl.bound), wl.width));
        case WordPredKind::ConstSge:
            return mk_bin(smtlib::BVSLE, th_.bitvec_const(BigInt(wl.bound), wl.width), v1);
        case WordPredKind::AddEq:
            return th_.mk_eq(mk_bin(smtlib::BVADD, v1, params[wl.param2]), params[wl.param3]);
        case WordPredKind::AddSle:
            return mk_bin(smtlib::BVSLE, mk_bin(smtlib::BVADD, v1, params[wl.param2]),
                          params[wl.param3]);
        case WordPredKind::SleAdd:
            return mk_bin(smtlib::BVSLE, params[wl.param3],
                          mk_bin(smtlib::BVADD, v1, params[wl.param2]));
    }
    return th_.true_term();
}

Term* BitIc3Engine::reconstruct_rel_invariant(uint32_t r, std::vector<Clause> clauses) {
    if (clauses.empty() && word_inf_lemmas_[r].empty() &&
        pc_reach_modes_[r].reachable_mode_cubes.empty()) {
        return th_.true_term();
    }
    for (const Clause& cl : clauses) {
        if (cl.empty()) return th_.false_term();
    }

    if (cfg_.use_clause_simplify) {
        simplify_bit_clauses(clauses);
        if (!clauses.empty() && clauses[0].empty()) return th_.false_term();
    }

    const RelLayout& rl = rels_[r];
    const auto& params = prob_.rels[r].canonical_params;

    std::vector<Term*> conj;
    conj.reserve(clauses.size() + word_inf_lemmas_[r].size() + 1);

    // 0. Emit reachable PC-mode disjunction if discovered by PC-mode Houdini.
    if (!pc_reach_modes_[r].reachable_mode_cubes.empty()) {
        std::vector<Term*> modes;
        modes.reserve(pc_reach_modes_[r].reachable_mode_cubes.size());
        for (const Cube& mc : pc_reach_modes_[r].reachable_mode_cubes) {
            modes.push_back(reconstruct_cube_conj(r, mc));
        }
        conj.push_back(mk_disj(th_, modes));
    }

    // Track unconditional word equalities from word_inf_lemmas_ so we skip duplicate bit-eqs.
    std::set<std::pair<uint32_t, uint32_t>> word_eq_pairs;

    // 1. Emit compact WordLemmas (grouping by (pc_mode, pc_cube)).
    if (!word_inf_lemmas_[r].empty()) {
        std::map<std::pair<uint8_t, Cube>, std::vector<Term*>> by_pc;
        for (const WordLemma& wl : word_inf_lemmas_[r]) {
            if (wl.pc_mode == PcGuardMode::None && wl.kind == WordPredKind::Eq) {
                uint32_t pmin = std::min(wl.param1, wl.param2);
                uint32_t pmax = std::max(wl.param1, wl.param2);
                word_eq_pairs.insert({pmin, pmax});
            }
            by_pc[{static_cast<uint8_t>(wl.pc_mode), wl.pc_cube}].push_back(
                reconstruct_word_pred(r, wl));
        }
        for (auto& [key, preds] : by_pc) {
            auto mode = static_cast<PcGuardMode>(key.first);
            const Cube& pc_cube = key.second;
            Term* body = mk_conj(th_, preds);
            if (mode == PcGuardMode::None || pc_cube.empty()) {
                conj.push_back(body);
            } else if (mode == PcGuardMode::ExcludePc) {
                Term* pc_t = reconstruct_cube_conj(r, pc_cube);
                Term* disj_args[2] = {pc_t, body};
                conj.push_back(mk_disj(th_, disj_args));
            } else {
                Term* pc_t = reconstruct_cube_conj(r, pc_cube);
                conj.push_back(th_.mk_implies(pc_t, body));
            }
        }
    }

    // 2. Detect complementary binary clause pairs representing bit equalities (b1 == b2 / b1 == !b2).
    std::vector<uint8_t> consumed(clauses.size(), 0);
    if (cfg_.use_clause_simplify) {
        struct BinKey {
            BitLit l1;
            BitLit l2;
            bool operator<(const BinKey& o) const noexcept {
                return l1 != o.l1 ? l1 < o.l1 : l2 < o.l2;
            }
        };
        std::map<BinKey, size_t> bin_map;
        for (size_t i = 0; i < clauses.size(); ++i) {
            if (clauses[i].size() == 2) {
                bin_map[{clauses[i][0], clauses[i][1]}] = i;
            }
        }

        struct BitEqItem {
            uint32_t p1;
            uint32_t lb1;
            uint32_t p2;
            uint32_t lb2;
            bool same_pol;
        };
        std::vector<BitEqItem> bit_eqs;

        for (size_t i = 0; i < clauses.size(); ++i) {
            if (consumed[i] || clauses[i].size() != 2) continue;
            BitLit a = clauses[i][0];
            BitLit b = clauses[i][1];
            BitLit na = bit_lit_neg(a);
            BitLit nb = bit_lit_neg(b);
            if (na > nb) std::swap(na, nb);
            auto it = bin_map.find({na, nb});
            if (it == bin_map.end() || it->second == i || consumed[it->second]) continue;

            // (a v b) /\ (~a v ~b)  <=>  a == ~b.
            uint32_t ob1 = rl.live_to_orig[bit_lit_var(a)];
            uint32_t ob2 = rl.live_to_orig[bit_lit_var(b)];
            const OrigBitInfo& bi1 = rl.orig_bit_info[ob1];
            const OrigBitInfo& bi2 = rl.orig_bit_info[ob2];
            // Only merge when both are Bool or both are BV (keeps SMT terms crisp & clean).
            if (rl.params[bi1.param_idx].is_bool != rl.params[bi2.param_idx].is_bool) continue;

            consumed[i] = 1;
            consumed[it->second] = 1;

            // a == ~b means: (bit1 ^ neg(a)) == !(bit2 ^ neg(b))
            // => same_pol iff neg(a) != neg(b).
            bool same_pol = (bit_lit_is_neg(a) != bit_lit_is_neg(b));
            uint32_t p1 = bi1.param_idx, lb1 = bi1.local_bit;
            uint32_t p2 = bi2.param_idx, lb2 = bi2.local_bit;
            if (p1 > p2 || (p1 == p2 && lb1 > lb2)) {
                std::swap(p1, p2);
                std::swap(lb1, lb2);
            }
            bit_eqs.push_back({p1, lb1, p2, lb2, same_pol});
        }

        // Group aligned BV bit equalities (p1 != p2, same width, lb1 == lb2, same_pol) into slices/words!
        std::map<std::tuple<uint32_t, uint32_t, bool>, std::vector<uint32_t>> aligned_bv;
        std::vector<BitEqItem> misc_eqs;
        for (const BitEqItem& eq : bit_eqs) {
            if (!rl.params[eq.p1].is_bool && eq.p1 != eq.p2 &&
                rl.params[eq.p1].width == rl.params[eq.p2].width && eq.lb1 == eq.lb2) {
                if (eq.same_pol && word_eq_pairs.count({eq.p1, eq.p2})) {
                    continue; // Already emitted as (= x y) from WordLemma!
                }
                aligned_bv[{eq.p1, eq.p2, eq.same_pol}].push_back(eq.lb1);
            } else {
                misc_eqs.push_back(eq);
            }
        }

        for (auto& [key, bits] : aligned_bv) {
            auto [p1, p2, same_pol] = key;
            const uint32_t w = rl.params[p1].width;
            std::sort(bits.begin(), bits.end());
            bits.erase(std::unique(bits.begin(), bits.end()), bits.end());
            Term* v1 = params[p1];
            Term* v2 = params[p2];

            if (bits.size() == w) {
                conj.push_back(same_pol ? th_.mk_eq(v1, v2) : th_.mk_eq(v1, mk_bv_not_term(v2)));
            } else {
                // Emit maximal contiguous runs [lo .. hi] as slice equalities!
                size_t idx = 0;
                while (idx < bits.size()) {
                    uint32_t lo = bits[idx];
                    uint32_t hi = lo;
                    while (idx + 1 < bits.size() && bits[idx + 1] == hi + 1u) {
                        hi = bits[++idx];
                    }
                    ++idx;
                    Term* s1 = (lo == 0 && hi + 1u == w) ? v1 : mk_extract_term(v1, hi, lo);
                    Term* s2 = (lo == 0 && hi + 1u == w) ? v2 : mk_extract_term(v2, hi, lo);
                    if (same_pol) {
                        conj.push_back(th_.mk_eq(s1, s2));
                    } else if (lo == hi) {
                        conj.push_back(th_.mk_not(th_.mk_eq(s1, s2)));
                    } else {
                        conj.push_back(th_.mk_eq(s1, mk_bv_not_term(s2)));
                    }
                }
            }
        }

        for (const BitEqItem& eq : misc_eqs) {
            Term* v1 = params[eq.p1];
            Term* v2 = params[eq.p2];
            if (rl.params[eq.p1].is_bool) {
                conj.push_back(eq.same_pol ? th_.mk_eq(v1, v2)
                                           : th_.mk_eq(v1, th_.mk_not(v2)));
            } else {
                Term* b1 = (rl.params[eq.p1].width == 1u)
                               ? v1
                               : mk_extract_term(v1, eq.lb1, eq.lb1);
                Term* b2 = (rl.params[eq.p2].width == 1u)
                               ? v2
                               : mk_extract_term(v2, eq.lb2, eq.lb2);
                conj.push_back(eq.same_pol ? th_.mk_eq(b1, b2)
                                           : th_.mk_not(th_.mk_eq(b1, b2)));
            }
        }
    }

    // 3. Merge remaining unit clauses per parameter and reconstruct general clauses.
    std::vector<std::vector<std::pair<uint32_t, bool>>> unit_by_param(rl.params.size());
    for (size_t i = 0; i < clauses.size(); ++i) {
        if (consumed[i]) continue;
        const Clause& cl = clauses[i];
        if (cl.size() == 1) {
            BitLit l = cl[0];
            uint32_t ob = rl.live_to_orig[bit_lit_var(l)];
            const OrigBitInfo& bi = rl.orig_bit_info[ob];
            unit_by_param[bi.param_idx].emplace_back(bi.local_bit, !bit_lit_is_neg(l));
        } else {
            conj.push_back(reconstruct_clause(r, cl));
        }
    }

    for (size_t p = 0; p < rl.params.size(); ++p) {
        auto& reqs = unit_by_param[p];
        if (reqs.empty()) continue;
        std::sort(reqs.begin(), reqs.end());
        for (size_t i = 0; i + 1 < reqs.size(); ++i) {
            if (reqs[i].first == reqs[i + 1].first && reqs[i].second != reqs[i + 1].second) {
                return th_.false_term();
            }
        }
        reqs.erase(std::unique(reqs.begin(), reqs.end()), reqs.end());

        const ParamLayout& pl = rl.params[p];
        TermVariable* var = params[p];
        if (pl.is_bool) {
            conj.push_back(reqs[0].second ? static_cast<Term*>(var) : th_.mk_not(var));
        } else {
            conj.push_back(reconstruct_bv_param_group(var, pl.width, reqs, /*is_conj=*/true));
        }
    }

    return mk_conj(th_, conj);
}

bool BitIc3Engine::build_solution_from_fixedpoint(uint32_t fp_level, BitIc3Result& res) {
    ChcSolution sol;
    for (size_t r = 0; r < rels_.size(); ++r) {
        Term* body = nullptr;
        if (!rels_[r].fwd_reachable) {
            body = th_.false_term();
        } else if (!rels_[r].reaches_query) {
            body = th_.true_term();
        } else {
            std::vector<Clause> inv_clauses;
            for (const ClauseEntry& ce : inf_clauses_[r]) {
                inv_clauses.push_back(ce.lits);
            }
            for (uint32_t j = fp_level + 1; j <= max_frame_; ++j) {
                for (const ClauseEntry& ce : frames_[j][r]) {
                    inv_clauses.push_back(ce.lits);
                }
            }
            body = reconstruct_rel_invariant(static_cast<uint32_t>(r), std::move(inv_clauses));
        }
        sol.set(prob_.rels[r].id, prob_.rels[r].fn, prob_.rels[r].canonical_params, body);
    }

    if (cfg_.verify_result) {
        std::string verr;
        if (!ChcVerifier::verify_solution(prob_, sol, verr, timeout_, cfg_.sat_solver)) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = "verify-failed: " + verr;
            return false;
        }
    }
    res.status = LBool::SAT;
    res.solution = std::move(sol);
    return true;
}


} // namespace helix::chc::bit_ic3_detail
