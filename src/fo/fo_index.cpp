#include "fo/fo_index.hpp"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::fo::detail {

FoGroundCC::FoGroundCC() {
    ensure_node(kTrueSentinel);
    ensure_node(kFalseSentinel);
    diseqs_.push_back(DiseqRec{kTrueSentinel, kFalseSentinel, {}, kNoProofStep});
}


bool FoGroundCC::assert_unit(const FoTermArena& arena,
                 const FoLit& lit,
                 const std::vector<uint32_t>& origins,
                 uint32_t proof_id) {
    if (unsat_) return true;
    if (!arena.is_ground(lit.lhs)) return false;
    if (lit.is_eq && !arena.is_ground(lit.rhs)) return false;
    if (uf_parent_.size() >= kMaxTerms) return false;

    if (lit.is_eq) {
        register_term(arena, lit.lhs);
        register_term(arena, lit.rhs);
        if (lit.positive) {
            pending_merges_.push_back(MergeReq{lit.lhs, lit.rhs, false, origins, proof_id});
        } else {
            diseqs_.push_back(DiseqRec{lit.lhs, lit.rhs, origins, proof_id});
        }
    } else {
        register_term(arena, lit.lhs);
        pending_merges_.push_back(
            MergeReq{lit.lhs, lit.positive ? kTrueSentinel : kFalseSentinel, false, origins, proof_id});
    }
    return propagate(arena);
}


void FoGroundCC::ensure_node(FoTermId t) {
    if (uf_parent_.find(t) == uf_parent_.end()) {
        uf_parent_[t] = t;
        proof_parent_[t] = t;
        class_members_[t].push_back(t);
    }
}


FoTermId FoGroundCC::find(FoTermId x) noexcept {
    FoTermId r = x;
    while (true) {
        auto it = uf_parent_.find(r);
        if (it == uf_parent_.end() || it->second == r) break;
        r = it->second;
    }
    FoTermId cur = x;
    while (cur != r) {
        FoTermId nxt = uf_parent_[cur];
        uf_parent_[cur] = r;
        cur = nxt;
    }
    return r;
}


void FoGroundCC::reroot_proof(FoTermId x) {
    std::vector<FoTermId> chain;
    FoTermId cur = x;
    while (true) {
        chain.push_back(cur);
        auto it = proof_parent_.find(cur);
        if (it == proof_parent_.end() || it->second == cur) break;
        cur = it->second;
    }
    for (size_t i = chain.size(); i > 1; --i) {
        FoTermId child = chain[i - 2];
        FoTermId par = chain[i - 1];
        proof_parent_[par] = child;
        proof_edge_[par] = std::move(proof_edge_[child]);
    }
    proof_parent_[x] = x;
    proof_edge_.erase(x);
}


void FoGroundCC::explain_eq(const FoTermArena& arena, FoTermId x, FoTermId y,
                std::vector<uint32_t>& out_origins,
                std::vector<uint32_t>& out_pids) const {
    std::vector<std::pair<FoTermId, FoTermId>> worklist{{x, y}};
    std::unordered_set<uint64_t> seen_pairs;

    auto collect_ancestors = [&](FoTermId start, std::vector<FoTermId>& path) {
        path.clear();
        FoTermId cur = start;
        while (true) {
            path.push_back(cur);
            auto it = proof_parent_.find(cur);
            if (it == proof_parent_.end() || it->second == cur) break;
            cur = it->second;
        }
    };

    std::vector<FoTermId> pa, pb;
    while (!worklist.empty()) {
        auto [u, v] = worklist.back();
        worklist.pop_back();
        if (u == v) continue;
        FoTermId lo = std::min(u, v), hi = std::max(u, v);
        uint64_t pk = (static_cast<uint64_t>(lo) << 32) | static_cast<uint64_t>(hi);
        if (!seen_pairs.insert(pk).second) continue;

        collect_ancestors(u, pa);
        collect_ancestors(v, pb);
        std::unordered_set<FoTermId> in_pa(pa.begin(), pa.end());
        FoTermId lca = kNullTerm;
        for (FoTermId n : pb) {
            if (in_pa.count(n)) {
                lca = n;
                break;
            }
        }
        if (lca == kNullTerm) continue;

        auto walk_to_lca = [&](FoTermId start) {
            FoTermId cur = start;
            while (cur != lca) {
                auto eit = proof_edge_.find(cur);
                if (eit != proof_edge_.end()) {
                    const ProofEdge& pe = eit->second;
                    if (!pe.is_cong) {
                        out_origins = merge_origins(out_origins, pe.origins);
                        if (pe.proof_id != kNoProofStep) out_pids.push_back(pe.proof_id);
                    } else if (pe.a != kTrueSentinel && pe.a != kFalseSentinel &&
                               pe.b != kTrueSentinel && pe.b != kFalseSentinel) {
                        auto args_a = arena.args(pe.a);
                        auto args_b = arena.args(pe.b);
                        const size_t ar = std::min(args_a.size(), args_b.size());
                        for (size_t i = 0; i < ar; ++i) {
                            if (args_a[i] != args_b[i]) {
                                worklist.emplace_back(args_a[i], args_b[i]);
                            }
                        }
                    }
                }
                auto pit = proof_parent_.find(cur);
                if (pit == proof_parent_.end() || pit->second == cur) break;
                cur = pit->second;
            }
        };
        walk_to_lca(u);
        walk_to_lca(v);
    }
}


void FoGroundCC::register_term(const FoTermArena& arena, FoTermId t) {
    if (uf_parent_.find(t) != uf_parent_.end()) return;
    ensure_node(t);
    if (t == kTrueSentinel || t == kFalseSentinel || is_var(t)) return;
    const uint16_t ar = arena.arity_of(t);
    if (ar == 0) return;

    auto args = arena.args(t);
    for (FoTermId a : args) {
        register_term(arena, a);
    }

    SigKey key;
    key.sym = arena.sym_of(t);
    key.reps.reserve(ar);
    for (FoTermId a : args) {
        key.reps.push_back(find(a));
    }

    auto [it, inserted] = sig_table_.emplace(key, t);
    if (!inserted) {
        if (it->second != t) {
            pending_merges_.push_back(MergeReq{t, it->second, true, {}, kNoProofStep});
        }
    } else {
        for (FoTermId r : key.reps) {
            use_list_[r].push_back(t);
        }
    }
}


bool FoGroundCC::propagate(const FoTermArena& arena) {
    while (!pending_merges_.empty()) {
        MergeReq req = std::move(pending_merges_.back());
        pending_merges_.pop_back();
        FoTermId ru = find(req.u);
        FoTermId rv = find(req.v);
        if (ru == rv) continue;

        // Attach smaller class's proof tree to larger class along exact endpoints (u, v)!
        FoTermId attach_from = req.v;
        FoTermId attach_to = req.u;
        if (class_members_[ru].size() < class_members_[rv].size()) {
            std::swap(ru, rv);
            std::swap(attach_from, attach_to);
        }
        reroot_proof(attach_from);
        proof_parent_[attach_from] = attach_to;
        proof_edge_[attach_from] = ProofEdge{
            req.u, req.v, req.is_cong, std::move(req.origins), req.proof_id};

        uf_parent_[rv] = ru;
        auto& dst_m = class_members_[ru];
        auto& src_m = class_members_[rv];
        dst_m.insert(dst_m.end(), src_m.begin(), src_m.end());
        src_m.clear();

        auto uit = use_list_.find(rv);
        if (uit != use_list_.end()) {
            auto moved_uses = std::move(uit->second);
            uit->second.clear();
            for (FoTermId parent : moved_uses) {
                const uint16_t ar = arena.arity_of(parent);
                SigKey key;
                key.sym = arena.sym_of(parent);
                key.reps.reserve(ar);
                for (FoTermId a : arena.args(parent)) {
                    key.reps.push_back(find(a));
                }
                auto [sit, inserted] = sig_table_.emplace(std::move(key), parent);
                if (!inserted) {
                    if (sit->second != parent) {
                        pending_merges_.push_back(MergeReq{parent, sit->second, true, {}, kNoProofStep});
                    }
                } else {
                    use_list_[ru].push_back(parent);
                }
            }
        }
    }

    for (const DiseqRec& d : diseqs_) {
        if (find(d.x) == find(d.y)) {
            unsat_ = true;
            unsat_origins_ = d.origins;
            unsat_proof_ids_.clear();
            if (d.proof_id != kNoProofStep) unsat_proof_ids_.push_back(d.proof_id);
            explain_eq(arena, d.x, d.y, unsat_origins_, unsat_proof_ids_);
            std::sort(unsat_proof_ids_.begin(), unsat_proof_ids_.end());
            unsat_proof_ids_.erase(
                std::unique(unsat_proof_ids_.begin(), unsat_proof_ids_.end()),
                unsat_proof_ids_.end());
            return true;
        }
    }
    return false;
}


int FoGlobalSubsumption::simplify(const FoTermArena& arena,
             std::vector<FoLit>& lits,
             std::vector<uint32_t>& io_origins,
             std::vector<uint32_t>* out_proof_ids) {
    if (out_proof_ids) out_proof_ids->clear();
    if (unsat_) return 3;
    if (clauses_added_ == 0 || lits.empty()) return 0;

    std::array<std::pair<size_t, int32_t>, 32> tracked{};
    size_t n_tracked = 0;
    bool all_ground = true;
    for (size_t i = 0; i < lits.size(); ++i) {
        const FoLit& l = lits[i];
        const bool gr = arena.is_ground(l.lhs) && (!l.is_eq || arena.is_ground(l.rhs));
        if (!gr) {
            all_ground = false;
            continue;
        }
        int32_t sl = lookup_lit(l);
        if (sl != 0 && n_tracked < tracked.size()) {
            tracked[n_tracked++] = {i, sl};
        }
    }
    if (n_tracked == 0) return 0;

    // 1. Check whether `tracked` ground literals are ALREADY propositionally entailed by `sat_`!
    sat_.set_conflict_limit(60);
    for (size_t i = 0; i < n_tracked; ++i) {
        sat_.assume(-tracked[i].second);
    }
    int res = sat_.solve();
    if (res == 20) {
        std::vector<FoLit> core;
        std::vector<int32_t> neg_core_slits;
        core.reserve(n_tracked);
        neg_core_slits.reserve(n_tracked);
        for (size_t i = 0; i < n_tracked; ++i) {
            if (sat_.failed(-tracked[i].second)) {
                core.push_back(lits[tracked[i].first]);
                neg_core_slits.push_back(-tracked[i].second);
            }
        }
        if (core.empty()) {
            unsat_ = true;
            unsat_origins_ = extract_entailment_origins({}, &unsat_proof_ids_);
            return 3;
        }
        if (core.size() < lits.size()) {
            io_origins = extract_entailment_origins(neg_core_slits, out_proof_ids);
            lits = std::move(core);
            return 1;
        }
        if (all_ground && lits.size() >= 2) {
            return 2;
        }
        return 0;
    }

    // 2. Drop individual tracked ground literals whose negation is unconditionally entailed by `sat_`.
    if (n_tracked <= 6) {
        std::vector<uint8_t> drop(lits.size(), 0);
        std::vector<int32_t> dropped_slits;
        sat_.set_conflict_limit(20);
        for (size_t i = 0; i < n_tracked; ++i) {
            sat_.assume(tracked[i].second);
            if (sat_.solve() == 20) {
                drop[tracked[i].first] = 1;
                dropped_slits.push_back(tracked[i].second);
            }
        }
        if (!dropped_slits.empty()) {
            for (int32_t dsl : dropped_slits) {
                std::vector<uint32_t> step_pids;
                io_origins = merge_origins(
                    io_origins,
                    extract_entailment_origins({dsl}, out_proof_ids ? &step_pids : nullptr));
                if (out_proof_ids) {
                    out_proof_ids->insert(out_proof_ids->end(), step_pids.begin(), step_pids.end());
                }
            }
            std::vector<FoLit> kept;
            kept.reserve(lits.size());
            for (size_t i = 0; i < lits.size(); ++i) {
                if (!drop[i]) kept.push_back(lits[i]);
            }
            lits = std::move(kept);
            return 1;
        }
    }
    return 0;
}

// Add an unconditional (`splits.empty()`) 100%-ground clause into `sat_`.
// Returns true iff `sat_` proves propositional UNSAT (populates `unsat_origins()` / `unsat_proof_ids()`).

bool FoGlobalSubsumption::add_ground_clause(const FoTermArena& arena,
                       const std::vector<FoLit>& lits,
                       const std::vector<uint32_t>& origins,
                       uint32_t proof_id) {
    if (unsat_) return true;
    if (clauses_added_ >= kMaxGroundClauses || lits.empty() || lits.size() > 12) return false;
    for (const FoLit& l : lits) {
        if (!arena.is_ground(l.lhs) || (l.is_eq && !arena.is_ground(l.rhs))) return false;
    }
    if (atom_to_var_.size() + lits.size() > kMaxGroundVars) return false;

    if (proof_id != kNoProofStep) has_proof_ids_ = true;
    std::vector<int32_t> slits;
    slits.reserve(lits.size());
    for (const FoLit& l : lits) {
        int32_t sl = intern_lit(l);
        slits.push_back(sl);
        sat_.add(sl);
    }
    sat_.add(0);
    stored_clauses_.push_back(StoredClause{std::move(slits), origins, proof_id});
    all_origins_ = merge_origins(all_origins_, origins);
    ++clauses_added_;

    if (lits.size() == 1 || (clauses_added_ & 31u) == 0) {
        sat_.set_conflict_limit(100);
        if (sat_.solve() == 20) {
            unsat_ = true;
            unsat_origins_ = extract_entailment_origins({}, &unsat_proof_ids_);
            return true;
        }
    }
    return false;
}


int32_t FoGlobalSubsumption::lookup_lit(const FoLit& l) const noexcept {
    AtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
    auto it = atom_to_var_.find(key);
    if (it == atom_to_var_.end()) return 0;
    return l.positive ? it->second : -it->second;
}


int32_t FoGlobalSubsumption::intern_lit(const FoLit& l) {
    AtomKey key{l.is_eq, l.lhs, l.is_eq ? l.rhs : kNullTerm};
    auto [it, ins] = atom_to_var_.emplace(key, 0);
    if (ins) it->second = sat_.new_var();
    return l.positive ? it->second : -it->second;
}


int32_t FoGlobalSubsumption::map_to_sel_lit(int32_t sat_lit) {
    int32_t v = sat_lit > 0 ? sat_lit : -sat_lit;
    if (static_cast<size_t>(v) >= sat_var_to_sel_var_.size()) {
        sat_var_to_sel_var_.resize(static_cast<size_t>(v) + 1, 0);
    }
    if (sat_var_to_sel_var_[v] == 0) {
        sat_var_to_sel_var_[v] = sel_sat_.new_var();
    }
    int32_t sv = sat_var_to_sel_var_[v];
    return sat_lit > 0 ? sv : -sv;
}


void FoGlobalSubsumption::sync_selector_sat() {
    while (sel_synced_ < stored_clauses_.size()) {
        const size_t idx = sel_synced_++;
        const StoredClause& sc = stored_clauses_[idx];
        if (has_proof_ids_) {
            if (sc.origins.empty() && sc.proof_id == kNoProofStep) {
                for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                sel_sat_.add(0);
            } else {
                int32_t sel = sel_sat_.new_var();
                clause_sels_.emplace_back(sel, idx);
                for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                sel_sat_.add(-sel);
                sel_sat_.add(0);
            }
        } else {
            if (sc.origins.empty()) {
                for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                sel_sat_.add(0);
            } else {
                auto [it, ins] = orig_to_sel_.emplace(sc.origins, 0);
                if (ins) {
                    it->second = sel_sat_.new_var();
                    sel_list_.emplace_back(it->second, &it->first);
                }
                for (int32_t l : sc.lits) sel_sat_.add(map_to_sel_lit(l));
                sel_sat_.add(-it->second);
                sel_sat_.add(0);
            }
        }
    }
}


std::vector<uint32_t> FoGlobalSubsumption::extract_entailment_origins(const std::vector<int32_t>& extra_sat_assumps,
                                                 std::vector<uint32_t>* out_pids) {
    if (out_pids) out_pids->clear();
    if (all_origins_.empty() && !has_proof_ids_) return {};
    sync_selector_sat();
    if (has_proof_ids_) {
        for (const auto& [sel, _] : clause_sels_) sel_sat_.assume(sel);
        for (int32_t l : extra_sat_assumps) sel_sat_.assume(map_to_sel_lit(l));
        sel_sat_.set_conflict_limit(extra_sat_assumps.empty() ? 50000 : 2000);
        int res = sel_sat_.solve();
        std::vector<uint32_t> used;
        auto collect = [&](const StoredClause& sc) {
            used.insert(used.end(), sc.origins.begin(), sc.origins.end());
            if (out_pids && sc.proof_id != kNoProofStep) out_pids->push_back(sc.proof_id);
        };
        if (res == 20) {
            for (const auto& [sel, idx] : clause_sels_) {
                if (sel_sat_.failed(sel)) collect(stored_clauses_[idx]);
            }
        } else {
            for (const auto& [_, idx] : clause_sels_) collect(stored_clauses_[idx]);
        }
        std::sort(used.begin(), used.end());
        used.erase(std::unique(used.begin(), used.end()), used.end());
        if (out_pids) {
            std::sort(out_pids->begin(), out_pids->end());
            out_pids->erase(std::unique(out_pids->begin(), out_pids->end()), out_pids->end());
        }
        return used;
    }
    for (const auto& [sel, _] : sel_list_) sel_sat_.assume(sel);
    for (int32_t l : extra_sat_assumps) sel_sat_.assume(map_to_sel_lit(l));
    sel_sat_.set_conflict_limit(extra_sat_assumps.empty() ? 50000 : 2000);
    int res = sel_sat_.solve();
    if (res != 20) {
        return all_origins_;
    }
    std::vector<uint32_t> used;
    for (const auto& [sel, orig_ptr] : sel_list_) {
        if (sel_sat_.failed(sel)) {
            used.insert(used.end(), orig_ptr->begin(), orig_ptr->end());
        }
    }
    std::sort(used.begin(), used.end());
    used.erase(std::unique(used.begin(), used.end()), used.end());
    return used;
}


} // namespace helix::fo::detail
