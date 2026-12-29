#include "theory/bv/bv_array_solver.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/bv/aig.hpp"

#include <algorithm>
#include <deque>

namespace helix::bv {

void BvArraySolver::clear() {
    select_apps_.clear();
    select_seen_.clear();
    store_apps_.clear();
    store_map_.clear();
    const_apps_.clear();
    const_map_.clear();
    lambda_apps_.clear();
    lambda_map_.clear();
    lambda_inst_done_.clear();
    ite_apps_.clear();
    ite_map_.clear();
    last_model_reads_.clear();
    ext_witness_done_.clear();
    checked_gen_.clear();
    check_gen_ = 1;
    saw_unverified_lambda_eq_ = false;
}

void BvArraySolver::register_select(Term* sel_t, Term* arr_t, Term* idx_t) {
    if (select_seen_.insert(sel_t).second) {
        select_apps_.push_back({sel_t, arr_t, idx_t});
    }
}

void BvArraySolver::register_store(Term* store_t, Term* base_t, Term* idx_t, Term* val_t) {
    if (store_map_.try_emplace(store_t, store_apps_.size()).second) {
        store_apps_.push_back({store_t, base_t, idx_t, val_t});
    }
}

void BvArraySolver::register_const(Term* const_t, Term* val_t) {
    if (const_map_.try_emplace(const_t, const_apps_.size()).second) {
        const_apps_.push_back({const_t, val_t});
    }
}

void BvArraySolver::register_lambda(Term* lam_t, TermVariable* var, Term* body) {
    if (lambda_map_.try_emplace(lam_t, lambda_apps_.size()).second) {
        lambda_apps_.push_back({lam_t, var, body});
    }
}

void BvArraySolver::register_ite(Term* ite_t, AigLit cond_lit, Term* then_t, Term* else_t) {
    if (ite_map_.try_emplace(ite_t, ite_apps_.size()).second) {
        ite_apps_.push_back({ite_t, cond_lit, then_t, else_t});
    }
}

void BvArraySolver::check(BvRefinementCtx& ctx) {
    last_model_reads_.clear();
    saw_unverified_lambda_eq_ = false;
    if (select_apps_.empty() && store_apps_.empty() && const_apps_.empty() &&
        lambda_apps_.empty() && ite_apps_.empty() && ctx.opaque_eq_list().empty()) {
        return;
    }

    const auto& store_map = store_map_;
    const auto& const_map = const_map_;
    const auto& lambda_map = lambda_map_;
    const auto& ite_map = ite_map_;

    // Build active parent adjacency restricted to array equalities and their store/ite subterms.
    enum class ParentKind : uint8_t { STORE, ITE, EQ };
    struct ParentEdge {
        ParentKind kind;
        Term* node;       // parent store/ite node, or peer term for EQ
        AigLit eq_lit;    // equality literal for EQ (or cond for ITE)
    };
    std::unordered_map<Term*, std::vector<ParentEdge>, TermPtrHash, TermPtrEq> parents;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> active_nodes;
    std::vector<size_t> arr_eq_indices;
    const auto& oeq_list = ctx.opaque_eq_list();
    const size_t n_oeq = oeq_list.size();
    arr_eq_indices.reserve(n_oeq);

    auto mark_subterms = [&](Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* cur = st.back();
            st.pop_back();
            if (!active_nodes.insert(cur).second) continue;
            if (auto sit = store_map.find(cur); sit != store_map.end()) {
                const StoreEntry& se = store_apps_[sit->second];
                parents[se.base_term].push_back({ParentKind::STORE, se.store_term, AIG_NULL});
                st.push_back(se.base_term);
            } else if (auto iit = ite_map.find(cur); iit != ite_map.end()) {
                const IteEntry& ie = ite_apps_[iit->second];
                parents[ie.then_term].push_back({ParentKind::ITE, ie.ite_term, ie.cond_lit});
                parents[ie.else_term].push_back({ParentKind::ITE, ie.ite_term, ie.cond_lit});
                st.push_back(ie.then_term);
                st.push_back(ie.else_term);
            }
        }
    };

    for (size_t oi = 0; oi < n_oeq; ++oi) {
        const TermPairKey pk = oeq_list[oi];
        if (!pk.a->sort()->is_array_sort()) continue;
        arr_eq_indices.push_back(oi);
        AigLit el = ctx.opaque_eq_lit(pk);
        if (el == AIG_TRUE || ctx.sat_value(el)) {
            parents[pk.a].push_back({ParentKind::EQ, pk.b, el});
            parents[pk.b].push_back({ParentKind::EQ, pk.a, el});
        }
        mark_subterms(pk.a);
        mark_subterms(pk.b);
    }

    // Also cache per-node active index/cond values for this round.
    struct Access {
        Term* array;      // starting array node (select's arr_term or store's store_term)
        Term* idx_term;
        Term* elem_term;
        BvValKey idx_key;
        BvValKey elem_key;
        int32_t start_seg = -1;
        uint32_t start_pos = 0;
    };
    struct ArrIdxKey {
        Term* arr;
        BvValKey idx;
        bool operator==(const ArrIdxKey& o) const noexcept {
            return arr == o.arr && idx == o.idx;
        }
    };
    struct ArrIdxKeyHash {
        size_t operator()(const ArrIdxKey& k) const noexcept {
            uint64_t h = static_cast<uint64_t>(k.arr->id()) * 0x9e3779b97f4a7c15ULL;
            return static_cast<size_t>(h ^ (k.idx.hash() + (h << 6) + (h >> 2)));
        }
    };
    ++check_gen_;
    if (check_gen_ == 0) {
        checked_gen_.clear();
        check_gen_ = 1;
    }
    const uint32_t cur_cgen = check_gen_;
    std::deque<Access> accesses;
    std::unordered_map<ArrIdxKey, size_t, ArrIdxKeyHash> array_model;
    array_model.reserve(select_apps_.size() * 2 + 16);
    // Secondary per-array read list ONLY for arrays appearing in array equalities (for extensionality check).
    std::unordered_map<Term*, std::vector<size_t>, TermPtrHash, TermPtrEq> eq_arr_reads;

    // Identify maximal non-branching linear store segments outside `active_nodes` (O(|stores|)).
    // Segments of length >= 8 are lazily indexed by model index value only after >= 4 hits,
    // collapsing O(|selects| * |stores|) chain walks to O(|selects| + |stores|) while keeping
    // 1-2 select benchmarks over huge store chains O(1).
    struct LinearSeg {
        std::vector<size_t> store_idxs; // bottom (pos=0) to top (pos=L-1)
        Term* base_below = nullptr;     // store_apps_[store_idxs[0]].base_term
        uint32_t hits = 0;
        bool indexed = false;
        std::unordered_map<BvValKey, std::vector<uint32_t>, BvValKeyHash> writes_by_idx;
    };
    std::vector<LinearSeg> linear_segs;
    std::vector<std::pair<int32_t, uint32_t>> store_seg_pos(store_apps_.size(), {-1, 0});
    if (store_apps_.size() >= 8) {
        std::vector<uint32_t> child_store_cnt(store_apps_.size(), 0);
        std::vector<int32_t> base_store_idx(store_apps_.size(), -1);
        for (size_t i = 0; i < store_apps_.size(); ++i) {
            if (auto bit = store_map.find(store_apps_[i].base_term); bit != store_map.end()) {
                base_store_idx[i] = static_cast<int32_t>(bit->second);
                ++child_store_cnt[bit->second];
            }
        }
        auto is_seg_eligible = [&](size_t si) -> bool {
            return !active_nodes.count(store_apps_[si].store_term);
        };
        std::vector<uint8_t> visited_st(store_apps_.size(), 0);
        for (size_t i = 0; i < store_apps_.size(); ++i) {
            if (visited_st[i] || !is_seg_eligible(i)) continue;
            // Start only at segment tops (not continued upward by a unique eligible child store).
            if (child_store_cnt[i] == 1) {
                // Check if its single child is also eligible; if so, defer until we see that child.
                continue;
            }
            std::vector<size_t> rev_chain;
            size_t cur_si = i;
            while (true) {
                visited_st[cur_si] = 1;
                rev_chain.push_back(cur_si);
                int32_t bsi = base_store_idx[cur_si];
                if (bsi < 0) break;
                size_t ub = static_cast<size_t>(bsi);
                if (visited_st[ub] || !is_seg_eligible(ub) || child_store_cnt[ub] != 1) break;
                cur_si = ub;
            }
            if (rev_chain.size() >= 8) {
                int32_t seg_id = static_cast<int32_t>(linear_segs.size());
                LinearSeg seg;
                seg.store_idxs.assign(rev_chain.rbegin(), rev_chain.rend());
                seg.base_below = store_apps_[seg.store_idxs[0]].base_term;
                for (uint32_t p = 0; p < seg.store_idxs.size(); ++p) {
                    store_seg_pos[seg.store_idxs[p]] = {seg_id, p};
                }
                linear_segs.push_back(std::move(seg));
            }
        }
        // Handle any eligible chains whose top happened to have child_store_cnt == 1
        // where its unique child was ineligible (in active_nodes).
        for (size_t i = 0; i < store_apps_.size(); ++i) {
            if (visited_st[i] || !is_seg_eligible(i)) continue;
            // Walk up to the highest eligible ancestor in this linear chain.
            size_t top_si = i;
            // Find any unvisited eligible node whose child isn't eligible via a simple check:
            // since child_store_cnt == 1, only nodes immediately below an active_node remain.
            std::vector<size_t> rev_chain;
            size_t cur_si = top_si;
            while (true) {
                visited_st[cur_si] = 1;
                rev_chain.push_back(cur_si);
                int32_t bsi = base_store_idx[cur_si];
                if (bsi < 0) break;
                size_t ub = static_cast<size_t>(bsi);
                if (visited_st[ub] || !is_seg_eligible(ub) || child_store_cnt[ub] != 1) break;
                cur_si = ub;
            }
            if (rev_chain.size() >= 8) {
                int32_t seg_id = static_cast<int32_t>(linear_segs.size());
                LinearSeg seg;
                seg.store_idxs.assign(rev_chain.rbegin(), rev_chain.rend());
                seg.base_below = store_apps_[seg.store_idxs[0]].base_term;
                for (uint32_t p = 0; p < seg.store_idxs.size(); ++p) {
                    store_seg_pos[seg.store_idxs[p]] = {seg_id, p};
                }
                linear_segs.push_back(std::move(seg));
            }
        }
    }

    bool emitted_any = false;
    auto emit_and_mark = [&](const std::vector<AigLit>& cl) {
        if (!emitted_any) {
            emitted_any = true;
            last_model_reads_.clear();
        }
        ctx.emit(cl);
    };

    // Collect minimal negated path conditions along the active model graph via BFS only on conflict.
    enum class ReasonKind : uint8_t { NONE, STORE_NEQ_IDX, LIT };
    struct PathStep {
        Term* prev = nullptr;
        ReasonKind kind = ReasonKind::NONE;
        Term* store_idx = nullptr;
        AigLit neg_lit = AIG_NULL;
    };
    auto collect_path_conditions = [&](const Access& acc, Term* target,
                                       std::vector<AigLit>& out,
                                       std::unordered_set<AigLit>& seen_lits) {
        if (acc.array == target) return;
        std::unordered_map<Term*, PathStep, TermPtrHash, TermPtrEq> prev_map;
        std::deque<Term*> q;
        prev_map.emplace(acc.array, PathStep{});
        q.push_back(acc.array);
        bool found = false;
        while (!q.empty()) {
            ctx.check_timeout();
            Term* cur = q.front();
            q.pop_front();
            if (cur == target) {
                found = true;
                break;
            }
            // Downward edges
            if (auto sit = store_map.find(cur); sit != store_map.end()) {
                const StoreEntry& st = store_apps_[sit->second];
                if (ctx.val_key(st.idx_term) != acc.idx_key) {
                    if (prev_map.try_emplace(st.base_term, PathStep{cur, ReasonKind::STORE_NEQ_IDX, st.idx_term, AIG_NULL}).second) {
                        q.push_back(st.base_term);
                    }
                }
            } else if (auto iit = ite_map.find(cur); iit != ite_map.end()) {
                const IteEntry& ie = ite_apps_[iit->second];
                bool cv = ctx.sat_value(ie.cond_lit);
                Term* branch = cv ? ie.then_term : ie.else_term;
                AigLit neg_c = cv ? aig_not(ie.cond_lit) : ie.cond_lit;
                if (prev_map.try_emplace(branch, PathStep{cur, ReasonKind::LIT, nullptr, neg_c}).second) {
                    q.push_back(branch);
                }
            }
            // Upward edges
            if (auto pit = parents.find(cur); pit != parents.end()) {
                for (const ParentEdge& pe : pit->second) {
                    if (pe.kind == ParentKind::STORE) {
                        const StoreEntry& st = store_apps_[store_map.at(pe.node)];
                        if (ctx.val_key(st.idx_term) != acc.idx_key) {
                            if (prev_map.try_emplace(st.store_term, PathStep{cur, ReasonKind::STORE_NEQ_IDX, st.idx_term, AIG_NULL}).second) {
                                q.push_back(st.store_term);
                            }
                        }
                    } else if (pe.kind == ParentKind::ITE) {
                        const IteEntry& ie = ite_apps_[ite_map.at(pe.node)];
                        bool cv = ctx.sat_value(ie.cond_lit);
                        if ((cv && cur == ie.then_term) || (!cv && cur == ie.else_term)) {
                            AigLit neg_c = cv ? aig_not(ie.cond_lit) : ie.cond_lit;
                            if (prev_map.try_emplace(ie.ite_term, PathStep{cur, ReasonKind::LIT, nullptr, neg_c}).second) {
                                q.push_back(ie.ite_term);
                            }
                        }
                    } else { // ParentKind::EQ (already filtered to active true equalities)
                        AigLit neg_eq = (pe.eq_lit == AIG_TRUE) ? AIG_NULL : aig_not(pe.eq_lit);
                        if (prev_map.try_emplace(pe.node, PathStep{cur, ReasonKind::LIT, nullptr, neg_eq}).second) {
                            q.push_back(pe.node);
                        }
                    }
                }
            }
        }
        if (!found) return;
        for (Term* cur = target; cur != acc.array;) {
            const PathStep& ps = prev_map.at(cur);
            if (ps.kind == ReasonKind::STORE_NEQ_IDX) {
                if (ps.store_idx != acc.idx_term) {
                    AigLit eq_idx = ctx.mk_term_eq_encoded(ps.store_idx, acc.idx_term);
                    if (seen_lits.insert(eq_idx).second) out.push_back(eq_idx);
                }
            } else if (ps.kind == ReasonKind::LIT && ps.neg_lit != AIG_NULL) {
                if (seen_lits.insert(ps.neg_lit).second) out.push_back(ps.neg_lit);
            }
            cur = ps.prev;
        }
    };

    auto add_congruence_lemma = [&](Term* arr, const Access& a1, const Access& a2) {
        // When two accesses jumped down the same linear store segment to `base_below`,
        // tighten the meeting point to their lowest common store node in that segment.
        Term* meet = arr;
        if (a1.start_seg >= 0 && a1.start_seg == a2.start_seg &&
            linear_segs[static_cast<size_t>(a1.start_seg)].base_below == arr) {
            uint32_t lca_pos = std::min(a1.start_pos, a2.start_pos);
            size_t lca_si = linear_segs[static_cast<size_t>(a1.start_seg)].store_idxs[lca_pos];
            meet = store_apps_[lca_si].store_term;
        }
        std::vector<AigLit> cl;
        std::unordered_set<AigLit> seen;
        collect_path_conditions(a1, meet, cl, seen);
        collect_path_conditions(a2, meet, cl, seen);
        ctx.add_neq_reason(a1.idx_term, a2.idx_term, cl);
        cl.push_back(ctx.mk_term_eq_encoded(a1.elem_term, a2.elem_term));
        emit_and_mark(cl);
    };

    auto add_access_store_lemma = [&](const Access& acc, const StoreEntry& st) {
        std::vector<AigLit> cl;
        std::unordered_set<AigLit> seen;
        collect_path_conditions(acc, st.store_term, cl, seen);
        ctx.add_neq_reason(acc.idx_term, st.idx_term, cl);
        cl.push_back(ctx.mk_term_eq_encoded(acc.elem_term, st.val_term));
        emit_and_mark(cl);
    };

    auto add_access_const_lemma = [&](const Access& acc, const ConstEntry& ce) {
        std::vector<AigLit> cl;
        std::unordered_set<AigLit> seen;
        collect_path_conditions(acc, ce.const_term, cl, seen);
        cl.push_back(ctx.mk_term_eq_encoded(acc.elem_term, ce.val_term));
        emit_and_mark(cl);
    };

    auto run_access_check = [&](Term* arr_term, Term* idx_term, Term* elem_term) {
        size_t acc_id = accesses.size();
        int32_t s_seg = -1;
        uint32_t s_pos = 0;
        if (auto sit0 = store_map.find(arr_term); sit0 != store_map.end()) {
            s_seg = store_seg_pos[sit0->second].first;
            s_pos = store_seg_pos[sit0->second].second;
        }
        accesses.push_back({arr_term, idx_term, elem_term, ctx.val_key(idx_term), ctx.val_key(elem_term), s_seg, s_pos});
        const Access& acc = accesses[acc_id];

        std::vector<Term*> visit{arr_term};
        while (!visit.empty()) {
            ctx.check_timeout();
            Term* cur = visit.back();
            visit.pop_back();

            // Fast O(1) jump across indexed linear store segments (zero intermediate hash-table churn).
            if (auto sit = store_map.find(cur); sit != store_map.end()) {
                int32_t seg_id = store_seg_pos[sit->second].first;
                if (seg_id >= 0) {
                    LinearSeg& seg = linear_segs[static_cast<size_t>(seg_id)];
                    uint32_t pos = store_seg_pos[sit->second].second;
                    if (!seg.indexed && ++seg.hits == 4) {
                        seg.indexed = true;
                        seg.writes_by_idx.reserve(seg.store_idxs.size() * 2 + 1);
                        for (uint32_t p = 0; p < seg.store_idxs.size(); ++p) {
                            const StoreEntry& sse = store_apps_[seg.store_idxs[p]];
                            seg.writes_by_idx[ctx.val_key(sse.idx_term)].push_back(p);
                        }
                    }
                    if (seg.indexed) {
                        auto wit = seg.writes_by_idx.find(acc.idx_key);
                        if (wit != seg.writes_by_idx.end()) {
                            const auto& positions = wit->second;
                            auto ub = std::upper_bound(positions.begin(), positions.end(), pos);
                            if (ub != positions.begin()) {
                                uint32_t wpos = *std::prev(ub);
                                const StoreEntry& st = store_apps_[seg.store_idxs[wpos]];
                                if (ctx.val_key(st.val_term) != acc.elem_key) {
                                    add_access_store_lemma(acc, st);
                                    break;
                                }
                                // Overwritten at wpos with matching value: done with this branch.
                                continue;
                            }
                        }
                        // No store in [0..pos] writes acc.idx_key -> jump directly to base_below!
                        visit.push_back(seg.base_below);
                        continue;
                    }
                }
            }

            auto [it, inserted] = array_model.try_emplace(ArrIdxKey{cur, acc.idx_key}, acc_id);
            if (!inserted) {
                if (it->second == acc_id) continue;
                const Access& other = accesses[it->second];
                if (acc.elem_key != other.elem_key) {
                    add_congruence_lemma(cur, acc, other);
                    break;
                }
                continue;
            }
            if (active_nodes.count(cur)) {
                eq_arr_reads[cur].push_back(acc_id);
            }
            if (!emitted_any) {
                last_model_reads_.push_back({cur, acc.idx_term, acc.elem_term});
            }

            if (auto sit = store_map.find(cur); sit != store_map.end()) {
                const StoreEntry& st = store_apps_[sit->second];
                if (ctx.val_key(st.idx_term) == acc.idx_key) {
                    if (ctx.val_key(st.val_term) != acc.elem_key) {
                        add_access_store_lemma(acc, st);
                        break;
                    }
                    // Overwritten at this index: do not step down into st.base_term.
                } else {
                    visit.push_back(st.base_term);
                }
            } else if (auto cit = const_map.find(cur); cit != const_map.end()) {
                const ConstEntry& ce = const_apps_[cit->second];
                if (ctx.val_key(ce.val_term) != acc.elem_key) {
                    add_access_const_lemma(acc, ce);
                    break;
                }
            } else if (auto lit = lambda_map.find(cur); lit != lambda_map.end()) {
                const LambdaEntry& le = lambda_apps_[lit->second];
                if (ctx.instantiate_lambda) {
                    Term* inst_val = ctx.instantiate_lambda(le.body, le.var, acc.idx_term);
                    if (inst_val && inst_val != acc.elem_term) {
                        bool first_inst = lambda_inst_done_.insert(
                            TermTripleKey{acc.elem_term, le.lam_term, acc.idx_term}).second;
                        if (first_inst || ctx.val_key(inst_val) != acc.elem_key) {
                            std::vector<AigLit> cl;
                            std::unordered_set<AigLit> seen;
                            collect_path_conditions(acc, le.lam_term, cl, seen);
                            cl.push_back(ctx.mk_term_eq_encoded(acc.elem_term, inst_val));
                            emit_and_mark(cl);
                            break;
                        }
                    }
                }
            } else if (auto iit = ite_map.find(cur); iit != ite_map.end()) {
                const IteEntry& ie = ite_apps_[iit->second];
                visit.push_back(ctx.sat_value(ie.cond_lit) ? ie.then_term : ie.else_term);
            }

            if (auto pit = parents.find(cur); pit != parents.end()) {
                for (const ParentEdge& pe : pit->second) {
                    if (pe.kind == ParentKind::STORE) {
                        const StoreEntry& st = store_apps_[store_map.at(pe.node)];
                        if (ctx.val_key(st.idx_term) != acc.idx_key) {
                            visit.push_back(st.store_term);
                        }
                    } else if (pe.kind == ParentKind::ITE) {
                        const IteEntry& ie = ite_apps_[ite_map.at(pe.node)];
                        bool cv = ctx.sat_value(ie.cond_lit);
                        if ((cv && cur == ie.then_term) || (!cv && cur == ie.else_term)) {
                            visit.push_back(ie.ite_term);
                        }
                    } else { // ParentKind::EQ
                        visit.push_back(pe.node);
                    }
                }
            }
        }
    };

    auto check_access_obj = [&](Term* key_term, Term* arr_term, Term* idx_term, Term* elem_term) {
        auto [cit_g, cins_g] = checked_gen_.try_emplace(key_term, cur_cgen);
        if (!cins_g) {
            if (cit_g->second == cur_cgen) return;
            cit_g->second = cur_cgen;
        }
        run_access_check(arr_term, idx_term, elem_term);
    };

    // 1. Check all registered selects (no eager select-over-store generation).
    const size_t n_sel_initial = select_apps_.size();
    for (size_t si = 0; si < n_sel_initial; ++si) {
        const SelectEntry se = select_apps_[si];
        check_access_obj(se.sel_term, se.arr_term, se.idx_term, se.sel_term);
    }

    // 2. Check active array equalities (true -> check store nodes directly; false -> extensionality witness)
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> eq_visited;
    std::vector<Term*> eq_const_arrays;
    for (size_t oi : arr_eq_indices) {
        ctx.check_timeout();
        const TermPairKey pk = ctx.opaque_eq_list()[oi];
        AigLit el = ctx.opaque_eq_lit(pk);
        if (el == AIG_TRUE || ctx.sat_value(el)) {
            std::vector<Term*> st{pk.a, pk.b};
            while (!st.empty()) {
                Term* cur = st.back();
                st.pop_back();
                if (!eq_visited.insert(cur).second) continue;
                if (auto sit = store_map.find(cur); sit != store_map.end()) {
                    const StoreEntry& se = store_apps_[sit->second];
                    check_access_obj(se.store_term, se.store_term, se.idx_term, se.val_term);
                    st.push_back(se.base_term);
                } else if (auto iit = ite_map.find(cur); iit != ite_map.end()) {
                    const IteEntry& ie = ite_apps_[iit->second];
                    st.push_back(ctx.sat_value(ie.cond_lit) ? ie.then_term : ie.else_term);
                } else if (const_map.count(cur)) {
                    eq_const_arrays.push_back(cur);
                }
            }
        } else {
            if (ext_witness_done_.count(pk)) continue;
            // Check whether existing read values already witness a != b.
            bool witnessed = false;
            auto ia = eq_arr_reads.find(pk.a);
            auto ib = eq_arr_reads.find(pk.b);
            if (ia != eq_arr_reads.end() && ib != eq_arr_reads.end()) {
                const auto& small = (ia->second.size() <= ib->second.size()) ? ia->second : ib->second;
                Term* other_arr = (ia->second.size() <= ib->second.size()) ? pk.b : pk.a;
                for (size_t aid1 : small) {
                    if (auto jt = array_model.find(ArrIdxKey{other_arr, accesses[aid1].idx_key}); jt != array_model.end()) {
                        if (accesses[aid1].elem_key != accesses[jt->second].elem_key) {
                            witnessed = true;
                            break;
                        }
                    }
                }
            }
            if (witnessed) continue;
            ext_witness_done_.insert(pk);
            Sort* idx_s = pk.a->sort()->real_sort()->args()[0];
            Term* d = ctx.fresh_witness(idx_s, "@bvdiff_");
            Term* sa = ctx.get_or_create_select_term(pk.a, d);
            Term* sb = ctx.get_or_create_select_term(pk.b, d);
            emit_and_mark({el, ctx.mk_term_neq_encoded(sa, sb)});
            if (sa != sb) {
                check_access_obj(sa, pk.a, d, sa);
                check_access_obj(sb, pk.b, d, sb);
            }
        }
    }

    // 3. Const-array vs const-array and store-chain-over-const Pigeonhole consistency
    //    (covers equalities between constant arrays / finite store chains with no user selects,
    //    including chains connected through active array-sort ITE branches).
    if (!const_apps_.empty()) {
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> arr_uf;
        auto arr_find = [&](Term* t) -> Term* {
            auto [it, ins] = arr_uf.emplace(t, t);
            if (ins) return t;
            Term* r = it->second;
            while (true) {
                auto jt = arr_uf.find(r);
                if (jt == arr_uf.end() || jt->second == r) break;
                r = jt->second;
            }
            for (Term* cur = t; cur != r;) {
                Term* nxt = arr_uf[cur];
                arr_uf[cur] = r;
                cur = nxt;
            }
            return r;
        };
        auto arr_union = [&](Term* a, Term* b) {
            Term* ra = arr_find(a);
            Term* rb = arr_find(b);
            if (ra != rb) arr_uf[ra] = rb;
        };
        for (size_t oi : arr_eq_indices) {
            const TermPairKey pk = ctx.opaque_eq_list()[oi];
            AigLit el = ctx.opaque_eq_lit(pk);
            if (el == AIG_TRUE || ctx.sat_value(el)) {
                arr_union(pk.a, pk.b);
            }
        }
        // Build active EQ+ITE adjacency on demand for paths traversing array ITEs.
        for (const auto& ie : ite_apps_) {
            Term* branch = ctx.sat_value(ie.cond_lit) ? ie.then_term : ie.else_term;
            arr_union(ie.ite_term, branch);
        }
        auto explain_eq_ite = [&](Term* src, Term* dst, std::vector<AigLit>& out) {
            if (ctx.opaque_equal(src, dst)) {
                ctx.explain_opaque_eq(src, dst, out);
                return;
            }
            struct Step { Term* prev; AigLit neg_lit; };
            std::unordered_map<Term*, std::vector<std::pair<Term*, AigLit>>, TermPtrHash, TermPtrEq> adj;
            for (size_t oi : arr_eq_indices) {
                const TermPairKey pk = ctx.opaque_eq_list()[oi];
                AigLit el = ctx.opaque_eq_lit(pk);
                if (el == AIG_TRUE || ctx.sat_value(el)) {
                    AigLit neg_el = (el == AIG_TRUE) ? AIG_NULL : aig_not(el);
                    adj[pk.a].emplace_back(pk.b, neg_el);
                    adj[pk.b].emplace_back(pk.a, neg_el);
                }
            }
            for (const auto& ie : ite_apps_) {
                bool cv = ctx.sat_value(ie.cond_lit);
                Term* branch = cv ? ie.then_term : ie.else_term;
                AigLit neg_c = cv ? aig_not(ie.cond_lit) : ie.cond_lit;
                adj[ie.ite_term].emplace_back(branch, neg_c);
                adj[branch].emplace_back(ie.ite_term, neg_c);
            }
            std::unordered_map<Term*, Step, TermPtrHash, TermPtrEq> prev_map;
            std::deque<Term*> q;
            prev_map.emplace(src, Step{nullptr, AIG_NULL});
            q.push_back(src);
            bool found = false;
            while (!q.empty()) {
                Term* cur = q.front();
                q.pop_front();
                if (cur == dst) { found = true; break; }
                auto ait = adj.find(cur);
                if (ait == adj.end()) continue;
                for (const auto& [nxt, nl] : ait->second) {
                    if (prev_map.try_emplace(nxt, Step{cur, nl}).second) {
                        q.push_back(nxt);
                    }
                }
            }
            if (!found) return;
            std::unordered_set<AigLit> seen;
            for (Term* cur = dst; cur != src;) {
                const Step& sp = prev_map.at(cur);
                if (sp.neg_lit != AIG_NULL && seen.insert(sp.neg_lit).second) {
                    out.push_back(sp.neg_lit);
                }
                cur = sp.prev;
            }
        };

        std::unordered_map<Term*, std::vector<size_t>, TermPtrHash, TermPtrEq> const_by_rep;
        for (size_t ci = 0; ci < const_apps_.size(); ++ci) {
            const_by_rep[arr_find(const_apps_[ci].const_term)].push_back(ci);
        }
        std::unordered_map<Term*, std::vector<size_t>, TermPtrHash, TermPtrEq> store_by_rep;
        for (size_t ti = 0; ti < store_apps_.size(); ++ti) {
            store_by_rep[arr_find(store_apps_[ti].store_term)].push_back(ti);
        }
        auto trace_const_chain = [&](Term* start, std::vector<Term*>& out_idxs) -> const ConstEntry* {
            Term* cur = start;
            for (int hops = 0; hops < 256; ++hops) {
                if (auto cit = const_map.find(cur); cit != const_map.end()) {
                    return &const_apps_[cit->second];
                }
                auto smit = store_map.find(cur);
                if (smit == store_map.end()) return nullptr;
                out_idxs.push_back(store_apps_[smit->second].idx_term);
                cur = store_apps_[smit->second].base_term;
            }
            return nullptr;
        };
        auto probe_full_domain_const_pair = [&](Term* c1, Term* d1, Term* c2, Term* d2,
                                                const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& uniq) {
            std::vector<Term*> sorted_uniq(uniq.begin(), uniq.end());
            std::sort(sorted_uniq.begin(), sorted_uniq.end(),
                      [](Term* a, Term* b) { return a->id() < b->id(); });
            std::unordered_set<BvValKey, BvValKeyHash> seen_vals;
            seen_vals.reserve(sorted_uniq.size() * 2 + 1);
            for (Term* ix : sorted_uniq) {
                if (!seen_vals.insert(ctx.val_key(ix)).second) continue;
                run_access_check(c1, ix, d1);
                run_access_check(c2, ix, d2);
            }
        };
        auto emit_const_pair = [&](Term* t1, Term* c1, Term* d1, Term* t2, Term* c2, Term* d2,
                                   const std::vector<AigLit>& base_lits,
                                   const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& uniq) {
            if (!t1->sort()->equals_sort(t2->sort())) return;
            if (ctx.term_equal_now(d1, d2)) return;
            Sort* idx_s = t1->sort()->real_sort()->args()[0]->real_sort();
            uint64_t finite_dom = 0; // 0 => infinite or > 2^20
            bool has_free_idx = idx_s->is_int_sort() || idx_s->is_real_sort() ||
                                idx_s->is_string_sort() || idx_s->is_reglan_sort();
            if (idx_s->is_bool_sort()) {
                finite_dom = 2;
                has_free_idx = uniq.size() < 2;
            } else if (idx_s->is_rm_sort()) {
                finite_dom = 5;
                has_free_idx = uniq.size() < 5;
            } else if (idx_s->is_bitvec_sort()) {
                uint32_t w = idx_s->bitvec_width();
                has_free_idx = (w >= 63) || (uniq.size() < (1ULL << w));
                if (!has_free_idx && w <= 20) finite_dom = 1ULL << w;
            } else if (idx_s->is_fp_sort()) {
                uint32_t eb = idx_s->fp_exp_width();
                uint32_t sb = idx_s->fp_sig_width();
                uint32_t tot = eb + sb;
                if (tot < 63) {
                    uint64_t card = (1ULL << tot) - (1ULL << sb) + 3ULL;
                    has_free_idx = uniq.size() < card;
                    if (!has_free_idx && tot <= 16) finite_dom = card;
                }
            } else if (!idx_s->is_internal() && !idx_s->is_datatype_sort()) {
                // Uninterpreted sort U may be finite, so we cannot assume an unseen element
                // outside `uniq`. For every existing U-term `jt` present in the problem,
                // enforce: base_lits => (d1 == d2 OR OR_{ix in uniq} jt == ix).
                std::unordered_set<uint32_t> seen_reps;
                size_t emitted = 0;
                for (Term* jt : ctx.opaque_terms()) {
                    if (emitted >= 128) break;
                    if (!jt || !jt->sort() || !jt->sort()->real_sort()->equals_sort(idx_s)) continue;
                    if (!seen_reps.insert(ctx.opaque_rep(jt)).second) continue;
                    bool in_uniq = false;
                    for (Term* ix : uniq) {
                        if (ctx.term_equal_now(jt, ix)) {
                            in_uniq = true;
                            break;
                        }
                    }
                    if (in_uniq) continue;
                    std::vector<AigLit> cl = base_lits;
                    cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                    for (Term* ix : uniq) {
                        cl.push_back(ctx.mk_term_eq_encoded(jt, ix));
                    }
                    emit_and_mark(cl);
                    ++emitted;
                }
                return;
            }
            if (has_free_idx) {
                std::vector<AigLit> cl = base_lits;
                cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                emit_and_mark(cl);
            } else if (finite_dom > 0 && idx_s->is_bitvec_sort() && ctx.mk_bv_const) {
                // Coverage + DISTINCT_N missing-witness clause: instead of eagerly expanding
                // 2^w select terms, find an uncovered domain value `miss` in the current model
                // and emit O(|uniq|) clause: explain(path) => (d1 == d2 OR OR (idx == miss)).
                // When all 2^w values are already covered by store indices, propagate const reads
                // at every covered domain value so shared intermediate arrays stay consistent.
                uint32_t w = idx_s->bitvec_width();
                uint64_t dom = finite_dom;
                const bool is_bijection = (uniq.size() == dom && dom <= 128);
                std::unordered_set<uint64_t> covered;
                covered.reserve(uniq.size() * 2 + 1);
                std::unordered_map<uint64_t, std::vector<Term*>> by_val;
                if (is_bijection) by_val.reserve(uniq.size() * 2 + 1);
                for (Term* ix : uniq) {
                    const BvValKey& vk = ctx.val_key(ix);
                    if (vk.tag == BvValKey::Tag::BV && vk.bv.width() <= 64) {
                        uint64_t v = vk.bv.to_bigint().to_u64();
                        covered.insert(v);
                        if (is_bijection) by_val[v].push_back(ix);
                    }
                }
                if (covered.size() < dom) {
                    if (is_bijection) {
                        // Exact bijection (|uniq| == 2^w): whenever base_lits hold and d1 != d2,
                        // every domain value must be hit, so the indices must be pairwise distinct.
                        // Emit disequality lemmas for all colliding pairs in the current model.
                        for (auto& [val, bucket] : by_val) {
                            (void)val;
                            if (bucket.size() < 2) continue;
                            std::sort(bucket.begin(), bucket.end(),
                                      [](Term* a, Term* b) { return a->id() < b->id(); });
                            for (size_t i = 0; i < bucket.size(); ++i) {
                                for (size_t j = i + 1; j < bucket.size(); ++j) {
                                    std::vector<AigLit> cl = base_lits;
                                    cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                                    cl.push_back(ctx.mk_term_neq_encoded(bucket[i], bucket[j]));
                                    emit_and_mark(cl);
                                }
                            }
                        }
                    }
                    uint64_t miss = 0;
                    while (miss < dom && covered.count(miss)) ++miss;
                    if (miss < dom) {
                        Term* mc = ctx.mk_bv_const(BigInt(miss), w);
                        std::vector<AigLit> cl = base_lits;
                        cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                        for (Term* ix : uniq) {
                            cl.push_back(ctx.mk_term_eq_encoded(ix, mc));
                        }
                        emit_and_mark(cl);
                    }
                } else {
                    probe_full_domain_const_pair(c1, d1, c2, d2, uniq);
                }
            } else if (finite_dom > 0 && ctx.mk_finite_val) {
                // Finite non-BV domain (Bool: 2, RoundingMode: 5, small FloatingPoint):
                // find an uncovered concrete domain element and emit missing-witness lemma.
                std::unordered_set<BvValKey, BvValKeyHash> covered;
                covered.reserve(uniq.size() * 2 + 1);
                for (Term* ix : uniq) {
                    covered.insert(ctx.val_key(ix));
                }
                if (covered.size() < finite_dom) {
                    for (uint64_t k = 0; k < finite_dom; ++k) {
                        Term* mc = ctx.mk_finite_val(k, idx_s);
                        if (!mc) break;
                        if (covered.count(ctx.val_key(mc))) continue;
                        std::vector<AigLit> cl = base_lits;
                        cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                        for (Term* ix : uniq) {
                            cl.push_back(ctx.mk_term_eq_encoded(ix, mc));
                        }
                        emit_and_mark(cl);
                        break;
                    }
                } else {
                    probe_full_domain_const_pair(c1, d1, c2, d2, uniq);
                }
            }
        };
        auto emit_const_chain_pair = [&](Term* t1, Term* c1, Term* d1, const std::vector<Term*>& idxs1,
                                         Term* t2, Term* c2, Term* d2, const std::vector<Term*>& idxs2) {
            if (!t1->sort()->equals_sort(t2->sort())) return;
            if (ctx.term_equal_now(d1, d2)) return;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> uniq;
            uniq.reserve((idxs1.size() + idxs2.size()) * 2 + 1);
            for (Term* ix : idxs1) uniq.insert(ix);
            for (Term* ix : idxs2) uniq.insert(ix);
            std::vector<AigLit> base_lits;
            explain_eq_ite(t1, t2, base_lits);
            emit_const_pair(t1, c1, d1, t2, c2, d2, base_lits, uniq);
        };
        struct ConstChain { Term* arr; Term* const_term; Term* def_val; std::vector<Term*> idxs; };
        std::unordered_map<Term*, std::vector<ConstChain>, TermPtrHash, TermPtrEq> chains_by_rep;
        for (const auto& [ar, cis] : const_by_rep) {
            for (size_t ci : cis) {
                chains_by_rep[ar].push_back({const_apps_[ci].const_term, const_apps_[ci].const_term,
                                              const_apps_[ci].val_term, {}});
            }
        }
        for (const auto& [ar, stis] : store_by_rep) {
            if (stis.size() < 2 && !const_by_rep.count(ar)) continue;
            for (size_t ti : stis) {
                std::vector<Term*> idxs;
                if (const ConstEntry* ce = trace_const_chain(store_apps_[ti].store_term, idxs)) {
                    chains_by_rep[ar].push_back({store_apps_[ti].store_term, ce->const_term,
                                                  ce->val_term, std::move(idxs)});
                }
            }
        }
        for (const auto& [ar, chains] : chains_by_rep) {
            (void)ar;
            if (chains.size() < 2) continue;
            for (size_t a_i = 0; a_i < chains.size(); ++a_i) {
                for (size_t b_i = a_i + 1; b_i < chains.size(); ++b_i) {
                    emit_const_chain_pair(chains[a_i].arr, chains[a_i].const_term, chains[a_i].def_val, chains[a_i].idxs,
                                          chains[b_i].arr, chains[b_i].const_term, chains[b_i].def_val, chains[b_i].idxs);
                }
            }
        }

        // 3a. Multi-source BFS across active EQ, active ITE, and bidirectional STORE edges
        //     to link const arrays connected through a shared base array (e.g.
        //     `(store a i v1) = (const d1)` and `(store (store a j v2) i v3) = (const d2)`).
        if (const_apps_.size() >= 2 && !store_apps_.empty()) {
            struct FullEdge { Term* dst; AigLit neg_lit; Term* store_idx; };
            std::unordered_map<Term*, std::vector<FullEdge>, TermPtrHash, TermPtrEq> full_adj;
            for (size_t oi : arr_eq_indices) {
                const TermPairKey pk = ctx.opaque_eq_list()[oi];
                AigLit el = ctx.opaque_eq_lit(pk);
                if (el == AIG_TRUE || ctx.sat_value(el)) {
                    AigLit neg_el = (el == AIG_TRUE) ? AIG_NULL : aig_not(el);
                    full_adj[pk.a].push_back({pk.b, neg_el, nullptr});
                    full_adj[pk.b].push_back({pk.a, neg_el, nullptr});
                }
            }
            for (const auto& ie : ite_apps_) {
                bool cv = ctx.sat_value(ie.cond_lit);
                Term* branch = cv ? ie.then_term : ie.else_term;
                AigLit neg_c = cv ? aig_not(ie.cond_lit) : ie.cond_lit;
                full_adj[ie.ite_term].push_back({branch, neg_c, nullptr});
                full_adj[branch].push_back({ie.ite_term, neg_c, nullptr});
            }
            for (const auto& st : store_apps_) {
                full_adj[st.store_term].push_back({st.base_term, AIG_NULL, st.idx_term});
                full_adj[st.base_term].push_back({st.store_term, AIG_NULL, st.idx_term});
            }
            struct BfsPrev { Term* prev; AigLit neg_lit; Term* store_idx; };
            std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> owner;
            std::unordered_map<Term*, BfsPrev, TermPtrHash, TermPtrEq> prev_map;
            std::deque<Term*> q;
            for (size_t ci = 0; ci < const_apps_.size(); ++ci) {
                Term* ct = const_apps_[ci].const_term;
                if (owner.try_emplace(ct, ci).second) {
                    prev_map.emplace(ct, BfsPrev{nullptr, AIG_NULL, nullptr});
                    q.push_back(ct);
                }
            }
            std::unordered_set<uint64_t> pair_done;
            auto walk_to_root = [&](Term* start,
                                    std::vector<AigLit>& out_lits,
                                    std::unordered_set<AigLit>& seen_lits,
                                    std::unordered_set<Term*, TermPtrHash, TermPtrEq>& out_idxs) {
                for (Term* cur = start; cur != nullptr;) {
                    const BfsPrev& bp = prev_map.at(cur);
                    if (bp.neg_lit != AIG_NULL && seen_lits.insert(bp.neg_lit).second) {
                        out_lits.push_back(bp.neg_lit);
                    }
                    if (bp.store_idx) out_idxs.insert(bp.store_idx);
                    cur = bp.prev;
                }
            };
            while (!q.empty()) {
                Term* u = q.front();
                q.pop_front();
                size_t ru = owner.at(u);
                auto ait = full_adj.find(u);
                if (ait == full_adj.end()) continue;
                for (const FullEdge& e : ait->second) {
                    auto oit = owner.find(e.dst);
                    if (oit == owner.end()) {
                        owner.emplace(e.dst, ru);
                        prev_map.emplace(e.dst, BfsPrev{u, e.neg_lit, e.store_idx});
                        q.push_back(e.dst);
                    } else if (oit->second != ru) {
                        size_t rv = oit->second;
                        size_t lo = ru < rv ? ru : rv;
                        size_t hi = ru < rv ? rv : ru;
                        uint64_t pkey = (static_cast<uint64_t>(lo) << 32) | static_cast<uint64_t>(hi);
                        if (!pair_done.insert(pkey).second) continue;
                        const auto& c1 = const_apps_[ru];
                        const auto& c2 = const_apps_[rv];
                        if (!c1.const_term->sort()->equals_sort(c2.const_term->sort())) continue;
                        std::vector<AigLit> lits;
                        std::unordered_set<AigLit> seen_lits;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> uniq;
                        if (e.neg_lit != AIG_NULL && seen_lits.insert(e.neg_lit).second) {
                            lits.push_back(e.neg_lit);
                        }
                        if (e.store_idx) uniq.insert(e.store_idx);
                        walk_to_root(u, lits, seen_lits, uniq);
                        walk_to_root(e.dst, lits, seen_lits, uniq);
                        if (ctx.term_equal_now(c1.val_term, c2.val_term)) {
                            // Even when both const defaults agree, propagate store indices across
                            // shared intermediate base arrays so model construction cannot copy an
                            // overwritten branch's value onto the base array.
                            if (uniq.size() <= 128) {
                                probe_full_domain_const_pair(c1.const_term, c1.val_term,
                                                             c2.const_term, c2.val_term, uniq);
                            }
                            continue;
                        }
                        emit_const_pair(c1.const_term, c1.const_term, c1.val_term,
                                        c2.const_term, c2.const_term, c2.val_term, lits, uniq);
                    }
                }
            }
        }
        // Even when only one distinct const array exists (e.g. equal defaults hash-consed
        // to the same Term* `C`), propagate store indices from sibling chains sharing `C`
        // and a base array `a` (e.g. `store(C, i, w) = store(a, i, w)` and
        // `store(C, j, u) = store(a, j, u)`) so backward model propagation preserves `a[i]`.
        if (!const_apps_.empty() && !store_apps_.empty() && store_apps_.size() <= 128) {
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> active_adj;
            for (size_t oi : arr_eq_indices) {
                const TermPairKey pk = ctx.opaque_eq_list()[oi];
                AigLit el = ctx.opaque_eq_lit(pk);
                if (el == AIG_TRUE || ctx.sat_value(el)) {
                    active_adj[pk.a].push_back(pk.b);
                    active_adj[pk.b].push_back(pk.a);
                }
            }
            for (const auto& ie : ite_apps_) {
                Term* branch = ctx.sat_value(ie.cond_lit) ? ie.then_term : ie.else_term;
                active_adj[ie.ite_term].push_back(branch);
                active_adj[branch].push_back(ie.ite_term);
            }
            for (const auto& st : store_apps_) {
                active_adj[st.store_term].push_back(st.base_term);
                active_adj[st.base_term].push_back(st.store_term);
            }
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_const;
            for (const auto& ce : const_apps_) {
                if (!seen_const.insert(ce.const_term).second) continue;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> comp{ce.const_term};
                std::deque<Term*> cq{ce.const_term};
                while (!cq.empty() && comp.size() <= 256) {
                    Term* u = cq.front();
                    cq.pop_front();
                    auto ait = active_adj.find(u);
                    if (ait == active_adj.end()) continue;
                    for (Term* v : ait->second) {
                        if (comp.insert(v).second) cq.push_back(v);
                    }
                }
                std::unordered_set<BvValKey, BvValKeyHash> seen_vals;
                std::vector<Term*> idxs;
                for (const auto& st : store_apps_) {
                    if (!comp.count(st.store_term)) continue;
                    if (!ce.const_term->sort()->equals_sort(st.store_term->sort())) continue;
                    if (seen_vals.insert(ctx.val_key(st.idx_term)).second) {
                        idxs.push_back(st.idx_term);
                        if (idxs.size() >= 64) break;
                    }
                }
                if (idxs.size() >= 2) {
                    std::sort(idxs.begin(), idxs.end(),
                              [](Term* a, Term* b) { return a->id() < b->id(); });
                    for (Term* ix : idxs) {
                        run_access_check(ce.const_term, ix, ce.val_term);
                    }
                }
            }
        }
    }

    // 3b. Self-equal store axiom: if (store base idx val) == base in the current model,
    //     materialize base[idx] == val so model construction agrees with store semantics.
    for (size_t ti = 0; ti < store_apps_.size(); ++ti) {
        const StoreEntry st = store_apps_[ti];
        if (!ctx.opaque_equal(st.store_term, st.base_term)) continue;
        size_t prev_sel = select_apps_.size();
        Term* bsel = ctx.get_or_create_select_term(st.base_term, st.idx_term);
        if (select_apps_.size() > prev_sel) ctx.mark_added();
        bool need_force_lam = st.base_term->is_lambda() && bsel != st.val_term &&
                              lambda_inst_done_.insert(TermTripleKey{st.val_term, st.base_term, st.idx_term}).second;
        if (need_force_lam || !ctx.term_equal_now(bsel, st.val_term)) {
            std::vector<AigLit> cl;
            ctx.explain_opaque_eq(st.store_term, st.base_term, cl);
            cl.push_back(ctx.mk_term_eq_encoded(bsel, st.val_term));
            emit_and_mark(cl);
        }
    }

    // 4. Soundness guard for positive array equalities involving LambdaTerm(s):
    //    Read-over-Lambda and negative-equality (`distinct`) extensionality are exact,
    //    and equating unconstrained array symbols to a SINGLE lambda/store-over-lambda
    //    source is exact. However, proving a positive equality between TWO distinct
    //    extensional sources when a lambda is involved (e.g. `L1 = L2`, `L = (const v)`,
    //    `(store L k v) = L`, `(store L1 k1 v1) = (store L2 k2 v2)`) requires a universal
    //    quantifier check. Flag `saw_unverified_lambda_eq_` so BvTheory never claims
    //    an unsound SAT when no conflict lemma was emitted.
    if (!emitted_any && !lambda_apps_.empty()) {
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> eq_uf;
        auto eq_find = [&](Term* t) -> Term* {
            auto [it, ins] = eq_uf.emplace(t, t);
            if (ins) return t;
            Term* r = it->second;
            while (true) {
                auto jt = eq_uf.find(r);
                if (jt == eq_uf.end() || jt->second == r) break;
                r = jt->second;
            }
            for (Term* cur = t; cur != r;) {
                Term* nxt = eq_uf[cur];
                eq_uf[cur] = r;
                cur = nxt;
            }
            return r;
        };
        auto eq_union = [&](Term* a, Term* b) {
            Term* ra = eq_find(a);
            Term* rb = eq_find(b);
            if (ra != rb) eq_uf[ra] = rb;
        };
        for (size_t oi : arr_eq_indices) {
            const TermPairKey pk = ctx.opaque_eq_list()[oi];
            AigLit el = ctx.opaque_eq_lit(pk);
            if (el == AIG_TRUE || ctx.sat_value(el)) {
                eq_union(pk.a, pk.b);
            }
        }
        for (const auto& ie : ite_apps_) {
            Term* branch = ctx.sat_value(ie.cond_lit) ? ie.then_term : ie.else_term;
            eq_union(ie.ite_term, branch);
        }

        // Propagate lambda reachability across store chains and active EQ/ITE classes.
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> lam_reps;
        for (const auto& le : lambda_apps_) lam_reps.insert(eq_find(le.lam_term));
        bool prop_ch = true;
        while (prop_ch) {
            prop_ch = false;
            for (const auto& st : store_apps_) {
                if (lam_reps.count(eq_find(st.base_term))) {
                    if (lam_reps.insert(eq_find(st.store_term)).second) prop_ch = true;
                }
            }
        }

        std::unordered_map<Term*, std::unordered_set<Term*, TermPtrHash, TermPtrEq>,
                           TermPtrHash, TermPtrEq> sources_by_rep;
        for (const auto& le : lambda_apps_) {
            Term* r = eq_find(le.lam_term);
            sources_by_rep[r].insert(le.lam_term);
        }
        for (const auto& ce : const_apps_) {
            Term* r = eq_find(ce.const_term);
            if (lam_reps.count(r)) sources_by_rep[r].insert(ce.const_term);
        }
        for (const auto& st : store_apps_) {
            Term* r = eq_find(st.store_term);
            // A self-equal store `(store base k v) == base` was already verified by section 3b
            // (`base[k] == v`), so it is extensionally identical to `base` and not a second source.
            if (r == eq_find(st.base_term)) continue;
            if (lam_reps.count(r)) sources_by_rep[r].insert(st.store_term);
        }
        for (const auto& [r, srcs] : sources_by_rep) {
            if (!lam_reps.count(r) || srcs.size() < 2) continue;
            std::vector<Term*> sorted_srcs(srcs.begin(), srcs.end());
            std::sort(sorted_srcs.begin(), sorted_srcs.end(),
                      [](Term* a, Term* b) { return a->id() < b->id(); });
            bool probed_conflict = false;
            for (size_t i = 0; i < sorted_srcs.size() && !probed_conflict; ++i) {
                for (size_t j = i + 1; j < sorted_srcs.size() && !probed_conflict; ++j) {
                    Term* s1 = sorted_srcs[i];
                    Term* s2 = sorted_srcs[j];
                    if (!s1->sort()->equals_sort(s2->sort())) continue;
                    Sort* idx_s = s1->sort()->real_sort()->args()[0]->real_sort();
                    std::vector<Term*> probes;
                    if (ctx.mk_finite_val) {
                        for (uint64_t k = 0; k < 2; ++k) {
                            if (Term* pv = ctx.mk_finite_val(k, idx_s)) probes.push_back(pv);
                        }
                    }
                    if (auto sit = store_map.find(s1); sit != store_map.end()) {
                        probes.push_back(store_apps_[sit->second].idx_term);
                    }
                    if (auto sit = store_map.find(s2); sit != store_map.end()) {
                        probes.push_back(store_apps_[sit->second].idx_term);
                    }
                    auto eval_src = [&](Term* s, Term* idx) -> Term* {
                        if (auto cit = const_map.find(s); cit != const_map.end()) {
                            return const_apps_[cit->second].val_term;
                        }
                        return ctx.get_or_create_select_term(s, idx);
                    };
                    for (Term* idx : probes) {
                        if (!idx) continue;
                        size_t prev_sel = select_apps_.size();
                        Term* e1 = eval_src(s1, idx);
                        Term* e2 = eval_src(s2, idx);
                        if (select_apps_.size() > prev_sel) ctx.mark_added();
                        if (e1 == e2) continue;
                        bool first_probe = lambda_inst_done_.insert(TermTripleKey{s1, s2, idx}).second;
                        if (first_probe || !ctx.term_equal_now(e1, e2)) {
                            std::vector<AigLit> cl;
                            ctx.explain_opaque_eq(s1, s2, cl);
                            cl.push_back(ctx.mk_term_eq_encoded(e1, e2));
                            emit_and_mark(cl);
                            probed_conflict = true;
                            break;
                        }
                    }
                }
            }
            if (!probed_conflict) {
                saw_unverified_lambda_eq_ = true;
                break;
            }
        }
        if (emitted_any) return;
        // Also detect cyclic definitions through lambda bodies (e.g. `a = lambda i. f(select(a, i))`
        // or mutual cycles `a -> b -> a`) where a single-source lambda equation imposes a fixed-point
        // constraint over all indices rather than an unconstrained alias definition.
        if (!saw_unverified_lambda_eq_) {
            std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> dep_adj;
            for (const auto& le : lambda_apps_) {
                Term* r_lam = eq_find(le.lam_term);
                std::unordered_set<const Term*> vis_b;
                std::vector<const Term*> st_b{le.body};
                while (!st_b.empty()) {
                    const Term* u = st_b.back();
                    st_b.pop_back();
                    if (!u || !vis_b.insert(u).second) continue;
                    if (u->sort() && u->sort()->real_sort()->is_array_sort()) {
                        Term* um = const_cast<Term*>(u);
                        if (eq_uf.count(um) || store_map.count(um) || lambda_map.count(um) || const_map.count(um)) {
                            dep_adj[r_lam].push_back(eq_find(um));
                        }
                    }
                    if (u->is_annotated()) st_b.push_back(u->as_annot()->subterm());
                    else if (u->is_let()) {
                        st_b.push_back(u->as_let()->subterm());
                        for (Term* lv : u->as_let()->values()) st_b.push_back(lv);
                    } else if (u->is_application()) {
                        for (Term* p : u->as_app()->parameters()) st_b.push_back(p);
                    } else if (u->is_lambda()) {
                        st_b.push_back(u->as_lambda()->subterm());
                    }
                }
            }
            for (const auto& st : store_apps_) {
                Term* r_st = eq_find(st.store_term);
                Term* r_bs = eq_find(st.base_term);
                if (r_st != r_bs) dep_adj[r_st].push_back(r_bs);
            }
            // 3-color DFS from every lambda-bearing class to detect any directed cycle.
            std::unordered_map<Term*, uint8_t, TermPtrHash, TermPtrEq> color; // 0=unvisited, 1=visiting, 2=done
            auto has_cycle = [&](auto&& self, Term* u) -> bool {
                color[u] = 1;
                if (auto dit = dep_adj.find(u); dit != dep_adj.end()) {
                    for (Term* v : dit->second) {
                        uint8_t cv = color[v];
                        if (cv == 1) return true;
                        if (cv == 0 && self(self, v)) return true;
                    }
                }
                color[u] = 2;
                return false;
            };
            for (Term* lr : lam_reps) {
                if (color[lr] == 0 && has_cycle(has_cycle, lr)) {
                    saw_unverified_lambda_eq_ = true;
                    break;
                }
            }
        }
    }
}

} // namespace helix::bv
