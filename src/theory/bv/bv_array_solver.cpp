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
    store_seen_.clear();
    const_apps_.clear();
    const_seen_.clear();
    ite_apps_.clear();
    ite_seen_.clear();
    last_model_reads_.clear();
    ext_witness_done_.clear();
}

void BvArraySolver::register_select(Term* sel_t, Term* arr_t, Term* idx_t) {
    if (select_seen_.insert(sel_t).second) {
        select_apps_.push_back({sel_t, arr_t, idx_t});
    }
}

void BvArraySolver::register_store(Term* store_t, Term* base_t, Term* idx_t, Term* val_t) {
    if (store_seen_.insert(store_t).second) {
        store_apps_.push_back({store_t, base_t, idx_t, val_t});
    }
}

void BvArraySolver::register_const(Term* const_t, Term* val_t) {
    if (const_seen_.insert(const_t).second) {
        const_apps_.push_back({const_t, val_t});
    }
}

void BvArraySolver::register_ite(Term* ite_t, AigLit cond_lit, Term* then_t, Term* else_t) {
    if (ite_seen_.insert(ite_t).second) {
        ite_apps_.push_back({ite_t, cond_lit, then_t, else_t});
    }
}

void BvArraySolver::check(BvRefinementCtx& ctx) {
    last_model_reads_.clear();
    if (select_apps_.empty() && store_apps_.empty() && const_apps_.empty() &&
        ite_apps_.empty() && ctx.opaque_eq_list().empty()) {
        return;
    }

    // Index registered store / const / ite nodes by term pointer.
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> store_map;
    store_map.reserve(store_apps_.size() * 2 + 1);
    for (size_t i = 0; i < store_apps_.size(); ++i) {
        store_map.emplace(store_apps_[i].store_term, i);
    }
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> const_map;
    const_map.reserve(const_apps_.size() * 2 + 1);
    for (size_t i = 0; i < const_apps_.size(); ++i) {
        const_map.emplace(const_apps_[i].const_term, i);
    }
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> ite_map;
    ite_map.reserve(ite_apps_.size() * 2 + 1);
    for (size_t i = 0; i < ite_apps_.size(); ++i) {
        ite_map.emplace(ite_apps_[i].ite_term, i);
    }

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
    };
    std::deque<Access> accesses;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> checked_keys;
    std::unordered_map<Term*, std::unordered_map<BvValKey, size_t, BvValKeyHash>, TermPtrHash, TermPtrEq> array_model;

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
        std::vector<AigLit> cl;
        std::unordered_set<AigLit> seen;
        collect_path_conditions(a1, arr, cl, seen);
        collect_path_conditions(a2, arr, cl, seen);
        ctx.add_neq_reason(a1.idx_term, a2.idx_term, cl);
        cl.push_back(ctx.mk_term_eq_encoded(a1.elem_term, a2.elem_term));
        ctx.emit(cl);
    };

    auto add_access_store_lemma = [&](const Access& acc, const StoreEntry& st) {
        std::vector<AigLit> cl;
        std::unordered_set<AigLit> seen;
        collect_path_conditions(acc, st.store_term, cl, seen);
        ctx.add_neq_reason(acc.idx_term, st.idx_term, cl);
        cl.push_back(ctx.mk_term_eq_encoded(acc.elem_term, st.val_term));
        ctx.emit(cl);
    };

    auto add_access_const_lemma = [&](const Access& acc, const ConstEntry& ce) {
        std::vector<AigLit> cl;
        std::unordered_set<AigLit> seen;
        collect_path_conditions(acc, ce.const_term, cl, seen);
        cl.push_back(ctx.mk_term_eq_encoded(acc.elem_term, ce.val_term));
        ctx.emit(cl);
    };

    auto check_access_obj = [&](Term* key_term, Term* arr_term, Term* idx_term, Term* elem_term) {
        if (!checked_keys.insert(key_term).second) return;
        size_t acc_id = accesses.size();
        accesses.push_back({arr_term, idx_term, elem_term, ctx.val_key(idx_term), ctx.val_key(elem_term)});
        const Access& acc = accesses[acc_id];

        std::vector<Term*> visit{arr_term};
        while (!visit.empty()) {
            ctx.check_timeout();
            Term* cur = visit.back();
            visit.pop_back();

            auto& amodel = array_model[cur];
            auto [it, inserted] = amodel.try_emplace(acc.idx_key, acc_id);
            if (!inserted) {
                if (it->second == acc_id) continue;
                const Access& other = accesses[it->second];
                if (acc.elem_key != other.elem_key) {
                    add_congruence_lemma(cur, acc, other);
                    break;
                }
                continue;
            }
            last_model_reads_.push_back({cur, acc.idx_term, acc.elem_term});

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
            auto ia = array_model.find(pk.a);
            auto ib = array_model.find(pk.b);
            if (ia != array_model.end() && ib != array_model.end()) {
                const auto& small = (ia->second.size() <= ib->second.size()) ? ia->second : ib->second;
                const auto& large = (ia->second.size() <= ib->second.size()) ? ib->second : ia->second;
                for (const auto& [ikey, aid1] : small) {
                    if (auto jt = large.find(ikey); jt != large.end()) {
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
            ctx.emit({el, ctx.mk_term_neq_encoded(sa, sb)});
            check_access_obj(sa, pk.a, d, sa);
            check_access_obj(sb, pk.b, d, sb);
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
        auto trace_const_chain = [&](Term* start, std::vector<Term*>& out_idxs) -> Term* {
            Term* cur = start;
            for (int hops = 0; hops < 256; ++hops) {
                if (auto cit = const_map.find(cur); cit != const_map.end()) {
                    return const_apps_[cit->second].val_term;
                }
                auto smit = store_map.find(cur);
                if (smit == store_map.end()) return nullptr;
                out_idxs.push_back(store_apps_[smit->second].idx_term);
                cur = store_apps_[smit->second].base_term;
            }
            return nullptr;
        };
        auto emit_const_pair = [&](Term* t1, Term* d1, Term* t2, Term* d2,
                                   const std::vector<AigLit>& base_lits,
                                   const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& uniq) {
            if (!t1->sort()->equals_sort(t2->sort())) return;
            if (ctx.term_equal_now(d1, d2)) return;
            Sort* idx_s = t1->sort()->real_sort()->args()[0]->real_sort();
            bool has_free_idx = !idx_s->is_bitvec_sort() || idx_s->bitvec_width() >= 63 ||
                                uniq.size() < (1ULL << idx_s->bitvec_width());
            if (has_free_idx) {
                std::vector<AigLit> cl = base_lits;
                cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                ctx.emit(cl);
            } else if (idx_s->bitvec_width() <= 20 && ctx.mk_bv_const) {
                // Coverage + DISTINCT_N missing-witness clause: instead of eagerly expanding
                // 2^w select terms, find an uncovered domain value `miss` in the current model
                // and emit O(|uniq|) clause: explain(path) => (d1 == d2 OR OR (idx == miss)).
                // When all 2^w values are already covered by store indices, section 2 checks
                // every written domain index directly.
                uint32_t w = idx_s->bitvec_width();
                uint64_t dom = 1ULL << w;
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
                                    ctx.emit(cl);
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
                        ctx.emit(cl);
                    }
                }
            }
        };
        auto emit_const_chain_pair = [&](Term* t1, Term* d1, const std::vector<Term*>& idxs1,
                                         Term* t2, Term* d2, const std::vector<Term*>& idxs2) {
            if (!t1->sort()->equals_sort(t2->sort())) return;
            if (ctx.term_equal_now(d1, d2)) return;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> uniq;
            uniq.reserve((idxs1.size() + idxs2.size()) * 2 + 1);
            for (Term* ix : idxs1) uniq.insert(ix);
            for (Term* ix : idxs2) uniq.insert(ix);
            std::vector<AigLit> base_lits;
            explain_eq_ite(t1, t2, base_lits);
            emit_const_pair(t1, d1, t2, d2, base_lits, uniq);
        };
        struct ConstChain { Term* arr; Term* def_val; std::vector<Term*> idxs; };
        std::unordered_map<Term*, std::vector<ConstChain>, TermPtrHash, TermPtrEq> chains_by_rep;
        for (const auto& [ar, cis] : const_by_rep) {
            for (size_t ci : cis) {
                chains_by_rep[ar].push_back({const_apps_[ci].const_term, const_apps_[ci].val_term, {}});
            }
        }
        for (const auto& [ar, stis] : store_by_rep) {
            if (stis.size() < 2 && !const_by_rep.count(ar)) continue;
            for (size_t ti : stis) {
                std::vector<Term*> idxs;
                if (Term* dv = trace_const_chain(store_apps_[ti].store_term, idxs)) {
                    chains_by_rep[ar].push_back({store_apps_[ti].store_term, dv, std::move(idxs)});
                }
            }
        }
        for (const auto& [ar, chains] : chains_by_rep) {
            (void)ar;
            if (chains.size() < 2) continue;
            for (size_t a_i = 0; a_i < chains.size(); ++a_i) {
                for (size_t b_i = a_i + 1; b_i < chains.size(); ++b_i) {
                    emit_const_chain_pair(chains[a_i].arr, chains[a_i].def_val, chains[a_i].idxs,
                                          chains[b_i].arr, chains[b_i].def_val, chains[b_i].idxs);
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
                        if (ctx.term_equal_now(c1.val_term, c2.val_term)) continue;
                        std::vector<AigLit> lits;
                        std::unordered_set<AigLit> seen_lits;
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> uniq;
                        if (e.neg_lit != AIG_NULL && seen_lits.insert(e.neg_lit).second) {
                            lits.push_back(e.neg_lit);
                        }
                        if (e.store_idx) uniq.insert(e.store_idx);
                        walk_to_root(u, lits, seen_lits, uniq);
                        walk_to_root(e.dst, lits, seen_lits, uniq);
                        emit_const_pair(c1.const_term, c1.val_term, c2.const_term, c2.val_term, lits, uniq);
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
        if (!ctx.term_equal_now(bsel, st.val_term)) {
            std::vector<AigLit> cl;
            ctx.explain_opaque_eq(st.store_term, st.base_term, cl);
            cl.push_back(ctx.mk_term_eq_encoded(bsel, st.val_term));
            ctx.emit(cl);
        }
    }
}

} // namespace helix::bv
