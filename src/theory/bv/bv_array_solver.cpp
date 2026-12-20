#include "theory/bv/bv_array_solver.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>

namespace helix::bv {

void BvArraySolver::clear() {
    select_apps_.clear();
    select_seen_.clear();
    store_apps_.clear();
    store_seen_.clear();
    const_apps_.clear();
    const_seen_.clear();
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

void BvArraySolver::check(BvRefinementCtx& ctx) {
    const size_t n_sel_initial = select_apps_.size();
    std::unordered_map<uint32_t, std::vector<size_t>> sel_by_rep;
    std::unordered_map<uint32_t, std::vector<size_t>> store_by_rep;
    std::unordered_map<uint32_t, std::vector<size_t>> const_by_rep;

    for (size_t si = 0; si < n_sel_initial; ++si) {
        sel_by_rep[ctx.opaque_rep(select_apps_[si].arr_term)].push_back(si);
    }
    for (size_t ti = 0; ti < store_apps_.size(); ++ti) {
        store_by_rep[ctx.opaque_rep(store_apps_[ti].store_term)].push_back(ti);
    }
    for (size_t ci = 0; ci < const_apps_.size(); ++ci) {
        const_by_rep[ctx.opaque_rep(const_apps_[ci].const_term)].push_back(ci);
    }

    // 1. Indexed Array const axiom
    for (const auto& [ar, sis] : sel_by_rep) {
        auto cit = const_by_rep.find(ar);
        if (cit == const_by_rep.end()) continue;
        for (size_t si : sis) {
            const SelectEntry se = select_apps_[si];
            for (size_t ci : cit->second) {
                const ConstEntry ce = const_apps_[ci];
                if (!ce.const_term->sort()->equals_sort(se.arr_term->sort())) continue;
                if (!ctx.term_equal_now(se.sel_term, ce.val_term)) {
                    std::vector<AigLit> cl;
                    ctx.explain_opaque_eq(se.arr_term, ce.const_term, cl);
                    cl.push_back(ctx.mk_term_eq_encoded(se.sel_term, ce.val_term));
                    ctx.emit(cl);
                }
            }
        }
    }

    // 2. Indexed Array select-over-store with store-chain jumping
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> store_idx_map;
    store_idx_map.reserve(store_apps_.size() * 2 + 1);
    for (size_t ti = 0; ti < store_apps_.size(); ++ti) {
        store_idx_map[store_apps_[ti].store_term] = ti;
    }
    for (const auto& [ar, sis] : sel_by_rep) {
        ctx.check_timeout();
        auto stit = store_by_rep.find(ar);
        if (stit == store_by_rep.end()) continue;
        for (size_t si : sis) {
            const SelectEntry se = select_apps_[si];
            for (size_t ti : stit->second) {
                ctx.check_timeout();
                const StoreEntry st = store_apps_[ti];
                if (!st.store_term->sort()->equals_sort(se.arr_term->sort())) continue;
                if (ctx.term_equal_now(se.idx_term, st.idx_term)) {
                    if (!ctx.term_equal_now(se.sel_term, st.val_term)) {
                        std::vector<AigLit> cl;
                        ctx.explain_opaque_eq(se.arr_term, st.store_term, cl);
                        ctx.add_neq_reason(se.idx_term, st.idx_term, cl);
                        cl.push_back(ctx.mk_term_eq_encoded(se.sel_term, st.val_term));
                        ctx.emit(cl);
                    }
                } else {
                    std::vector<Term*> skipped_idxs;
                    skipped_idxs.push_back(st.idx_term);
                    Term* cur = st.base_term;
                    Term* direct_val = nullptr;
                    Term* hit_idx = nullptr;
                    int hops = 0;
                    while (hops++ < 64) {
                        if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM &&
                            cur->as_app()->num_params() == 1) {
                            direct_val = cur->as_app()->param(0);
                            break;
                        }
                        auto smit = store_idx_map.find(cur);
                        if (smit == store_idx_map.end()) break;
                        const StoreEntry st2 = store_apps_[smit->second];
                        if (ctx.term_equal_now(se.idx_term, st2.idx_term)) {
                            direct_val = st2.val_term;
                            hit_idx = st2.idx_term;
                            break;
                        }
                        skipped_idxs.push_back(st2.idx_term);
                        cur = st2.base_term;
                    }
                    if (direct_val) {
                        if (!ctx.term_equal_now(se.sel_term, direct_val)) {
                            std::vector<AigLit> cl;
                            ctx.explain_opaque_eq(se.arr_term, st.store_term, cl);
                            for (Term* si_idx : skipped_idxs) cl.push_back(ctx.mk_term_eq_encoded(se.idx_term, si_idx));
                            if (hit_idx) ctx.add_neq_reason(se.idx_term, hit_idx, cl);
                            cl.push_back(ctx.mk_term_eq_encoded(se.sel_term, direct_val));
                            ctx.emit(cl);
                        }
                    } else {
                        size_t prev_sel = select_apps_.size();
                        Term* base_sel = ctx.get_or_create_select_term(cur, se.idx_term);
                        if (select_apps_.size() > prev_sel) ctx.mark_added();
                        if (!ctx.term_equal_now(se.sel_term, base_sel)) {
                            std::vector<AigLit> cl;
                            ctx.explain_opaque_eq(se.arr_term, st.store_term, cl);
                            for (Term* si_idx : skipped_idxs) cl.push_back(ctx.mk_term_eq_encoded(se.idx_term, si_idx));
                            cl.push_back(ctx.mk_term_eq_encoded(se.sel_term, base_sel));
                            ctx.emit(cl);
                        }
                    }
                }
            }
        }
    }

    // 3. Store-class equality consistency (handles array equalities with zero user `select`s,
    //    store-chain-over-const Pigeonhole lemmas, inner unshadowed store indices, and upward
    //    read-over-write propagation across active store equivalence classes).
    if (!store_by_rep.empty() || const_apps_.size() >= 2) {
        std::unordered_map<uint32_t, size_t> rep_member_count;
        for (Term* ot : ctx.opaque_terms()) {
            if (ot->sort()->is_array_sort()) {
                ++rep_member_count[ctx.opaque_rep(ot)];
            }
        }
        std::unordered_map<uint32_t, std::unordered_set<BvValKey, BvValKeyHash>> sel_rep_keys;
        for (const auto& [ar, sis] : sel_by_rep) {
            auto& ks = sel_rep_keys[ar];
            ks.reserve(sis.size() * 2 + 1);
            for (size_t si : sis) ks.insert(ctx.val_key(select_apps_[si].idx_term));
        }

        auto trace_const_chain = [&](Term* start, std::vector<Term*>& out_idxs) -> Term* {
            Term* cur = start;
            for (int hops = 0; hops < 256; ++hops) {
                if (cur->is_application() && cur->as_app()->function()->name() == smtlib::CONST_SYM &&
                    cur->as_app()->num_params() == 1) {
                    return cur->as_app()->param(0);
                }
                auto smit = store_idx_map.find(cur);
                if (smit == store_idx_map.end()) return nullptr;
                out_idxs.push_back(store_apps_[smit->second].idx_term);
                cur = store_apps_[smit->second].base_term;
            }
            return nullptr;
        };

        auto emit_const_chain_pair = [&](Term* t1, Term* d1, const std::vector<Term*>& idxs1,
                                         Term* t2, Term* d2, const std::vector<Term*>& idxs2) {
            if (!t1->sort()->equals_sort(t2->sort())) return;
            if (ctx.term_equal_now(d1, d2)) return;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> uniq;
            uniq.reserve((idxs1.size() + idxs2.size()) * 2 + 1);
            for (Term* ix : idxs1) uniq.insert(ix);
            for (Term* ix : idxs2) uniq.insert(ix);
            Sort* idx_s = t1->sort()->real_sort()->args()[0]->real_sort();
            bool has_free_idx = !idx_s->is_bitvec_sort() || idx_s->bitvec_width() >= 63 ||
                                uniq.size() < (1ULL << idx_s->bitvec_width());
            if (has_free_idx) {
                std::vector<AigLit> cl;
                ctx.explain_opaque_eq(t1, t2, cl);
                cl.push_back(ctx.mk_term_eq_encoded(d1, d2));
                ctx.emit(cl);
            } else if (idx_s->bitvec_width() <= 6 && ctx.mk_bv_const) {
                uint32_t w = idx_s->bitvec_width();
                uint64_t dom = 1ULL << w;
                size_t prev_sel = select_apps_.size();
                for (uint64_t k = 0; k < dom; ++k) {
                    Term* kc = ctx.mk_bv_const(BigInt(k), w);
                    (void)ctx.get_or_create_select_term(t1, kc);
                    (void)ctx.get_or_create_select_term(t2, kc);
                }
                if (select_apps_.size() > prev_sel) ctx.mark_added();
            }
        };

        // 3a. Direct const-vs-const equalities in the same class
        for (const auto& [ar, cis] : const_by_rep) {
            if (cis.size() < 2) continue;
            std::vector<Term*> empty_idxs;
            for (size_t a_i = 0; a_i < cis.size(); ++a_i) {
                const ConstEntry c1 = const_apps_[cis[a_i]];
                for (size_t b_i = a_i + 1; b_i < cis.size(); ++b_i) {
                    const ConstEntry c2 = const_apps_[cis[b_i]];
                    emit_const_chain_pair(c1.const_term, c1.val_term, empty_idxs,
                                          c2.const_term, c2.val_term, empty_idxs);
                }
            }
        }

        for (const auto& [ar, stis] : store_by_rep) {
            ctx.check_timeout();
            if (rep_member_count[ar] < 2) continue;
            if (auto cit = const_by_rep.find(ar); cit != const_by_rep.end()) {
                for (size_t ti : stis) {
                    const StoreEntry st = store_apps_[ti];
                    for (size_t ci : cit->second) {
                        const ConstEntry ce = const_apps_[ci];
                        if (!ce.const_term->sort()->equals_sort(st.store_term->sort())) continue;
                        if (!ctx.term_equal_now(st.val_term, ce.val_term)) {
                            std::vector<AigLit> cl;
                            ctx.explain_opaque_eq(st.store_term, ce.const_term, cl);
                            cl.push_back(ctx.mk_term_eq_encoded(st.val_term, ce.val_term));
                            ctx.emit(cl);
                        }
                    }
                }
            }
            // 3b. Store-chain-over-const Pigeonhole consistency (vs consts and vs other store chains)
            if (!const_apps_.empty()) {
                struct ConstChain { Term* arr; Term* def_val; std::vector<Term*> idxs; };
                std::vector<ConstChain> chains;
                if (auto cit = const_by_rep.find(ar); cit != const_by_rep.end()) {
                    for (size_t ci : cit->second) {
                        chains.push_back({const_apps_[ci].const_term, const_apps_[ci].val_term, {}});
                    }
                }
                for (size_t ti : stis) {
                    std::vector<Term*> idxs;
                    if (Term* dv = trace_const_chain(store_apps_[ti].store_term, idxs)) {
                        chains.push_back({store_apps_[ti].store_term, dv, std::move(idxs)});
                    }
                }
                for (size_t a_i = 0; a_i < chains.size(); ++a_i) {
                    for (size_t b_i = a_i + 1; b_i < chains.size(); ++b_i) {
                        emit_const_chain_pair(chains[a_i].arr, chains[a_i].def_val, chains[a_i].idxs,
                                              chains[b_i].arr, chains[b_i].def_val, chains[b_i].idxs);
                    }
                }
            }
            for (size_t a_i = 0; a_i < stis.size(); ++a_i) {
                const StoreEntry st1 = store_apps_[stis[a_i]];
                for (size_t b_i = a_i + 1; b_i < stis.size(); ++b_i) {
                    const StoreEntry st2 = store_apps_[stis[b_i]];
                    if (!st1.store_term->sort()->equals_sort(st2.store_term->sort())) continue;
                    if (ctx.term_equal_now(st1.idx_term, st2.idx_term) &&
                        !ctx.term_equal_now(st1.val_term, st2.val_term)) {
                        std::vector<AigLit> cl;
                        ctx.explain_opaque_eq(st1.store_term, st2.store_term, cl);
                        ctx.add_neq_reason(st1.idx_term, st2.idx_term, cl);
                        cl.push_back(ctx.mk_term_eq_encoded(st1.val_term, st2.val_term));
                        ctx.emit(cl);
                    }
                }
            }
            auto& ar_keys = sel_rep_keys[ar];
            for (size_t ti : stis) {
                const StoreEntry st = store_apps_[ti];
                if (ctx.opaque_equal(st.store_term, st.base_term)) {
                    size_t prev_sel = select_apps_.size();
                    Term* bsel = ctx.get_or_create_select_term(st.base_term, st.idx_term);
                    if (select_apps_.size() > prev_sel) ctx.mark_added();
                    if (!ctx.term_equal_now(bsel, st.val_term)) {
                        std::vector<AigLit> cl;
                        ctx.explain_opaque_eq(st.store_term, st.base_term, cl);
                        cl.push_back(ctx.mk_term_eq_encoded(bsel, st.val_term));
                        ctx.emit(cl);
                    }
                } else {
                    size_t prev_sel = select_apps_.size();
                    Term* ssel = ctx.get_or_create_select_term(st.store_term, st.idx_term);
                    if (select_apps_.size() > prev_sel) ctx.mark_added();
                    if (!ctx.term_equal_now(ssel, st.val_term)) {
                        ctx.emit({ctx.mk_term_eq_encoded(ssel, st.val_term)});
                    }
                }
                if (select_apps_.size() >= 20000) continue;
                // 3c. Propagate unshadowed inner store indices AND upward selects from base chains
                std::unordered_set<BvValKey, BvValKeyHash> shadowed;
                shadowed.insert(ctx.val_key(st.idx_term));
                std::vector<Term*> skipped_idxs;
                skipped_idxs.push_back(st.idx_term);
                Term* cur = st.base_term;
                for (int hops = 0; hops < 64 && select_apps_.size() < 20000; ++hops) {
                    if (auto bsit = sel_by_rep.find(ctx.opaque_rep(cur)); bsit != sel_by_rep.end()) {
                        for (size_t si : bsit->second) {
                            const SelectEntry se = select_apps_[si];
                            if (!se.arr_term->sort()->equals_sort(st.store_term->sort())) continue;
                            const BvValKey& jk = ctx.val_key(se.idx_term);
                            if (shadowed.count(jk)) continue;
                            if (!ar_keys.insert(jk).second) continue;
                            size_t prev_sel = select_apps_.size();
                            Term* s_up = ctx.get_or_create_select_term(st.store_term, se.idx_term);
                            if (select_apps_.size() > prev_sel) ctx.mark_added();
                            if (!ctx.term_equal_now(s_up, se.sel_term)) {
                                std::vector<AigLit> cl;
                                ctx.explain_opaque_eq(cur, se.arr_term, cl);
                                for (Term* sk : skipped_idxs) cl.push_back(ctx.mk_term_eq_encoded(se.idx_term, sk));
                                cl.push_back(ctx.mk_term_eq_encoded(s_up, se.sel_term));
                                ctx.emit(cl);
                            }
                        }
                    }
                    auto smit = store_idx_map.find(cur);
                    if (smit == store_idx_map.end()) break;
                    const StoreEntry st2 = store_apps_[smit->second];
                    const BvValKey& ik = ctx.val_key(st2.idx_term);
                    if (shadowed.insert(ik).second && ar_keys.insert(ik).second) {
                        size_t prev_sel = select_apps_.size();
                        (void)ctx.get_or_create_select_term(st.store_term, st2.idx_term);
                        if (select_apps_.size() > prev_sel) ctx.mark_added();
                    }
                    skipped_idxs.push_back(st2.idx_term);
                    cur = st2.base_term;
                }
            }
        }
    }

    // 4. Indexed Array read congruence + zero-string idx->val map for O(deg) extensionality
    std::unordered_map<uint32_t, std::unordered_map<BvValKey, BvValKey, BvValKeyHash>> rep_idx_to_val;
    {
        struct SelKey {
            uint32_t ar;
            BvValKey ikey;
            bool operator==(const SelKey& o) const noexcept { return ar == o.ar && ikey == o.ikey; }
        };
        struct SelKeyHash {
            size_t operator()(const SelKey& k) const noexcept {
                return k.ikey.hash() ^ (static_cast<size_t>(k.ar) * 0x9e3779b97f4a7c15ULL);
            }
        };
        std::unordered_map<SelKey, size_t, SelKeyHash> rep_sel;
        rep_sel.reserve(select_apps_.size() * 2 + 1);
        for (size_t si = 0; si < select_apps_.size(); ++si) {
            const SelectEntry se = select_apps_[si];
            uint32_t ar = ctx.opaque_rep(se.arr_term);
            const BvValKey& ikey = ctx.val_key(se.idx_term);
            SelKey key{ar, ikey};
            auto [it, inserted] = rep_sel.try_emplace(key, si);
            if (inserted) {
                rep_idx_to_val[ar].try_emplace(ikey, ctx.val_key(se.sel_term));
                continue;
            }
            const SelectEntry rse = select_apps_[it->second];
            if (!ctx.term_equal_now(se.sel_term, rse.sel_term)) {
                std::vector<AigLit> cl;
                ctx.explain_opaque_eq(se.arr_term, rse.arr_term, cl);
                ctx.add_neq_reason(se.idx_term, rse.idx_term, cl);
                cl.push_back(ctx.mk_term_eq_encoded(se.sel_term, rse.sel_term));
                ctx.emit(cl);
            }
        }

        // 4b. Redundant-store axiom: base[idx] == val => (store base idx val) == base.
        // Needed when (store base idx val) and base are never compared directly via `=`,
        // e.g. when both are passed to a UF or used as indices of an outer array.
        for (const auto& st : store_apps_) {
            if (ctx.opaque_equal(st.store_term, st.base_term)) continue;
            uint32_t rb = ctx.opaque_rep(st.base_term);
            SelKey key{rb, ctx.val_key(st.idx_term)};
            auto it = rep_sel.find(key);
            if (it == rep_sel.end()) continue;
            const SelectEntry rse = select_apps_[it->second];
            if (!ctx.term_equal_now(rse.sel_term, st.val_term)) continue;
            std::vector<AigLit> cl;
            ctx.explain_opaque_eq(rse.arr_term, st.base_term, cl);
            ctx.add_neq_reason(rse.idx_term, st.idx_term, cl);
            ctx.add_neq_reason(rse.sel_term, st.val_term, cl);
            cl.push_back(ctx.mk_term_eq_encoded(st.store_term, st.base_term));
            ctx.emit(cl);
        }
    }

    // 5. Indexed Array extensionality for active disequalities a != b (indexed loop avoids UAF!)
    const auto& oeq_list = ctx.opaque_eq_list();
    const size_t n_oeq = oeq_list.size();
    for (size_t oi = 0; oi < n_oeq; ++oi) {
        const TermPairKey pk = ctx.opaque_eq_list()[oi];
        if (!pk.a->sort()->is_array_sort()) continue;
        AigLit el = ctx.opaque_eq_lit(pk);
        if (ctx.sat_value(el)) continue;
        if (ext_witness_done_.count(pk)) continue;
        uint32_t ra = ctx.opaque_rep(pk.a);
        uint32_t rb = ctx.opaque_rep(pk.b);
        bool witnessed = false;
        auto ia = rep_idx_to_val.find(ra);
        auto ib = rep_idx_to_val.find(rb);
        if (ia != rep_idx_to_val.end() && ib != rep_idx_to_val.end()) {
            const auto& small = (ia->second.size() <= ib->second.size()) ? ia->second : ib->second;
            const auto& large = (ia->second.size() <= ib->second.size()) ? ib->second : ia->second;
            for (const auto& [ikey, v1] : small) {
                if (auto jt = large.find(ikey); jt != large.end() && jt->second != v1) {
                    witnessed = true;
                    break;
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
    }
}

} // namespace helix::bv
