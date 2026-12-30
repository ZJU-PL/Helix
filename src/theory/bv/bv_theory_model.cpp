#include "theory/bv/bv_theory.hpp"
#include "theory/bv/bv_theory_internal.hpp"
#include "logic/model_value_utils.hpp"
#include "logic/pb_utils.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/fp/fp_rewriter.hpp"
#include "theory/fp/fp_value.hpp"

#include <algorithm>
#include <sstream>

namespace helix::bv {

using bv_detail::parse_index_u32;
using bv_detail::unblasted_bv_const_val;

namespace {

BigInt mask_bv(const BigInt& v, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt r;
    mpz_fdiv_r_2exp(r.raw(), v.raw(), static_cast<mp_bitcnt_t>(w));
    return r;
}

BigInt to_signed_bv(const BigInt& u, uint32_t w) {
    if (w == 0) return BigInt(0);
    BigInt half = BigInt::pow2(w - 1);
    return (u >= half) ? (u - BigInt::pow2(w)) : u;
}

} // namespace

namespace {
Term* canonicalize_array_store(Theory& th, FunctionSymbol* sto_f, Term* base_val, Term* idx_val, Term* val_val);
}

void BvTheory::build_model_tables() {
    LetEnv empty;
    model_opaque_vals_.clear();
    model_sls_vals_.clear();
    eval_memo_.clear();
    sls_active_ = false;
    model_uf_tables_.clear();
    model_arr_entries_.clear();
    model_arr_defaults_.clear();
    model_sort_defaults_.clear();
    model_u_ctr_ = 0;

    size_t n_op = opaque_terms_.size();
    std::vector<uint32_t> parent(n_op);
    for (uint32_t i = 0; i < n_op; ++i) parent[i] = i;
    auto uf_find = [&](uint32_t x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    for (const auto& pk : opaque_eq_list_) {
        AigLit el = opaque_eq_cache_.at(pk);
        if (el == AIG_TRUE || enc_->value(el)) {
            uint32_t ra = uf_find(opaque_id_.at(pk.a));
            uint32_t rb = uf_find(opaque_id_.at(pk.b));
            if (ra != rb) parent[ra] = rb;
        }
    }
    // Also merge opaque ITEs with their active branch in the model's union-find so
    // exact/const array propagation and model tables remain consistent when array ITEs
    // omit redundant `ite = branch` clauses from the SAT encoding.
    for (const auto& ie : ite_opaque_apps_) {
        bool cv = enc_->value(ie.cond);
        Term* target = cv ? ie.then_term : ie.else_term;
        auto ia = opaque_id_.find(ie.ite_term);
        auto ib = opaque_id_.find(target);
        if (ia != opaque_id_.end() && ib != opaque_id_.end()) {
            uint32_t ra = uf_find(ia->second);
            uint32_t rb = uf_find(ib->second);
            if (ra != rb) parent[ra] = rb;
        }
    }
    // Group opaque array terms, consts, and selects by array nesting depth so inner arrays
    // (and non-array opaque values at depth 0) are fully built in model_opaque_vals_ before
    // any outer array's default value, index, or selected value is evaluated.
    auto sort_arr_depth = [](auto& self, Sort* s) -> uint32_t {
        Sort* rs = s->real_sort();
        if (!rs->is_array_sort()) return 0;
        uint32_t di = self(self, rs->args()[0]);
        uint32_t de = self(self, rs->args()[1]);
        return 1u + (di > de ? di : de);
    };
    uint32_t max_arr_depth = 0;
    std::unordered_map<uint32_t, std::vector<uint32_t>> arr_terms_by_depth;
    for (uint32_t i = 0; i < n_op; ++i) {
        Term* t = opaque_terms_[i];
        Sort* rs = t->sort()->real_sort();
        if (!rs->is_array_sort()) continue;
        uint32_t d = sort_arr_depth(sort_arr_depth, rs);
        if (d > max_arr_depth) max_arr_depth = d;
        arr_terms_by_depth[d].push_back(i);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> consts_by_depth;
    for (size_t ci = 0; ci < array_solver_.consts().size(); ++ci) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.consts()[ci].const_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        consts_by_depth[d].push_back(ci);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> lambdas_by_depth;
    for (size_t li = 0; li < array_solver_.lambdas().size(); ++li) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.lambdas()[li].lam_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        lambdas_by_depth[d].push_back(li);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> stores_by_depth;
    for (size_t ti = 0; ti < array_solver_.stores().size(); ++ti) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.stores()[ti].store_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        stores_by_depth[d].push_back(ti);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> selects_by_depth;
    for (size_t si = 0; si < array_solver_.selects().size(); ++si) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.selects()[si].arr_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        selects_by_depth[d].push_back(si);
    }
    std::unordered_map<uint32_t, std::vector<size_t>> prop_reads_by_depth;
    for (size_t ri = 0; ri < array_solver_.last_model_reads().size(); ++ri) {
        uint32_t d = sort_arr_depth(sort_arr_depth, array_solver_.last_model_reads()[ri].arr_term->sort());
        if (d > max_arr_depth) max_arr_depth = d;
        prop_reads_by_depth[d].push_back(ri);
    }

    // Depth 0: non-array opaque equivalence classes
    std::unordered_map<uint32_t, Term*> rep_u;
    for (uint32_t i = 0; i < n_op; ++i) {
        Term* t = opaque_terms_[i];
        if (t->sort()->real_sort()->is_array_sort()) continue;
        uint32_t r = uf_find(i);
        if (!rep_u.count(r)) {
            FunctionSymbol* uf = th_.get_or_create_fresh_aux_fun("@bvval_" + std::to_string(model_u_ctr_++), {}, t->sort());
            rep_u[r] = th_.term(uf);
        }
        model_opaque_vals_[t] = rep_u[r];
    }

    // Depths 1..max_arr_depth: build array models strictly bottom-up
    std::unordered_map<uint32_t, Term*> rep_def;
    std::unordered_map<uint32_t, Term*> rep_exact;
    std::unordered_map<uint32_t, std::vector<std::pair<Term*, Term*>>> arr_cls_entries;
    for (uint32_t d = 1; d <= max_arr_depth; ++d) {
        if (auto sit = selects_by_depth.find(d); sit != selects_by_depth.end()) {
            for (size_t si : sit->second) {
                const auto& se = array_solver_.selects()[si];
                uint32_t r = uf_find(opaque_id_.at(se.arr_term));
                arr_cls_entries[r].emplace_back(eval_term_rec(se.idx_term, empty),
                                                eval_term_rec(se.sel_term, empty));
            }
        }
        if (auto rit = prop_reads_by_depth.find(d); rit != prop_reads_by_depth.end()) {
            for (size_t ri : rit->second) {
                const auto& mr = array_solver_.last_model_reads()[ri];
                auto idit = opaque_id_.find(mr.arr_term);
                if (idit == opaque_id_.end()) continue;
                uint32_t r = uf_find(idit->second);
                arr_cls_entries[r].emplace_back(eval_term_rec(mr.idx_term, empty),
                                                eval_term_rec(mr.elem_term, empty));
            }
        }
        std::vector<uint32_t> exact_q;
        if (auto cit = consts_by_depth.find(d); cit != consts_by_depth.end()) {
            for (size_t ci : cit->second) {
                const auto& ce = array_solver_.consts()[ci];
                auto id_it = opaque_id_.find(ce.const_term);
                if (id_it == opaque_id_.end()) continue;
                uint32_t r = uf_find(id_it->second);
                Term* dv = eval_term_rec(ce.val_term, empty);
                rep_def[r] = dv;
                Sort* rs = ce.const_term->sort()->real_sort();
                Term* c_arr = th_.term(th_.get_const_array_fun(rs), dv);
                if (rep_exact.emplace(r, c_arr).second) {
                    exact_q.push_back(r);
                }
            }
        }
        if (auto lit = lambdas_by_depth.find(d); lit != lambdas_by_depth.end()) {
            for (size_t li : lit->second) {
                const auto& le = array_solver_.lambdas()[li];
                auto id_it = opaque_id_.find(le.lam_term);
                if (id_it == opaque_id_.end()) continue;
                uint32_t r = uf_find(id_it->second);
                Sort* rs = le.lam_term->sort()->real_sort();
                if (!rep_def.count(r)) rep_def[r] = default_value(rs->args()[1]);
                Term* lv = eval_term_rec(le.lam_term, empty);
                if (rep_exact.emplace(r, lv).second) {
                    exact_q.push_back(r);
                }
            }
        }
        // Propagate exact array values from const classes bidirectionally across store edges
        // (O(N) BFS):
        //   - forward (base -> store): preserves const default for store-over-const chains
        //   - backward (store -> base): preserves const default for `(= (const d) (store a i v))`
        //     while honoring any sampled select on `a` at overwritten index `i`.
        if (!exact_q.empty()) {
            if (auto st_it = stores_by_depth.find(d); st_it != stores_by_depth.end()) {
                std::unordered_map<uint32_t, std::vector<size_t>> stores_by_base_rep;
                std::unordered_map<uint32_t, std::vector<size_t>> stores_by_store_rep;
                for (size_t ti : st_it->second) {
                    const auto& st = array_solver_.stores()[ti];
                    auto bid = opaque_id_.find(st.base_term);
                    auto sid = opaque_id_.find(st.store_term);
                    if (bid == opaque_id_.end() || sid == opaque_id_.end()) continue;
                    stores_by_base_rep[uf_find(bid->second)].push_back(ti);
                    stores_by_store_rep[uf_find(sid->second)].push_back(ti);
                }
                for (size_t qi = 0; qi < exact_q.size(); ++qi) {
                    uint32_t r_cur = exact_q[qi];
                    Term* cur_v = rep_exact.at(r_cur);
                    Term* cur_def = rep_def.at(r_cur);
                    if (auto out_it = stores_by_base_rep.find(r_cur); out_it != stores_by_base_rep.end()) {
                        for (size_t ti : out_it->second) {
                            const auto& st = array_solver_.stores()[ti];
                            uint32_t r_s = uf_find(opaque_id_.at(st.store_term));
                            if (rep_exact.count(r_s)) continue;
                            Term* iv = eval_term_rec(st.idx_term, empty);
                            Term* ev = eval_term_rec(st.val_term, empty);
                            Sort* rs = st.store_term->sort()->real_sort();
                            Term* next_v = model_values_equal_ext(th_, eval_array_select(cur_v, iv), ev)
                                ? cur_v
                                : canonicalize_array_store(th_, th_.get_store_fun(rs), cur_v, iv, ev);
                            rep_exact.emplace(r_s, next_v);
                            rep_def.emplace(r_s, cur_def);
                            exact_q.push_back(r_s);
                        }
                    }
                    if (auto in_it = stores_by_store_rep.find(r_cur); in_it != stores_by_store_rep.end()) {
                        for (size_t ti : in_it->second) {
                            const auto& st = array_solver_.stores()[ti];
                            uint32_t r_b = uf_find(opaque_id_.at(st.base_term));
                            if (rep_exact.count(r_b)) continue;
                            Term* iv = eval_term_rec(st.idx_term, empty);
                            Term* next_v = cur_v;
                            if (auto ent_it = arr_cls_entries.find(r_b); ent_it != arr_cls_entries.end()) {
                                Sort* rs = st.base_term->sort()->real_sort();
                                for (const auto& [jv, fv] : ent_it->second) {
                                    if (model_values_equal_ext(th_, jv, iv)) {
                                        if (!model_values_equal_ext(th_, eval_array_select(next_v, iv), fv)) {
                                            next_v = canonicalize_array_store(th_, th_.get_store_fun(rs), next_v, iv, fv);
                                        }
                                        break;
                                    }
                                }
                            }
                            rep_exact.emplace(r_b, next_v);
                            rep_def.emplace(r_b, cur_def);
                            exact_q.push_back(r_b);
                        }
                    }
                }
            }
        }
        // Reconcile indices that were overwritten on backward store edges from distinct
        // const/lambda roots (e.g. `store(A, i5, 1) = const(1)`, `store(A2, i5, 0) = const(0)`,
        // and `store(A, 0, 0) = store(A2, ...)`). Neither const root constrains `A[i5]` or
        // `A2[i5]`, yet the active equality forces `A[i5] == A2[i5]`. For each unique store
        // index `iv`, partition exact classes by non-`iv`-writing store edges and align every
        // member of a consistent component to the pinned value (or a single shared value).
        if (rep_exact.size() >= 2) {
            if (auto st_it = stores_by_depth.find(d);
                st_it != stores_by_depth.end() && st_it->second.size() <= 128) {
                std::unordered_map<Sort*, std::vector<std::tuple<uint32_t, uint32_t, Term*, Term*>>> exact_stores_by_sort;
                for (size_t ti : st_it->second) {
                    const auto& st = array_solver_.stores()[ti];
                    auto bid = opaque_id_.find(st.base_term);
                    auto sid = opaque_id_.find(st.store_term);
                    if (bid == opaque_id_.end() || sid == opaque_id_.end()) continue;
                    uint32_t rb = uf_find(bid->second);
                    uint32_t rs_id = uf_find(sid->second);
                    if (!rep_exact.count(rb) || !rep_exact.count(rs_id)) continue;
                    Term* iv = eval_term_rec(st.idx_term, empty);
                    Term* ev = eval_term_rec(st.val_term, empty);
                    exact_stores_by_sort[st.store_term->sort()->real_sort()].emplace_back(rb, rs_id, iv, ev);
                }
                std::unordered_set<uint32_t> root_pinned;
                if (auto cit = consts_by_depth.find(d); cit != consts_by_depth.end()) {
                    for (size_t ci : cit->second) {
                        auto id_it = opaque_id_.find(array_solver_.consts()[ci].const_term);
                        if (id_it != opaque_id_.end()) root_pinned.insert(uf_find(id_it->second));
                    }
                }
                if (auto lit = lambdas_by_depth.find(d); lit != lambdas_by_depth.end()) {
                    for (size_t li : lit->second) {
                        auto id_it = opaque_id_.find(array_solver_.lambdas()[li].lam_term);
                        if (id_it != opaque_id_.end()) root_pinned.insert(uf_find(id_it->second));
                    }
                }
                for (const auto& [rs, exact_stores] : exact_stores_by_sort) {
                    std::vector<Term*> uniq_idxs;
                    for (const auto& [rb, rs_id, iv, ev] : exact_stores) {
                        (void)rb; (void)rs_id; (void)ev;
                        bool seen_iv = false;
                        for (Term* prev : uniq_idxs) {
                            if (model_values_equal_ext(th_, prev, iv)) { seen_iv = true; break; }
                        }
                        if (!seen_iv) uniq_idxs.push_back(iv);
                    }
                    for (Term* iv : uniq_idxs) {
                        std::unordered_map<uint32_t, uint32_t> iv_parent;
                        auto iv_find = [&](uint32_t x) {
                            while (iv_parent[x] != x) {
                                iv_parent[x] = iv_parent[iv_parent[x]];
                                x = iv_parent[x];
                            }
                            return x;
                        };
                        auto ensure_node = [&](uint32_t x) {
                            iv_parent.try_emplace(x, x);
                        };
                        std::unordered_map<uint32_t, Term*> pinned_val;
                        std::unordered_set<uint32_t> bad_comp_roots;
                        auto add_pin = [&](uint32_t r, Term* pv) {
                            ensure_node(r);
                            auto [it, ins] = pinned_val.emplace(r, pv);
                            if (!ins && !model_values_equal_ext(th_, it->second, pv)) {
                                bad_comp_roots.insert(r);
                            }
                        };
                        for (const auto& [rb, rs_id, siv, sev] : exact_stores) {
                            ensure_node(rb);
                            ensure_node(rs_id);
                            if (model_values_equal_ext(th_, siv, iv)) {
                                add_pin(rs_id, sev);
                            } else {
                                uint32_t pa = iv_find(rb);
                                uint32_t pb = iv_find(rs_id);
                                if (pa != pb) iv_parent[pa] = pb;
                            }
                        }
                        std::unordered_map<uint32_t, std::vector<uint32_t>> iv_comps;
                        for (const auto& [r, _] : iv_parent) {
                            iv_comps[iv_find(r)].push_back(r);
                        }
                        for (const auto& [cid, members] : iv_comps) {
                            (void)cid;
                            if (members.size() < 2) continue;
                            bool has_bad = false;
                            bool has_pin = false;
                            Term* target_v = nullptr;
                            for (uint32_t r : members) {
                                if (bad_comp_roots.count(r)) { has_bad = true; break; }
                                if (auto pit = pinned_val.find(r); pit != pinned_val.end()) {
                                    if (!has_pin) { has_pin = true; target_v = pit->second; }
                                    else if (!model_values_equal_ext(th_, target_v, pit->second)) {
                                        has_bad = true; break;
                                    }
                                }
                                if (root_pinned.count(r)) {
                                    Term* rv = eval_array_select(rep_exact.at(r), iv);
                                    if (!has_pin) { has_pin = true; target_v = rv; }
                                    else if (!model_values_equal_ext(th_, target_v, rv)) {
                                        has_bad = true; break;
                                    }
                                }
                                if (auto ent_it = arr_cls_entries.find(r); ent_it != arr_cls_entries.end()) {
                                    for (const auto& [jv, fv] : ent_it->second) {
                                        if (!model_values_equal_ext(th_, jv, iv)) continue;
                                        if (!has_pin) { has_pin = true; target_v = fv; }
                                        else if (!model_values_equal_ext(th_, target_v, fv)) {
                                            has_bad = true; break;
                                        }
                                    }
                                    if (has_bad) break;
                                }
                            }
                            if (has_bad) continue;
                            if (!has_pin) {
                                // Unconstrained across the whole iv-component: pick smallest rep's value.
                                uint32_t pick = members[0];
                                for (uint32_t r : members) {
                                    if (r < pick) pick = r;
                                }
                                target_v = eval_array_select(rep_exact.at(pick), iv);
                            }
                            for (uint32_t r : members) {
                                if (root_pinned.count(r)) continue;
                                Term* cur = rep_exact.at(r);
                                if (!model_values_equal_ext(th_, eval_array_select(cur, iv), target_v)) {
                                    rep_exact[r] = canonicalize_array_store(th_, th_.get_store_fun(rs), cur, iv, target_v);
                                }
                            }
                        }
                    }
                }
            }
        }
        auto tit = arr_terms_by_depth.find(d);
        if (tit == arr_terms_by_depth.end()) continue;
        // First build initial array term per equivalence class `r` at depth d.
        std::unordered_map<uint32_t, Sort*> cls_sort;
        std::unordered_map<uint32_t, Term*> cls_val;
        std::vector<uint32_t> cls_order;
        std::unordered_set<uint32_t> cls_seen;
        for (uint32_t i : tit->second) {
            Term* t = opaque_terms_[i];
            uint32_t r = uf_find(i);
            Sort* rs = t->sort()->real_sort();
            Sort* es = rs->args()[1];
            Term* def = rep_def.count(r) ? rep_def[r] : default_value(es);
            model_arr_defaults_[t] = def;
            auto ent_it = arr_cls_entries.find(r);
            if (ent_it != arr_cls_entries.end()) {
                model_arr_entries_[t] = ent_it->second;
            }
            if (!cls_seen.insert(r).second) continue;
            cls_order.push_back(r);
            cls_sort[r] = rs;
            if (auto ex_it = rep_exact.find(r); ex_it != rep_exact.end()) {
                cls_val[r] = ex_it->second;
                continue;
            }
            Term* arr_v = th_.term(th_.get_const_array_fun(rs), def);
            FunctionSymbol* sto_f = th_.get_store_fun(rs);
            if (ent_it != arr_cls_entries.end()) {
                std::vector<std::pair<Term*, Term*>> kept;
                if (!rs->args()[0]->real_sort()->is_array_sort()) {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_idx;
                    for (const auto& [iv, ev] : ent_it->second) {
                        if (model_values_equal_ext(th_, ev, def) || !seen_idx.insert(iv).second) continue;
                        kept.emplace_back(iv, ev);
                    }
                } else {
                    for (const auto& [iv, ev] : ent_it->second) {
                        if (model_values_equal_ext(th_, ev, def)) continue;
                        bool dup = false;
                        for (const auto& [prev, _] : kept) {
                            if (model_values_equal_ext(th_, prev, iv)) { dup = true; break; }
                        }
                        if (dup) continue;
                        kept.emplace_back(iv, ev);
                    }
                }
                std::sort(kept.begin(), kept.end(), [](const auto& a, const auto& b) {
                    return a.first->id() < b.first->id();
                });
                for (const auto& [k, v] : kept) {
                    arr_v = th_.term(sto_f, std::array<Term*, 3>{arr_v, k, v});
                }
            }
            cls_val[r] = arr_v;
        }

        // Disambiguate colliding non-exact array equivalence classes of the same sort
        // so distinct opaque classes passed to UFs/outer arrays do not collapse onto
        // default `(const 0)`. Exact (const-rooted) classes are fixed first; each
        // non-exact store-connected component is bumped together at a fresh index `k`
        // outside all selects/stores in that component, preserving every array equation.
        auto make_nth_val = [&](auto& self, Sort* s, uint64_t idx) -> Term* {
            Sort* rs = s->real_sort();
            if (rs->is_bool_sort() || rs->is_rm_sort() || rs->is_bitvec_sort() || rs->is_fp_sort()) {
                return make_nth_finite_val(idx, rs);
            }
            if (rs->is_array_sort()) {
                Term* ev = self(self, rs->args()[1], idx);
                return ev ? th_.term(th_.get_const_array_fun(rs), ev) : nullptr;
            }
            return nullptr;
        };
        std::unordered_map<Sort*, std::vector<Term*>> used_vals_by_sort;
        std::unordered_map<Sort*, std::unordered_set<Term*, TermPtrHash, TermPtrEq>> used_ptr_by_sort;
        auto collides_with_used = [&](Sort* rs, Term* cand) -> bool {
            if (used_ptr_by_sort[rs].count(cand)) return true;
            const auto& uv = used_vals_by_sort[rs];
            if (uv.size() <= 64) {
                for (Term* prev : uv) {
                    if (model_values_equal_ext(th_, prev, cand)) return true;
                }
            }
            return false;
        };
        auto record_used = [&](Sort* rs, Term* v) {
            if (used_ptr_by_sort[rs].insert(v).second) {
                used_vals_by_sort[rs].push_back(v);
            }
        };
        for (uint32_t r : cls_order) {
            if (rep_exact.count(r)) {
                record_used(cls_sort[r], cls_val[r]);
            }
        }
        std::unordered_map<uint32_t, uint32_t> comp_parent;
        for (uint32_t r : cls_order) {
            if (!rep_exact.count(r)) comp_parent[r] = r;
        }
        auto comp_find = [&](uint32_t x) {
            while (comp_parent[x] != x) { comp_parent[x] = comp_parent[comp_parent[x]]; x = comp_parent[x]; }
            return x;
        };
        std::vector<std::pair<uint32_t, Term*>> comp_store_idxs;
        if (auto st_it = stores_by_depth.find(d); st_it != stores_by_depth.end()) {
            for (size_t ti : st_it->second) {
                const auto& st = array_solver_.stores()[ti];
                auto bid = opaque_id_.find(st.base_term);
                auto sid = opaque_id_.find(st.store_term);
                if (bid == opaque_id_.end() || sid == opaque_id_.end()) continue;
                uint32_t rb = uf_find(bid->second);
                uint32_t rs_id = uf_find(sid->second);
                if (comp_parent.count(rb) && comp_parent.count(rs_id)) {
                    uint32_t cb = comp_find(rb);
                    uint32_t cs = comp_find(rs_id);
                    if (cb != cs) comp_parent[cb] = cs;
                    comp_store_idxs.emplace_back(rb, eval_term_rec(st.idx_term, empty));
                }
            }
        }
        std::unordered_map<uint32_t, std::vector<uint32_t>> comps;
        std::vector<uint32_t> comp_order;
        for (uint32_t r : cls_order) {
            if (rep_exact.count(r)) continue;
            uint32_t cid = comp_find(r);
            if (!comps.count(cid)) comp_order.push_back(cid);
            comps[cid].push_back(r);
        }
        std::unordered_map<uint32_t, std::vector<Term*>> store_idxs_by_comp;
        for (const auto& [rb, iv] : comp_store_idxs) {
            store_idxs_by_comp[comp_find(rb)].push_back(iv);
        }
        for (uint32_t cid : comp_order) {
            const auto& members = comps[cid];
            if (members.empty()) continue;
            Sort* rs = cls_sort[members[0]];
            bool any_collide = false;
            for (uint32_t r : members) {
                if (collides_with_used(rs, cls_val[r])) { any_collide = true; break; }
            }
            if (any_collide && used_vals_by_sort[rs].size() < 256) {
                std::vector<Term*> blocked;
                for (uint32_t r : members) {
                    if (auto ent_it = arr_cls_entries.find(r); ent_it != arr_cls_entries.end()) {
                        for (const auto& [iv, _] : ent_it->second) blocked.push_back(iv);
                    }
                }
                if (auto sit = store_idxs_by_comp.find(cid); sit != store_idxs_by_comp.end()) {
                    for (Term* iv : sit->second) blocked.push_back(iv);
                }
                auto is_blocked = [&](Term* k) {
                    for (Term* b : blocked) {
                        if (model_values_equal_ext(th_, b, k)) return true;
                    }
                    return false;
                };
                Sort* idx_s = rs->args()[0]->real_sort();
                Sort* elem_s = rs->args()[1]->real_sort();
                FunctionSymbol* sto_f = th_.get_store_fun(rs);
                bool bumped = false;
                for (uint64_t k_i = 0; k_i < 128 && !bumped; ++k_i) {
                    Term* k = make_nth_val(make_nth_val, idx_s, k_i);
                    if (!k) break;
                    if (is_blocked(k)) continue;
                    for (uint64_t v_i = 0; v_i < 16 && !bumped; ++v_i) {
                        Term* va = make_nth_val(make_nth_val, elem_s, v_i);
                        if (!va) break;
                        bool ok = true;
                        for (uint32_t r : members) {
                            if (model_values_equal_ext(th_, eval_array_select(cls_val[r], k), va)) { ok = false; break; }
                            Term* cand = canonicalize_array_store(th_, sto_f, cls_val[r], k, va);
                            if (collides_with_used(rs, cand)) { ok = false; break; }
                        }
                        if (!ok) continue;
                        for (uint32_t r : members) {
                            cls_val[r] = canonicalize_array_store(th_, sto_f, cls_val[r], k, va);
                        }
                        bumped = true;
                    }
                }
            }
            for (uint32_t r : members) {
                record_used(rs, cls_val[r]);
            }
        }
        for (uint32_t i : tit->second) {
            model_opaque_vals_[opaque_terms_[i]] = cls_val[uf_find(i)];
        }
    }
    fun_solver_.build_model_tables(
        [&](Term* p) { return eval_term_rec(p, empty); },
        [&](Term* t) -> Term* {
            Sort* rs = t->sort()->real_sort();
            if (rs->is_bool_sort()) return enc_->value(encode_bool(t, empty)) ? th_.true_term() : th_.false_term();
            if (rs->is_bitvec_sort()) return mk_bv_const(bb_->eval_fast_bv(encode_bv(t, empty), *enc_).to_bigint(), rs->bitvec_width());
            if (rs->is_fp_sort()) return eval_fp_from_sat(t);
            if (rs->is_rm_sort()) return eval_rm_from_sat(t);
            return model_opaque_vals_[t];
        },
        model_uf_tables_);
    eval_memo_.clear();
}

bool BvTheory::resolve_model_collisions() {
    bool added = false;
    auto emit_perm = [&](const std::vector<AigLit>& lits) {
        std::vector<AigLit> canon;
        canon.reserve(lits.size());
        for (AigLit l : lits) {
            if (l == AIG_TRUE) return;
            if (l == AIG_FALSE) continue;
            if (enc_->value3(l) == 1) return;
            canon.push_back(l);
        }
        std::sort(canon.begin(), canon.end());
        canon.erase(std::unique(canon.begin(), canon.end()), canon.end());
        for (size_t i = 0; i + 1 < canon.size(); ++i) {
            if (aig_->mk_not(canon[i]) == canon[i + 1]) return;
        }
        if (!emitted_lemmas_.insert(canon).second) return;
        enc_->assert_or(canon, 0);
        added = true;
    };

    LetEnv empty;
    auto eval_res = [&](Term* t) -> Term* {
        Sort* rs = t->sort()->real_sort();
        if (rs->is_bool_sort()) return enc_->value(encode_bool(t, empty)) ? th_.true_term() : th_.false_term();
        if (rs->is_bitvec_sort()) return mk_bv_const(bb_->eval_fast_bv(encode_bv(t, empty), *enc_).to_bigint(), rs->bitvec_width());
        if (rs->is_fp_sort()) {
            return fp::FpWordBlaster::is_leaf(t) ? eval_fp_from_sat(t) : eval_term_rec(t, empty);
        }
        if (rs->is_rm_sort()) {
            return fp::FpWordBlaster::is_leaf(t) ? eval_rm_from_sat(t) : eval_term_rec(t, empty);
        }
        auto it = model_opaque_vals_.find(t);
        return (it != model_opaque_vals_.end()) ? it->second : eval_term_rec(t, empty);
    };

    // 1. Check UF model tables for any colliding rows with disagreeing outputs.
    //    This closes the completeness gap for UF arguments that are distinct opaque
    //    classes (e.g. commuting stores or finite-domain arrays) without explicit `=`.
    for (const auto& [fn, apps] : fun_solver_.uf_apps()) {
        if (apps.size() < 2) continue;
        auto tbl_it = model_uf_tables_.find(fn);
        if (tbl_it == model_uf_tables_.end() || tbl_it->second.size() != apps.size()) continue;
        const auto& tbl = tbl_it->second;
        const size_t n = apps.size();
        auto handle_pair = [&](size_t i, size_t j) {
            const auto& [av1, rv1] = tbl[i];
            const auto& [av2, rv2] = tbl[j];
            if (model_values_equal_ext(th_, rv1, rv2)) return;
            if (av1.size() != av2.size()) return;
            for (size_t k = 0; k < av1.size(); ++k) {
                if (!model_values_equal_ext(th_, av1[k], av2[k])) return;
            }
            auto p1 = apps[i]->as_app()->parameters();
            auto p2 = apps[j]->as_app()->parameters();
            std::vector<AigLit> cl;
            cl.reserve(p1.size() + 1);
            for (size_t k = 0; k < p1.size(); ++k) {
                if (p1[k] != p2[k]) cl.push_back(mk_term_neq_encoded(p1[k], p2[k]));
            }
            cl.push_back(mk_term_eq_encoded(apps[i], apps[j]));
            emit_perm(cl);
        };
        if (n <= 64) {
            for (size_t i = 0; i < n; ++i) {
                for (size_t j = i + 1; j < n; ++j) handle_pair(i, j);
            }
        } else {
            struct TermVecHash {
                size_t operator()(const std::vector<Term*>& v) const noexcept {
                    size_t h = v.size();
                    for (Term* t : v) h ^= std::hash<const Term*>{}(t) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                    return h;
                }
            };
            std::unordered_map<std::vector<Term*>, size_t, TermVecHash> first_idx;
            first_idx.reserve(n * 2 + 1);
            for (size_t i = 0; i < n; ++i) {
                auto [it, ins] = first_idx.emplace(tbl[i].first, i);
                if (!ins) handle_pair(it->second, i);
            }
        }
    }

    // 2. Check selects and stores indexed by arrays (when an outer array's index sort is an
    //    array sort) for extensional collisions with disagreeing values. Because distinct
    //    opaque classes may collapse onto the same constructed array value without an explicit
    //    equality in the SAT encoding, checking both select and store entries ensures
    //    `select(store(a, k, v), k')` stays consistent whenever `model(k) == model(k')`.
    const auto& sels = array_solver_.selects();
    const auto& stores = array_solver_.stores();
    if (sels.size() + stores.size() >= 2) {
        struct ArrAccessRef { Term* arr; Term* idx; Term* elem; };
        std::unordered_map<Sort*, std::vector<ArrAccessRef>> accs_by_sort;
        for (const auto& se : sels) {
            Sort* ars = se.arr_term->sort()->real_sort();
            if (!ars->args()[0]->real_sort()->is_array_sort()) continue;
            accs_by_sort[ars].push_back({se.arr_term, se.idx_term, se.sel_term});
        }
        for (const auto& st : stores) {
            Sort* ars = st.store_term->sort()->real_sort();
            if (!ars->args()[0]->real_sort()->is_array_sort()) continue;
            accs_by_sort[ars].push_back({st.store_term, st.idx_term, st.val_term});
        }
        for (const auto& [ars, accs] : accs_by_sort) {
            (void)ars;
            const size_t n = accs.size();
            if (n < 2 || n > 128) continue;
            std::vector<Term*> arr_v(n), idx_v(n), elem_v(n);
            for (size_t i = 0; i < n; ++i) {
                arr_v[i] = eval_res(accs[i].arr);
                idx_v[i] = eval_term_rec(accs[i].idx, empty);
                elem_v[i] = eval_res(accs[i].elem);
            }
            for (size_t i = 0; i < n; ++i) {
                for (size_t j = i + 1; j < n; ++j) {
                    if (model_values_equal_ext(th_, elem_v[i], elem_v[j])) continue;
                    if (!model_values_equal_ext(th_, arr_v[i], arr_v[j])) continue;
                    if (!model_values_equal_ext(th_, idx_v[i], idx_v[j])) continue;
                    std::vector<AigLit> cl;
                    if (accs[i].arr != accs[j].arr) cl.push_back(mk_term_neq_encoded(accs[i].arr, accs[j].arr));
                    if (accs[i].idx != accs[j].idx) cl.push_back(mk_term_neq_encoded(accs[i].idx, accs[j].idx));
                    cl.push_back(mk_term_eq_encoded(accs[i].elem, accs[j].elem));
                    emit_perm(cl);
                }
            }
        }
    }
    return added;
}

Term* BvTheory::mk_bv_const(const BigInt& val, uint32_t width) const {
    return th_.bitvec_const(val, width);
}

Term* BvTheory::default_value(Sort* s) {
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return th_.false_term();
    if (rs->is_bitvec_sort()) return th_.bitvec_const(BigInt(0), rs->bitvec_width());
    if (rs->is_fp_sort()) return th_.fp_pos_zero(rs->fp_exp_width(), rs->fp_sig_width());
    if (rs->is_rm_sort()) return th_.rm_const(fp::RoundingMode::RNE);
    if (rs->is_array_sort()) return th_.term(th_.get_const_array_fun(rs), default_value(rs->args()[1]));
    if (auto it = model_sort_defaults_.find(rs); it != model_sort_defaults_.end()) return it->second;
    FunctionSymbol* uf = th_.get_or_create_fresh_aux_fun("@bvdef_" + std::to_string(model_u_ctr_++), {}, rs);
    Term* def = th_.term(uf);
    model_sort_defaults_[rs] = def;
    return def;
}

Term* BvTheory::eval_uf(FunctionSymbol* fn, const std::vector<Term*>& args) {
    if (auto it = model_uf_tables_.find(fn); it != model_uf_tables_.end()) {
        for (const auto& [targs, rv] : it->second) {
            if (targs.size() != args.size()) continue;
            bool match = true;
            for (size_t i = 0; i < args.size(); ++i) {
                if (!model_values_equal_ext(th_, targs[i], args[i])) { match = false; break; }
            }
            if (match) return rv;
        }
    }
    if (args.empty()) {
        Sort* rs = fn->return_sort()->real_sort();
        if (rs->is_bitvec_sort() && rs->bitvec_width() >= 32) {
            uint32_t w = rs->bitvec_width();
            return mk_bv_const(BigInt(unblasted_bv_const_val(fn, w)), w);
        }
    }
    return default_value(fn->return_sort());
}

namespace {

Term* canonicalize_array_store(Theory& th, FunctionSymbol* sto_f, Term* base_val, Term* idx_val, Term* val_val) {
    Term* base = nullptr;
    std::vector<std::pair<Term*, Term*>> entries;
    static const ValueEqCallbacks kEmpty;
    bool verifiable = true;
    unwrap_array_model_val(th, base_val, base, entries, kEmpty, verifiable);
    bool updated = false;
    for (auto& e : entries) {
        if (model_values_equal_ext(th, e.first, idx_val)) {
            e.second = val_val;
            updated = true;
            break;
        }
    }
    if (!updated) entries.emplace_back(idx_val, val_val);

    Term* def_val = nullptr;
    bool is_const = is_const_array_term(base, def_val);

    std::vector<std::pair<Term*, Term*>> kept;
    kept.reserve(entries.size());
    for (const auto& e : entries) {
        if (is_const && model_values_equal_ext(th, e.second, def_val)) continue;
        kept.push_back(e);
    }
    std::sort(kept.begin(), kept.end(), [](const auto& a, const auto& b) {
        return a.first->id() < b.first->id();
    });
    Term* res = base;
    for (const auto& [k, v] : kept) {
        res = th.term(sto_f, std::array<Term*, 3>{res, k, v});
    }
    return res;
}

} // namespace

Term* BvTheory::eval_array_select(Term* arr_val, Term* idx_val) {
    while (arr_val && arr_val->is_annotated()) arr_val = arr_val->as_annot()->subterm();
    while (arr_val && arr_val->is_application()) {
        auto* app = arr_val->as_app();
        std::string_view fn = app->function()->name();
        if (fn == smtlib::STORE && app->num_params() == 3) {
            if (model_values_equal_ext(th_, app->param(1), idx_val)) return app->param(2);
            arr_val = app->param(0);
            while (arr_val && arr_val->is_annotated()) arr_val = arr_val->as_annot()->subterm();
        } else if (fn == smtlib::CONST_SYM && app->num_params() == 1) {
            return app->param(0);
        } else break;
    }
    if (arr_val && arr_val->is_lambda()) {
        auto* lm = arr_val->as_lambda();
        if (lm->variables().size() == 1) {
            LetEnv lenv;
            lenv[lm->variables()[0]] = idx_val;
            return eval_term_rec(lm->subterm(), lenv);
        }
    }
    return default_value(arr_val->sort()->real_sort()->args()[1]);
}

Term* BvTheory::eval_term_rec(Term* t, const LetEnv& env) {
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t == th_.true_term() || t == th_.false_term() || t->is_constant()) return t;
    const bool is_zero_app = t->is_application() && t->as_app()->num_params() == 0;
    const bool can_memo = env.empty() || is_zero_app || t->free_vars().empty();
    if (can_memo) {
        if (auto mit = eval_memo_.find(t); mit != eval_memo_.end()) return mit->second;
    }
    Term* res = eval_term_rec_uncached(t, env);
    if (can_memo) eval_memo_[t] = res;
    return res;
}

Term* BvTheory::eval_term_rec_uncached(Term* t, const LetEnv& env) {
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t == th_.true_term() || t == th_.false_term() || t->is_constant() || Theory::is_rm_const(t)) return t;
    if (t->is_variable()) {
        if (auto it = env.find(t->as_var()); it != env.end()) return eval_term_rec(it->second, env);
        return default_value(t->sort());
    }
    if (t->is_let()) {
        auto* lt = t->as_let();
        LetEnv nenv = env;
        for (size_t i = 0; i < lt->variables().size(); ++i) {
            Term* lv = lt->values()[i];
            if (lv && lv->sort()->real_sort()->is_numeric_sort()) {
                Rational rat;
                if (fp::eval_const_rational(lv, rat, env)) {
                    nenv[lt->variables()[i]] = th_.constant(rat, lv->sort()->real_sort());
                    continue;
                }
            }
            nenv[lt->variables()[i]] = eval_term_rec(lv, env);
        }
        return eval_term_rec(lt->subterm(), nenv);
    }
    if (t->is_lambda()) {
        auto* lm = t->as_lambda();
        LetEnv filtered = env;
        for (TermVariable* v : lm->variables()) filtered.erase(v);
        Term* body = filtered.empty() ? lm->subterm() : substitute_term(th_, lm->subterm(), filtered);
        Term* ev_body = transform_term(th_, body, [&](Term* u) -> Term* {
            if (!u || u->is_constant() || u->is_variable() || u->is_lambda() || u->is_quantified()) return u;
            if (!u->free_vars().empty()) return u;
            if (u->is_application() && u->as_app()->num_params() == 0 &&
                u->as_app()->function()->is_uninterpreted()) {
                return eval_term_rec(u, LetEnv{});
            }
            return u;
        });
        if (ev_body && ev_body != lm->subterm()) return th_.lambda(lm->variables(), ev_body);
        return t;
    }
    const bool is_zero_app = t->is_application() && t->as_app()->num_params() == 0;
    if (env.empty() || is_zero_app || t->free_vars().empty()) {
        if (auto sit = subst_map_.find(t); sit != subst_map_.end()) {
            Term* cur = sit->second;
            int guard = 0;
            while (guard++ < 64) {
                auto it2 = subst_map_.find(cur);
                if (it2 == subst_map_.end()) break;
                cur = it2->second;
            }
            return eval_term_rec(cur, env);
        }
        if (sls_active_) {
            if (auto it = model_sls_vals_.find(t); it != model_sls_vals_.end()) return it->second;
        } else {
            if (auto it = bool_cache_.find(t); it != bool_cache_.end()) return enc_->value(it->second) ? th_.true_term() : th_.false_term();
            Term* rep = bv_merge_.find(t);
            if (rep && rep != t) return eval_term_rec(rep, env);
            if (auto it = bv_cache_.find(t); it != bv_cache_.end()) return mk_bv_const(bb_->eval_bits(it->second, *enc_), t->sort()->bitvec_width());
            Sort* trs = t->sort()->real_sort();
            if (trs->is_fp_sort() && fp::FpWordBlaster::is_leaf(t) &&
                word_blaster_.try_get_unpacked(t) != nullptr) {
                return eval_fp_from_sat(t);
            }
            if (trs->is_rm_sort() && fp::FpWordBlaster::is_leaf(t) &&
                word_blaster_.try_get_rm(t) != nullptr) {
                return eval_rm_from_sat(t);
            }
            // Always evaluate compound `store`, `const`, and `ite` terms structurally from
            // their children rather than reading a partial/stale entry from model_opaque_vals_.
            bool is_structural = t->is_application() &&
                                 !t->as_app()->function()->is_uninterpreted() &&
                                 (t->as_app()->function()->name() == smtlib::STORE ||
                                  t->as_app()->function()->name() == smtlib::CONST_SYM ||
                                  t->as_app()->function()->name() == smtlib::ITE);
            if (!is_structural) {
                if (auto it = model_opaque_vals_.find(t); it != model_opaque_vals_.end()) return it->second;
            }
        }
    }
    if (!t->is_application()) return default_value(t->sort());
    auto* app = t->as_app();
    FunctionSymbol* fn = app->function();
    std::string_view name = fn->name();
    auto ps = app->parameters();

    // Uninterpreted user symbols (even if sharing a built-in name like `bvadd` or `and`)
    // must be evaluated via UF/default lookup before matching built-in operator names.
    if (fn->is_uninterpreted() && !fn->is_constructor() && !fn->is_selector() && !fn->is_tester()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(eval_term_rec(p, env));
        return eval_uf(fn, av);
    }

    if (name == smtlib::NOT && ps.size() == 1) return eval_term_rec(ps[0], env) == th_.true_term() ? th_.false_term() : th_.true_term();
    if (name == smtlib::AND) { for (Term* p : ps) if (eval_term_rec(p, env) != th_.true_term()) return th_.false_term(); return th_.true_term(); }
    if (name == smtlib::OR)  { for (Term* p : ps) if (eval_term_rec(p, env) == th_.true_term()) return th_.true_term(); return th_.false_term(); }
    if (name == smtlib::IMPLIES && ps.size() >= 2) {
        bool v = eval_term_rec(ps.back(), env) == th_.true_term();
        for (int i = static_cast<int>(ps.size()) - 2; i >= 0; --i) v = (eval_term_rec(ps[i], env) != th_.true_term()) || v;
        return v ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::XOR && ps.size() >= 2) {
        bool v = eval_term_rec(ps[0], env) == th_.true_term();
        for (size_t i = 1; i < ps.size(); ++i) v = v != (eval_term_rec(ps[i], env) == th_.true_term());
        return v ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::ITE && ps.size() == 3) {
        return eval_term_rec(ps[0], env) == th_.true_term() ? eval_term_rec(ps[1], env) : eval_term_rec(ps[2], env);
    }
    auto make_eq_cb = [&]() -> ValueEqCallbacks {
        ValueEqCallbacks eq_cb;
        eq_cb.uninterp_universe = [this](Sort* us) {
            std::vector<Term*> u_vals;
            auto add_u = [&](Term* v) {
                if (!v || !v->sort() || !v->sort()->real_sort()->equals_sort(us)) return;
                for (Term* prev : u_vals) {
                    if (prev == v) return;
                }
                u_vals.push_back(v);
            };
            for (const auto& [kt, vt] : model_opaque_vals_) {
                if (kt && kt->sort() && kt->sort()->real_sort()->equals_sort(us)) add_u(vt);
            }
            if (auto dit = model_sort_defaults_.find(us); dit != model_sort_defaults_.end()) {
                add_u(dit->second);
            }
            return u_vals;
        };
        return eq_cb;
    };
    if (name == smtlib::EQUALS && ps.size() >= 2) {
        ValueEqCallbacks eq_cb = make_eq_cb();
        Term* first = eval_term_rec(ps[0], env);
        for (size_t i = 1; i < ps.size(); ++i) {
            Term* nxt = eval_term_rec(ps[i], env);
            bool eq_ok = true;
            if (!model_values_equal_ext(th_, first, nxt, eq_cb, eq_ok)) {
                if (first->is_lambda() && nxt->is_lambda() &&
                    rewriter_.rewrite(first, subst_map_) == rewriter_.rewrite(nxt, subst_map_)) {
                    first = nxt;
                    continue;
                }
                return th_.false_term();
            }
            first = nxt;
        }
        return th_.true_term();
    }
    if (name == smtlib::DISTINCT && ps.size() >= 2) {
        ValueEqCallbacks eq_cb = make_eq_cb();
        std::vector<Term*> vals;
        for (Term* p : ps) vals.push_back(eval_term_rec(p, env));
        for (size_t i = 0; i < vals.size(); ++i) {
            for (size_t j = i + 1; j < vals.size(); ++j) {
                bool eq_ok = true;
                if (model_values_equal_ext(th_, vals[i], vals[j], eq_cb, eq_ok)) return th_.false_term();
            }
        }
        return th_.true_term();
    }
    if (pb::is_pb_op(name)) {
        std::vector<uint8_t> vals;
        vals.reserve(ps.size());
        for (Term* p : ps) vals.push_back(eval_term_rec(p, env) == th_.true_term() ? 1u : 0u);
        return pb::eval_pb(name, fn->indices(), vals) ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::SELECT && ps.size() == 2) return eval_array_select(eval_term_rec(ps[0], env), eval_term_rec(ps[1], env));
    if (name == smtlib::STORE && ps.size() == 3) {
        return canonicalize_array_store(th_, fn, eval_term_rec(ps[0], env),
                                        eval_term_rec(ps[1], env), eval_term_rec(ps[2], env));
    }
    if (name == smtlib::CONST_SYM && ps.size() == 1) return th_.term(fn, eval_term_rec(ps[0], env));
    if ((name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT || name == "bv2int") && ps.size() == 1 &&
        ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_term_rec(ps[0], env);
        if (v && v->is_constant()) return th_.numeral(v->as_const()->rational().numerator(), th_.int_sort());
    }
    if (name == smtlib::SBV_TO_INT && ps.size() == 1 &&
        ps[0]->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_term_rec(ps[0], env);
        if (v && v->is_constant()) {
            uint32_t pw = ps[0]->sort()->real_sort()->bitvec_width();
            return th_.numeral(to_signed_bv(v->as_const()->rational().numerator(), pw), th_.int_sort());
        }
    }
    if ((name == smtlib::NAT2BV || name == smtlib::INT_TO_BV || name == "int2bv") && ps.size() == 1 &&
        t->sort()->real_sort()->is_bitvec_sort()) {
        Term* v = eval_term_rec(ps[0], env);
        if (v && v->is_constant()) {
            return mk_bv_const(v->as_const()->rational().numerator(), t->sort()->real_sort()->bitvec_width());
        }
    }
    if (fn->is_intern() && fp::is_fp_operator_name(name)) {
        auto eval_fp_v = [&](Term* p) -> fp::FpValue {
            Term* v = eval_term_rec(p, env);
            fp::FpValue out(2, 2, BigInt::zero());
            if (fp::get_fp_constant(v, out)) return out;
            const Sort* s = p->sort()->real_sort();
            return fp::FpValue::pos_zero(s->fp_exp_width(), s->fp_sig_width());
        };
        auto eval_rm_v = [&](Term* p) -> fp::RoundingMode {
            Term* v = eval_term_rec(p, env);
            fp::RoundingMode out = fp::RoundingMode::RNE;
            Theory::is_rm_const(v, &out);
            return out;
        };
        if (name == smtlib::FP && ps.size() == 3) {
            BigInt s_v = eval_term_rec(ps[0], env)->as_const()->as_bigint();
            BigInt e_v = eval_term_rec(ps[1], env)->as_const()->as_bigint();
            BigInt m_v = eval_term_rec(ps[2], env)->as_const()->as_bigint();
            uint32_t eb = ps[1]->sort()->bitvec_width();
            uint32_t mw = ps[2]->sort()->bitvec_width();
            return fp::mk_fp_constant(th_, fp::FpValue::from_components(!s_v.is_zero(), eb, e_v, mw, m_v));
        }
        if (name == smtlib::FP_ABS && ps.size() == 1) return fp::mk_fp_constant(th_, eval_fp_v(ps[0]).fp_abs());
        if (name == smtlib::FP_NEG && ps.size() == 1) return fp::mk_fp_constant(th_, eval_fp_v(ps[0]).fp_neg());
        if (name == smtlib::FP_IS_NORMAL && ps.size() == 1) return eval_fp_v(ps[0]).is_normal() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_SUBNORMAL && ps.size() == 1) return eval_fp_v(ps[0]).is_subnormal() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_ZERO && ps.size() == 1) return eval_fp_v(ps[0]).is_zero() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_INFINITE && ps.size() == 1) return eval_fp_v(ps[0]).is_inf() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_NAN && ps.size() == 1) return eval_fp_v(ps[0]).is_nan() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_NEGATIVE && ps.size() == 1) return eval_fp_v(ps[0]).is_neg() ? th_.true_term() : th_.false_term();
        if (name == smtlib::FP_IS_POSITIVE && ps.size() == 1) return eval_fp_v(ps[0]).is_pos() ? th_.true_term() : th_.false_term();
        if ((name == smtlib::FP_LEQ || name == smtlib::FP_LT || name == smtlib::FP_GEQ ||
             name == smtlib::FP_GT || name == smtlib::FP_EQ) && ps.size() >= 2) {
            fp::FpValue prev = eval_fp_v(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) {
                fp::FpValue cur = eval_fp_v(ps[i]);
                bool ok = false;
                if (name == smtlib::FP_LEQ) ok = prev.fp_leq(cur);
                else if (name == smtlib::FP_LT) ok = prev.fp_lt(cur);
                else if (name == smtlib::FP_GEQ) ok = prev.fp_geq(cur);
                else if (name == smtlib::FP_GT) ok = prev.fp_gt(cur);
                else ok = prev.fp_eq(cur);
                if (!ok) return th_.false_term();
                prev = cur;
            }
            return th_.true_term();
        }
        if ((name == smtlib::FP_MIN || name == smtlib::FP_MAX) && ps.size() == 2) {
            bool is_min = (name == smtlib::FP_MIN);
            fp::FpValue fa = eval_fp_v(ps[0]);
            fp::FpValue fb = eval_fp_v(ps[1]);
            if (fp::FpValue::is_min_max_unspecified(fa, fb)) {
                if (FunctionSymbol* uf = word_blaster_.lookup_min_max_uf(is_min, fa.eb(), fa.sb())) {
                    Term* pa = mk_bv_const(fa.as_ieee_bv(), fa.ieee_bv_width());
                    Term* pb = mk_bv_const(fb.as_ieee_bv(), fb.ieee_bv_width());
                    Term* z = eval_uf(uf, {pa, pb});
                    bool zbit = z && z->is_constant() && !z->as_const()->as_bigint().is_zero();
                    // SymFPU compare.h: min returns (z ? left : right), max returns (z ? right : left)
                    if (is_min) return fp::mk_fp_constant(th_, zbit ? fa : fb);
                    return fp::mk_fp_constant(th_, zbit ? fb : fa);
                }
            }
            return fp::mk_fp_constant(th_, is_min ? fa.fp_min(fb) : fa.fp_max(fb));
        }
        if (name == smtlib::FP_ADD && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_add(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_SUB && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_sub(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_MUL && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_mul(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_DIV && ps.size() == 3) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_div(eval_rm_v(ps[0]), eval_fp_v(ps[2])));
        if (name == smtlib::FP_FMA && ps.size() == 4) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_fma(eval_rm_v(ps[0]), eval_fp_v(ps[2]), eval_fp_v(ps[3])));
        if (name == smtlib::FP_SQRT && ps.size() == 2) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_sqrt(eval_rm_v(ps[0])));
        if (name == smtlib::FP_RTI && ps.size() == 2) return fp::mk_fp_constant(th_, eval_fp_v(ps[1]).fp_rti(eval_rm_v(ps[0])));
        if (name == smtlib::FP_REM && ps.size() == 2) return fp::mk_fp_constant(th_, eval_fp_v(ps[0]).fp_rem(eval_fp_v(ps[1])));
        if (name == smtlib::TO_FP) {
            const Sort* ret = t->sort()->real_sort();
            uint32_t eb = ret->fp_exp_width();
            uint32_t sb = ret->fp_sig_width();
            if (ps.size() == 1 && ps[0]->sort()->real_sort()->is_bitvec_sort()) {
                BigInt bv = eval_term_rec(ps[0], env)->as_const()->as_bigint();
                return fp::mk_fp_constant(th_, fp::FpValue(eb, sb, bv));
            }
            if (ps.size() == 2) {
                fp::RoundingMode rm = eval_rm_v(ps[0]);
                const Sort* s1 = ps[1]->sort()->real_sort();
                if (s1->is_fp_sort()) return fp::mk_fp_constant(th_, fp::FpValue::from_fp(eb, sb, rm, eval_fp_v(ps[1])));
                if (s1->is_bitvec_sort()) {
                    BigInt bv = eval_term_rec(ps[1], env)->as_const()->as_bigint();
                    return fp::mk_fp_constant(th_, fp::FpValue::from_sbv(eb, sb, rm, bv, s1->bitvec_width()));
                }
                if (s1->is_real_sort() || s1->is_int_sort()) {
                    Rational rat;
                    if (fp::eval_const_rational(ps[1], rat, env)) {
                        return fp::mk_fp_constant(th_, fp::FpValue::from_rational(eb, sb, rm, rat));
                    }
                }
            }
        }
        if (name == smtlib::TO_FP_UNSIGNED && ps.size() == 2) {
            const Sort* ret = t->sort()->real_sort();
            fp::RoundingMode rm = eval_rm_v(ps[0]);
            BigInt bv = eval_term_rec(ps[1], env)->as_const()->as_bigint();
            return fp::mk_fp_constant(th_, fp::FpValue::from_ubv(
                ret->fp_exp_width(), ret->fp_sig_width(), rm, bv, ps[1]->sort()->real_sort()->bitvec_width()));
        }
        if ((name == smtlib::FP_TO_SBV || name == smtlib::FP_TO_UBV) && ps.size() == 2) {
            bool is_signed = (name == smtlib::FP_TO_SBV);
            uint32_t bv_w = t->sort()->real_sort()->bitvec_width();
            fp::RoundingMode rm = eval_rm_v(ps[0]);
            fp::FpValue fa = eval_fp_v(ps[1]);
            if (auto res = fa.to_bv(rm, bv_w, is_signed); res.has_value()) {
                return mk_bv_const(*res, bv_w);
            }
            if (FunctionSymbol* uf = word_blaster_.lookup_sbv_ubv_uf(is_signed, fa.eb(), fa.sb(), bv_w)) {
                Term* rm_bv = mk_bv_const(BigInt(static_cast<uint64_t>(rm)), fp::RM_BV_SIZE);
                Term* fp_bv = mk_bv_const(fa.as_ieee_bv(), fa.ieee_bv_width());
                return eval_uf(uf, {rm_bv, fp_bv});
            }
            return default_value(t->sort());
        }
        if (name == smtlib::FP_TO_REAL && ps.size() == 1) {
            fp::FpValue fa = eval_fp_v(ps[0]);
            if (auto q = fa.to_rational(); q.has_value() && th_.real_sort()) {
                return th_.constant(*q, th_.real_sort());
            }
        }
    }
    if (t->sort()->is_bitvec_sort() && !ps.empty()) {
        uint32_t w = t->sort()->bitvec_width();
        auto bv_val = [&](Term* p) { return eval_term_rec(p, env)->as_const()->rational().numerator(); };
        BigInt mod = BigInt::pow2(w);
        if (name == smtlib::BVNOT) return mk_bv_const((mod - BigInt(1)) - bv_val(ps[0]), w);
        if (name == smtlib::BVNEG) return mk_bv_const(mod - bv_val(ps[0]), w);
        if (name == smtlib::BVAND) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r & bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVOR)  { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r | bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVXOR) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r ^ bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVNAND) return mk_bv_const((mod - BigInt(1)) - (bv_val(ps[0]) & bv_val(ps[1])), w);
        if (name == smtlib::BVNOR)  return mk_bv_const((mod - BigInt(1)) - (bv_val(ps[0]) | bv_val(ps[1])), w);
        if (name == smtlib::BVXNOR) return mk_bv_const((mod - BigInt(1)) - (bv_val(ps[0]) ^ bv_val(ps[1])), w);
        if (name == smtlib::BVCOMP) return mk_bv_const(bv_val(ps[0]) == bv_val(ps[1]) ? BigInt(1) : BigInt(0), 1);
        if (name == smtlib::BVADD) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r + bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVSUB) return mk_bv_const(bv_val(ps[0]) - bv_val(ps[1]), w);
        if (name == smtlib::BVMUL) { BigInt r = bv_val(ps[0]); for (size_t i = 1; i < ps.size(); ++i) r = r * bv_val(ps[i]); return mk_bv_const(r, w); }
        if (name == smtlib::BVUDIV) { BigInt b = bv_val(ps[1]); return mk_bv_const(b.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(bv_val(ps[0]), b), w); }
        if (name == smtlib::BVUREM) { BigInt b = bv_val(ps[1]); return mk_bv_const(b.is_zero() ? bv_val(ps[0]) : BigInt::smt_mod(bv_val(ps[0]), b), w); }
        if (name == smtlib::BVSDIV) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? (mod - BigInt(1)) : BigInt::smt_div(aa, ab);
            return mk_bv_const(sa == sb ? u : (mod - u), w);
        }
        if (name == smtlib::BVSREM) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            return mk_bv_const(sa ? (mod - u) : u, w);
        }
        if (name == smtlib::BVSMOD) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool sa = a >= BigInt::pow2(w - 1), sb = b >= BigInt::pow2(w - 1);
            BigInt aa = sa ? (mod - a) : a, ab = sb ? (mod - b) : b;
            BigInt u = ab.is_zero() ? aa : BigInt::smt_mod(aa, ab);
            if (u.is_zero()) return mk_bv_const(BigInt(0), w);
            if (!sa && !sb) return mk_bv_const(u, w);
            if (sa && !sb) return mk_bv_const((mod - u) + b, w);
            if (!sa && sb) return mk_bv_const(u + b, w);
            return mk_bv_const(mod - u, w);
        }
        if (name == smtlib::BVSHL) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            if (b >= BigInt(w)) return mk_bv_const(BigInt(0), w);
            return mk_bv_const(a * BigInt::pow2(static_cast<uint32_t>(b.to_u64())), w);
        }
        if (name == smtlib::BVLSHR) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            if (b >= BigInt(w)) return mk_bv_const(BigInt(0), w);
            return mk_bv_const(BigInt::smt_div(a, BigInt::pow2(static_cast<uint32_t>(b.to_u64()))), w);
        }
        if (name == smtlib::BVASHR) {
            BigInt a = bv_val(ps[0]), b = bv_val(ps[1]);
            bool neg = a >= BigInt::pow2(w - 1);
            if (b >= BigInt(w)) return mk_bv_const(neg ? (mod - BigInt(1)) : BigInt(0), w);
            uint32_t sh = static_cast<uint32_t>(b.to_u64());
            if (sh == 0) return mk_bv_const(a, w);
            BigInt q = BigInt::smt_div(a, BigInt::pow2(sh));
            return mk_bv_const(neg ? (mod - BigInt::pow2(w - sh) + q) : q, w);
        }
        if (name == smtlib::CONCAT) {
            BigInt r = bv_val(ps[0]);
            for (size_t i = 1; i < ps.size(); ++i) r = (r * BigInt::pow2(ps[i]->sort()->bitvec_width())) + bv_val(ps[i]);
            return mk_bv_const(r, w);
        }
        if (name == smtlib::EXTRACT) {
            uint32_t hi = parse_index_u32(fn->indices()[0]), lo = parse_index_u32(fn->indices()[1]);
            return mk_bv_const(BigInt::smt_div(bv_val(ps[0]), BigInt::pow2(lo)), hi - lo + 1);
        }
        if (name == smtlib::ZERO_EXTEND) return mk_bv_const(bv_val(ps[0]), w);
        if (name == smtlib::SIGN_EXTEND) return mk_bv_const(to_signed_bv(bv_val(ps[0]), ps[0]->sort()->bitvec_width()), w);
        if (name == smtlib::REPEAT) {
            uint32_t k = parse_index_u32(fn->indices()[0]), pw = ps[0]->sort()->bitvec_width();
            BigInt inner = bv_val(ps[0]), r = inner;
            for (uint32_t i = 1; i < k; ++i) r = r * BigInt::pow2(pw) + inner;
            return mk_bv_const(r, w);
        }
        if (name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) {
            uint32_t k = parse_index_u32(fn->indices()[0]) % w;
            BigInt a = bv_val(ps[0]);
            if (name == smtlib::ROTATE_RIGHT) k = (w - k) % w;
            return mk_bv_const(mask_bv(a * BigInt::pow2(k), w) + BigInt::smt_div(a, BigInt::pow2(w - k)), w);
        }
    }
    if ((name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT || name == smtlib::BVUGE ||
         name == smtlib::BVSLT || name == smtlib::BVSLE || name == smtlib::BVSGT || name == smtlib::BVSGE) &&
        ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        BigInt a = eval_term_rec(ps[0], env)->as_const()->rational().numerator();
        BigInt b = eval_term_rec(ps[1], env)->as_const()->rational().numerator();
        bool r = false;
        if (name == smtlib::BVULT) r = a < b;
        else if (name == smtlib::BVULE) r = a <= b;
        else if (name == smtlib::BVUGT) r = a > b;
        else if (name == smtlib::BVUGE) r = a >= b;
        else {
            BigInt sa = to_signed_bv(a, pw), sb = to_signed_bv(b, pw);
            if (name == smtlib::BVSLT) r = sa < sb;
            else if (name == smtlib::BVSLE) r = sa <= sb;
            else if (name == smtlib::BVSGT) r = sa > sb;
            else r = sa >= sb;
        }
        return r ? th_.true_term() : th_.false_term();
    }
    if (name == smtlib::BVNEGO && ps.size() == 1) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        BigInt a = eval_term_rec(ps[0], env)->as_const()->rational().numerator();
        return (a == BigInt::pow2(pw - 1)) ? th_.true_term() : th_.false_term();
    }
    if ((name == smtlib::BVUADDO || name == smtlib::BVSADDO || name == smtlib::BVUSUBO ||
         name == smtlib::BVSSUBO || name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
         name == smtlib::BVSDIVO) && ps.size() == 2) {
        uint32_t pw = ps[0]->sort()->bitvec_width();
        BigInt mod = BigInt::pow2(pw);
        BigInt max_s = BigInt::pow2(pw - 1) - BigInt(1);
        BigInt min_s = -BigInt::pow2(pw - 1);
        BigInt va = eval_term_rec(ps[0], env)->as_const()->rational().numerator();
        BigInt vb = eval_term_rec(ps[1], env)->as_const()->rational().numerator();
        BigInt sa = to_signed_bv(va, pw), sb = to_signed_bv(vb, pw);
        bool r = false;
        if (name == smtlib::BVUADDO) r = (va + vb) >= mod;
        else if (name == smtlib::BVSADDO) { BigInt s = sa + sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUSUBO) r = va < vb;
        else if (name == smtlib::BVSSUBO) { BigInt s = sa - sb; r = s > max_s || s < min_s; }
        else if (name == smtlib::BVUMULO) r = (va * vb) >= mod;
        else if (name == smtlib::BVSMULO) { BigInt p = sa * sb; r = p > max_s || p < min_s; }
        else r = (va == BigInt::pow2(pw - 1) && vb == mod - BigInt(1));
        return r ? th_.true_term() : th_.false_term();
    }
    if (fn->is_uninterpreted()) {
        std::vector<Term*> av;
        av.reserve(ps.size());
        for (Term* p : ps) av.push_back(eval_term_rec(p, env));
        return eval_uf(fn, av);
    }
    return default_value(t->sort());
}

Term* BvTheory::evaluate(Term* term) {
    LetEnv empty;
    return eval_term_rec(expand_definitions(th_, term), empty);
}

bool BvTheory::check_assertions(std::span<Term* const> assertions, std::string& out_error) {
    for (Term* a : assertions) {
        if (evaluate(a) != th_.true_term()) {
            out_error = "BV model check failed on assertion: " + a->to_string();
            return false;
        }
    }
    return true;
}

std::string BvTheory::format_model(std::span<Term* const>) {
    auto quote_sym = [](std::string_view s) -> std::string {
        bool need_quote = s.empty();
        for (unsigned char c : s) {
            if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c >= '0' && c <= '9') || c == '_' || c == '-' ||
                  c == '+' || c == '*' || c == '/' || c == '%' ||
                  c == '?' || c == '!' || c == '.' || c == '$' ||
                  c == '~' || c == '&' || c == '^' || c == '<' ||
                  c == '>' || c == '=' || c == '@')) {
                need_quote = true;
                break;
            }
        }
        if (!need_quote) return std::string(s);
        std::string out;
        out.reserve(s.size() + 2);
        out.push_back('|');
        out.append(s);
        out.push_back('|');
        return out;
    };
    std::ostringstream os;
    os << "(\n";
    std::unordered_set<FunctionSymbol*> emitted_funs;
    auto emit_fun = [&](FunctionSymbol* fn) {
        if (!fn || !emitted_funs.insert(fn).second) return;
        if (fn->num_params() == 0) {
            Term* c = th_.term(fn);
            Term* val = evaluate(c);
            os << "  (define-fun " << quote_sym(fn->name()) << " () " << fn->return_sort()->to_string()
               << " " << val->to_string() << ")\n";
            return;
        }
        os << "  (define-fun " << quote_sym(fn->name()) << " (";
        for (size_t i = 0; i < fn->num_params(); ++i) {
            if (i > 0) os << " ";
            os << "(x!" << i << " " << fn->param_sorts()[i]->to_string() << ")";
        }
        os << ") " << fn->return_sort()->to_string() << "\n    ";
        Term* def = default_value(fn->return_sort());
        size_t closes = 0;
        if (auto it = model_uf_tables_.find(fn); it != model_uf_tables_.end()) {
            for (const auto& [args, rv] : it->second) {
                if (rv == def) continue;
                os << "(ite (and";
                for (size_t i = 0; i < args.size(); ++i) os << " (= x!" << i << " " << args[i]->to_string() << ")";
                os << ") " << rv->to_string() << " ";
                ++closes;
            }
        }
        os << def->to_string();
        for (size_t i = 0; i < closes; ++i) os << ")";
        os << ")\n";
    };
    // Emit every user-declared uninterpreted symbol first so variables/UFs referenced
    // only inside substituted or elided assertions (e.g. level-0 `(= a b)` or
    // `(= (const x) a)`) are never omitted from `(get-model)`.
    for (FunctionSymbol* fn : th_.all_declared_funs_order()) {
        if (!fn->is_uninterpreted() || fn->is_defined() || fn->is_constructor() || fn->is_selector()) continue;
        emit_fun(fn);
    }
    for (Term* c : declared_consts_) {
        if (!c->is_application()) continue;
        FunctionSymbol* fn = c->as_app()->function();
        if (fn->num_params() != 0) continue;
        std::string_view nm = fn->name();
        if (fn->is_intern() || nm.rfind("@bv", 0) == 0 || nm.rfind("@bq", 0) == 0 || nm.rfind("@fp", 0) == 0) continue;
        emit_fun(fn);
    }
    for (const auto& [fn, tbl] : model_uf_tables_) {
        (void)tbl;
        if (fn->num_params() == 0 || fn->is_intern()) continue;
        emit_fun(fn);
    }
    os << ")";
    return os.str();
}

} // namespace helix::bv
