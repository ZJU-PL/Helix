#include "fo/fo_saturation_internal.hpp"

#include <algorithm>
#include <array>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::fo::detail {

void SaturationEngine::index_subterms_of(uint32_t cid, uint32_t lit_idx, bool in_rhs,
                       FoTermId root, std::vector<uint16_t>& path) {
    if (is_var(root)) return;
    const FoSymId sym = arena_.sym_of(root);
    const uint32_t p_off = static_cast<uint32_t>(path_pool_.size());
    const uint16_t p_len = static_cast<uint16_t>(path.size());
    path_pool_.insert(path_pool_.end(), path.begin(), path.end());

    const uint32_t pos_id = static_cast<uint32_t>(subterm_pool_.size());
    subterm_pool_.push_back(
        SubtermPos{cid, lit_idx, p_off, p_len, in_rhs, compute_term_sig(arena_, root), root});
    sup_into_by_sym_[sym].push_back(pos_id);
    sup_into_tree_.insert(arena_, root, pos_id);

    const uint32_t aoff = arena_.node(root).args_offset;
    const uint16_t ar = arena_.arity_of(root);
    for (uint16_t i = 0; i < ar; ++i) {
        path.push_back(i);
        index_subterms_of(cid, lit_idx, in_rhs, arena_.arg_at(aoff, i), path);
        path.pop_back();
    }
}


void SaturationEngine::add_sup_from(uint32_t cid, uint32_t lit_idx, FoTermId from_l, FoTermId from_r) {
    SupFromEntry e{cid, lit_idx, compute_term_sig(arena_, from_l), from_l, from_r};
    if (is_var(from_l)) {
        sup_from_var_.push_back(e);
    } else {
        sup_from_tree_.insert(arena_, from_l, e);
    }
}


void SaturationEngine::activate_clause(uint32_t cid) {
    FoClause* c = clauses_[cid].get();
    if (!c || c->is_dead) return;
    if (!c->is_active && !c->is_frozen && !c->is_backup && live_passive_count_ > 0) {
        --live_passive_count_;
    }
    c->is_active = true;
    active_clauses_.push_back(cid);

    act_csyms_.clear();
    for (const FoLit& l : c->lits) {
        arena_.collect_syms(l.lhs, act_csyms_);
        if (l.is_eq) arena_.collect_syms(l.rhs, act_csyms_);
    }
    for (FoSymId s : act_csyms_) active_by_sym_[s].push_back(cid);

    if (c->lits.size() == 1) {
        if (!cfg_.otter_passive_units) {
            index_unit_clause(cid);
        }
    } else {
        if (c->lits.size() <= 16) {
            multi_fv_idx_.insert(arena_, *c, act_csyms_);
            has_active_multi_ = true;
        }
        if (c->lits.size() <= 8) {
            if (act_csyms_.empty()) {
                active_multi_nosym_.push_back(cid);
            } else {
                FoSymId rarest = act_csyms_[0];
                uint32_t min_f = arena_.sym_info(rarest).freq;
                for (size_t si = 1; si < act_csyms_.size(); ++si) {
                    uint32_t f = arena_.sym_info(act_csyms_[si]).freq;
                    if (f < min_f) {
                        min_f = f;
                        rarest = act_csyms_[si];
                    }
                }
                active_multi_by_sym_[rarest].push_back(cid);
                has_active_multi_ = true;
            }
        }
        if (c->lits.size() == 2) {
            for (uint32_t ei = 0; ei < 2; ++ei) {
                const FoLit& el = c->lits[ei];
                if (!el.is_eq || !el.positive || el.lhs == el.rhs) continue;
                KboOrd o = kbo_compare(arena_, el.lhs, el.rhs);
                if (o == KboOrd::GT && !is_var(el.lhs)) {
                    auto& b = sub_demod_by_sym_[arena_.sym_of(el.lhs)];
                    if (b.size() < 64) {
                        b.push_back(SubDemodRule{cid, ei, el.lhs, el.rhs});
                        has_sub_demod_rules_ = true;
                    }
                } else if (o == KboOrd::INCOMP) {
                    if (!is_var(el.lhs)) {
                        auto& b = sub_demod_by_sym_[arena_.sym_of(el.lhs)];
                        if (b.size() < 64) {
                            b.push_back(SubDemodRule{cid, ei, el.lhs, el.rhs});
                            has_sub_demod_rules_ = true;
                        }
                    }
                    if (!is_var(el.rhs)) {
                        auto& b = sub_demod_by_sym_[arena_.sym_of(el.rhs)];
                        if (b.size() < 64) {
                            b.push_back(SubDemodRule{cid, ei, el.rhs, el.lhs});
                            has_sub_demod_rules_ = true;
                        }
                    }
                }
            }
        }
        // Index extensionality clauses (`X = Y ∨ C`, distinct vars) for Extensionality Resolution!
        uint32_t ext_eq_idx = 0;
        if (is_extensionality_clause(arena_, *c, ext_eq_idx)) {
            FoSortId es = var_sort(c->lits[ext_eq_idx].lhs);
            if (es < ext_clauses_by_sort_.size() && ext_clauses_by_sort_[es].size() < 64) {
                ext_clauses_by_sort_[es].push_back(ExtClauseEntry{cid, ext_eq_idx});
            }
        }
    }

    std::vector<uint16_t> path;
    for (uint32_t li : c->eligible_lits) {
        const FoLit& l = c->lits[li];
        if (!l.is_eq) {
            auto& tree = l.positive ? pos_pred_tree_ : neg_pred_tree_;
            tree.insert(arena_, l.lhs, PredLitEntry{cid, li});
            const uint32_t aoff = arena_.node(l.lhs).args_offset;
            const uint16_t ar = arena_.arity_of(l.lhs);
            for (uint16_t i = 0; i < ar; ++i) {
                path.clear();
                path.push_back(i);
                index_subterms_of(cid, li, false, arena_.arg_at(aoff, i), path);
            }
        } else {
            if (!l.positive && !(is_var(l.lhs) && is_var(l.rhs))) {
                FoSortId ns = arena_.sort_of(l.lhs);
                if (ns < neg_eq_by_sort_.size() && neg_eq_by_sort_[ns].size() < 256) {
                    neg_eq_by_sort_[ns].push_back(NegEqEntry{cid, li});
                }
            }
            KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
            if (l.positive) {
                if (ord != KboOrd::LT) {
                    add_sup_from(cid, li, l.lhs, l.rhs);
                }
                if (ord != KboOrd::GT && l.lhs != l.rhs) {
                    add_sup_from(cid, li, l.rhs, l.lhs);
                }
            }
            if (ord != KboOrd::LT) {
                path.clear();
                index_subterms_of(cid, li, false, l.lhs, path);
            }
            if (ord != KboOrd::GT && l.lhs != l.rhs) {
                path.clear();
                index_subterms_of(cid, li, true, l.rhs, path);
            }
        }
    }
}

// Perform Superposition of `from_c` (shifted bank 1) into `into_pos` (bank 0).

void SaturationEngine::superpose_one(const FoClause& from_c, uint32_t from_li,
                   FoTermId from_l, FoTermId from_r,
                   const TermSig& from_sig,
                   const SubtermPos& into_pos,
                   std::span<const uint16_t> into_path,
                   std::vector<GenClause>& out) {
    const FoClause* into_c = clauses_[into_pos.cid].get();
    if (!into_c || into_c->is_dead || !into_c->is_active || into_c->is_frozen) return;
    if (is_var(into_pos.subterm)) return;

    if (!sig_compatible(from_sig, into_pos.sig)) return;

    FoTermId fl_s = arena_.shift_vars(from_l, kBank1);
    FoSubst subst;
    if (!fo_unify(arena_, fl_s, into_pos.subterm, subst)) return;

    FoTermId fr_s = arena_.shift_vars(from_r, kBank1);
    FoTermId l_inst = fo_apply_subst(arena_, fl_s, subst);
    FoTermId r_inst = fo_apply_subst(arena_, fr_s, subst);
    KboOrd lr_ord = kbo_compare(arena_, l_inst, r_inst);
    if (lr_ord == KboOrd::LT || lr_ord == KboOrd::EQ) return;

    const FoLit& into_lit = into_c->lits[into_pos.lit_idx];
    FoLit new_lit = into_lit;
    if (into_lit.is_eq) {
        FoTermId s_inst = fo_apply_subst(arena_, into_lit.lhs, subst);
        FoTermId t_inst = fo_apply_subst(arena_, into_lit.rhs, subst);
        if (!into_pos.in_rhs) {
            KboOrd st_ord = kbo_compare(arena_, s_inst, t_inst);
            if (st_ord == KboOrd::LT || (into_lit.positive && st_ord == KboOrd::EQ)) return;
            FoTermId repl_lhs = arena_.replace_subterm_at(into_lit.lhs, into_path, fr_s);
            new_lit.lhs = fo_apply_subst(arena_, repl_lhs, subst);
            new_lit.rhs = t_inst;
        } else {
            KboOrd ts_ord = kbo_compare(arena_, t_inst, s_inst);
            if (ts_ord == KboOrd::LT || (into_lit.positive && ts_ord == KboOrd::EQ)) return;
            FoTermId repl_rhs = arena_.replace_subterm_at(into_lit.rhs, into_path, fr_s);
            new_lit.lhs = s_inst;
            new_lit.rhs = fo_apply_subst(arena_, repl_rhs, subst);
        }
    } else {
        FoTermId repl_atom = arena_.replace_subterm_at(into_lit.lhs, into_path, fr_s);
        new_lit.lhs = fo_apply_subst(arena_, repl_atom, subst);
    }

    std::vector<FoLit> nlits;
    nlits.reserve(from_c.lits.size() + into_c->lits.size());
    nlits.push_back(new_lit);

    const FoLit from_lit_inst{true, true, l_inst, r_inst};
    const bool check_into_max = (into_c->eligible_lits.size() > 1 && into_c->lits.size() > 1);
    FoLit into_lit_inst = into_lit;
    if (check_into_max) {
        into_lit_inst.lhs = fo_apply_subst(arena_, into_lit.lhs, subst);
        if (into_lit_inst.is_eq) {
            into_lit_inst.rhs = fo_apply_subst(arena_, into_lit.rhs, subst);
            orient_lit(arena_, into_lit_inst);
        }
    }

    for (size_t i = 0; i < from_c.lits.size(); ++i) {
        if (i == from_li) continue;
        FoLit fl = from_c.lits[i];
        fl.lhs = fo_apply_subst(arena_, arena_.shift_vars(fl.lhs, kBank1), subst);
        if (fl.is_eq) {
            fl.rhs = fo_apply_subst(arena_, arena_.shift_vars(fl.rhs, kBank1), subst);
            orient_lit(arena_, fl);
        }
        if (lit_kbo_compare(arena_, fl, from_lit_inst) == KboOrd::GT) return;
        nlits.push_back(fl);
    }
    for (size_t i = 0; i < into_c->lits.size(); ++i) {
        if (i == into_pos.lit_idx) continue;
        FoLit il = into_c->lits[i];
        il.lhs = fo_apply_subst(arena_, il.lhs, subst);
        if (il.is_eq) {
            il.rhs = fo_apply_subst(arena_, il.rhs, subst);
            orient_lit(arena_, il);
        }
        if (check_into_max && lit_kbo_compare(arena_, il, into_lit_inst) == KboOrd::GT) return;
        nlits.push_back(il);
    }
    std::vector<uint32_t> pp;
    if (proof_) pp = {from_c.proof_id, into_c->proof_id};
    out.push_back(GenClause{std::move(nlits),
                            merge_splits(from_c.splits, into_c->splits),
                            merge_origins(from_c.origins, into_c->origins),
                            "superposition", std::move(pp)});
}

// Sound Extensionality Resolution: resolve `X = Y ∨ C` with `s != t ∨ D`
// yielding `C{X -> s, Y -> t} ∨ D` (and swapped `{X -> t, Y -> s}`), without
// polluting `sup_from_var_`!

void SaturationEngine::resolve_ext_pair(const FoClause& ext_c, uint32_t ext_eq_idx,
                      const FoClause& neq_c, uint32_t neq_idx,
                      std::vector<GenClause>& out) {
    const FoLit& exl = ext_c.lits[ext_eq_idx];
    const FoLit& nql = neq_c.lits[neq_idx];
    FoTermId xs = arena_.shift_vars(exl.lhs, kBank1);
    FoTermId ys = arena_.shift_vars(exl.rhs, kBank1);

    auto emit_dir = [&](FoTermId sx, FoTermId sy) {
        FoSubst sub;
        sub.bind(xs, sx);
        sub.bind(ys, sy);
        std::vector<FoLit> nlits;
        nlits.reserve(ext_c.lits.size() + neq_c.lits.size() - 2);
        for (size_t i = 0; i < ext_c.lits.size(); ++i) {
            if (i == ext_eq_idx) continue;
            FoLit l = ext_c.lits[i];
            l.lhs = fo_apply_match_subst(arena_, arena_.shift_vars(l.lhs, kBank1), sub);
            if (l.is_eq) l.rhs = fo_apply_match_subst(arena_, arena_.shift_vars(l.rhs, kBank1), sub);
            nlits.push_back(l);
        }
        for (size_t i = 0; i < neq_c.lits.size(); ++i) {
            if (i == neq_idx) continue;
            nlits.push_back(neq_c.lits[i]);
        }
        std::vector<uint32_t> pp;
        if (proof_) pp = {ext_c.proof_id, neq_c.proof_id};
        out.push_back(GenClause{std::move(nlits),
                                merge_splits(ext_c.splits, neq_c.splits),
                                merge_origins(ext_c.origins, neq_c.origins),
                                "extensionality", std::move(pp)});
        ++stats_.ext_resolutions;
    };
    emit_dir(nql.lhs, nql.rhs);
    if (nql.lhs != nql.rhs) emit_dir(nql.rhs, nql.lhs);
}


bool SaturationEngine::has_potential_unit_for(const FoLit& lit) const noexcept {
    if (!lit.is_eq) {
        return !unit_pred_by_sym_[arena_.sym_of(lit.lhs)].empty();
    }
    if (!lit.positive) return true;
    if (!unit_eq_var_.empty()) return true;
    if (!is_var(lit.lhs) && !unit_eq_by_sym_[arena_.sym_of(lit.lhs)].empty()) return true;
    if (!is_var(lit.rhs) && !unit_eq_by_sym_[arena_.sym_of(lit.rhs)].empty()) return true;
    return false;
}


void SaturationEngine::gather_complementary_units(const FoLit& lit, std::vector<uint32_t>& out_units) const {
    out_units.clear();
    constexpr size_t kCap = 24;
    auto push_from = [&](const std::vector<uint32_t>& bucket, const TermSig* lsig) {
        const size_t n = bucket.size();
        const size_t lim = std::min<size_t>(n, 64);
        for (size_t i = 0; i < lim && out_units.size() < kCap; ++i) {
            uint32_t uid = bucket[n - 1 - i];
            const FoClause* uc = clauses_[uid].get();
            if (!uc || uc->is_dead || !uc->is_active || uc->is_frozen) continue;
            const FoLit& ul = uc->lits[0];
            if (ul.is_eq != lit.is_eq || ul.positive == lit.positive) continue;
            if (lsig && !ul.is_eq) {
                if (!sig_compatible(*lsig, compute_term_sig(arena_, ul.lhs))) continue;
            }
            out_units.push_back(uid);
        }
    };
    if (!lit.is_eq) {
        TermSig lsig = compute_term_sig(arena_, lit.lhs);
        push_from(unit_pred_by_sym_[arena_.sym_of(lit.lhs)], &lsig);
    } else {
        if (!is_var(lit.lhs)) push_from(unit_eq_by_sym_[arena_.sym_of(lit.lhs)], nullptr);
        if (out_units.size() < kCap && !is_var(lit.rhs) &&
            (is_var(lit.lhs) || arena_.sym_of(lit.rhs) != arena_.sym_of(lit.lhs))) {
            push_from(unit_eq_by_sym_[arena_.sym_of(lit.rhs)], nullptr);
        }
        if (out_units.size() < kCap && !unit_eq_var_.empty()) {
            push_from(unit_eq_var_, nullptr);
        }
    }
}


void SaturationEngine::run_ur_on_clause(const FoClause& c,
                      int pinned_lit,
                      const FoClause* pinned_unit,
                      std::vector<GenClause>& out,
                      size_t max_out) {
    const size_t k = c.lits.size();
    if (k < 2 || k > 4 || out.size() >= max_out) return;

    size_t missing = 0;
    for (size_t i = 0; i < k; ++i) {
        if (static_cast<int>(i) == pinned_lit) continue;
        // Never UR-resolve away a positive equality literal `s = t` against ground disequalities
        // (avoids O(N^2) instantiation of array read-over-write guards `I = J | ...` against `i_a != i_b`!).
        if ((c.lits[i].is_eq && c.lits[i].positive) || !has_potential_unit_for(c.lits[i])) {
            if (++missing > 1) return;
        }
    }

    std::array<std::vector<uint32_t>, 5> cands;
    std::array<bool, 5> can_er{};
    size_t empty_cnt = 0;
    for (size_t i = 0; i < k; ++i) {
        if (static_cast<int>(i) == pinned_lit) continue;
        if (c.lits[i].is_eq && c.lits[i].positive) {
            if (++empty_cnt > 1) return;
            continue;
        }
        can_er[i] = (c.lits[i].is_eq && !c.lits[i].positive);
        gather_complementary_units(c.lits[i], cands[i]);
        if (cands[i].empty() && !can_er[i]) {
            if (++empty_cnt > 1) return;
        }
    }

    uint32_t steps_left = 96;
    for (size_t keep_idx = 0; keep_idx < k; ++keep_idx) {
        if (static_cast<int>(keep_idx) == pinned_lit) continue;
        if (out.size() >= max_out || steps_left == 0 || is_expired()) return;

        std::vector<size_t> order;
        order.reserve(k - 1);
        bool feasible = true;
        for (size_t i = 0; i < k; ++i) {
            if (i == keep_idx) continue;
            if (static_cast<int>(i) == pinned_lit) {
                order.push_back(i);
                continue;
            }
            if (cands[i].empty() && !can_er[i]) {
                feasible = false;
                break;
            }
            order.push_back(i);
        }
        if (!feasible) continue;

        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            size_t sa = (static_cast<int>(a) == pinned_lit) ? 0u : (cands[a].size() + (can_er[a] ? 1u : 0u));
            size_t sb = (static_cast<int>(b) == pinned_lit) ? 0u : (cands[b].size() + (can_er[b] ? 1u : 0u));
            return sa < sb;
        });

        FoSubst subst;
        std::vector<uint32_t> ur_pids;
        if (proof_ && c.proof_id != kNoProofStep) ur_pids.push_back(c.proof_id);
        auto dfs = [&](auto& self, size_t pos,
                       const std::vector<uint32_t>& cur_splits,
                       const std::vector<uint32_t>& cur_origins) -> void {
            if (out.size() >= max_out || steps_left == 0 || is_expired()) return;
            if (pos == order.size()) {
                FoLit res = c.lits[keep_idx];
                res.lhs = fo_apply_subst(arena_, res.lhs, subst);
                if (res.is_eq) res.rhs = fo_apply_subst(arena_, res.rhs, subst);
                std::vector<uint32_t> pp;
                if (proof_) pp = ur_pids;
                out.push_back(GenClause{std::vector<FoLit>{res}, cur_splits, cur_origins,
                                        "ur_resolution", std::move(pp)});
                ++stats_.ur_resolutions;
                return;
            }
            const size_t li = order[pos];
            const FoLit& clit = c.lits[li];
            const uint16_t bank = static_cast<uint16_t>((pos + 1u) * 4096u);
            const size_t saved = subst.size();

            auto try_unit = [&](const FoClause& uc) {
                if (out.size() >= max_out || steps_left == 0) return;
                --steps_left;
                const FoLit& ul = uc.lits[0];
                if (ul.is_eq != clit.is_eq || ul.positive == clit.positive) return;
                const size_t pid_saved = ur_pids.size();
                if (proof_ && uc.proof_id != kNoProofStep) ur_pids.push_back(uc.proof_id);
                if (!clit.is_eq) {
                    FoTermId ul_s = arena_.shift_vars(ul.lhs, bank);
                    if (fo_unify(arena_, clit.lhs, ul_s, subst)) {
                        self(self, pos + 1,
                             merge_splits(cur_splits, uc.splits),
                             merge_origins(cur_origins, uc.origins));
                    }
                    subst.truncate(saved);
                } else {
                    FoTermId ul_l = arena_.shift_vars(ul.lhs, bank);
                    FoTermId ul_r = arena_.shift_vars(ul.rhs, bank);
                    if (fo_unify(arena_, clit.lhs, ul_l, subst) &&
                        fo_unify(arena_, clit.rhs, ul_r, subst)) {
                        self(self, pos + 1,
                             merge_splits(cur_splits, uc.splits),
                             merge_origins(cur_origins, uc.origins));
                    }
                    subst.truncate(saved);
                    if (ul.lhs != ul.rhs && out.size() < max_out && steps_left > 0) {
                        if (fo_unify(arena_, clit.lhs, ul_r, subst) &&
                            fo_unify(arena_, clit.rhs, ul_l, subst)) {
                            self(self, pos + 1,
                                 merge_splits(cur_splits, uc.splits),
                                 merge_origins(cur_origins, uc.origins));
                        }
                        subst.truncate(saved);
                    }
                }
                ur_pids.resize(pid_saved);
            };

            if (static_cast<int>(li) == pinned_lit) {
                try_unit(*pinned_unit);
                return;
            }
            if (can_er[li]) {
                --steps_left;
                if (fo_unify(arena_, clit.lhs, clit.rhs, subst)) {
                    self(self, pos + 1, cur_splits, cur_origins);
                }
                subst.truncate(saved);
            }
            for (uint32_t uid : cands[li]) {
                if (out.size() >= max_out || steps_left == 0) break;
                const FoClause* uc = clauses_[uid].get();
                if (!uc || uc->is_dead || !uc->is_active || uc->is_frozen) continue;
                try_unit(*uc);
            }
        };
        dfs(dfs, 0, c.splits, c.origins);
    }
}


void SaturationEngine::generate_ur_resolution(const FoClause& g, std::vector<GenClause>& out) {
    if (!cfg_.enable_ur_resolution) return;
    const size_t before = out.size();
    if (g.lits.size() >= 2 && g.lits.size() <= 4) {
        run_ur_on_clause(g, -1, nullptr, out, before + 24);
    } else if (g.lits.size() == 1) {
        const FoLit& ul = g.lits[0];
        FoSymId key_sym = UINT32_MAX;
        if (!ul.is_eq) {
            key_sym = arena_.sym_of(ul.lhs);
        } else if (!is_var(ul.lhs)) {
            key_sym = arena_.sym_of(ul.lhs);
        } else if (!is_var(ul.rhs)) {
            key_sym = arena_.sym_of(ul.rhs);
        }
        if (key_sym == UINT32_MAX) return;
        const auto& bucket = active_by_sym_[key_sym];
        const size_t n = bucket.size();
        const size_t lim = std::min<size_t>(n, 32);
        const size_t max_out = before + 16;
        for (size_t idx = 0; idx < lim && out.size() < max_out; ++idx) {
            if ((idx & 15u) == 0 && is_expired()) return;
            uint32_t cid = bucket[n - 1 - idx];
            if (cid == g.id) continue;
            const FoClause* ac = clauses_[cid].get();
            if (!ac || ac->is_dead || !ac->is_active || ac->is_frozen) continue;
            if (ac->lits.size() < 2 || ac->lits.size() > 4) continue;
            for (size_t li = 0; li < ac->lits.size() && out.size() < max_out; ++li) {
                const FoLit& al = ac->lits[li];
                if (al.is_eq != ul.is_eq || al.positive == ul.positive) continue;
                if (al.is_eq && al.positive) continue;
                if (!al.is_eq && arena_.sym_of(al.lhs) != key_sym) continue;
                run_ur_on_clause(*ac, static_cast<int>(li), &g, out, max_out);
            }
        }
    }
}


void SaturationEngine::generate_inferences(const FoClause& g, std::vector<GenClause>& out) {
    constexpr size_t kMaxOutFrom = 2048;
    constexpr size_t kMaxOutTotal = 4096;

    // 0. UR-Resolution (Unit-Resulting Resolution)
    generate_ur_resolution(g, out);
    if (is_expired()) return;

    // 0b. Extensionality Resolution (`X = Y ∨ C` with `s != t ∨ D`)
    {
        const size_t ext_cap = out.size() + 64;
        uint32_t ext_eq_idx = 0;
        if (is_extensionality_clause(arena_, g, ext_eq_idx)) {
            FoSortId es = var_sort(g.lits[ext_eq_idx].lhs);
            if (es < neg_eq_by_sort_.size()) {
                for (const NegEqEntry& ne : neg_eq_by_sort_[es]) {
                    if (out.size() >= ext_cap || is_expired()) break;
                    if (ne.cid == g.id) continue;
                    const FoClause* nc = clauses_[ne.cid].get();
                    if (!nc || nc->is_dead || !nc->is_active || nc->is_frozen) continue;
                    resolve_ext_pair(g, ext_eq_idx, *nc, ne.lit_idx, out);
                }
            }
        }
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l = g.lits[li];
            if (!l.is_eq || l.positive || (is_var(l.lhs) && is_var(l.rhs))) continue;
            FoSortId ns = arena_.sort_of(l.lhs);
            if (ns < ext_clauses_by_sort_.size()) {
                for (const ExtClauseEntry& ee : ext_clauses_by_sort_[ns]) {
                    if (out.size() >= ext_cap || is_expired()) break;
                    if (ee.cid == g.id) continue;
                    const FoClause* ec = clauses_[ee.cid].get();
                    if (!ec || ec->is_dead || !ec->is_active || ec->is_frozen) continue;
                    resolve_ext_pair(*ec, ee.eq_idx, g, li, out);
                }
            }
        }
    }
    if (is_expired()) return;

    // 1. Equality Resolution on `g`: `s != t ∨ C` -> `Cσ`
    auto try_eq_res = [&](uint32_t li) {
        const FoLit& l = g.lits[li];
        if (!l.is_eq || l.positive) return;
        FoSubst subst;
        if (fo_unify(arena_, l.lhs, l.rhs, subst)) {
            std::vector<FoLit> nlits;
            nlits.reserve(g.lits.size() - 1);
            for (size_t i = 0; i < g.lits.size(); ++i) {
                if (i == li) continue;
                FoLit ol = g.lits[i];
                ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                nlits.push_back(ol);
            }
            std::vector<uint32_t> pp;
            if (proof_) pp = {g.proof_id};
            out.push_back(GenClause{std::move(nlits), g.splits, g.origins,
                                    "equality_resolution", std::move(pp)});
        }
    };
    if (g.lits.size() == 2) {
        try_eq_res(0);
        try_eq_res(1);
    } else {
        for (uint32_t li : g.eligible_lits) try_eq_res(li);
    }

    // 2. Equality Factoring & Ordered Positive Predicate Factoring on `g`
    if (g.lits.size() >= 2) {
        for (uint32_t li : g.eligible_lits) {
            const FoLit& l1 = g.lits[li];
            if (!l1.positive) continue;

            if (!l1.is_eq) {
                const FoSymId psym = arena_.sym_of(l1.lhs);
                for (size_t lj = 0; lj < g.lits.size(); ++lj) {
                    if (lj == li) continue;
                    const FoLit& l2 = g.lits[lj];
                    if (l2.is_eq || !l2.positive || arena_.sym_of(l2.lhs) != psym) continue;
                    FoSubst subst;
                    if (!fo_unify(arena_, l1.lhs, l2.lhs, subst)) continue;
                    std::vector<FoLit> nlits;
                    nlits.reserve(g.lits.size() - 1);
                    for (size_t k = 0; k < g.lits.size(); ++k) {
                        if (k == lj) continue;
                        FoLit ol = g.lits[k];
                        ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                        if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                        nlits.push_back(ol);
                    }
                    std::vector<uint32_t> pp;
                    if (proof_) pp = {g.proof_id};
                    out.push_back(GenClause{std::move(nlits), g.splits, g.origins,
                                            "predicate_factoring", std::move(pp)});
                }
                continue;
            }

            KboOrd o1 = kbo_compare(arena_, l1.lhs, l1.rhs);
            for (size_t lj = 0; lj < g.lits.size(); ++lj) {
                if (lj == li) continue;
                const FoLit& l2 = g.lits[lj];
                if (!l2.is_eq || !l2.positive) continue;
                auto try_ef = [&](FoTermId a1, FoTermId b1, FoTermId a2, FoTermId b2) {
                    FoSubst subst;
                    if (!fo_unify(arena_, a1, a2, subst)) return;
                    FoTermId a1s = fo_apply_subst(arena_, a1, subst);
                    FoTermId b1s = fo_apply_subst(arena_, b1, subst);
                    if (kbo_compare(arena_, a1s, b1s) == KboOrd::LT) return;
                    std::vector<FoLit> nlits;
                    nlits.reserve(g.lits.size());
                    nlits.push_back(FoLit{false, true, b1s, fo_apply_subst(arena_, b2, subst)});
                    for (size_t k = 0; k < g.lits.size(); ++k) {
                        if (k == li) continue;
                        FoLit ol = g.lits[k];
                        ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                        if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                        nlits.push_back(ol);
                    }
                    std::vector<uint32_t> pp;
                    if (proof_) pp = {g.proof_id};
                    out.push_back(GenClause{std::move(nlits), g.splits, g.origins,
                                            "equality_factoring", std::move(pp)});
                };
                if (o1 != KboOrd::LT) {
                    try_ef(l1.lhs, l1.rhs, l2.lhs, l2.rhs);
                    if (l2.lhs != l2.rhs) try_ef(l1.lhs, l1.rhs, l2.rhs, l2.lhs);
                }
                if (o1 != KboOrd::GT && l1.lhs != l1.rhs) {
                    try_ef(l1.rhs, l1.lhs, l2.lhs, l2.rhs);
                    if (l2.lhs != l2.rhs) try_ef(l1.rhs, l1.lhs, l2.rhs, l2.lhs);
                }
            }
        }
    }

    // 3. Binary Resolution between `g` and Active predicate literals (via Discrimination Tree!)
    for (uint32_t li : g.eligible_lits) {
        const FoLit& l = g.lits[li];
        if (l.is_eq) continue;
        const auto& opp_tree = l.positive ? neg_pred_tree_ : pos_pred_tree_;
        pred_cands_.clear();
        if (opp_tree.query_unifiable(arena_, l.lhs, pred_cands_, kMaxOutFrom)) {
            inference_truncated_ = true;
        }
        if (pred_cands_.empty()) continue;
        FoTermId gl_s = arena_.shift_vars(l.lhs, kBank1);
        size_t step = 0;
        for (const PredLitEntry& pe : pred_cands_) {
            if ((++step & 255u) == 0 && is_expired()) return;
            const FoClause* pc = clauses_[pe.cid].get();
            if (!pc || pc->is_dead || !pc->is_active || pc->is_frozen) continue;
            FoSubst subst;
            if (!fo_unify(arena_, gl_s, pc->lits[pe.lit_idx].lhs, subst)) continue;
            std::vector<FoLit> nlits;
            nlits.reserve(g.lits.size() + pc->lits.size() - 2);
            for (size_t i = 0; i < g.lits.size(); ++i) {
                if (i == li) continue;
                FoLit ol = g.lits[i];
                ol.lhs = fo_apply_subst(arena_, arena_.shift_vars(ol.lhs, kBank1), subst);
                if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, arena_.shift_vars(ol.rhs, kBank1), subst);
                nlits.push_back(ol);
            }
            for (size_t i = 0; i < pc->lits.size(); ++i) {
                if (i == pe.lit_idx) continue;
                FoLit ol = pc->lits[i];
                ol.lhs = fo_apply_subst(arena_, ol.lhs, subst);
                if (ol.is_eq) ol.rhs = fo_apply_subst(arena_, ol.rhs, subst);
                nlits.push_back(ol);
            }
            std::vector<uint32_t> pp;
            if (proof_) pp = {g.proof_id, pc->proof_id};
            out.push_back(GenClause{std::move(nlits),
                                    merge_splits(g.splits, pc->splits),
                                    merge_origins(g.origins, pc->origins),
                                    "resolution", std::move(pp)});
            if (out.size() >= kMaxOutFrom) {
                inference_truncated_ = true;
                break;
            }
        }
    }
    if (is_expired()) return;

    // 4A. Superposition FROM `g` INTO Active (via zero-alloc Discrimination Tree<uint32_t>!)
    for (uint32_t li : g.eligible_lits) {
        const FoLit& l = g.lits[li];
        if (!l.is_eq || !l.positive) continue;
        KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
        auto do_from = [&](FoTermId fl, FoTermId fr) {
            const TermSig f_sig = compute_term_sig(arena_, fl);
            size_t step = 0;
            if (is_var(fl)) {
                FoSortId vs = var_sort(fl);
                const uint32_t nsyms = arena_.num_syms();
                for (uint32_t sym = 0; sym < nsyms; ++sym) {
                    if (sup_into_by_sym_[sym].empty()) continue;
                    if (arena_.sym_info(sym).ret_sort != vs) continue;
                    for (uint32_t pid : sup_into_by_sym_[sym]) {
                        if ((++step & 255u) == 0 && is_expired()) return;
                        const SubtermPos& pos = subterm_pool_[pid];
                        std::span<const uint16_t> pspan(path_pool_.data() + pos.path_offset, pos.path_len);
                        superpose_one(g, li, fl, fr, f_sig, pos, pspan, out);
                        if (out.size() >= kMaxOutFrom) {
                            inference_truncated_ = true;
                            return;
                        }
                    }
                }
            } else {
                into_cands_.clear();
                if (sup_into_tree_.query_unifiable(arena_, fl, into_cands_, kMaxOutFrom)) {
                    inference_truncated_ = true;
                }
                for (uint32_t pid : into_cands_) {
                    if ((++step & 255u) == 0 && is_expired()) return;
                    const SubtermPos& pos = subterm_pool_[pid];
                    std::span<const uint16_t> pspan(path_pool_.data() + pos.path_offset, pos.path_len);
                    superpose_one(g, li, fl, fr, f_sig, pos, pspan, out);
                    if (out.size() >= kMaxOutFrom) {
                        inference_truncated_ = true;
                        return;
                    }
                }
            }
        };
        if (ord != KboOrd::LT) do_from(l.lhs, l.rhs);
        if (ord != KboOrd::GT && l.lhs != l.rhs) do_from(l.rhs, l.lhs);
    }
    if (is_expired()) return;
    if (out.size() >= kMaxOutTotal) {
        inference_truncated_ = true;
        return;
    }

    // 4B. Superposition FROM Active INTO `g` (reusing flat `g_positions_` & `g_path_pool_`!)
    g_positions_.clear();
    g_path_pool_.clear();
    auto collect_g_pos = [&](auto& self, uint32_t li, bool in_rhs,
                             FoTermId root, std::vector<uint16_t>& path) -> void {
        if (is_var(root)) return;
        const uint32_t p_off = static_cast<uint32_t>(g_path_pool_.size());
        const uint16_t p_len = static_cast<uint16_t>(path.size());
        g_path_pool_.insert(g_path_pool_.end(), path.begin(), path.end());
        g_positions_.push_back(
            SubtermPos{g.id, li, p_off, p_len, in_rhs, compute_term_sig(arena_, root), root});
        const uint32_t aoff = arena_.node(root).args_offset;
        const uint16_t ar = arena_.arity_of(root);
        for (uint16_t i = 0; i < ar; ++i) {
            path.push_back(i);
            self(self, li, in_rhs, arena_.arg_at(aoff, i), path);
            path.pop_back();
        }
    };
    act_path_.clear();
    for (uint32_t li : g.eligible_lits) {
        const FoLit& l = g.lits[li];
        if (!l.is_eq) {
            const uint32_t aoff = arena_.node(l.lhs).args_offset;
            const uint16_t ar = arena_.arity_of(l.lhs);
            for (uint16_t i = 0; i < ar; ++i) {
                act_path_.clear();
                act_path_.push_back(i);
                collect_g_pos(collect_g_pos, li, false, arena_.arg_at(aoff, i), act_path_);
            }
        } else {
            KboOrd ord = kbo_compare(arena_, l.lhs, l.rhs);
            if (ord != KboOrd::LT) {
                act_path_.clear();
                collect_g_pos(collect_g_pos, li, false, l.lhs, act_path_);
            }
            if (ord != KboOrd::GT && l.lhs != l.rhs) {
                act_path_.clear();
                collect_g_pos(collect_g_pos, li, true, l.rhs, act_path_);
            }
        }
    }
    size_t step = 0;
    for (const SubtermPos& pos : g_positions_) {
        std::span<const uint16_t> pspan(g_path_pool_.data() + pos.path_offset, pos.path_len);
        from_cands_.clear();
        if (sup_from_tree_.query_unifiable(arena_, pos.subterm, from_cands_, kMaxOutTotal)) {
            inference_truncated_ = true;
        }
        for (const SupFromEntry& fe : from_cands_) {
            if ((++step & 255u) == 0 && is_expired()) return;
            if (fe.cid == g.id) continue;
            const FoClause* fc = clauses_[fe.cid].get();
            if (!fc || fc->is_dead || !fc->is_active || fc->is_frozen) continue;
            superpose_one(*fc, fe.lit_idx, fe.from_lhs, fe.from_rhs, fe.sig, pos, pspan, out);
            if (out.size() >= kMaxOutTotal) {
                inference_truncated_ = true;
                return;
            }
        }
        FoSortId psort = arena_.sort_of(pos.subterm);
        for (const SupFromEntry& fe : sup_from_var_) {
            if ((++step & 255u) == 0 && is_expired()) return;
            if (fe.cid == g.id) continue;
            if (var_sort(fe.from_lhs) != psort) continue;
            const FoClause* fc = clauses_[fe.cid].get();
            if (!fc || fc->is_dead || !fc->is_active || fc->is_frozen) continue;
            superpose_one(*fc, fe.lit_idx, fe.from_lhs, fe.from_rhs, fe.sig, pos, pspan, out);
            if (out.size() >= kMaxOutTotal) {
                inference_truncated_ = true;
                return;
            }
        }
    }
}


} // namespace helix::fo::detail
