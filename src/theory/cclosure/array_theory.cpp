#include "theory/cclosure/array_theory.hpp"
#include "theory/cclosure/datatype_theory.hpp"
#include "theory/cclosure/weak_congruence_path.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>
#include <map>
#include <optional>

namespace helix {

namespace {

inline uint64_t pair_key(uint32_t a, uint32_t b) noexcept {
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

inline uint64_t unordered_pair_key(uint32_t a, uint32_t b) noexcept {
    if (a > b) std::swap(a, b);
    return pair_key(a, b);
}

inline uint64_t hash_weak_segment(uint64_t seed,
                                  const CCAnnotation::WeakPathSegment& seg,
                                  const std::vector<Literal>& true_reasons) noexcept {
    uint64_t h = seed;
    auto mix = [&](uint64_t v) {
        h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    };
    for (Term* t : seg.terms) mix(t ? t->id() : 0ULL);
    for (Term* k : seg.store_idxs) mix((k ? k->id() : 0ULL) ^ 0xa5a5a5a5ULL);
    // Include canonicalized equality-explanation literals: the same store-chain
    // segment can be justified by different CC proof trees across backtracks, so
    // omitting true_reasons lets a stale/backtracked proof suppress the valid lemma.
    if (!true_reasons.empty()) {
        std::vector<uintptr_t> rkeys;
        rkeys.reserve(true_reasons.size());
        for (Literal lr : true_reasons) {
            if (!lr.is_null()) rkeys.push_back(lr.raw());
        }
        std::sort(rkeys.begin(), rkeys.end());
        rkeys.erase(std::unique(rkeys.begin(), rkeys.end()), rkeys.end());
        mix(static_cast<uint64_t>(rkeys.size()) ^ 0x5a5a5a5a5a5a5a5aULL);
        for (uintptr_t rk : rkeys) mix(static_cast<uint64_t>(rk) ^ 0xc3a5c85c97cb3127ULL);
    } else {
        mix(0x5a5a5a5a5a5a5a5aULL);
    }
    return h;
}

} // namespace

ArrayTheory::ArrayTheory(CClosure& cc)
    : cc_(cc), engine_(cc.engine()), th_(cc.smt_theory()) {
    cc_.set_array_theory(this);
}

void ArrayTheory::register_array_term(CCTerm* arr) {
    if (arr_registered_.insert(arr->id()).second) {
        arrays_.push_back(arr);
    }
}

void ArrayTheory::register_select(CCAppTerm* select_app) {
    select_app->is_select_app = true;
    select_app->arg(1)->rep()->class_has_array_idx = true;
    select_app->arg(1)->class_has_array_idx = true;
    selects_.push_back(select_app);
    register_array_term(select_app->arg(0));
}

void ArrayTheory::register_store(CCAppTerm* store_app) {
    store_app->is_store_app = true;
    store_app->arg(1)->rep()->class_has_array_idx = true;
    store_app->arg(1)->class_has_array_idx = true;
    stores_.push_back(store_app);
    register_array_term(store_app);
    register_array_term(store_app->arg(0));
    if (auto it = bv_arr_info_.find(store_app->arg(0)->flat_term()); it != bv_arr_info_.end()) {
        bv_arr_info_[store_app->flat_term()] = it->second;
    }

    // Read-over-write-1 immediately: select(store(a, i, v), i) = v
    CCTerm* sel_i = get_or_create_select(store_app, store_app->arg(1));
    CCEquality* eq = get_or_create_eq(sel_i, store_app->arg(2));
    if (eq) {
        auto* ann = engine_.own_annotation<CCAnnotation>(
            CCAnnotation::Kind::Array, "selectOverStore",
            std::vector<Term*>{store_app->flat_term(), store_app->arg(1)->flat_term()});
        engine_.add_formula_clause({eq->get_pos_lit()}, ann);
    }
}

void ArrayTheory::register_diff(CCAppTerm* diff_app) {
    if (diff_app->num_args() == 2) {
        diffs_.push_back(diff_app);
        register_array_term(diff_app->arg(0));
        register_array_term(diff_app->arg(1));
    }
}

void ArrayTheory::register_const(CCAppTerm* const_app) {
    const_app->is_const_array = true;
    consts_.push_back(const_app);
    register_array_term(const_app);
}

CCEquality* ArrayTheory::get_or_create_eq(CCTerm* a, CCTerm* b) {
    if (a == b) return nullptr;
    return cc_.create_equality(a, b);
}

CCTerm* ArrayTheory::get_or_create_select(CCTerm* arr, CCTerm* idx) {
    Sort* arr_sort = arr->sort()->real_sort();
    FunctionSymbol* sel_fn = th_.get_select_fun(arr_sort);
    Term* t = th_.term(sel_fn, arr->flat_term(), idx->flat_term());
    if (CCTerm* existing = cc_.get_cc_term(t)) return existing;
    CCAppTerm* app = cc_.create_app_term(t, sel_fn, {arr, idx});
    register_select(app);
    if (t->sort()->is_numeric_sort() && cc_.linar()) {
        cc_.linar()->add_shared_term(app, SMTAffineTerm(t));
        auto bit = bv_arr_info_.find(arr->flat_term());
        if (bit == bv_arr_info_.end() && arr->rep()) {
            for (CCTerm* m : arr->rep()->members) {
                auto mit = bv_arr_info_.find(m->flat_term());
                if (mit != bv_arr_info_.end()) { bit = mit; break; }
            }
        }
        if (bit != bv_arr_info_.end() && bit->second.second > 0 && t->sort()->is_int_sort()) {
            BigInt hi = BigInt::pow2(bit->second.second) - BigInt(1);
            Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
            FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
            SMTAffineTerm low_aff;
            low_aff.add(Rational::mone(), t);
            Term* lb_t = th_.term(leq_f, th_.numeral(0, th_.int_sort()), t);
            Literal lb = cc_.linar()->create_bound_lit(low_aff, false, true, lb_t);
            if (!lb.is_null()) engine_.add_formula_clause({lb}, engine_.own_annotation<TautologyAnnotation>("bvRange"));
            SMTAffineTerm hi_aff(t);
            hi_aff.add(Rational::value_of(hi, BigInt(1)).negate());
            Term* ub_t = th_.term(leq_f, t, th_.numeral(hi, th_.int_sort()));
            Literal ub = cc_.linar()->create_bound_lit(hi_aff, false, true, ub_t);
            if (!ub.is_null()) engine_.add_formula_clause({ub}, engine_.own_annotation<TautologyAnnotation>("bvRange"));
        }
    }
    if (t->sort()->is_datatype_sort() && cc_.datatype_theory()) {
        cc_.datatype_theory()->register_dt_term(app);
    }
    if (t->sort()->is_bool_sort()) {
        CCEquality* eq_t = cc_.create_equality(app, cc_.true_cc());
        CCEquality* eq_f = cc_.create_equality(app, cc_.false_cc());
        if (eq_t && eq_f) {
            engine_.add_formula_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()},
                engine_.own_annotation<TautologyAnnotation>("excludedMiddle"));
        }
    }
    return app;
}

CCTerm* ArrayTheory::get_or_create_diff(CCTerm* a, CCTerm* b) {
    Sort* arr_sort = a->sort()->real_sort();
    FunctionSymbol* diff_fn = th_.get_diff_fun(arr_sort);
    Term* t = th_.term(diff_fn, a->flat_term(), b->flat_term());
    if (CCTerm* existing = cc_.get_cc_term(t)) return existing;
    CCAppTerm* app = cc_.create_app_term(t, diff_fn, {a, b});
    if (t->sort()->is_numeric_sort() && cc_.linar()) {
        cc_.linar()->add_shared_term(app, SMTAffineTerm(t));
        auto bit = bv_arr_info_.find(a->flat_term());
        if (bit == bv_arr_info_.end()) bit = bv_arr_info_.find(b->flat_term());
        if (bit != bv_arr_info_.end() && bit->second.first > 0 && t->sort()->is_int_sort()) {
            BigInt hi = BigInt::pow2(bit->second.first) - BigInt(1);
            Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
            FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
            SMTAffineTerm low_aff;
            low_aff.add(Rational::mone(), t);
            Term* lb_t = th_.term(leq_f, th_.numeral(0, th_.int_sort()), t);
            Literal lb = cc_.linar()->create_bound_lit(low_aff, false, true, lb_t);
            if (!lb.is_null()) engine_.add_formula_clause({lb}, engine_.own_annotation<TautologyAnnotation>("bvRange"));
            SMTAffineTerm hi_aff(t);
            hi_aff.add(Rational::value_of(hi, BigInt(1)).negate());
            Term* ub_t = th_.term(leq_f, t, th_.numeral(hi, th_.int_sort()));
            Literal ub = cc_.linar()->create_bound_lit(hi_aff, false, true, ub_t);
            if (!ub.is_null()) engine_.add_formula_clause({ub}, engine_.own_annotation<TautologyAnnotation>("bvRange"));
        }
    }
    if (t->sort()->is_datatype_sort() && cc_.datatype_theory()) {
        cc_.datatype_theory()->register_dt_term(app);
    }
    if (t->sort()->is_bool_sort()) {
        CCEquality* eq_t = cc_.create_equality(app, cc_.true_cc());
        CCEquality* eq_f = cc_.create_equality(app, cc_.false_cc());
        if (eq_t && eq_f) {
            engine_.add_formula_clause({eq_t->get_pos_lit(), eq_f->get_pos_lit()},
                engine_.own_annotation<TautologyAnnotation>("excludedMiddle"));
        }
    }
    return app;
}

const std::unordered_map<uint32_t, ArrayTheory::SelectBucket>& ArrayTheory::get_selects_by_rep() {
    uint64_t ep = cc_.array_merge_epoch();
    if (ep != last_sbr_epoch_ || selects_.size() != last_sbr_selects_) {
        ++sbr_gen_;
        for (CCAppTerm* sel : selects_) {
            SelectBucket& b = selects_by_rep_[sel->arg(0)->rep()->id()];
            if (b.gen != sbr_gen_) {
                b.gen = sbr_gen_;
                b.sels.clear();
            }
            b.sels.push_back(sel);
        }
        last_sbr_epoch_ = ep;
        last_sbr_selects_ = selects_.size();
    }
    return selects_by_rep_;
}

const std::vector<CCAppTerm*>* ArrayTheory::find_selects_for_rep(CCTerm* rep) {
    auto it = selects_by_rep_.find(rep->id());
    if (it == selects_by_rep_.end() || it->second.gen != sbr_gen_) return nullptr;
    return &it->second.sels;
}

Clause* ArrayTheory::check_read_over_write(bool eager_branch2) {
    // Representative-indexed upward read-over-write:
    // For every store s = store(a, i, v) and every select r = select(b, j) with s.rep == b.rep:
    //   Branch 1 (when i.rep == j.rep or eager): (b != sto) | (i != j) | (select(b, j) = v)
    //   Branch 2 (only in final_check when i.rep != j.rep): (b != sto) | (i = j) | (select(b, j) = select(a, j))
    if (stores_.empty() || selects_.empty()) return nullptr;
    get_selects_by_rep();
    size_t n_sto = stores_.size();
    for (size_t si = 0; si < n_sto; ++si) {
        CCAppTerm* sto = stores_[si];
        const auto* sels_ptr = find_selects_for_rep(sto->rep());
        if (!sels_ptr) continue;
        CCTerm* a = sto->arg(0);
        CCTerm* i = sto->arg(1);
        CCTerm* v = sto->arg(2);
        const auto& sels = *sels_ptr;
        size_t ns = sels.size();
        for (size_t ri = 0; ri < ns; ++ri) {
            CCAppTerm* sel = sels[ri];
            CCTerm* b = sel->arg(0);
            CCTerm* j = sel->arg(1);
            bool idx_eq = (i->rep() == j->rep());
            if (!eager_branch2 && !idx_eq) continue;
            if (idx_eq && sel->rep() == v->rep()) continue;
            uint64_t key = pair_key(sel->id(), sto->id()) ^ (idx_eq ? 0ULL : 0x12345678ULL);
            if (!row_seen_.insert(key).second) continue;

            std::vector<Literal> eq_prefix;
            if (b != sto) {
                CCEquality* beq = get_or_create_eq(b, sto);
                if (beq) eq_prefix.push_back(beq->get_neg_lit());
            }
            CCEquality* ijeq = get_or_create_eq(i, j);
            auto* ann = engine_.own_annotation<CCAnnotation>(
                CCAnnotation::Kind::Array, "selectOverStore",
                std::vector<Term*>{sto->flat_term(), j->flat_term()});
            if (idx_eq) {
                if (sel != v) {
                    std::vector<Literal> lits = eq_prefix;
                    if (ijeq) lits.push_back(ijeq->get_neg_lit());
                    CCEquality* sveq = get_or_create_eq(sel, v);
                    if (sveq) lits.push_back(sveq->get_pos_lit());
                    Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                    if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                }
            } else {
                // Only emit Branch 2 lazily in final_check when sel and select(a, j) disagree!
                CCTerm* sel_a_j = get_or_create_select(a, j);
                if (sel != sel_a_j && sel->rep() != sel_a_j->rep() && ijeq) {
                    std::vector<Literal> lits = eq_prefix;
                    lits.push_back(ijeq->get_pos_lit());
                    CCEquality* saeq = get_or_create_eq(sel, sel_a_j);
                    if (saeq) lits.push_back(saeq->get_pos_lit());
                    Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                    if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                }
            }
        }
    }
    return nullptr;
}

Clause* ArrayTheory::check_read_over_const() {
    size_t n_sel = selects_.size();
    size_t n_con = consts_.size();
    for (size_t ci = 0; ci < n_con; ++ci) {
        CCAppTerm* con = consts_[ci];
        CCTerm* v = con->arg(0);
        // Also enforce const(v1) = const(v2) => v1 = v2!
        for (size_t cj = ci + 1; cj < n_con; ++cj) {
            CCAppTerm* con2 = consts_[cj];
            if (!con->sort()->equals_sort(con2->sort())) continue;
            if (con->rep() != con2->rep()) continue;
            CCTerm* v2 = con2->arg(0);
            if (v->rep() == v2->rep()) continue;
            uint64_t key = unordered_pair_key(con->id(), con2->id()) ^ 0xc0c0c0c0c0c0c0c0ULL;
            if (!roc_seen_.insert(key).second) continue;
            CCEquality* ceq = get_or_create_eq(con, con2);
            CCEquality* veq = get_or_create_eq(v, v2);
            std::vector<Literal> lits;
            if (ceq) lits.push_back(ceq->get_neg_lit());
            if (veq) lits.push_back(veq->get_pos_lit());
            auto* ann = engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Array, "constArrayEq");
            Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
            if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
        }
        for (size_t ri = 0; ri < n_sel; ++ri) {
            CCAppTerm* sel = selects_[ri];
            CCTerm* b = sel->arg(0);
            if (b->rep() != con->rep()) continue;
            uint64_t key = pair_key(sel->id(), con->id());
            if (!roc_seen_.insert(key).second) continue;
            if (sel->rep() != v->rep()) {
                std::vector<Literal> lits;
                if (b != con) {
                    CCEquality* beq = get_or_create_eq(b, con);
                    if (beq) lits.push_back(beq->get_neg_lit());
                }
                CCEquality* veq = get_or_create_eq(sel, v);
                if (veq) lits.push_back(veq->get_pos_lit());
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::Array, "constArray",
                    std::vector<Term*>{con->flat_term(), sel->arg(1)->flat_term()});
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
            }
        }
    }
    return nullptr;
}

Clause* ArrayTheory::check_extensionality() {
    // For every pair of arrays a, b of the same sort that are explicitly disequal:
    // enforce (a = b) | (select(a, diff(a, b)) != select(b, diff(a, b))).
    // constStoreEq theorem: over an infinite index sort, any two const arrays const(v1), const(v2)
    // in the same connected component of (CC equality + store(a, i, w) <-> a) edges must satisfy v1 = v2!
    // Use WeakCongruencePath to record exact ProofPath segments for proof-level ArrayInterpolator!
    if (consts_.size() >= 2) {
        auto is_provably_infinite_index_sort = [](Sort* s, bool is_bv_lowered) -> bool {
            if (!s) return false;
            Sort* rs = s->real_sort();
            if (is_bv_lowered) return false;
            if (rs->is_int_sort() || rs->is_real_sort() || rs->is_string_sort() || rs->is_reglan_sort()) {
                return true;
            }
            return false;
        };
        auto find_bv_idx_bw = [&](CCAppTerm* c) -> uint32_t {
            if (auto bit = bv_arr_info_.find(c->flat_term()); bit != bv_arr_info_.end() && bit->second.first > 0) {
                return bit->second.first;
            }
            if (c->rep()) {
                for (CCTerm* m : c->rep()->members) {
                    if (auto mit = bv_arr_info_.find(m->flat_term()); mit != bv_arr_info_.end() && mit->second.first > 0) {
                        return mit->second.first;
                    }
                }
            }
            return 0;
        };
        WeakCongruencePath wcp(cc_, stores_);
        for (size_t i = 0; i < consts_.size(); ++i) {
            CCAppTerm* c1 = consts_[i];
            Sort* idx_sort = c1->sort()->real_sort()->args()[0];
            if (idx_sort->is_bitvec_sort()) continue;
            const uint32_t bw1 = find_bv_idx_bw(c1);
            for (size_t j = i + 1; j < consts_.size(); ++j) {
                CCAppTerm* c2 = consts_[j];
                if (!c1->sort()->equals_sort(c2->sort())) continue;
                CCTerm* v1 = c1->arg(0);
                CCTerm* v2 = c2->arg(0);
                if (v1->rep() == v2->rep()) continue;
                const uint32_t idx_bw = std::max(bw1, find_bv_idx_bw(c2));
                uint64_t key = unordered_pair_key(c1->id(), c2->id()) ^ 0xbeef1234beef1234ULL;
                auto pr = wcp.find_primary_path(c1, c2);
                if (pr.found) {
                    if (idx_sort->is_bool_sort()) {
                        // Over finite Bool index sort, probe {true, false} so readConstWeakEQ /
                        // constArray enforce exact extensionality across any store chain.
                        uint64_t pkey = hash_weak_segment(key ^ 0x11223344ULL, pr.segment, pr.true_reasons);
                        if (!roc_seen_.insert(pkey).second) continue;
                        for (CCTerm* bcc : {cc_.true_cc(), cc_.false_cc()}) {
                            get_or_create_select(c1, bcc);
                            get_or_create_select(c2, bcc);
                        }
                        last_fc_epoch_ = UINT64_MAX;
                        continue;
                    }
                    if (idx_bw > 0) {
                        // BV-lowered finite Int index domain [0, 2^idx_bw - 1]:
                        // for small widths probe all concrete indices; otherwise only apply
                        // constStoreEq when there are strictly fewer stores than domain elements.
                        if (idx_bw <= 3) {
                            uint64_t pkey = hash_weak_segment(key ^ 0x22334455ULL, pr.segment, pr.true_reasons);
                            if (!roc_seen_.insert(pkey).second) continue;
                            const uint64_t dom = 1ULL << idx_bw;
                            for (uint64_t k = 0; k < dom; ++k) {
                                Term* kt = th_.numeral(BigInt(k), th_.int_sort());
                                CCTerm* kcc = cc_.get_cc_term(kt);
                                if (!kcc) {
                                    kcc = cc_.create_base_term(kt);
                                    if (cc_.linar()) {
                                        cc_.linar()->add_shared_term(kcc, SMTAffineTerm(kt));
                                    }
                                }
                                get_or_create_select(c1, kcc);
                                get_or_create_select(c2, kcc);
                            }
                            last_fc_epoch_ = UINT64_MAX;
                            continue;
                        }
                        if (idx_bw < 63 && stores_.size() >= (1ULL << idx_bw)) {
                            continue;
                        }
                    } else if (!idx_sort->is_internal() && !idx_sort->is_datatype_sort()) {
                        // Uninterpreted sort U may have finite cardinality, so constStoreEq
                        // is unsound blindly; however probing every existing U-term representative
                        // in cc_ reuses readConstWeakEQ + constArray to enforce
                        // (v1 = v2) \/ OR_{i in path_indices} (j = i) with full proof support.
                        // Snapshot unique U representatives before creating select terms, because
                        // get_or_create_select() appends to cc_.all_terms() and may reallocate it.
                        std::unordered_set<CCTerm*> seen_ureps;
                        std::vector<CCTerm*> u_reps;
                        for (CCTerm* ut : cc_.all_terms()) {
                            if (u_reps.size() >= 128) break;
                            if (!ut || !ut->sort() || !ut->sort()->real_sort()->equals_sort(idx_sort)) continue;
                            CCTerm* urep = ut->rep();
                            if (!urep || !seen_ureps.insert(urep).second) continue;
                            u_reps.push_back(urep);
                        }
                        bool added_probe = false;
                        for (CCTerm* urep : u_reps) {
                            uint64_t upkey = hash_weak_segment(
                                key ^ (0x33445566ULL + static_cast<uint64_t>(urep->id()) * 0x9e3779b97f4a7c15ULL),
                                pr.segment, pr.true_reasons);
                            if (!roc_seen_.insert(upkey).second) continue;
                            get_or_create_select(c1, urep);
                            get_or_create_select(c2, urep);
                            added_probe = true;
                        }
                        if (added_probe) last_fc_epoch_ = UINT64_MAX;
                        continue;
                    } else if (!is_provably_infinite_index_sort(idx_sort, false)) {
                        // Finite datatypes, FP/RM, and finite-domain arrays may have finite
                        // cardinality; constStoreEq is only sound on provably infinite domains.
                        continue;
                    }
                    uint64_t pkey = hash_weak_segment(key, pr.segment, pr.true_reasons);
                    if (!roc_seen_.insert(pkey).second) continue;
                    CCEquality* veq = get_or_create_eq(v1, v2);
                    if (veq) {
                        std::vector<Literal> lits{veq->get_pos_lit()};
                        std::unordered_set<Literal, LiteralHash> seen_l{veq->get_pos_lit()};
                        for (Literal lr : pr.true_reasons) {
                            if (!lr.is_null()) {
                                Literal neg = lr.negate();
                                if (seen_l.insert(neg).second) lits.push_back(neg);
                            }
                        }
                        auto* ann = engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Array, "constStoreEq");
                        ann->add_path(std::move(pr.segment));
                        Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                        if (cls && engine_.has_conflict()) { last_fc_epoch_ = UINT64_MAX; return cls; }
                    }
                }
            }
        }
    }

    // Build connected components via store edges on CC representatives (flat dense vector UF).
    const size_t n_cc = cc_.all_terms().size();
    std::vector<uint32_t> comp_parent(n_cc);
    std::vector<uint8_t> in_comp(n_cc, 0);
    for (uint32_t i = 0; i < n_cc; ++i) comp_parent[i] = i;
    auto comp_find = [&](uint32_t x) {
        if (x >= comp_parent.size()) return x;
        uint32_t r = x;
        while (comp_parent[r] != r) r = comp_parent[r];
        while (x != r) { uint32_t p = comp_parent[x]; comp_parent[x] = r; x = p; }
        return r;
    };
    auto comp_union = [&](uint32_t a, uint32_t b) {
        if (a >= comp_parent.size() || b >= comp_parent.size()) return;
        in_comp[a] = 1;
        in_comp[b] = 1;
        uint32_t ra = comp_find(a);
        uint32_t rb = comp_find(b);
        if (ra != rb) comp_parent[ra] = rb;
    };
    for (CCAppTerm* sto : stores_) {
        comp_union(sto->rep()->id(), sto->arg(0)->rep()->id());
    }

    // Also detect arrays implicitly forced disequal by congruence (e.g. pa(a) = true, pa(b) = false,
    // or arithmetic/BV/nested-UF separation where pa(a) and pa(b) live in distinct CC classes).
    auto implicitly_disequal = [&](CCTerm* a, CCTerm* b) -> bool {
        CCTerm* ra = a->rep();
        CCTerm* rb = b->rep();
        for (CCAppTerm* pa : ra->parents) {
            if (!pa->func()->is_uninterpreted()) continue;
            for (CCAppTerm* pb : rb->parents) {
                if (pb->func() != pa->func() || pb->num_args() != pa->num_args()) continue;
                if (pa->rep() == pb->rep()) continue;
                bool other_eq = true;
                for (size_t k = 0; k < pa->num_args(); ++k) {
                    CCTerm* ka = pa->arg(k)->rep();
                    CCTerm* kb = pb->arg(k)->rep();
                    if (ka == kb) continue;
                    if ((ka == ra && kb == rb) || (ka == rb && kb == ra)) continue;
                    other_eq = false;
                    break;
                }
                if (other_eq) return true;
            }
        }
        return false;
    };

    // Ensure every explicit (@diff a b) term occurring in input formulas satisfies extensionality:
    //   (= a b) | (select a (@diff a b)) != (select b (@diff a b))
    for (CCAppTerm* dapp : diffs_) {
        CCTerm* a = dapp->arg(0);
        CCTerm* b = dapp->arg(1);
        if (a->rep() == b->rep()) continue;
        uint64_t key = unordered_pair_key(a->id(), b->id());
        if (!ext_seen_.insert(key).second) continue;
        CCTerm* sa = get_or_create_select(a, dapp);
        CCTerm* sb = get_or_create_select(b, dapp);
        CCEquality* ab_eq = get_or_create_eq(a, b);
        CCEquality* s_eq = get_or_create_eq(sa, sb);
        std::vector<Literal> lits;
        if (ab_eq) lits.push_back(ab_eq->get_pos_lit());
        if (s_eq) lits.push_back(s_eq->get_neg_lit());
        auto* ann = engine_.own_annotation<CCAnnotation>(
            CCAnnotation::Kind::Array, "extDiff",
            std::vector<Term*>{a->flat_term(), b->flat_term()});
        Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
        if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
    }
    // Collect candidate array pairs: (a) explicit disequalities from diseq_stack() (O(D) instead of O(N^2 * D)!),
    // and (b) pairs in the same non-trivial store component that are implicitly disequal via UF congruence.
    std::vector<std::pair<CCTerm*, CCTerm*>> cand_pairs;
    std::unordered_set<uint64_t> cand_seen;
    auto push_cand = [&](CCTerm* a, CCTerm* b) {
        if (!a || !b || !a->sort()->real_sort()->is_array_sort()) return;
        if (!a->sort()->equals_sort(b->sort())) return;
        if (a->rep() == b->rep()) return;
        if (a->id() > b->id()) std::swap(a, b);
        uint64_t key = unordered_pair_key(a->id(), b->id());
        if (ext_seen_.count(key) || !cand_seen.insert(key).second) return;
        cand_pairs.emplace_back(a, b);
    };
    for (const auto& d : cc_.diseq_stack()) {
        if (d.a->sort()->real_sort()->is_array_sort()) {
            push_cand(d.a, d.b);
        }
    }
    if (!stores_.empty()) {
        // Inspect implicit congruence disequalities when an array term has a UF parent,
        // and also enforce extensionality for pairs in the same store component that are
        // both used as array indices (e.g. select(A, B) vs store(A, store(B, k, v), w)).
        std::vector<std::pair<uint32_t, CCTerm*>> comp_members;
        std::vector<uint8_t> has_uf_parent(n_cc, 2); // 0=no, 1=yes, 2=unknown
        std::vector<uint8_t> has_arr_idx(n_cc, 2);   // 0=no, 1=yes, 2=unknown
        auto rep_has_uf = [&](CCTerm* r) -> bool {
            uint32_t rid = r->id();
            if (rid < has_uf_parent.size() && has_uf_parent[rid] != 2) return has_uf_parent[rid] != 0;
            bool found = false;
            for (CCAppTerm* p : r->parents) {
                if (p->func()->is_uninterpreted()) { found = true; break; }
            }
            if (rid < has_uf_parent.size()) has_uf_parent[rid] = found ? 1 : 0;
            return found;
        };
        auto rep_has_array_idx = [&](CCTerm* r) -> bool {
            uint32_t rid = r->id();
            if (rid < has_arr_idx.size() && has_arr_idx[rid] != 2) return has_arr_idx[rid] != 0;
            bool found = r->class_has_array_idx;
            if (!found) {
                for (CCTerm* m : r->members) {
                    if (m->class_has_array_idx) { found = true; break; }
                }
            }
            if (rid < has_arr_idx.size()) has_arr_idx[rid] = found ? 1 : 0;
            return found;
        };
        comp_members.reserve(arrays_.size());
        for (CCTerm* a : arrays_) {
            CCTerm* ar = a->rep();
            uint32_t arid = ar->id();
            if (arid >= in_comp.size() || !in_comp[arid]) continue;
            if (!rep_has_uf(ar) && !rep_has_array_idx(ar)) continue;
            comp_members.emplace_back(comp_find(arid), a);
        }
        if (comp_members.size() >= 2) {
            std::sort(comp_members.begin(), comp_members.end());
            for (size_t s = 0; s < comp_members.size(); ) {
                uint32_t root = comp_members[s].first;
                size_t e = s + 1;
                while (e < comp_members.size() && comp_members[e].first == root) ++e;
                if (e - s >= 2) {
                    for (size_t i = s; i < e; ++i) {
                        for (size_t j = i + 1; j < e; ++j) {
                            CCTerm* ai = comp_members[i].second;
                            CCTerm* aj = comp_members[j].second;
                            if (ai->rep() != aj->rep() &&
                                ai->sort()->equals_sort(aj->sort()) &&
                                ((rep_has_array_idx(ai->rep()) && rep_has_array_idx(aj->rep())) ||
                                 implicitly_disequal(ai, aj))) {
                                push_cand(ai, aj);
                            }
                        }
                    }
                }
                s = e;
            }
        }
    }
    // Even without any store terms, two arrays passed to the same UF can be implicitly
    // disequal via congruence (e.g. `f(a) = true`, `f(b) = false`), requiring extensionality.
    if (arrays_.size() >= 2) {
        std::unordered_map<const Sort*, std::vector<CCTerm*>> uf_arr_by_sort;
        std::unordered_set<uint32_t> seen_rep;
        for (CCTerm* a : arrays_) {
            CCTerm* ar = a->rep();
            Sort* rs = ar->sort()->real_sort();
            if (!rs->is_array_sort()) continue;
            bool has_uf = false;
            for (CCAppTerm* p : ar->parents) {
                if (p->func()->is_uninterpreted()) { has_uf = true; break; }
            }
            if (has_uf && seen_rep.insert(ar->id()).second) {
                uf_arr_by_sort[rs].push_back(a);
            }
        }
        for (const auto& [_, vec] : uf_arr_by_sort) {
            if (vec.size() < 2) continue;
            for (size_t i = 0; i < vec.size(); ++i) {
                for (size_t j = i + 1; j < vec.size(); ++j) {
                    if (implicitly_disequal(vec[i], vec[j])) {
                        push_cand(vec[i], vec[j]);
                    }
                }
            }
        }
    }
    // Finite-domain stratified pigeonhole check:
    // Process small finite array/function sorts in ascending flevel order; if strictly more
    // than |S| distinct representatives of sort S exist, at least two must be equal.
    if (!arrays_.empty()) {
        std::unordered_map<const Sort*, std::vector<CCTerm*>> reps_by_sort;
        std::unordered_set<uint32_t> seen_rep_ids;
        for (CCTerm* a : arrays_) {
            CCTerm* r = a->rep();
            Sort* rs = r->sort()->real_sort();
            if (!rs->is_array_sort()) continue;
            uint64_t card = sort_levels_.finite_cardinality(rs, 16);
            if (card == 0) continue;
            if (seen_rep_ids.insert(r->id()).second) {
                reps_by_sort[rs].push_back(a);
            }
        }
        if (!reps_by_sort.empty()) {
            std::vector<std::pair<uint32_t, const Sort*>> strata;
            strata.reserve(reps_by_sort.size());
            for (const auto& [s, _] : reps_by_sort) strata.emplace_back(sort_levels_.level(s), s);
            std::sort(strata.begin(), strata.end(), [](const auto& x, const auto& y) {
                if (x.first != y.first) return x.first < y.first;
                return x.second < y.second;
            });
            for (const auto& [lv, s] : strata) {
                (void)lv;
                uint64_t card = sort_levels_.finite_cardinality(s, 16);
                auto& rvec = reps_by_sort[s];
                if (rvec.size() <= card) continue;
                // Take the first (card + 1) distinct representatives and emit pigeonhole disjunction.
                const size_t k = static_cast<size_t>(card) + 1;
                std::vector<uint32_t> ids;
                ids.reserve(k);
                for (size_t i = 0; i < k; ++i) ids.push_back(rvec[i]->id());
                std::sort(ids.begin(), ids.end());
                uint64_t pkey = 0xcbf29ce484222325ULL;
                for (uint32_t id : ids) { pkey ^= id; pkey *= 0x100000001b3ULL; }
                if (!pigeonhole_seen_.insert(pkey).second) continue;
                std::vector<Literal> lits;
                lits.reserve(k * (k - 1) / 2);
                for (size_t i = 0; i < k; ++i) {
                    for (size_t j = i + 1; j < k; ++j) {
                        CCEquality* eq = get_or_create_eq(rvec[i], rvec[j]);
                        if (eq) lits.push_back(eq->get_pos_lit());
                    }
                }
                auto* ann = engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Array, "extFiniteCard");
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                last_fc_epoch_ = UINT64_MAX;
                if (cls && (cls->empty() || engine_.has_conflict())) return cls;
                return nullptr; // settle lower stratum before proceeding to higher strata
            }
        }
    }
    if (cand_pairs.empty()) return nullptr;
    // Sort candidate disequal array pairs strictly by ascending stratification level flevel(S).
    std::stable_sort(cand_pairs.begin(), cand_pairs.end(), [this](const auto& x, const auto& y) {
        return sort_levels_.level(x.first->sort()) < sort_levels_.level(y.first->sort());
    });
    // Pre-index select terms by array rep for O(1) already-witnessed check
    get_selects_by_rep();
    // Pre-index direct 1-store edges between array reps
    std::unordered_map<uint64_t, CCAppTerm*> direct_store;
    for (CCAppTerm* sto : stores_) {
        CCTerm* ra = sto->arg(0)->rep();
        CCTerm* rb = sto->rep();
        if (ra != rb) direct_store.emplace(unordered_pair_key(ra->id(), rb->id()), sto);
    }
    // Build WeakCongruencePath lazily at most once for all candidate pairs!
    std::optional<WeakCongruencePath> lazy_wcp;
    for (auto [a, b] : cand_pairs) {
            uint64_t key = unordered_pair_key(a->id(), b->id());
            if (ext_seen_.count(key)) continue;
            // Skip extDiff temporarily if an existing index k already witnesses select(a, k) != select(b, k).
            // Do NOT insert `key` into ext_seen_ when skipping, because the disequality may vanish on backtrack!
            bool already_witnessed = false;
            if (const auto* ia = find_selects_for_rep(a->rep()), *ib = find_selects_for_rep(b->rep());
                ia && ib) {
                for (CCAppTerm* sa : *ia) {
                    for (CCAppTerm* sb : *ib) {
                        if (sa->arg(1)->rep() == sb->arg(1)->rep() && cc_.are_disequal(sa, sb)) {
                            already_witnessed = true;
                            break;
                        }
                    }
                    if (already_witnessed) break;
                }
            }
            if (already_witnessed) continue;
            // 1-store extensionality: if b == store(a, k, v), b = a \/ select(a, k) != v (no fresh @diff term!)
            if (auto sit = direct_store.find(unordered_pair_key(a->rep()->id(), b->rep()->id()));
                sit != direct_store.end()) {
                CCAppTerm* sto = sit->second;
                uint64_t skey = key ^ (static_cast<uint64_t>(sto->id()) * 0x9e3779b97f4a7c15ULL);
                if (!ext_seen_.insert(skey).second) continue;
                CCTerm* base = sto->arg(0);
                CCTerm* k = sto->arg(1);
                CCTerm* v = sto->arg(2);
                bool a_is_base = (a->rep() == base->rep());
                CCTerm* ab_base = a_is_base ? a : b;
                CCTerm* ab_sto = a_is_base ? b : a;
                CCTerm* sel_base_k = get_or_create_select(base, k);
                std::vector<Literal> lits;
                CCEquality* ab_eq = get_or_create_eq(a, b);
                if (ab_eq) lits.push_back(ab_eq->get_pos_lit());
                if (ab_base != base) {
                    CCEquality* eq1 = get_or_create_eq(ab_base, base);
                    if (eq1) lits.push_back(eq1->get_neg_lit());
                }
                if (ab_sto != sto) {
                    CCEquality* eq2 = get_or_create_eq(ab_sto, sto);
                    if (eq2) lits.push_back(eq2->get_neg_lit());
                }
                CCEquality* kv_eq = get_or_create_eq(sel_base_k, v);
                if (kv_eq) lits.push_back(kv_eq->get_neg_lit());
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::Array, "extStore1",
                    std::vector<Term*>{a->flat_term(), b->flat_term()});
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                continue;
            }
            // Multi-store weak-equivalence extensionality (`weakeqExt`, Hoenicke-Schindler IJCAR 2018):
            // Avoids minting a fresh `@diff(a, b)` Skolem term when a primary store path connects `a` and `b`.
            if (!stores_.empty()) {
                if (!lazy_wcp) lazy_wcp.emplace(cc_, stores_);
                WeakCongruencePath& wcp = *lazy_wcp;
                if (wcp.same_primary_component(a, b)) {
                    auto pr = wcp.find_primary_path(a, b);
                    if (pr.found && pr.store_indices.size() >= 2 && pr.store_indices.size() <= 4) {
                        uint64_t pkey = hash_weak_segment(key ^ 0x4488cc11aa55ee22ULL, pr.segment, pr.true_reasons);
                        if (ext_seen_.insert(pkey).second) {
                            std::vector<Literal> lits;
                            std::unordered_set<Literal, LiteralHash> seen_l;
                            auto add_lit = [&](Literal l) {
                                if (!l.is_null() && seen_l.insert(l).second) lits.push_back(l);
                            };
                            CCEquality* ab_eq = get_or_create_eq(a, b);
                            if (ab_eq) add_lit(ab_eq->get_pos_lit());
                            for (Literal lr : pr.true_reasons) add_lit(lr.negate());
                            for (CCTerm* k : pr.store_indices) {
                                CCTerm* sa = get_or_create_select(a, k);
                                CCTerm* sb = get_or_create_select(b, k);
                                CCEquality* s_eq = get_or_create_eq(sa, sb);
                                if (s_eq) add_lit(s_eq->get_neg_lit());
                            }
                            auto* ann = engine_.own_annotation<CCAnnotation>(
                                CCAnnotation::Kind::Array, "weakeqExt",
                                std::vector<Term*>{a->flat_term(), b->flat_term()});
                            ann->add_path(std::move(pr.segment));
                            Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                            if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                            continue;
                        }
                    }
                }
            }
            // Bool-indexed array extensionality: enumerate {true, false} instead of minting @diff.
            if (a->sort()->real_sort()->args()[0]->is_bool_sort()) {
                ext_seen_.insert(key);
                std::vector<Literal> lits;
                CCEquality* ab_eq = get_or_create_eq(a, b);
                if (ab_eq) lits.push_back(ab_eq->get_pos_lit());
                for (CCTerm* kcc : {cc_.true_cc(), cc_.false_cc()}) {
                    CCTerm* sa = get_or_create_select(a, kcc);
                    CCTerm* sb = get_or_create_select(b, kcc);
                    CCEquality* s_eq = get_or_create_eq(sa, sb);
                    if (s_eq) lits.push_back(s_eq->get_neg_lit());
                }
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::Array, "extFiniteBool",
                    std::vector<Term*>{a->flat_term(), b->flat_term()});
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                continue;
            }
            // Finite BitVec-indexed array extensionality: enumerate domain elements for small widths (<= 4)!
            auto info_a = bv_arr_info_.find(a->flat_term());
            auto info_b = bv_arr_info_.find(b->flat_term());
            uint32_t idx_bw = (info_a != bv_arr_info_.end()) ? info_a->second.first :
                              (info_b != bv_arr_info_.end()) ? info_b->second.first : 0;
            uint32_t elem_bw = (info_a != bv_arr_info_.end()) ? info_a->second.second :
                               (info_b != bv_arr_info_.end()) ? info_b->second.second : 0;
            if (idx_bw > 0 && idx_bw <= 4) {
                ext_seen_.insert(key);
                uint32_t dom = 1u << idx_bw;
                std::vector<Literal> lits;
                CCEquality* ab_eq = get_or_create_eq(a, b);
                if (ab_eq) lits.push_back(ab_eq->get_pos_lit());
                Sort* is = a->sort()->real_sort()->args()[0];
                for (uint32_t kv = 0; kv < dom; ++kv) {
                    Term* kt = th_.numeral(kv, is);
                    CCTerm* kcc = cc_.get_cc_term(kt);
                    if (!kcc) {
                        kcc = cc_.create_base_term(kt);
                        if (cc_.linar()) cc_.linar()->add_shared_term(kcc, SMTAffineTerm(kt));
                    }
                    CCTerm* sa = get_or_create_select(a, kcc);
                    CCTerm* sb = get_or_create_select(b, kcc);
                    if (elem_bw > 0 && cc_.linar()) {
                        BigInt hi = BigInt::pow2(elem_bw) - BigInt(1);
                        Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
                        FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
                        for (CCTerm* st_cc : {sa, sb}) {
                            SMTAffineTerm low_aff;
                            low_aff.add(Rational::mone(), st_cc->flat_term());
                            Term* lb_t = th_.term(leq_f, th_.numeral(0, th_.int_sort()), st_cc->flat_term());
                            Literal lb = cc_.linar()->create_bound_lit(low_aff, false, true, lb_t);
                            if (!lb.is_null()) engine_.add_formula_clause({lb}, engine_.own_annotation<TautologyAnnotation>("bvRange"));
                            SMTAffineTerm hi_aff(st_cc->flat_term());
                            hi_aff.add(Rational::value_of(hi, BigInt(1)).negate());
                            Term* ub_t = th_.term(leq_f, st_cc->flat_term(), th_.numeral(hi, th_.int_sort()));
                            Literal ub = cc_.linar()->create_bound_lit(hi_aff, false, true, ub_t);
                            if (!ub.is_null()) engine_.add_formula_clause({ub}, engine_.own_annotation<TautologyAnnotation>("bvRange"));
                        }
                    }
                    CCEquality* s_eq = get_or_create_eq(sa, sb);
                    if (s_eq) lits.push_back(s_eq->get_neg_lit());
                }
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::Array, "extFinite",
                    std::vector<Term*>{a->flat_term(), b->flat_term()});
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                continue;
            }
            ext_seen_.insert(key);
            CCTerm* diff = get_or_create_diff(a, b);
            CCTerm* sa = get_or_create_select(a, diff);
            CCTerm* sb = get_or_create_select(b, diff);
            CCEquality* ab_eq = get_or_create_eq(a, b);
            CCEquality* s_eq = get_or_create_eq(sa, sb);
            std::vector<Literal> lits;
            if (ab_eq) lits.push_back(ab_eq->get_pos_lit());
            if (s_eq) lits.push_back(s_eq->get_neg_lit());
            auto* ann = engine_.own_annotation<CCAnnotation>(
                CCAnnotation::Kind::Array, "extDiff",
                std::vector<Term*>{a->flat_term(), b->flat_term()});
            Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
            if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
    }
    return nullptr;
}

Clause* ArrayTheory::checkpoint() {
    if (stores_.empty() && consts_.empty()) return nullptr;
    uint64_t ep = cc_.array_merge_epoch();
    if (ep == last_cp_epoch_ && selects_.size() == last_cp_selects_ &&
        stores_.size() == last_cp_stores_ && consts_.size() == last_cp_consts_) {
        return nullptr;
    }
    last_cp_epoch_ = ep;
    last_cp_selects_ = selects_.size();
    last_cp_stores_ = stores_.size();
    last_cp_consts_ = consts_.size();
    if (Clause* c = check_read_over_const()) return c;
    return check_read_over_write(false);
}

Clause* ArrayTheory::final_check() {
    if (arrays_.empty()) return nullptr;
    uint64_t ep = cc_.array_merge_epoch();
    size_t nd = cc_.diseq_stack().size();
    if (ep == last_fc_epoch_ && nd == last_fc_diseqs_ &&
        selects_.size() == last_fc_selects_ && stores_.size() == last_fc_stores_ &&
        consts_.size() == last_fc_consts_ && arrays_.size() == last_fc_arrays_) {
        return nullptr;
    }
    last_fc_epoch_ = ep;
    last_fc_diseqs_ = nd;
    last_fc_selects_ = selects_.size();
    last_fc_stores_ = stores_.size();
    last_fc_consts_ = consts_.size();
    last_fc_arrays_ = arrays_.size();
    // Downward read-over-write is only required when const arrays are present (constStore/constarr004..014)
    // to propagate const default values across stores without blowing up pure store-chain QF_ALIA (buggy001)!
    if (!consts_.empty() && !stores_.empty() && !selects_.empty()) {
        get_selects_by_rep();
        size_t n_sto = stores_.size();
        for (size_t si = 0; si < n_sto; ++si) {
            CCAppTerm* sto = stores_[si];
            CCTerm* a = sto->arg(0);
            const auto* sels_ptr = find_selects_for_rep(a->rep());
            if (!sels_ptr) continue;
            CCTerm* i = sto->arg(1);
            CCTerm* v = sto->arg(2);
            const auto& sels = *sels_ptr;
            size_t ns = sels.size();
            for (size_t ri = 0; ri < ns; ++ri) {
                CCAppTerm* sel = sels[ri];
                CCTerm* b = sel->arg(0);
                CCTerm* j = sel->arg(1);
                uint64_t key = pair_key(sel->id(), sto->id()) ^ 0x55aa55aa55aa55aaULL;
                if (!row_seen_.insert(key).second) continue;
                CCTerm* sel_sto_j = get_or_create_select(sto, j);
                if (i->rep() == j->rep()) {
                    if (sel_sto_j->rep() != v->rep()) {
                        std::vector<Literal> lits;
                        CCEquality* ijeq = get_or_create_eq(i, j);
                        if (ijeq) lits.push_back(ijeq->get_neg_lit());
                        CCEquality* sveq = get_or_create_eq(sel_sto_j, v);
                        if (sveq) lits.push_back(sveq->get_pos_lit());
                        auto* ann = engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Array, "selectOverStore");
                        engine_.add_formula_clause(std::move(lits), ann);
                    }
                } else if (sel_sto_j->rep() != sel->rep()) {
                    std::vector<Literal> lits;
                    if (b != a) {
                        CCEquality* beq = get_or_create_eq(b, a);
                        if (beq) lits.push_back(beq->get_neg_lit());
                    }
                    CCEquality* ijeq = get_or_create_eq(i, j);
                    if (ijeq) lits.push_back(ijeq->get_pos_lit());
                    CCEquality* saeq = get_or_create_eq(sel_sto_j, sel);
                    if (saeq) lits.push_back(saeq->get_pos_lit());
                    auto* ann = engine_.own_annotation<CCAnnotation>(CCAnnotation::Kind::Array, "selectOverStore");
                    engine_.add_formula_clause(std::move(lits), ann);
                }
            }
        }
    }
    // Hoenicke-Schindler weak-equivalence checks (readOverWeakEQ, readConstWeakEQ, weakeqExt):
    // Emit proof-path annotated lemmas directly without synthesizing intermediate select(store(...), j) terms!
    if (!stores_.empty() && (!selects_.empty() || !consts_.empty())) {
        WeakCongruencePath wcp(cc_, stores_);
        // 1. readConstWeakEQ: select(a, i) = v when a is weak-i equivalent to const(v)
        for (CCAppTerm* con : consts_) {
            CCTerm* v = con->arg(0);
            for (CCAppTerm* sel : selects_) {
                if (!sel->arg(0)->sort()->equals_sort(con->sort())) continue;
                if (sel->rep() == v->rep()) continue;
                CCTerm* a = sel->arg(0);
                CCTerm* idx = sel->arg(1);
                if (a->rep() == con->rep()) continue; // handled by constArray
                if (!wcp.same_primary_component(a, con)) continue;
                uint64_t key = pair_key(sel->id(), con->id()) ^ 0x22446688aabbccddULL;
                auto pr = wcp.find_weak_path(a, con, idx);
                if (!pr.found) continue;
                uint64_t pkey = hash_weak_segment(key, pr.segment, pr.true_reasons);
                if (!roc_seen_.insert(pkey).second) continue;
                std::vector<Literal> lits;
                std::unordered_set<Literal, LiteralHash> seen_l;
                auto add_lit = [&](Literal l) {
                    if (!l.is_null() && seen_l.insert(l).second) lits.push_back(l);
                };
                CCEquality* sveq = get_or_create_eq(sel, v);
                if (sveq) add_lit(sveq->get_pos_lit());
                for (Literal lr : pr.true_reasons) add_lit(lr.negate());
                for (auto [ia, ib] : pr.index_diseqs) {
                    CCEquality* ieq = get_or_create_eq(ia, ib);
                    if (ieq) add_lit(ieq->get_pos_lit());
                }
                auto* ann = engine_.own_annotation<CCAnnotation>(
                    CCAnnotation::Kind::Array, "readConstWeakEQ",
                    std::vector<Term*>{a->flat_term(), con->flat_term(), idx->flat_term()});
                ann->add_path(std::move(pr.segment));
                Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
            }
        }
        // 2. readOverWeakEQ: select(a, i) = select(b, j) when i.rep == j.rep and a ~_i b
        // Bucket selects by index representative ID in deterministic order to avoid O(S^2) scanning & ASLR jitter!
        std::map<uint32_t, std::vector<CCAppTerm*>> sels_by_idx;
        for (CCAppTerm* sel : selects_) {
            sels_by_idx[sel->arg(1)->rep()->id()].push_back(sel);
        }
        for (const auto& [idx_rep, bucket] : sels_by_idx) {
            (void)idx_rep;
            size_t nb = bucket.size();
            if (nb < 2) continue;
            for (size_t s1 = 0; s1 < nb; ++s1) {
                CCAppTerm* sel1 = bucket[s1];
                CCTerm* a = sel1->arg(0);
                CCTerm* i = sel1->arg(1);
                for (size_t s2 = s1 + 1; s2 < nb; ++s2) {
                    CCAppTerm* sel2 = bucket[s2];
                    CCTerm* b = sel2->arg(0);
                    CCTerm* j = sel2->arg(1);
                    if (!a->sort()->equals_sort(b->sort())) continue;
                    if (a->rep() == b->rep() || sel1->rep() == sel2->rep()) continue;
                    if (!wcp.same_primary_component(a, b)) continue;
                    uint64_t key = unordered_pair_key(sel1->id(), sel2->id()) ^ 0x77553311ffeeddccULL;
                    auto pr = wcp.find_weak_path(a, b, i);
                    if (!pr.found) continue;
                    uint64_t pkey = hash_weak_segment(key, pr.segment, pr.true_reasons);
                    if (!row_seen_.insert(pkey).second) continue;
                    std::vector<Literal> lits;
                    std::unordered_set<Literal, LiteralHash> seen_l;
                    auto add_lit = [&](Literal l) {
                        if (!l.is_null() && seen_l.insert(l).second) lits.push_back(l);
                    };
                    CCEquality* veq = get_or_create_eq(sel1, sel2);
                    if (veq) add_lit(veq->get_pos_lit());
                    if (i != j) {
                        CCEquality* ijeq = get_or_create_eq(i, j);
                        if (ijeq) add_lit(ijeq->get_neg_lit());
                    }
                    for (Literal lr : pr.true_reasons) add_lit(lr.negate());
                    for (auto [ia, ib] : pr.index_diseqs) {
                        CCEquality* ieq = get_or_create_eq(ia, ib);
                        if (ieq) add_lit(ieq->get_pos_lit());
                    }
                    auto* ann = engine_.own_annotation<CCAnnotation>(
                        CCAnnotation::Kind::Array, "readOverWeakEQ",
                        std::vector<Term*>{a->flat_term(), b->flat_term(), i->flat_term()});
                    ann->add_path(std::move(pr.segment));
                    Clause* cls = engine_.add_formula_clause(std::move(lits), ann);
                    if (cls && (cls->empty() || engine_.has_conflict())) { last_fc_epoch_ = UINT64_MAX; return cls; }
                }
            }
        }
    }
    if (Clause* c = check_read_over_const()) return c;
    // When const arrays are absent, Hoenicke-Schindler readOverWeakEQ handles differing-index
    // store chains directly without creating intermediate select(store(...), j) terms (buggy001!).
    if (Clause* c = check_read_over_write(!consts_.empty())) return c;
    if (Clause* c = check_extensionality()) return c;
    return cc_.drain_merges();
}

void ArrayTheory::backtrack_all() {
    last_fc_epoch_ = UINT64_MAX;
}

void ArrayTheory::push() {
    select_marks_.push_back(selects_.size());
    store_marks_.push_back(stores_.size());
    const_marks_.push_back(consts_.size());
    diff_marks_.push_back(diffs_.size());
    array_marks_.push_back(arrays_.size());
}

void ArrayTheory::pop() {
    selects_.resize(select_marks_.back()); select_marks_.pop_back();
    stores_.resize(store_marks_.back()); store_marks_.pop_back();
    consts_.resize(const_marks_.back()); const_marks_.pop_back();
    diffs_.resize(diff_marks_.back()); diff_marks_.pop_back();
    size_t am = array_marks_.back(); array_marks_.pop_back();
    while (arrays_.size() > am) {
        arr_registered_.erase(arrays_.back()->id());
        arrays_.pop_back();
    }
    row_seen_.clear();
    roc_seen_.clear();
    ext_seen_.clear();
    pigeonhole_seen_.clear();
    last_cp_epoch_ = UINT64_MAX;
    last_sbr_epoch_ = UINT64_MAX;
    last_fc_epoch_ = UINT64_MAX;
}

} // namespace helix
