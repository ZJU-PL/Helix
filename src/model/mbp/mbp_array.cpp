#include "model/mbp/mbp_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <cstddef>
#include <deque>
#include <string>
#include <utility>
#include <vector>

namespace helix::mbp {

namespace detail {

// Extract base array and (index, value) write chain from `store(... store(base, i_1, v_1) ..., i_k, v_k)`.
// `writes` is ordered innermost-to-outermost.
Term* peel_store_chain(Term* t, std::vector<std::pair<Term*, Term*>>& writes) {
    writes.clear();
    Term* cur = strip_ann(t);
    while (cur && cur->is_application() && cur->as_app()->function()->name() == smtlib::STORE &&
           cur->as_app()->num_params() == 3) {
        auto* app = cur->as_app();
        writes.emplace_back(strip_ann(app->param(1)), strip_ann(app->param(2)));
        cur = strip_ann(app->param(0));
    }
    std::reverse(writes.begin(), writes.end());
    return cur;
}

// Bottom-up read-over-write normalization on all terms in `lits` touching `elim_set`:
// - `(select (const d) j)` -> `d`
// - `(select (store arr i v) j)`:
//     if M(i) == M(j): emit `(= i j)` and replace with `v`
//     else:            emit `(not (= i j))` and replace with `(select arr j)`
void normalize_array_row(Theory& th,
                         const MbpEval& meval,
                         std::vector<Term*>& lits,
                         const TermSet& elim_set,
                         bool normalize_all_stores) {
    bool changed = true;
    int guard = 0;
    while (changed && guard++ < 64) {
        changed = false;
        std::vector<Term*> extra;
        TermSet extra_seen;
        for (Term*& lit : lits) {
            if (!normalize_all_stores && !contains_any(lit, elim_set)) continue;
            Term* nl = transform_term(th, lit, [&](Term* t) -> Term* {
                if (!t || !t->is_application()) return t;
                auto* app = t->as_app();
                if (app->function()->name() != smtlib::SELECT || app->num_params() != 2) return t;
                Term* arr = strip_ann(app->param(0));
                Term* idx = strip_ann(app->param(1));
                if (!arr->is_application()) return t;
                auto* aa = arr->as_app();
                std::string_view anm = aa->function()->name();
                if (anm == smtlib::CONST_SYM && aa->num_params() == 1) {
                    changed = true;
                    return aa->param(0);
                }
                if (anm == smtlib::STORE && aa->num_params() == 3) {
                    if (!normalize_all_stores && !contains_any(t, elim_set)) return t;
                    Term* si = strip_ann(aa->param(1));
                    Term* sv = strip_ann(aa->param(2));
                    Term* inner = strip_ann(aa->param(0));
                    changed = true;
                    if (si == idx) return sv;
                    Term* siv = meval.eval(si);
                    Term* idxv = meval.eval(idx);
                    if (values_equal(th, siv, idxv)) {
                        Term* eq = simplify_mbp_term(th, th.mk_eq(si, idx));
                        if (eq != th.true_term() && extra_seen.insert(eq).second) extra.push_back(eq);
                        return sv;
                    } else {
                        Term* neq = simplify_mbp_term(th, th.mk_not(th.mk_eq(si, idx)));
                        if (neq != th.true_term() && extra_seen.insert(neq).second) extra.push_back(neq);
                        return th.term(th.get_select_fun(inner->sort()), inner, idx);
                    }
                }
                return t;
            });
            lit = simplify_mbp_term(th, nl);
        }
        for (Term* e : extra) lits.push_back(e);
        dedup_and_clean_lits(th, lits);
    }
}

// Normalize store-on-keep-array-with-elim-index patterns:
//  - read-over-write `(select (store a i v) j)` even when `a` is kept and `i`/`v` is eliminated
//  - redundant overwrite `(store (store a i1 v1) i2 v2)` when M(i1) == M(i2)
//  - same-base kept-array store equalities `(= (store a i v) a)` -> `(= v (select a i))`
//  - kept-array store equality propagation `(= b (store a i v))` into `(select b j)`
void normalize_kept_array_stores(Theory& th,
                                 const MbpEval& meval,
                                 std::vector<Term*>& lits,
                                 const TermSet& elim_set) {
    bool changed = true;
    int guard = 0;
    TermSet propagated_selects;
    while (changed && guard++ < 16) {
        changed = false;
        normalize_array_row(th, meval, lits, elim_set, false);

        // 1. Redundant store-over-store overwrite when indices match in model.
        std::vector<Term*> extra;
        TermSet extra_seen;
        for (Term*& lit : lits) {
            if (!contains_any(lit, elim_set)) continue;
            Term* nl = transform_term(th, lit, [&](Term* t) -> Term* {
                if (!t || !t->is_application()) return t;
                auto* app = t->as_app();
                if (app->function()->name() != smtlib::STORE || app->num_params() != 3) return t;
                Term* inner = strip_ann(app->param(0));
                if (!inner->is_application() || inner->as_app()->function()->name() != smtlib::STORE ||
                    inner->as_app()->num_params() != 3) return t;
                if (!contains_any(t, elim_set)) return t;
                Term* i2 = strip_ann(app->param(1));
                Term* v2 = strip_ann(app->param(2));
                Term* i1 = strip_ann(inner->as_app()->param(1));
                Term* base = strip_ann(inner->as_app()->param(0));
                if (values_equal(th, meval.eval(i1), meval.eval(i2))) {
                    changed = true;
                    Term* eq = simplify_mbp_term(th, th.mk_eq(i1, i2));
                    if (eq != th.true_term() && extra_seen.insert(eq).second) extra.push_back(eq);
                    return th.term(app->function(), base, i2, v2);
                }
                return t;
            });
            lit = simplify_mbp_term(th, nl);
        }
        for (Term* e : extra) lits.push_back(e);
        if (!extra.empty()) dedup_and_clean_lits(th, lits);

        // 2. Same-base store equalities on kept arrays touching elim_set:
        //    (= (store ... base ...) (store ... base ...)) <=> /\_{k in keys} (= (select lhs k) (select rhs k))
        for (size_t i = 0; i < lits.size(); ++i) {
            if (!contains_any(lits[i], elim_set)) continue;
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lits[i], neg, lhs, rhs) || neg) continue;
            if (!lhs->sort()->real_sort()->is_array_sort()) continue;
            std::vector<std::pair<Term*, Term*>> wl, wr;
            Term* bl = peel_store_chain(lhs, wl);
            Term* br = peel_store_chain(rhs, wr);
            if (bl == br && (!wl.empty() || !wr.empty())) {
                FunctionSymbol* sel_f = th.get_select_fun(lhs->sort());
                std::vector<Term*> keys;
                TermSet seen_k;
                for (const auto& [k, _] : wl) {
                    if (seen_k.insert(k).second) keys.push_back(k);
                }
                for (const auto& [k, _] : wr) {
                    if (seen_k.insert(k).second) keys.push_back(k);
                }
                lits.erase(lits.begin() + static_cast<std::ptrdiff_t>(i));
                for (Term* k : keys) {
                    lits.push_back(simplify_mbp_term(th, th.mk_eq(th.term(sel_f, lhs, k), th.term(sel_f, rhs, k))));
                }
                normalize_array_row(th, meval, lits, elim_set, false);
                changed = true;
                break;
            }
        }
        if (changed) continue;

        // 3. Propagate `(= kept_arr (store base i v))` (touching elim_set) into `(select kept_arr j)`
        //    so ROW exposes `i = j` / `i != j` splits and eliminates `i` / `v` cleanly!
        std::vector<std::pair<Term*, Term*>> kept_store_defs;
        for (Term* lit : lits) {
            if (!contains_any(lit, elim_set)) continue;
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lit, neg, lhs, rhs) || neg) continue;
            if (!lhs->sort()->real_sort()->is_array_sort()) continue;
            auto is_store_app = [](Term* t) {
                return t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE &&
                       t->as_app()->num_params() == 3;
            };
            if (!is_store_app(lhs) && is_store_app(rhs) && !elim_set.count(lhs) && !contains_term(rhs, lhs)) {
                kept_store_defs.emplace_back(lhs, rhs);
            } else if (!is_store_app(rhs) && is_store_app(lhs) && !elim_set.count(rhs) && !contains_term(lhs, rhs)) {
                kept_store_defs.emplace_back(rhs, lhs);
            }
        }
        if (!kept_store_defs.empty()) {
            for (Term*& lit : lits) {
                Term* nl = transform_term(th, lit, [&](Term* t) -> Term* {
                    if (!t || !t->is_application()) return t;
                    auto* app = t->as_app();
                    if (app->function()->name() != smtlib::SELECT || app->num_params() != 2) return t;
                    if (!propagated_selects.insert(t).second) return t;
                    Term* arr = strip_ann(app->param(0));
                    for (const auto& [karr, sdef] : kept_store_defs) {
                        if (arr == karr) {
                            changed = true;
                            return th.term(app->function(), sdef, app->param(1));
                        }
                    }
                    return t;
                });
                lit = simplify_mbp_term(th, nl);
            }
            if (changed) normalize_array_row(th, meval, lits, elim_set, false);
        }
    }
}

} // namespace detail

namespace {

using namespace detail;

// Check if `target` ONLY occurs as `param(0)` of `(select target idx)` (and nowhere inside `idx` or elsewhere).
bool occurs_only_as_select_base(Term* root, Term* target) {
    if (!root || !target) return true;
    std::vector<Term*> stk{root};
    TermSet vis;
    while (!stk.empty()) {
        Term* t = strip_ann(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t == target) return false;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::SELECT && app->num_params() == 2 &&
                strip_ann(app->param(0)) == target) {
                stk.push_back(app->param(1));
                continue;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) stk.push_back(v);
            stk.push_back(t->as_let()->subterm());
        }
    }
    return true;
}

// Find a witness index term (or concrete index value) where M(select(lhs, k)) != M(select(rhs, k)).
// Sets `out_is_fresh_val = true` if the returned Term* is a concrete model constant that should
// be wrapped in a fresh index variable rather than used as an existing symbolic cube term.
Term* find_array_diff_witness(Theory& th,
                              const MbpEval& meval,
                              Term* lhs,
                              Term* rhs,
                              const std::vector<Term*>& lits,
                              const TermSet& elim_set,
                              bool& out_is_fresh_val) {
    out_is_fresh_val = false;
    Sort* arr_s = lhs->sort()->real_sort();
    Sort* idx_s = arr_s->args()[0]->real_sort();
    FunctionSymbol* sel_f = th.get_select_fun(arr_s);

    auto differs_at = [&](Term* idx) -> bool {
        Term* vl = meval.eval(th.term(sel_f, lhs, idx));
        Term* vr = meval.eval(th.term(sel_f, rhs, idx));
        return !values_equal(th, vl, vr);
    };

    // 1. Try existing index terms appearing in the cube (preferring elim-free terms).
    std::vector<Term*> cand_clean, cand_other;
    TermSet seen_cand;
    {
        TermSet vis;
        std::vector<Term*> stk(lits.begin(), lits.end());
        while (!stk.empty()) {
            Term* t = strip_ann(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->sort()->real_sort()->equals_sort(idx_s) && !t->sort()->is_bool_sort()) {
                if (seen_cand.insert(t).second) {
                    if (!contains_any(t, elim_set)) cand_clean.push_back(t);
                    else cand_other.push_back(t);
                }
            }
            if (t->is_application()) {
                for (Term* p : t->as_app()->parameters()) stk.push_back(p);
            }
        }
    }
    for (Term* c : cand_clean) {
        if (differs_at(c)) return c;
    }
    for (Term* c : cand_other) {
        if (differs_at(c)) return c;
    }

    // 2. Inspect concrete store keys in M(lhs) and M(rhs).
    Term* ml = meval.eval(lhs);
    Term* mr = meval.eval(rhs);
    std::vector<std::pair<Term*, Term*>> el, er;
    Term *bl = nullptr, *br = nullptr;
    decompose_array_model(ml, el, bl);
    decompose_array_model(mr, er, br);
    std::vector<Term*> model_keys;
    for (const auto& [k, _] : el) model_keys.push_back(k);
    for (const auto& [k, _] : er) model_keys.push_back(k);
    for (Term* k : model_keys) {
        if (differs_at(k)) {
            out_is_fresh_val = true;
            return k;
        }
    }

    // 3. Mint a fresh concrete index outside `model_keys` (when const defaults differ).
    auto key_used = [&](Term* k) {
        for (Term* mk : model_keys) {
            if (values_equal(th, mk, k)) return true;
        }
        return false;
    };
    if (idx_s->is_int_sort() || idx_s->is_real_sort()) {
        for (int64_t v = 0; v < 256; ++v) {
            Term* kc = th.constant(Rational::value_of(v), idx_s);
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
        Rational max_k = Rational::zero();
        for (Term* mk : model_keys) {
            Rational r;
            if (extract_rational(mk, r) && r > max_k) max_k = r;
        }
        Term* kc = th.constant(max_k.add(Rational::one()), idx_s);
        if (differs_at(kc)) {
            out_is_fresh_val = true;
            return kc;
        }
    } else if (idx_s->is_bitvec_sort()) {
        uint32_t w = idx_s->bitvec_width();
        uint64_t lim = (w >= 8) ? 256ULL : (1ULL << w);
        for (uint64_t v = 0; v < lim; ++v) {
            Term* kc = th.bitvec_const(BigInt(v), w);
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
    } else if (idx_s->is_bool_sort()) {
        for (Term* kc : {static_cast<Term*>(th.false_term()), static_cast<Term*>(th.true_term())}) {
            if (differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
    } else if (idx_s->is_datatype_sort()) {
        // Enumerate concrete constructor terms of `idx_s` to find a witness distinct from `model_keys`.
        for (Term* kc : enumerate_dt_ground_values(th, idx_s, 64)) {
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
        // For recursive/numeric DTs where all small terms were in `model_keys`, build a deeper/larger witness.
        SortSymbol* dsym = idx_s->symbol();
        const auto& ctors = dsym->dt_constructors();
        for (size_t ci = 0; ci < ctors.size(); ++ci) {
            if (ctors[ci].selectors.empty()) continue;
            FunctionSymbol* cfn = th.instantiate_dt_constructor(dsym, ci, idx_s->args());
            std::vector<Term*> args;
            bool built_larger = false;
            bool ok = true;
            for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, idx_s->args());
                Sort* fs = sel->return_sort()->real_sort();
                if ((fs->is_int_sort() || fs->is_real_sort()) && !built_larger) {
                    Rational max_f = Rational::zero();
                    for (Term* mk : model_keys) {
                        if (mk && mk->is_application() && mk->as_app()->function()->name() == ctors[ci].name &&
                            si < mk->as_app()->num_params()) {
                            Rational r;
                            if (extract_rational(mk->as_app()->param(si), r) && r > max_f) max_f = r;
                        }
                    }
                    args.push_back(th.constant(max_f.add(Rational::one()), fs));
                    built_larger = true;
                } else if (fs->equals_sort(idx_s) && !model_keys.empty()) {
                    // Wrap the largest existing DT key (by DAG size) to strictly exceed all model keys!
                    Term* deepest = model_keys[0];
                    size_t best_sz = dag_size(deepest);
                    for (Term* mk : model_keys) {
                        size_t sz = dag_size(mk);
                        if (sz > best_sz) { best_sz = sz; deepest = mk; }
                    }
                    args.push_back(deepest);
                    built_larger = true;
                } else if (fs->is_bool_sort()) {
                    args.push_back(th.false_term());
                } else if (fs->is_int_sort() || fs->is_real_sort()) {
                    args.push_back(th.constant(Rational::zero(), fs));
                } else if (fs->is_bitvec_sort()) {
                    args.push_back(th.bitvec_const(BigInt(0), fs->bitvec_width()));
                } else if (fs->is_datatype_sort()) {
                    auto sub_vals = enumerate_dt_ground_values(th, fs, 1);
                    if (sub_vals.empty()) { ok = false; break; }
                    args.push_back(sub_vals[0]);
                } else {
                    ok = false;
                    break;
                }
            }
            if (ok && built_larger) {
                Term* kc = th.term(cfn, args);
                if (!key_used(kc) && differs_at(kc)) {
                    out_is_fresh_val = true;
                    return kc;
                }
            }
        }
    }

    // 4. General fallback for uninterpreted-sort (or complex DT/Array) index sorts:
    //    when base const-array defaults differ, emit a fresh model witness distinct from all
    //    model keys so `project_array_cube` introduces a fresh symbolic index variable instead of failing.
    if (bl && br && bl->is_application() && br->is_application() &&
        bl->as_app()->function()->name() == smtlib::CONST_SYM &&
        br->as_app()->function()->name() == smtlib::CONST_SYM &&
        bl->as_app()->num_params() == 1 && br->as_app()->num_params() == 1 &&
        !values_equal(th, bl->as_app()->param(0), br->as_app()->param(0))) {
        static uint64_t s_arr_diff_uid = 0;
        for (int tries = 0; tries < 16; ++tries) {
            std::string nm = "@mbp_idx_w_" + std::to_string(++s_arr_diff_uid);
            Term* kc = th.term(th.get_or_create_model_value(nm, idx_s));
            if (!key_used(kc) && differs_at(kc)) {
                out_is_fresh_val = true;
                return kc;
            }
        }
    }
    return nullptr;
}

} // namespace

// ---------------------- project_array_cube ----------------------

bool project_array_cube(Theory& th,
                        const EvalFn& eval_fn,
                        const std::vector<Term*>& literals,
                        const std::vector<Term*>& elim_vars,
                        std::vector<Term*>& out_literals,
                        std::vector<Term*>* out_fresh_vars,
                        detail::TermMap* out_fresh_vals) {
    using namespace detail;
    out_literals.clear();
    MbpEval meval(th, eval_fn, out_fresh_vals);
    std::vector<Term*> cur = literals;
    dedup_and_clean_lits(th, cur);

    std::deque<Term*> arr_queue;
    TermSet arr_elim_set;
    for (Term* v : elim_vars) {
        if (v && v->sort()->real_sort()->is_array_sort() && arr_elim_set.insert(v).second) {
            arr_queue.push_back(v);
        }
    }
    if (arr_queue.empty()) {
        out_literals = std::move(cur);
        return true;
    }

    std::vector<Term*> local_fresh_vars;
    auto register_fresh = [&](Term* fv, Term* fval) {
        meval.set_fresh(fv, fval);
        if (fv->sort()->real_sort()->is_array_sort()) {
            if (arr_elim_set.insert(fv).second) arr_queue.push_back(fv);
        } else {
            local_fresh_vars.push_back(fv);
        }
    };

    size_t steps = 0;
    constexpr size_t kMaxArrSteps = 256;

    while (!arr_queue.empty() && steps++ < kMaxArrSteps) {
        normalize_cube_for_elim(th, meval, cur, arr_elim_set);
        normalize_array_row(th, meval, cur, arr_elim_set, true);
        apply_exact_eq_substitutions(th, cur, arr_elim_set);
        normalize_array_row(th, meval, cur, arr_elim_set, true);

        Term* a = arr_queue.front();
        arr_queue.pop_front();
        if (!arr_elim_set.count(a)) continue;

        bool still_present = false;
        for (Term* l : cur) {
            if (contains_term(l, a)) { still_present = true; break; }
        }
        if (!still_present) {
            arr_elim_set.erase(a);
            continue;
        }

        Sort* arr_s = a->sort()->real_sort();
        Sort* elem_s = arr_s->args()[1];
        FunctionSymbol* sel_f = th.get_select_fun(arr_s);
        FunctionSymbol* sto_f = th.get_store_fun(arr_s);

        // Phase 1: Eliminate array equalities & disequalities involving `a`.
        bool eliminated_a = false;
        bool arr_eq_progress = true;
        int eq_guard = 0;
        while (arr_eq_progress && !eliminated_a && eq_guard++ < 32) {
            arr_eq_progress = false;
            normalize_array_row(th, meval, cur, arr_elim_set);

            for (size_t i = 0; i < cur.size(); ++i) {
                bool neg = false;
                Term *lhs = nullptr, *rhs = nullptr;
                if (!parse_eq_lit(cur[i], neg, lhs, rhs)) continue;
                if (!lhs->sort()->real_sort()->is_array_sort()) continue;
                if (!contains_term(lhs, a) && !contains_term(rhs, a)) continue;

                if (!neg) {
                    // Direct equality `a = other`
                    if (lhs == a && !contains_term(rhs, a)) {
                        TermMap sub{{a, rhs}};
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                        arr_elim_set.erase(a);
                        normalize_array_row(th, meval, cur, arr_elim_set, true);
                        eliminated_a = true;
                        break;
                    }
                    if (rhs == a && !contains_term(lhs, a)) {
                        TermMap sub{{a, lhs}};
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                        arr_elim_set.erase(a);
                        normalize_array_row(th, meval, cur, arr_elim_set, true);
                        eliminated_a = true;
                        break;
                    }

                    std::vector<std::pair<Term*, Term*>> wl, wr;
                    Term* bl = peel_store_chain(lhs, wl);
                    Term* br = peel_store_chain(rhs, wr);

                    // Same-base store equality: store(...a...) = store(...a...)
                    if (bl == a && br == a) {
                        std::vector<Term*> keys;
                        TermSet seen_k;
                        for (const auto& [k, _] : wl) {
                            if (seen_k.insert(k).second) keys.push_back(k);
                        }
                        for (const auto& [k, _] : wr) {
                            if (seen_k.insert(k).second) keys.push_back(k);
                        }
                        cur.erase(cur.begin() + static_cast<std::ptrdiff_t>(i));
                        for (Term* k : keys) {
                            cur.push_back(simplify_mbp_term(th, th.mk_eq(th.term(sel_f, lhs, k), th.term(sel_f, rhs, k))));
                        }
                        normalize_array_row(th, meval, cur, arr_elim_set);
                        arr_eq_progress = true;
                        break;
                    }

                    // Store-chain inversion: (= (store inner idx val) other) where `a` is the base
                    // of `lhs` (or `rhs`) and `a` does not occur in `other`, `idx`, or `val`.
                    auto try_invert_store_eq = [&](Term* s_side, Term* o_side) -> bool {
                        if (!s_side->is_application() ||
                            s_side->as_app()->function()->name() != smtlib::STORE ||
                            s_side->as_app()->num_params() != 3) {
                            return false;
                        }
                        std::vector<std::pair<Term*, Term*>> ws;
                        if (peel_store_chain(s_side, ws) != a) return false;
                        if (contains_term(o_side, a)) return false;
                        Term* inner = strip_ann(s_side->as_app()->param(0));
                        Term* idx = strip_ann(s_side->as_app()->param(1));
                        Term* val = strip_ann(s_side->as_app()->param(2));
                        if (contains_term(idx, a) || !occurs_only_as_select_base(val, a)) return false;

                        // Exact equivalence:
                        //   store(inner, idx, val) = o_side
                        //   <=> select(o_side, idx) = val /\ exists w. inner = store(o_side, idx, w)
                        Term* w = th.create_fresh_term_variable("mbp_arr", elem_s);
                        Term* w_val = meval.eval(th.term(sel_f, inner, idx));
                        register_fresh(w, w_val);
                        cur[i] = simplify_mbp_term(th, th.mk_eq(inner, th.term(sto_f, o_side, idx, w)));
                        cur.push_back(simplify_mbp_term(th, th.mk_eq(th.term(sel_f, o_side, idx), val)));
                        return true;
                    };
                    if (try_invert_store_eq(lhs, rhs) || try_invert_store_eq(rhs, lhs)) {
                        normalize_array_row(th, meval, cur, arr_elim_set);
                        arr_eq_progress = true;
                        break;
                    }
                } else {
                    // Array disequality: (not (= lhs rhs)) -> (not (= (select lhs k) (select rhs k)))
                    bool is_fresh_val = false;
                    Term* wit = find_array_diff_witness(th, meval, lhs, rhs, cur, arr_elim_set, is_fresh_val);
                    if (!wit) return false;
                    Term* idx_term = wit;
                    if (is_fresh_val) {
                        Sort* idx_s = lhs->sort()->real_sort()->args()[0];
                        Term* kv = th.create_fresh_term_variable("mbp_idx", idx_s);
                        register_fresh(kv, wit);
                        idx_term = kv;
                    }
                    FunctionSymbol* lsel = th.get_select_fun(lhs->sort());
                    cur[i] = simplify_mbp_term(th, th.mk_not(th.mk_eq(th.term(lsel, lhs, idx_term),
                                                                      th.term(lsel, rhs, idx_term))));
                    normalize_array_row(th, meval, cur, arr_elim_set);
                    arr_eq_progress = true;
                    break;
                }
            }
        }
        if (eliminated_a) continue;

        // Phase 2: Flatten nested selects `(select a (... (select a s) ...))` innermost-first.
        bool flat_progress = true;
        int flat_guard = 0;
        while (flat_progress && flat_guard++ < 32) {
            flat_progress = false;
            Term* inner_sel = nullptr;
            // Search for any `(select a s)` that appears INSIDE the index of another `(select a t)`.
            auto find_nested = [&](Term* root) {
                TermSet vis;
                std::vector<std::pair<Term*, bool>> stk{{root, false}};
                while (!stk.empty() && !inner_sel) {
                    auto [t, in_a_idx] = stk.back();
                    stk.pop_back();
                    t = strip_ann(t);
                    if (!t) continue;
                    if (!in_a_idx && !vis.insert(t).second) continue;
                    if (t->is_application()) {
                        auto* app = t->as_app();
                        if (app->function()->name() == smtlib::SELECT && app->num_params() == 2 &&
                            strip_ann(app->param(0)) == a) {
                            Term* idx = strip_ann(app->param(1));
                            if (in_a_idx && !contains_term(idx, a)) {
                                inner_sel = t;
                                return;
                            }
                            stk.emplace_back(idx, true);
                            continue;
                        }
                        for (Term* p : app->parameters()) stk.emplace_back(p, in_a_idx);
                    }
                }
            };
            for (Term* l : cur) {
                find_nested(l);
                if (inner_sel) break;
            }
            if (inner_sel) {
                Term* e = th.create_fresh_term_variable("mbp_sel", elem_s);
                register_fresh(e, meval.eval(inner_sel));
                TermMap sub{{inner_sel, e}};
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                cur.push_back(simplify_mbp_term(th, th.mk_eq(inner_sel, e)));
                flat_progress = true;
            }
        }

        // Phase 3: Check if `a` now occurs ONLY as base of `(select a t_k)`.
        bool pure_selects = true;
        for (Term* l : cur) {
            if (!occurs_only_as_select_base(l, a)) {
                pure_selects = false;
                break;
            }
        }
        if (!pure_selects) {
            // Sound fallback when `a` is trapped inside an opaque UF or nested non-select context:
            // substitute its concrete model value if available.
            Term* ma = meval.eval(a);
            if (ma && is_concrete_value_term(th, ma)) {
                TermMap sub{{a, ma}};
                for (Term*& l : cur) l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
                arr_elim_set.erase(a);
                normalize_array_row(th, meval, cur, arr_elim_set);
                continue;
            }
            return false;
        }

        // Phase 4: Ackermann / index-equality projection!
        // Collect all distinct `(select a t_1), ..., (select a t_m)`.
        std::vector<Term*> select_terms;
        TermSet seen_sel;
        {
            TermSet vis;
            std::vector<Term*> stk(cur.begin(), cur.end());
            while (!stk.empty()) {
                Term* t = strip_ann(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_application()) {
                    auto* app = t->as_app();
                    if (app->function()->name() == smtlib::SELECT && app->num_params() == 2 &&
                        strip_ann(app->param(0)) == a) {
                        if (seen_sel.insert(t).second) select_terms.push_back(t);
                    }
                    for (Term* p : app->parameters()) stk.push_back(p);
                }
            }
        }

        // Partition selects into equivalence classes by M(index).
        // Within each class, share ONE fresh element variable `e_c` (so t_p = t_q => e_c = e_c
        // holds vacuously); between distinct classes, emit `(not (= t_p t_q))`.
        struct IdxClass {
            Term* rep_idx_val = nullptr;
            Term* fresh_elem = nullptr;
            std::vector<Term*> idx_terms;
            std::vector<Term*> sel_terms;
        };
        std::vector<IdxClass> classes;
        for (Term* st : select_terms) {
            Term* idx = strip_ann(st->as_app()->param(1));
            Term* idx_val = meval.eval(idx);
            size_t found = classes.size();
            for (size_t c = 0; c < classes.size(); ++c) {
                if (values_equal(th, classes[c].rep_idx_val, idx_val)) {
                    found = c;
                    break;
                }
            }
            if (found == classes.size()) {
                Term* ev = th.create_fresh_term_variable("mbp_el", elem_s);
                register_fresh(ev, meval.eval(st));
                classes.push_back(IdxClass{idx_val, ev, {idx}, {st}});
            } else {
                classes[found].idx_terms.push_back(idx);
                classes[found].sel_terms.push_back(st);
            }
        }

        TermMap sel_sub;
        for (const auto& cls : classes) {
            for (Term* st : cls.sel_terms) sel_sub[st] = cls.fresh_elem;
        }
        for (Term*& l : cur) {
            l = simplify_mbp_term(th, subst_ground_terms(th, l, sel_sub));
        }
        // Emit disequalities between indices in distinct classes.
        for (size_t c1 = 0; c1 < classes.size(); ++c1) {
            for (size_t c2 = c1 + 1; c2 < classes.size(); ++c2) {
                for (Term* t1 : classes[c1].idx_terms) {
                    for (Term* t2 : classes[c2].idx_terms) {
                        Term* neq = simplify_mbp_term(th, th.mk_not(th.mk_eq(t1, t2)));
                        if (neq != th.true_term()) cur.push_back(neq);
                    }
                }
            }
        }
        arr_elim_set.erase(a);
        dedup_and_clean_lits(th, cur);
    }

    if (!arr_queue.empty()) return false;
    for (Term* v : elim_vars) {
        if (!v || !v->sort()->real_sort()->is_array_sort()) continue;
        for (Term* l : cur) {
            if (contains_term(l, v)) return false;
        }
    }

    if (out_fresh_vars && out_fresh_vals) {
        for (Term* fv : local_fresh_vars) {
            out_fresh_vars->push_back(fv);
            auto it = meval.fresh_vals().find(fv);
            if (it != meval.fresh_vals().end()) (*out_fresh_vals)[fv] = it->second;
        }
    } else if (!local_fresh_vars.empty()) {
        eliminate_all_vars(th, meval, cur, local_fresh_vars);
    }

    dedup_and_clean_lits(th, cur);
    out_literals = std::move(cur);
    return true;
}

} // namespace helix::mbp
