#include "model/mbp/mbp_internal.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <deque>
#include <functional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::mbp {

namespace {

using namespace detail;

bool find_dt_ctor_index(SortSymbol* dsym, std::string_view ctor_name, size_t& out_ci) {
    const auto& ctors = dsym->dt_constructors();
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        if (ctors[ci].name == ctor_name) {
            out_ci = ci;
            return true;
        }
    }
    return false;
}

bool dt_enum_cardinality(Sort* ds, size_t& out_card) {
    if (!ds || !ds->is_datatype_sort()) return false;
    const auto& ctors = ds->symbol()->dt_constructors();
    if (ctors.empty()) return false;
    for (const auto& c : ctors) {
        if (!c.selectors.empty()) return false;
    }
    out_card = ctors.size();
    return true;
}

bool is_infinite_sort(Sort* raw_s, std::unordered_set<SortSymbol*>& vis) {
    if (!raw_s) return false;
    Sort* s = raw_s->real_sort();
    if (s->is_int_sort() || s->is_real_sort()) return true;
    if (s->is_array_sort()) {
        Sort* ks = s->args()[0]->real_sort();
        Sort* vs = s->args()[1]->real_sort();
        if (is_infinite_sort(vs, vis)) return true;
        if (is_infinite_sort(ks, vis)) {
            if (vs->is_bool_sort() || vs->is_bitvec_sort()) return true;
            size_t vcard = 0;
            if (dt_enum_cardinality(vs, vcard) && vcard >= 2) return true;
        }
        return false;
    }
    if (s->is_datatype_sort()) {
        SortSymbol* sym = s->symbol();
        if (!vis.insert(sym).second) return true; // Recursive datatype (every valid SMT DT is inhabited)
        for (const auto& c : sym->dt_constructors()) {
            for (Sort* fs : c.selector_sorts) {
                if (is_infinite_sort(fs, vis)) return true;
            }
        }
        vis.erase(sym);
    }
    return false;
}

bool dt_ctor_is_infinite(Theory& th, Sort* ds, size_t ci) {
    SortSymbol* dsym = ds->symbol();
    const auto& ctors = dsym->dt_constructors();
    if (ci >= ctors.size()) return false;
    for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
        std::unordered_set<SortSymbol*> vis;
        if (is_infinite_sort(sel->return_sort(), vis)) return true;
    }
    return false;
}

} // namespace

namespace detail {

// Decompose constructor equalities & disequalities touching `elim_set`.
bool decompose_dt_eqs(Theory& th,
                      const MbpEval& meval,
                      std::vector<Term*>& lits,
                      const TermSet& elim_set) {
    bool changed_any = false;
    bool progress = true;
    int guard = 0;
    while (progress && guard++ < 32) {
        progress = false;
        std::vector<Term*> next;
        next.reserve(lits.size());
        for (Term* raw : lits) {
            Term* lit = simplify_mbp_term(th, raw);
            if (!lit || lit == th.true_term()) continue;
            if (!contains_any(lit, elim_set)) {
                next.push_back(lit);
                continue;
            }
            bool neg = false;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!parse_eq_lit(lit, neg, lhs, rhs) || !lhs->sort()->real_sort()->is_datatype_sort()) {
                next.push_back(lit);
                continue;
            }
            bool l_ctor = lhs->is_application() && lhs->as_app()->function()->is_constructor();
            bool r_ctor = rhs->is_application() && rhs->as_app()->function()->is_constructor();

            if (l_ctor && r_ctor) {
                auto* la = lhs->as_app();
                auto* ra = rhs->as_app();
                if (la->function()->name() != ra->function()->name()) {
                    if (neg) {
                        // Distinct constructors: disequality is a tautology.
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                    // Impossible in a valid model.
                    return false;
                }
                if (!neg) {
                    // Constructor injectivity: C(a_1..a_k) = C(b_1..b_k) <=> /\ a_j = b_j
                    for (size_t j = 0; j < la->num_params() && j < ra->num_params(); ++j) {
                        next.push_back(simplify_mbp_term(th, th.mk_eq(la->param(j), ra->param(j))));
                    }
                    progress = true;
                    changed_any = true;
                    continue;
                }
                // Model-guided disequality split: pick j with M(a_j) != M(b_j) (preferring elim-free).
                size_t best_j = la->num_params();
                for (size_t j = 0; j < la->num_params() && j < ra->num_params(); ++j) {
                    if (!values_equal(th, meval.eval(la->param(j)), meval.eval(ra->param(j)))) {
                        best_j = j;
                        if (!contains_any(la->param(j), elim_set) && !contains_any(ra->param(j), elim_set)) {
                            break;
                        }
                    }
                }
                if (best_j >= la->num_params()) return false;
                next.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(la->param(best_j), ra->param(best_j)))));
                progress = true;
                changed_any = true;
                continue;
            }

            if (l_ctor != r_ctor) {
                Term* ct = l_ctor ? lhs : rhs;
                Term* ot = l_ctor ? rhs : lhs;
                auto* ca = ct->as_app();
                Sort* ds = ct->sort()->real_sort();
                SortSymbol* dsym = ds->symbol();
                size_t ci = 0;
                if (!find_dt_ctor_index(dsym, ca->function()->name(), ci)) {
                    next.push_back(lit);
                    continue;
                }
                if (!neg) {
                    // C(a_1..a_k) = ot <=> ((_ is C) ot) /\ /\ a_j = (sel_j ot)
                    // (Skip if ot is itself an elim var so exact equality substitution can eliminate ot directly.)
                    if (elim_set.count(ot) && !contains_term(ct, ot)) {
                        next.push_back(lit);
                        continue;
                    }
                    FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ca->function()->name(), ds);
                    next.push_back(simplify_mbp_term(th, th.term(tester, ot)));
                    for (size_t si = 0; si < ca->num_params(); ++si) {
                        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                        next.push_back(simplify_mbp_term(th, th.mk_eq(ca->param(si), th.term(sel, ot))));
                    }
                    progress = true;
                    changed_any = true;
                    continue;
                }
                // Negated: C(a_1..a_k) != ot
                Term* ot_val = meval.eval(ot);
                if (ot_val && ot_val->is_application() && ot_val->as_app()->function()->is_constructor()) {
                    if (ot_val->as_app()->function()->name() != ca->function()->name()) {
                        // Different constructor in model: not((_ is C) ot) implies C(...) != ot!
                        FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ca->function()->name(), ds);
                        next.push_back(simplify_mbp_term(th, th.mk_not(th.term(tester, ot))));
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                    // Same constructor in model: pick field j where M(a_j) != M(sel_j(ot)).
                    // Sound unconditionally: a_j != sel_j(ot) => C(a_1..a_k) != ot.
                    size_t best_j = ca->num_params();
                    for (size_t si = 0; si < ca->num_params() && si < ot_val->as_app()->num_params(); ++si) {
                        if (!values_equal(th, meval.eval(ca->param(si)), ot_val->as_app()->param(si))) {
                            best_j = si;
                            if (!contains_any(ca->param(si), elim_set)) break;
                        }
                    }
                    if (best_j < ca->num_params()) {
                        FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, best_j, ds->args());
                        next.push_back(simplify_mbp_term(th, th.mk_not(th.mk_eq(ca->param(best_j), th.term(sel, ot)))));
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                }
            }
            if (!l_ctor && !r_ctor && neg) {
                // Shallow constructor-mismatch split for `(not (= v other))` when M(v) and M(other)
                // have different top constructors, avoiding unnecessary subfield expansion.
                Term* lv = meval.eval(lhs);
                Term* rv = meval.eval(rhs);
                if (lv && rv && lv->is_application() && rv->is_application() &&
                    lv->as_app()->function()->is_constructor() &&
                    rv->as_app()->function()->is_constructor() &&
                    lv->as_app()->function()->name() != rv->as_app()->function()->name()) {
                    Sort* ds = lhs->sort()->real_sort();
                    SortSymbol* dsym = ds->symbol();
                    bool l_elim = elim_set.count(lhs) && !contains_term(rhs, lhs);
                    bool r_elim = elim_set.count(rhs) && !contains_term(lhs, rhs);
                    if (l_elim || r_elim) {
                        Term* ev = l_elim ? lhs : rhs;
                        Term* ov = l_elim ? rhs : lhs;
                        std::string_view ev_ctor = (l_elim ? lv : rv)->as_app()->function()->name();
                        FunctionSymbol* tester = th.instantiate_dt_tester(dsym, ev_ctor, ds);
                        next.push_back(simplify_mbp_term(th, th.term(tester, ev)));
                        next.push_back(simplify_mbp_term(th, th.mk_not(th.term(tester, ov))));
                        progress = true;
                        changed_any = true;
                        continue;
                    }
                }
            }
            next.push_back(lit);
        }
        dedup_and_clean_lits(th, next);
        lits.swap(next);
    }
    (void)changed_any;
    return true;
}

// Bounded ground constructor term enumerator for Datatype index witness search.
std::vector<Term*> enumerate_dt_ground_values(Theory& th, Sort* raw_ds, size_t budget) {
    Sort* ds = raw_ds->real_sort();
    std::vector<Term*> results;
    if (!ds->is_datatype_sort() || budget == 0) return results;
    TermSet seen;
    auto push_res = [&](Term* t) {
        if (t && results.size() < budget && seen.insert(t).second) results.push_back(t);
    };

    SortSymbol* dsym = ds->symbol();
    const auto& ctors = dsym->dt_constructors();
    auto sample_for_sort = [&](Sort* fs_raw, const std::vector<Term*>& self_vals) -> std::vector<Term*> {
        Sort* fs = fs_raw->real_sort();
        if (fs->equals_sort(ds)) return self_vals;
        if (fs->is_bool_sort()) return {th.false_term(), th.true_term()};
        if (fs->is_int_sort() || fs->is_real_sort()) {
            return {th.constant(Rational::value_of(0), fs),
                    th.constant(Rational::value_of(1), fs),
                    th.constant(Rational::value_of(-1), fs),
                    th.constant(Rational::value_of(2), fs)};
        }
        if (fs->is_bitvec_sort()) {
            uint32_t w = fs->bitvec_width();
            std::vector<Term*> v{th.bitvec_const(BigInt(0), w), th.bitvec_const(BigInt(1), w)};
            if (w >= 2) v.push_back(th.bitvec_const(BigInt(2), w));
            return v;
        }
        if (fs->is_datatype_sort()) {
            return enumerate_dt_ground_values(th, fs, 4);
        }
        return {};
    };

    // Pass 0: nullary constructors
    for (size_t ci = 0; ci < ctors.size() && results.size() < budget; ++ci) {
        if (ctors[ci].selectors.empty()) {
            FunctionSymbol* cfn = th.instantiate_dt_constructor(dsym, ci, ds->args());
            push_res(th.term(cfn));
        }
    }
    // Passes 1..3: constructors of increasing nesting depth
    for (int depth = 0; depth < 3 && results.size() < budget; ++depth) {
        std::vector<Term*> prev_self = results;
        for (size_t ci = 0; ci < ctors.size() && results.size() < budget; ++ci) {
            if (ctors[ci].selectors.empty()) continue;
            FunctionSymbol* cfn = th.instantiate_dt_constructor(dsym, ci, ds->args());
            std::vector<std::vector<Term*>> field_cands;
            bool ok = true;
            for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, si, ds->args());
                auto fc = sample_for_sort(sel->return_sort(), prev_self);
                if (fc.empty()) { ok = false; break; }
                field_cands.push_back(std::move(fc));
            }
            if (!ok) continue;
            std::vector<Term*> args(field_cands.size(), nullptr);
            std::function<void(size_t)> build = [&](size_t idx) {
                if (results.size() >= budget) return;
                if (idx == field_cands.size()) {
                    push_res(th.term(cfn, args));
                    return;
                }
                for (Term* c : field_cands[idx]) {
                    args[idx] = c;
                    build(idx + 1);
                    if (results.size() >= budget) return;
                }
            };
            build(0);
        }
    }
    return results;
}

} // namespace detail

// ---------------------- project_dt_cube ----------------------

bool project_dt_cube(Theory& th,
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

    std::deque<Term*> dt_queue;
    TermSet dt_elim_set;
    for (Term* v : elim_vars) {
        if (v && v->sort()->real_sort()->is_datatype_sort() && dt_elim_set.insert(v).second) {
            dt_queue.push_back(v);
        }
    }
    if (dt_queue.empty()) {
        out_literals = std::move(cur);
        return true;
    }

    std::vector<Term*> local_fresh_vars;
    size_t steps = 0;
    constexpr size_t kMaxDtSteps = 256;

    while (!dt_queue.empty() && steps++ < kMaxDtSteps) {
        normalize_cube_for_elim(th, meval, cur, dt_elim_set);
        if (!decompose_dt_eqs(th, meval, cur, dt_elim_set)) return false;
        apply_exact_eq_substitutions(th, cur, dt_elim_set);

        Term* v = dt_queue.front();
        dt_queue.pop_front();
        if (!dt_elim_set.count(v)) continue; // Already eliminated via equality substitution

        bool still_present = false;
        for (Term* l : cur) {
            if (contains_term(l, v)) { still_present = true; break; }
        }
        if (!still_present) {
            dt_elim_set.erase(v);
            continue;
        }

        // Model-guided shallow DT projection before full constructor expansion:
        Term* mv = meval.eval(v);
        Sort* ds = v->sort()->real_sort();
        if (!mv || !mv->is_application() || !mv->as_app()->function()->is_constructor()) {
            // Sound fallback: if model value isn't a constructor app, cannot expand cleanly.
            return false;
        }
        auto* mapp = mv->as_app();
        size_t ci = 0;
        if (!find_dt_ctor_index(ds->symbol(), mapp->function()->name(), ci)) {
            return false;
        }
        const auto& cinfo = ds->symbol()->dt_constructors()[ci];

        // Shallow Case 1: `v` appears ONLY in top-level testers and/or disequalities `v != other`
        // (no selectors, no equalities, no nested occurrences). Eliminate without expanding when
        // guaranteed inhabited after accounting for all positive/negative testers and disequalities!
        {
            bool only_testers_and_diseqs = true;
            bool has_pos_tester = false;
            std::unordered_set<std::string_view> neg_ctors;
            size_t diseq_count = 0;
            for (Term* l : cur) {
                if (!contains_term(l, v)) continue;
                bool neg = false;
                Term* atom = strip_ann(l);
                while (is_bool_op(atom, smtlib::NOT) && atom->as_app()->num_params() == 1) {
                    neg = !neg;
                    atom = strip_ann(atom->as_app()->param(0));
                }
                if (!atom->is_application()) { only_testers_and_diseqs = false; break; }
                auto* aa = atom->as_app();
                if (aa->function()->is_tester() && aa->num_params() == 1 &&
                    strip_ann(aa->param(0)) == v && aa->function()->indices().size() == 1) {
                    if (!neg) {
                        has_pos_tester = true;
                    } else {
                        size_t nci = 0;
                        if (find_dt_ctor_index(ds->symbol(), aa->function()->indices()[0], nci)) {
                            neg_ctors.insert(ds->symbol()->dt_constructors()[nci].name);
                        }
                    }
                    continue;
                }
                if (neg && aa->function()->name() == smtlib::EQUALS && aa->num_params() == 2) {
                    Term* a = strip_ann(aa->param(0));
                    Term* b = strip_ann(aa->param(1));
                    if ((a == v && !contains_term(b, v)) || (b == v && !contains_term(a, v))) {
                        ++diseq_count;
                        continue;
                    }
                }
                only_testers_and_diseqs = false;
                break;
            }
            if (only_testers_and_diseqs) {
                bool can_drop = (diseq_count == 0);
                if (!can_drop) {
                    if (dt_ctor_is_infinite(th, ds, ci)) {
                        // M(v)'s constructor `ci` already satisfies every positive & negative tester
                        // in `cur` and has infinitely many distinct values -> avoids any finite set
                        // of disequalities!
                        can_drop = true;
                    } else if (!has_pos_tester) {
                        size_t card = 0;
                        if (dt_enum_cardinality(ds, card) &&
                            diseq_count + neg_ctors.size() < card) {
                            can_drop = true;
                        }
                    }
                }
                if (can_drop) {
                    std::vector<Term*> next;
                    next.reserve(cur.size());
                    for (Term* l : cur) {
                        if (!contains_term(l, v)) next.push_back(l);
                    }
                    dt_elim_set.erase(v);
                    cur.swap(next);
                    dedup_and_clean_lits(th, cur);
                    continue;
                }
            }
        }

        // Shallow Case 2: Every occurrence of `v` in `cur` is directly inside a tester `((_ is C') v)`
        // or a selector `(sel_si v)` belonging to `M(v)`'s constructor `C_v`.
        // Replace ONLY the referenced selectors with fresh field vars, avoiding untouched DT subfields!
        {
            bool shallow_ok = true;
            std::unordered_map<size_t, Term*> used_sel_sample;
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> stk(cur.begin(), cur.end());
            while (!stk.empty() && shallow_ok) {
                Term* t = strip_ann(stk.back());
                stk.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t == v) { shallow_ok = false; break; }
                if (t->is_application()) {
                    auto* aa = t->as_app();
                    FunctionSymbol* fn = aa->function();
                    if (fn->is_tester() && aa->num_params() == 1 && strip_ann(aa->param(0)) == v) {
                        continue;
                    }
                    if (fn->is_selector() && aa->num_params() == 1 && strip_ann(aa->param(0)) == v) {
                        bool matched_sel = false;
                        for (size_t si = 0; si < cinfo.selectors.size(); ++si) {
                            if (cinfo.selectors[si] == fn->name()) {
                                used_sel_sample.emplace(si, t);
                                matched_sel = true;
                                break;
                            }
                        }
                        if (!matched_sel) { shallow_ok = false; break; }
                        continue;
                    }
                    for (Term* p : aa->parameters()) stk.push_back(p);
                } else if (t->is_let()) {
                    for (Term* lv : t->as_let()->values()) stk.push_back(lv);
                    stk.push_back(t->as_let()->subterm());
                }
            }
            if (shallow_ok) {
                std::unordered_map<std::string_view, Term*> sel_name_to_fv;
                for (const auto& [si, sel_sample] : used_sel_sample) {
                    FunctionSymbol* sel_fn = th.instantiate_dt_selector(ds->symbol(), ci, si, ds->args());
                    Sort* fs = sel_fn->return_sort();
                    Term* fv = th.create_fresh_term_variable("mbp_dt", fs);
                    Term* fval = (si < mapp->num_params()) ? mapp->param(si) : meval.eval(sel_sample);
                    meval.set_fresh(fv, fval);
                    sel_name_to_fv[cinfo.selectors[si]] = fv;
                    if (fs->real_sort()->is_datatype_sort()) {
                        if (dt_elim_set.insert(fv).second) dt_queue.push_back(fv);
                    } else {
                        local_fresh_vars.push_back(fv);
                    }
                }
                for (Term*& l : cur) {
                    Term* rewritten = transform_term(th, l, [&](Term* sub) -> Term* {
                        if (!sub || !sub->is_application()) return sub;
                        auto* aa = sub->as_app();
                        FunctionSymbol* fn = aa->function();
                        if (fn->is_selector() && aa->num_params() == 1 && strip_ann(aa->param(0)) == v) {
                            if (auto it = sel_name_to_fv.find(fn->name()); it != sel_name_to_fv.end()) {
                                return it->second;
                            }
                        }
                        if (fn->is_tester() && aa->num_params() == 1 &&
                            strip_ann(aa->param(0)) == v && fn->indices().size() == 1) {
                            return (fn->indices()[0] == cinfo.name)
                                       ? th.true_term() : th.false_term();
                        }
                        return sub;
                    });
                    l = simplify_mbp_term(th, rewritten);
                }
                dt_elim_set.erase(v);
                dedup_and_clean_lits(th, cur);
                continue;
            }
        }

        // Full constructor expansion fallback: v = Ctor(f_1, ..., f_k)
        FunctionSymbol* ctor_fn = th.instantiate_dt_constructor(ds->symbol(), ci, ds->args());

        std::vector<Term*> field_vars;
        field_vars.reserve(cinfo.selectors.size());
        for (size_t si = 0; si < cinfo.selectors.size(); ++si) {
            FunctionSymbol* sel_fn = th.instantiate_dt_selector(ds->symbol(), ci, si, ds->args());
            Sort* fs = sel_fn->return_sort();
            Term* fv = th.create_fresh_term_variable("mbp_dt", fs);
            Term* fval = (si < mapp->num_params()) ? mapp->param(si) : meval.eval(th.term(sel_fn, v));
            meval.set_fresh(fv, fval);
            field_vars.push_back(fv);
            if (fs->real_sort()->is_datatype_sort()) {
                if (dt_elim_set.insert(fv).second) dt_queue.push_back(fv);
            } else {
                local_fresh_vars.push_back(fv);
            }
        }

        Term* expanded = th.term(ctor_fn, field_vars);
        TermMap sub{{v, expanded}};
        for (Term*& l : cur) {
            l = simplify_mbp_term(th, subst_ground_terms(th, l, sub));
        }
        dt_elim_set.erase(v);
        dedup_and_clean_lits(th, cur);
    }

    if (!dt_queue.empty()) return false;
    // Final decomposition for any remaining constructor constraints touching fresh vars
    if (!local_fresh_vars.empty()) {
        TermSet fset(local_fresh_vars.begin(), local_fresh_vars.end());
        if (!decompose_dt_eqs(th, meval, cur, fset)) return false;
    }

    // Verify no DT elim vars remain.
    for (Term* v : elim_vars) {
        if (!v || !v->sort()->real_sort()->is_datatype_sort()) continue;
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
        // Standalone call: eliminate all created fresh non-DT field variables before returning.
        eliminate_all_vars(th, meval, cur, local_fresh_vars);
    }

    dedup_and_clean_lits(th, cur);
    out_literals = std::move(cur);
    return true;
}

} // namespace helix::mbp
