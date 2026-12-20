#include "interpolate/array_interpolator.hpp"
#include "logic/smtlib_constants.hpp"
#include "theory/cclosure/cclosure.hpp"

#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace smtinterpol {

namespace {

bool is_eq_app(Term* t, Term*& lhs, Term*& rhs) {
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
        t->as_app()->num_params() == 2) {
        lhs = t->as_app()->param(0);
        rhs = t->as_app()->param(1);
        return true;
    }
    return false;
}

bool is_store_app(Term* t, Term*& base, Term*& idx, Term*& val) {
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE &&
        t->as_app()->num_params() == 3) {
        base = t->as_app()->param(0);
        idx = t->as_app()->param(1);
        val = t->as_app()->param(2);
        return true;
    }
    return false;
}

bool is_select_app(Term* t, Term*& arr, Term*& idx) {
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::SELECT &&
        t->as_app()->num_params() == 2) {
        arr = t->as_app()->param(0);
        idx = t->as_app()->param(1);
        return true;
    }
    return false;
}

bool is_const_app(Term* t, Term*& val) {
    if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM &&
        t->as_app()->num_params() == 1) {
        val = t->as_app()->param(0);
        return true;
    }
    return false;
}

Term* unwrap_lit_eq(Theory& th, Literal l, Term*& lhs, Term*& rhs) {
    Term* f = l.get_smt_formula(th);
    Term* pos = (l.is_negated() && f->is_application() &&
                 f->as_app()->function()->name() == smtlib::NOT &&
                 f->as_app()->num_params() == 1)
        ? f->as_app()->param(0)
        : f;
    if (!is_eq_app(pos, lhs, rhs)) return nullptr;
    return pos;
}

} // namespace

Term* ArrayInterpolator::build_weak_eq_formula(Theory& th, Term* a, Term* b, size_t max_diffs) {
    if (!a || !b) return nullptr;
    if (a == b || max_diffs == 0) return th.mk_eq(a, b);
    Sort* ars = a->sort()->real_sort();
    FunctionSymbol* sto_f = th.get_store_fun(ars);
    FunctionSymbol* sel_f = th.get_select_fun(ars);
    FunctionSymbol* diff_f = th.get_diff_fun(ars);
    Term* cur = a;
    size_t steps = max_diffs > 6 ? 6 : max_diffs;
    for (size_t i = 0; i < steps; ++i) {
        Term* d = th.term(diff_f, cur, b);
        Term* bv = th.term(sel_f, b, d);
        cur = th.term(sto_f, cur, d, bv);
    }
    return th.mk_eq(cur, b);
}

Term* ArrayInterpolator::build_indexed_weak_eq(Theory& th, Term* a, Term* b,
                                               const std::vector<Term*>& ab_indices) {
    if (!a || !b) return nullptr;
    if (ab_indices.empty()) return th.mk_eq(a, b);
    Sort* ars = a->sort()->real_sort();
    FunctionSymbol* sto_f = th.get_store_fun(ars);
    FunctionSymbol* sel_f = th.get_select_fun(ars);
    Term* cur = a;
    for (Term* k : ab_indices) {
        Term* bv = th.term(sel_f, b, k);
        cur = th.term(sto_f, cur, k, bv);
    }
    return th.mk_eq(cur, b);
}

Term* ArrayInterpolator::interpolate_lemma(Theory& th,
                                           const Clause* cls,
                                           const CCAnnotation* ann,
                                           const TermColorFn& term_color,
                                           const LitColorFn& lit_color,
                                           bool& out_mixed) {
    if (!cls || !ann) return nullptr;

    auto is_ab = [&](const Term* t) -> bool {
        return t && term_color(t) == Color::AB;
    };
    auto mk_pure_or_null = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (term_color(t) == Color::AB) return t;
        out_mixed = true;
        return nullptr;
    };

    const std::string& rule = ann->rule();

    // ------------------------------------------------------------------------
    // 1. selectOverStore (Branch 1: i = j => sel(b, j) = v;
    //                     Branch 2: i != j => sel(b, j) = sel(a, j))
    // ------------------------------------------------------------------------
    if (rule == "selectOverStore") {
        Term *arr_a = nullptr, *arr_b = nullptr, *sto_i = nullptr, *sto_v = nullptr, *sel_j = nullptr;
        Term* sel_lhs = nullptr;
        Term* sel_rhs = nullptr;
        Literal store_lit, idx_lit, sel_lit;
        bool is_branch1 = false;

        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            Term *ba = nullptr, *bi = nullptr, *bv = nullptr;
            Term *sa1 = nullptr, *si1 = nullptr, *sa2 = nullptr, *si2 = nullptr;
            if (l.is_negated() && (is_store_app(rhs, ba, bi, bv) || is_store_app(lhs, ba, bi, bv))) {
                bool rhs_sto = is_store_app(rhs, ba, bi, bv);
                arr_b = rhs_sto ? lhs : rhs;
                arr_a = ba;
                sto_i = bi;
                sto_v = bv;
                store_lit = l;
            } else if (!l.is_negated() && (is_select_app(lhs, sa1, si1) || is_select_app(rhs, sa2, si2))) {
                sel_lit = l;
                sel_lhs = lhs;
                sel_rhs = rhs;
                bool lsel = is_select_app(lhs, sa1, si1);
                bool rsel = is_select_app(rhs, sa2, si2);
                sel_j = lsel ? si1 : si2;
                if (!lsel || !rsel) {
                    is_branch1 = true;
                    if (!arr_b) arr_b = lsel ? sa1 : sa2;
                } else {
                    if (!arr_b) arr_b = sa1;
                    if (!arr_a) arr_a = sa2;
                }
            } else {
                idx_lit = l;
            }
        }

        // Handle unit read-over-write-1 clause: (= (select (store a i v) i) v)
        if (cls->literals().size() == 1 && !sel_lit.is_null()) {
            Color c = lit_color(sel_lit);
            if (c == Color::A) return th.false_term();
            return th.true_term();
        }

        if (!sel_lit.is_null() && !store_lit.is_null() && arr_a && arr_b && sto_i) {
            Color sc = lit_color(store_lit);
            Color ic = idx_lit.is_null() ? Color::AB : lit_color(idx_lit);
            Color vc = lit_color(sel_lit);
            Term* idx_pos = idx_lit.is_null() ? nullptr
                : (idx_lit.is_negated() ? idx_lit.negate() : idx_lit).get_smt_formula(th);
            Term* sel_pos = sel_lit.get_smt_formula(th);

            // Check pure A-side / B-side splits first (McMillan / Pudlák)
            if (sc == Color::A && ic == Color::A && vc == Color::B) {
                if (is_ab(sel_pos)) return sel_pos;
                if (is_branch1 && is_ab(arr_b) && is_ab(sel_j) && is_ab(sto_v)) {
                    Sort* ars = arr_b->sort()->real_sort();
                    return mk_pure_or_null(th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sel_j), sto_v));
                }
                if (!is_branch1 && is_ab(arr_a) && is_ab(arr_b) && is_ab(sel_j)) {
                    Sort* ars = arr_b->sort()->real_sort();
                    return mk_pure_or_null(th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sel_j),
                                                    th.term(th.get_select_fun(ars), arr_a, sel_j)));
                }
            }
            if (sc == Color::B && ic == Color::B && vc == Color::A) {
                if (is_ab(sel_pos)) return th.mk_not(sel_pos);
                if (is_branch1 && is_ab(arr_b) && is_ab(sel_j) && is_ab(sto_v)) {
                    Sort* ars = arr_b->sort()->real_sort();
                    return mk_pure_or_null(th.mk_not(th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sel_j), sto_v)));
                }
                if (!is_branch1 && is_ab(arr_a) && is_ab(arr_b) && is_ab(sel_j)) {
                    Sort* ars = arr_b->sort()->real_sort();
                    return mk_pure_or_null(th.mk_not(th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sel_j),
                                                              th.term(th.get_select_fun(ars), arr_a, sel_j))));
                }
            }
            if (sc == Color::A && vc == Color::A && ic == Color::B && idx_pos && is_ab(idx_pos)) {
                return idx_lit.is_negated() ? th.mk_not(idx_pos) : idx_pos;
            }
            if (sc == Color::B && vc == Color::B && ic == Color::A && idx_pos && is_ab(idx_pos)) {
                return idx_lit.is_negated() ? idx_pos : th.mk_not(idx_pos);
            }
            if (sc == Color::A && ic == Color::B && vc == Color::B) {
                Sort* ars = arr_b->sort()->real_sort();
                if (is_branch1 && is_ab(arr_b) && is_ab(sto_i) && is_ab(sto_v)) {
                    return mk_pure_or_null(th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sto_i), sto_v));
                }
                if (!is_branch1 && is_ab(arr_a) && is_ab(arr_b) && is_ab(sto_i)) {
                    // Weak-equivalence projection: b = store(a, i, select(b, i))
                    return mk_pure_or_null(th.mk_eq(
                        arr_b, th.term(th.get_store_fun(ars), arr_a, sto_i,
                                       th.term(th.get_select_fun(ars), arr_b, sto_i))));
                }
            }
            if (sc == Color::B && ic == Color::A && vc == Color::A) {
                Sort* ars = arr_b->sort()->real_sort();
                if (is_branch1 && is_ab(arr_b) && is_ab(sto_i) && is_ab(sto_v)) {
                    return mk_pure_or_null(th.mk_not(th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sto_i), sto_v)));
                }
                if (!is_branch1 && is_ab(arr_a) && is_ab(arr_b) && is_ab(sto_i)) {
                    return mk_pure_or_null(th.mk_not(th.mk_eq(
                        arr_b, th.term(th.get_store_fun(ars), arr_a, sto_i,
                                       th.term(th.get_select_fun(ars), arr_b, sto_i)))));
                }
            }
            // Shared store literal cases (sc == AB): guard with store_pos so A does not need to entail store_pos!
            Term* store_pos = store_lit.negate().get_smt_formula(th);
            if (sc == Color::AB && is_ab(store_pos)) {
                if (ic == Color::A && vc == Color::B) {
                    if (idx_pos && is_ab(idx_pos)) {
                        Term* neg_idx = idx_lit.is_negated() ? idx_pos : th.mk_not(idx_pos);
                        return th.mk_implies(store_pos, neg_idx);
                    }
                    if (is_ab(sel_pos)) {
                        return th.mk_implies(store_pos, sel_pos);
                    }
                }
                if (ic == Color::B && vc == Color::A) {
                    if (is_ab(sel_pos)) {
                        return th.mk_implies(store_pos, th.mk_not(sel_pos));
                    }
                    if (idx_pos && is_ab(idx_pos)) {
                        Term* pos_idx = idx_lit.is_negated() ? th.mk_not(idx_pos) : idx_pos;
                        return th.mk_implies(store_pos, pos_idx);
                    }
                }
            }
            // Shared index literal cases (ic == AB)
            if (ic == Color::AB) {
                if (sc == Color::A && vc == Color::B && is_ab(sel_pos)) return sel_pos;
                if (sc == Color::B && vc == Color::A && is_ab(sel_pos)) return th.mk_not(sel_pos);
            }
            // Shared select literal cases (vc == AB)
            if (vc == Color::AB) {
                if (sc == Color::A && ic == Color::B && idx_pos && is_ab(idx_pos)) {
                    return idx_lit.is_negated() ? th.mk_not(idx_pos) : idx_pos;
                }
                if (sc == Color::B && ic == Color::A && idx_pos && is_ab(idx_pos)) {
                    return idx_lit.is_negated() ? idx_pos : th.mk_not(idx_pos);
                }
            }
            // Cross-color conditional implication when (i = j) and (sel_lit) are both AB-shared
            if (is_branch1 && sc == Color::A && idx_pos && is_ab(sto_i) && is_ab(sel_j) &&
                is_ab(sel_lhs) && is_ab(sel_rhs)) {
                return mk_pure_or_null(th.mk_implies(th.mk_eq(sto_i, sel_j), sel_pos));
            }
            if (!is_branch1 && sc == Color::A && is_ab(arr_a) && is_ab(arr_b) && is_ab(sto_i) && is_ab(sel_j)) {
                Sort* ars = arr_b->sort()->real_sort();
                return mk_pure_or_null(th.mk_implies(
                    th.mk_not(th.mk_eq(sto_i, sel_j)),
                    th.mk_eq(th.term(th.get_select_fun(ars), arr_b, sel_j),
                             th.term(th.get_select_fun(ars), arr_a, sel_j))));
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 2. constArray: (b != const(v)) \/ (select(b, j) = v)
    // ------------------------------------------------------------------------
    if (rule == "constArray") {
        Literal eq_lit, sel_lit;
        Term *arr_b = nullptr, *val_v = nullptr, *sel_j = nullptr;
        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            Term* cv = nullptr;
            Term *sa = nullptr, *si = nullptr;
            if (l.is_negated() && (is_const_app(rhs, cv) || is_const_app(lhs, cv))) {
                arr_b = is_const_app(rhs, cv) ? lhs : rhs;
                val_v = cv;
                eq_lit = l;
            } else if (!l.is_negated() && (is_select_app(lhs, sa, si) || is_select_app(rhs, sa, si))) {
                bool lsel = is_select_app(lhs, sa, si);
                sel_j = si;
                if (!arr_b) arr_b = sa;
                if (!val_v) val_v = lsel ? rhs : lhs;
                sel_lit = l;
            }
        }
        if (eq_lit.is_null() && !sel_lit.is_null()) {
            Color c = lit_color(sel_lit);
            return (c == Color::A) ? th.false_term() : th.true_term();
        }
        if (!eq_lit.is_null() && !sel_lit.is_null()) {
            Color ec = lit_color(eq_lit);
            Color vc = lit_color(sel_lit);
            Term* sel_pos = sel_lit.get_smt_formula(th);
            Term* eq_pos = eq_lit.negate().get_smt_formula(th);
            if (ec == Color::A && vc == Color::B) {
                if (is_ab(eq_pos)) return eq_pos;
                if (is_ab(sel_pos)) return sel_pos;
                if (arr_b && val_v && is_ab(arr_b) && is_ab(val_v)) {
                    return mk_pure_or_null(th.mk_eq(arr_b, th.term(th.get_const_array_fun(arr_b->sort()->real_sort()), val_v)));
                }
                if (arr_b && sel_j && val_v && is_ab(arr_b) && is_ab(sel_j) && is_ab(val_v)) {
                    return mk_pure_or_null(th.mk_eq(th.term(th.get_select_fun(arr_b->sort()->real_sort()), arr_b, sel_j), val_v));
                }
            } else if (ec == Color::B && vc == Color::A) {
                if (is_ab(sel_pos)) return th.mk_not(sel_pos);
                if (is_ab(eq_pos)) return th.mk_not(eq_pos);
                if (arr_b && val_v && is_ab(arr_b) && is_ab(val_v)) {
                    return mk_pure_or_null(th.mk_not(th.mk_eq(arr_b, th.term(th.get_const_array_fun(arr_b->sort()->real_sort()), val_v))));
                }
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 3. constArrayEq: (const(v1) != const(v2)) \/ (v1 = v2)
    // ------------------------------------------------------------------------
    if (rule == "constArrayEq") {
        Literal ceq_lit, veq_lit;
        Term *v1 = nullptr, *v2 = nullptr;
        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            Term *c1 = nullptr, *c2 = nullptr;
            if (l.is_negated() && is_const_app(lhs, c1) && is_const_app(rhs, c2)) {
                ceq_lit = l;
                v1 = c1;
                v2 = c2;
            } else if (!l.is_negated()) {
                veq_lit = l;
            }
        }
        if (!ceq_lit.is_null() && !veq_lit.is_null()) {
            Color cc = lit_color(ceq_lit);
            Color vc = lit_color(veq_lit);
            Term* vpos = veq_lit.get_smt_formula(th);
            Term* cpos = ceq_lit.negate().get_smt_formula(th);
            if (cc == Color::A && vc == Color::B) {
                if (is_ab(vpos)) return vpos;
                if (is_ab(cpos)) return cpos;
                if (is_ab(v1) && is_ab(v2)) return mk_pure_or_null(th.mk_eq(v1, v2));
            } else if (cc == Color::B && vc == Color::A) {
                if (is_ab(vpos)) return th.mk_not(vpos);
                if (is_ab(cpos)) return th.mk_not(cpos);
                if (is_ab(v1) && is_ab(v2)) return mk_pure_or_null(th.mk_not(th.mk_eq(v1, v2)));
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 4. ProofPath-based weak-equivalence rules:
    //    - constStoreEq:   (v1 = v2) \/ ~eqs
    //    - readOverWeakEQ: (select(a,i) = select(b,j)) \/ (i != j) \/ ~eqs \/ (i = k_t)
    //    - readConstWeakEQ:(select(a,i) = v) \/ ~eqs \/ (i = k_t)
    //    - weakeqExt:      (a = b) \/ ~eqs \/ (k_r = k_t)
    // ------------------------------------------------------------------------
    auto find_idx_lit_color = [&](Term* widx, Term* k, Color& out) -> bool {
        if (!widx || !k) return false;
        for (Literal l : cls->literals()) {
            Term *la = nullptr, *lb = nullptr;
            if (!unwrap_lit_eq(th, l, la, lb)) continue;
            if ((la == widx && lb == k) || (la == k && lb == widx)) {
                out = lit_color(l);
                return true;
            }
        }
        return false;
    };

    // Summarize maximal contiguous `target_col` runs (A-runs when hc==B, B-runs when hc==A)
    // bounded by AB-shared arrays. Returns P_{target_col} (100% AB-shared), such that:
    //   - For hc==B (target=A): I = P_A
    //   - For hc==A (target=B): I = (not P_B)
    auto summarize_runs = [&](const CCAnnotation::WeakPathSegment& seg,
                              Term* weak_idx, bool prefer_value_eq,
                              bool summarize_b_runs) -> Term* {
        if (seg.terms.size() < 2 || seg.terms.size() != seg.store_idxs.size() + 1) return nullptr;
        Color target_col = summarize_b_runs ? Color::B : Color::A;
        Color other_col = summarize_b_runs ? Color::A : Color::B;
        std::vector<Term*> parts;
        bool weak_idx_ab = weak_idx && is_ab(weak_idx);
        size_t n = seg.store_idxs.size();
        // Check endpoints: for readOverWeakEQ/readConstWeakEQ, non-target endpoints must not leave
        // an un-summarized target-side tail before the first AB-shared array.
        bool ok_all = true;
        auto push_other_idx_guard = [&](Term* k) {
            if (!prefer_value_eq || !weak_idx_ab || !k || !is_ab(k)) return;
            Color dc = Color::AB;
            if (find_idx_lit_color(weak_idx, k, dc) && dc == target_col) {
                Term* g = th.mk_not(th.mk_eq(weak_idx, k));
                if (is_ab(g)) parts.push_back(g);
            }
        };
        size_t p = 0;
        while (p < n) {
            if (!is_ab(seg.terms[p])) {
                // Edge outside an AB-bounded run: if it's an `other_col` edge with a target-color
                // index diseq literal, record it; if it's a pure `target_col` edge disconnected from AB, fail safely.
                Term* u = seg.terms[p];
                Term* v = seg.terms[p + 1];
                Term* idx = seg.store_idxs[p];
                Color uc = term_color(u), vc = term_color(v);
                Color ic = idx ? term_color(idx) : Color::AB;
                if (uc == other_col || vc == other_col || ic == other_col) {
                    push_other_idx_guard(idx);
                } else if (uc == target_col || vc == target_col || ic == target_col) {
                    ok_all = false;
                }
                ++p;
                continue;
            }
            size_t q = p;
            size_t store_cnt = 0;
            bool all_idx_ab = true;
            bool saw_target_edge = false;
            bool saw_other_edge = false;
            std::vector<Term*> ab_idxs;
            std::vector<Term*> guard_idxs;
            while (q < n) {
                Term* u = seg.terms[q];
                Term* v = seg.terms[q + 1];
                Term* idx = seg.store_idxs[q];
                Color uc = term_color(u), vc = term_color(v);
                Color ic = idx ? term_color(idx) : Color::AB;
                bool edge_other = (uc == other_col || vc == other_col || ic == other_col);
                bool edge_target = (uc == target_col || vc == target_col || ic == target_col);
                if (edge_other) {
                    saw_other_edge = true;
                    push_other_idx_guard(idx);
                    break;
                }
                if (edge_target) saw_target_edge = true;
                if (idx) {
                    ++store_cnt;
                    Color dc = Color::AB;
                    bool has_dc = weak_idx_ab && find_idx_lit_color(weak_idx, idx, dc);
                    if (is_ab(idx)) {
                        ab_idxs.push_back(idx);
                        if (weak_idx_ab && !(has_dc && dc == target_col)) {
                            guard_idxs.push_back(idx);
                        }
                    } else {
                        all_idx_ab = false;
                        // If a target-side store index is not AB-shared, verify `target_col` entails weak_idx != idx
                        if (prefer_value_eq && weak_idx_ab && !(has_dc && dc == target_col)) {
                            ok_all = false;
                        }
                    }
                }
                ++q;
                if (is_ab(seg.terms[q])) break;
            }
            if (!saw_other_edge && q > p && is_ab(seg.terms[q]) && (saw_target_edge || store_cnt > 0)) {
                Term* src = seg.terms[p];
                Term* dst = seg.terms[q];
                Term* weq = nullptr;
                if (store_cnt == 0) {
                    weq = th.mk_eq(src, dst);
                } else if (prefer_value_eq && weak_idx_ab) {
                    Sort* ars = src->sort()->real_sort();
                    Term* seq = th.mk_eq(th.term(th.get_select_fun(ars), src, weak_idx),
                                         th.term(th.get_select_fun(ars), dst, weak_idx));
                    if (!guard_idxs.empty()) {
                        std::vector<Term*> guards;
                        for (Term* k : guard_idxs) guards.push_back(th.mk_not(th.mk_eq(weak_idx, k)));
                        Term* g = guards.size() == 1 ? guards[0] : th.mk_and(guards);
                        weq = th.mk_implies(g, seq);
                    } else {
                        weq = seq;
                    }
                } else if (all_idx_ab && ab_idxs.size() <= 6) {
                    weq = build_indexed_weak_eq(th, src, dst, ab_idxs);
                } else if (prefer_value_eq && store_cnt <= 6) {
                    weq = build_weak_eq_formula(th, src, dst, store_cnt);
                }
                if (weq && is_ab(weq)) parts.push_back(weq);
                else ok_all = false;
            } else if (saw_other_edge && saw_target_edge) {
                ok_all = false;
            }
            p = (q > p) ? q : (p + 1);
        }
        if (!ok_all || parts.empty()) return nullptr;
        Term* conj = (parts.size() == 1) ? parts[0] : th.mk_and(parts);
        return is_ab(conj) ? conj : nullptr;
    };

    if (rule == "readOverWeakEQ" || rule == "readConstWeakEQ" || rule == "weakeqExt") {
        Literal head_lit;
        bool any_a = false, any_b = false;
        for (Literal l : cls->literals()) {
            Color c = lit_color(l);
            if (c == Color::A) any_a = true;
            else if (c == Color::B) any_b = true;
            if (!l.is_negated() && head_lit.is_null()) {
                Term *la = nullptr, *lb = nullptr;
                if (unwrap_lit_eq(th, l, la, lb)) {
                    if (rule == "weakeqExt" && la->sort()->real_sort()->is_array_sort()) head_lit = l;
                    else if (rule != "weakeqExt" &&
                             ((la->is_application() && la->as_app()->function()->name() == smtlib::SELECT) ||
                              (lb->is_application() && lb->as_app()->function()->name() == smtlib::SELECT))) {
                        head_lit = l;
                    }
                }
            }
        }
        if (!head_lit.is_null()) {
            Color hc = lit_color(head_lit);
            Term* hpos = head_lit.get_smt_formula(th);
            bool rest_all_a = true, rest_all_b = true;
            for (Literal l : cls->literals()) {
                if (l == head_lit) continue;
                Color c = lit_color(l);
                if (c == Color::B) rest_all_a = false;
                if (c == Color::A) rest_all_b = false;
            }
            if (rest_all_a && hc == Color::B && is_ab(hpos)) return hpos;
            if (rest_all_b && hc == Color::A && is_ab(hpos)) return th.mk_not(hpos);
            if ((hc == Color::B || hc == Color::A) && any_a && any_b && !ann->paths().empty()) {
                bool sum_b = (hc == Color::A);
                std::vector<Term*> seg_itps;
                bool prefer_val = (rule == "readOverWeakEQ" || rule == "readConstWeakEQ");
                bool all_ok = true;
                for (const auto& seg : ann->paths()) {
                    if (Term* s = summarize_runs(seg, seg.weak_idx, prefer_val, sum_b)) {
                        seg_itps.push_back(s);
                    } else {
                        all_ok = false;
                    }
                }
                if (all_ok && !seg_itps.empty()) {
                    Term* res = (seg_itps.size() == 1) ? seg_itps[0] : th.mk_and(seg_itps);
                    if (sum_b) res = th.mk_not(res);
                    if (is_ab(res)) return res;
                }
            }
        }
        out_mixed = true;
        return nullptr;
    }

    if (rule == "constStoreEq") {
        Literal veq_lit;
        std::vector<Literal> path_lits;
        for (Literal l : cls->literals()) {
            if (!l.is_negated() && veq_lit.is_null()) {
                veq_lit = l;
            } else if (l.is_negated()) {
                path_lits.push_back(l);
            }
        }
        if (!veq_lit.is_null()) {
            Color vc = lit_color(veq_lit);
            Term* vpos = veq_lit.get_smt_formula(th);
            bool any_pa = false, any_pb = false;
            for (Literal pl : path_lits) {
                Color pc = lit_color(pl);
                if (pc == Color::A) any_pa = true;
                else if (pc == Color::B) any_pb = true;
            }
            // Pure path cases
            if (!any_pb && vc == Color::B && is_ab(vpos)) return vpos;
            if (!any_pa && vc == Color::A && is_ab(vpos)) return th.mk_not(vpos);

            // Mixed path case: prefer exact ProofPath segment recorded by WeakCongruencePath!
            if (vc != Color::B || !any_pa || !any_pb) {
                out_mixed = true;
                return nullptr;
            }
            if (!ann->paths().empty()) {
                if (Term* s = summarize_runs(ann->paths()[0], nullptr, false, false)) {
                    return s;
                }
            }
            // Fallback graph reconstruction if path segment was absent
            std::vector<Term*> a_summaries;
            struct Edge { Term* to; bool is_store; Term* idx; };
            std::unordered_map<Term*, std::vector<Edge>> a_graph;
            std::unordered_set<Term*> ab_arrays;
            std::unordered_set<Term*> a_nodes;

            auto add_edge = [&](Term* u, Term* v, bool is_sto, Term* idx) {
                a_graph[u].push_back({v, is_sto, idx});
                a_graph[v].push_back({u, is_sto, idx});
                a_nodes.insert(u);
                a_nodes.insert(v);
                if (u->sort()->real_sort()->is_array_sort() && is_ab(u)) ab_arrays.insert(u);
                if (v->sort()->real_sort()->is_array_sort() && is_ab(v)) ab_arrays.insert(v);
            };
            for (Literal pl : path_lits) {
                if (lit_color(pl) == Color::B) continue;
                Term *lhs = nullptr, *rhs = nullptr;
                if (!unwrap_lit_eq(th, pl, lhs, rhs)) continue;
                add_edge(lhs, rhs, false, nullptr);
                Term *ba = nullptr, *bi = nullptr, *bv = nullptr;
                if (is_store_app(lhs, ba, bi, bv)) add_edge(lhs, ba, true, bi);
                if (is_store_app(rhs, ba, bi, bv)) add_edge(rhs, ba, true, bi);
            }
            // Also include store edges from terms in A-only nodes that are themselves store(...)
            for (Term* nd : std::vector<Term*>(a_nodes.begin(), a_nodes.end())) {
                Term *ba = nullptr, *bi = nullptr, *bv = nullptr;
                if (is_store_app(nd, ba, bi, bv)) add_edge(nd, ba, true, bi);
            }

            if (ab_arrays.size() >= 2) {
                std::vector<Term*> ab_vec(ab_arrays.begin(), ab_arrays.end());
                std::unordered_set<Term*> visited_ab;
                for (size_t i = 0; i < ab_vec.size(); ++i) {
                    for (size_t j = i + 1; j < ab_vec.size(); ++j) {
                        Term* src = ab_vec[i];
                        Term* dst = ab_vec[j];
                        // BFS within a_graph for shortest store-count path between src and dst
                        std::unordered_map<Term*, Term*> prev;
                        std::unordered_map<Term*, Edge> prev_edge;
                        std::vector<Term*> q{src};
                        prev[src] = nullptr;
                        bool found = false;
                        for (size_t qi = 0; qi < q.size() && !found; ++qi) {
                            Term* u = q[qi];
                            auto git = a_graph.find(u);
                            if (git == a_graph.end()) continue;
                            for (const Edge& e : git->second) {
                                if (prev.count(e.to)) continue;
                                prev[e.to] = u;
                                prev_edge[e.to] = e;
                                if (e.to == dst) { found = true; break; }
                                // Stop at intermediate AB-shared arrays to keep segments minimal
                                if (ab_arrays.count(e.to)) continue;
                                q.push_back(e.to);
                            }
                        }
                        if (found) {
                            size_t store_cnt = 0;
                            bool all_idx_ab = true;
                            std::vector<Term*> indices;
                            for (Term* cur = dst; cur != src; cur = prev[cur]) {
                                const Edge& e = prev_edge[cur];
                                if (e.is_store) {
                                    ++store_cnt;
                                    if (e.idx && is_ab(e.idx)) indices.push_back(e.idx);
                                    else all_idx_ab = false;
                                }
                            }
                            Term* weq = nullptr;
                            if (store_cnt == 0) {
                                weq = th.mk_eq(src, dst);
                            } else if (all_idx_ab && indices.size() <= 6) {
                                weq = build_indexed_weak_eq(th, src, dst, indices);
                            } else if (store_cnt <= 6) {
                                weq = build_weak_eq_formula(th, src, dst, store_cnt);
                            }
                            if (weq && is_ab(weq)) {
                                a_summaries.push_back(weq);
                            }
                        }
                    }
                }
            }
            if (!a_summaries.empty()) {
                Term* conj = (a_summaries.size() == 1) ? a_summaries[0] : th.mk_and(a_summaries);
                if (is_ab(conj)) return conj;
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 5. extDiff: (a = b) \/ (select(a, @diff(a, b)) != select(b, @diff(a, b)))
    // ------------------------------------------------------------------------
    if (rule == "extDiff") {
        Literal ab_lit, sel_lit;
        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            if (!l.is_negated()) ab_lit = l;
            else sel_lit = l;
        }
        if (!ab_lit.is_null() && !sel_lit.is_null()) {
            Color ac = lit_color(ab_lit);
            Color sc = lit_color(sel_lit);
            Term* ab_pos = ab_lit.get_smt_formula(th);
            Term* sel_pos = sel_lit.negate().get_smt_formula(th);
            if (ac == Color::A && sc == Color::B) {
                if (is_ab(sel_pos)) return th.mk_not(sel_pos);
                if (is_ab(ab_pos)) return th.mk_not(ab_pos);
            } else if (ac == Color::B && sc == Color::A) {
                if (is_ab(ab_pos)) return ab_pos;
                if (is_ab(sel_pos)) return sel_pos;
            } else if (ac == Color::AB && sc == Color::A && is_ab(ab_pos)) {
                return ab_pos;
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 6. extStore1: (a = b) \/ (ab_base != base) \/ (ab_sto != sto) \/ (select(base, k) != v)
    // ------------------------------------------------------------------------
    if (rule == "extStore1") {
        Literal ab_lit, kv_lit;
        std::vector<Literal> prefix_lits;
        for (Literal l : cls->literals()) {
            Term *lhs = nullptr, *rhs = nullptr;
            if (!unwrap_lit_eq(th, l, lhs, rhs)) continue;
            if (!l.is_negated()) {
                ab_lit = l;
            } else {
                Term *sa = nullptr, *si = nullptr;
                if (is_select_app(lhs, sa, si) || is_select_app(rhs, sa, si)) {
                    kv_lit = l;
                } else {
                    prefix_lits.push_back(l);
                }
            }
        }
        if (!ab_lit.is_null() && !kv_lit.is_null()) {
            Color ac = lit_color(ab_lit);
            Color kc = lit_color(kv_lit);
            bool pref_a = true, pref_b = true;
            for (Literal pl : prefix_lits) {
                Color pc = lit_color(pl);
                if (pc == Color::B) pref_a = false;
                if (pc == Color::A) pref_b = false;
            }
            Term* ab_pos = ab_lit.get_smt_formula(th);
            Term* kv_pos = kv_lit.negate().get_smt_formula(th);
            if (pref_a && ac == Color::A && kc == Color::B) {
                if (is_ab(kv_pos)) return th.mk_not(kv_pos);
                if (is_ab(ab_pos)) return th.mk_not(ab_pos);
            }
            if (pref_a && ac == Color::B && kc == Color::A && is_ab(ab_pos)) {
                return ab_pos;
            }
            if (pref_b && ac == Color::B && kc == Color::A) {
                if (is_ab(kv_pos)) return kv_pos;
            }
            if (pref_b && ac == Color::A && kc == Color::B && is_ab(ab_pos)) {
                return th.mk_not(ab_pos);
            }
        }
        out_mixed = true;
        return nullptr;
    }

    // ------------------------------------------------------------------------
    // 7. extFinite: (a = b) \/ (select(a, 0) != select(b, 0)) \/ ...
    // ------------------------------------------------------------------------
    if (rule == "extFinite") {
        Literal ab_lit;
        std::vector<Literal> sel_lits;
        for (Literal l : cls->literals()) {
            if (!l.is_negated()) ab_lit = l;
            else sel_lits.push_back(l);
        }
        if (!ab_lit.is_null()) {
            Color ac = lit_color(ab_lit);
            Term* ab_pos = ab_lit.get_smt_formula(th);
            std::vector<Term*> a_eqs, b_neqs;
            bool ok = true;
            for (Literal sl : sel_lits) {
                Color sc = lit_color(sl);
                Term* spos = sl.negate().get_smt_formula(th);
                if (sc == Color::A) {
                    if (is_ab(spos)) a_eqs.push_back(spos);
                } else if (sc == Color::B) {
                    if (is_ab(spos)) b_neqs.push_back(th.mk_not(spos));
                } else {
                    if (is_ab(spos)) b_neqs.push_back(th.mk_not(spos));
                }
            }
            if (ok) {
                bool all_s_a = true, all_s_b = true;
                for (Literal sl : sel_lits) {
                    Color sc = lit_color(sl);
                    if (sc == Color::B) all_s_a = false;
                    if (sc == Color::A) all_s_b = false;
                }
                if (all_s_a && ac == Color::B && is_ab(ab_pos)) return ab_pos;
                if (all_s_b && ac == Color::A && is_ab(ab_pos)) return th.mk_not(ab_pos);
                if (ac == Color::A && !a_eqs.empty() && a_eqs.size() + b_neqs.size() == sel_lits.size()) {
                    // I = (not (a = b)) /\ AND_{sel in A} (sel_eq)
                    std::vector<Term*> parts;
                    if (is_ab(ab_pos)) parts.push_back(th.mk_not(ab_pos));
                    for (Term* e : a_eqs) parts.push_back(e);
                    if (!parts.empty()) {
                        Term* res = parts.size() == 1 ? parts[0] : th.mk_and(parts);
                        if (is_ab(res)) return res;
                    }
                }
                if (ac == Color::B && !b_neqs.empty() && a_eqs.size() + b_neqs.size() == sel_lits.size()) {
                    std::vector<Term*> parts;
                    if (is_ab(ab_pos)) parts.push_back(ab_pos);
                    for (Term* e : b_neqs) parts.push_back(e);
                    if (!parts.empty()) {
                        Term* res = parts.size() == 1 ? parts[0] : th.mk_or(parts);
                        if (is_ab(res)) return res;
                    }
                }
            }
        }
        out_mixed = true;
        return nullptr;
    }

    out_mixed = true;
    return nullptr;
}

} // namespace smtinterpol
