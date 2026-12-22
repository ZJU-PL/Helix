#include "interpolate/interpolator.hpp"
#include "interpolate/array_interpolator.hpp"
#include "interpolate/cc_interpolator.hpp"
#include "interpolate/datatype_interpolator.hpp"
#include "interpolate/interpolant_purifier.hpp"
#include "interpolate/la_interpolator.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/cclosure/cc_term.hpp"
#include "theory/linar/linar_solve.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix {

void Interpolator::collect_symbols(const Term* root, std::unordered_set<FunctionSymbol*>& out) {
    if (!root) return;
    std::unordered_set<FunctionSymbol*> raw;
    collect_uninterpreted_funs(root, raw);
    for (FunctionSymbol* fn : raw) {
        // Datatype constructors, selectors, and testers are interpreted theory symbols
        // (INTERNAL in Java SMTInterpol), so they are always shared across interpolant cuts.
        if (fn->is_constructor() || fn->is_selector() || fn->is_tester()) continue;
        out.insert(fn);
    }
}

Interpolator::Interpolator(Theory& theory, const Clause* unsat_clause,
                           const std::unordered_map<std::string, int>& assertion_to_partition,
                           int num_partitions,
                           std::span<const int> start_of_subtree,
                           std::span<Term* const> partition_formulas)
    : th_(theory), unsat_clause_(unsat_clause), part_map_(assertion_to_partition),
      num_parts_(num_partitions),
      start_of_subtree_(start_of_subtree.begin(), start_of_subtree.end()),
      part_formulas_(partition_formulas.begin(), partition_formulas.end()),
      part_syms_(num_partitions) {
    // Seed symbol sets and unnamed-formula fallback map from explicit partition formulas
    // (covers unused shared symbols, mixed-cut projection, and unnamed API assertions).
    for (int i = 0; i < num_parts_ && i < static_cast<int>(part_formulas_.size()); ++i) {
        if (!part_formulas_[i]) continue;
        collect_symbols(part_formulas_[i], part_syms_[i]);
        std::vector<Term*> stk{part_formulas_[i]};
        while (!stk.empty()) {
            Term* node = stk.back();
            stk.pop_back();
            if (!node) continue;
            Term* bare = strip_annotations(node);
            part_formula_map_.emplace(bare, i);
            if (bare->is_application() && bare->as_app()->function()->name() == smtlib::AND) {
                for (Term* p : bare->as_app()->parameters()) stk.push_back(p);
            }
        }
    }
    // Walk proof DAG to gather uninterpreted symbols per partition from asserted leaves
    std::unordered_set<const Clause*> visited;
    std::vector<const Clause*> st;
    if (unsat_clause_) st.push_back(unsat_clause_);
    while (!st.empty()) {
        const Clause* c = st.back();
        st.pop_back();
        if (!c || !visited.insert(c).second) continue;
        int pid = lookup_partition(c->source_annot);
        const ProofNode* pn = c->proof();
        if (!pn || pn->is_leaf()) {
            bool use_part_formula = (pid >= 0 && pid < static_cast<int>(part_formulas_.size()) && part_formulas_[pid] != nullptr);
            if (pid >= 0 && pid < num_parts_) {
                if (c->source_annot && c->source_annot->orig_formula()) {
                    collect_symbols(c->source_annot->orig_formula(), part_syms_[pid]);
                }
                if (!use_part_formula) {
                    for (Literal l : c->literals()) {
                        collect_symbols(l.get_smt_formula(th_), part_syms_[pid]);
                    }
                }
            }
            if (pn && pn->is_leaf()) {
                const auto* leaf = static_cast<const LeafNode*>(pn);
                if (leaf->leaf_kind() == LeafNode::ASSERTED && leaf->annotation() && leaf->annotation()->is_source()) {
                    const auto* sa = static_cast<const SourceAnnotation*>(leaf->annotation());
                    int spid = lookup_partition(sa);
                    if (spid >= 0 && spid < num_parts_) {
                        bool has_pf = (spid < static_cast<int>(part_formulas_.size()) && part_formulas_[spid] != nullptr);
                        if (sa->orig_formula()) collect_symbols(sa->orig_formula(), part_syms_[spid]);
                        if (!has_pf) {
                            for (Literal l : leaf->literals()) collect_symbols(l.get_smt_formula(th_), part_syms_[spid]);
                        }
                    }
                }
            }
        } else {
            const auto* res = static_cast<const ResolutionNode*>(pn);
            st.push_back(res->primary());
            for (const auto& step : res->steps()) st.push_back(step.secondary);
        }
    }
}

int Interpolator::lookup_partition(const SourceAnnotation* sa) const {
    if (!sa) return -1;
    if (!sa->name().empty()) {
        if (auto it = part_map_.find(sa->name()); it != part_map_.end()) return it->second;
    }
    if (sa->orig_formula()) {
        if (auto it = part_formula_map_.find(strip_annotations(sa->orig_formula()));
            it != part_formula_map_.end()) {
            return it->second;
        }
    }
    return -1;
}

Interpolator::Color Interpolator::classify_symbol(FunctionSymbol* fn, int cut_start, int cut_end) const {
    bool in_a = false, in_b = false;
    for (int i = 0; i < num_parts_; ++i) {
        if (part_syms_[i].count(fn)) {
            if (is_in_a(i, cut_start, cut_end)) in_a = true;
            else in_b = true;
        }
    }
    if (in_a && in_b) return Color::AB;
    if (in_a) return Color::A;
    if (in_b) return Color::B;
    return Color::AB;
}

Interpolator::Color Interpolator::classify_term(const Term* t, int cut_start, int cut_end) const {
    std::unordered_set<FunctionSymbol*> syms;
    collect_symbols(t, syms);
    if (syms.empty()) return Color::AB;
    bool has_a = false, has_b = false;
    for (FunctionSymbol* fn : syms) {
        Color c = classify_symbol(fn, cut_start, cut_end);
        if (c == Color::A) has_a = true;
        else if (c == Color::B) has_b = true;
    }
    if (has_a && !has_b) return Color::A;
    if (has_b && !has_a) return Color::B;
    return Color::AB;
}

Interpolator::Color Interpolator::classify_literal(Literal l, int cut_start, int cut_end) const {
    Term* t = l.get_smt_formula(th_);
    return classify_term(t, cut_start, cut_end);
}

bool Interpolator::is_mixed_term(const Term* t, int cut_start, int cut_end) const {
    std::unordered_set<FunctionSymbol*> syms;
    collect_symbols(t, syms);
    bool has_a = false, has_b = false;
    for (FunctionSymbol* fn : syms) {
        Color c = classify_symbol(fn, cut_start, cut_end);
        if (c == Color::A) has_a = true;
        else if (c == Color::B) has_b = true;
    }
    return has_a && has_b;
}

bool Interpolator::is_pure_ab(const Term* t, int cut_start, int cut_end) const {
    std::unordered_set<FunctionSymbol*> syms;
    collect_symbols(t, syms);
    for (FunctionSymbol* fn : syms) {
        if (classify_symbol(fn, cut_start, cut_end) != Color::AB) return false;
    }
    return true;
}

Term* Interpolator::interpolate_la_lemma(const Clause* cls, int cut_start, int cut_end, bool& out_mixed) {
    auto to_la_color = [](Color c) {
        switch (c) {
            case Color::A: return LAInterpolator::Color::A;
            case Color::B: return LAInterpolator::Color::B;
            case Color::AB: return LAInterpolator::Color::AB;
        }
        return LAInterpolator::Color::AB;
    };
    return LAInterpolator::interpolate_lemma(
        th_, cls,
        [&](const Term* t) { return to_la_color(classify_term(t, cut_start, cut_end)); },
        [&](Literal l) { return to_la_color(classify_literal(l, cut_start, cut_end)); },
        [&](const Term* t) { return is_mixed_term(t, cut_start, cut_end); },
        out_mixed);
}

Term* Interpolator::interpolate_cc_lemma(const Clause* cls, int cut_start, int cut_end, bool& out_mixed) {
    auto to_cc_color = [](Color c) {
        switch (c) {
            case Color::A: return CCInterpolator::Color::A;
            case Color::B: return CCInterpolator::Color::B;
            case Color::AB: return CCInterpolator::Color::AB;
        }
        return CCInterpolator::Color::AB;
    };
    return CCInterpolator::interpolate_lemma(
        th_, cls,
        [&](const Term* t) { return to_cc_color(classify_term(t, cut_start, cut_end)); },
        [&](Literal l) { return to_cc_color(classify_literal(l, cut_start, cut_end)); },
        [&](FunctionSymbol* fn) { return to_cc_color(classify_symbol(fn, cut_start, cut_end)); },
        [&](const Term* t) { return is_mixed_term(t, cut_start, cut_end); },
        out_mixed);
}

Term* Interpolator::interpolate_array_lemma(const Clause* cls, const CCAnnotation* ann, int cut_start, int cut_end, bool& out_mixed) {
    bool has_a = false, has_b = false;
    for (Literal l : cls->literals()) {
        if (is_mixed_term(l.get_smt_formula(th_), cut_start, cut_end)) out_mixed = true;
        Color c = classify_literal(l, cut_start, cut_end);
        if (c == Color::A) has_a = true;
        else if (c == Color::B) has_b = true;
    }
    if (!has_a) return th_.true_term();
    if (!has_b) return th_.false_term();

    auto to_arr_color = [](Color c) {
        switch (c) {
            case Color::A: return ArrayInterpolator::Color::A;
            case Color::B: return ArrayInterpolator::Color::B;
            case Color::AB: return ArrayInterpolator::Color::AB;
        }
        return ArrayInterpolator::Color::AB;
    };
    if (Term* arr_itp = ArrayInterpolator::interpolate_lemma(
            th_, cls, ann,
            [&](const Term* t) { return to_arr_color(classify_term(t, cut_start, cut_end)); },
            [&](Literal l) { return to_arr_color(classify_literal(l, cut_start, cut_end)); },
            out_mixed)) {
        return arr_itp;
    }

    auto is_ab = [&](Term* t) { return t && classify_term(t, cut_start, cut_end) == Color::AB; };
    auto is_eq_app = [](Term* t, Term*& lhs, Term*& rhs) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS && t->as_app()->num_params() == 2) {
            lhs = t->as_app()->param(0);
            rhs = t->as_app()->param(1);
            return true;
        }
        return false;
    };
    auto is_store_app = [](Term* t, Term*& base, Term*& idx, Term*& val) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE && t->as_app()->num_params() == 3) {
            base = t->as_app()->param(0);
            idx = t->as_app()->param(1);
            val = t->as_app()->param(2);
            return true;
        }
        return false;
    };

    const std::string& rule = ann->rule();
    if (rule == "selectOverStore") {
        // Identify store_eq (b != store(a, i, v)), idx_eq (i = j or i != j), sel_eq (sel(b,j) = sel(a,j) or v)
        Term *arr_a = nullptr, *arr_b = nullptr, *sto_i = nullptr, *sto_v = nullptr, *sel_j = nullptr;
        Literal store_lit, idx_lit, sel_lit;
        bool is_branch1 = false;
        for (Literal l : cls->literals()) {
            Term* f = l.get_smt_formula(th_);
            Term* pos = (l.is_negated() && f->is_application() && f->as_app()->function()->name() == smtlib::NOT)
                ? f->as_app()->param(0) : f;
            Term *lhs = nullptr, *rhs = nullptr;
            if (!is_eq_app(pos, lhs, rhs)) continue;
            Term *ba = nullptr, *bi = nullptr, *bv = nullptr;
            if (l.is_negated() && (is_store_app(rhs, ba, bi, bv) || is_store_app(lhs, ba, bi, bv))) {
                bool rhs_sto = is_store_app(rhs, ba, bi, bv);
                arr_b = rhs_sto ? lhs : rhs;
                arr_a = ba; sto_i = bi; sto_v = bv;
                store_lit = l;
            } else if (!l.is_negated() && ((lhs->is_application() && lhs->as_app()->function()->name() == smtlib::SELECT) ||
                                           (rhs->is_application() && rhs->as_app()->function()->name() == smtlib::SELECT))) {
                sel_lit = l;
                if (lhs->is_application() && lhs->as_app()->function()->name() == smtlib::SELECT) {
                    sel_j = lhs->as_app()->param(1);
                } else {
                    sel_j = rhs->as_app()->param(1);
                }
                if (!(lhs->is_application() && lhs->as_app()->function()->name() == smtlib::SELECT &&
                      rhs->is_application() && rhs->as_app()->function()->name() == smtlib::SELECT)) {
                    is_branch1 = true;
                }
            } else {
                idx_lit = l;
            }
        }
        if (arr_a && arr_b && sto_i && !sel_lit.is_null()) {
            Color sc = classify_literal(store_lit, cut_start, cut_end);
            Color ic = idx_lit.is_null() ? Color::AB : classify_literal(idx_lit, cut_start, cut_end);
            Color vc = classify_literal(sel_lit, cut_start, cut_end);
            Term* idx_pos = idx_lit.is_null() ? nullptr : (idx_lit.is_negated() ? idx_lit.negate() : idx_lit).get_smt_formula(th_);
            Term* sel_pos = sel_lit.get_smt_formula(th_);
            // Also extract b from select(b, j) when store_lit is omitted (b == store(a, i, v))
            if (!is_branch1 && is_ab(arr_a) && is_ab(arr_b) && is_ab(sto_i)) {
                Sort* ars = arr_b->sort()->real_sort();
                Term* proj = th_.mk_eq(arr_b, th_.term(th_.get_store_fun(ars), arr_a, sto_i,
                    th_.term(th_.get_select_fun(ars), arr_b, sto_i)));
                if (sc == Color::A) return proj;
                if (sc == Color::B && (vc == Color::A || ic == Color::A)) return th_.mk_not(proj);
            }
            if (is_branch1 && is_ab(arr_b) && is_ab(sto_i) && sto_v && is_ab(sto_v)) {
                Sort* ars = arr_b->sort()->real_sort();
                Term* proj = th_.mk_eq(th_.term(th_.get_select_fun(ars), arr_b, sto_i), sto_v);
                if (sc == Color::A) return proj;
                if (sc == Color::B && (vc == Color::A || ic == Color::A)) return th_.mk_not(proj);
            }
            if (sc == Color::A) {
                if (ic == Color::AB && idx_pos && vc == Color::A) return idx_lit.is_negated() ? th_.mk_not(idx_pos) : idx_pos;
                if (vc == Color::AB && ic == Color::A) return sel_pos;
                out_mixed = true;
            } else if (sc == Color::B) {
                if (ic == Color::AB && idx_pos && vc == Color::B) return idx_lit.is_negated() ? idx_pos : th_.mk_not(idx_pos);
                if (vc == Color::AB && ic == Color::B) return th_.mk_not(sel_pos);
                out_mixed = true;
            } else {
                out_mixed = true;
            }
            // Fall back to AB-shared congruence summary over store(a, i, v) = b
            if (is_branch1 && is_ab(arr_b) && sel_j && is_ab(sel_j) && sto_v && is_ab(sto_v) && sc == Color::A &&
                !idx_lit.is_null() && idx_lit.is_negated() && ic == Color::A) {
                Sort* ars = arr_b->sort()->real_sort();
                return th_.mk_eq(th_.term(th_.get_select_fun(ars), arr_b, sel_j), sto_v);
            }
        } else {
            out_mixed = true;
        }
    } else if (rule == "constArray" || rule == "constArrayEq" || rule == "extDiff") {
        // Single-literal / 2-literal AB-shared projection
        std::vector<Term*> a_proj, b_proj;
        for (Literal l : cls->literals()) {
            Color c = classify_literal(l, cut_start, cut_end);
            if (c == Color::AB) {
                Term* lt = l.get_smt_formula(th_);
                // Check which side needs it
                a_proj.push_back(lt);
                b_proj.push_back(th_.mk_not(lt));
            }
        }
        if (a_proj.size() == 1) {
            // Determine whether the non-AB literals are in A or B
            int n_a = 0, n_b = 0;
            for (Literal l : cls->literals()) {
                Color c = classify_literal(l, cut_start, cut_end);
                if (c == Color::A) ++n_a;
                else if (c == Color::B) ++n_b;
            }
            if (n_a > 0 && n_b == 0) return a_proj[0];
            if (n_b > 0 && n_a == 0) return b_proj[0];
        }
        out_mixed = true;
    }
    out_mixed = true;
    return interpolate_cc_lemma(cls, cut_start, cut_end, out_mixed);
}

Term* Interpolator::interpolate_leaf(const Clause* cls, int cut_start, int cut_end, bool& out_mixed) {
    // Determine if leaf is an asserted clause in A or B
    int pid = lookup_partition(cls->source_annot);
    const ProofNode* pn = cls->proof();
    if (pid < 0 && pn && pn->is_leaf()) {
        const auto* leaf = static_cast<const LeafNode*>(pn);
        if (leaf->leaf_kind() == LeafNode::ASSERTED && leaf->annotation() && leaf->annotation()->is_source()) {
            pid = lookup_partition(static_cast<const SourceAnnotation*>(leaf->annotation()));
        }
    }
    if (pid >= 0) {
        bool in_a = is_in_a(pid, cut_start, cut_end);
        // Quantifier instantiations inherit source_annot from A even when instantiated with B-local terms (and vice versa).
        for (Literal l : cls->literals()) {
            std::unordered_set<FunctionSymbol*> syms;
            collect_symbols(l.get_smt_formula(th_), syms);
            for (FunctionSymbol* fn : syms) {
                Color c = classify_symbol(fn, cut_start, cut_end);
                if ((in_a && c == Color::B) || (!in_a && c == Color::A)) {
                    out_mixed = true;
                    break;
                }
            }
            if (out_mixed) break;
        }
        return in_a ? th_.false_term() : th_.true_term();
    }

    // Theory lemma / tautology
    const IAnnotation* eff_ann = cls->annotation;
    if (!eff_ann && pn && pn->is_leaf()) {
        eff_ann = static_cast<const LeafNode*>(pn)->annotation();
    }
    if (eff_ann && eff_ann->is_la()) {
        return interpolate_la_lemma(cls, cut_start, cut_end, out_mixed);
    }
    if (eff_ann && eff_ann->is_cc()) {
        const auto* cann = static_cast<const CCAnnotation*>(eff_ann);
        if (cann->kind() == CCAnnotation::Kind::Array) {
            return interpolate_array_lemma(cls, cann, cut_start, cut_end, out_mixed);
        }
        if (cann->kind() == CCAnnotation::Kind::DataType) {
            for (Literal l : cls->literals()) {
                if (is_mixed_term(l.get_smt_formula(th_), cut_start, cut_end)) {
                    out_mixed = true;
                    break;
                }
            }
            auto to_dt_color = [](Color c) {
                switch (c) {
                    case Color::A: return DatatypeInterpolator::Color::A;
                    case Color::B: return DatatypeInterpolator::Color::B;
                    case Color::AB: return DatatypeInterpolator::Color::AB;
                }
                return DatatypeInterpolator::Color::AB;
            };
            if (Term* dt_itp = DatatypeInterpolator::interpolate_lemma(
                    th_, cls, cann,
                    [&](const Term* t) { return to_dt_color(classify_term(t, cut_start, cut_end)); },
                    [&](Literal l) { return to_dt_color(classify_literal(l, cut_start, cut_end)); },
                    out_mixed)) {
                return dt_itp;
            }
            out_mixed = true;
            return th_.true_term();
        }
        return interpolate_cc_lemma(cls, cut_start, cut_end, out_mixed);
    }

    // Generic tautology / pure clause classification
    bool has_a = false, has_b = false;
    for (Literal l : cls->literals()) {
        Color c = classify_literal(l, cut_start, cut_end);
        if (c == Color::A) has_a = true;
        else if (c == Color::B) has_b = true;
    }
    if (has_a && !has_b) return th_.false_term();
    if (has_b && !has_a) return th_.true_term();
    return th_.true_term();
}

Term* Interpolator::compute_single_cut(int cut_start, int cut_end, bool& out_has_mixed) {
    out_has_mixed = false;
    if (!unsat_clause_) return th_.true_term();
    std::unordered_map<const Clause*, Term*> memo;

    struct Frame { const Clause* c; bool post; };
    std::vector<Frame> st;
    st.push_back({unsat_clause_, false});

    while (!st.empty()) {
        auto [c, post] = st.back();
        st.pop_back();
        if (!c || memo.count(c)) continue;

        const ProofNode* pn = c->proof();
        if (!pn || pn->is_leaf()) {
            memo[c] = interpolate_leaf(c, cut_start, cut_end, out_has_mixed);
            continue;
        }
        const auto* res = static_cast<const ResolutionNode*>(pn);
        if (!post) {
            st.push_back({c, true});
            if (res->primary() && !memo.count(res->primary())) st.push_back({res->primary(), false});
            for (const auto& step : res->steps()) {
                if (step.secondary && !memo.count(step.secondary)) st.push_back({step.secondary, false});
            }
        } else {
            Term* acc = memo.count(res->primary()) ? memo[res->primary()] : th_.true_term();
            // Track current literal set so we know the exact polarity of `step.pivot` in primary vs secondary!
            std::unordered_set<Literal, LiteralHash> cur_lits(
                res->primary()->literals().begin(), res->primary()->literals().end());
            for (const auto& step : res->steps()) {
                if (!step.secondary) continue;
                Term* sec = memo.count(step.secondary) ? memo[step.secondary] : th_.true_term();
                if (is_mixed_term(step.pivot.get_smt_formula(th_), cut_start, cut_end)) out_has_mixed = true;
                Color col = classify_literal(step.pivot, cut_start, cut_end);
                bool piv_in_sec = false;
                for (Literal sl : step.secondary->literals()) {
                    if (sl == step.pivot) { piv_in_sec = true; break; }
                }
                bool piv_in_prim = cur_lits.count(step.pivot) > 0;
                bool neg_piv_in_prim = cur_lits.count(step.pivot.negate()) > 0;
                if (col == Color::A) {
                    acc = th_.mk_or(acc, sec);
                } else if (col == Color::B) {
                    acc = th_.mk_and(acc, sec);
                } else {
                    Term* pt = step.pivot.get_smt_formula(th_);
                    if (piv_in_sec && neg_piv_in_prim) {
                        acc = th_.mk_ite(pt, acc, sec);
                    } else if (piv_in_prim && !piv_in_sec) {
                        acc = th_.mk_ite(pt, sec, acc);
                    } else {
                        acc = th_.mk_ite(pt, acc, sec);
                    }
                }
                if (piv_in_sec) {
                    cur_lits.erase(step.pivot.negate());
                    for (Literal sl : step.secondary->literals()) {
                        if (sl != step.pivot) cur_lits.insert(sl);
                    }
                } else {
                    cur_lits.erase(step.pivot);
                    for (Literal sl : step.secondary->literals()) {
                        if (sl != step.pivot.negate()) cur_lits.insert(sl);
                    }
                }
            }
            memo[c] = acc;
        }
    }

    auto it = memo.find(unsat_clause_);
    return it == memo.end() ? th_.true_term() : it->second;
}

Term* Interpolator::project_a_summary(const std::vector<Term*>& a_inputs, int cut_start, int cut_end) {
    // Sound 5-rule A-side Craig projection (only emits formulas strictly entailed by a_inputs
    // using exclusively AB-shared symbols):
    //   1. Directly retain AB-pure top-level conjuncts
    //   2. Congruence closure + AB-witness projection (incl. disequalities)
    //   3. Array weak-equivalence store chains, const-array chains, & read-over-store transfers
    //   4. Linear arithmetic integer divisibility + bounded Fourier-Motzkin elimination
    //   5. Squeezed-equality LA+CC congruence (s_lo <= x <= s_hi & f(x)=y => (s_lo=s_hi => f(s_lo)=y))
    std::vector<Term*> conjuncts;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_conj;
    auto push_conj = [&](Term* t) {
        if (!t) return;
        t = strip_annotations(t);
        if (t->is_let()) t = formula_unlet(t);
        if (t == th_.true_term()) return;
        std::vector<Term*> st{t};
        while (!st.empty()) {
            Term* cur = st.back(); st.pop_back();
            cur = strip_annotations(cur);
            if (cur->is_let()) { st.push_back(formula_unlet(cur)); continue; }
            if (cur->is_application() && cur->as_app()->function()->name() == smtlib::ITE && cur->as_app()->num_params() == 3) {
                Term* cond = cur->as_app()->param(0);
                Term* tb = cur->as_app()->param(1);
                Term* fb = cur->as_app()->param(2);
                if (tb == th_.true_term() && fb == th_.false_term()) { st.push_back(cond); continue; }
                if (tb == th_.false_term() && fb == th_.true_term()) { st.push_back(th_.mk_not(cond)); continue; }
                if (fb == th_.false_term()) { st.push_back(cond); st.push_back(tb); continue; }
                if (tb == th_.false_term()) { st.push_back(th_.mk_not(cond)); st.push_back(fb); continue; }
            }
            if (cur->is_application() && cur->as_app()->function()->name() == smtlib::EQUALS && cur->as_app()->num_params() == 2) {
                Term* ea = cur->as_app()->param(0);
                Term* eb = cur->as_app()->param(1);
                if (ea == th_.true_term() && eb->sort()->is_bool_sort()) { st.push_back(eb); continue; }
                if (eb == th_.true_term() && ea->sort()->is_bool_sort()) { st.push_back(ea); continue; }
                if (ea == th_.false_term() && eb->sort()->is_bool_sort()) { st.push_back(th_.mk_not(eb)); continue; }
                if (eb == th_.false_term() && ea->sort()->is_bool_sort()) { st.push_back(th_.mk_not(ea)); continue; }
            }
            if (cur->is_application() && cur->as_app()->function()->name() == smtlib::NOT && cur->as_app()->num_params() == 1) {
                Term* inner = strip_annotations(cur->as_app()->param(0));
                if (inner->is_application() && inner->as_app()->function()->name() == smtlib::EQUALS && inner->as_app()->num_params() == 2) {
                    Term* ea = inner->as_app()->param(0);
                    Term* eb = inner->as_app()->param(1);
                    if (ea == th_.true_term() && eb->sort()->is_bool_sort()) { st.push_back(th_.mk_not(eb)); continue; }
                    if (eb == th_.true_term() && ea->sort()->is_bool_sort()) { st.push_back(th_.mk_not(ea)); continue; }
                    if (ea == th_.false_term() && eb->sort()->is_bool_sort()) { st.push_back(eb); continue; }
                    if (eb == th_.false_term() && ea->sort()->is_bool_sort()) { st.push_back(ea); continue; }
                }
            }
            if (cur->is_application() && cur->as_app()->function()->name() == smtlib::AND) {
                for (Term* p : cur->as_app()->parameters()) st.push_back(p);
            } else if (seen_conj.insert(cur).second) {
                conjuncts.push_back(cur);
            }
        }
    };
    for (Term* a : a_inputs) push_conj(a);
    // Reduce Pudlák (ite cond tb fb) conjuncts using already-asserted positive/negative unit facts
    // so downstream tree/sequence cuts inherit facts guarded by earlier pivots (e.g. dt_project005).
    {
        auto eval_bool = [&](Term* cond) -> int {
            cond = strip_annotations(cond);
            bool neg = false;
            Term* inner = cond;
            if (inner->is_application() && inner->as_app()->function()->name() == smtlib::NOT &&
                inner->as_app()->num_params() == 1) {
                neg = true;
                inner = strip_annotations(inner->as_app()->param(0));
            }
            if (inner->is_application() && inner->as_app()->function()->name() == smtlib::EQUALS &&
                inner->as_app()->num_params() == 2) {
                Term* ea = inner->as_app()->param(0);
                Term* eb = inner->as_app()->param(1);
                if (ea == th_.true_term() && eb->sort()->is_bool_sort()) inner = eb;
                else if (eb == th_.true_term() && ea->sort()->is_bool_sort()) inner = ea;
                else if (ea == th_.false_term() && eb->sort()->is_bool_sort()) { inner = eb; neg = !neg; }
                else if (eb == th_.false_term() && ea->sort()->is_bool_sort()) { inner = ea; neg = !neg; }
            }
            if (inner == th_.true_term()) return neg ? -1 : 1;
            if (inner == th_.false_term()) return neg ? 1 : -1;
            if (seen_conj.count(inner)) return neg ? -1 : 1;
            if (seen_conj.count(th_.mk_not(inner))) return neg ? 1 : -1;
            return 0;
        };
        bool ich = true;
        int iters = 0;
        while (ich && iters < 6 && conjuncts.size() < 96) {
            ich = false;
            ++iters;
            size_t n = conjuncts.size();
            for (size_t i = 0; i < n; ++i) {
                Term* c = conjuncts[i];
                if (!c->is_application() || c->as_app()->function()->name() != smtlib::ITE ||
                    c->as_app()->num_params() != 3) continue;
                int v = eval_bool(c->as_app()->param(0));
                if (v == 0) continue;
                Term* branch = (v > 0) ? c->as_app()->param(1) : c->as_app()->param(2);
                size_t before = conjuncts.size();
                push_conj(branch);
                if (conjuncts.size() > before) ich = true;
            }
        }
    }

    std::vector<Term*> summary;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_sum;
    auto emit = [&](Term* f) {
        if (!f || f == th_.true_term()) return;
        if (f->is_application() && f->as_app()->function()->name() == smtlib::EQUALS &&
            f->as_app()->num_params() == 2 && f->as_app()->param(0) == f->as_app()->param(1)) return;
        if (summary.size() >= (num_parts_ > 8 ? 32u : 64u)) return;
        if (!is_pure_ab(f, cut_start, cut_end)) return;
        if (seen_sum.insert(f).second) summary.push_back(f);
    };

    // Helper term matchers
    auto is_eq = [](Term* t, Term*& lhs, Term*& rhs) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS && t->as_app()->num_params() == 2) {
            lhs = t->as_app()->param(0); rhs = t->as_app()->param(1); return true;
        }
        return false;
    };
    auto is_not_eq = [&](Term* t, Term*& lhs, Term*& rhs) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT && t->as_app()->num_params() == 1) {
            return is_eq(t->as_app()->param(0), lhs, rhs);
        }
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::DISTINCT && t->as_app()->num_params() == 2) {
            lhs = t->as_app()->param(0); rhs = t->as_app()->param(1); return true;
        }
        return false;
    };
    auto is_store = [](Term* t, Term*& base, Term*& idx, Term*& val) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::STORE && t->as_app()->num_params() == 3) {
            base = t->as_app()->param(0); idx = t->as_app()->param(1); val = t->as_app()->param(2); return true;
        }
        return false;
    };
    auto is_select = [](Term* t, Term*& arr, Term*& idx) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::SELECT && t->as_app()->num_params() == 2) {
            arr = t->as_app()->param(0); idx = t->as_app()->param(1); return true;
        }
        return false;
    };
    auto is_const_arr = [](Term* t, Term*& val) {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::CONST_SYM && t->sort()->is_array_sort() && t->as_app()->num_params() == 1) {
            val = t->as_app()->param(0); return true;
        }
        return false;
    };

    // Collect terms, equalities, disequalities, and affine constraints from flattened A-conjuncts
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> a_terms;
    auto add_sub = [&](Term* root) {
        std::vector<Term*> st{root};
        while (!st.empty()) {
            Term* t = st.back(); st.pop_back();
            if (!t || !a_terms.insert(t).second) continue;
            if (t->is_application()) for (Term* p : t->as_app()->parameters()) st.push_back(p);
            else if (t->is_quantified()) st.push_back(t->as_quant()->subformula());
        }
    };
    std::vector<std::pair<Term*, Term*>> pos_eqs, neg_eqs;
    struct LinCstr { SMTAffineTerm aff; bool strict; bool is_int; };
    std::vector<LinCstr> cstrs;

    auto add_lin_from_ineq = [&](Term* t) {
        if (!t->is_application() || t->as_app()->num_params() != 2) return;
        std::string_view fn = t->as_app()->function()->name();
        Term* lhs = t->as_app()->param(0);
        Term* rhs = t->as_app()->param(1);
        bool is_int = lhs->sort()->is_int_sort() && rhs->sort()->is_int_sort();
        auto push_cmp = [&](Term* a, Term* b, bool strict) {
            SMTAffineTerm diff = SMTAffineTerm::from_term(a);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
            if (is_int && strict) {
                diff.add(Rational::one());
                strict = false;
            }
            cstrs.push_back({std::move(diff), strict, is_int});
        };
        if (fn == smtlib::LEQ) push_cmp(lhs, rhs, false);
        else if (fn == smtlib::LT) push_cmp(lhs, rhs, true);
        else if (fn == smtlib::GEQ) push_cmp(rhs, lhs, false);
        else if (fn == smtlib::GT) push_cmp(rhs, lhs, true);
    };

    for (Term* c : conjuncts) {
        if (c == th_.false_term()) return th_.false_term();
        add_sub(c);
        // Rule 1: retain AB-pure conjuncts directly
        if (is_pure_ab(c, cut_start, cut_end)) emit(c);
        if (a_terms.size() > 400 || conjuncts.size() > 96) continue;
        Term *l = nullptr, *r = nullptr;
        if (is_eq(c, l, r)) {
            pos_eqs.emplace_back(l, r);
            if (l->sort()->is_numeric_sort()) {
                bool is_int = l->sort()->is_int_sort() && r->sort()->is_int_sort();
                SMTAffineTerm d1 = SMTAffineTerm::from_term(l);
                d1.add(Rational::mone(), SMTAffineTerm::from_term(r));
                SMTAffineTerm d2 = d1; d2.negate();
                cstrs.push_back({std::move(d1), false, is_int});
                cstrs.push_back({std::move(d2), false, is_int});
            }
        } else if (is_not_eq(c, l, r)) {
            neg_eqs.emplace_back(l, r);
        } else if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
            Term* inner = c->as_app()->param(0);
            if (inner->is_application() && inner->as_app()->num_params() == 2) {
                std::string_view inf = inner->as_app()->function()->name();
                Term* a = inner->as_app()->param(0);
                Term* b = inner->as_app()->param(1);
                bool is_int = a->sort()->is_int_sort() && b->sort()->is_int_sort();
                auto push_cmp = [&](Term* x, Term* y, bool strict) {
                    SMTAffineTerm diff = SMTAffineTerm::from_term(x);
                    diff.add(Rational::mone(), SMTAffineTerm::from_term(y));
                    if (is_int && strict) { diff.add(Rational::one()); strict = false; }
                    cstrs.push_back({std::move(diff), strict, is_int});
                };
                if (inf == smtlib::LEQ) push_cmp(b, a, true);
                else if (inf == smtlib::LT) push_cmp(b, a, false);
                else if (inf == smtlib::GEQ) push_cmp(a, b, true);
                else if (inf == smtlib::GT) push_cmp(a, b, false);
            }
        } else {
            add_lin_from_ineq(c);
        }
    }

    // Unit-disjunct simplification using single-variable integer bounds (e.g. y <= 99 with (or (<= 101 y) P) => P).
    {
        std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> u_lo, u_hi;
        auto upd_lo = [&](Term* v, const Rational& b) {
            if (!v->sort()->is_int_sort() || !b.is_integral()) return;
            auto it = u_lo.find(v);
            if (it == u_lo.end() || b > it->second) u_lo[v] = b;
        };
        auto upd_hi = [&](Term* v, const Rational& b) {
            if (!v->sort()->is_int_sort() || !b.is_integral()) return;
            auto it = u_hi.find(v);
            if (it == u_hi.end() || b < it->second) u_hi[v] = b;
        };
        for (const auto& cs : cstrs) {
            if (!cs.is_int || cs.aff.num_summands() != 1) continue;
            const auto& se = *cs.aff.summands().begin();
            Rational rhs = cs.aff.constant().negate().div(se.value);
            if (se.value.signum() > 0) {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.sub(Rational::one()) : rhs.floor()) : rhs.floor();
                upd_hi(se.key, b);
            } else {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.add(Rational::one()) : rhs.ceil()) : rhs.ceil();
                upd_lo(se.key, b);
            }
        }
        auto lit_contradicted = [&](Term* d) -> bool {
            bool neg = false;
            Term* atom = d;
            if (d->is_application() && d->as_app()->function()->name() == smtlib::NOT && d->as_app()->num_params() == 1) {
                neg = true; atom = d->as_app()->param(0);
            }
            if (!atom->is_application() || atom->as_app()->num_params() != 2) return false;
            std::string_view fn = atom->as_app()->function()->name();
            Term* a = atom->as_app()->param(0);
            Term* b = atom->as_app()->param(1);
            if (!a->sort()->is_int_sort() || !b->sort()->is_int_sort()) return false;
            SMTAffineTerm diff = SMTAffineTerm::from_term(a);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
            if (diff.num_summands() != 1) return false;
            const auto& se = *diff.summands().begin();
            Rational rhs = diff.constant().negate().div(se.value);
            auto check_le = [&](bool strict, bool flip_dir) {
                bool pos_dir = (se.value.signum() > 0) != flip_dir;
                if (pos_dir) {
                    // v <= rhs (or <)
                    auto it = u_lo.find(se.key);
                    if (it == u_lo.end()) return false;
                    return strict ? (it->second >= rhs) : (it->second > rhs);
                } else {
                    // v >= rhs (or >)
                    auto it = u_hi.find(se.key);
                    if (it == u_hi.end()) return false;
                    return strict ? (it->second <= rhs) : (it->second < rhs);
                }
            };
            if (!neg) {
                if (fn == smtlib::LEQ) return check_le(false, false);
                if (fn == smtlib::LT)  return check_le(true, false);
                if (fn == smtlib::GEQ) return check_le(false, true);
                if (fn == smtlib::GT)  return check_le(true, true);
                if (fn == smtlib::EQUALS) return check_le(false, false) || check_le(false, true);
            } else {
                if (fn == smtlib::LEQ) return check_le(true, true);
                if (fn == smtlib::LT)  return check_le(false, true);
                if (fn == smtlib::GEQ) return check_le(true, false);
                if (fn == smtlib::GT)  return check_le(false, false);
            }
            return false;
        };
        size_t orig_n = conjuncts.size();
        for (size_t ci = 0; ci < orig_n && conjuncts.size() < 96; ++ci) {
            Term* c = conjuncts[ci];
            if (!c->is_application() || c->as_app()->function()->name() != smtlib::OR) continue;
            if (c->as_app()->num_params() < 2 || c->as_app()->num_params() > 6) continue;
            Term* survivor = nullptr;
            int alive = 0;
            for (Term* d : c->as_app()->parameters()) {
                if (lit_contradicted(d)) continue;
                survivor = d;
                ++alive;
            }
            if (alive == 1 && survivor && seen_conj.insert(survivor).second) {
                conjuncts.push_back(survivor);
                add_sub(survivor);
                Term *l = nullptr, *r = nullptr;
                if (is_eq(survivor, l, r)) pos_eqs.emplace_back(l, r);
                else if (is_not_eq(survivor, l, r)) neg_eqs.emplace_back(l, r);
                else add_lin_from_ineq(survivor);
            }
        }
    }

    // Avoid exponential blowup on huge trace-check partitions (e.g. Ultimate AllErrorsAtOnce_12_TraceCheck).
    if (a_terms.size() > 400 || conjuncts.size() > 96 || cstrs.size() > 128) {
        if (summary.empty()) return th_.true_term();
        if (summary.size() == 1) return summary[0];
        return th_.mk_and(summary);
    }

    // Also extract implicit numeric equalities from paired inequalities (a <= b && b <= a => a = b, e.g. arrayoffset006)
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> implicit_int_real_eq;
    for (size_t i = 0; i < cstrs.size(); ++i) {
        if (cstrs[i].strict) continue;
        // Single A-local variable squeezed by matching lower & upper AB-pure bounds
        int n_loc = 0; Term* lv = nullptr; Rational lc = Rational::zero();
        for (const auto& se : cstrs[i].aff.summands()) {
            if (!is_pure_ab(se.key, cut_start, cut_end)) { ++n_loc; lv = se.key; lc = se.value; }
        }
        if (n_loc != 1 || lc.signum() <= 0) continue;
        SMTAffineTerm hi = cstrs[i].aff;
        hi.add(lc.negate(), lv);
        bool hi_ab = true;
        for (const auto& se : hi.summands()) if (!is_pure_ab(se.key, cut_start, cut_end)) { hi_ab = false; break; }
        if (!hi_ab) continue;
        hi.mul(lc.inverse());
        hi.negate(); // lv <= hi
        for (size_t j = 0; j < cstrs.size(); ++j) {
            if (i == j || cstrs[j].strict) continue;
            const Rational* lcp = cstrs[j].aff.summands().find_ptr(lv);
            if (!lcp || lcp->signum() >= 0) continue;
            int nl2 = 0;
            for (const auto& se : cstrs[j].aff.summands()) {
                if (!is_pure_ab(se.key, cut_start, cut_end)) ++nl2;
            }
            if (nl2 != 1) continue;
            SMTAffineTerm lo = cstrs[j].aff;
            lo.add(lcp->negate(), lv);
            bool lo_ab = true;
            for (const auto& se : lo.summands()) if (!is_pure_ab(se.key, cut_start, cut_end)) { lo_ab = false; break; }
            if (!lo_ab) continue;
            lo.mul(lcp->abs().inverse()); // lo <= lv
            if (lo == hi) {
                Sort* ls = lv->sort()->real_sort();
                if (ls->is_int_sort() && !lo.is_integral()) continue;
                Term* eq_t = lo.to_term(th_, ls);
                if (is_pure_ab(eq_t, cut_start, cut_end)) {
                    implicit_int_real_eq[lv] = eq_t;
                    pos_eqs.emplace_back(lv, eq_t);
                    add_sub(eq_t);
                }
            }
        }
    }

    // Rule 2: Congruence closure over A-side positive equalities + AB-witness projection
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> uf;
    std::function<Term*(Term*)> find = [&](Term* x) -> Term* {
        auto it = uf.find(x);
        if (it == uf.end() || it->second == x) return x;
        return uf[x] = find(it->second);
    };
    auto unite = [&](Term* a, Term* b) {
        Term* ra = find(a); Term* rb = find(b);
        if (ra != rb) uf[ra] = rb;
    };
    for (auto [l, r] : pos_eqs) unite(l, r);

    // Also include arithmetic offset equalities i = j + c when comparing store keys/indices
    std::vector<Term*> a_apps;
    for (Term* t : a_terms) {
        if (t->is_application() && t->as_app()->num_params() > 0) a_apps.push_back(t);
    }
    auto close_cc = [&]() {
        bool ch = true;
        int iters = 0;
        while (ch && iters < 6) {
            ch = false; ++iters;
            for (size_t i = 0; i < a_apps.size(); ++i) {
                for (size_t j = i + 1; j < a_apps.size(); ++j) {
                    auto* a1 = a_apps[i]->as_app();
                    auto* a2 = a_apps[j]->as_app();
                    if (a1->function() != a2->function() || a1->num_params() != a2->num_params()) continue;
                    Term* r1 = find(a1); Term* r2 = find(a2);
                    if (r1 == r2) continue;
                    bool ok = true;
                    for (size_t k = 0; k < a1->num_params(); ++k) {
                        if (find(a1->param(k)) != find(a2->param(k))) { ok = false; break; }
                    }
                    if (ok) { uf[r1] = r2; ch = true; }
                }
            }
        }
    };
    close_cc();
    if (find(th_.true_term()) == find(th_.false_term())) return th_.false_term();

    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> ab_wit;
    // Prefer constants first so numerals like `1` are never replaced by compound terms like `(select ...)`
    for (Term* t : a_terms) {
        if (!t->sort()->is_bool_sort() && t->is_constant() && is_pure_ab(t, cut_start, cut_end)) {
            Term* r = find(t);
            if (!ab_wit.count(r)) ab_wit[r] = t;
            else if (ab_wit[r] != t) emit(th_.mk_eq(ab_wit[r], t));
        }
    }
    for (Term* t : a_terms) {
        if (t->sort()->is_bool_sort() || t->is_variable()) continue;
        if (is_pure_ab(t, cut_start, cut_end)) {
            Term* r = find(t);
            if (!ab_wit.count(r)) ab_wit[r] = t;
            else if (ab_wit[r] != t) emit(th_.mk_eq(ab_wit[r], t));
        }
    }
    // Check affine equalities of form (A-term = AB-affine) so e.g. (+ i 1) gets witness (+ j 2)
    for (auto [l, r] : pos_eqs) {
        if (!l->sort()->is_numeric_sort() || !is_pure_ab(r, cut_start, cut_end)) continue;
        SMTAffineTerm dr = SMTAffineTerm::from_term(r);
        for (Term* t : a_terms) {
            if (!t->sort()->is_numeric_sort() || ab_wit.count(find(t))) continue;
            SMTAffineTerm dt = SMTAffineTerm::from_term(t);
            const Rational* cp = dt.summands().find_ptr(l);
            if (!cp || cp->is_zero()) continue;
            SMTAffineTerm sub = dt;
            sub.add(cp->negate(), l);
            sub.add(*cp, dr);
            if (t->sort()->is_int_sort() && !sub.is_integral()) continue;
            bool all_ab = true;
            for (const auto& se : sub.summands()) {
                if (!is_pure_ab(se.key, cut_start, cut_end)) { all_ab = false; break; }
            }
            if (!all_ab) continue;
            Term* wt = sub.to_term(th_, t->sort());
            if (is_pure_ab(wt, cut_start, cut_end)) {
                ab_wit[find(t)] = wt;
                add_sub(wt);
            }
        }
    }
    // Also synthesize select(b, (+ i 1)) = v directly for store(a, (+ i 1), v) = b when (+ i 1) has AB witness!
    for (Term* t : a_terms) {
        Term *base = nullptr, *idx = nullptr, *val = nullptr;
        if (!is_store(t, base, idx, val)) continue;
        auto iw = ab_wit.find(find(idx));
        auto vw = ab_wit.find(find(val));
        auto bw = ab_wit.find(find(t));
        if (iw != ab_wit.end() && vw != ab_wit.end() && bw != ab_wit.end()) {
            Sort* ars = bw->second->sort()->real_sort();
            Term* sel_t = th_.term(th_.get_select_fun(ars), bw->second, iw->second);
            emit(th_.mk_eq(sel_t, vw->second));
        }
    }
    // Fixed-point congruence projection of AB-witnesses
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_proj;
    bool pch = true;
    int piters = 0;
    while (pch && piters < 6) {
        pch = false; ++piters;
        for (Term* t : a_apps) {
            if (t->sort()->is_bool_sort()) continue;
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (fn->is_uninterpreted() && classify_symbol(fn, cut_start, cut_end) != Color::AB) continue;
            if (!fn->is_uninterpreted() &&
                (fn->name() == smtlib::MUL || fn->name() == smtlib::DIV || fn->name() == smtlib::MOD)) continue;
            bool ok = true;
            std::vector<Term*> nargs;
            nargs.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                auto wit = ab_wit.find(find(p));
                if (wit == ab_wit.end()) { ok = false; break; }
                nargs.push_back(wit->second);
            }
            if (!ok) continue;
            Term* proj = th_.term(fn, nargs);
            if (!fn->is_uninterpreted() && proj->sort()->is_numeric_sort() &&
                (fn->name() == smtlib::PLUS || fn->name() == smtlib::MINUS || fn->name() == smtlib::MUL)) {
                SMTAffineTerm aff = SMTAffineTerm::from_term(proj);
                if (!proj->sort()->is_int_sort() || aff.is_integral()) {
                    proj = aff.to_term(th_, proj->sort());
                } else {
                    continue;
                }
            }
            if (!seen_proj.insert(proj).second) continue;
            if (!is_pure_ab(proj, cut_start, cut_end)) continue;
            Term* r = find(t);
            auto cw = ab_wit.find(r);
            if (cw == ab_wit.end()) {
                ab_wit[r] = proj;
                pch = true;
            } else if (cw->second != proj) {
                emit(th_.mk_eq(cw->second, proj));
            }
        }
        // DataType constructor -> selector AB-witness propagation:
        // From `w = ctor(a_1..a_n)` with AB witness `ww`, emit `((_ is ctor) ww)` and give `a_i` witness `sel_i(ww)`.
        for (Term* t : a_apps) {
            auto* app = t->as_app();
            FunctionSymbol* cf = app->function();
            if (!cf->is_constructor()) continue;
            auto ww_it = ab_wit.find(find(t));
            if (ww_it == ab_wit.end()) continue;
            Term* ww = ww_it->second;
            Sort* ds = ww->sort()->real_sort();
            if (!ds->is_datatype_sort()) continue;
            std::string_view idx[1] = {cf->name()};
            Sort* p1[1] = {ds};
            FunctionSymbol* tf = th_.get_function_with_result(smtlib::IS, idx, th_.bool_sort(), p1);
            Term* tester_t = th_.term(tf, ww);
            if (is_pure_ab(tester_t, cut_start, cut_end)) emit(tester_t);
            for (const auto& ci : ds->symbol()->dt_constructors()) {
                if (ci.ctor_sym != cf) continue;
                for (size_t i = 0; i < app->num_params() && i < ci.sel_syms.size(); ++i) {
                    Term* sel_w = th_.term(ci.sel_syms[i], ww);
                    if (!is_pure_ab(sel_w, cut_start, cut_end)) continue;
                    Term* ar = find(app->param(i));
                    auto aw = ab_wit.find(ar);
                    if (aw == ab_wit.end()) {
                        ab_wit[ar] = sel_w;
                        pch = true;
                    } else if (aw->second != sel_w) {
                        emit(th_.mk_eq(aw->second, sel_w));
                    }
                }
                break;
            }
        }
        // Affine witness propagation driven by ab_wit (handles e.g. mk(a+5) = s => a+5 has witness val(s)
        // => a+3 gets witness (- (val s) 2), fixing dt_injective_offset001 / dt_project_offset001!).
        for (Term* src : a_terms) {
            if (!src->sort()->is_numeric_sort()) continue;
            auto sw_it = ab_wit.find(find(src));
            if (sw_it == ab_wit.end()) continue;
            SMTAffineTerm dsrc = SMTAffineTerm::from_term(src);
            if (dsrc.num_summands() != 1) continue;
            const auto& sse = *dsrc.summands().begin();
            Term* base_v = sse.key;
            if (is_pure_ab(base_v, cut_start, cut_end)) continue;
            SMTAffineTerm dbase = SMTAffineTerm::from_term(sw_it->second);
            dbase.add(dsrc.constant().negate());
            dbase.mul(sse.value.inverse());
            if (base_v->sort()->is_int_sort() && !dbase.is_integral()) continue;
            bool base_ab = true;
            for (const auto& be : dbase.summands()) {
                if (!is_pure_ab(be.key, cut_start, cut_end)) { base_ab = false; break; }
            }
            if (!base_ab) continue;
            for (Term* dst : a_terms) {
                if (!dst->sort()->is_numeric_sort()) continue;
                SMTAffineTerm ddst = SMTAffineTerm::from_term(dst);
                const Rational* cp = ddst.summands().find_ptr(base_v);
                if (!cp || cp->is_zero()) continue;
                SMTAffineTerm sub = ddst;
                sub.add(cp->negate(), base_v);
                sub.add(*cp, dbase);
                if (dst->sort()->is_int_sort() && !sub.is_integral()) continue;
                bool all_ab = true;
                for (const auto& se : sub.summands()) {
                    if (!is_pure_ab(se.key, cut_start, cut_end)) { all_ab = false; break; }
                }
                if (!all_ab) continue;
                Term* wt = sub.to_term(th_, dst->sort());
                if (!is_pure_ab(wt, cut_start, cut_end)) continue;
                Term* dr = find(dst);
                auto dw = ab_wit.find(dr);
                if (dw == ab_wit.end()) {
                    ab_wit[dr] = wt;
                    pch = true;
                } else if (dw->second != wt && seen_proj.insert(th_.mk_eq(dw->second, wt)).second) {
                    emit(th_.mk_eq(dw->second, wt));
                }
            }
        }
    }

    // Rule 2b: Project Bool-sorted literals (DT testers ((_ is c) x) and AB-shared UF predicates (p t1..tk))
    // through ab_wit so e.g. (= w u) /\ ((_ is cons2) u) => ((_ is cons2) w) and (= u (cons a w)) /\ (p w) => (p (cdr u)).
    for (Term* c : conjuncts) {
        bool neg = false;
        Term* atom = c;
        if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
            neg = true;
            atom = strip_annotations(c->as_app()->param(0));
        }
        if (!atom->is_application() || !atom->sort()->is_bool_sort()) continue;
        auto* app = atom->as_app();
        FunctionSymbol* fn = app->function();
        if (!fn->is_tester() && !fn->is_uninterpreted()) continue;
        if (fn->is_uninterpreted() && classify_symbol(fn, cut_start, cut_end) != Color::AB) continue;
        std::vector<Term*> nargs;
        nargs.reserve(app->num_params());
        bool ok = true;
        for (Term* p : app->parameters()) {
            auto wit = ab_wit.find(find(p));
            if (wit == ab_wit.end()) { ok = false; break; }
            nargs.push_back(wit->second);
        }
        if (!ok) continue;
        Term* proj = th_.term(fn, nargs);
        emit(neg ? th_.mk_not(proj) : proj);
    }
    // Also project Bool-sorted UF / tester facts implied by equivalence with true/false in CC.
    {
        Term* tr = find(th_.true_term());
        Term* fa = find(th_.false_term());
        for (Term* t : a_apps) {
            if (!t->sort()->is_bool_sort()) continue;
            Term* rt = find(t);
            if (rt != tr && rt != fa) continue;
            bool neg = (rt == fa);
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            if (!fn->is_tester() && !fn->is_uninterpreted()) continue;
            if (fn->is_uninterpreted() && classify_symbol(fn, cut_start, cut_end) != Color::AB) continue;
            std::vector<Term*> nargs;
            nargs.reserve(app->num_params());
            bool ok = true;
            for (Term* p : app->parameters()) {
                auto wit = ab_wit.find(find(p));
                if (wit == ab_wit.end()) { ok = false; break; }
                nargs.push_back(wit->second);
            }
            if (!ok) continue;
            Term* proj = th_.term(fn, nargs);
            emit(neg ? th_.mk_not(proj) : proj);
        }
    }

    // Rule 2c: Contrapositive congruence on disequalities (and opposing Bool predicates/testers):
    // If f(x_1..x_k) != f(y_1..y_k) (modulo CC eq classes) and all args match except index m,
    // then x_m != y_m; emit (not (= ab_wit[x_m] ab_wit[y_m])).
    {
        std::unordered_map<Term*, std::vector<Term*>, TermPtrHash, TermPtrEq> class_apps;
        for (Term* t : a_apps) {
            class_apps[find(t)].push_back(t);
        }
        auto emit_contra = [&](Term* rl, Term* rr) -> bool {
            auto il = class_apps.find(rl);
            auto ir = class_apps.find(rr);
            if (il == class_apps.end() || ir == class_apps.end()) return true;
            for (Term* tl : il->second) {
                auto* al = tl->as_app();
                for (Term* tr : ir->second) {
                    auto* ar = tr->as_app();
                    if (al->function() != ar->function() || al->num_params() != ar->num_params()) continue;
                    int diff_idx = -1;
                    bool multi = false;
                    for (size_t k = 0; k < al->num_params(); ++k) {
                        if (find(al->param(k)) != find(ar->param(k))) {
                            if (diff_idx >= 0) { multi = true; break; }
                            diff_idx = static_cast<int>(k);
                        }
                    }
                    if (multi || diff_idx < 0) continue;
                    auto wx = ab_wit.find(find(al->param(diff_idx)));
                    auto wy = ab_wit.find(find(ar->param(diff_idx)));
                    if (wx != ab_wit.end() && wy != ab_wit.end()) {
                        if (wx->second == wy->second) return false;
                        emit(th_.mk_not(th_.mk_eq(wx->second, wy->second)));
                    }
                }
            }
            return true;
        };
        for (auto [dl, dr] : neg_eqs) {
            if (!emit_contra(find(dl), find(dr))) return th_.false_term();
        }
        if (!emit_contra(find(th_.true_term()), find(th_.false_term()))) return th_.false_term();
        // Also match opposing Bool-sorted predicate/tester conjuncts: (p x) and (not (p y)) => x != y.
        std::vector<Term*> pos_preds, neg_preds;
        for (Term* c : conjuncts) {
            bool neg = false;
            Term* atom = c;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                neg = true;
                atom = strip_annotations(c->as_app()->param(0));
            }
            if (!atom->is_application() || !atom->sort()->is_bool_sort()) continue;
            FunctionSymbol* fn = atom->as_app()->function();
            if (!fn->is_tester() && !fn->is_uninterpreted()) continue;
            if (neg) neg_preds.push_back(atom);
            else pos_preds.push_back(atom);
        }
        for (Term* tl : pos_preds) {
            auto* al = tl->as_app();
            for (Term* tr : neg_preds) {
                auto* ar = tr->as_app();
                if (al->function() != ar->function() || al->num_params() != ar->num_params()) continue;
                int diff_idx = -1;
                bool multi = false;
                for (size_t k = 0; k < al->num_params(); ++k) {
                    if (find(al->param(k)) != find(ar->param(k))) {
                        if (diff_idx >= 0) { multi = true; break; }
                        diff_idx = static_cast<int>(k);
                    }
                }
                if (multi || diff_idx < 0) continue;
                auto wx = ab_wit.find(find(al->param(diff_idx)));
                auto wy = ab_wit.find(find(ar->param(diff_idx)));
                if (wx != ab_wit.end() && wy != ab_wit.end()) {
                    if (wx->second == wy->second) return th_.false_term();
                    emit(th_.mk_not(th_.mk_eq(wx->second, wy->second)));
                }
            }
        }
    }

    auto are_diseq = [&](Term* u, Term* v) -> bool {
        Term* ru = find(u); Term* rv = find(v);
        if (ru == rv) return false;
        for (auto [dl, dr] : neg_eqs) {
            Term* rdl = find(dl); Term* rdr = find(dr);
            if ((rdl == ru && rdr == rv) || (rdl == rv && rdr == ru)) return true;
        }
        // Also numeric inequality checks: u < v or v < u
        if (u->sort()->is_numeric_sort() && v->sort()->is_numeric_sort()) {
            SMTAffineTerm d1 = SMTAffineTerm::from_term(u);
            d1.add(Rational::mone(), SMTAffineTerm::from_term(v));
            SMTAffineTerm d2 = d1; d2.negate();
            for (const auto& cs : cstrs) {
                if (cs.strict && (cs.aff == d1 || cs.aff == d2)) return true;
                if (!cs.strict && cs.is_int) {
                    SMTAffineTerm e1 = d1; e1.add(Rational::one());
                    SMTAffineTerm e2 = d2; e2.add(Rational::one());
                    if (cs.aff == e1 || cs.aff == e2) return true;
                }
            }
        }
        return false;
    };

    // Emit projected disequalities
    for (auto [dl, dr] : neg_eqs) {
        if (find(dl) == find(dr)) return th_.false_term();
        auto wl = ab_wit.find(find(dl));
        auto wr = ab_wit.find(find(dr));
        if (wl != ab_wit.end() && wr != ab_wit.end()) {
            if (wl->second == wr->second) return th_.false_term();
            emit(th_.mk_not(th_.mk_eq(wl->second, wr->second)));
        }
    }

    // Rule 3: Array weak-equivalence store chains, const-array chains, and read-over-store transfer!
    struct StoreEdge { Term* to_rep; Term* key; Term* val; };
    std::unordered_map<Term*, std::vector<StoreEdge>, TermPtrHash, TermPtrEq> store_graph;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> array_reps;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> const_val_of_rep;
    for (Term* t : a_terms) {
        if (!t->sort()->is_array_sort()) continue;
        Term* tr = find(t);
        array_reps.insert(tr);
        Term *base = nullptr, *idx = nullptr, *val = nullptr, *cv = nullptr;
        if (is_store(t, base, idx, val)) {
            Term* br = find(base);
            array_reps.insert(br);
            store_graph[tr].push_back({br, idx, val});
            store_graph[br].push_back({tr, idx, val});
        } else if (is_const_arr(t, cv)) {
            const_val_of_rep[tr] = cv;
        }
    }

    // 3a. Weak-equivalence store chains between distinct AB-witnessed array classes (arraytest001..013, constarr*)
    std::vector<Term*> ab_arr_reps;
    for (Term* r : array_reps) {
        if (ab_wit.count(r) || const_val_of_rep.count(r)) ab_arr_reps.push_back(r);
    }
    for (size_t i = 0; i < ab_arr_reps.size(); ++i) {
        Term* r1 = ab_arr_reps[i];
        auto w1it = ab_wit.find(r1);
        if (w1it == ab_wit.end()) continue;
        Term* w1 = w1it->second;
        Sort* ars = w1->sort()->real_sort();
        // BFS from r1 to every other r2 in ab_arr_reps along edges with AB-witnessed keys
        struct BfsState { Term* rep; std::vector<Term*> keys; };
        std::vector<BfsState> q{{r1, {}}};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{r1};
        for (size_t qi = 0; qi < q.size() && qi < 32; ++qi) {
            auto cur = q[qi];
            if (cur.rep != r1 && cur.keys.size() <= 8) {
                Term* w2 = nullptr;
                auto w2it = ab_wit.find(cur.rep);
                if (w2it != ab_wit.end()) {
                    w2 = w2it->second;
                } else if (auto cit = const_val_of_rep.find(cur.rep); cit != const_val_of_rep.end()) {
                    auto cvw = ab_wit.find(find(cit->second));
                    if (cvw != ab_wit.end()) {
                        w2 = th_.term(th_.get_const_array_fun(ars), cvw->second);
                    }
                }
                if (w2 && w2 != w1) {
                    // Emit w1 = store(... store(w2, k_1, select(w1, k_1)) ..., k_m, select(w1, k_m))
                    FunctionSymbol* store_f = th_.get_store_fun(ars);
                    FunctionSymbol* sel_f = th_.get_select_fun(ars);
                    Term* rhs = w2;
                    for (Term* k : cur.keys) {
                        rhs = th_.term(store_f, rhs, k, th_.term(sel_f, w1, k));
                    }
                    emit(th_.mk_eq(w1, rhs));
                }
            }
            if (cur.keys.size() >= 6) continue;
            auto git = store_graph.find(cur.rep);
            if (git == store_graph.end()) continue;
            for (const auto& edge : git->second) {
                if (vis.count(edge.to_rep)) continue;
                auto kw = ab_wit.find(find(edge.key));
                if (kw == ab_wit.end()) continue;
                vis.insert(edge.to_rep);
                auto nkeys = cur.keys;
                bool dup = false;
                for (Term* ek : nkeys) if (ek == kw->second) { dup = true; break; }
                if (!dup) nkeys.push_back(kw->second);
                q.push_back({edge.to_rep, std::move(nkeys)});
            }
        }
    }

    // 3b. Read-over-store transfer for select(a, idx) terms (arraytest004..013, constarr002..014, arrayclosetest003, arraytreetest*)
    // Also Rule 3c: for any AB-shared array pair (s1, s2) connected in A by store edges whose keys are all != wj
    // (for an AB-shared index wj), emit (= (select s1 wj) (select s2 wj)) (solves arraytest003/004/006/009..013!).
    std::vector<Term*> ab_indices;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_idx;
    for (Term* t : a_terms) {
        if (!t->sort()->is_bool_sort() && !t->sort()->is_array_sort() && is_pure_ab(t, cut_start, cut_end)) {
            if (seen_idx.insert(t).second) ab_indices.push_back(t);
        }
    }
    for (size_t i = 0; i < ab_arr_reps.size(); ++i) {
        Term* r1 = ab_arr_reps[i];
        auto w1it = ab_wit.find(r1);
        if (w1it == ab_wit.end()) continue;
        Term* w1 = w1it->second;
        Sort* ars = w1->sort()->real_sort();
        Sort* idx_s = ars->args()[0]->real_sort();
        FunctionSymbol* sel_f = th_.get_select_fun(ars);
        for (Term* wj : ab_indices) {
            if (!wj->sort()->real_sort()->equals_sort(idx_s)) continue;
            std::vector<Term*> q{r1};
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{r1};
            for (size_t qi = 0; qi < q.size() && qi < 16; ++qi) {
                Term* cur = q[qi];
                if (cur != r1) {
                    if (auto w2it = ab_wit.find(cur); w2it != ab_wit.end() && w2it->second != w1) {
                        emit(th_.mk_eq(th_.term(sel_f, w1, wj), th_.term(sel_f, w2it->second, wj)));
                    }
                }
                auto git = store_graph.find(cur);
                if (git == store_graph.end()) continue;
                for (const auto& edge : git->second) {
                    if (vis.count(edge.to_rep)) continue;
                    if (!are_diseq(edge.key, wj)) continue;
                    vis.insert(edge.to_rep);
                    q.push_back(edge.to_rep);
                }
            }
        }
    }
    // Only synthesize `(as const ...)` terms in Rules 3d/3e when some partition actually mentions `const`.
    bool any_const_in_problem = !const_val_of_rep.empty();
    if (!any_const_in_problem) {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis_c;
        std::vector<Term*> st_c;
        for (Term* pf : part_formulas_) if (pf) st_c.push_back(pf);
        while (!st_c.empty() && !any_const_in_problem) {
            Term* cur = st_c.back(); st_c.pop_back();
            if (!cur || !vis_c.insert(cur).second) continue;
            Term* cv_tmp = nullptr;
            if (is_const_arr(cur, cv_tmp)) { any_const_in_problem = true; break; }
            if (cur->is_application()) for (Term* p : cur->as_app()->parameters()) st_c.push_back(p);
            else if (cur->is_let()) {
                st_c.push_back(cur->as_let()->subterm());
                for (Term* v : cur->as_let()->values()) st_c.push_back(v);
            }
        }
    }
    // 3g. Weak-equivalence guarded read between AB-witnessed arrays (arraytest009..013, arrayclosetest003, arraytreetest001/002):
    // If AB arrays w1, w2 connect in store_graph via edges with keys K, drop keys proven != wj in A;
    // remaining keys become (= wj wk), (<= lo_ab wj) / (<= wj hi_ab) from A-side Int bounds, or (not (= wj wk_other)).
    auto key_guard_for_index = [&](Term* key, Term* idx_orig, Term* wi, std::vector<Term*>& ng) -> bool {
        if (are_diseq(key, idx_orig) || are_diseq(key, wi)) return true;
        // Int bound guard from A-side linear constraints: if A entails key >= lo_ab (resp. key <= hi_ab),
        // then (<= lo_ab wi) (resp. (<= wi hi_ab)) guards key != wi!
        if (wi->sort()->is_int_sort() && key->sort()->is_int_sort()) {
            Term* kr = find(key);
            Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
            FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
            for (const auto& cs : cstrs) {
                if (cs.strict || !cs.is_int || cs.aff.num_summands() != 1) continue;
                Term* v = nullptr; Rational vc = Rational::zero();
                for (const auto& se : cs.aff.summands()) { v = se.key; vc = se.value; }
                if (!v || find(v) != kr) continue;
                if (vc.is_mone()) {
                    // -key + c <= 0  <=>  key >= c  => guard (<= c wi)
                    Term* g = th_.term(leq_f, th_.constant(cs.aff.constant(), th_.int_sort()), wi);
                    if (std::find(ng.begin(), ng.end(), g) == ng.end()) ng.push_back(g);
                    return ng.size() <= 4;
                }
                if (vc.is_one()) {
                    // key + c <= 0  <=>  key <= -c  => guard (<= wi -c)
                    Term* g = th_.term(leq_f, wi, th_.constant(cs.aff.constant().negate(), th_.int_sort()));
                    if (std::find(ng.begin(), ng.end(), g) == ng.end()) ng.push_back(g);
                    return ng.size() <= 4;
                }
            }
        }
        if (auto kw = ab_wit.find(find(key)); kw != ab_wit.end()) {
            Term* g = th_.mk_eq(wi, kw->second);
            if (std::find(ng.begin(), ng.end(), g) == ng.end()) ng.push_back(g);
            return ng.size() <= 4;
        }
        for (Term* wk : ab_indices) {
            if (wk != wi && wk->sort()->real_sort()->equals_sort(wi->sort()->real_sort()) && are_diseq(key, wk)) {
                Term* g = th_.mk_not(th_.mk_eq(wi, wk));
                if (std::find(ng.begin(), ng.end(), g) == ng.end()) ng.push_back(g);
                return ng.size() <= 4;
            }
        }
        return false;
    };
    if (ab_arr_reps.size() <= 24 && ab_indices.size() <= 24) {
        for (size_t i = 0; i < ab_arr_reps.size(); ++i) {
            Term* r1 = ab_arr_reps[i];
            auto w1it = ab_wit.find(r1);
            if (w1it == ab_wit.end()) continue;
            Term* w1 = w1it->second;
            Sort* ars = w1->sort()->real_sort();
            Sort* idx_s = ars->args()[0]->real_sort();
            FunctionSymbol* sel_f = th_.get_select_fun(ars);
            for (Term* wj : ab_indices) {
                if (!wj->sort()->real_sort()->equals_sort(idx_s)) continue;
                struct GState { Term* rep; std::vector<Term*> guards; };
                std::vector<GState> q{{r1, {}}};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{r1};
                for (size_t qi = 0; qi < q.size() && qi < 24; ++qi) {
                    auto cur = q[qi];
                    if (cur.rep != r1 && !cur.guards.empty()) {
                        if (auto w2it = ab_wit.find(cur.rep); w2it != ab_wit.end() && w2it->second != w1) {
                            std::vector<Term*> dis;
                            dis.reserve(cur.guards.size() + 1);
                            for (Term* g : cur.guards) dis.push_back(g);
                            dis.push_back(th_.mk_eq(th_.term(sel_f, w1, wj), th_.term(sel_f, w2it->second, wj)));
                            emit(th_.mk_or(dis));
                        }
                    }
                    if (cur.guards.size() >= 4) continue;
                    auto git = store_graph.find(cur.rep);
                    if (git == store_graph.end()) continue;
                    for (const auto& edge : git->second) {
                        if (vis.count(edge.to_rep)) continue;
                        auto ng = cur.guards;
                        if (!key_guard_for_index(edge.key, wj, wj, ng)) continue;
                        vis.insert(edge.to_rep);
                        q.push_back({edge.to_rep, std::move(ng)});
                    }
                }
            }
        }
    }
    // 3g+: Guarded transfer of A-side predicates/comparisons over (select a idx) to AB-witnessed arrays s
    // (solves arraytest010..013, arrayclosetest003 P1, arraytreetest001/002!).
    if (ab_arr_reps.size() <= 24 && ab_indices.size() <= 24) {
        auto emit_guarded_select_facts = [&](Term* orig_lit, Term* sel_t, auto rebuild_fn) {
            Term *arr = nullptr, *idx = nullptr;
            if (!is_select(sel_t, arr, idx)) return;
            auto wi_it = ab_wit.find(find(idx));
            if (wi_it == ab_wit.end()) return;
            Term* wi = wi_it->second;
            Term* arr_r = find(arr);
            Sort* ars = arr->sort()->real_sort();
            FunctionSymbol* sel_f = th_.get_select_fun(ars);
            struct GState { Term* rep; std::vector<Term*> guards; };
            std::vector<GState> q{{arr_r, {}}};
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{arr_r};
            for (size_t qi = 0; qi < q.size() && qi < 24; ++qi) {
                auto cur = q[qi];
                if (auto w2it = ab_wit.find(cur.rep); w2it != ab_wit.end()) {
                    Term* nsel = th_.term(sel_f, w2it->second, wi);
                    Term* rewritten = rebuild_fn(nsel);
                    if (rewritten && rewritten != orig_lit && is_pure_ab(rewritten, cut_start, cut_end)) {
                        if (cur.guards.empty()) emit(rewritten);
                        else {
                            auto dis = cur.guards;
                            dis.push_back(rewritten);
                            emit(th_.mk_or(dis));
                        }
                    }
                }
                if (cur.guards.size() >= 4) continue;
                auto git = store_graph.find(cur.rep);
                if (git == store_graph.end()) continue;
                for (const auto& edge : git->second) {
                    if (vis.count(edge.to_rep)) continue;
                    auto ng = cur.guards;
                    if (!key_guard_for_index(edge.key, idx, wi, ng)) continue;
                    vis.insert(edge.to_rep);
                    q.push_back({edge.to_rep, std::move(ng)});
                }
            }
        };
        for (Term* c : conjuncts) {
            bool neg = false;
            Term* atom = c;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                neg = true; atom = c->as_app()->param(0);
            }
            if (!atom->is_application()) continue;
            auto* aa = atom->as_app();
            FunctionSymbol* fn = aa->function();
            if (fn->is_uninterpreted() && aa->num_params() == 1 && classify_symbol(fn, cut_start, cut_end) == Color::AB) {
                emit_guarded_select_facts(c, aa->param(0), [&](Term* ns) -> Term* {
                    Term* np = th_.term(fn, ns);
                    return neg ? th_.mk_not(np) : np;
                });
            } else if (!neg && aa->num_params() == 2 &&
                       (fn->name() == smtlib::LT || fn->name() == smtlib::LEQ ||
                        fn->name() == smtlib::GT || fn->name() == smtlib::GEQ ||
                        fn->name() == smtlib::EQUALS)) {
                Term* p0 = aa->param(0); Term* p1 = aa->param(1);
                if (is_pure_ab(p1, cut_start, cut_end)) {
                    emit_guarded_select_facts(c, p0, [&](Term* ns) -> Term* { return th_.term(fn, ns, p1); });
                }
                if (is_pure_ab(p0, cut_start, cut_end)) {
                    emit_guarded_select_facts(c, p1, [&](Term* ns) -> Term* { return th_.term(fn, p0, ns); });
                }
            } else if (neg && fn->name() == smtlib::EQUALS && aa->num_params() == 2) {
                Term* p0 = aa->param(0); Term* p1 = aa->param(1);
                if (is_pure_ab(p1, cut_start, cut_end)) {
                    emit_guarded_select_facts(c, p0, [&](Term* ns) -> Term* { return th_.mk_not(th_.mk_eq(ns, p1)); });
                }
                if (is_pure_ab(p0, cut_start, cut_end)) {
                    emit_guarded_select_facts(c, p1, [&](Term* ns) -> Term* { return th_.mk_not(th_.mk_eq(p0, ns)); });
                }
            }
        }
    }

    // Also Rule 3d: for any A-side disequality (select(a, idx) != v_ab) where a connects via store edges with keys != idx
    // to an AB-witnessed array s, and K is the set of AB-witnessed indices proven != idx in A,
    // emit (not (= s (store ... (store (const v_ab) k1 (select s k1)) ... km (select s km)))) (solves constarr003..014!).
    if (any_const_in_problem) for (Term* t : a_terms) {
        Term *arr = nullptr, *idx = nullptr;
        if (!is_select(t, arr, idx)) continue;
        Term* tr = find(t);
        Term* v_ab = nullptr;
        for (auto [dl, dr] : neg_eqs) {
            if (find(dl) == tr) {
                if (auto w = ab_wit.find(find(dr)); w != ab_wit.end()) { v_ab = w->second; break; }
            } else if (find(dr) == tr) {
                if (auto w = ab_wit.find(find(dl)); w != ab_wit.end()) { v_ab = w->second; break; }
            }
        }
        if (!v_ab) continue;
        Term* arr_r = find(arr);
        Sort* ars = arr->sort()->real_sort();
        Sort* idx_s = ars->args()[0]->real_sort();
        std::vector<Term*> q{arr_r};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{arr_r};
        for (size_t qi = 0; qi < q.size() && qi < 16; ++qi) {
            Term* cur = q[qi];
            if (auto warr = ab_wit.find(cur); warr != ab_wit.end()) {
                Term* s = warr->second;
                std::vector<Term*> exc_keys;
                for (Term* wk : ab_indices) {
                    if (wk->sort()->real_sort()->equals_sort(idx_s) && are_diseq(wk, idx)) {
                        exc_keys.push_back(wk);
                        if (exc_keys.size() >= 6) break;
                    }
                }
                FunctionSymbol* store_f = th_.get_store_fun(ars);
                FunctionSymbol* sel_f = th_.get_select_fun(ars);
                Term* rhs = th_.term(th_.get_const_array_fun(ars), v_ab);
                for (Term* ek : exc_keys) {
                    rhs = th_.term(store_f, rhs, ek, th_.term(sel_f, s, ek));
                }
                emit(th_.mk_not(th_.mk_eq(s, rhs)));
            }
            auto git = store_graph.find(cur);
            if (git == store_graph.end()) continue;
            for (const auto& edge : git->second) {
                if (vis.count(edge.to_rep)) continue;
                if (!are_diseq(edge.key, idx)) continue;
                vis.insert(edge.to_rep);
                q.push_back(edge.to_rep);
            }
        }
    }

    // Also Rule 3e (arrayoffset010/011): if a = store(s, i, w) with a != s, s AB-witnessed, and w (or select(a, i)) has AB-witness wv,
    // emit (not (= s (const wv))).
    // Also Rule 3f (trivdiseq002/003): if s1 = store(s2, idx, val) with s1, s2 AB-witnessed and idx = s_ab + k*x_local (|k| >= 2),
    // emit (or (= s1 s2) (= (- (@diff s1 s2) s_ab) (* k (div (- (@diff s1 s2) s_ab) k)))).
    for (Term* t : a_terms) {
        Term *base = nullptr, *idx = nullptr, *val = nullptr;
        if (!is_store(t, base, idx, val)) continue;
        // 3e
        if (any_const_in_problem && are_diseq(t, base)) {
            if (auto bw = ab_wit.find(find(base)); bw != ab_wit.end()) {
                Term* wv = nullptr;
                if (auto vw = ab_wit.find(find(val)); vw != ab_wit.end()) {
                    wv = vw->second;
                } else {
                    for (Term* st : a_terms) {
                        Term *sa = nullptr, *si = nullptr;
                        if (is_select(st, sa, si) && find(sa) == find(t) && find(si) == find(idx)) {
                            if (auto svw = ab_wit.find(find(st)); svw != ab_wit.end()) { wv = svw->second; break; }
                        }
                    }
                }
                if (wv) {
                    Sort* ars = bw->second->sort()->real_sort();
                    Term* cst = th_.term(th_.get_const_array_fun(ars), wv);
                    emit(th_.mk_not(th_.mk_eq(bw->second, cst)));
                }
            }
        }
        // 3f
        auto w1 = ab_wit.find(find(t));
        auto w2 = ab_wit.find(find(base));
        if (w1 != ab_wit.end() && w2 != ab_wit.end() && w1->second != w2->second &&
            idx->sort()->is_int_sort()) {
            SMTAffineTerm iaff = SMTAffineTerm::from_term(idx);
            if (iaff.is_integral()) {
                int n_loc = 0; Term* lv = nullptr; Rational lc = Rational::zero();
                for (const auto& se : iaff.summands()) {
                    if (!is_pure_ab(se.key, cut_start, cut_end)) { ++n_loc; lv = se.key; lc = se.value; }
                }
                if (n_loc == 1 && lv->sort()->is_int_sort()) {
                    Rational abs_c = lc.abs();
                    if (abs_c.compare_to(Rational::one()) > 0 && abs_c.is_integral() && abs_c.is_small()) {
                        SMTAffineTerm s_ab = iaff;
                        s_ab.add(lc.negate(), lv);
                        bool sab_ok = true;
                        for (const auto& se : s_ab.summands()) {
                            if (!is_pure_ab(se.key, cut_start, cut_end)) { sab_ok = false; break; }
                        }
                        if (sab_ok) {
                            Sort* ars = w1->second->sort()->real_sort();
                            Sort* int_s = th_.int_sort();
                            Sort* i2[2] = {int_s, int_s};
                            Term* diff_t = th_.term(th_.get_diff_fun(ars), w1->second, w2->second);
                            SMTAffineTerm dminus;
                            dminus.add(Rational::one(), diff_t);
                            dminus.add(Rational::mone(), s_ab);
                            Term* dm_t = dminus.to_term(th_, int_s);
                            Term* k_t = th_.constant(abs_c, int_s);
                            Term* q_t = th_.term(th_.get_function(smtlib::DIV, i2), dm_t, k_t);
                            Term* eq_div = th_.mk_eq(dm_t, th_.term(th_.get_function(smtlib::MUL, i2), k_t, q_t));
                            Term* single_diff = th_.mk_eq(
                                th_.term(th_.get_store_fun(ars), w1->second, diff_t, th_.term(th_.get_select_fun(ars), w2->second, diff_t)),
                                w2->second);
                            emit(th_.mk_and(th_.mk_or(th_.mk_eq(w1->second, w2->second), eq_div), single_diff));
                        }
                    }
                }
            }
        }
    }

    auto rewrite_term_with_map = [&](Term* root, Term* from, Term* to) -> Term* {
        std::function<Term*(Term*)> rw = [&](Term* x) -> Term* {
            if (x == from) return to;
            if (!x->is_application()) return x;
            auto* app = x->as_app();
            std::vector<Term*> nps;
            bool ch = false;
            nps.reserve(app->num_params());
            for (Term* p : app->parameters()) {
                Term* np = rw(p);
                if (np != p) ch = true;
                nps.push_back(np);
            }
            return ch ? th_.term(app->function(), nps) : x;
        };
        return rw(root);
    };
    for (Term* t : a_terms) {
        Term *arr = nullptr, *idx = nullptr;
        if (!is_select(t, arr, idx)) continue;
        auto iw = ab_wit.find(find(idx));
        if (iw == ab_wit.end()) continue;
        Term* wj = iw->second;
        Term* arr_r = find(arr);
        Sort* ars = arr->sort()->real_sort();
        FunctionSymbol* sel_f = th_.get_select_fun(ars);
        // BFS along store edges from arr_r collecting optional guards (wj != wk)
        struct SelState { Term* rep; std::vector<Term*> guards; };
        std::vector<SelState> q{{arr_r, {}}};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{arr_r};
        for (size_t qi = 0; qi < q.size() && qi < 24; ++qi) {
            auto cur = q[qi];
            Term* proj_sel = nullptr;
            if (auto warr = ab_wit.find(cur.rep); warr != ab_wit.end()) {
                proj_sel = th_.term(sel_f, warr->second, wj);
            } else if (auto cit = const_val_of_rep.find(cur.rep); cit != const_val_of_rep.end()) {
                if (auto cvw = ab_wit.find(find(cit->second)); cvw != ab_wit.end()) {
                    proj_sel = cvw->second;
                }
            }
            if (proj_sel && is_pure_ab(proj_sel, cut_start, cut_end)) {
                auto wrap_guards = [&](Term* fact) {
                    if (!is_pure_ab(fact, cut_start, cut_end)) return;
                    if (cur.guards.empty()) emit(fact);
                    else {
                        std::vector<Term*> dis = cur.guards;
                        dis.push_back(fact);
                        emit(th_.mk_or(dis));
                    }
                };
                // If unguarded and t has no AB witness yet, record proj_sel as t's witness!
                if (cur.guards.empty() && !ab_wit.count(find(t))) {
                    ab_wit[find(t)] = proj_sel;
                }
                // If t's class already has an AB witness wt != proj_sel, emit eq
                if (auto wt = ab_wit.find(find(t)); wt != ab_wit.end() && wt->second != proj_sel) {
                    wrap_guards(th_.mk_eq(proj_sel, wt->second));
                }
                // Transfer disequalities involving t
                for (auto [dl, dr] : neg_eqs) {
                    if (find(dl) == find(t)) {
                        if (auto wr = ab_wit.find(find(dr)); wr != ab_wit.end()) {
                            wrap_guards(th_.mk_not(th_.mk_eq(proj_sel, wr->second)));
                        }
                    } else if (find(dr) == find(t)) {
                        if (auto wl = ab_wit.find(find(dl)); wl != ab_wit.end()) {
                            wrap_guards(th_.mk_not(th_.mk_eq(wl->second, proj_sel)));
                        }
                    }
                }
                // Transfer arithmetic inequalities and predicates involving t directly
                for (Term* c : conjuncts) {
                    if (!c->is_application()) continue;
                    Term* inner = c;
                    if (c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                        inner = c->as_app()->param(0);
                    }
                    if (!inner->is_application()) continue;
                    auto* ia = inner->as_app();
                    std::string_view fn = ia->function()->name();
                    if (fn == smtlib::LEQ || fn == smtlib::LT || fn == smtlib::GEQ || fn == smtlib::GT ||
                        ia->function()->is_uninterpreted()) {
                        Term* rw = rewrite_term_with_map(c, t, proj_sel);
                        if (rw != c && is_pure_ab(rw, cut_start, cut_end)) {
                            wrap_guards(rw);
                        }
                    }
                }
            }
            if (cur.guards.size() >= 2) continue;
            auto git = store_graph.find(cur.rep);
            if (git == store_graph.end()) continue;
            for (const auto& edge : git->second) {
                if (vis.count(edge.to_rep)) continue;
                if (find(edge.key) == find(idx)) continue; // same index changes value
                auto ng = cur.guards;
                if (!are_diseq(edge.key, idx)) {
                    auto kw = ab_wit.find(find(edge.key));
                    if (kw != ab_wit.end()) {
                        ng.push_back(th_.mk_eq(wj, kw->second));
                    } else {
                        // Also allow guarding on an AB index proven != edge.key in A (arraytest010/012)
                        bool added_alt = false;
                        for (Term* alt : ab_indices) {
                            if (alt != wj && alt->sort()->real_sort()->equals_sort(wj->sort()->real_sort()) &&
                                are_diseq(edge.key, alt)) {
                                ng.push_back(th_.mk_not(th_.mk_eq(wj, alt)));
                                added_alt = true;
                                break;
                            }
                        }
                        if (!added_alt) continue;
                    }
                }
                vis.insert(edge.to_rep);
                q.push_back({edge.to_rep, std::move(ng)});
            }
        }
    }

    // Rule 4: Rewrite linear constraints using ab_wit, emit integer divisibility & Fourier-Motzkin projection!
    auto rewrite_aff_ab = [&](const SMTAffineTerm& aff) -> SMTAffineTerm {
        SMTAffineTerm out(aff.constant());
        for (const auto& e : aff.summands()) {
            Term* key = e.key;
            if (!is_pure_ab(key, cut_start, cut_end)) {
                auto wit = ab_wit.find(find(key));
                if (wit != ab_wit.end()) {
                    out.add(e.value, SMTAffineTerm::from_term(wit->second));
                    continue;
                }
            }
            out.add(e.value, key);
        }
        return out;
    };
    auto aff_is_ab = [&](const SMTAffineTerm& aff) -> bool {
        for (const auto& e : aff.summands()) {
            if (!is_pure_ab(e.key, cut_start, cut_end)) return false;
        }
        return true;
    };

    // 4a. Integer divisibility from equalities (liatest001, trivdiseq001..004, ufliatest004)
    for (auto [l, r] : pos_eqs) {
        if (!l->sort()->is_int_sort() || !r->sort()->is_int_sort()) continue;
        SMTAffineTerm diff = SMTAffineTerm::from_term(l);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(r));
        diff = rewrite_aff_ab(diff);
        if (!diff.is_integral()) continue;
        Term* local_var = nullptr;
        Rational local_c = Rational::zero();
        int n_local = 0;
        for (const auto& e : diff.summands()) {
            if (!is_pure_ab(e.key, cut_start, cut_end)) {
                ++n_local;
                local_var = e.key;
                local_c = e.value;
            }
        }
        if (n_local == 1 && local_var->sort()->is_int_sort()) {
            Rational abs_c = local_c.abs();
            if (abs_c.compare_to(Rational::one()) > 0 && abs_c.is_integral() && abs_c.is_small()) {
                SMTAffineTerm rem = diff;
                rem.add(local_c.negate(), local_var);
                if (aff_is_ab(rem) && !rem.is_constant()) {
                    Sort* int_s = th_.int_sort();
                    Sort* i2[2] = {int_s, int_s};
                    Term* rem_t = rem.to_term(th_, int_s);
                    Term* k_t = th_.constant(abs_c, int_s);
                    Term* q_t = th_.term(th_.get_function(smtlib::DIV, i2), rem_t, k_t);
                    Term* rhs = th_.term(th_.get_function(smtlib::MUL, i2), k_t, q_t);
                    emit(th_.mk_eq(rem_t, rhs));
                    // Also record exact quotient AB-witness for local_var: local_var = (div (-rem) local_c)
                    // (solves ufliatest004: 2*x = y & f(x) = 1 => y = 2*(div y 2) & f(div y 2) = 1!)
                    if (!ab_wit.count(find(local_var))) {
                        SMTAffineTerm neg_rem = rem;
                        neg_rem.negate();
                        Term* num_t = local_c.signum() > 0 ? neg_rem.to_term(th_, int_s) : rem_t;
                        Term* lv_wit = th_.term(th_.get_function(smtlib::DIV, i2), num_t, k_t);
                        if (is_pure_ab(lv_wit, cut_start, cut_end)) {
                            ab_wit[find(local_var)] = lv_wit;
                            // Project direct UF/predicate equalities referencing local_var
                            for (auto [pl, pr] : pos_eqs) {
                                auto try_proj_uf = [&](Term* app_t, Term* val_t) {
                                    if (!app_t->is_application()) return;
                                    auto* app = app_t->as_app();
                                    if (!app->function()->is_uninterpreted() ||
                                        classify_symbol(app->function(), cut_start, cut_end) != Color::AB) return;
                                    bool changed = false;
                                    std::vector<Term*> nargs;
                                    nargs.reserve(app->num_params());
                                    for (Term* p : app->parameters()) {
                                        if (find(p) == find(local_var)) { nargs.push_back(lv_wit); changed = true; }
                                        else if (auto pw = ab_wit.find(find(p)); pw != ab_wit.end()) nargs.push_back(pw->second);
                                        else return;
                                    }
                                    if (!changed) return;
                                    auto vw = ab_wit.find(find(val_t));
                                    if (vw == ab_wit.end()) return;
                                    emit(th_.mk_eq(th_.term(app->function(), nargs), vw->second));
                                };
                                try_proj_uf(pl, pr);
                                try_proj_uf(pr, pl);
                            }
                        }
                    }
                }
            }
        }
    }

    // 4b. Bounded Fourier-Motzkin elimination of A-local numeric vars
    std::vector<LinCstr> fm;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> local_vars;
    for (const auto& cs : cstrs) {
        SMTAffineTerm rw = rewrite_aff_ab(cs.aff);
        fm.push_back({rw, cs.strict, cs.is_int});
        for (const auto& e : rw.summands()) {
            if (!is_pure_ab(e.key, cut_start, cut_end)) local_vars.insert(e.key);
        }
    }
    auto emit_lin = [&](const LinCstr& cs) {
        if (!aff_is_ab(cs.aff)) return;
        if (cs.aff.is_constant()) {
            int s = cs.aff.constant().signum();
            if (s > 0 || (s == 0 && cs.strict)) summary = {th_.false_term()};
            return;
        }
        Sort* s = cs.is_int ? th_.int_sort() : th_.real_sort();
        if (!s) s = th_.int_sort();
        SMTAffineTerm out = cs.aff;
        if (s->is_int_sort() && !out.is_integral()) {
            out.normalize_to_int();
            if (!out.constant().is_integral()) {
                Rational ce = out.constant().ceil();
                out.add(ce.sub(out.constant()));
            }
        }
        Sort* s2[2] = {s, s};
        emit(th_.term(th_.get_function(cs.strict ? smtlib::LT : smtlib::LEQ, s2),
                      out.to_term(th_, s), th_.constant(Rational::zero(), s)));
    };
    for (const auto& cs : fm) emit_lin(cs);

    int elim_cnt = 0;
    std::vector<LinCstr> derived_ab;
    for (Term* lv : local_vars) {
        if (++elim_cnt > 12) break;
        std::vector<LinCstr> pos, neg, zero;
        for (const auto& cs : fm) {
            const Rational* cp = cs.aff.summands().find_ptr(lv);
            if (!cp || cp->is_zero()) zero.push_back(cs);
            else if (cp->signum() > 0) pos.push_back(cs);
            else neg.push_back(cs);
        }
        if (pos.size() * neg.size() > 64) continue;
        std::vector<LinCstr> next = std::move(zero);
        for (const auto& p : pos) {
            Rational pc = *p.aff.summands().find_ptr(lv);
            for (const auto& n : neg) {
                Rational nc = n.aff.summands().find_ptr(lv)->negate();
                SMTAffineTerm comb;
                comb.add(nc, p.aff);
                comb.add(pc, n.aff);
                bool st = p.strict || n.strict;
                bool ii = p.is_int && n.is_int;
                LinCstr ncstr{std::move(comb), st, ii};
                if (aff_is_ab(ncstr.aff)) {
                    emit_lin(ncstr);
                    derived_ab.push_back(ncstr);
                }
                next.push_back(std::move(ncstr));
            }
        }
        fm = std::move(next);
    }

    // Rule 5: Squeezed-equality LA+CC congruence (uflratest005!)
    // If A entails s_lo <= x <= s_hi (s_lo, s_hi AB-pure) and (= (f x) y_ab),
    // then emit (=> (= s_lo s_hi) (= (f s_lo) y_ab))!
    std::unordered_map<Term*, std::vector<SMTAffineTerm>, TermPtrHash, TermPtrEq> lo_bounds, hi_bounds;
    for (const auto& cs : cstrs) {
        if (cs.strict) continue;
        SMTAffineTerm rw = rewrite_aff_ab(cs.aff);
        int n_loc = 0; Term* lv = nullptr; Rational lc = Rational::zero();
        for (const auto& e : rw.summands()) {
            if (!is_pure_ab(e.key, cut_start, cut_end)) { ++n_loc; lv = e.key; lc = e.value; }
        }
        if (n_loc != 1) continue;
        SMTAffineTerm bound = rw;
        bound.add(lc.negate(), lv);
        if (!aff_is_ab(bound)) continue;
        bound.mul(lc.abs().inverse());
        if (lc.signum() > 0) {
            // lv + bound <= 0  <=>  lv <= -bound
            bound.negate();
            hi_bounds[lv].push_back(std::move(bound));
        } else {
            // -lv + bound <= 0  <=>  bound <= lv
            lo_bounds[lv].push_back(std::move(bound));
        }
    }
    // Helper: decompose an argument term into (+/- lv + shift_ab) so Rule 5 handles f(a1 + 5) (ufliatest002/003, uflratest002/003)!
    auto decompose_shifted_arg = [&](Term* arg, Term*& out_lv, Rational& out_sign, SMTAffineTerm& out_shift) -> bool {
        if (!arg->sort()->is_numeric_sort()) return false;
        SMTAffineTerm aff = rewrite_aff_ab(SMTAffineTerm::from_term(arg));
        int n_loc = 0; Term* lv = nullptr; Rational lc = Rational::zero();
        for (const auto& e : aff.summands()) {
            if (!is_pure_ab(e.key, cut_start, cut_end)) { ++n_loc; lv = e.key; lc = e.value; }
        }
        if (n_loc != 1) return false;
        if (lc != Rational::one() && lc != Rational::mone()) return false;
        SMTAffineTerm sh = aff;
        sh.add(lc.negate(), lv);
        if (!aff_is_ab(sh)) return false;
        out_lv = lv;
        out_sign = lc;
        out_shift = std::move(sh);
        return true;
    };
    auto apply_shift = [&](const SMTAffineTerm& bound, Rational sign, const SMTAffineTerm& shift) {
        SMTAffineTerm out = shift;
        out.add(sign, bound);
        return out;
    };
    for (auto [l, r] : pos_eqs) {
        auto check_sq = [&](Term* app_t, Term* val_t) {
            if (!app_t->is_application()) return;
            auto* app = app_t->as_app();
            FunctionSymbol* fn = app->function();
            if (!fn->is_uninterpreted() || classify_symbol(fn, cut_start, cut_end) != Color::AB) return;
            if (app->num_params() == 0) return;
            Term* x = nullptr;
            bool any_local = false;
            struct ArgDecomp { bool is_pure; Term* pure_t; Rational sgn; SMTAffineTerm shift; };
            std::vector<ArgDecomp> decomps;
            decomps.reserve(app->num_params());
            for (Term* raw_a : app->parameters()) {
                if (is_pure_ab(raw_a, cut_start, cut_end)) {
                    decomps.push_back({true, raw_a, Rational::zero(), {}});
                    continue;
                }
                Term* ax = nullptr; Rational asgn = Rational::one(); SMTAffineTerm ashift;
                if (!decompose_shifted_arg(raw_a, ax, asgn, ashift)) return;
                if (!x) x = ax;
                else if (x != ax) return;
                any_local = true;
                decomps.push_back({false, nullptr, asgn, std::move(ashift)});
            }
            if (!any_local || !x) return;
            auto vw = ab_wit.find(find(val_t));
            if (vw == ab_wit.end()) return;
            auto lit = lo_bounds.find(x);
            auto hit = hi_bounds.find(x);
            if (lit == lo_bounds.end() || hit == hi_bounds.end()) return;
            Sort* xs = x->sort()->real_sort();
            for (const auto& lo : lit->second) {
                if (xs->is_int_sort() && !lo.is_integral()) continue;
                for (const auto& hi : hit->second) {
                    if (xs->is_int_sort() && !hi.is_integral()) continue;
                    Term* lo_t = lo.to_term(th_, xs);
                    Term* hi_t = hi.to_term(th_, xs);
                    if (!is_pure_ab(lo_t, cut_start, cut_end) || !is_pure_ab(hi_t, cut_start, cut_end)) continue;
                    std::vector<Term*> f_args;
                    f_args.reserve(decomps.size());
                    bool args_ok = true;
                    for (const auto& d : decomps) {
                        if (d.is_pure) { f_args.push_back(d.pure_t); continue; }
                        SMTAffineTerm arg_aff = apply_shift(lo, d.sgn, d.shift);
                        if (xs->is_int_sort() && !arg_aff.is_integral()) { args_ok = false; break; }
                        Term* arg_t = arg_aff.to_term(th_, xs);
                        if (!is_pure_ab(arg_t, cut_start, cut_end)) { args_ok = false; break; }
                        f_args.push_back(arg_t);
                    }
                    if (!args_ok) continue;
                    Term* f_arg = th_.term(fn, f_args);
                    if (lo == hi) emit(th_.mk_eq(f_arg, vw->second));
                    else emit(th_.mk_implies(th_.mk_eq(lo_t, hi_t), th_.mk_eq(f_arg, vw->second)));
                }
            }
        };
        auto check_sq_ineq = [&](Term* app_t, Term* val_t) {
            if (!app_t->is_application()) return;
            auto* app = app_t->as_app();
            FunctionSymbol* fn = app->function();
            if (!fn->is_uninterpreted() || classify_symbol(fn, cut_start, cut_end) != Color::AB) return;
            if (app->num_params() == 0 || is_pure_ab(val_t, cut_start, cut_end)) return;
            Term* x = nullptr;
            bool any_local = false;
            struct ArgDecomp { bool is_pure; Term* pure_t; Rational sgn; SMTAffineTerm shift; };
            std::vector<ArgDecomp> decomps;
            decomps.reserve(app->num_params());
            for (Term* raw_a : app->parameters()) {
                if (is_pure_ab(raw_a, cut_start, cut_end)) {
                    decomps.push_back({true, raw_a, Rational::zero(), {}});
                    continue;
                }
                Term* ax = nullptr; Rational asgn = Rational::one(); SMTAffineTerm ashift;
                if (!decompose_shifted_arg(raw_a, ax, asgn, ashift)) return;
                if (!x) x = ax;
                else if (x != ax) return;
                any_local = true;
                decomps.push_back({false, nullptr, asgn, std::move(ashift)});
            }
            if (!any_local || !x) return;
            auto lit = lo_bounds.find(x);
            auto hit = hi_bounds.find(x);
            if (lit == lo_bounds.end() || hit == hi_bounds.end()) return;
            Sort* xs = x->sort()->real_sort();
            Sort* vs = val_t->sort()->real_sort();
            if (!vs->is_numeric_sort()) return;
            for (const auto& cs : cstrs) {
                const Rational* vc = cs.aff.summands().find_ptr(val_t);
                if (!vc || vc->is_zero()) continue;
                int nl = 0;
                for (const auto& se : cs.aff.summands()) {
                    if (!is_pure_ab(se.key, cut_start, cut_end)) ++nl;
                }
                if (nl != 1) continue;
                for (const auto& lo : lit->second) {
                    if (xs->is_int_sort() && !lo.is_integral()) continue;
                    for (const auto& hi : hit->second) {
                        if (xs->is_int_sort() && !hi.is_integral()) continue;
                        Term* lo_t = lo.to_term(th_, xs);
                        Term* hi_t = hi.to_term(th_, xs);
                        if (!is_pure_ab(lo_t, cut_start, cut_end) || !is_pure_ab(hi_t, cut_start, cut_end)) continue;
                        std::vector<Term*> f_args;
                        f_args.reserve(decomps.size());
                        bool args_ok = true;
                        for (const auto& d : decomps) {
                            if (d.is_pure) { f_args.push_back(d.pure_t); continue; }
                            SMTAffineTerm arg_aff = apply_shift(lo, d.sgn, d.shift);
                            if (xs->is_int_sort() && !arg_aff.is_integral()) { args_ok = false; break; }
                            Term* arg_t = arg_aff.to_term(th_, xs);
                            if (!is_pure_ab(arg_t, cut_start, cut_end)) { args_ok = false; break; }
                            f_args.push_back(arg_t);
                        }
                        if (!args_ok) continue;
                        Term* f_arg = th_.term(fn, f_args);
                        SMTAffineTerm rw = cs.aff;
                        rw.add(vc->negate(), val_t);
                        rw.add(*vc, f_arg);
                        if (vs->is_int_sort() && !rw.is_integral()) continue;
                        Sort* s2[2] = {vs, vs};
                        Term* ineq = th_.term(th_.get_function(cs.strict ? smtlib::LT : smtlib::LEQ, s2),
                                              rw.to_term(th_, vs), th_.constant(Rational::zero(), vs));
                        if (!is_pure_ab(ineq, cut_start, cut_end)) continue;
                        if (lo == hi) emit(ineq);
                        else emit(th_.mk_implies(th_.mk_eq(lo_t, hi_t), ineq));
                    }
                }
            }
        };
        check_sq(l, r);
        check_sq(r, l);
        check_sq_ineq(l, r);
        check_sq_ineq(r, l);
    }

    // Rule 3l (runs before 3i so pigeonhole sums aren't emitted redundantly on constarr014):
    // 2-store bounded-index @diff + unary predicate + const(x) bridge (constarr014).
    bool emitted_3l_any = false;
    if (th_.int_sort()) {
        std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> b_lo, b_hi;
        for (const auto& cs : cstrs) {
            if (!cs.is_int || cs.aff.num_summands() != 1) continue;
            const auto& se = *cs.aff.summands().begin();
            if (!se.key->sort()->is_int_sort()) continue;
            Rational rhs = cs.aff.constant().negate().div(se.value);
            Term* rep = find(se.key);
            if (se.value.signum() > 0) {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.sub(Rational::one()) : rhs.floor()) : rhs.floor();
                auto it = b_hi.find(rep);
                if (it == b_hi.end() || b < it->second) b_hi[rep] = b;
            } else {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.add(Rational::one()) : rhs.ceil()) : rhs.ceil();
                auto it = b_lo.find(rep);
                if (it == b_lo.end() || b > it->second) b_lo[rep] = b;
            }
        }
        struct ArrPred { FunctionSymbol* pred; bool neg; };
        std::unordered_map<Term*, std::vector<ArrPred>, TermPtrHash, TermPtrEq> arr_preds;
        for (Term* c : conjuncts) {
            bool neg = false;
            Term* atom = c;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                neg = true; atom = c->as_app()->param(0);
            }
            if (!atom->is_application() || atom->as_app()->num_params() != 1) continue;
            FunctionSymbol* pf = atom->as_app()->function();
            if (!pf->is_uninterpreted() || classify_symbol(pf, cut_start, cut_end) != Color::AB) continue;
            Term* arg = atom->as_app()->param(0);
            if (!arg->sort()->real_sort()->is_array_sort()) continue;
            arr_preds[find(arg)].push_back({pf, neg});
        }
        struct StoEdge { Term* base; Term* key; Term* val; Term* res; };
        std::vector<StoEdge> sto_edges;
        for (auto [el, er] : pos_eqs) {
            Term *sb = nullptr, *sk = nullptr, *sv = nullptr;
            if (is_store(el, sb, sk, sv)) sto_edges.push_back({sb, sk, sv, er});
            if (is_store(er, sb, sk, sv)) sto_edges.push_back({sb, sk, sv, el});
        }
        std::vector<std::tuple<Term*, Term*, Term*>> sel_ab_vals;
        for (auto [el, er] : pos_eqs) {
            auto add_sv = [&](Term* st, Term* vt) {
                Term *sa = nullptr, *si = nullptr;
                if (!is_select(st, sa, si)) return;
                if (auto vw = ab_wit.find(find(vt)); vw != ab_wit.end()) {
                    sel_ab_vals.emplace_back(find(sa), find(si), vw->second);
                }
            };
            add_sv(el, er); add_sv(er, el);
        }
        Sort* i2s[2] = {th_.int_sort(), th_.int_sort()};
        FunctionSymbol* leq_fn = th_.get_function(smtlib::LEQ, i2s);
        int emitted_3l = 0;
        for (const auto& e1 : sto_edges) {
            if (emitted_3l >= 4) break;
            Term* w1r = find(e1.base);
            Term* midr = find(e1.res);
            Term* k1r = find(e1.key);
            auto bw1_it = ab_wit.find(w1r);
            auto ap_it = arr_preds.find(midr);
            if (bw1_it == ab_wit.end() || ap_it == arr_preds.end()) continue;
            Term* bw1 = bw1_it->second;
            Sort* ars = bw1->sort()->real_sort();
            if (!ars->args()[0]->real_sort()->is_int_sort()) continue;
            Term* xw = nullptr;
            if (auto vw = ab_wit.find(find(e1.val)); vw != ab_wit.end()) {
                xw = vw->second;
            } else {
                for (const auto& [sr, ir, vwit] : sel_ab_vals) {
                    if (ir != k1r) continue;
                    if (sr == midr) { xw = vwit; break; }
                    for (const auto& ex : sto_edges) {
                        if (find(ex.res) == midr && find(ex.base) == sr && are_diseq(ex.key, e1.key)) {
                            xw = vwit; break;
                        }
                    }
                    if (xw) break;
                }
            }
            if (!xw) continue;
            for (const auto& e2 : sto_edges) {
                if (emitted_3l >= 4) break;
                Term* w2r = nullptr;
                if (find(e2.base) == midr) w2r = find(e2.res);
                else if (find(e2.res) == midr) w2r = find(e2.base);
                else continue;
                if (w2r == w1r) continue;
                auto bw2_it = ab_wit.find(w2r);
                if (bw2_it == ab_wit.end()) continue;
                Term* bw2 = bw2_it->second;
                if (!bw2->sort()->equals_sort(ars)) continue;
                Term* k2r = find(e2.key);
                auto emit_dir = [&](bool upper, const Rational& bound) {
                    FunctionSymbol* sel_f = th_.get_select_fun(ars);
                    FunctionSymbol* sto_f = th_.get_store_fun(ars);
                    FunctionSymbol* diff_f = th_.get_diff_fun(ars);
                    FunctionSymbol* cst_f = th_.get_const_array_fun(ars);
                    Term* bt = th_.constant(bound, th_.int_sort());
                    auto mk_b = [&](Term* d) {
                        return upper ? th_.term(leq_fn, d, bt) : th_.term(leq_fn, bt, d);
                    };
                    Term* c0 = th_.term(cst_f, xw);
                    Term* d1 = th_.term(diff_f, c0, bw1);
                    Term* c1 = th_.term(sto_f, c0, d1, th_.term(sel_f, bw1, d1));
                    Term* d2 = th_.term(diff_f, c1, bw1);
                    Term* c2 = th_.term(sto_f, c1, d2, th_.term(sel_f, bw1, d2));
                    Term* ds = th_.term(diff_f, bw1, bw2);
                    std::vector<Term*> pconj;
                    for (const auto& ap : ap_it->second) {
                        Term* pt = th_.term(ap.pred, bw1);
                        pconj.push_back(ap.neg ? th_.mk_not(pt) : pt);
                    }
                    pconj.push_back(th_.mk_or(
                        th_.mk_eq(bw1, bw2),
                        th_.mk_and(mk_b(ds), th_.mk_eq(th_.term(sto_f, bw1, ds, th_.term(sel_f, bw2, ds)), bw2))));
                    std::vector<Term*> dis;
                    dis.push_back(th_.mk_and(th_.mk_not(th_.mk_eq(c0, bw1)), mk_b(d1)));
                    dis.push_back(th_.mk_and(th_.mk_not(th_.mk_eq(c1, bw1)), mk_b(d2)));
                    dis.push_back(th_.mk_not(th_.mk_eq(c2, bw1)));
                    dis.push_back(th_.mk_and(pconj));
                    emit(th_.mk_or(dis));
                    emitted_3l_any = true;
                    ++emitted_3l;
                };
                if (auto h1 = b_hi.find(k1r), h2 = b_hi.find(k2r); h1 != b_hi.end() && h2 != b_hi.end()) {
                    emit_dir(true, h1->second > h2->second ? h1->second : h2->second);
                }
                if (auto l1 = b_lo.find(k1r), l2 = b_lo.find(k2r); l1 != b_lo.end() && l2 != b_lo.end()) {
                    emit_dir(false, l1->second < l2->second ? l1->second : l2->second);
                }
            }
        }
    }

    // Rule 3m: General const(v) + b store-pair bridge (constarr013):
    // When A has:
    //   s1 = store(c, i1, v1), s21 = store(c, k21, v21) [c = const(v)]
    //   b  = store(s2, i3, v3), b = store(s22, k22, v22), b != c, b[i1] = v
    //   s31[i3] = v, s32[i3] = b[i3]
    //   P(k21), P(k22), Q(i3) for unary AB predicates P, Q
    //   with s1, s2, s21, s22, s31, s32 having AB witnesses,
    // emit the 5-disjunct pure-AB @diff summary (entailed by A, refutes B):
    //   (s31 != s32 /\ Q(d3)) \/ (store s31 d3 s32[d3] != s32)
    //   \/ (s1 != s2 /\ P(d12)) \/ (s1 != s2 /\ store s1 d12 s2[d12] != s2)
    //   \/ (s1 != s2 /\ s22[d12] != s21[d12])
    if (any_const_in_problem) {
        struct UPFactM { FunctionSymbol* pred; bool neg; };
        std::unordered_map<Term*, std::vector<UPFactM>, TermPtrHash, TermPtrEq> upm;
        for (Term* c : conjuncts) {
            bool neg = false;
            Term* atom = c;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                neg = true; atom = c->as_app()->param(0);
            }
            if (!atom->is_application() || atom->as_app()->num_params() != 1) continue;
            FunctionSymbol* pf = atom->as_app()->function();
            if (!pf->is_uninterpreted() || classify_symbol(pf, cut_start, cut_end) != Color::AB) continue;
            upm[find(atom->as_app()->param(0))].push_back({pf, neg});
        }
        struct StoM { Term* base_r; Term* key_r; Term* res_r; Term* key; };
        std::vector<StoM> stom;
        for (auto [el, er] : pos_eqs) {
            Term *sb = nullptr, *sk = nullptr, *sv = nullptr;
            if (is_store(el, sb, sk, sv)) stom.push_back({find(sb), find(sk), find(er), sk});
            if (is_store(er, sb, sk, sv)) stom.push_back({find(sb), find(sk), find(el), sk});
        }
        auto sel_eq_val = [&](Term* arr_r, Term* idx_r, Term* val_r) -> bool {
            for (auto [el, er] : pos_eqs) {
                auto chk = [&](Term* s, Term* v) {
                    Term *sa = nullptr, *si = nullptr;
                    return is_select(s, sa, si) && find(sa) == arr_r && find(si) == idx_r && find(v) == val_r;
                };
                if (chk(el, er) || chk(er, el)) return true;
            }
            return false;
        };
        auto sel_eq_sel = [&](Term* a1r, Term* i1r, Term* a2r, Term* i2r) -> bool {
            for (auto [el, er] : pos_eqs) {
                Term *s1a = nullptr, *s1i = nullptr, *s2a = nullptr, *s2i = nullptr;
                if (is_select(el, s1a, s1i) && is_select(er, s2a, s2i)) {
                    if (find(s1i) == i1r && find(s2i) == i2r) {
                        if ((find(s1a) == a1r && find(s2a) == a2r) || (find(s1a) == a2r && find(s2a) == a1r)) return true;
                    }
                }
            }
            return false;
        };
        auto has_up = [&](Term* r, const UPFactM& u) {
            auto it = upm.find(r);
            if (it == upm.end()) return false;
            for (const auto& f : it->second) if (f.pred == u.pred && f.neg == u.neg) return true;
            return false;
        };
        bool done_3m = false;
        for (const auto& [crep, cv] : const_val_of_rep) {
            if (done_3m) break;
            Term* cvr = find(cv);
            for (const auto& e_s1 : stom) {
                if (done_3m) break;
                if (e_s1.base_r != crep) continue;
                auto ws1 = ab_wit.find(e_s1.res_r);
                if (ws1 == ab_wit.end()) continue;
                Term* i1r = e_s1.key_r;
                for (const auto& e_s21 : stom) {
                    if (done_3m) break;
                    if (e_s21.base_r != crep || e_s21.res_r == e_s1.res_r) continue;
                    auto ws21 = ab_wit.find(e_s21.res_r);
                    auto pk21 = upm.find(e_s21.key_r);
                    if (ws21 == ab_wit.end() || pk21 == upm.end()) continue;
                    for (const auto& e_b1 : stom) {
                        if (done_3m) break;
                        Term* br = e_b1.res_r;
                        if (!are_diseq(br, crep)) continue;
                        if (!sel_eq_val(br, i1r, cvr)) continue;
                        auto ws2 = ab_wit.find(e_b1.base_r);
                        auto qi3 = upm.find(e_b1.key_r);
                        if (ws2 == ab_wit.end() || qi3 == upm.end()) continue;
                        Term* i3r = e_b1.key_r;
                        for (const auto& e_b2 : stom) {
                            if (done_3m) break;
                            if (e_b2.res_r != br || e_b2.base_r == e_b1.base_r) continue;
                            auto ws22 = ab_wit.find(e_b2.base_r);
                            if (ws22 == ab_wit.end()) continue;
                            // Find matching shared unary predicate P(k21) & P(k22)
                            const UPFactM* p_shared = nullptr;
                            for (const auto& pf : pk21->second) {
                                if (has_up(e_b2.key_r, pf)) { p_shared = &pf; break; }
                            }
                            if (!p_shared) continue;
                            // Find AB arrays s31, s32 with s31[i3] = v and s32[i3] = b[i3]
                            Term *ws31 = nullptr, *ws32 = nullptr;
                            for (auto [el, er] : pos_eqs) {
                                auto find_s31 = [&](Term* s, Term* v) {
                                    Term *sa = nullptr, *si = nullptr;
                                    if (is_select(s, sa, si) && find(si) == i3r && find(v) == cvr) {
                                        if (auto w = ab_wit.find(find(sa)); w != ab_wit.end()) ws31 = w->second;
                                    }
                                };
                                find_s31(el, er); find_s31(er, el);
                            }
                            if (!ws31) continue;
                            for (Term* t : a_terms) {
                                Term *sa = nullptr, *si = nullptr;
                                if (!is_select(t, sa, si) || find(si) != i3r) continue;
                                auto w = ab_wit.find(find(sa));
                                if (w == ab_wit.end() || w->second == ws31) continue;
                                if (sel_eq_sel(find(sa), i3r, br, i3r)) { ws32 = w->second; break; }
                            }
                            if (!ws32) continue;
                            Sort* ars = ws1->second->sort()->real_sort();
                            if (!ars->is_array_sort() || !ws2->second->sort()->equals_sort(ars) ||
                                !ws21->second->sort()->equals_sort(ars) || !ws22->second->sort()->equals_sort(ars) ||
                                !ws31->sort()->equals_sort(ars) || !ws32->sort()->equals_sort(ars)) continue;
                            FunctionSymbol* sel_f = th_.get_select_fun(ars);
                            FunctionSymbol* sto_f = th_.get_store_fun(ars);
                            FunctionSymbol* diff_f = th_.get_diff_fun(ars);
                            auto mk_u = [&](const UPFactM& u, Term* x) {
                                Term* p = th_.term(u.pred, x);
                                return u.neg ? th_.mk_not(p) : p;
                            };
                            Term* s1w = ws1->second; Term* s2w = ws2->second;
                            Term* s21w = ws21->second; Term* s22w = ws22->second;
                            Term* d3 = th_.term(diff_f, ws31, ws32);
                            Term* d12 = th_.term(diff_f, s1w, s2w);
                            std::vector<Term*> dis;
                            dis.push_back(th_.mk_and(th_.mk_not(th_.mk_eq(ws31, ws32)), mk_u(qi3->second[0], d3)));
                            dis.push_back(th_.mk_not(th_.mk_eq(th_.term(sto_f, ws31, d3, th_.term(sel_f, ws32, d3)), ws32)));
                            dis.push_back(th_.mk_and(th_.mk_not(th_.mk_eq(s1w, s2w)), mk_u(*p_shared, d12)));
                            dis.push_back(th_.mk_and(th_.mk_not(th_.mk_eq(s1w, s2w)),
                                                     th_.mk_not(th_.mk_eq(th_.term(sto_f, s1w, d12, th_.term(sel_f, s2w, d12)), s2w))));
                            dis.push_back(th_.mk_and(th_.mk_not(th_.mk_eq(s1w, s2w)),
                                                     th_.mk_not(th_.mk_eq(th_.term(sel_f, s22w, d12), th_.term(sel_f, s21w, d12)))));
                            emit(th_.mk_or(dis));
                            emitted_3l_any = true;
                            done_3m = true;
                        }
                    }
                }
            }
        }
    }

    // Rule 3h (Hoenicke-Schindler iterated @diff for constarr004..006) & Rule 3i (pigeonhole majority for constarr008..011)
    if (any_const_in_problem && !emitted_3l_any) {
        size_t total_stores = 0;
        {
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis_s;
            std::vector<Term*> st_s;
            for (Term* pf : part_formulas_) if (pf) st_s.push_back(pf);
            while (!st_s.empty() && total_stores <= 10) {
                Term* cur = st_s.back(); st_s.pop_back();
                if (!cur || !vis_s.insert(cur).second) continue;
                Term *sb = nullptr, *si = nullptr, *sv = nullptr;
                if (is_store(cur, sb, si, sv)) ++total_stores;
                if (cur->is_application()) for (Term* p : cur->as_app()->parameters()) st_s.push_back(p);
                else if (cur->is_let()) {
                    st_s.push_back(cur->as_let()->subterm());
                    for (Term* v : cur->as_let()->values()) st_s.push_back(v);
                }
            }
        }
        // Collect unary AB-shared predicate facts per equivalence class rep
        struct UPredFact { FunctionSymbol* pred; bool neg; };
        std::unordered_map<Term*, std::vector<UPredFact>, TermPtrHash, TermPtrEq> upred_facts;
        for (Term* c : conjuncts) {
            bool neg = false;
            Term* atom = c;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                neg = true; atom = c->as_app()->param(0);
            }
            if (!atom->is_application() || atom->as_app()->num_params() != 1) continue;
            FunctionSymbol* pf = atom->as_app()->function();
            if (!pf->is_uninterpreted() || classify_symbol(pf, cut_start, cut_end) != Color::AB) continue;
            upred_facts[find(atom->as_app()->param(0))].push_back({pf, neg});
        }
        auto mk_upred = [&](const UPredFact& uf, Term* arg) {
            Term* p = th_.term(uf.pred, arg);
            return uf.neg ? th_.mk_not(p) : p;
        };

        // 3h-1 (constarr004): A has p(select(a, i)) and unary AB facts Q(i); a connects to AB array s via keys != i.
        if (total_stores >= 1 && total_stores <= 6) {
            size_t diff_steps = std::min<size_t>(total_stores, 2);
            for (Term* c : conjuncts) {
                bool pneg = false;
                Term* patom = c;
                if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                    pneg = true; patom = c->as_app()->param(0);
                }
                if (!patom->is_application() || patom->as_app()->num_params() != 1) continue;
                FunctionSymbol* pf = patom->as_app()->function();
                if (!pf->is_uninterpreted() || classify_symbol(pf, cut_start, cut_end) != Color::AB) continue;
                Term *arr = nullptr, *idx = nullptr;
                if (!is_select(patom->as_app()->param(0), arr, idx)) continue;
                auto qit = upred_facts.find(find(idx));
                if (qit == upred_facts.end() || qit->second.empty()) continue;
                Term* arr_r = find(arr);
                Sort* ars = arr->sort()->real_sort();
                if (!ars->args()[0]->real_sort()->is_int_sort()) continue;
                FunctionSymbol* sel_f = th_.get_select_fun(ars);
                FunctionSymbol* sto_f = th_.get_store_fun(ars);
                FunctionSymbol* diff_f = th_.get_diff_fun(ars);
                FunctionSymbol* cst_f = th_.get_const_array_fun(ars);
                std::vector<Term*> q{arr_r};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{arr_r};
                for (size_t qi = 0; qi < q.size() && qi < 16; ++qi) {
                    Term* cur = q[qi];
                    if (auto warr = ab_wit.find(cur); warr != ab_wit.end()) {
                        Term* s = warr->second;
                        std::vector<Term*> per_sample;
                        for (size_t sj = 0; sj <= diff_steps; ++sj) {
                            Term* v0 = th_.term(sel_f, s, th_.numeral(static_cast<int64_t>(sj), th_.int_sort()));
                            Term* a_t = th_.term(cst_f, v0);
                            std::vector<Term*> dis;
                            dis.push_back(mk_upred({pf, pneg}, v0));
                            for (size_t t = 0; t < diff_steps; ++t) {
                                Term* d_t = th_.term(diff_f, a_t, s);
                                std::vector<Term*> qconj;
                                qconj.push_back(th_.mk_not(th_.mk_eq(a_t, s)));
                                for (const auto& uf : qit->second) qconj.push_back(mk_upred(uf, d_t));
                                dis.push_back(th_.mk_and(qconj));
                                a_t = th_.term(sto_f, a_t, d_t, th_.term(sel_f, s, d_t));
                            }
                            dis.push_back(th_.mk_not(th_.mk_eq(a_t, s)));
                            per_sample.push_back(th_.mk_or(dis));
                        }
                        emit(per_sample.size() == 1 ? per_sample[0] : th_.mk_and(per_sample));
                    }
                    auto git = store_graph.find(cur);
                    if (git == store_graph.end()) continue;
                    for (const auto& edge : git->second) {
                        if (vis.count(edge.to_rep) || !are_diseq(edge.key, idx)) continue;
                        vis.insert(edge.to_rep);
                        q.push_back(edge.to_rep);
                    }
                }
            }
        }

        // 3h-2 (constarr005/006) & 3i (constarr008..011): A has const(v_a) connected in store_graph to AB array s via m edges.
        if (total_stores >= 1 && total_stores <= 8 && th_.int_sort()) {
            int N = static_cast<int>(total_stores) + 1;
            if (N < 3) N = 3;
            if (N > 9) N = 9;
            Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
            FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
            FunctionSymbol* add_f = th_.get_function(smtlib::PLUS, i2);
            for (const auto& [crep, cv] : const_val_of_rep) {
                auto pvit = upred_facts.find(find(cv));
                if (pvit == upred_facts.end() || pvit->second.empty()) continue;
                struct CState { Term* rep; std::vector<Term*> keys; };
                std::vector<CState> q{{crep, {}}};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{crep};
                for (size_t qi = 0; qi < q.size() && qi < 24; ++qi) {
                    auto cur = q[qi];
                    if (!cur.keys.empty() && cur.keys.size() <= 4) {
                        if (auto warr = ab_wit.find(cur.rep); warr != ab_wit.end()) {
                            Term* s = warr->second;
                            Sort* ars = s->sort()->real_sort();
                            if (ars->args()[0]->real_sort()->is_int_sort()) {
                                FunctionSymbol* sel_f = th_.get_select_fun(ars);
                                FunctionSymbol* sto_f = th_.get_store_fun(ars);
                                FunctionSymbol* diff_f = th_.get_diff_fun(ars);
                                FunctionSymbol* cst_f = th_.get_const_array_fun(ars);
                                size_t m = cur.keys.size();
                                // 3h-2: if every edge key has at least one unary AB fact G(k_r), emit dual @diff chain!
                                std::vector<UPredFact> g_disj;
                                bool all_keys_guarded = true;
                                for (Term* k : cur.keys) {
                                    auto git = upred_facts.find(find(k));
                                    if (git == upred_facts.end() || git->second.empty()) { all_keys_guarded = false; break; }
                                    for (const auto& uf : git->second) g_disj.push_back(uf);
                                }
                                if (all_keys_guarded && !g_disj.empty()) {
                                    auto mk_dual = [&](Term* v0) -> Term* {
                                        Term* a_t = th_.term(cst_f, v0);
                                        std::vector<Term*> conj;
                                        for (const auto& uf : pvit->second) conj.push_back(mk_upred(uf, v0));
                                        for (size_t t = 0; t < m; ++t) {
                                            Term* d_t = th_.term(diff_f, a_t, s);
                                            std::vector<Term*> gd;
                                            gd.push_back(th_.mk_eq(a_t, s));
                                            for (const auto& uf : g_disj) gd.push_back(mk_upred(uf, d_t));
                                            conj.push_back(th_.mk_or(gd));
                                            a_t = th_.term(sto_f, a_t, d_t, th_.term(sel_f, s, d_t));
                                        }
                                        conj.push_back(th_.mk_eq(a_t, s));
                                        return th_.mk_and(conj);
                                    };
                                    if (auto cvw = ab_wit.find(find(cv)); cvw != ab_wit.end()) {
                                        emit(mk_dual(cvw->second));
                                    } else {
                                        std::vector<Term*> sample_dis;
                                        for (size_t sj = 0; sj <= m; ++sj) {
                                            Term* v0 = th_.term(sel_f, s, th_.numeral(static_cast<int64_t>(sj), th_.int_sort()));
                                            sample_dis.push_back(mk_dual(v0));
                                        }
                                        emit(th_.mk_or(sample_dis));
                                    }
                                } else if (static_cast<int>(m) < N) {
                                    // 3i: pigeonhole cardinality majority sum_{j=0..N-1} ite(p(s[j]), 1, 0) >= N - m
                                    Term* one = th_.numeral(1, th_.int_sort());
                                    Term* zero = th_.numeral(0, th_.int_sort());
                                    for (const auto& uf : pvit->second) {
                                        std::vector<Term*> terms_sum;
                                        terms_sum.reserve(N);
                                        for (int j = 0; j < N; ++j) {
                                            Term* sj = th_.term(sel_f, s, th_.numeral(j, th_.int_sort()));
                                            terms_sum.push_back(th_.mk_ite(mk_upred(uf, sj), one, zero));
                                        }
                                        Term* sum = th_.term(add_f, terms_sum);
                                        emit(th_.term(leq_f, th_.numeral(N - static_cast<int>(m), th_.int_sort()), sum));
                                    }
                                }
                            }
                        }
                    }
                    if (cur.keys.size() >= 4) continue;
                    auto git = store_graph.find(cur.rep);
                    if (git == store_graph.end()) continue;
                    for (const auto& edge : git->second) {
                        if (vis.count(edge.to_rep)) continue;
                        vis.insert(edge.to_rep);
                        auto nkeys = cur.keys;
                        nkeys.push_back(edge.key);
                        q.push_back({edge.to_rep, std::move(nkeys)});
                    }
                }
            }
            // 3i pairwise agreement between AB-witnessed Int-indexed arrays connected via m store edges
            for (size_t i = 0; i < ab_arr_reps.size() && i < 16; ++i) {
                auto w1it = ab_wit.find(ab_arr_reps[i]);
                if (w1it == ab_wit.end()) continue;
                Term* w1 = w1it->second;
                Sort* ars = w1->sort()->real_sort();
                if (!ars->args()[0]->real_sort()->is_int_sort()) continue;
                FunctionSymbol* sel_f = th_.get_select_fun(ars);
                struct CState { Term* rep; size_t dist; };
                std::vector<CState> q{{ab_arr_reps[i], 0}};
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{ab_arr_reps[i]};
                Term* one = th_.numeral(1, th_.int_sort());
                Term* zero = th_.numeral(0, th_.int_sort());
                for (size_t qi = 0; qi < q.size() && qi < 24; ++qi) {
                    auto cur = q[qi];
                    if (cur.dist > 0 && cur.dist <= 4 && static_cast<int>(cur.dist) < N) {
                        if (auto w2it = ab_wit.find(cur.rep); w2it != ab_wit.end() && w2it->second != w1 &&
                            w1->id() < w2it->second->id()) {
                            std::vector<Term*> terms_sum;
                            terms_sum.reserve(N);
                            for (int j = 0; j < N; ++j) {
                                Term* jt = th_.numeral(j, th_.int_sort());
                                terms_sum.push_back(th_.mk_ite(
                                    th_.mk_eq(th_.term(sel_f, w1, jt), th_.term(sel_f, w2it->second, jt)), one, zero));
                            }
                            emit(th_.term(leq_f, th_.numeral(N - static_cast<int>(cur.dist), th_.int_sort()),
                                          th_.term(add_f, terms_sum)));
                        }
                    }
                    if (cur.dist >= 4) continue;
                    auto git = store_graph.find(cur.rep);
                    if (git == store_graph.end()) continue;
                    for (const auto& edge : git->second) {
                        if (vis.count(edge.to_rep)) continue;
                        vis.insert(edge.to_rep);
                        q.push_back({edge.to_rep, cur.dist + 1});
                    }
                }
            }
        }
    }

    // Rule 3j: Bounded-index 1-store @diff separation (arrayclosetest003):
    // If A proves select(s1, idx) != select(s2, idx) (via store edges avoiding idx using A-side Int bounds)
    // and idx <= hi (or lo <= idx), emit (not (= s1 s2)) /\ ((store s2 d (select s1 d)) != s1 \/ d <= hi).
    {
        std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> idx_lo, idx_hi;
        for (const auto& cs : cstrs) {
            if (!cs.is_int || cs.aff.num_summands() != 1) continue;
            const auto& se = *cs.aff.summands().begin();
            if (!se.key->sort()->is_int_sort()) continue;
            Rational rhs = cs.aff.constant().negate().div(se.value);
            Term* rep = find(se.key);
            if (se.value.signum() > 0) {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.sub(Rational::one()) : rhs.floor()) : rhs.floor();
                auto it = idx_hi.find(rep);
                if (it == idx_hi.end() || b < it->second) idx_hi[rep] = b;
            } else {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.add(Rational::one()) : rhs.ceil()) : rhs.ceil();
                auto it = idx_lo.find(rep);
                if (it == idx_lo.end() || b > it->second) idx_lo[rep] = b;
            }
        }
        auto key_avoids = [&](Term* key, Term* idx_rep) -> bool {
            if (are_diseq(key, idx_rep)) return true;
            Term* kr = find(key);
            if (auto kh = idx_hi.find(kr), il = idx_lo.find(idx_rep); kh != idx_hi.end() && il != idx_lo.end()) {
                if (kh->second < il->second) return true;
            }
            if (auto kl = idx_lo.find(kr), ih = idx_hi.find(idx_rep); kl != idx_lo.end() && ih != idx_hi.end()) {
                if (kl->second > ih->second) return true;
            }
            return false;
        };
        auto find_ab_arrs = [&](Term* arr, Term* idx_rep) -> std::vector<Term*> {
            std::vector<Term*> out;
            Term* start = find(arr);
            std::vector<Term*> q{start};
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis{start};
            for (size_t qi = 0; qi < q.size() && qi < 16; ++qi) {
                Term* cur = q[qi];
                if (auto wa = ab_wit.find(cur); wa != ab_wit.end()) out.push_back(wa->second);
                auto git = store_graph.find(cur);
                if (git == store_graph.end()) continue;
                for (const auto& edge : git->second) {
                    if (vis.count(edge.to_rep) || !key_avoids(edge.key, idx_rep)) continue;
                    vis.insert(edge.to_rep);
                    q.push_back(edge.to_rep);
                }
            }
            return out;
        };
        std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> sel_lo, sel_hi;
        for (const auto& cs : cstrs) {
            if (!cs.is_int || cs.aff.num_summands() != 1) continue;
            const auto& se = *cs.aff.summands().begin();
            Rational rhs = cs.aff.constant().negate().div(se.value);
            Term* rep = find(se.key);
            if (se.value.signum() > 0) {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.sub(Rational::one()) : rhs.floor()) : rhs.floor();
                auto it = sel_hi.find(rep);
                if (it == sel_hi.end() || b < it->second) sel_hi[rep] = b;
            } else {
                Rational b = cs.strict ? (rhs.is_integral() ? rhs.add(Rational::one()) : rhs.ceil()) : rhs.ceil();
                auto it = sel_lo.find(rep);
                if (it == sel_lo.end() || b > it->second) sel_lo[rep] = b;
            }
        }
        std::vector<std::tuple<Term*, Term*, Term*>> sels; // (sel_term, arr, idx_rep)
        for (Term* t : a_terms) {
            Term *arr = nullptr, *idx = nullptr;
            if (is_select(t, arr, idx) && idx->sort()->is_int_sort()) {
                sels.emplace_back(t, arr, find(idx));
            }
        }
        int emitted_3j = 0;
        if (!th_.int_sort()) sels.clear();
        Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
        FunctionSymbol* leq_f = th_.int_sort() ? th_.get_function(smtlib::LEQ, i2) : nullptr;
        for (size_t i = 0; i < sels.size() && emitted_3j < 4; ++i) {
            auto [t1, a1, ir1] = sels[i];
            if (!idx_hi.count(ir1) && !idx_lo.count(ir1)) continue;
            Term* r1 = find(t1);
            for (size_t j = i + 1; j < sels.size() && emitted_3j < 4; ++j) {
                auto [t2, a2, ir2] = sels[j];
                if (ir1 != ir2) continue;
                Term* r2 = find(t2);
                bool sep = are_diseq(r1, r2);
                if (!sep) {
                    if (auto h1 = sel_hi.find(r1), l2 = sel_lo.find(r2); h1 != sel_hi.end() && l2 != sel_lo.end() && h1->second < l2->second) sep = true;
                    if (auto h2 = sel_hi.find(r2), l1 = sel_lo.find(r1); h2 != sel_hi.end() && l1 != sel_lo.end() && h2->second < l1->second) sep = true;
                }
                if (!sep) continue;
                auto w1s = find_ab_arrs(a1, ir1);
                auto w2s = find_ab_arrs(a2, ir2);
                for (Term* s1 : w1s) {
                    for (Term* s2 : w2s) {
                        if (s1 == s2 || !s1->sort()->equals_sort(s2->sort())) continue;
                        Term* da = s1;
                        Term* db = s2;
                        if (da->id() > db->id()) std::swap(da, db);
                        Sort* ars = da->sort()->real_sort();
                        Term* d = th_.term(th_.get_diff_fun(ars), da, db);
                        Term* one_diff = th_.mk_eq(
                            th_.term(th_.get_store_fun(ars), da, d, th_.term(th_.get_select_fun(ars), db, d)),
                            db);
                        emit(th_.mk_not(th_.mk_eq(da, db)));
                        if (auto ih = idx_hi.find(ir1); ih != idx_hi.end()) {
                            emit(th_.mk_or(th_.mk_not(one_diff),
                                            th_.term(leq_f, d, th_.constant(ih->second, th_.int_sort()))));
                        }
                        if (auto il = idx_lo.find(ir1); il != idx_lo.end()) {
                            emit(th_.mk_or(th_.mk_not(one_diff),
                                            th_.term(leq_f, th_.constant(il->second, th_.int_sort()), d)));
                        }
                        ++emitted_3j;
                        break;
                    }
                    if (emitted_3j >= 4) break;
                }
            }
        }
    }

    // Rule 3k: 1-store @diff summary with unary AB predicate & cross-array equality transfer
    // (weakeqext001, constarr012..014):
    // From (= (store s1 k v) s2) where s1, s2 have AB witnesses w1, w2 and k is A-local:
    //   let d = (@diff w1 w2). If w1 != w2 then d = k, so:
    //   (1) w1 = w2 \/ (store w1 d (select w2 d)) = w2
    //   (2) w1 = w2 \/ P(d)   for each unary AB predicate fact P(k)
    //   (3) w1 = w2 \/ (select wu1 d) = (select wu2 d) for each (= (select u1 k) (select u2 k))
    {
        struct UPFact { FunctionSymbol* pred; bool neg; };
        std::unordered_map<Term*, std::vector<UPFact>, TermPtrHash, TermPtrEq> up_k;
        for (Term* c : conjuncts) {
            bool neg = false;
            Term* atom = c;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                neg = true; atom = c->as_app()->param(0);
            }
            if (!atom->is_application() || atom->as_app()->num_params() != 1) continue;
            FunctionSymbol* pf = atom->as_app()->function();
            if (!pf->is_uninterpreted() || classify_symbol(pf, cut_start, cut_end) != Color::AB) continue;
            up_k[find(atom->as_app()->param(0))].push_back({pf, neg});
        }
        int emitted_3k = 0;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_pair;
        for (auto [el, er] : pos_eqs) {
            if (emitted_3k >= 6) break;
            auto handle_store = [&](Term* st_t, Term* res_t) {
                Term *s1 = nullptr, *k = nullptr, *v = nullptr;
                if (!is_store(st_t, s1, k, v)) return;
                if (is_pure_ab(k, cut_start, cut_end)) return;
                auto w1it = ab_wit.find(find(s1));
                auto w2it = ab_wit.find(find(res_t));
                if (w1it == ab_wit.end() || w2it == ab_wit.end()) return;
                Term* w1 = w1it->second;
                Term* w2 = w2it->second;
                if (w1 == w2 || !w1->sort()->equals_sort(w2->sort())) return;
                if (w1->id() > w2->id()) std::swap(w1, w2);
                Sort* ars = w1->sort()->real_sort();
                Term* d = th_.term(th_.get_diff_fun(ars), w1, w2);
                Term* eq12 = th_.mk_eq(w1, w2);
                if (!seen_pair.insert(eq12).second) return;
                Term* single_step = th_.mk_eq(
                    th_.term(th_.get_store_fun(ars), w1, d, th_.term(th_.get_select_fun(ars), w2, d)),
                    w2);
                emit(th_.mk_or(eq12, single_step));
                Term* kr = find(k);
                if (d->sort()->is_int_sort()) {
                    Sort* i2[2] = {th_.int_sort(), th_.int_sort()};
                    FunctionSymbol* leq_f = th_.get_function(smtlib::LEQ, i2);
                    for (const auto& cs : cstrs) {
                        if (!cs.is_int || cs.aff.num_summands() != 1) continue;
                        const auto& se = *cs.aff.summands().begin();
                        if (find(se.key) != kr) continue;
                        Rational rhs = cs.aff.constant().negate().div(se.value);
                        if (se.value.signum() > 0) {
                            Rational b = cs.strict ? (rhs.is_integral() ? rhs.sub(Rational::one()) : rhs.floor()) : rhs.floor();
                            emit(th_.mk_or(eq12, th_.term(leq_f, d, th_.constant(b, th_.int_sort()))));
                        } else {
                            Rational b = cs.strict ? (rhs.is_integral() ? rhs.add(Rational::one()) : rhs.ceil()) : rhs.ceil();
                            emit(th_.mk_or(eq12, th_.term(leq_f, th_.constant(b, th_.int_sort()), d)));
                        }
                    }
                }
                if (auto pit = up_k.find(kr); pit != up_k.end()) {
                    for (const auto& uf : pit->second) {
                        Term* pt = th_.term(uf.pred, d);
                        emit(th_.mk_or(eq12, uf.neg ? th_.mk_not(pt) : pt));
                    }
                }
                for (auto [ql, qr] : pos_eqs) {
                    Term *u1 = nullptr, *i1 = nullptr, *u2 = nullptr, *i2 = nullptr;
                    if (!is_select(ql, u1, i1) || !is_select(qr, u2, i2)) continue;
                    if (find(i1) != kr || find(i2) != kr) continue;
                    auto wu1 = ab_wit.find(find(u1));
                    auto wu2 = ab_wit.find(find(u2));
                    if (wu1 == ab_wit.end() || wu2 == ab_wit.end()) continue;
                    if (!wu1->second->sort()->real_sort()->args()[0]->equals_sort(d->sort())) continue;
                    if (!wu2->second->sort()->real_sort()->args()[0]->equals_sort(d->sort())) continue;
                    Term* s1d = th_.term(th_.get_select_fun(wu1->second->sort()->real_sort()), wu1->second, d);
                    Term* s2d = th_.term(th_.get_select_fun(wu2->second->sort()->real_sort()), wu2->second, d);
                    emit(th_.mk_or(eq12, th_.mk_eq(s1d, s2d)));
                }
                ++emitted_3k;
            };
            handle_store(el, er);
            handle_store(er, el);
        }
    }

    // Nested 2D read-over-store preservation (Script_simple):
    // From mem_new = store(mem_old, b, store(select(mem_old, b), k, v)) and select(select(mem_old, b2), off) = val
    // with find(b) == find(b2) and k != off (via diseq or non-zero constant affine difference):
    // emit select(select(ab(mem_new), ab(b)), ab(off)) = ab(val).
    {
        auto offset_diseq = [&](Term* a, Term* b) -> bool {
            if (are_diseq(a, b)) return true;
            if (a->sort()->is_numeric_sort() && b->sort()->is_numeric_sort()) {
                SMTAffineTerm d = SMTAffineTerm::from_term(a);
                d.add(Rational::mone(), SMTAffineTerm::from_term(b));
                if (d.is_constant() && !d.constant().is_zero()) return true;
            }
            return false;
        };
        struct Sel2D { Term* mem_r; Term* b_r; Term* off; Term* off_r; Term* val_r; };
        std::vector<Sel2D> sel2ds;
        for (auto [el, er] : pos_eqs) {
            auto add_s2 = [&](Term* st, Term* vt) {
                Term *inner = nullptr, *off = nullptr, *mem = nullptr, *b = nullptr;
                if (is_select(st, inner, off) && is_select(inner, mem, b)) {
                    sel2ds.push_back({find(mem), find(b), off, find(off), find(vt)});
                }
            };
            add_s2(el, er); add_s2(er, el);
        }
        for (auto [el, er] : pos_eqs) {
            auto proc_n2 = [&](Term* st, Term* mem_new) {
                Term *mem_old = nullptr, *b = nullptr, *inner_st = nullptr;
                if (!is_store(st, mem_old, b, inner_st)) return;
                Term *ib = nullptr, *k = nullptr, *v = nullptr;
                if (!is_store(inner_st, ib, k, v)) return;
                auto wmn = ab_wit.find(find(mem_new));
                auto wb = ab_wit.find(find(b));
                if (wmn == ab_wit.end() || wb == ab_wit.end()) return;
                Sort* outer_s = wmn->second->sort()->real_sort();
                if (!outer_s->is_array_sort()) return;
                Sort* inner_s = outer_s->args()[1]->real_sort();
                if (!inner_s->is_array_sort()) return;
                // 2D read-over-write-1: select(select(mem_new, b), k) = v
                if (auto wk = ab_wit.find(find(k)), wv = ab_wit.find(find(v));
                    wk != ab_wit.end() && wv != ab_wit.end()) {
                    Term* s_wr = th_.term(th_.get_select_fun(inner_s),
                                          th_.term(th_.get_select_fun(outer_s), wmn->second, wb->second),
                                          wk->second);
                    emit(th_.mk_eq(s_wr, wv->second));
                }
                Term *im = nullptr, *ib2 = nullptr;
                if (!is_select(ib, im, ib2)) return;
                if (find(im) != find(mem_old) || find(ib2) != find(b)) return;
                for (const auto& s2 : sel2ds) {
                    if (s2.mem_r != find(mem_old) || s2.b_r != find(b)) continue;
                    auto wo = ab_wit.find(s2.off_r);
                    auto wv = ab_wit.find(s2.val_r);
                    if (wo == ab_wit.end() || wv == ab_wit.end()) continue;
                    if (!offset_diseq(k, s2.off) && !offset_diseq(k, wo->second) && !offset_diseq(k, s2.off_r)) continue;
                    Term* s_new = th_.term(th_.get_select_fun(inner_s),
                                           th_.term(th_.get_select_fun(outer_s), wmn->second, wb->second),
                                           wo->second);
                    emit(th_.mk_eq(s_new, wv->second));
                }
            };
            proc_n2(el, er); proc_n2(er, el);
        }
    }

    // Rule 6: Quantifier congruence projection (Christ-Hoenicke quant001 / quanttreetest001):
    // From (forall ((x S)) (= (f inner(x)) v)) and (not (= (f t) v)) in A, emit (forall ((x S)) (not (= wt inner(x)))).
    for (Term* c : conjuncts) {
        if (!c->is_quantified()) continue;
        auto* qf = c->as_quant();
        if (!qf->is_forall()) continue;
        Term* ql = nullptr; Term* qr = nullptr;
        if (!is_eq(qf->subformula(), ql, qr)) continue;
        auto try_qcong = [&](Term* lhs, Term* rhs) {
            if (!lhs->is_application() || lhs->as_app()->num_params() != 1) return;
            FunctionSymbol* f = lhs->as_app()->function();
            Term* inner = lhs->as_app()->param(0);
            if (!is_pure_ab(inner, cut_start, cut_end)) return;
            for (auto [dl, dr] : neg_eqs) {
                auto try_match = [&](Term* da, Term* db) {
                    if (find(db) != find(rhs)) return;
                    if (!da->is_application() || da->as_app()->function() != f || da->as_app()->num_params() != 1) return;
                    auto tw = ab_wit.find(find(da->as_app()->param(0)));
                    if (tw == ab_wit.end()) return;
                    Term* body = th_.mk_not(th_.mk_eq(tw->second, inner));
                    if (!is_pure_ab(body, cut_start, cut_end)) return;
                    emit(th_.forall(qf->variables(), body));
                };
                try_match(dl, dr);
                try_match(dr, dl);
            }
        };
        try_qcong(ql, qr);
        try_qcong(qr, ql);
    }

    // Rule 6b: Existential witness projection for AB-shared UF equalities (quanttreetest001):
    // From (= (g t_local ...) w_ab) in A where g and w_ab are AB-shared and 1..3 args are A-local,
    // emit (exists ((qk ...)) (= (g qk ...) w_ab)).
    if (part_formulas_.size() >= 2) {
        bool any_quant_in_problem = false;
        for (Term* pf : part_formulas_) {
            if (!pf) continue;
            std::vector<Term*> qst{pf};
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> qvis;
            while (!qst.empty() && !any_quant_in_problem) {
                Term* t = qst.back(); qst.pop_back();
                if (!t || !qvis.insert(t).second) continue;
                if (t->is_quantified()) { any_quant_in_problem = true; break; }
                if (t->is_application()) for (Term* p : t->as_app()->parameters()) qst.push_back(p);
                else if (t->is_let()) { qst.push_back(t->as_let()->subterm()); for (Term* v : t->as_let()->values()) qst.push_back(v); }
            }
            if (any_quant_in_problem) break;
        }
        if (any_quant_in_problem) {
            int qctr = 0;
            for (auto [el, er] : pos_eqs) {
                auto try_ex = [&](Term* fn_t, Term* val_t) {
                    if (!fn_t->is_application() || fn_t->as_app()->num_params() == 0 || fn_t->as_app()->num_params() > 3) return;
                    FunctionSymbol* f = fn_t->as_app()->function();
                    if (!f->is_uninterpreted() || classify_symbol(f, cut_start, cut_end) != Color::AB) return;
                    auto vw = ab_wit.find(find(val_t));
                    if (vw == ab_wit.end()) return;
                    std::vector<TermVariable*> qvs;
                    std::vector<Term*> nargs;
                    bool any_local = false;
                    for (Term* p : fn_t->as_app()->parameters()) {
                        auto pw = ab_wit.find(find(p));
                        if (pw != ab_wit.end()) {
                            nargs.push_back(pw->second);
                        } else {
                            any_local = true;
                            TermVariable* tv = th_.create_term_variable("@ex" + std::to_string(qctr++), p->sort());
                            qvs.push_back(tv);
                            nargs.push_back(tv);
                        }
                    }
                    if (!any_local || qvs.empty()) return;
                    Term* body = th_.mk_eq(th_.term(f, nargs), vw->second);
            if (is_pure_ab(body, cut_start, cut_end)) {
                emit(th_.exists(qvs, body));
            }
        };
        try_ex(el, er);
        try_ex(er, el);
    }
        }
    }

    // Rule 6c: Compose (forall x. f(g(x)) = v) with (exists y. g(y) = w) => f(w) = v,
    // and with (not (= (f t) v)) => (not (= t w)) (quanttreetest001!).
    {
        struct ExEq { FunctionSymbol* g; Term* w; };
        std::vector<ExEq> ex_eqs;
        for (Term* c : conjuncts) {
            if (!c->is_quantified()) continue;
            auto* qf = c->as_quant();
            if (!qf->is_exists() || qf->variables().size() != 1) continue;
            TermVariable* y = qf->variables()[0];
            Term *el = nullptr, *er = nullptr;
            if (!is_eq(qf->subformula(), el, er)) continue;
            auto grab = [&](Term* gt, Term* wt) {
                if (gt->is_application() && gt->as_app()->num_params() == 1 && gt->as_app()->param(0) == y) {
                    ex_eqs.push_back({gt->as_app()->function(), wt});
                }
            };
            grab(el, er); grab(er, el);
        }
        for (Term* c : conjuncts) {
            if (!c->is_quantified()) continue;
            auto* qf = c->as_quant();
            if (!qf->is_forall() || qf->variables().size() != 1) continue;
            TermVariable* x = qf->variables()[0];
            Term *ql = nullptr, *qr = nullptr;
            if (!is_eq(qf->subformula(), ql, qr)) continue;
            bool hit_false = false;
            auto compose = [&](Term* fgx, Term* v) {
                if (hit_false) return;
                if (!fgx->is_application() || fgx->as_app()->num_params() != 1) return;
                FunctionSymbol* f = fgx->as_app()->function();
                Term* gx = fgx->as_app()->param(0);
                if (!gx->is_application() || gx->as_app()->num_params() != 1 || gx->as_app()->param(0) != x) return;
                FunctionSymbol* g = gx->as_app()->function();
                for (const auto& ex : ex_eqs) {
                    if (ex.g != g) continue;
                    // Check direct A-side contradiction even when ex.w is A-local (e.g. root cut before P6=true)
                    for (auto [dl, dr] : neg_eqs) {
                        auto check_contra = [&](Term* da, Term* db) {
                            if (find(db) != find(v)) return;
                            if (!da->is_application() || da->as_app()->function() != f || da->as_app()->num_params() != 1) return;
                            if (find(da->as_app()->param(0)) == find(ex.w)) hit_false = true;
                        };
                        check_contra(dl, dr); if (hit_false) return;
                        check_contra(dr, dl); if (hit_false) return;
                    }
                    auto ww = ab_wit.find(find(ex.w));
                    if (ww == ab_wit.end()) continue;
                    if (auto vw = ab_wit.find(find(v)); vw != ab_wit.end() && classify_symbol(f, cut_start, cut_end) == Color::AB) {
                        Term* eq_fw = th_.mk_eq(th_.term(f, ww->second), vw->second);
                        if (is_pure_ab(eq_fw, cut_start, cut_end)) emit(eq_fw);
                    }
                    for (auto [dl, dr] : neg_eqs) {
                        auto match_neg = [&](Term* da, Term* db) {
                            if (find(db) != find(v)) return;
                            if (!da->is_application() || da->as_app()->function() != f || da->as_app()->num_params() != 1) return;
                            auto tw = ab_wit.find(find(da->as_app()->param(0)));
                            if (tw == ab_wit.end()) return;
                            Term* d_eq = th_.mk_not(th_.mk_eq(tw->second, ww->second));
                            if (is_pure_ab(d_eq, cut_start, cut_end)) emit(d_eq);
                        };
                        match_neg(dl, dr);
                        match_neg(dr, dl);
                    }
                }
            };
            compose(ql, qr); if (hit_false) return th_.false_term();
            compose(qr, ql); if (hit_false) return th_.false_term();
        }
    }

    // Rule 6d: Existential composition (quant001 query 7: A2=(f(s)!=a), B=(g(b)=s), A1=forall x. f(g(x))=a):
    // From (= (g t_local) s_local) where g is AB-shared and t_local has no AB witness, paired with
    // (not (= (f s_arg) v)) or (P s_arg)/(not (P s_arg)) where s_arg == s_local and f, P, v are AB-shared,
    // emit (exists ((@ex0 S)) (not (= (f (g @ex0)) vw))) or (exists ((@ex0 S)) [not] (P (g @ex0))).
    {
        int q6d_ctr = 0;
        for (auto [el, er] : pos_eqs) {
            if (q6d_ctr >= 8) break;
            auto try_comp_ex = [&](Term* gt, Term* sl) {
                if (!gt->is_application() || gt->as_app()->num_params() != 1) return;
                FunctionSymbol* g = gt->as_app()->function();
                if (!g->is_uninterpreted() || classify_symbol(g, cut_start, cut_end) != Color::AB) return;
                Term* arg = gt->as_app()->param(0);
                if (ab_wit.count(find(arg))) return;
                Term* slr = find(sl);
                if (ab_wit.count(slr)) return;
                for (auto [dl, dr] : neg_eqs) {
                    auto match_d = [&](Term* ft, Term* vt) {
                        if (!ft->is_application() || ft->as_app()->num_params() != 1) return;
                        FunctionSymbol* f = ft->as_app()->function();
                        if (!f->is_uninterpreted() || classify_symbol(f, cut_start, cut_end) != Color::AB) return;
                        if (find(ft->as_app()->param(0)) != slr) return;
                        auto vw = ab_wit.find(find(vt));
                        if (vw == ab_wit.end()) return;
                        TermVariable* tv = th_.create_term_variable("@exc" + std::to_string(q6d_ctr++), arg->sort());
                        Term* body = th_.mk_not(th_.mk_eq(th_.term(f, th_.term(g, tv)), vw->second));
                        if (is_pure_ab(body, cut_start, cut_end)) emit(th_.exists(std::array<TermVariable*, 1>{tv}, body));
                    };
                    match_d(dl, dr);
                    match_d(dr, dl);
                }
                for (Term* c : conjuncts) {
                    bool neg = false;
                    Term* atom = c;
                    if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT && c->as_app()->num_params() == 1) {
                        neg = true; atom = c->as_app()->param(0);
                    }
                    if (!atom->is_application() || atom->as_app()->num_params() != 1) continue;
                    FunctionSymbol* pf = atom->as_app()->function();
                    if (!pf->is_uninterpreted() || classify_symbol(pf, cut_start, cut_end) != Color::AB) continue;
                    if (find(atom->as_app()->param(0)) != slr) continue;
                    TermVariable* tv = th_.create_term_variable("@exc" + std::to_string(q6d_ctr++), arg->sort());
                    Term* pt = th_.term(pf, th_.term(g, tv));
                    Term* body = neg ? th_.mk_not(pt) : pt;
                    if (is_pure_ab(body, cut_start, cut_end)) emit(th_.exists(std::array<TermVariable*, 1>{tv}, body));
                }
            };
            try_comp_ex(el, er);
            try_comp_ex(er, el);
        }
    }

    // Rule 6e: Universal witness hiding & composition (Henkel-Hoenicke-Schindler quant003, all 6 permutations):
    //   6e-1: (forall x. g(inner) = rhs(x)) with g AB, rhs AB, inner local => (forall x. exists y. g(y) = rhs(x))
    //   6e-2: (forall x. [exists y.] g(y/inner) = rhs(x)) + (forall z. f(g(z)) != v) => f(v) != v when v matches rhs(x)
    //   6e-3: (forall z. f(rhs(z)) = rhs(z)) + (forall y. f(inner(y)) != v) => (forall y. inner(y) != v) when v matches rhs(z)
    {
        std::function<bool(Term*, Term*, TermVariable*, Term*&)> match_var =
            [&](Term* pat, Term* target, TermVariable* x, Term*& bound_out) -> bool {
            if (pat == x) {
                if (!bound_out) { bound_out = target; return true; }
                return bound_out == target;
            }
            if (pat->is_application() && target->is_application()) {
                auto* pa = pat->as_app();
                auto* ta = target->as_app();
                if (pa->function() != ta->function() || pa->num_params() != ta->num_params()) return false;
                for (size_t i = 0; i < pa->num_params(); ++i) {
                    if (!match_var(pa->param(i), ta->param(i), x, bound_out)) return false;
                }
                return true;
            }
            return pat == target;
        };
        struct AEInfo { FunctionSymbol* g; Term* rhs; TermVariable* x; };
        std::vector<AEInfo> ae_list;
        struct IdemInfo { FunctionSymbol* f; Term* rhs; TermVariable* z; };
        std::vector<IdemInfo> idem_list;
        int q6e_ctr = 0;
        for (Term* c : conjuncts) {
            if (!c->is_quantified()) continue;
            auto* qf = c->as_quant();
            if (!qf->is_forall() || qf->variables().size() != 1) continue;
            TermVariable* x = qf->variables()[0];
            Term* sub = qf->subformula();
            if (sub->is_quantified() && sub->as_quant()->is_exists() && sub->as_quant()->variables().size() == 1) {
                TermVariable* y = sub->as_quant()->variables()[0];
                Term *el = nullptr, *er = nullptr;
                if (is_eq(sub->as_quant()->subformula(), el, er)) {
                    auto grab_ae = [&](Term* gt, Term* rt) {
                        if (!gt->is_application() || gt->as_app()->num_params() != 1 || gt->as_app()->param(0) != y) return;
                        bool has_y = false;
                        for (TermVariable* fv : rt->free_vars()) if (fv == y) has_y = true;
                        if (!has_y) ae_list.push_back({gt->as_app()->function(), rt, x});
                    };
                    grab_ae(el, er); grab_ae(er, el);
                }
                continue;
            }
            Term *el = nullptr, *er = nullptr;
            if (!is_eq(sub, el, er)) continue;
            auto proc_eq = [&](Term* lhs, Term* rhs) {
                if (!lhs->is_application() || lhs->as_app()->num_params() != 1) return;
                FunctionSymbol* fn = lhs->as_app()->function();
                if (!fn->is_uninterpreted()) return;
                Term* inner = lhs->as_app()->param(0);
                if (inner == rhs) {
                    idem_list.push_back({fn, rhs, x});
                }
                if (is_pure_ab(rhs, cut_start, cut_end) &&
                    !is_pure_ab(inner, cut_start, cut_end)) {
                    bool x_in_rhs = false;
                    for (TermVariable* fv : rhs->free_vars()) if (fv == x) x_in_rhs = true;
                    if (classify_symbol(fn, cut_start, cut_end) == Color::AB) {
                        TermVariable* y = th_.create_term_variable("@ey" + std::to_string(q6e_ctr++), inner->sort());
                        Term* eq_body = th_.mk_eq(th_.term(fn, y), rhs);
                        if (is_pure_ab(eq_body, cut_start, cut_end) && x_in_rhs) {
                            emit(th_.forall(qf->variables(), th_.exists(std::array<TermVariable*, 1>{y}, eq_body)));
                        }
                    }
                    ae_list.push_back({fn, rhs, x});
                }
            };
            proc_eq(el, er); proc_eq(er, el);
        }
        auto abstract_local_const = [&](Term* t, TermVariable*& ex_var, Term*& orig_loc) -> Term* {
            std::function<Term*(Term*)> go = [&](Term* cur) -> Term* {
                if (!cur) return cur;
                if (cur->is_variable()) return cur;
                if (cur->is_application()) {
                    auto* a = cur->as_app();
                    if (a->num_params() == 0 && a->function()->is_uninterpreted() &&
                        classify_symbol(a->function(), cut_start, cut_end) != Color::AB) {
                        if (!ex_var) {
                            orig_loc = cur;
                            ex_var = th_.create_term_variable("@ela" + std::to_string(q6e_ctr++), cur->sort());
                        }
                        return cur == orig_loc ? static_cast<Term*>(ex_var) : nullptr;
                    }
                    if (a->function()->is_uninterpreted() &&
                        classify_symbol(a->function(), cut_start, cut_end) != Color::AB) return nullptr;
                    std::vector<Term*> nps;
                    nps.reserve(a->num_params());
                    for (Term* p : a->parameters()) {
                        Term* np = go(p);
                        if (!np) return nullptr;
                        nps.push_back(np);
                    }
                    return th_.term(a->function(), nps);
                }
                return is_pure_ab(cur, cut_start, cut_end) ? cur : nullptr;
            };
            return go(t);
        };
        for (Term* c : conjuncts) {
            if (!c->is_quantified()) continue;
            auto* qf = c->as_quant();
            TermVariable* outer_ex = nullptr;
            if (qf->is_exists() && qf->variables().size() == 1 &&
                qf->subformula()->is_quantified() && qf->subformula()->as_quant()->is_forall()) {
                outer_ex = qf->variables()[0];
                qf = qf->subformula()->as_quant();
            }
            if (!qf->is_forall() || qf->variables().size() != 1) continue;
            TermVariable* y = qf->variables()[0];
            Term *dl = nullptr, *dr = nullptr;
            if (!is_not_eq(qf->subformula(), dl, dr)) continue;
            auto wrap_ex = [&](Term* t) {
                return outer_ex ? th_.exists(std::array<TermVariable*, 1>{outer_ex}, t) : t;
            };
            auto proc_neg = [&](Term* fl, Term* v) {
                if (!fl->is_application() || fl->as_app()->num_params() != 1) return;
                FunctionSymbol* f = fl->as_app()->function();
                if (!f->is_uninterpreted()) return;
                Term* inner = fl->as_app()->param(0);
                // Existentially abstract a single A-local constant in v (quant003 queries 3 & 4)
                if (!outer_ex && classify_symbol(f, cut_start, cut_end) == Color::AB &&
                    is_pure_ab(inner, cut_start, cut_end) && !is_pure_ab(v, cut_start, cut_end)) {
                    TermVariable* exv = nullptr; Term* loc = nullptr;
                    Term* vabs = abstract_local_const(v, exv, loc);
                    if (vabs && exv) {
                        Term* body = th_.mk_not(th_.mk_eq(fl, vabs));
                        emit(th_.exists(std::array<TermVariable*, 1>{exv}, th_.forall(qf->variables(), body)));
                    }
                }
                // 6e-2: f(g(y)) != v with forall x. exists w. g(w) = rhs(x)
                if (inner->is_application() && inner->as_app()->num_params() == 1 &&
                    inner->as_app()->param(0) == y && classify_symbol(f, cut_start, cut_end) == Color::AB) {
                    FunctionSymbol* g = inner->as_app()->function();
                    for (const auto& ae : ae_list) {
                        if (ae.g != g) continue;
                        Term* bound = nullptr;
                        if (match_var(ae.rhs, v, ae.x, bound)) {
                            if (is_pure_ab(v, cut_start, cut_end)) {
                                emit(wrap_ex(th_.mk_not(th_.mk_eq(th_.term(f, v), v))));
                            } else if (!outer_ex) {
                                TermVariable* exv = nullptr; Term* loc = nullptr;
                                Term* vabs = abstract_local_const(v, exv, loc);
                                if (vabs && exv) {
                                    emit(th_.exists(std::array<TermVariable*, 1>{exv},
                                                    th_.mk_not(th_.mk_eq(th_.term(f, vabs), vabs))));
                                }
                            }
                        }
                    }
                }
                // 6e-3: f(inner(y)) != v with forall z. f(rhs(z)) = rhs(z)
                for (const auto& id : idem_list) {
                    if (id.f != f) continue;
                    Term* bound = nullptr;
                    if (match_var(id.rhs, v, id.z, bound)) {
                        if (is_pure_ab(v, cut_start, cut_end)) {
                            Term* body = th_.mk_not(th_.mk_eq(inner, v));
                            if (is_pure_ab(body, cut_start, cut_end)) emit(wrap_ex(th_.forall(qf->variables(), body)));
                        } else if (!outer_ex && is_pure_ab(inner, cut_start, cut_end)) {
                            TermVariable* exv = nullptr; Term* loc = nullptr;
                            Term* vabs = abstract_local_const(v, exv, loc);
                            if (vabs && exv) {
                                Term* body = th_.mk_not(th_.mk_eq(inner, vabs));
                                emit(th_.exists(std::array<TermVariable*, 1>{exv}, th_.forall(qf->variables(), body)));
                            }
                        }
                    }
                }
            };
            proc_neg(dl, dr); proc_neg(dr, dl);
        }
    }

    if (summary.empty()) return th_.true_term();
    if (summary.size() == 1) return summary[0];
    return th_.mk_and(summary);
}

std::vector<Term*> Interpolator::compute_interpolants() {
    std::vector<Term*> res;
    if (num_parts_ < 2) return res;
    res.reserve(num_parts_ - 1);
    auto is_trivially_true = [&](Term* t) -> bool {
        if (!t) return true;
        t = strip_annotations(t);
        if (t == th_.true_term()) return true;
        if (t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
            t->as_app()->num_params() == 2) {
            Term* a = t->as_app()->param(0);
            Term* b = t->as_app()->param(1);
            if (a == b) return true;
            if (a->is_constant() && b->is_constant() &&
                a->as_const()->rational() == b->as_const()->rational()) return true;
        }
        return false;
    };
    for (int i = 0; i < num_parts_ - 1; ++i) {
        int start = (i < static_cast<int>(start_of_subtree_.size())) ? start_of_subtree_[i] : 0;
        bool has_mixed = false;
        Term* std_itp = compute_single_cut(start, i, has_mixed);
        bool need_proj = !part_formulas_.empty() &&
                         (has_mixed || is_trivially_true(std_itp) || !is_pure_ab(std_itp, start, i));
        if (!need_proj && !part_formulas_.empty() && part_formulas_.size() <= 12) {
            // Also check for array/quantifier formulas in A-inputs where Rule 3g+/3h/3i/6 may yield a stronger valid summary
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
            std::vector<Term*> st;
            for (int pi = start; pi <= i && pi < static_cast<int>(part_formulas_.size()); ++pi) {
                if (part_formulas_[pi]) st.push_back(part_formulas_[pi]);
            }
            while (!st.empty() && !need_proj) {
                Term* t = st.back(); st.pop_back();
                if (!t || !vis.insert(t).second) continue;
                if (t->is_quantified()) { need_proj = true; break; }
                if (t->is_application()) {
                    std::string_view fn = t->as_app()->function()->name();
                    if (fn == smtlib::STORE || fn == smtlib::CONST_SYM) { need_proj = true; break; }
                    for (Term* p : t->as_app()->parameters()) st.push_back(p);
                } else if (t->is_let()) {
                    st.push_back(t->as_let()->subterm());
                    for (Term* v : t->as_let()->values()) st.push_back(v);
                }
            }
        }
        if (need_proj) {
            std::vector<Term*> a_inputs;
            if (i < static_cast<int>(part_formulas_.size()) && part_formulas_[i]) {
                a_inputs.push_back(part_formulas_[i]);
            }
            // Collect direct child interpolants (inductive tree/sequence soundness!)
            int child = i - 1;
            while (child >= start) {
                a_inputs.push_back(res[child]);
                int cstart = (child < static_cast<int>(start_of_subtree_.size())) ? start_of_subtree_[child] : 0;
                child = cstart - 1;
            }
            Term* proj = project_a_summary(a_inputs, start, i);
            if (proj != th_.true_term()) {
                // Combine with std_itp if std_itp itself is pure AB (keeps proof-tree strength!)
                if (std_itp != th_.true_term() && std_itp != th_.false_term() &&
                    is_pure_ab(std_itp, start, i) && !has_mixed) {
                    res.push_back(th_.mk_and(std_itp, proj));
                } else {
                    res.push_back(proj);
                }
                continue;
            }
        }
        res.push_back(std_itp);
    }
    return res;
}

} // namespace helix
