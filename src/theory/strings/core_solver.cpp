#include "theory/strings/core_solver.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/unicode_string.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <tuple>

namespace helix::strings {

namespace {

inline uint64_t unordered_pair_u64(uint32_t a, uint32_t b) noexcept {
    if (a > b) std::swap(a, b);
    return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
}

void append_unique_lits(std::vector<Literal>& dst, const std::vector<Literal>& src) {
    for (Literal l : src) {
        if (!l.is_null()) dst.push_back(l);
    }
}

} // namespace

CoreSolver::CoreSolver(StringState& state) : state_(state) {}

void CoreSolver::push() {
    pair_split_marks_.push_back(pair_split_undo_.size());
}

void CoreSolver::pop() {
    backtrack_all();
    if (!pair_split_marks_.empty()) {
        size_t m = pair_split_marks_.back();
        pair_split_marks_.pop_back();
        while (pair_split_undo_.size() > m) {
            auto [k, old_v] = pair_split_undo_.back();
            pair_split_undo_.pop_back();
            if (old_v == 0) pair_split_counts_.erase(k);
            else pair_split_counts_[k] = old_v;
        }
    }
}

void CoreSolver::backtrack_all() {
    ordered_eqcs_.clear();
    eqc_flat_forms_.clear();
    pending_splits_.clear();
}

uint32_t CoreSolver::bump_eq_split_count(CCTerm* a, CCTerm* b) {
    if (!a || !b) return 0;
    uint64_t k = unordered_pair_u64(a->id(), b->id());
    uint32_t& cnt = pair_split_counts_[k];
    pair_split_undo_.emplace_back(k, cnt);
    return ++cnt;
}

bool CoreSolver::explain_nonempty(Term* t, std::vector<Literal>& out_exp) const {
    if (!t) return false;
    if (StringState::is_string_const(t)) {
        return !t->as_const()->raw_string().empty();
    }
    CCTerm* ct = state_.cc().get_cc_term(t);
    if (!ct) return false;

    std::vector<Literal> cexp;
    if (Term* c = state_.explain_const_eqc(ct, cexp)) {
        if (!c->as_const()->raw_string().empty()) {
            append_unique_lits(out_exp, cexp);
            return true;
        }
        return false;
    }

    Term* emp = state_.th().string_lit("");
    if (CCTerm* emp_cc = state_.cc().get_cc_term(emp)) {
        if (state_.are_disequal(ct, emp_cc)) {
            state_.explain_diseq(ct, emp_cc, out_exp);
            return true;
        }
    }

    LenBounds b = state_.get_len_bounds(ct);
    if (b.has_lb && b.lb > BigInt(0)) {
        append_unique_lits(out_exp, b.lb_reasons);
        return true;
    }
    return false;
}

bool CoreSolver::can_constant_contain_list(std::string_view const_utf8,
                                           const std::vector<Term*>& comps,
                                           std::vector<Literal>* out_exp) const {
    // Valid UTF-8 is self-synchronizing: a valid UTF-8 substring occurs at a codepoint boundary
    // iff it occurs as a raw byte substring. Using std::string_view::find avoids O(|target|)
    // UTF-8 decoding and KMP buffer allocation on 1MB constant EQCs!
    size_t pos = 0;
    for (Term* comp : comps) {
        if (!comp) continue;
        Term* c = nullptr;
        if (StringState::is_string_const(comp)) {
            c = comp;
        } else if (CCTerm* ct = state_.cc().get_cc_term(comp)) {
            c = out_exp ? state_.explain_const_eqc(ct, *out_exp) : state_.get_const_eqc(ct);
        }
        if (!c) continue;
        std::string_view sub = c->as_const()->raw_string();
        if (sub.empty()) continue;
        if (sub.size() > const_utf8.size() - pos) return false;
        size_t found = find_utf8_kmp(const_utf8, sub, pos);
        if (found == std::string_view::npos) return false;
        pos = found + sub.size();
    }
    return true;
}

// ============================================================================
// Step 1: check_cycles (S-Cycle + topological EQC ordering + flat forms)
// ============================================================================

void CoreSolver::dfs_cycles(CCTerm* rep,
                            std::vector<CCTerm*>& active_stack,
                            std::unordered_set<CCTerm*>& visited,
                            std::vector<CycleEdge>& edge_stack,
                            Clause*& out_conflict) {
    if (visited.count(rep)) return;

    active_stack.push_back(rep);
    Term* emp = state_.mk_empty_string();
    const bool rep_is_empty = state_.is_equal_empty(rep);

    const EqcInfo* info = state_.get_eqc_info(rep);
    if (info) {
        for (CCAppTerm* app : info->concat_terms) {
            const size_t n = app->num_args();
            if (rep_is_empty) {
                for (size_t i = 0; i < n; ++i) {
                    CCTerm* arg = app->arg(i);
                    if (!state_.is_equal_empty(arg)) {
                        std::vector<Literal> exp;
                        state_.explain_empty(app, exp);
                        if (CCTerm* emp_cc = state_.cc().get_cc_term(emp);
                            emp_cc && state_.are_disequal(arg, emp_cc)) {
                            state_.explain_diseq(arg, emp_cc, exp);
                            out_conflict = state_.emit_conflict(exp);
                            active_stack.pop_back();
                            return;
                        }
                        if (state_.emit_lemma(exp, state_.th().mk_eq(arg->flat_term(), emp))) {
                            if (state_.has_conflict()) out_conflict = state_.take_conflict();
                            active_stack.pop_back();
                            return;
                        }
                    }
                }
                continue;
            }

            FlatForm ff;
            ff.concat = app;
            for (size_t i = 0; i < n; ++i) {
                CCTerm* arg = app->arg(i);
                CCTerm* ar = arg->rep();
                if (!state_.is_equal_empty(ar)) {
                    ff.reps.push_back(ar);
                    ff.arg_indices.push_back(i);
                }
            }
            if (ff.reps.size() >= 2) {
                eqc_flat_forms_[rep].push_back(ff);
            }

            for (size_t k = 0; k < ff.reps.size(); ++k) {
                CCTerm* child_rep = ff.reps[k];
                size_t orig_idx = ff.arg_indices[k];
                edge_stack.push_back(CycleEdge{app, orig_idx, rep, child_rep});

                // Check for a back-edge directly onto `active_stack` BEFORE recursing/unwinding!
                auto act_it = std::find(active_stack.begin(), active_stack.end(), child_rep);
                if (act_it != active_stack.end()) {
                    const size_t start_pos = static_cast<size_t>(act_it - active_stack.begin());
                    assert(start_pos < edge_stack.size());
                    std::vector<Literal> exp;
                    std::vector<CCTerm*> must_be_empty;
                    for (size_t eidx = start_pos; eidx < edge_stack.size(); ++eidx) {
                        const CycleEdge& ce = edge_stack[eidx];
                        state_.explain_eq(ce.concat, ce.parent_rep, exp);
                        state_.explain_eq(ce.concat->arg(ce.kept_arg), ce.child_rep, exp);
                        for (size_t j = 0; j < ce.concat->num_args(); ++j) {
                            if (j == ce.kept_arg) continue;
                            if (!state_.is_equal_empty(ce.concat->arg(j))) {
                                must_be_empty.push_back(ce.concat->arg(j));
                            }
                        }
                    }
                    if (!must_be_empty.empty()) {
                        // Check if any sibling is already provably non-empty -> instant conflict!
                        for (CCTerm* sib : must_be_empty) {
                            std::vector<Literal> ne_exp;
                            if (explain_nonempty(sib->flat_term(), ne_exp)) {
                                append_unique_lits(exp, ne_exp);
                                out_conflict = state_.emit_conflict(exp);
                                edge_stack.pop_back();
                                active_stack.pop_back();
                                return;
                            }
                        }
                        std::vector<Term*> eqs;
                        eqs.reserve(must_be_empty.size());
                        for (CCTerm* sib : must_be_empty) {
                            eqs.push_back(state_.th().mk_eq(sib->flat_term(), emp));
                        }
                        if (state_.emit_lemma(exp, state_.th().mk_and(eqs))) {
                            if (state_.has_conflict()) out_conflict = state_.take_conflict();
                            edge_stack.pop_back();
                            active_stack.pop_back();
                            return;
                        }
                    }
                    // All siblings already empty (or lemma already emitted) -> skip back-edge cleanly.
                    edge_stack.pop_back();
                    continue;
                }

                dfs_cycles(child_rep, active_stack, visited, edge_stack, out_conflict);
                edge_stack.pop_back();
                if (out_conflict || state_.has_conflict() || state_.sent_lemma()) {
                    active_stack.pop_back();
                    return;
                }
            }
        }
    }

    active_stack.pop_back();
    visited.insert(rep);
    ordered_eqcs_.push_back(rep);
}

Clause* CoreSolver::check_cycles() {
    ordered_eqcs_.clear();
    eqc_flat_forms_.clear();

    std::unordered_set<CCTerm*> visited;
    std::vector<CCTerm*> active_stack;
    std::vector<CycleEdge> edge_stack;
    Clause* conflict = nullptr;

    for (CCTerm* rep : state_.string_eqcs()) {
        if (visited.count(rep)) continue;
        active_stack.clear();
        edge_stack.clear();
        dfs_cycles(rep, active_stack, visited, edge_stack, conflict);
        if (conflict) return conflict;
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma()) return nullptr;
    }
    return nullptr;
}

// ============================================================================
// Step 2: check_flat_forms (single-level containment & prefix/suffix unify)
// ============================================================================

Clause* CoreSolver::check_flat_form_pair(CCTerm* /*rep*/, FlatForm& fa, FlatForm& fb, bool is_rev) {
    CCAppTerm* a = fa.concat;
    CCAppTerm* b = fb.concat;
    const size_t na = fa.reps.size();
    const size_t nb = fb.reps.size();
    const size_t min_n = std::min(na, nb);

    size_t k = 0;
    while (k < min_n && fa.reps[k] == fb.reps[k]) {
        ++k;
    }
    if (k == na && k == nb) return nullptr;

    auto collect_prefix_exp = [&](std::vector<Literal>& exp, size_t stop_k, bool full_a, bool full_b) {
        state_.explain_eq(a, b, exp);
        for (size_t j = 0; j < stop_k; ++j) {
            state_.explain_eq(a->arg(fa.arg_indices[j]), b->arg(fb.arg_indices[j]), exp);
        }
        auto explain_empties = [&](CCAppTerm* app, const FlatForm& ff, bool all) {
            size_t lim = app->num_args();
            if (!all) {
                if (stop_k < ff.arg_indices.size()) {
                    size_t cut = ff.arg_indices[stop_k];
                    if (!is_rev) {
                        for (size_t j = 0; j < cut; ++j) {
                            if (state_.is_equal_empty(app->arg(j))) {
                                state_.explain_empty(app->arg(j), exp);
                            }
                        }
                    } else {
                        for (size_t j = cut + 1; j < lim; ++j) {
                            if (state_.is_equal_empty(app->arg(j))) {
                                state_.explain_empty(app->arg(j), exp);
                            }
                        }
                    }
                    return;
                }
            }
            for (size_t j = 0; j < lim; ++j) {
                if (state_.is_equal_empty(app->arg(j))) {
                    state_.explain_empty(app->arg(j), exp);
                }
            }
        };
        explain_empties(a, fa, full_a);
        explain_empties(b, fb, full_b);
    };

    Term* emp = state_.mk_empty_string();

    // Case 1: one flat form exhausted -> remaining components of the other must be empty!
    if (k == na || k == nb) {
        const FlatForm& longer = (k == na) ? fb : fa;
        CCAppTerm* lapp = longer.concat;
        std::vector<Literal> exp;
        collect_prefix_exp(exp, k, /*full_a=*/(k == na), /*full_b=*/(k == nb));

        std::vector<Term*> eqs;
        for (size_t j = k; j < longer.reps.size(); ++j) {
            CCTerm* rem = lapp->arg(longer.arg_indices[j]);
            std::vector<Literal> ne_exp;
            if (explain_nonempty(rem->flat_term(), ne_exp)) {
                append_unique_lits(exp, ne_exp);
                return state_.emit_conflict(exp);
            }
            eqs.push_back(state_.th().mk_eq(rem->flat_term(), emp));
        }
        if (!eqs.empty()) {
            state_.emit_lemma(exp, state_.th().mk_and(eqs));
            if (state_.has_conflict()) return state_.take_conflict();
        }
        return nullptr;
    }

    CCTerm* ca = a->arg(fa.arg_indices[k]);
    CCTerm* cb = b->arg(fb.arg_indices[k]);

    // Case 2: both have known constants -> check prefix/suffix compatibility!
    std::vector<Literal> ca_cexp, cb_cexp;
    Term* const_a = state_.explain_const_eqc(ca, ca_cexp);
    Term* const_b = state_.explain_const_eqc(cb, cb_cexp);
    if (const_a && const_b) {
        UString ua = from_utf8(const_a->as_const()->raw_string());
        UString ub = from_utf8(const_b->as_const()->raw_string());
        bool ok = is_rev ? (ua.ends_with(ub) || ub.ends_with(ua))
                         : (ua.starts_with(ub) || ub.starts_with(ua));
        if (!ok) {
            std::vector<Literal> exp;
            collect_prefix_exp(exp, k, false, false);
            append_unique_lits(exp, ca_cexp);
            append_unique_lits(exp, cb_cexp);
            return state_.emit_conflict(exp);
        }
    }

    // Case 3: final component on both sides -> must be equal!
    if (k + 1 == na && k + 1 == nb) {
        std::vector<Literal> exp;
        collect_prefix_exp(exp, k, true, true);
        if (state_.are_disequal(ca, cb)) {
            state_.explain_diseq(ca, cb, exp);
            return state_.emit_conflict(exp);
        }
        state_.emit_lemma(exp, state_.th().mk_eq(ca->flat_term(), cb->flat_term()));
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    // Case 4: equal lengths -> must be equal!
    std::vector<Literal> lexp;
    if (state_.are_len_equal(ca, cb, &lexp)) {
        std::vector<Literal> exp;
        collect_prefix_exp(exp, k, false, false);
        append_unique_lits(exp, lexp);
        if (state_.are_disequal(ca, cb)) {
            state_.explain_diseq(ca, cb, exp);
            return state_.emit_conflict(exp);
        }
        state_.emit_lemma(exp, state_.th().mk_eq(ca->flat_term(), cb->flat_term()));
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    return nullptr;
}

Clause* CoreSolver::check_flat_forms() {
    // (1) Constant containment conflict check
    for (CCTerm* rep : ordered_eqcs_) {
        Term* c = state_.get_const_eqc(rep);
        if (!c) continue;
        auto it = eqc_flat_forms_.find(rep);
        if (it == eqc_flat_forms_.end()) continue;
        std::string_view cutf8 = c->as_const()->raw_string();
        for (const FlatForm& ff : it->second) {
            std::vector<Term*> comp_terms;
            comp_terms.reserve(ff.reps.size());
            for (size_t idx : ff.arg_indices) {
                comp_terms.push_back(ff.concat->arg(idx)->flat_term());
            }
            if (!can_constant_contain_list(cutf8, comp_terms)) {
                std::vector<Literal> exp;
                state_.explain_const_eqc(ff.concat, exp);
                for (size_t idx : ff.arg_indices) {
                    CCTerm* arg = ff.concat->arg(idx);
                    if (state_.get_const_eqc(arg)) {
                        state_.explain_const_eqc(arg, exp);
                    }
                }
                return state_.emit_conflict(exp);
            }
        }
    }

    // (2) Forward & backward single-level scan on deduplicated pairs of flat forms per EQC.
    for (CCTerm* rep : ordered_eqcs_) {
        auto it = eqc_flat_forms_.find(rep);
        if (it == eqc_flat_forms_.end() || it->second.size() <= 1) continue;
        auto& ffs = it->second;
        // Deduplicate flat forms with identical component-rep sequences so multi-alias EQCs
        // (e.g. 20+ identical `(str.++ "__utmb=" x)` aliases) do not trigger O(M^2) redundant scans.
        std::vector<size_t> uniq;
        uniq.reserve(ffs.size());
        for (size_t i = 0; i < ffs.size(); ++i) {
            bool dup = false;
            for (size_t u : uniq) {
                if (ffs[u].reps == ffs[i].reps) { dup = true; break; }
            }
            if (!dup) uniq.push_back(i);
        }
        if (uniq.size() <= 1) continue;
        for (size_t ui = 0; ui + 1 < uniq.size(); ++ui) {
            for (size_t uj = ui + 1; uj < uniq.size(); ++uj) {
                FlatForm& fi = ffs[uniq[ui]];
                FlatForm& fj = ffs[uniq[uj]];
                if (Clause* c = check_flat_form_pair(rep, fi, fj, false)) return c;
                if (state_.has_conflict()) return state_.take_conflict();
                if (state_.sent_lemma()) return nullptr;

                std::reverse(fi.reps.begin(), fi.reps.end());
                std::reverse(fi.arg_indices.begin(), fi.arg_indices.end());
                std::reverse(fj.reps.begin(), fj.reps.end());
                std::reverse(fj.arg_indices.begin(), fj.arg_indices.end());
                Clause* cr = check_flat_form_pair(rep, fi, fj, true);
                std::reverse(fi.reps.begin(), fi.reps.end());
                std::reverse(fi.arg_indices.begin(), fi.arg_indices.end());
                std::reverse(fj.reps.begin(), fj.reps.end());
                std::reverse(fj.arg_indices.begin(), fj.arg_indices.end());
                if (cr) return cr;
                if (state_.has_conflict()) return state_.take_conflict();
                if (state_.sent_lemma()) return nullptr;
            }
        }
    }
    return nullptr;
}

// ============================================================================
// Step 3: NormalForm Unification (Prop + Split)
// ============================================================================

Clause* CoreSolver::process_normal_forms_pair(NormalForm& nfi, NormalForm& nfj,
                                              size_t& index, bool is_rev, size_t rproc,
                                              std::vector<Literal>& matched_exp,
                                              const std::vector<Literal>& rev_matched_exp,
                                              bool& out_equal) {
    out_equal = false;
    Term* emp = state_.mk_empty_string();

    auto collect_prefix_exp = [&](int idx_i, int idx_j, std::vector<Literal>& out) {
        nfi.get_explanation(idx_i, out);
        nfj.get_explanation(idx_j, out);
        if (nfi.base && nfj.base && nfi.base != nfj.base) {
            state_.explain_eq(nfi.base, nfj.base, out);
        }
        append_unique_lits(out, matched_exp);
        if (idx_i < 0 || idx_j < 0) {
            append_unique_lits(out, rev_matched_exp);
        }
    };

    while (true) {
        const size_t len_i = nfi.components.size() - rproc;
        const size_t len_j = nfj.components.size() - rproc;
        const bool lhs_done = (index == len_i);
        const bool rhs_done = (index == len_j);

        if (lhs_done && rhs_done) {
            out_equal = true;
            return nullptr;
        }
        if (lhs_done || rhs_done) {
            NormalForm& longer = lhs_done ? nfj : nfi;
            const size_t end_k = lhs_done ? len_j : len_i;
            std::vector<Literal> exp;
            collect_prefix_exp(-1, -1, exp);

            std::vector<Term*> eqs;
            for (size_t k = index; k < end_k; ++k) {
                Term* rem = longer.components[k];
                std::vector<Literal> ne_exp;
                if (explain_nonempty(rem, ne_exp)) {
                    append_unique_lits(exp, ne_exp);
                    return state_.emit_conflict(exp);
                }
                eqs.push_back(state_.th().mk_eq(rem, emp));
            }
            if (!eqs.empty()) {
                state_.emit_lemma(exp, state_.th().mk_and(eqs));
                if (state_.has_conflict()) return state_.take_conflict();
            }
            return nullptr;
        }

        Term* x = nfi.components[index];
        Term* y = nfj.components[index];
        if (x == y || state_.are_equal(x, y)) {
            if (x != y) {
                state_.explain_eq(x, y, matched_exp);
            }
            ++index;
            continue;
        }

        const bool x_const = StringState::is_string_const(x);
        const bool y_const = StringState::is_string_const(y);
        CCTerm* cx = x_const ? nullptr : state_.cc().get_cc_term(x);
        CCTerm* cy = y_const ? nullptr : state_.cc().get_cc_term(y);

        // Simple Case A: Both constants -> compare prefix/suffix and split longer constant!
        if (x_const && y_const) {
            UString ux = from_utf8(x->as_const()->raw_string());
            UString uy = from_utf8(y->as_const()->raw_string());
            const size_t lx = ux.size();
            const size_t ly = uy.size();
            const size_t mn = std::min(lx, ly);
            bool match = true;
            if (!is_rev) {
                for (size_t p = 0; p < mn; ++p) {
                    if (ux[p] != uy[p]) { match = false; break; }
                }
            } else {
                for (size_t p = 0; p < mn; ++p) {
                    if (ux[lx - 1 - p] != uy[ly - 1 - p]) { match = false; break; }
                }
            }
            if (!match) {
                std::vector<Literal> exp;
                collect_prefix_exp(static_cast<int>(index), static_cast<int>(index), exp);
                return state_.emit_conflict(exp);
            }
            if (lx == ly) {
                ++index;
                continue;
            }
            const bool x_shorter = lx < ly;
            NormalForm& nfl = x_shorter ? nfj : nfi;
            const UString& ul = x_shorter ? uy : ux;
            Term* short_t = x_shorter ? x : y;
            UString rem_u = is_rev ? ul.prefix(ul.size() - mn) : ul.substr(mn, ul.size() - mn);
            Term* rem_t = state_.mk_string_const_utf8(rem_u.to_utf8());
            nfl.split_constant(index, short_t, rem_t);
            ++index;
            continue;
        }

        // Simple Case B: Provably equal lengths -> unify x = y!
        std::vector<Literal> lexp;
        bool len_eq = false;
        if (cx && cy) {
            len_eq = state_.are_len_equal(cx, cy, &lexp);
        } else if (cx && y_const) {
            LenBounds bx = state_.get_len_bounds(cx);
            BigInt ly(static_cast<int64_t>(StringState::utf8_codepoint_len(y->as_const()->raw_string())));
            if (bx.has_lb && bx.has_ub && bx.lb == ly && bx.ub == ly) {
                len_eq = true;
                append_unique_lits(lexp, bx.lb_reasons);
                append_unique_lits(lexp, bx.ub_reasons);
            }
        } else if (cy && x_const) {
            LenBounds by = state_.get_len_bounds(cy);
            BigInt lx(static_cast<int64_t>(StringState::utf8_codepoint_len(x->as_const()->raw_string())));
            if (by.has_lb && by.has_ub && by.lb == lx && by.ub == lx) {
                len_eq = true;
                append_unique_lits(lexp, by.lb_reasons);
                append_unique_lits(lexp, by.ub_reasons);
            }
        }
        if (len_eq) {
            std::vector<Literal> exp;
            collect_prefix_exp(static_cast<int>(index), static_cast<int>(index), exp);
            append_unique_lits(exp, lexp);
            if (state_.are_disequal(x, y)) {
                state_.explain_diseq(x, y, exp);
                return state_.emit_conflict(exp);
            }
            state_.emit_lemma(exp, state_.th().mk_eq(x, y));
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }

        // Simple Case C: Endpoint equality (last non-constant component on either side)
        if ((!x_const && index + 1 == len_i) || (!y_const && index + 1 == len_j)) {
            std::vector<Term*> rem_i, rem_j;
            for (size_t k = index; k < len_i; ++k) {
                if (is_rev) rem_i.insert(rem_i.begin(), nfi.components[k]);
                else rem_i.push_back(nfi.components[k]);
            }
            for (size_t k = index; k < len_j; ++k) {
                if (is_rev) rem_j.insert(rem_j.begin(), nfj.components[k]);
                else rem_j.push_back(nfj.components[k]);
            }
            Term* ti = state_.mk_concat(rem_i);
            Term* tj = state_.mk_concat(rem_j);
            if (ti == tj || state_.are_equal(ti, tj)) {
                out_equal = true;
                return nullptr;
            }
            std::vector<Literal> exp;
            collect_prefix_exp(-1, -1, exp);
            if (state_.are_disequal(ti, tj)) {
                state_.explain_diseq(ti, tj, exp);
                return state_.emit_conflict(exp);
            }
            state_.emit_lemma(exp, state_.th().mk_eq(ti, tj));
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }

        // ---- Non-simple cases: check looping/conjugacy conflicts & queue splits ----

        // Check for conjugate/looping equation `c ++ X ++ A = X ++ B` (forward) or
        // `A ++ X ++ c = B ++ X` (reverse), including 2-component `t ++ X = X ++ s`.
        {
            auto check_loop_side = [&](const NormalForm& a_nf, const NormalForm& b_nf,
                                       size_t a_len, size_t b_len) -> Clause* {
                Term* v = b_nf.components[index];
                if (StringState::is_string_const(v)) return nullptr;
                int lp = -1;
                for (size_t k = index + 1; k < a_len; ++k) {
                    if (a_nf.components[k] == v || state_.are_equal(a_nf.components[k], v)) {
                        lp = static_cast<int>(k);
                        break;
                    }
                }
                if (lp < 0) return nullptr;

                // Record as looping equation for ParikhRefuter!
                {
                    WordEquation weq;
                    weq.lhs.assign(a_nf.components.begin() + static_cast<ptrdiff_t>(index),
                                   a_nf.components.begin() + static_cast<ptrdiff_t>(a_len));
                    weq.rhs.assign(b_nf.components.begin() + static_cast<ptrdiff_t>(index),
                                   b_nf.components.begin() + static_cast<ptrdiff_t>(b_len));
                    if (is_rev) {
                        std::reverse(weq.lhs.begin(), weq.lhs.end());
                        std::reverse(weq.rhs.begin(), weq.rhs.end());
                    }
                    collect_prefix_exp(-1, -1, weq.exp);
                    weq.is_looping = true;
                    state_.record_hard_equation(std::move(weq));
                }

                // Exact Lyndon-Schutzenberger conflict & reduction for `c ++ X ++ A = X ++ B`
                // (or in reverse: `A ++ X ++ c = B ++ X`) when `c` is a non-empty constant
                // immediately adjacent to `X` (`lp == index + 1`).
                if (static_cast<size_t>(lp) == index + 1 &&
                    StringState::is_string_const(a_nf.components[index])) {
                    UString uc = from_utf8(a_nf.components[index]->as_const()->raw_string());
                    if (uc.empty()) return nullptr;

                    const size_t rem_a_sz = a_len - (index + 2);
                    const size_t rem_b_sz = b_len - (index + 1);

                    auto build_loop_exp = [&]() {
                        std::vector<Literal> exp;
                        collect_prefix_exp(-1, -1, exp);
                        if (a_nf.components[lp] != v) state_.explain_eq(a_nf.components[lp], v, exp);
                        return exp;
                    };

                    // If rem_b is empty, |c| + |X| + |A| > |X| => immediate conflict!
                    if (rem_b_sz == 0) {
                        return state_.emit_conflict(build_loop_exp());
                    }

                    // Primitive root p of uc (uc = p^k, |p| = d)
                    size_t d = uc.size();
                    for (size_t cand_d = 1; cand_d <= uc.size() / 2; ++cand_d) {
                        if (uc.size() % cand_d != 0) continue;
                        bool ok_p = true;
                        for (size_t j = cand_d; j < uc.size(); ++j) {
                            if (uc[j] != uc[j % cand_d]) { ok_p = false; break; }
                        }
                        if (ok_p) { d = cand_d; break; }
                    }
                    const UString p = uc.prefix(d);
                    const size_t k_rep = uc.size() / d;

                    // Special fast 2-component case: `t ++ X = X ++ s` (or `X ++ t = s ++ X`).
                    if (rem_a_sz == 0 && rem_b_sz == 1 &&
                        StringState::is_string_const(b_nf.components[index + 1])) {
                        UString us = from_utf8(b_nf.components[index + 1]->as_const()->raw_string());
                        if (uc.size() != us.size()) {
                            return state_.emit_conflict(build_loop_exp());
                        }
                        UString ut_fwd = is_rev ? us : uc;
                        UString us_fwd = is_rev ? uc : us;
                        UString tt = ut_fwd + ut_fwd;
                        if (!tt.contains(us_fwd)) {
                            return state_.emit_conflict(build_loop_exp());
                        }
                        // Primitive root of ut_fwd
                        size_t df = ut_fwd.size();
                        for (size_t cand_d = 1; cand_d <= ut_fwd.size() / 2; ++cand_d) {
                            if (ut_fwd.size() % cand_d != 0) continue;
                            bool ok_p = true;
                            for (size_t j = cand_d; j < ut_fwd.size(); ++j) {
                                if (ut_fwd[j] != ut_fwd[j % cand_d]) { ok_p = false; break; }
                            }
                            if (ok_p) { df = cand_d; break; }
                        }
                        UString pf = ut_fwd.prefix(df);
                        size_t rot = df;
                        for (size_t r = 0; r < df; ++r) {
                            bool ok_r = true;
                            for (size_t j = 0; j < us_fwd.size(); ++j) {
                                if (us_fwd[j] != pf[(j + r) % df]) { ok_r = false; break; }
                            }
                            if (ok_r) { rot = r; break; }
                        }
                        if (rot < df) {
                            UString q = pf.substr(rot, df - rot) + pf.prefix(rot);
                            Term* q_to_re_arg[1] = {state_.mk_string_const_utf8(q.to_utf8())};
                            Term* q_re = state_.th().term(smtlib::STR_TO_RE, q_to_re_arg);
                            Term* q_star_arg[1] = {q_re};
                            Term* reg = state_.th().term(smtlib::RE_STAR, q_star_arg);
                            if (rot > 0) {
                                UString u = pf.prefix(rot);
                                Term* u_to_re_arg[1] = {state_.mk_string_const_utf8(u.to_utf8())};
                                Term* u_re = state_.th().term(smtlib::STR_TO_RE, u_to_re_arg);
                                Term* cat_args[2] = {u_re, reg};
                                reg = state_.th().term(smtlib::RE_CONCAT, cat_args);
                            }
                            Term* in_re = state_.mk_in_re(v, reg);
                            CCTerm* in_re_cc = state_.cc().get_cc_term(in_re);
                            if (in_re_cc && in_re_cc->rep() == state_.cc().true_cc()->rep()) {
                                out_equal = true;
                                return nullptr;
                            }
                            std::vector<Literal> exp = build_loop_exp();
                            if (in_re_cc && in_re_cc->rep() == state_.cc().false_cc()->rep()) {
                                state_.explain_eq(in_re_cc, state_.cc().false_cc(), exp);
                                return state_.emit_conflict(exp);
                            }
                            if (state_.emit_lemma(exp, in_re, /*is_split=*/false)) {
                                return state_.has_conflict() ? state_.take_conflict() : nullptr;
                            }
                            if (CCTerm* in_re_cc2 = state_.cc().get_cc_term(in_re);
                                in_re_cc2 && in_re_cc2->rep() == state_.cc().true_cc()->rep()) {
                                out_equal = true;
                                return nullptr;
                            }
                            return nullptr;
                        }
                    }

                    // General case: `c ++ X ++ A = X ++ B` (forward) or `A ++ X ++ c = B ++ X` (reverse).
                    // Exact IFF characterization over rotations r in [0, d):
                    //   Forward: X in p[0..r) ++ q_r*  /\  q_r^k ++ A == B,  where q_r = p[r..d) ++ p[0..r).
                    //   Reverse: X in p[d-r..d) ++ p*  /\  A ++ q_r^k == B,  where q_r = p[d-r..d) ++ p[0..d-r).
                    if (d <= 64) {
                        const bool has_const_b0 = StringState::is_string_const(b_nf.components[index + 1]);
                        const UString ub0 = has_const_b0
                            ? from_utf8(b_nf.components[index + 1]->as_const()->raw_string())
                            : UString{};
                        const bool has_const_a0 = (rem_a_sz > 0) &&
                            StringState::is_string_const(a_nf.components[index + 2]);
                        const UString ua0 = has_const_a0
                            ? from_utf8(a_nf.components[index + 2]->as_const()->raw_string())
                            : UString{};

                        // Check if rem_a and rem_b are entirely constant for exact filtering.
                        bool all_const_rem = has_const_b0;
                        UString rem_a_full, rem_b_full;
                        if (all_const_rem) {
                            for (size_t i = index + 2; i < a_len; ++i) {
                                if (!StringState::is_string_const(a_nf.components[i])) {
                                    all_const_rem = false;
                                    break;
                                }
                            }
                        }
                        if (all_const_rem) {
                            for (size_t i = index + 1; i < b_len; ++i) {
                                if (!StringState::is_string_const(b_nf.components[i])) {
                                    all_const_rem = false;
                                    break;
                                }
                            }
                        }
                        if (all_const_rem) {
                            if (!is_rev) {
                                for (size_t i = index + 2; i < a_len; ++i)
                                    rem_a_full.append(from_utf8(a_nf.components[i]->as_const()->raw_string()));
                                for (size_t i = index + 1; i < b_len; ++i)
                                    rem_b_full.append(from_utf8(b_nf.components[i]->as_const()->raw_string()));
                            } else {
                                for (size_t i = a_len; i-- > index + 2;)
                                    rem_a_full.append(from_utf8(a_nf.components[i]->as_const()->raw_string()));
                                for (size_t i = b_len; i-- > index + 1;)
                                    rem_b_full.append(from_utf8(b_nf.components[i]->as_const()->raw_string()));
                            }
                        }

                        struct LoopRot {
                            size_t r;
                            UString u;
                            UString q_star;
                            UString rot_word;
                        };
                        std::vector<LoopRot> surviving;
                        for (size_t r = 0; r < d; ++r) {
                            UString u, q_rot, q_star;
                            if (!is_rev) {
                                u = p.prefix(r);
                                q_rot = p.substr(r, d - r) + u;
                                q_star = q_rot;
                            } else {
                                u = p.substr(d - r, r);
                                q_rot = u + p.prefix(d - r);
                                q_star = p;
                            }
                            UString rot_word;
                            for (size_t rep_i = 0; rep_i < k_rep; ++rep_i) rot_word.append(q_rot);

                            if (all_const_rem) {
                                UString lhs_full = is_rev ? (rem_a_full + rot_word) : (rot_word + rem_a_full);
                                if (!(lhs_full == rem_b_full)) continue;
                            } else if (has_const_b0) {
                                UString lhs_edge = rot_word;
                                if (has_const_a0) {
                                    lhs_edge = is_rev ? (ua0 + rot_word) : (rot_word + ua0);
                                }
                                bool compat = is_rev
                                    ? (lhs_edge.ends_with(ub0) || ub0.ends_with(lhs_edge))
                                    : (lhs_edge.starts_with(ub0) || ub0.starts_with(lhs_edge));
                                if (!compat) continue;
                            }
                            surviving.push_back(LoopRot{r, std::move(u), std::move(q_star), std::move(rot_word)});
                        }

                        if (surviving.empty()) {
                            return state_.emit_conflict(build_loop_exp());
                        }

                        if (surviving.size() <= 8) {
                            std::vector<Term*> disjuncts;
                            disjuncts.reserve(surviving.size());
                            for (const auto& lr : surviving) {
                                Term* qs_arg[1] = {state_.mk_string_const_utf8(lr.q_star.to_utf8())};
                                Term* qs_re = state_.th().term(smtlib::STR_TO_RE, qs_arg);
                                Term* star_arg[1] = {qs_re};
                                Term* reg = state_.th().term(smtlib::RE_STAR, star_arg);
                                if (!lr.u.empty()) {
                                    Term* u_arg[1] = {state_.mk_string_const_utf8(lr.u.to_utf8())};
                                    Term* u_re = state_.th().term(smtlib::STR_TO_RE, u_arg);
                                    Term* cat_args[2] = {u_re, reg};
                                    reg = state_.th().term(smtlib::RE_CONCAT, cat_args);
                                }
                                Term* in_re = state_.mk_in_re(v, reg);

                                std::vector<Term*> lhs_parts, rhs_parts;
                                Term* rot_t = state_.mk_string_const_utf8(lr.rot_word.to_utf8());
                                if (!is_rev) {
                                    lhs_parts.push_back(rot_t);
                                    for (size_t i = index + 2; i < a_len; ++i) lhs_parts.push_back(a_nf.components[i]);
                                    for (size_t i = index + 1; i < b_len; ++i) rhs_parts.push_back(b_nf.components[i]);
                                } else {
                                    for (size_t i = a_len; i-- > index + 2;) lhs_parts.push_back(a_nf.components[i]);
                                    lhs_parts.push_back(rot_t);
                                    for (size_t i = b_len; i-- > index + 1;) rhs_parts.push_back(b_nf.components[i]);
                                }
                                Term* lhs_r = state_.mk_concat(lhs_parts);
                                Term* rhs_r = state_.mk_concat(rhs_parts);

                                CCTerm* in_re_cc = state_.cc().get_cc_term(in_re);
                                bool in_re_true = in_re_cc && in_re_cc->rep() == state_.cc().true_cc()->rep();
                                if (!in_re_true) {
                                    Literal l = state_.clausifier().find_literal(in_re);
                                    if (!l.is_null() && state_.engine().is_true(l)) in_re_true = true;
                                }
                                bool eq_true = (lhs_r == rhs_r) || state_.are_equal(lhs_r, rhs_r);
                                if (in_re_true && eq_true) {
                                    out_equal = true;
                                    return nullptr;
                                }
                                Term* d_term = (lhs_r == rhs_r)
                                    ? in_re
                                    : state_.th().mk_and(in_re, state_.th().mk_eq(lhs_r, rhs_r));
                                disjuncts.push_back(d_term);
                            }

                            Term* concl = (disjuncts.size() == 1)
                                ? disjuncts[0]
                                : state_.th().mk_or(disjuncts);
                            std::vector<Literal> exp = build_loop_exp();
                            if (state_.emit_lemma(exp, concl, /*is_split=*/disjuncts.size() > 1)) {
                                return state_.has_conflict() ? state_.take_conflict() : nullptr;
                            }
                        }
                    }
                }
                return nullptr;
            };
            if (Clause* c = check_loop_side(nfi, nfj, len_i, len_j)) return c;
            if (out_equal) return nullptr;
            if (Clause* c = check_loop_side(nfj, nfi, len_j, len_i)) return c;
            if (out_equal) return nullptr;
        }

        // Check ancestor loop or high split count -> feed ParikhRefuter!
        if (cx && cy) {
            bool anc_loop = state_.is_skolem_ancestor(cx, cy) || state_.is_skolem_ancestor(cy, cx) ||
                            state_.skolem_depth(cx) >= 4 || state_.skolem_depth(cy) >= 4;
            uint32_t sc = 0;
            if (nfi.base && nfj.base) {
                auto it = pair_split_counts_.find(unordered_pair_u64(nfi.base->id(), nfj.base->id()));
                if (it != pair_split_counts_.end()) sc = it->second;
            }
            if (anc_loop || sc >= 3) {
                WordEquation weq;
                weq.lhs.assign(nfi.components.begin() + static_cast<ptrdiff_t>(index),
                               nfi.components.begin() + static_cast<ptrdiff_t>(len_i));
                weq.rhs.assign(nfj.components.begin() + static_cast<ptrdiff_t>(index),
                               nfj.components.begin() + static_cast<ptrdiff_t>(len_j));
                if (is_rev) {
                    std::reverse(weq.lhs.begin(), weq.lhs.end());
                    std::reverse(weq.rhs.begin(), weq.rhs.end());
                }
                collect_prefix_exp(-1, -1, weq.exp);
                weq.split_count = sc;
                weq.is_looping = anc_loop;
                state_.record_hard_equation(std::move(weq));
            }
        }

        // Fast O(N) Parikh character-histogram refutation for balanced or variable-dominated
        // word equations (e.g. Kepler `x2 ++ "abbcd" ++ x3 = x3 ++ "cbbaa" ++ x2`):
        //   - If count(v, LHS) >= count(v, RHS) for all vars v, then for every char ch,
        //     const_count(ch, LHS) <= const_count(ch, RHS) must hold!
        //   - Symmetrically if count(v, RHS) >= count(v, LHS) for all vars v.
        //   - When both hold (balanced variable multiset), character histograms must match!
        {
            std::unordered_map<CCTerm*, int64_t> var_diff;
            std::unordered_map<CCTerm*, std::vector<Term*>> rep_terms;
            std::unordered_map<uint32_t, int64_t> char_diff;
            bool ok_parikh = true;
            for (size_t k = index; k < len_i; ++k) {
                Term* tk = nfi.components[k];
                if (StringState::is_string_const(tk)) {
                    for (uint32_t cp : from_utf8(tk->as_const()->raw_string())) ++char_diff[cp];
                } else if (CCTerm* ctk = state_.cc().get_cc_term(tk)) {
                    CCTerm* r = ctk->rep();
                    ++var_diff[r];
                    rep_terms[r].push_back(tk);
                } else {
                    ok_parikh = false;
                    break;
                }
            }
            if (ok_parikh) {
                for (size_t k = index; k < len_j; ++k) {
                    Term* tk = nfj.components[k];
                    if (StringState::is_string_const(tk)) {
                        for (uint32_t cp : from_utf8(tk->as_const()->raw_string())) --char_diff[cp];
                    } else if (CCTerm* ctk = state_.cc().get_cc_term(tk)) {
                        CCTerm* r = ctk->rep();
                        --var_diff[r];
                        rep_terms[r].push_back(tk);
                    } else {
                        ok_parikh = false;
                        break;
                    }
                }
            }
            if (ok_parikh) {
                bool lhs_dom = true;
                bool rhs_dom = true;
                for (const auto& [r, d] : var_diff) {
                    if (d < 0) lhs_dom = false;
                    if (d > 0) rhs_dom = false;
                }
                bool char_conflict = false;
                if (lhs_dom) {
                    for (const auto& [cp, d] : char_diff) {
                        if (d > 0) { char_conflict = true; break; }
                    }
                }
                if (!char_conflict && rhs_dom) {
                    for (const auto& [cp, d] : char_diff) {
                        if (d < 0) { char_conflict = true; break; }
                    }
                }
                if (char_conflict) {
                    std::vector<Literal> exp;
                    collect_prefix_exp(-1, -1, exp);
                    for (const auto& [r, terms] : rep_terms) {
                        if (terms.size() >= 2) {
                            Term* base_t = terms[0];
                            for (size_t t = 1; t < terms.size(); ++t) {
                                if (terms[t] != base_t) state_.explain_eq(base_t, terms[t], exp);
                            }
                        }
                    }
                    return state_.emit_conflict(exp);
                }
            }
        }

        // Multi-component equal-length prefix split (tautological multiset + constant length match):
        // Pass 1 (zero new terms): scan prefixes up to length 16 for an instant Parikh
        // character-histogram conflict (e.g. Kepler `x2 "ba" x1 "dcca" x3` vs `"ab" x2 x3 "abdc" x1`).
        // Pass 2: emit `(= ti tj)` for the first non-equal matched prefix up to length 8.
        if (index + 1 < len_i && index + 1 < len_j) {
            const size_t max_scan_i = std::min<size_t>(16, len_i - index);
            const size_t max_scan_j = std::min<size_t>(16, len_j - index);
            auto cmp_rep = [](const std::pair<CCTerm*, Term*>& a, const std::pair<CCTerm*, Term*>& b) {
                return a.first->id() < b.first->id();
            };
            for (size_t pi = 1; pi <= max_scan_i; ++pi) {
                for (size_t pj = 1; pj <= max_scan_j; ++pj) {
                    if (pi == 1 && pj == 1) continue;
                    if (index + pi == len_i && index + pj == len_j) continue;
                    size_t const_i = 0, const_j = 0;
                    std::vector<std::pair<CCTerm*, Term*>> vars_i, vars_j;
                    bool ok_side = true;
                    for (size_t k = 0; k < pi; ++k) {
                        Term* tk = nfi.components[index + k];
                        if (StringState::is_string_const(tk)) {
                            const_i += StringState::utf8_codepoint_len(tk->as_const()->raw_string());
                        } else if (CCTerm* ctk = state_.cc().get_cc_term(tk)) {
                            vars_i.emplace_back(ctk->rep(), tk);
                        } else {
                            ok_side = false;
                            break;
                        }
                    }
                    if (!ok_side) continue;
                    for (size_t k = 0; k < pj; ++k) {
                        Term* tk = nfj.components[index + k];
                        if (StringState::is_string_const(tk)) {
                            const_j += StringState::utf8_codepoint_len(tk->as_const()->raw_string());
                        } else if (CCTerm* ctk = state_.cc().get_cc_term(tk)) {
                            vars_j.emplace_back(ctk->rep(), tk);
                        } else {
                            ok_side = false;
                            break;
                        }
                    }
                    if (!ok_side || const_i != const_j || vars_i.size() != vars_j.size()) continue;
                    std::sort(vars_i.begin(), vars_i.end(), cmp_rep);
                    std::sort(vars_j.begin(), vars_j.end(), cmp_rep);
                    bool same_multiset = true;
                    for (size_t k = 0; k < vars_i.size(); ++k) {
                        if (vars_i[k].first != vars_j[k].first) { same_multiset = false; break; }
                    }
                    if (!same_multiset) continue;

                    std::unordered_map<uint32_t, int64_t> pref_chars;
                    for (size_t k = 0; k < pi; ++k) {
                        Term* tk = nfi.components[index + k];
                        if (StringState::is_string_const(tk)) {
                            for (uint32_t cp : from_utf8(tk->as_const()->raw_string())) ++pref_chars[cp];
                        }
                    }
                    for (size_t k = 0; k < pj; ++k) {
                        Term* tk = nfj.components[index + k];
                        if (StringState::is_string_const(tk)) {
                            for (uint32_t cp : from_utf8(tk->as_const()->raw_string())) --pref_chars[cp];
                        }
                    }
                    bool pref_conflict = false;
                    for (const auto& [cp, d] : pref_chars) {
                        if (d != 0) { pref_conflict = true; break; }
                    }
                    if (pref_conflict) {
                        std::vector<Literal> exp;
                        collect_prefix_exp(static_cast<int>(index + pi - 1),
                                           static_cast<int>(index + pj - 1), exp);
                        for (size_t k = 0; k < vars_i.size(); ++k) {
                            if (vars_i[k].second != vars_j[k].second) {
                                state_.explain_eq(vars_i[k].second, vars_j[k].second, exp);
                            }
                        }
                        return state_.emit_conflict(exp);
                    }
                }
            }

            const size_t max_pi = std::min<size_t>(8, len_i - index);
            const size_t max_pj = std::min<size_t>(8, len_j - index);
            bool emitted_prefix_split = false;
            for (size_t pi = 1; pi <= max_pi && !emitted_prefix_split; ++pi) {
                for (size_t pj = 1; pj <= max_pj && !emitted_prefix_split; ++pj) {
                    if (pi == 1 && pj == 1) continue;
                    if (index + pi == len_i && index + pj == len_j) continue;
                    size_t const_i = 0, const_j = 0;
                    std::vector<std::pair<CCTerm*, Term*>> vars_i, vars_j;
                    bool ok_side = true;
                    for (size_t k = 0; k < pi; ++k) {
                        Term* tk = nfi.components[index + k];
                        if (StringState::is_string_const(tk)) {
                            const_i += StringState::utf8_codepoint_len(tk->as_const()->raw_string());
                        } else if (CCTerm* ctk = state_.cc().get_cc_term(tk)) {
                            vars_i.emplace_back(ctk->rep(), tk);
                        } else {
                            ok_side = false;
                            break;
                        }
                    }
                    if (!ok_side) continue;
                    for (size_t k = 0; k < pj; ++k) {
                        Term* tk = nfj.components[index + k];
                        if (StringState::is_string_const(tk)) {
                            const_j += StringState::utf8_codepoint_len(tk->as_const()->raw_string());
                        } else if (CCTerm* ctk = state_.cc().get_cc_term(tk)) {
                            vars_j.emplace_back(ctk->rep(), tk);
                        } else {
                            ok_side = false;
                            break;
                        }
                    }
                    if (!ok_side || const_i != const_j || vars_i.size() != vars_j.size()) continue;
                    std::sort(vars_i.begin(), vars_i.end(), cmp_rep);
                    std::sort(vars_j.begin(), vars_j.end(), cmp_rep);
                    bool same_multiset = true;
                    for (size_t k = 0; k < vars_i.size(); ++k) {
                        if (vars_i[k].first != vars_j[k].first) { same_multiset = false; break; }
                    }
                    if (!same_multiset) continue;

                    std::vector<Term*> pref_i, pref_j;
                    pref_i.reserve(pi);
                    pref_j.reserve(pj);
                    for (size_t k = 0; k < pi; ++k) {
                        if (is_rev) pref_i.insert(pref_i.begin(), nfi.components[index + k]);
                        else pref_i.push_back(nfi.components[index + k]);
                    }
                    for (size_t k = 0; k < pj; ++k) {
                        if (is_rev) pref_j.insert(pref_j.begin(), nfj.components[index + k]);
                        else pref_j.push_back(nfj.components[index + k]);
                    }
                    Term* ti = state_.mk_concat(pref_i);
                    Term* tj = state_.mk_concat(pref_j);
                    if (ti == tj || state_.are_equal(ti, tj)) continue;

                    std::vector<Literal> exp;
                    collect_prefix_exp(static_cast<int>(index + pi - 1),
                                       static_cast<int>(index + pj - 1), exp);
                    for (size_t k = 0; k < vars_i.size(); ++k) {
                        if (vars_i[k].second != vars_j[k].second) {
                            state_.explain_eq(vars_i[k].second, vars_j[k].second, exp);
                        }
                    }
                    if (state_.are_disequal(ti, tj)) {
                        state_.explain_diseq(ti, tj, exp);
                        return state_.emit_conflict(exp);
                    }
                    if (state_.emit_lemma(exp, state_.th().mk_eq(ti, tj), /*is_split=*/false)) {
                        if (state_.has_conflict()) return state_.take_conflict();
                        return nullptr;
                    }
                    emitted_prefix_split = true;
                }
            }
        }

        // Non-simple Case 1: Two non-constants whose lengths are neither equal nor disequal -> split on len(x) = len(y)!
        if (!x_const && !y_const && cx && cy && !state_.are_len_disequal(cx, cy)) {
            Term* lx = state_.mk_len(x);
            Term* ly = state_.mk_len(y);
            Term* leq = state_.th().mk_eq(lx, ly);
            SplitCandidate cand;
            cand.kind = SplitKind::LEN_SPLIT;
            cand.index = static_cast<uint32_t>(index);
            cand.is_rev = is_rev;
            cand.concl = state_.th().mk_or(leq, state_.th().mk_not(leq));
            pending_splits_.push_back(std::move(cand));
            return nullptr;
        }

        // Non-simple Case 2: One constant `c` vs one non-constant `v`
        if (x_const || y_const) {
            Term* c = x_const ? x : y;
            Term* v = x_const ? y : x;
            CCTerm* cv = x_const ? cy : cx;

            std::vector<Literal> ne_exp;
            if (!explain_nonempty(v, ne_exp)) {
                Term* eq_emp = state_.th().mk_eq(v, emp);
                SplitCandidate cand;
                cand.kind = SplitKind::EMP_SPLIT;
                cand.index = static_cast<uint32_t>(index);
                cand.is_rev = is_rev;
                cand.concl = state_.th().mk_or(eq_emp, state_.th().mk_not(eq_emp));
                pending_splits_.push_back(std::move(cand));
                return nullptr;
            }

            // v != "" is provable: first (or last if is_rev) character of v MUST match c!
            // 1. If LinAr bounds prove len(v) >= k (k >= 2), consume min(k, |c|) chars in one step!
            // 2. cvc5 STRINGS_SSPLIT_CST_PROP: if `v` is immediately followed by a constant
            //    `c_next` in its normal form, jump past ALL leading (or trailing) characters of
            //    `c` that cannot overlap `c_next` in a single step!
            UString uc = from_utf8(c->as_const()->raw_string());
            assert(!uc.empty());
            LenBounds bv = cv ? state_.get_len_bounds(cv) : LenBounds{};
            size_t lb_jump = 1;
            if (uc.size() >= 2 && bv.has_lb && bv.lb >= BigInt(2)) {
                lb_jump = bv.lb >= BigInt(static_cast<int64_t>(uc.size()))
                              ? uc.size()
                              : static_cast<size_t>(bv.lb.to_u64());
            }
            size_t overlap_jump = 1;
            if (lb_jump < uc.size() && uc.size() >= 2) {
                const NormalForm& nfv = x_const ? nfj : nfi;
                const size_t len_v = x_const ? len_j : len_i;
                if (index + 1 < len_v && StringState::is_string_const(nfv.components[index + 1])) {
                    UString unext = from_utf8(nfv.components[index + 1]->as_const()->raw_string());
                    if (!unext.empty()) {
                        size_t pos = uc.size();
                        for (size_t p = 1; p < uc.size(); ++p) {
                            if (!is_rev) {
                                UString rem = uc.substr(p, uc.size() - p);
                                if (rem.starts_with(unext) || unext.starts_with(rem)) {
                                    pos = p;
                                    break;
                                }
                            } else {
                                UString rem = uc.prefix(uc.size() - p);
                                if (rem.ends_with(unext) || unext.ends_with(rem)) {
                                    pos = p;
                                    break;
                                }
                            }
                        }
                        if (pos > 1) {
                            overlap_jump = pos;
                        }
                    }
                }
            }
            const bool used_lb_prop = (lb_jump > 1 && lb_jump >= overlap_jump);
            const bool used_overlap_prop = (!used_lb_prop && overlap_jump > 1);
            const size_t jump = used_lb_prop ? lb_jump : overlap_jump;

            Term* ch_t = (jump == uc.size())
                ? c
                : state_.mk_string_const_utf8(
                      (is_rev ? uc.suffix(jump) : uc.prefix(jump)).to_utf8());
            Term* key_args[2] = {v, ch_t};
            Term* sk = state_.get_or_create_skolem(
                is_rev ? "csplit_r" : "csplit_f", key_args, state_.string_sort());
            Term* rhs = is_rev ? state_.mk_concat(sk, ch_t) : state_.mk_concat(ch_t, sk);

            SplitCandidate cand;
            cand.kind = (used_lb_prop || used_overlap_prop) ? SplitKind::CONST_PROP
                                                            : SplitKind::CONST_SPLIT;
            cand.index = static_cast<uint32_t>(index);
            cand.depth = cv ? state_.skolem_depth(cv) : 0u;
            cand.is_rev = is_rev;
            int exp_idx_i = static_cast<int>(index) + ((used_overlap_prop && !x_const) ? 1 : 0);
            int exp_idx_j = static_cast<int>(index) + ((used_overlap_prop && x_const) ? 1 : 0);
            collect_prefix_exp(exp_idx_i, exp_idx_j, cand.exp);
            if (used_lb_prop) append_unique_lits(cand.exp, bv.lb_reasons);
            else append_unique_lits(cand.exp, ne_exp);
            Term* len_link = state_.th().mk_eq(
                state_.mk_len(v),
                state_.mk_int_add(std::array<Term*, 2>{
                    state_.mk_int(static_cast<int64_t>(jump)),
                    state_.mk_len(sk)}));
            cand.concl = state_.th().mk_and(state_.th().mk_eq(v, rhs), len_link);
            cand.skolem = sk;
            cand.parent1 = cv ? cv->rep() : nullptr;
            cand.counts_as_split = true;
            pending_splits_.push_back(std::move(cand));
            return nullptr;
        }

        // Non-simple Case 3: Two non-constants `x`, `y` with `len(x) != len(y)`.
        assert(cx && cy);
        std::vector<Literal> ne_x, ne_y;
        if (!explain_nonempty(x, ne_x)) {
            Term* eq_emp = state_.th().mk_eq(x, emp);
            SplitCandidate cand;
            cand.kind = SplitKind::EMP_SPLIT;
            cand.index = static_cast<uint32_t>(index);
            cand.is_rev = is_rev;
            cand.concl = state_.th().mk_or(eq_emp, state_.th().mk_not(eq_emp));
            pending_splits_.push_back(std::move(cand));
            return nullptr;
        }
        if (!explain_nonempty(y, ne_y)) {
            Term* eq_emp = state_.th().mk_eq(y, emp);
            SplitCandidate cand;
            cand.kind = SplitKind::EMP_SPLIT;
            cand.index = static_cast<uint32_t>(index);
            cand.is_rev = is_rev;
            cand.concl = state_.th().mk_or(eq_emp, state_.th().mk_not(eq_emp));
            pending_splits_.push_back(std::move(cand));
            return nullptr;
        }

        std::vector<Literal> len_deq_exp;
        bool deq_ok = state_.are_len_disequal(cx, cy, &len_deq_exp);
        (void)deq_ok;

        // Check if LinAr bounds already entail len(x) > len(y) or len(y) > len(x) -> single-branch VAR_PROP!
        LenBounds bx = state_.get_len_bounds(cx);
        LenBounds by = state_.get_len_bounds(cy);
        Term* ka[2] = {x->id() < y->id() ? x : y, x->id() < y->id() ? y : x};
        Term* sk = state_.get_or_create_skolem(
            is_rev ? "vsplit_r" : "vsplit_f", ka, state_.string_sort());
        Term* sk_ne_emp = state_.th().mk_not(state_.th().mk_eq(sk, emp));

        const uint32_t pair_depth = std::max(state_.skolem_depth(cx), state_.skolem_depth(cy));

        if (bx.has_lb && by.has_ub && bx.lb > by.ub) {
            Term* eq_xy = state_.th().mk_eq(x, is_rev ? state_.mk_concat(sk, y) : state_.mk_concat(y, sk));
            SplitCandidate cand;
            cand.kind = SplitKind::VAR_PROP;
            cand.index = static_cast<uint32_t>(index);
            cand.depth = pair_depth;
            cand.is_rev = is_rev;
            collect_prefix_exp(static_cast<int>(index), static_cast<int>(index), cand.exp);
            append_unique_lits(cand.exp, ne_x);
            append_unique_lits(cand.exp, ne_y);
            append_unique_lits(cand.exp, bx.lb_reasons);
            append_unique_lits(cand.exp, by.ub_reasons);
            cand.concl = state_.th().mk_and(sk_ne_emp, eq_xy);
            cand.skolem = sk;
            cand.parent1 = cx->rep();
            cand.parent2 = cy->rep();
            pending_splits_.push_back(std::move(cand));
            return nullptr;
        }
        if (by.has_lb && bx.has_ub && by.lb > bx.ub) {
            Term* eq_yx = state_.th().mk_eq(y, is_rev ? state_.mk_concat(sk, x) : state_.mk_concat(x, sk));
            SplitCandidate cand;
            cand.kind = SplitKind::VAR_PROP;
            cand.index = static_cast<uint32_t>(index);
            cand.depth = pair_depth;
            cand.is_rev = is_rev;
            collect_prefix_exp(static_cast<int>(index), static_cast<int>(index), cand.exp);
            append_unique_lits(cand.exp, ne_x);
            append_unique_lits(cand.exp, ne_y);
            append_unique_lits(cand.exp, by.lb_reasons);
            append_unique_lits(cand.exp, bx.ub_reasons);
            cand.concl = state_.th().mk_and(sk_ne_emp, eq_yx);
            cand.skolem = sk;
            cand.parent1 = cx->rep();
            cand.parent2 = cy->rep();
            pending_splits_.push_back(std::move(cand));
            return nullptr;
        }

        // General Nielsen split: (x = y ++ k \/ y = x ++ k) /\ k != ""
        Term* eq1 = state_.th().mk_eq(x, is_rev ? state_.mk_concat(sk, y) : state_.mk_concat(y, sk));
        Term* eq2 = state_.th().mk_eq(y, is_rev ? state_.mk_concat(sk, x) : state_.mk_concat(x, sk));
        SplitCandidate cand;
        cand.kind = SplitKind::VAR_SPLIT;
        cand.index = static_cast<uint32_t>(index);
        cand.depth = pair_depth;
        cand.is_rev = is_rev;
        collect_prefix_exp(static_cast<int>(index), static_cast<int>(index), cand.exp);
        append_unique_lits(cand.exp, ne_x);
        append_unique_lits(cand.exp, ne_y);
        append_unique_lits(cand.exp, len_deq_exp);
        cand.concl = state_.th().mk_and(sk_ne_emp, state_.th().mk_or(eq1, eq2));
        cand.skolem = sk;
        cand.parent1 = cx->rep();
        cand.parent2 = cy->rep();
        pending_splits_.push_back(std::move(cand));
        return nullptr;
    }
}

Clause* CoreSolver::normalize_eqc(CCTerm* rep) {
    Term* emp = state_.mk_empty_string();
    if (state_.is_equal_empty(rep)) {
        NormalForm nf;
        if (const EqcInfo* info = state_.get_eqc_info(rep); info && info->inferred_const_base) {
            nf.base = info->inferred_const_base;
            for (Literal l : info->inferred_const_exp) nf.add_exp(l, 0, 0);
        } else {
            nf.base = rep;
        }
        state_.set_normal_form(rep, std::move(nf));
        return nullptr;
    }

    const EqcInfo* info = state_.get_eqc_info(rep);
    std::vector<NormalForm> nfs;
    CCTerm* non_concat_member = rep;

    // Explicit constant member in this EQC
    if (info && info->const_term) {
        NormalForm cnf;
        cnf.init(info->const_term, emp);
        nfs.push_back(std::move(cnf));
    }

    // Find a non-concat representative member for trivial NF fallback
    for (CCTerm* m : rep->members) {
        if (!m->is_app() || m->as_app()->func()->is_uninterpreted() ||
            m->as_app()->func()->name() != smtlib::STR_CONCAT) {
            non_concat_member = m;
            if (StringState::is_string_const(m->flat_term())) break;
        }
    }

    // Build flattened NormalForm for each concat term in this EQC
    if (info) {
        for (CCAppTerm* app : info->concat_terms) {
            NormalForm nf;
            nf.base = app;

            // Track (fwd_slot, end_slot_excl) per explanation literal before final bwd conversion.
            std::unordered_map<Literal, std::pair<uint32_t, uint32_t>, LiteralHash> spans;
            std::vector<Literal> span_order;
            auto record_span = [&](Literal l, uint32_t fwd, uint32_t end_excl) {
                if (l.is_null()) return;
                auto it = spans.find(l);
                if (it == spans.end()) {
                    span_order.push_back(l);
                    spans.emplace(l, std::make_pair(fwd, end_excl));
                } else {
                    it->second.first = std::min(it->second.first, fwd);
                    it->second.second = std::max(it->second.second, end_excl);
                }
            };

            // Buffer consecutive constant components into a single string to avoid O(N^2)
            // repeated string_lit() interning/hashing on 1,000+ element ground concats!
            std::string pending_const;
            bool has_pending_const = false;
            auto flush_pending_const = [&]() {
                if (has_pending_const) {
                    nf.components.back() = state_.mk_string_const_utf8(pending_const);
                    pending_const.clear();
                    has_pending_const = false;
                }
            };

            for (size_t i = 0; i < app->num_args(); ++i) {
                CCTerm* arg = app->arg(i);
                const NormalForm* child_nf = state_.get_normal_form(arg);
                const uint32_t orig_sz = static_cast<uint32_t>(nf.components.size());

                if (!child_nf) {
                    // Fallback if arg wasn't normalized yet (should not happen in acyclic order)
                    if (!state_.is_equal_empty(arg)) {
                        flush_pending_const();
                        nf.components.push_back(arg->rep()->flat_term());
                        std::vector<Literal> eq_exp;
                        state_.explain_eq(arg, arg->rep(), eq_exp);
                        for (Literal l : eq_exp) record_span(l, orig_sz, orig_sz + 1);
                    } else {
                        std::vector<Literal> eexp;
                        state_.explain_empty(arg, eexp);
                        for (Literal l : eexp) record_span(l, orig_sz, orig_sz);
                    }
                    continue;
                }

                const uint32_t add_sz = static_cast<uint32_t>(child_nf->components.size());
                uint32_t span_start = orig_sz;
                bool merged_first = false;

                for (size_t cidx = 0; cidx < child_nf->components.size(); ++cidx) {
                    Term* comp = child_nf->components[cidx];
                    if (cidx == 0 && !nf.components.empty() &&
                        (has_pending_const || StringState::is_string_const(nf.components.back())) &&
                        StringState::is_string_const(comp)) {
                        if (!has_pending_const) {
                            pending_const.assign(nf.components.back()->as_const()->raw_string());
                            has_pending_const = true;
                        }
                        pending_const.append(comp->as_const()->raw_string());
                        span_start = orig_sz - 1;
                        merged_first = true;
                    } else {
                        flush_pending_const();
                        nf.components.push_back(comp);
                    }
                }
                const uint32_t span_end = static_cast<uint32_t>(nf.components.size());

                // If child_nf's first constant merged into nf.components[orig_sz - 1],
                // any empty-component explanations sitting at the boundary `orig_sz`
                // are now strictly INSIDE the merged constant at `span_start = orig_sz - 1`!
                if (merged_first) {
                    for (auto& [slit, sp] : spans) {
                        if (sp.first == orig_sz) {
                            sp.first = span_start;
                            if (sp.second < span_start + 1) sp.second = span_start + 1;
                        }
                    }
                }

                // Shift child NF explanations
                for (Literal l : child_nf->exp) {
                    auto dit = child_nf->exp_dep.find(l);
                    uint32_t cfwd = (dit != child_nf->exp_dep.end()) ? dit->second.first : 0u;
                    uint32_t cbwd = (dit != child_nf->exp_dep.end()) ? dit->second.second : 0u;
                    uint32_t lf = merged_first
                        ? (cfwd == 0 ? span_start : span_start + cfwd)
                        : (orig_sz + cfwd);
                    uint32_t le = (add_sz >= cbwd)
                        ? (merged_first ? (span_start + (add_sz - cbwd)) : (orig_sz + (add_sz - cbwd)))
                        : span_end;
                    if (merged_first && cfwd == 0 && le < span_start + 1) {
                        le = span_start + 1;
                    }
                    if (le > span_end) le = span_end;
                    if (lf > le) lf = le;
                    record_span(l, lf, le);
                }

                // Explain arg == child_nf->base
                if (child_nf->base && arg != child_nf->base) {
                    std::vector<Literal> eq_exp;
                    state_.explain_eq(arg, child_nf->base, eq_exp);
                    for (Literal l : eq_exp) record_span(l, span_start, span_end);
                }
            }
            flush_pending_const();

            const uint32_t total_sz = static_cast<uint32_t>(nf.components.size());
            for (Literal l : span_order) {
                auto [fwd, end_excl] = spans[l];
                uint32_t bwd = (total_sz >= end_excl) ? (total_sz - end_excl) : 0u;
                nf.add_exp(l, fwd, bwd);
            }

            // Skip redundant single-element NF that just refers to `rep` itself (e.g. x ++ "").
            if (nf.components.size() > 1 ||
                (nf.components.size() == 1 && StringState::is_string_const(nf.components[0]))) {
                nfs.push_back(std::move(nf));
            }
        }
    }

    if (nfs.empty()) {
        NormalForm triv;
        triv.init(non_concat_member, emp);
        state_.set_normal_form(rep, std::move(triv));
        return nullptr;
    }

    // Deduplicate identical normal form component sequences (putting constant NF first)
    std::vector<size_t> unique_idx;
    std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq> seen_nf_terms;
    Term* known_c = state_.get_const_eqc(rep);
    for (size_t i = 0; i < nfs.size(); ++i) {
        Term* key = state_.mk_concat(nfs[i].components);
        if (known_c &&
            !(nfs[i].components.size() == 1 && nfs[i].components[0] == known_c)) {
            std::vector<Literal> cexp;
            if (!can_constant_contain_list(known_c->as_const()->raw_string(), nfs[i].components, &cexp)) {
                std::vector<Literal> exp = nfs[i].exp;
                append_unique_lits(exp, cexp);
                state_.explain_const_eqc(nfs[i].base, exp);
                return state_.emit_conflict(exp);
            }
        }
        if (seen_nf_terms.emplace(key, i).second) {
            if (StringState::is_string_const(key)) unique_idx.insert(unique_idx.begin(), i);
            else unique_idx.push_back(i);
        }
    }

    if (unique_idx.size() > 1) {
        for (size_t a = 0; a + 1 < unique_idx.size(); ++a) {
            for (size_t b = a + 1; b < unique_idx.size(); ++b) {
                NormalForm& nfi = nfs[unique_idx[a]];
                NormalForm& nfj = nfs[unique_idx[b]];

                // Reverse pass first (catches fast suffix conflicts & endpoint inferences)
                size_t rindex = 0;
                bool req = false;
                std::vector<Literal> rev_matched;
                std::vector<Literal> no_prev;
                nfi.reverse();
                nfj.reverse();
                Clause* cr = process_normal_forms_pair(nfi, nfj, rindex, true, 0, rev_matched, no_prev, req);
                nfi.reverse();
                nfj.reverse();
                if (cr) return cr;
                if (state_.has_conflict()) return state_.take_conflict();
                if (state_.sent_lemma()) return nullptr;
                if (req) continue;

                // Forward pass
                size_t findex = 0;
                bool feq = false;
                std::vector<Literal> fwd_matched;
                Clause* cf = process_normal_forms_pair(nfi, nfj, findex, false, rindex, fwd_matched, rev_matched, feq);
                if (cf) return cf;
                if (state_.has_conflict()) return state_.take_conflict();
                if (state_.sent_lemma()) return nullptr;
                if (feq) continue;
            }
            // If unique_idx[0] is a constant, all other NFs were already compared against it.
            if (StringState::is_string_const(state_.mk_concat(nfs[unique_idx[0]].components))) break;
        }
        if (!pending_splits_.empty()) {
            return nullptr;
        }
    }

    // All normal forms agree! Pick the one with base == rep if present, else unique_idx[0].
    size_t chosen = unique_idx[0];
    for (size_t idx : unique_idx) {
        if (nfs[idx].base == rep) { chosen = idx; break; }
    }
    state_.set_normal_form(rep, std::move(nfs[chosen]));
    return nullptr;
}

Clause* CoreSolver::check_normal_forms_eq_prop() {
    pending_splits_.clear();

    std::unordered_map<Term*, CCTerm*, TermPtrHash, TermPtrEq> nf_to_eqc;
    for (CCTerm* rep : ordered_eqcs_) {
        if (Clause* c = normalize_eqc(rep)) return c;
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma() || !pending_splits_.empty()) return nullptr;

        const NormalForm* nf = state_.get_normal_form(rep);
        if (!nf) continue;
        Term* key = state_.mk_concat(nf->components);
        auto it = nf_to_eqc.find(key);
        if (it != nf_to_eqc.end()) {
            const NormalForm* other = state_.get_normal_form(it->second);
            if (other && !state_.are_equal(nf->base, other->base)) {
                std::vector<Literal> exp = nf->exp;
                append_unique_lits(exp, other->exp);
                if (state_.are_disequal(nf->base, other->base)) {
                    state_.explain_diseq(nf->base, other->base, exp);
                    return state_.emit_conflict(exp);
                }
                state_.emit_lemma(exp, state_.th().mk_eq(nf->base->flat_term(), other->base->flat_term()));
                if (state_.has_conflict()) return state_.take_conflict();
                if (state_.sent_lemma()) return nullptr;
            }
        } else {
            nf_to_eqc[key] = rep;
        }
    }
    return nullptr;
}

Clause* CoreSolver::check_normal_forms_eq() {
    if (pending_splits_.empty()) return nullptr;

    // Pick highest-priority candidate (matching cvc5 InferenceId order):
    //   1. Smaller SplitKind: CONST_PROP < VAR_PROP < LEN_SPLIT < EMP_SPLIT < CONST_SPLIT < VAR_SPLIT
    //   2. For VAR_SPLIT (potentially non-terminating Nielsen splits), smallest Skolem depth
    //      first (breadth-first fairness across equations).
    //   3. For CONST_SPLIT / other kinds, larger index first so a constant match finishes
    //      peeling in depth-first order instead of interleaving multiple variables lockstep!
    auto is_better = [](const SplitCandidate& a, const SplitCandidate& b) noexcept {
        if (a.kind != b.kind) return static_cast<uint8_t>(a.kind) < static_cast<uint8_t>(b.kind);
        if (a.kind == SplitKind::VAR_SPLIT && a.depth != b.depth) return a.depth < b.depth;
        return a.index > b.index;
    };
    size_t best = 0;
    for (size_t i = 1; i < pending_splits_.size(); ++i) {
        if (is_better(pending_splits_[i], pending_splits_[best])) {
            best = i;
        }
    }

    // Try from best, falling back to other candidates if already seen.
    auto try_emit = [&](const SplitCandidate& cand) -> bool {
        if (cand.skolem) {
            if (cand.parent1) state_.register_skolem_parent(cand.skolem, cand.parent1);
            if (cand.parent2) state_.register_skolem_parent(cand.skolem, cand.parent2);
            if (cand.parent1 && cand.parent2) bump_eq_split_count(cand.parent1, cand.parent2);
        }
        return state_.emit_lemma(cand.exp, cand.concl, cand.counts_as_split);
    };

    if (try_emit(pending_splits_[best])) {
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }
    for (size_t i = 0; i < pending_splits_.size(); ++i) {
        if (i == best) continue;
        if (try_emit(pending_splits_[i])) {
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }
    }
    return nullptr;
}

// ============================================================================
// Step 4: check_normal_forms_deq (Disequality Splitting)
// ============================================================================

bool CoreSolver::process_simple_deq(std::vector<Term*>& nfi, std::vector<Term*>& nfj,
                                    CCTerm* ra, CCTerm* rb, size_t& index, bool is_rev,
                                    const std::vector<Literal>& len_eq_exp,
                                    Clause*& out_conflict, bool& out_emitted) {
    Term* emp = state_.mk_empty_string();
    const NormalForm* nf_a = state_.get_normal_form(ra);
    const NormalForm* nf_b = state_.get_normal_form(rb);
    std::vector<Literal> matched_exp;
    for (size_t p = 0; p < index && p < nfi.size() && p < nfj.size(); ++p) {
        if (nfi[p] != nfj[p] && state_.are_equal(nfi[p], nfj[p])) {
            state_.explain_eq(nfi[p], nfj[p], matched_exp);
        }
    }

    while (index < nfi.size() || index < nfj.size()) {
        if (index >= nfi.size() || index >= nfj.size()) {
            // Equal total lengths, one side exhausted => remaining components of the other must be ""!
            const auto& longer = (index >= nfi.size()) ? nfj : nfi;
            std::vector<Literal> exp = len_eq_exp;
            append_unique_lits(exp, matched_exp);
            if (nf_a) {
                append_unique_lits(exp, nf_a->exp);
                if (nf_a->base && nf_a->base != ra) state_.explain_eq(ra, nf_a->base, exp);
            }
            if (nf_b) {
                append_unique_lits(exp, nf_b->exp);
                if (nf_b->base && nf_b->base != rb) state_.explain_eq(rb, nf_b->base, exp);
            }
            std::vector<Term*> eqs;
            for (size_t k = index; k < longer.size(); ++k) {
                std::vector<Literal> ne_exp;
                if (explain_nonempty(longer[k], ne_exp)) {
                    append_unique_lits(exp, ne_exp);
                    out_conflict = state_.emit_conflict(exp);
                    return true;
                }
                eqs.push_back(state_.th().mk_eq(longer[k], emp));
            }
            if (!eqs.empty()) {
                out_emitted = state_.emit_lemma(exp, state_.th().mk_and(eqs));
                if (state_.has_conflict()) out_conflict = state_.take_conflict();
            }
            return true;
        }

        Term* x = nfi[index];
        Term* y = nfj[index];
        if (x == y || state_.are_equal(x, y)) {
            if (x != y) {
                state_.explain_eq(x, y, matched_exp);
            }
            ++index;
            continue;
        }

        const bool x_const = StringState::is_string_const(x);
        const bool y_const = StringState::is_string_const(y);
        if (!x_const || !y_const) {
            CCTerm* cx = x_const ? nullptr : state_.cc().get_cc_term(x);
            CCTerm* cy = y_const ? nullptr : state_.cc().get_cc_term(y);
            bool eq_len = false;
            if (cx && cy) {
                eq_len = state_.are_len_equal(cx, cy);
            } else if (cx && y_const) {
                LenBounds bx = state_.get_len_bounds(cx);
                BigInt ly(static_cast<int64_t>(StringState::utf8_codepoint_len(y->as_const()->raw_string())));
                eq_len = bx.has_lb && bx.has_ub && bx.lb == ly && bx.ub == ly;
            } else if (cy && x_const) {
                LenBounds by = state_.get_len_bounds(cy);
                BigInt lx(static_cast<int64_t>(StringState::utf8_codepoint_len(x->as_const()->raw_string())));
                eq_len = by.has_lb && by.has_ub && by.lb == lx && by.ub == lx;
            }
            if (eq_len && state_.are_disequal(x, y)) {
                // Satisfied: aligned components have equal lengths and are disequal!
                return true;
            }
            return false;
        }

        // Both constants: compare prefix/suffix
        UString ux = from_utf8(x->as_const()->raw_string());
        UString uy = from_utf8(y->as_const()->raw_string());
        const size_t lx = ux.size();
        const size_t ly = uy.size();
        const size_t mn = std::min(lx, ly);
        bool same_fix = true;
        if (!is_rev) {
            for (size_t p = 0; p < mn; ++p) {
                if (ux[p] != uy[p]) { same_fix = false; break; }
            }
        } else {
            for (size_t p = 0; p < mn; ++p) {
                if (ux[lx - 1 - p] != uy[ly - 1 - p]) { same_fix = false; break; }
            }
        }
        if (!same_fix) {
            // Constants differ at aligned position -> disequality is satisfied!
            return true;
        }
        if (lx != ly) {
            const UString& ul = (lx < ly) ? uy : ux;
            UString rem = is_rev ? ul.prefix(ul.size() - mn) : ul.substr(mn, ul.size() - mn);
            Term* rem_t = state_.mk_string_const_utf8(rem.to_utf8());
            if (lx < ly) {
                nfj[index] = nfi[index];
                nfj.insert(nfj.begin() + static_cast<ptrdiff_t>(index + 1), rem_t);
            } else {
                nfi[index] = nfj[index];
                nfi.insert(nfi.begin() + static_cast<ptrdiff_t>(index + 1), rem_t);
            }
        }
        ++index;
    }
    return false;
}

Clause* CoreSolver::process_deq(CCTerm* ra, CCTerm* rb, const std::vector<Literal>& len_eq_exp) {
    const NormalForm* nf_a = state_.get_normal_form(ra);
    const NormalForm* nf_b = state_.get_normal_form(rb);
    if (!nf_a || !nf_b) return nullptr;

    // Trivial case: both NFs have <= 1 component (var/var, var/const, const/const).
    // Satisfied directly during model construction (forbidden set respects CC disequalities).
    if (nf_a->components.size() <= 1 && nf_b->components.size() <= 1) {
        return nullptr;
    }

    // Constant containment check: if one side is constant and cannot contain the other NF,
    // the disequality is automatically satisfied!
    if (Term* ca = state_.get_const_eqc(ra)) {
        if (!can_constant_contain_list(ca->as_const()->raw_string(), nf_b->components)) {
            return nullptr;
        }
    }
    if (Term* cb = state_.get_const_eqc(rb)) {
        if (!can_constant_contain_list(cb->as_const()->raw_string(), nf_a->components)) {
            return nullptr;
        }
    }

    // Try reverse direction first
    {
        std::vector<Term*> rnfi(nf_a->components.rbegin(), nf_a->components.rend());
        std::vector<Term*> rnfj(nf_b->components.rbegin(), nf_b->components.rend());
        size_t ridx = 0;
        Clause* conflict = nullptr;
        bool emitted = false;
        if (process_simple_deq(rnfi, rnfj, ra, rb, ridx, true, len_eq_exp, conflict, emitted)) {
            return conflict;
        }
    }

    std::vector<Term*> nfi = nf_a->components;
    std::vector<Term*> nfj = nf_b->components;
    Term* emp = state_.mk_empty_string();
    Term* one = state_.mk_int(1);
    size_t index = 0;

    while (index < nfi.size() || index < nfj.size()) {
        Clause* conflict = nullptr;
        bool emitted = false;
        if (process_simple_deq(nfi, nfj, ra, rb, index, false, len_eq_exp, conflict, emitted)) {
            return conflict;
        }
        assert(index < nfi.size() && index < nfj.size());
        Term* x = nfi[index];
        Term* y = nfj[index];
        if (x == y || state_.are_equal(x, y)) {
            ++index;
            continue;
        }

        const bool x_const = StringState::is_string_const(x);
        const bool y_const = StringState::is_string_const(y);
        CCTerm* cx = x_const ? nullptr : state_.cc().get_cc_term(x);
        CCTerm* cy = y_const ? nullptr : state_.cc().get_cc_term(y);

        bool len_eq = false;
        bool len_deq = false;
        if (cx && cy) {
            len_eq = state_.are_len_equal(cx, cy);
            len_deq = !len_eq && state_.are_len_disequal(cx, cy);
        } else if (cx && y_const) {
            LenBounds bx = state_.get_len_bounds(cx);
            int64_t ly_i = static_cast<int64_t>(StringState::utf8_codepoint_len(y->as_const()->raw_string()));
            BigInt ly(ly_i);
            if (bx.has_lb && bx.has_ub && bx.lb == ly && bx.ub == ly) len_eq = true;
            else if ((bx.has_ub && bx.ub < ly) || (bx.has_lb && bx.lb > ly)) len_deq = true;
            else if (CCTerm* lt = state_.get_len_term(cx)) {
                CCTerm* ly_cc = state_.cc().get_cc_term(state_.mk_int(ly_i));
                if (ly_cc && state_.are_equal(lt, ly_cc)) len_eq = true;
                else if (ly_cc && state_.are_disequal(lt, ly_cc)) len_deq = true;
            }
        } else if (cy && x_const) {
            LenBounds by = state_.get_len_bounds(cy);
            int64_t lx_i = static_cast<int64_t>(StringState::utf8_codepoint_len(x->as_const()->raw_string()));
            BigInt lx(lx_i);
            if (by.has_lb && by.has_ub && by.lb == lx && by.ub == lx) len_eq = true;
            else if ((by.has_ub && by.ub < lx) || (by.has_lb && by.lb > lx)) len_deq = true;
            else if (CCTerm* lt = state_.get_len_term(cy)) {
                CCTerm* lx_cc = state_.cc().get_cc_term(state_.mk_int(lx_i));
                if (lx_cc && state_.are_equal(lt, lx_cc)) len_eq = true;
                else if (lx_cc && state_.are_disequal(lt, lx_cc)) len_deq = true;
            }
        }

        if (len_eq) {
            // Same length, neither equal nor disequal -> split x = y \/ x != y
            Term* eq = state_.th().mk_eq(x, y);
            state_.emit_global_lemma(state_.th().mk_or(eq, state_.th().mk_not(eq)), true);
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }
        if (!len_deq) {
            // Unknown length relation -> trichotomy split (tightens LinVar bounds immediately!)
            Term* lx = state_.mk_len(x);
            Term* ly = state_.mk_len(y);
            if (x_const || y_const) {
                Term* vlen = x_const ? ly : lx;
                int64_t k = static_cast<int64_t>(StringState::utf8_codepoint_len(
                    (x_const ? x : y)->as_const()->raw_string()));
                Term* kt = state_.mk_int(k);
                Term* split = (k == 0)
                    ? state_.th().mk_or(state_.th().mk_eq(vlen, kt), state_.mk_int_gt(vlen, kt))
                    : state_.th().mk_or(std::array<Term*, 3>{
                          state_.mk_int_lt(vlen, kt),
                          state_.th().mk_eq(vlen, kt),
                          state_.mk_int_gt(vlen, kt)});
                state_.emit_global_lemma(split, true);
            } else {
                Term* leq = state_.th().mk_eq(lx, ly);
                state_.emit_global_lemma(state_.th().mk_or(leq, state_.th().mk_not(leq)), true);
            }
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }

        // len_deq holds!
        if (x_const || y_const) {
            Term* ck = x_const ? x : y;
            Term* nck = x_const ? y : x;
            CCTerm* cnck = x_const ? cy : cx;
            std::vector<Literal> ne_exp;
            if (!explain_nonempty(nck, ne_exp)) {
                Term* eq_emp = state_.th().mk_eq(nck, emp);
                state_.emit_global_lemma(state_.th().mk_or(eq_emp, state_.th().mk_not(eq_emp)), true);
                return state_.has_conflict() ? state_.take_conflict() : nullptr;
            }
            UString uck = from_utf8(ck->as_const()->raw_string());
            Term* first_char = state_.mk_string_const_utf8(uck.prefix(1).to_utf8());
            LenBounds bn = cnck ? state_.get_len_bounds(cnck) : LenBounds{};
            if (bn.has_lb && bn.has_ub && bn.lb == BigInt(1) && bn.ub == BigInt(1)) {
                if (state_.are_disequal(nck, first_char)) return nullptr;
                Term* eq_fc = state_.th().mk_eq(nck, first_char);
                state_.emit_global_lemma(state_.th().mk_or(eq_fc, state_.th().mk_not(eq_fc)), true);
                return state_.has_conflict() ? state_.take_conflict() : nullptr;
            }
            // If LinAr model already assigns length 1 to nck, split len(nck) <= 1 \/ len(nck) >= 2
            // to pin bn = [1, 1] directly without spawning redundant Skolems!
            BigInt mlen;
            if (cnck && state_.get_len_model_value(cnck, mlen) && mlen == BigInt(1)) {
                Term* ln = state_.mk_len(nck);
                Term* split1 = state_.th().mk_or(
                    state_.mk_int_le(ln, one),
                    state_.mk_int_ge(ln, state_.mk_int(2)));
                if (state_.emit_global_lemma(split1, true)) {
                    return state_.has_conflict() ? state_.take_conflict() : nullptr;
                }
            }
            // Decompose non-empty nck into first char + remainder:
            //   len(nck) >= 1 => nck = k1 ++ k2 /\ len(k1) = 1
            Term* key[2] = {nck, one};
            Term* k1 = state_.get_or_create_skolem("deq_pre", key, state_.string_sort());
            Term* k2 = state_.get_or_create_skolem("deq_suf", key, state_.string_sort());
            if (cnck) {
                state_.register_skolem_parent(k1, cnck->rep());
                state_.register_skolem_parent(k2, cnck->rep());
            }
            Term* prem = state_.mk_int_ge(state_.mk_len(nck), one);
            Term* body = state_.th().mk_and(
                state_.th().mk_eq(nck, state_.mk_concat(k1, k2)),
                state_.th().mk_eq(state_.mk_len(k1), one));
            state_.emit_global_lemma(state_.th().mk_implies(prem, body), true);
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }

        // Both non-constants with len(x) != len(y): decompose longer one to match shorter length.
        for (int dir = 0; dir < 2; ++dir) {
            Term* ux = (dir == 0) ? x : y;
            Term* uy = (dir == 0) ? y : x;
            CCTerm* cux = (dir == 0) ? cx : cy;
            Term* lux = state_.mk_len(ux);
            Term* luy = state_.mk_len(uy);
            Term* key[2] = {ux, luy};
            Term* k1 = state_.get_or_create_skolem("deq_vpre", key, state_.string_sort());
            Term* k2 = state_.get_or_create_skolem("deq_vsuf", key, state_.string_sort());
            if (cux) {
                state_.register_skolem_parent(k1, cux->rep());
                state_.register_skolem_parent(k2, cux->rep());
            }
            Term* prem = state_.mk_int_ge(lux, luy);
            Term* body = state_.th().mk_and(
                state_.th().mk_eq(ux, state_.mk_concat(k1, k2)),
                state_.th().mk_eq(state_.mk_len(k1), luy));
            state_.emit_global_lemma(state_.th().mk_implies(prem, body), true);
            if (state_.has_conflict()) return state_.take_conflict();
        }
        return nullptr;
    }
    return nullptr;
}

Clause* CoreSolver::check_normal_forms_deq() {
    auto diseqs = state_.active_string_diseqs();
    if (diseqs.empty()) return nullptr;

    std::unordered_set<uint64_t> seen_pairs;
    std::vector<std::tuple<CCTerm*, CCTerm*, std::vector<Literal>>> equal_len_deqs;

    for (const auto& d : diseqs) {
        CCTerm* ra = d.a->rep();
        CCTerm* rb = d.b->rep();
        if (ra == rb) continue;
        uint64_t key = unordered_pair_u64(ra->id(), rb->id());
        if (!seen_pairs.insert(key).second) continue;

        if (state_.are_len_disequal(ra, rb)) continue;

        std::vector<Literal> lexp;
        if (state_.are_len_equal(ra, rb, &lexp)) {
            equal_len_deqs.emplace_back(ra, rb, std::move(lexp));
            continue;
        }

        // Split on length equality for this disequal pair!
        Term* ca = state_.get_const_eqc(ra);
        Term* cb = state_.get_const_eqc(rb);
        Term* la = ca ? state_.mk_int(static_cast<int64_t>(StringState::utf8_codepoint_len(ca->as_const()->raw_string())))
                      : state_.mk_len(ra->flat_term());
        Term* lb = cb ? state_.mk_int(static_cast<int64_t>(StringState::utf8_codepoint_len(cb->as_const()->raw_string())))
                      : state_.mk_len(rb->flat_term());
        Term* split = nullptr;
        if ((ca != nullptr) != (cb != nullptr)) {
            Term* vlen = ca ? lb : la;
            int64_t k = static_cast<int64_t>(StringState::utf8_codepoint_len(
                (ca ? ca : cb)->as_const()->raw_string()));
            Term* kt = state_.mk_int(k);
            split = (k == 0)
                ? state_.th().mk_or(state_.th().mk_eq(vlen, kt), state_.mk_int_gt(vlen, kt))
                : state_.th().mk_or(std::array<Term*, 3>{
                      state_.mk_int_lt(vlen, kt),
                      state_.th().mk_eq(vlen, kt),
                      state_.mk_int_gt(vlen, kt)});
        } else {
            Term* leq = state_.th().mk_eq(la, lb);
            split = state_.th().mk_or(leq, state_.th().mk_not(leq));
        }
        if (state_.emit_global_lemma(split, true)) {
            return state_.has_conflict() ? state_.take_conflict() : nullptr;
        }
    }

    for (const auto& [ra, rb, lexp] : equal_len_deqs) {
        if (Clause* c = process_deq(ra, rb, lexp)) return c;
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma()) return nullptr;
    }
    return nullptr;
}

// ============================================================================
// Step 5: check_codes (str.to_code semantics & injectivity)
// ============================================================================

Clause* CoreSolver::check_codes() {
    const auto& codes = state_.code_terms();
    if (codes.empty()) return nullptr;

    Term* zero = state_.mk_int(0);
    Term* one = state_.mk_int(1);
    Term* neg_one = state_.mk_int(-1);
    Term* max_cp = state_.mk_int(static_cast<int64_t>(kMaxCodePoint));

    // 1. Per-term domain axiom and constant folding
    for (CCAppTerm* app : codes) {
        if (app->num_args() != 1) continue;
        CCTerm* arg = app->arg(0);
        Term* t = app->flat_term();
        Term* s = arg->flat_term();

        // Constant evaluation if arg's EQC has a known constant
        std::vector<Literal> cexp;
        Term* c = state_.explain_const_eqc(arg, cexp);
        if (c) {
            UString u = from_utf8(c->as_const()->raw_string());
            Term* expected = (u.size() == 1)
                ? state_.mk_int(static_cast<int64_t>(u[0]))
                : neg_one;
            if (!state_.are_equal(t, expected)) {
                state_.emit_lemma(cexp, state_.th().mk_eq(t, expected));
                if (state_.has_conflict()) return state_.take_conflict();
                if (state_.sent_lemma()) return nullptr;
            }
        }

        // Global range axiom (emitted once per str.to_code(s) term)
        Term* len_eq_1 = state_.th().mk_eq(state_.mk_len(s), one);
        Term* in_range = state_.th().mk_and(
            state_.mk_int_ge(t, zero),
            state_.mk_int_le(t, max_cp));
        Term* ax1 = state_.th().mk_implies(len_eq_1, in_range);
        Term* ax2 = state_.th().mk_implies(state_.th().mk_not(len_eq_1), state_.th().mk_eq(t, neg_one));
        state_.emit_global_lemma(ax1);
        if (state_.has_conflict()) return state_.take_conflict();
        state_.emit_global_lemma(ax2);
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma()) return nullptr;

        // If str.to_code(s) is provably pinned to a concrete codepoint v in [0, kMaxCodePoint],
        // or its current model value collides with an explicit disequality s != chr(v),
        // enforce the exact inverse axiom: (= (str.to_code s) v) => (= s chr(v)).
        // Never enumerate unpinned Simplex values just because s has regex memberships!
        BigInt mv;
        if (!c && state_.get_int_model_value(t, mv) &&
            !mv.is_negative() && mv <= BigInt(static_cast<int64_t>(kMaxCodePoint))) {
            UString ch_u = UString::from_char(static_cast<uint32_t>(mv.to_u64()));
            Term* ch_t = state_.mk_string_const_utf8(ch_u.to_utf8());
            Term* v_t = state_.mk_int(mv);

            bool is_pinned = state_.are_equal(t, v_t);
            if (!is_pinned) {
                const Rational rmv = Rational::value_of(mv);
                for (CCTerm* m : app->rep()->members) {
                    Term* ft = m->flat_term();
                    if (!ft) continue;
                    LinVar* lv = state_.linar().find_base_var(ft);
                    if (!lv) continue;
                    if (lv->lower.is_finite() && lv->upper.is_finite() &&
                        lv->lower.eps() == 0 && lv->upper.eps() == 0 &&
                        lv->lower.real() == rmv && lv->upper.real() == rmv) {
                        is_pinned = true;
                        break;
                    }
                }
            }

            if ((is_pinned || state_.are_disequal(s, ch_t)) && !state_.are_equal(s, ch_t)) {
                Term* lem = state_.th().mk_implies(
                    state_.th().mk_eq(t, v_t),
                    state_.th().mk_eq(s, ch_t));
                if (state_.emit_global_lemma(lem)) {
                    if (state_.has_conflict()) return state_.take_conflict();
                    return nullptr;
                }
            }
        }
    }

    // 2. Injectivity on distinct length-1 EQCs:
    //    len(s1)=1 /\ len(s2)=1 /\ to_code(s1)=to_code(s2) => s1=s2
    for (size_t i = 0; i < codes.size(); ++i) {
        if (codes[i]->num_args() != 1) continue;
        CCTerm* a1 = codes[i]->arg(0);
        for (size_t j = i + 1; j < codes.size(); ++j) {
            if (codes[j]->num_args() != 1) continue;
            CCTerm* a2 = codes[j]->arg(0);
            if (state_.are_equal(a1, a2)) continue;

            // Check if their to_code model values or CC classes coincide
            BigInt v1, v2;
            bool same_cc = state_.are_equal(codes[i], codes[j]);
            bool same_val = state_.get_int_model_value(codes[i]->flat_term(), v1) &&
                            state_.get_int_model_value(codes[j]->flat_term(), v2) &&
                            v1 == v2 && !v1.is_negative();
            if (!same_cc && !same_val) continue;

            Term* s1 = a1->flat_term();
            Term* s2 = a2->flat_term();
            Term* c1 = codes[i]->flat_term();
            Term* c2 = codes[j]->flat_term();
            Term* prem = state_.th().mk_and(std::array<Term*, 3>{
                state_.th().mk_eq(state_.mk_len(s1), one),
                state_.th().mk_eq(state_.mk_len(s2), one),
                state_.th().mk_eq(c1, c2)
            });
            Term* lem = state_.th().mk_implies(prem, state_.th().mk_eq(s1, s2));
            if (state_.emit_global_lemma(lem)) {
                if (state_.has_conflict()) return state_.take_conflict();
                return nullptr;
            }
        }
    }

    return nullptr;
}

// ============================================================================
// Step 6: check_length_eqc (NormalForm length sum sync to LinArSolve)
// ============================================================================

Clause* CoreSolver::check_length_eqc() {
    Term* zero = state_.mk_int(0);
    for (CCTerm* rep : ordered_eqcs_) {
        const EqcInfo* info = state_.get_eqc_info(rep);
        if (!info || !info->length_term) continue;
        const NormalForm* nf = state_.get_normal_form(rep);
        if (!nf) continue;

        // Only needed when NF is empty or multi-component or constant (single self-var is trivial)
        if (nf->components.size() == 1 && !StringState::is_string_const(nf->components[0]) &&
            state_.are_equal(nf->components[0], info->length_arg->flat_term())) {
            continue;
        }

        std::vector<Term*> sum_args;
        sum_args.reserve(nf->components.size());
        for (Term* comp : nf->components) {
            if (StringState::is_string_const(comp)) {
                size_t n = StringState::utf8_codepoint_len(comp->as_const()->raw_string());
                if (n > 0) sum_args.push_back(state_.mk_int(static_cast<int64_t>(n)));
            } else {
                sum_args.push_back(state_.mk_len(comp));
            }
        }
        Term* rhs = sum_args.empty() ? zero : state_.mk_int_add(sum_args);
        Term* lhs = info->length_term->flat_term();
        if (lhs == rhs || state_.are_equal(lhs, rhs)) continue;

        // Check if current LinAr model already satisfies lhs == rhs to avoid unnecessary lemmas?
        // Still sync if lhs != rhs in LinAr model!
        BigInt lval, rval = BigInt(0);
        bool model_matches = state_.get_int_model_value(lhs, lval);
        if (model_matches) {
            for (Term* comp : nf->components) {
                if (StringState::is_string_const(comp)) {
                    rval = rval + BigInt(static_cast<int64_t>(
                        StringState::utf8_codepoint_len(comp->as_const()->raw_string())));
                } else if (CCTerm* cc_c = state_.cc().get_cc_term(comp)) {
                    BigInt cv;
                    if (!state_.get_len_model_value(cc_c, cv)) { model_matches = false; break; }
                    rval = rval + cv;
                } else {
                    model_matches = false;
                    break;
                }
            }
            if (model_matches && lval == rval) continue;
        }

        std::vector<Literal> exp = nf->exp;
        if (info->length_arg && nf->base && info->length_arg != nf->base) {
            state_.explain_eq(info->length_arg, nf->base, exp);
        }
        if (state_.emit_lemma(exp, state_.th().mk_eq(lhs, rhs))) {
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }
    }
    return nullptr;
}

} // namespace helix::strings
