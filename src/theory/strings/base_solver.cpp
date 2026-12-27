#include "theory/strings/base_solver.hpp"

#include "logic/smtlib_constants.hpp"
#include "theory/strings/string_rewriter.hpp"
#include "theory/strings/unicode_string.hpp"

#include <array>
#include <unordered_map>
#include <unordered_set>

namespace helix::strings {

BaseSolver::BaseSolver(StringState& state) : state_(state) {}

Clause* BaseSolver::check_const_conflict_fast() {
    const auto& consts = state_.const_string_terms();
    const size_t n = consts.size();
    if (n <= 1) return nullptr;

    // Fast zero-allocation path for the common case (<= 32 distinct string constants).
    if (n <= 32) {
        std::array<std::pair<CCTerm*, CCTerm*>, 32> seen;
        size_t m = 0;
        for (CCTerm* ct : consts) {
            if (!ct) continue;
            CCTerm* rep = ct->rep();
            bool found = false;
            for (size_t i = 0; i < m; ++i) {
                if (seen[i].first == rep) {
                    if (seen[i].second->flat_term()->as_const()->raw_string() !=
                        ct->flat_term()->as_const()->raw_string()) {
                        std::vector<Literal> exp;
                        state_.explain_eq(seen[i].second, ct, exp);
                        return state_.emit_conflict(exp);
                    }
                    found = true;
                    break;
                }
            }
            if (!found) seen[m++] = {rep, ct};
        }
        return nullptr;
    }

    std::unordered_map<CCTerm*, CCTerm*> rep_to_const;
    rep_to_const.reserve(n);
    for (CCTerm* ct : consts) {
        if (!ct) continue;
        CCTerm* rep = ct->rep();
        auto it = rep_to_const.find(rep);
        if (it == rep_to_const.end()) {
            rep_to_const[rep] = ct;
        } else if (it->second->flat_term()->as_const()->raw_string() !=
                   ct->flat_term()->as_const()->raw_string()) {
            std::vector<Literal> exp;
            state_.explain_eq(it->second, ct, exp);
            return state_.emit_conflict(exp);
        }
    }
    return nullptr;
}

Clause* BaseSolver::flush_pending_length_axioms() {
    auto& pending = state_.pending_len_intro();
    if (pending.empty()) return nullptr;

    // Drain current batch into a local vector since emitting lemmas can register new terms.
    std::vector<CCTerm*> batch;
    batch.swap(pending);

    Term* emp = state_.mk_empty_string();
    Term* zero = state_.mk_int(0);

    auto requeue_from = [&](size_t start_idx) {
        for (size_t j = start_idx; j < batch.size(); ++j) {
            if (batch[j]) pending.push_back(batch[j]);
        }
    };

    for (size_t i = 0; i < batch.size(); ++i) {
        CCTerm* ct = batch[i];
        if (!ct || !ct->flat_term()) continue;
        Term* t = ct->flat_term();
        if (state_.is_len_intro_done(t)) continue;

        if (StringState::is_string_const(t)) {
            state_.mark_len_intro_done(t);
            continue;
        }

        if (ct->is_app() && !ct->as_app()->func()->is_uninterpreted() &&
            ct->as_app()->func()->name() == smtlib::STR_CONCAT) {
            CCAppTerm* app = ct->as_app();
            std::vector<Term*> sum_args;
            sum_args.reserve(app->num_args());
            for (CCTerm* a : app->args()) {
                Term* af = a->flat_term();
                if (StringState::is_string_const(af)) {
                    size_t n = StringState::utf8_codepoint_len(af->as_const()->raw_string());
                    if (n > 0) sum_args.push_back(state_.mk_int(static_cast<int64_t>(n)));
                } else {
                    sum_args.push_back(state_.mk_len(af));
                }
            }
            Term* len_t = state_.mk_len(t);
            Term* rhs = sum_args.empty() ? zero : state_.mk_int_add(sum_args);
            state_.emit_global_lemma(state_.th().mk_eq(len_t, rhs));
            state_.mark_len_intro_done(t);
            if (state_.has_conflict()) {
                requeue_from(i + 1);
                return state_.take_conflict();
            }
        } else {
            Term* len_t = state_.mk_len(t);
            Term* ge0 = state_.mk_int_ge(len_t, zero);
            Term* emp_iff = state_.th().mk_eq(
                state_.mk_int_le(len_t, zero),
                state_.th().mk_eq(t, emp));
            state_.emit_global_lemma(ge0);
            if (state_.has_conflict()) {
                requeue_from(i);
                return state_.take_conflict();
            }
            state_.emit_global_lemma(emp_iff);
            state_.mark_len_intro_done(t);
            if (state_.has_conflict()) {
                requeue_from(i + 1);
                return state_.take_conflict();
            }
            // Eager zero-Skolem pure-LIA length bounds for constant-arg str.at / str.substr:
            //   len(t) <= n  /\  (len(t) > 0 => i + len(t) <= len(s))
            // Enables level-0 length propagation (e.g. from str.to_int(substr(x, 8, 2)) >= 10
            // => len(substr) >= 2 => len(x) >= 10) BEFORE any Nielsen splitting!
            if (t->is_application() && t->as_app()->function()->is_intern()) {
                auto* app = t->as_app();
                std::string_view fn = app->function()->name();
                Term* base_s = nullptr;
                BigInt idx_v, len_v;
                bool emit_sub_bounds = false;
                if (fn == smtlib::STR_AT && app->num_params() == 2) {
                    if (StringRewriter::extract_int_const(app->param(1), idx_v) && !idx_v.is_negative()) {
                        base_s = app->param(0);
                        len_v = BigInt(1);
                        emit_sub_bounds = true;
                    }
                } else if (fn == smtlib::STR_SUBSTR && app->num_params() == 3) {
                    if (StringRewriter::extract_int_const(app->param(1), idx_v) && !idx_v.is_negative() &&
                        StringRewriter::extract_int_const(app->param(2), len_v) && len_v > BigInt(0)) {
                        base_s = app->param(0);
                        emit_sub_bounds = true;
                    }
                }
                if (emit_sub_bounds && base_s) {
                    Term* ub = state_.mk_int_le(len_t, state_.mk_int(len_v));
                    Term* end_pos = idx_v.is_zero()
                        ? len_t
                        : state_.mk_int_add(state_.mk_int(idx_v), len_t);
                    Term* pos_imp = state_.th().mk_implies(
                        state_.mk_int_gt(len_t, zero),
                        state_.mk_int_le(end_pos, state_.mk_len(base_s)));
                    state_.emit_global_lemma(ub);
                    if (state_.has_conflict()) {
                        requeue_from(i + 1);
                        return state_.take_conflict();
                    }
                    state_.emit_global_lemma(pos_imp);
                    if (state_.has_conflict()) {
                        requeue_from(i + 1);
                        return state_.take_conflict();
                    }
                }
            }
        }
    }
    return nullptr;
}

Clause* BaseSolver::check_init() {
    state_.rebuild_eqc_info();

    // 1. Check for two distinct String constants in the same EQC.
    for (CCTerm* rep : state_.string_eqcs()) {
        CCTerm* first_const = nullptr;
        for (CCTerm* m : rep->members) {
            if (!StringState::is_string_const(m->flat_term())) continue;
            if (!first_const) {
                first_const = m;
            } else if (first_const->flat_term()->as_const()->raw_string() !=
                       m->flat_term()->as_const()->raw_string()) {
                std::vector<Literal> exp;
                state_.explain_eq(first_const, m, exp);
                return state_.emit_conflict(exp);
            }
        }
    }

    // 2. Flush length introduction axioms for newly registered string terms.
    if (Clause* c = flush_pending_length_axioms()) return c;

    // 3. Whenever new length axioms were just introduced, immediately batch-sync LEVEL-0
    // constant-EQC lengths, non-empty constant/concat disequalities (`x != ""`), and
    // concat-EQC length links (`len(x) = len(a ++ b)`) whose explanations are all at
    // decision level 0 so non-empty level-0 strings unit-propagate `x != ""` at level 0
    // instead of letting DPLL guess `x = ""` (guarded by `all_level_0(exp)` so speculative
    // splits at deep decision levels are untouched).
    if (state_.sent_lemma()) {
        auto all_level_0 = [](const std::vector<Literal>& lits) noexcept -> bool {
            for (Literal l : lits) {
                if (!l.is_null() && l.get_atom()->decide_level > 0) return false;
            }
            return true;
        };
        state_.rebuild_eqc_info();
        Term* emp = state_.mk_empty_string();
        std::vector<CCTerm*> eqcs_snap = state_.string_eqcs();
        for (CCTerm* rep : eqcs_snap) {
            EqcInfo* info = state_.get_eqc_info(rep);
            if (!info || !info->inferred_const || !all_level_0(info->inferred_const_exp)) continue;
            size_t clen = StringState::utf8_codepoint_len(
                info->inferred_const->as_const()->raw_string());
            if (info->length_term) {
                Term* clen_t = state_.mk_int(static_cast<int64_t>(clen));
                if (!state_.are_equal(info->length_term->flat_term(), clen_t)) {
                    std::vector<Literal> exp = info->inferred_const_exp;
                    if (info->inferred_const_base && info->length_arg &&
                        info->inferred_const_base != info->length_arg) {
                        state_.explain_eq(info->inferred_const_base, info->length_arg, exp);
                    }
                    if (all_level_0(exp)) {
                        state_.emit_lemma(exp, state_.th().mk_eq(info->length_term->flat_term(), clen_t));
                        if (state_.has_conflict()) return state_.take_conflict();
                    }
                }
            }
            if (clen > 0 && info->length_arg && info->inferred_const_base) {
                std::vector<Literal> exp = info->inferred_const_exp;
                if (info->inferred_const_base != info->length_arg) {
                    state_.explain_eq(info->inferred_const_base, info->length_arg, exp);
                }
                if (all_level_0(exp)) {
                    state_.emit_lemma(exp, state_.th().mk_not(
                        state_.th().mk_eq(info->length_arg->flat_term(), emp)));
                    if (state_.has_conflict()) return state_.take_conflict();
                }
            }
        }
        std::vector<CCAppTerm*> cats_snap = state_.concat_terms();
        for (CCAppTerm* app : cats_snap) {
            EqcInfo* info = state_.get_eqc_info(app);
            if (!info || !info->length_term || !info->length_arg || info->length_arg == app) {
                continue;
            }
            std::vector<Literal> exp;
            state_.explain_eq(info->length_arg, app, exp);
            if (!all_level_0(exp)) continue;
            Term* app_len = state_.mk_len(app->flat_term());
            if (!state_.are_equal(info->length_term->flat_term(), app_len)) {
                state_.emit_lemma(exp, state_.th().mk_eq(info->length_term->flat_term(), app_len));
                if (state_.has_conflict()) return state_.take_conflict();
            }
            // If `app` has a level-0 non-empty constant argument (e.g. `x = y ++ ";"`),
            // propagate `x != ""` at level 0!
            CCTerm* emp_cc = state_.cc().get_cc_term(emp);
            if (!emp_cc || !state_.are_disequal(info->length_arg, emp_cc)) {
                std::vector<Literal> cexp = exp;
                bool has_nonempty = false;
                for (CCTerm* a : app->args()) {
                    if (StringState::is_string_const(a->flat_term()) &&
                        !StringState::is_empty_string_const(a->flat_term())) {
                        has_nonempty = true;
                        break;
                    }
                    std::vector<Literal> tmp;
                    if (Term* ac = state_.explain_const_eqc(a, tmp);
                        ac && !StringState::is_empty_string_const(ac) && all_level_0(tmp)) {
                        has_nonempty = true;
                        cexp.insert(cexp.end(), tmp.begin(), tmp.end());
                        break;
                    }
                }
                if (has_nonempty) {
                    state_.emit_lemma(cexp, state_.th().mk_not(
                        state_.th().mk_eq(info->length_arg->flat_term(), emp)));
                    if (state_.has_conflict()) return state_.take_conflict();
                    // Also propagate `m != ""` for any level-0 equal member `m` in `app->rep()`
                    // that already has a `(= m "")` atom (prevents empty-first decisions on
                    // provably non-empty aliases like `x143 = x287 = x334 ++ ";"`).
                    for (CCTerm* m : app->rep()->members) {
                        if (!m || m == info->length_arg || !m->flat_term() ||
                            StringState::is_string_const(m->flat_term())) continue;
                        if (emp_cc && state_.are_disequal(m, emp_cc)) continue;
                        Term* eq_m_emp = state_.th().mk_eq(m->flat_term(), emp);
                        Literal lit = state_.clausifier().find_literal(eq_m_emp);
                        if (lit.is_null() || state_.engine().is_false(lit)) continue;
                        std::vector<Literal> mexp = cexp;
                        if (m != info->length_arg) state_.explain_eq(m, info->length_arg, mexp);
                        if (!all_level_0(mexp)) continue;
                        state_.emit_lemma(mexp, state_.th().mk_not(eq_m_emp));
                        if (state_.has_conflict()) return state_.take_conflict();
                    }
                }
            }
        }
    }
    return nullptr;
}

Clause* BaseSolver::check_const_eqc() {
    Term* emp = state_.mk_empty_string();

    // 1. Fixpoint propagation of constant EQCs across str.++ terms.
    bool changed = true;
    while (changed) {
        changed = false;
        for (CCAppTerm* app : state_.concat_terms()) {
            bool all_const = true;
            for (CCTerm* a : app->args()) {
                if (!state_.get_const_eqc(a)) {
                    all_const = false;
                    break;
                }
            }
            if (!all_const) continue;

            std::string merged_utf8;
            std::vector<Literal> exp;
            for (CCTerm* a : app->args()) {
                Term* ac = state_.explain_const_eqc(a, exp);
                if (!ac) {
                    all_const = false;
                    break;
                }
                merged_utf8.append(ac->as_const()->raw_string());
            }
            if (!all_const) continue;

            Term* folded = state_.mk_string_const_utf8(merged_utf8);
            EqcInfo* info = state_.get_eqc_info(app);
            if (!info) continue;

            if (info->inferred_const) {
                if (info->inferred_const->as_const()->raw_string() != merged_utf8) {
                    if (info->inferred_const_base && info->inferred_const_base != app) {
                        state_.explain_eq(app, info->inferred_const_base, exp);
                    }
                    exp.insert(exp.end(), info->inferred_const_exp.begin(), info->inferred_const_exp.end());
                    return state_.emit_conflict(exp);
                }
            } else {
                info->inferred_const = folded;
                info->inferred_const_base = app;
                info->inferred_const_exp = exp;
                changed = true;

                // If the folded constant already exists in CClosure (or is ""), merge it!
                if (CCTerm* fc = state_.cc().get_cc_term(folded)) {
                    if (!state_.are_equal(app, fc)) {
                        if (state_.are_disequal(app, fc)) {
                            state_.explain_diseq(app, fc, exp);
                            return state_.emit_conflict(exp);
                        }
                        state_.emit_lemma(exp, state_.th().mk_eq(app->flat_term(), folded));
                        if (state_.has_conflict()) return state_.take_conflict();
                        if (state_.sent_lemma()) return nullptr;
                    }
                }
            }
        }
    }

    // 2. Collapse singular concats: (str.++ "" x "") == x.
    for (CCAppTerm* app : state_.concat_terms()) {
        CCTerm* single_nonempty = nullptr;
        bool more_than_one = false;
        std::vector<Literal> exp;
        for (CCTerm* a : app->args()) {
            if (state_.explain_empty(a, exp)) {
                continue;
            }
            if (!single_nonempty) {
                single_nonempty = a;
            } else {
                more_than_one = true;
                break;
            }
        }
        if (more_than_one) continue;

        Term* target = single_nonempty ? single_nonempty->flat_term() : emp;
        CCTerm* target_cc = single_nonempty ? single_nonempty : state_.cc().get_cc_term(emp);
        if (target_cc && state_.are_equal(app, target_cc)) continue;
        if (target_cc && state_.are_disequal(app, target_cc)) {
            state_.explain_diseq(app, target_cc, exp);
            return state_.emit_conflict(exp);
        }
        state_.emit_lemma(exp, state_.th().mk_eq(app->flat_term(), target));
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma()) return nullptr;
    }

    // 3. Enforce constant <-> length agreement and len(x) = 0 => x = "" (batched across EQCs).
    bool emitted_const_len = false;
    for (CCTerm* rep : state_.string_eqcs()) {
        EqcInfo* info = state_.get_eqc_info(rep);
        if (!info) continue;

        if (info->inferred_const) {
            BigInt clen(static_cast<int64_t>(
                StringState::utf8_codepoint_len(info->inferred_const->as_const()->raw_string())));
            if (info->length_term) {
                Term* clen_t = state_.mk_int(clen);
                if (!state_.are_equal(info->length_term->flat_term(), clen_t)) {
                    std::vector<Literal> exp = info->inferred_const_exp;
                    if (info->inferred_const_base && info->length_arg &&
                        info->inferred_const_base != info->length_arg) {
                        state_.explain_eq(info->inferred_const_base, info->length_arg, exp);
                    }
                    if (state_.emit_lemma(exp, state_.th().mk_eq(info->length_term->flat_term(), clen_t))) {
                        emitted_const_len = true;
                    }
                    if (state_.has_conflict()) return state_.take_conflict();
                }
            }
        } else {
            // Defensive guard: if LinAr assigns a negative model value to str.len(rep), enforce >= 0.
            if (info->length_term) {
                BigInt lv;
                if (state_.get_int_model_value(info->length_term->flat_term(), lv) && lv.is_negative()) {
                    Term* ge0 = state_.mk_int_ge(info->length_term->flat_term(), state_.mk_int(0));
                    if (state_.emit_global_lemma(ge0)) {
                        if (state_.has_conflict()) return state_.take_conflict();
                        emitted_const_len = true;
                    }
                }
            }
            // Check if length is provably 0 => force rep == "".
            LenBounds b = state_.get_len_bounds(rep);
            if (b.has_ub && b.ub.is_zero()) {
                if (CCTerm* emp_cc = state_.cc().get_cc_term(emp)) {
                    if (state_.are_disequal(rep, emp_cc)) {
                        std::vector<Literal> exp = b.ub_reasons;
                        state_.explain_diseq(rep, emp_cc, exp);
                        return state_.emit_conflict(exp);
                    }
                }
                if (state_.emit_lemma(b.ub_reasons, state_.th().mk_eq(rep->flat_term(), emp))) {
                    emitted_const_len = true;
                }
                if (state_.has_conflict()) return state_.take_conflict();
            }
        }
    }
    if (emitted_const_len) return nullptr;

    return nullptr;
}

Clause* BaseSolver::check_cardinality() {
    // Partition String EQCs by their length model value (or provably equal length classes).
    // For Unicode alphabet |Sigma| = 196,608:
    //   length 0 -> at most 1 distinct EQC ("")
    //   length 1 -> at most 196,608 distinct EQCs
    //   length L -> at most 196,608^L distinct EQCs
    std::unordered_map<int64_t, std::vector<CCTerm*>> by_fixed_len;
    for (CCTerm* rep : state_.string_eqcs()) {
        BigInt lval;
        if (!state_.get_len_model_value(rep, lval)) continue;
        if (lval.is_negative() || lval > BigInt(4)) continue;
        by_fixed_len[lval.to_i64()].push_back(rep);
    }

    for (const auto& [len_val, group] : by_fixed_len) {
        const size_t m = group.size();
        if (m <= 1) continue;

        // Compute minimal required length len_need such that kAlphabetSize^len_need >= m.
        int64_t len_need = 0;
        uint64_t cap = 1;
        while (cap < m) {
            if (cap > UINT64_MAX / kAlphabetSize) {
                len_need = 100;
                break;
            }
            cap *= kAlphabetSize;
            ++len_need;
        }
        if (len_val >= len_need) continue;

        // First, try to merge any pair in `group` that is not yet known disequal.
        for (size_t i = 0; i < m; ++i) {
            for (size_t j = i + 1; j < m; ++j) {
                if (!state_.are_disequal(group[i], group[j])) {
                    Term* eq = state_.th().mk_eq(group[i]->flat_term(), group[j]->flat_term());
                    Term* split = state_.th().mk_or(eq, state_.th().mk_not(eq));
                    if (state_.emit_global_lemma(split, /*is_split=*/true)) {
                        if (state_.has_conflict()) return state_.take_conflict();
                        return nullptr;
                    }
                }
            }
        }

        // All pairs in `group` are pairwise disequal: enforce len >= len_need!
        // Special case len_val == 0: two distinct EQCs both have len == 0.
        std::vector<Literal> exp;
        bool all_bounds_proven = true;
        const BigInt len_val_big(len_val);
        for (size_t i = 0; i < m; ++i) {
            LenBounds b = state_.get_len_bounds(group[i]);
            if (b.has_ub && b.ub == len_val_big &&
                (len_val == 0 || (b.has_lb && b.lb == len_val_big))) {
                exp.insert(exp.end(), b.ub_reasons.begin(), b.ub_reasons.end());
                if (len_val > 0) {
                    exp.insert(exp.end(), b.lb_reasons.begin(), b.lb_reasons.end());
                }
            } else {
                all_bounds_proven = false;
            }
            for (size_t j = i + 1; j < m; ++j) {
                state_.explain_diseq(group[i], group[j], exp);
            }
        }
        if (all_bounds_proven) {
            return state_.emit_conflict(exp);
        }

        // Otherwise emit guarded cardinality lemma:
        //   (and (distinct g_0 ... g_{m-1}) (= len(g_i) len(g_0)) ...) => (>= len(g_0) len_need)
        std::vector<Term*> prem;
        std::vector<Term*> gterms;
        gterms.reserve(m);
        for (CCTerm* r : group) gterms.push_back(r->flat_term());
        prem.push_back(state_.th().mk_distinct(gterms));
        Term* l0 = state_.mk_len(gterms[0]);
        for (size_t i = 1; i < m; ++i) {
            prem.push_back(state_.th().mk_eq(state_.mk_len(gterms[i]), l0));
        }
        Term* concl = state_.mk_int_ge(l0, state_.mk_int(len_need));
        Term* lem = state_.th().mk_implies(state_.th().mk_and(prem), concl);
        if (state_.emit_global_lemma(lem)) {
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }
    }
    return nullptr;
}

} // namespace helix::strings
