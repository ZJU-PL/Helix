#include "theory/strings/extf_solver.hpp"

#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"

#include <algorithm>
#include <unordered_set>

namespace helix::strings {

namespace {

constexpr uint32_t kMaxSubstDepth = 12;
constexpr uint32_t kMaxExtfCheckDepth = 16;

bool is_in_re_op(std::string_view op) noexcept {
    return op == smtlib::STR_IN_RE || op == smtlib::STR_IN_RE_LEGACY;
}

} // namespace

ExtfSolver::ExtfSolver(StringState& state)
    : state_(state),
      rewriter_(state.th()),
      reductions_(state.th(),
                  [this](std::string_view tag, std::span<Term* const> key_args, Sort* sort) -> Term* {
                      return state_.get_or_create_skolem(tag, key_args, sort);
                  }) {}

void ExtfSolver::push() {
    branch_guards_marks_.push_back(branch_guards_undo_.size());
}

void ExtfSolver::pop() {
    if (branch_guards_marks_.empty()) return;
    const size_t mark = branch_guards_marks_.back();
    branch_guards_marks_.pop_back();
    while (branch_guards_undo_.size() > mark) {
        Term* t = branch_guards_undo_.back();
        branch_guards_undo_.pop_back();
        auto it = branch_guards_.find(t);
        if (it != branch_guards_.end() && !it->second.empty()) {
            it->second.pop_back();
            if (it->second.empty()) {
                branch_guards_.erase(it);
            }
        }
    }
}

void ExtfSolver::set_regex_matcher(RegexMatchFn fn) {
    rewriter_.set_regex_matcher(std::move(fn));
}

void ExtfSolver::ensure_int_ops_declared() {
    Sort* is = state_.int_sort();
    if (!is) return;
    Sort* p2[2] = {is, is};
    if (state_.th().get_function(smtlib::PLUS, p2) &&
        state_.th().get_function(smtlib::MINUS, p2) &&
        state_.th().get_function(smtlib::MUL, p2) &&
        state_.th().get_function(smtlib::LEQ, p2) &&
        state_.th().get_function(smtlib::LT, p2) &&
        state_.th().get_function(smtlib::GEQ, p2) &&
        state_.th().get_function(smtlib::GT, p2)) {
        return;
    }
    Term* z = state_.mk_int(0);
    (void)state_.mk_int_add(z, z);
    (void)state_.mk_int_sub(z, z);
    (void)state_.mk_int_mul(z, z);
    (void)state_.mk_int_le(z, z);
    (void)state_.mk_int_lt(z, z);
    (void)state_.mk_int_ge(z, z);
    (void)state_.mk_int_gt(z, z);
}

void ExtfSolver::dedup_lits(std::vector<Literal>& lits) {
    if (lits.size() <= 1) {
        if (lits.size() == 1 && lits[0].is_null()) lits.clear();
        return;
    }
    std::unordered_set<Literal, LiteralHash> seen;
    seen.reserve(lits.size());
    size_t w = 0;
    for (Literal l : lits) {
        if (!l.is_null() && seen.insert(l).second) {
            lits[w++] = l;
        }
    }
    lits.resize(w);
}

void ExtfSolver::append_lits(std::vector<Literal>& dst, const std::vector<Literal>& src) {
    dst.insert(dst.end(), src.begin(), src.end());
}

bool ExtfSolver::is_const_term(const Term* t, const Theory& th) {
    if (!t) return false;
    if (t == th.true_term() || t == th.false_term()) return true;
    if (StringState::is_string_const(t)) return true;
    BigInt iv;
    return StringRewriter::extract_int_const(t, iv);
}

bool ExtfSolver::same_const_value(const Term* a, const Term* b, const Theory& th) {
    if (a == b) return true;
    if (!a || !b) return false;
    if ((a == th.true_term() || a == th.false_term()) &&
        (b == th.true_term() || b == th.false_term())) {
        return a == b;
    }
    if (StringState::is_string_const(a) && StringState::is_string_const(b)) {
        return a->as_const()->raw_string() == b->as_const()->raw_string();
    }
    BigInt ia, ib;
    if (StringRewriter::extract_int_const(a, ia) && StringRewriter::extract_int_const(b, ib)) {
        return ia == ib;
    }
    return false;
}

bool ExtfSolver::contains_extf_op(const Term* t, uint32_t depth) {
    if (!t || depth > kMaxExtfCheckDepth) return false;
    if (!t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->function()->is_intern()) {
        std::string_view nm = app->function()->name();
        if (StringState::is_string_extf_name(nm) ||
            (StringState::is_string_predicate_name(nm) && !is_in_re_op(nm))) {
            return true;
        }
    }
    for (Term* p : app->parameters()) {
        if (contains_extf_op(p, depth + 1)) return true;
    }
    return false;
}

bool ExtfSolver::contains_internal_skolem(const Term* t, uint32_t depth) {
    if (!t || depth > kMaxExtfCheckDepth) return false;
    if (!t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->num_params() == 0 && app->function()->is_intern() &&
        app->function()->name().starts_with("@str_sk_")) {
        return true;
    }
    for (Term* p : app->parameters()) {
        if (contains_internal_skolem(p, depth + 1)) return true;
    }
    return false;
}

bool ExtfSolver::is_guardable_recursive_subterm(const Term* t) {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (!app->function()->is_intern()) return false;
    const std::string_view op = StringRewriter::canonical_op_name(app->function()->name());
    if (!StringReductions::is_recursive_op(op) &&
        op != smtlib::STR_CONTAINS &&
        op != smtlib::STR_FROM_CODE) {
        return false;
    }
    return contains_internal_skolem(t);
}

// ============================================================================
// Context-Dependent Substitution with Exact Explanations
// ============================================================================

Term* ExtfSolver::substitute_string_arg(int effort, Term* arg, CCTerm* cc_arg,
                                        std::vector<Literal>& exp, uint32_t depth) {
    if (!arg || depth > kMaxSubstDepth) return arg;
    if (StringState::is_string_const(arg)) return arg;

    CCTerm* ct = cc_arg ? cc_arg : state_.cc().get_cc_term(arg);

    // 1. Prefer known constant in EQC (valid at both effort 0 and effort 1).
    if (ct) {
        std::vector<Literal> cexp;
        if (Term* c = state_.explain_const_eqc(ct, cexp)) {
            append_lits(exp, cexp);
            return c;
        }
    }

    // 2. At effort >= 1, prefer CoreSolver NormalForm when available.
    if (effort >= 1 && ct && state_.has_normal_form(ct)) {
        std::vector<Literal> nf_exp;
        Term* ns = state_.get_normal_string(ct, nf_exp);
        if (ns && ns != arg) {
            append_lits(exp, nf_exp);
            return ns;
        }
    }

    // 3. If arg is a str.++ without a constant/NF, substitute its children piecewise
    //    (e.g. str.++(x, y) with y = "a" -> str.++(x, "a")).
    if (arg->is_application()) {
        const auto* app = arg->as_app();
        if (app->function()->is_intern() && app->function()->name() == smtlib::STR_CONCAT) {
            std::vector<Term*> parts;
            parts.reserve(app->num_params());
            std::vector<Literal> sub_exp;
            bool any_changed = false;
            CCAppTerm* cc_cat = (ct && ct->is_app()) ? ct->as_app() : nullptr;
            for (uint32_t i = 0; i < app->num_params(); ++i) {
                Term* ch = app->param(i);
                CCTerm* cc_ch = (cc_cat && i < cc_cat->num_args()) ? cc_cat->arg(i) : nullptr;
                Term* sch = substitute_string_arg(effort, ch, cc_ch, sub_exp, depth + 1);
                if (sch != ch) any_changed = true;
                parts.push_back(sch);
            }
            if (any_changed) {
                append_lits(exp, sub_exp);
                return rewriter_.mk_concat_norm(parts);
            }
        }
    }

    // 4. Fall back to EQC representative normalization so equal symbolic arguments
    //    collapse immediately (e.g. x = y /\ ~contains(x, y) -> conflict at effort 0).
    if (ct) {
        CCTerm* rep = ct->rep();
        if (rep && rep != ct && rep->flat_term() && rep->flat_term() != arg) {
            state_.explain_eq(ct, rep, exp);
            return rep->flat_term();
        }
    }

    return arg;
}

Term* ExtfSolver::substitute_int_arg(int effort, Term* arg, CCTerm* cc_arg,
                                     std::vector<Literal>& exp, uint32_t depth) {
    if (!arg || depth > kMaxSubstDepth) return arg;
    BigInt iv;
    if (StringRewriter::extract_int_const(arg, iv)) return arg;

    CCTerm* ct = cc_arg ? cc_arg : state_.cc().get_cc_term(arg);

    // 1. Check CClosure EQC for an integer constant or a tightly-bounded LinVar.
    if (ct) {
        CCTerm* rep = ct->rep();
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (!ft) continue;
            if (StringRewriter::extract_int_const(ft, iv)) {
                state_.explain_eq(ct, m, exp);
                return state_.mk_int(iv);
            }
        }
        for (CCTerm* m : rep->members) {
            Term* ft = m->flat_term();
            if (!ft) continue;
            LinVar* lv = state_.linar().find_base_var(ft);
            if (lv && lv->is_int &&
                lv->lower.is_finite() && lv->upper.is_finite() &&
                lv->lower == lv->upper && lv->lower.eps() == 0 &&
                lv->lower.real().is_integral() &&
                !lv->lower_reason.is_null() && !lv->upper_reason.is_null() &&
                state_.engine().is_true(lv->lower_reason) &&
                state_.engine().is_true(lv->upper_reason)) {
                state_.explain_eq(ct, m, exp);
                exp.push_back(lv->lower_reason);
                if (lv->upper_reason != lv->lower_reason) {
                    exp.push_back(lv->upper_reason);
                }
                return state_.mk_int(lv->lower.real().numerator());
            }
        }
    } else {
        LinVar* lv = state_.linar().find_base_var(arg);
        if (lv && lv->is_int &&
            lv->lower.is_finite() && lv->upper.is_finite() &&
            lv->lower == lv->upper && lv->lower.eps() == 0 &&
            lv->lower.real().is_integral() &&
            !lv->lower_reason.is_null() && !lv->upper_reason.is_null() &&
            state_.engine().is_true(lv->lower_reason) &&
            state_.engine().is_true(lv->upper_reason)) {
            exp.push_back(lv->lower_reason);
            if (lv->upper_reason != lv->lower_reason) {
                exp.push_back(lv->upper_reason);
            }
            return state_.mk_int(lv->lower.real().numerator());
        }
    }

    // 2. Fold (str.len s) via constant EQC or NormalForm, and propagate substitutions inside +/-/*.
    if (arg->is_application()) {
        const auto* app = arg->as_app();
        if (app->function()->is_intern()) {
            std::string_view fn = app->function()->name();
            if (fn == smtlib::STR_LEN && app->num_params() == 1) {
                CCTerm* cs = state_.cc().get_cc_term(app->param(0));
                std::vector<Literal> cexp;
                if (Term* c = state_.explain_const_eqc(cs, cexp)) {
                    append_lits(exp, cexp);
                    return state_.mk_int(
                        static_cast<int64_t>(StringState::utf8_codepoint_len(c->as_const()->raw_string())));
                }
                if (effort >= 1 && cs && state_.has_normal_form(cs)) {
                    std::vector<Literal> nf_exp;
                    Term* ns = state_.get_normal_string(cs, nf_exp);
                    if (ns && ns != app->param(0)) {
                        append_lits(exp, nf_exp);
                        return state_.mk_len(ns);
                    }
                }
            } else if (fn == smtlib::PLUS && app->num_params() >= 2) {
                BigInt sum(0);
                std::vector<Literal> sub_exp;
                std::vector<Term*> new_ch;
                new_ch.reserve(app->num_params());
                bool all_const = true;
                bool any_changed = false;
                for (Term* ch : app->parameters()) {
                    Term* sch = substitute_int_arg(effort, ch, nullptr, sub_exp, depth + 1);
                    if (sch != ch) any_changed = true;
                    new_ch.push_back(sch);
                    BigInt cv;
                    if (all_const) {
                        if (StringRewriter::extract_int_const(sch, cv)) sum = sum + cv;
                        else all_const = false;
                    }
                }
                if (all_const) {
                    append_lits(exp, sub_exp);
                    return state_.mk_int(sum);
                }
                if (any_changed) {
                    append_lits(exp, sub_exp);
                    return state_.th().term(app->function(), new_ch);
                }
            } else if (fn == smtlib::MINUS && app->num_params() >= 1) {
                std::vector<Literal> sub_exp;
                std::vector<Term*> new_ch;
                new_ch.reserve(app->num_params());
                Term* s0 = substitute_int_arg(effort, app->param(0), nullptr, sub_exp, depth + 1);
                new_ch.push_back(s0);
                bool any_changed = (s0 != app->param(0));
                BigInt acc;
                bool all_const = StringRewriter::extract_int_const(s0, acc);
                if (app->num_params() == 1) {
                    if (all_const) {
                        append_lits(exp, sub_exp);
                        return state_.mk_int(-acc);
                    }
                    if (any_changed) {
                        append_lits(exp, sub_exp);
                        return state_.th().term(app->function(), new_ch);
                    }
                } else {
                    for (uint32_t i = 1; i < app->num_params(); ++i) {
                        Term* si = substitute_int_arg(effort, app->param(i), nullptr, sub_exp, depth + 1);
                        if (si != app->param(i)) any_changed = true;
                        new_ch.push_back(si);
                        BigInt cv;
                        if (all_const) {
                            if (StringRewriter::extract_int_const(si, cv)) acc = acc - cv;
                            else all_const = false;
                        }
                    }
                    if (all_const) {
                        append_lits(exp, sub_exp);
                        return state_.mk_int(acc);
                    }
                    if (any_changed) {
                        append_lits(exp, sub_exp);
                        return state_.th().term(app->function(), new_ch);
                    }
                }
            } else if (fn == smtlib::MUL && app->num_params() >= 2) {
                BigInt prod(1);
                std::vector<Literal> sub_exp;
                bool all_const = true;
                for (Term* ch : app->parameters()) {
                    Term* sch = substitute_int_arg(effort, ch, nullptr, sub_exp, depth + 1);
                    BigInt cv;
                    if (!StringRewriter::extract_int_const(sch, cv)) {
                        all_const = false;
                        break;
                    }
                    prod = prod * cv;
                }
                if (all_const) {
                    append_lits(exp, sub_exp);
                    return state_.mk_int(prod);
                }
            }
        }
    }

    // 3. Prefer a simple `(str.len x)` member in the EQC (e.g. `idx == str.len(io_pre)`)
    //    so downstream `str.substr(io_pre ++ c ++ io_post, ...)` collapses without Skolems!
    if (ct) {
        auto is_simple_len = [](const Term* t) -> bool {
            if (!t || !t->is_application() || !t->as_app()->function()->is_intern()) return false;
            std::string_view fn = t->as_app()->function()->name();
            if (fn == smtlib::STR_LEN && t->as_app()->num_params() == 1 &&
                !contains_extf_op(t->as_app()->param(0))) {
                return true;
            }
            if (fn == smtlib::PLUS && t->as_app()->num_params() == 2) {
                Term* p0 = t->as_app()->param(0);
                Term* p1 = t->as_app()->param(1);
                BigInt cv;
                auto is_sl = [](const Term* x) {
                    return x && x->is_application() && x->as_app()->function()->is_intern() &&
                           x->as_app()->function()->name() == smtlib::STR_LEN &&
                           x->as_app()->num_params() == 1 &&
                           !contains_extf_op(x->as_app()->param(0));
                };
                return (StringRewriter::extract_int_const(p0, cv) && is_sl(p1)) ||
                       (StringRewriter::extract_int_const(p1, cv) && is_sl(p0));
            }
            return false;
        };
        if (effort >= 1 && !is_simple_len(arg)) {
            CCTerm* best_m = nullptr;
            for (CCTerm* m : ct->rep()->members) {
                Term* ft = m->flat_term();
                if (ft && ft != arg && is_simple_len(ft)) {
                    best_m = m;
                    if (ft->as_app()->function()->name() == smtlib::STR_LEN) break;
                }
            }
            if (best_m) {
                state_.explain_eq(ct, best_m, exp);
                return substitute_int_arg(effort, best_m->flat_term(), best_m, exp, depth + 1);
            }
        }
        CCTerm* rep = ct->rep();
        if (rep && rep != ct && rep->flat_term() && rep->flat_term() != arg) {
            state_.explain_eq(ct, rep, exp);
            return rep->flat_term();
        }
    }

    return arg;
}

Term* ExtfSolver::substitute_regex_arg(int effort, Term* arg,
                                       std::vector<Literal>& exp, uint32_t depth) {
    if (!arg || depth > kMaxSubstDepth || !arg->is_application()) return arg;
    const auto* app = arg->as_app();
    if (!app->function()->is_intern()) return arg;

    std::string_view fn = StringRewriter::canonical_op_name(app->function()->name());
    if (fn == smtlib::STR_TO_RE && app->num_params() == 1) {
        std::vector<Literal> sub_exp;
        Term* s = substitute_string_arg(effort, app->param(0), nullptr, sub_exp, depth + 1);
        if (s != app->param(0)) {
            append_lits(exp, sub_exp);
            Term* p[1] = {s};
            return state_.th().term(smtlib::STR_TO_RE, p);
        }
        return arg;
    }

    if (fn == smtlib::RE_CONCAT || fn == smtlib::RE_UNION || fn == smtlib::RE_INTER ||
        fn == smtlib::RE_DIFF || fn == smtlib::RE_STAR || fn == smtlib::RE_PLUS ||
        fn == smtlib::RE_OPT || fn == smtlib::RE_COMP || fn == smtlib::RE_POWER ||
        fn == smtlib::RE_LOOP) {
        std::vector<Term*> new_args;
        new_args.reserve(app->num_params());
        std::vector<Literal> sub_exp;
        bool changed = false;
        for (Term* ch : app->parameters()) {
            Term* sch = substitute_regex_arg(effort, ch, sub_exp, depth + 1);
            if (sch != ch) changed = true;
            new_args.push_back(sch);
        }
        if (changed) {
            append_lits(exp, sub_exp);
            return state_.th().term(app->function(), new_args);
        }
    }
    return arg;
}

Term* ExtfSolver::substitute_arg(int effort, Term* arg, CCTerm* cc_arg,
                                 std::vector<Literal>& exp, uint32_t depth) {
    if (!arg || depth > kMaxSubstDepth) return arg;
    Sort* rs = arg->sort()->real_sort();
    if (rs->is_string_sort()) {
        return substitute_string_arg(effort, arg, cc_arg, exp, depth);
    }
    if (rs->is_int_sort()) {
        return substitute_int_arg(effort, arg, cc_arg, exp, depth);
    }
    if (rs->is_reglan_sort()) {
        return substitute_regex_arg(effort, arg, exp, depth);
    }
    if (rs->is_bool_sort()) {
        if (arg == state_.th().true_term() || arg == state_.th().false_term()) return arg;
        Literal lit = state_.clausifier().find_literal(arg);
        if (!lit.is_null()) {
            if (state_.engine().is_true(lit)) {
                exp.push_back(lit);
                return state_.th().true_term();
            }
            if (state_.engine().is_false(lit)) {
                exp.push_back(lit.negate());
                return state_.th().false_term();
            }
        }
    }
    return arg;
}

Term* ExtfSolver::explain_term_const(Term* t, CCTerm* ct, std::vector<Literal>& out_exp) const {
    if (!t) return nullptr;
    Sort* rs = t->sort()->real_sort();
    if (rs->is_string_sort()) {
        return state_.explain_const_eqc(ct ? ct : state_.cc().get_cc_term(t), out_exp);
    }
    if (rs->is_int_sort()) {
        BigInt iv;
        if (StringRewriter::extract_int_const(t, iv)) return t;
        CCTerm* c = ct ? ct : state_.cc().get_cc_term(t);
        if (c) {
            for (CCTerm* m : c->rep()->members) {
                Term* ft = m->flat_term();
                if (ft && StringRewriter::extract_int_const(ft, iv)) {
                    state_.explain_eq(c, m, out_exp);
                    return ft;
                }
            }
        }
    }
    return nullptr;
}

bool ExtfSolver::explain_int_eq_const(Term* t, CCTerm* ct, BigInt& out_k,
                                      std::vector<Literal>& out_exp) const {
    if (!t) return false;
    if (StringRewriter::extract_int_const(t, out_k)) return true;
    CCTerm* c = ct ? ct : state_.cc().get_cc_term(t);
    if (c) {
        for (CCTerm* m : c->rep()->members) {
            Term* ft = m->flat_term();
            if (ft && StringRewriter::extract_int_const(ft, out_k)) {
                state_.explain_eq(c, m, out_exp);
                return true;
            }
        }
        for (CCTerm* m : c->rep()->members) {
            Term* ft = m->flat_term();
            if (!ft) continue;
            LinVar* lv = state_.linar().find_base_var(ft);
            if (lv && lv->is_int &&
                lv->lower.is_finite() && lv->upper.is_finite() &&
                lv->lower == lv->upper && lv->lower.eps() == 0 &&
                lv->lower.real().is_integral() &&
                !lv->lower_reason.is_null() && !lv->upper_reason.is_null() &&
                state_.engine().is_true(lv->lower_reason) &&
                state_.engine().is_true(lv->upper_reason)) {
                state_.explain_eq(c, m, out_exp);
                out_exp.push_back(lv->lower_reason);
                if (lv->upper_reason != lv->lower_reason) {
                    out_exp.push_back(lv->upper_reason);
                }
                out_k = lv->lower.real().numerator();
                return true;
            }
        }
    } else {
        LinVar* lv = state_.linar().find_base_var(t);
        if (lv && lv->is_int &&
            lv->lower.is_finite() && lv->upper.is_finite() &&
            lv->lower == lv->upper && lv->lower.eps() == 0 &&
            lv->lower.real().is_integral() &&
            !lv->lower_reason.is_null() && !lv->upper_reason.is_null() &&
            state_.engine().is_true(lv->lower_reason) &&
            state_.engine().is_true(lv->upper_reason)) {
            out_exp.push_back(lv->lower_reason);
            if (lv->upper_reason != lv->lower_reason) {
                out_exp.push_back(lv->upper_reason);
            }
            out_k = lv->lower.real().numerator();
            return true;
        }
    }
    return false;
}

bool ExtfSolver::is_len_lt_entailed_linar(CCTerm* short_cc, CCTerm* long_cc,
                                          Term* short_t, Term* long_t) const {
    auto probe_pair = [&](Term* ls, Term* ll) -> bool {
        if (!ls || !ll) return false;
        SMTAffineTerm diff = SMTAffineTerm::from_term(ls);
        diff.add(Rational::mone(), SMTAffineTerm::from_term(ll));
        Rational offset, scale;
        LinVar* lv = state_.linar().find_existing_affine_var(diff, offset, scale);
        if (!lv || scale.is_zero()) return false;
        if (!scale.is_negative()) {
            if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
                state_.engine().is_true(lv->upper_reason)) {
                Rational hi = scale.mul(lv->upper.real()).add(offset);
                if (hi.is_negative() || (hi.is_zero() && lv->upper.eps() < 0)) {
                    return true;
                }
            }
        } else {
            if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
                state_.engine().is_true(lv->lower_reason)) {
                Rational hi = scale.mul(lv->lower.real()).add(offset);
                if (hi.is_negative() || (hi.is_zero() && lv->lower.eps() > 0)) {
                    return true;
                }
            }
        }
        return false;
    };

    Term* direct_ls = short_t ? state_.mk_len(short_t) : nullptr;
    Term* direct_ll = long_t ? state_.mk_len(long_t) : nullptr;
    if (probe_pair(direct_ls, direct_ll)) return true;

    const EqcInfo* is = short_cc ? state_.get_eqc_info(short_cc) : nullptr;
    const EqcInfo* il = long_cc ? state_.get_eqc_info(long_cc) : nullptr;
    if (is && il && is->length_term && il->length_term) {
        Term* eqc_ls = is->length_term->flat_term();
        Term* eqc_ll = il->length_term->flat_term();
        if ((eqc_ls != direct_ls || eqc_ll != direct_ll) && probe_pair(eqc_ls, eqc_ll)) {
            return true;
        }
    }
    return false;
}

std::optional<bool> ExtfSolver::eval_int_lt_const_linar(
    Term* t, CCTerm* ct, const BigInt& k, std::vector<Literal>* out_reasons) const {
    if (!t) return std::nullopt;
    BigInt iv;
    if (StringRewriter::extract_int_const(t, iv)) {
        return iv < k;
    }
    const Rational rk = Rational::value_of(k);
    auto check_lv = [&](Term* term, CCTerm* member_cc) -> std::optional<bool> {
        LinVar* lv = state_.linar().find_base_var(term);
        if (!lv || !lv->is_int) return std::nullopt;
        if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
            state_.engine().is_true(lv->upper_reason)) {
            const Rational& ub = lv->upper.real();
            if (ub < rk || (ub == rk && lv->upper.eps() < 0)) {
                if (out_reasons) {
                    if (ct && member_cc && ct != member_cc) state_.explain_eq(ct, member_cc, *out_reasons);
                    out_reasons->push_back(lv->upper_reason);
                }
                return true;
            }
        }
        if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
            state_.engine().is_true(lv->lower_reason)) {
            const Rational& lb = lv->lower.real();
            if (lb > rk || (lb == rk && lv->lower.eps() >= 0)) {
                if (out_reasons) {
                    if (ct && member_cc && ct != member_cc) state_.explain_eq(ct, member_cc, *out_reasons);
                    out_reasons->push_back(lv->lower_reason);
                }
                return false;
            }
        }
        return std::nullopt;
    };

    if (auto r = check_lv(t, ct); r.has_value()) return r;
    CCTerm* c = ct ? ct : state_.cc().get_cc_term(t);
    if (c) {
        for (CCTerm* m : c->rep()->members) {
            if (!m->flat_term()) continue;
            if (StringRewriter::extract_int_const(m->flat_term(), iv)) {
                if (out_reasons) state_.explain_eq(c, m, *out_reasons);
                return iv < k;
            }
            if (auto r = check_lv(m->flat_term(), m); r.has_value()) return r;
        }
    }
    return std::nullopt;
}

Clause* ExtfSolver::check_extf_const_inversion(ApplicationTerm* n, CCAppTerm* cc_app) {
    if (!n || !cc_app || !n->function()->is_intern() || n->num_params() != 1) return nullptr;
    const std::string_view op = StringRewriter::canonical_op_name(n->function()->name());
    Term* arg = n->param(0);
    CCTerm* cc_arg = (cc_app->num_args() == 1) ? cc_app->arg(0) : nullptr;

    // 1. str.from_int(arg) = const_str
    //    - ""           <=> arg < 0
    //    - "0" | [1-9][0-9]*  <=> arg = decimal(const_str)
    //    - anything else => UNSAT (conflict)
    if (op == smtlib::STR_FROM_INT) {
        std::vector<Literal> cexp;
        Term* c = state_.explain_const_eqc(cc_app, cexp);
        if (!c) return nullptr;
        UString u = from_utf8(c->as_const()->raw_string());
        if (u.empty()) {
            std::vector<Literal> lreasons;
            auto lt0 = eval_int_lt_const_linar(arg, cc_arg, BigInt(0), &lreasons);
            if (lt0.has_value()) {
                if (*lt0) {
                    state_.mark_simplified_this_check(n);
                    return nullptr;
                }
                append_lits(cexp, lreasons);
                dedup_lits(cexp);
                return state_.emit_conflict(cexp);
            }
            Term* lt0_term = state_.mk_int_lt(arg, state_.mk_int(0));
            if (auto ev = eval_cond_term(lt0_term); ev.has_value() && *ev) {
                state_.mark_simplified_this_check(n);
                return nullptr;
            }
            dedup_lits(cexp);
            state_.emit_lemma(cexp, lt0_term, /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }

        // Verify canonical SMT-LIB 2.6 decimal representation (no leading zeros except "0").
        bool valid_canon = true;
        if (u.size() > 1 && u[0] == '0') {
            valid_canon = false;
        } else {
            for (uint32_t cp : u) {
                if (!is_ascii_digit(cp)) {
                    valid_canon = false;
                    break;
                }
            }
        }
        if (!valid_canon) {
            dedup_lits(cexp);
            return state_.emit_conflict(cexp);
        }

        std::string digits;
        digits.reserve(u.size());
        for (uint32_t cp : u) digits.push_back(static_cast<char>(cp));
        BigInt val(digits, 10);

        if (is_int_entailed_equal(arg, cc_arg, val)) {
            state_.mark_simplified_this_check(n);
            return nullptr;
        }
        if (Clause* cfl = check_int_const_conflict(arg, cc_arg, val, cexp)) {
            return cfl;
        }
        Term* val_t = state_.mk_int(val);
        if (state_.are_disequal(arg, val_t)) {
            state_.explain_diseq(arg, val_t, cexp);
            dedup_lits(cexp);
            return state_.emit_conflict(cexp);
        }
        dedup_lits(cexp);
        state_.emit_lemma(cexp, state_.th().mk_eq(arg, val_t), /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    // 2. str.from_code(arg) = const_str
    //    - ""       <=> arg < 0 \/ arg > kMaxCodePoint
    //    - 1-char c <=> arg = code(c)
    //    - len >= 2 => UNSAT (conflict)
    if (op == smtlib::STR_FROM_CODE) {
        std::vector<Literal> cexp;
        Term* c = state_.explain_const_eqc(cc_app, cexp);
        if (!c) return nullptr;
        UString u = from_utf8(c->as_const()->raw_string());
        if (u.size() > 1) {
            dedup_lits(cexp);
            return state_.emit_conflict(cexp);
        }
        if (u.size() == 1) {
            BigInt val(static_cast<int64_t>(u[0]));
            if (is_int_entailed_equal(arg, cc_arg, val)) {
                state_.mark_simplified_this_check(n);
                return nullptr;
            }
            if (Clause* cfl = check_int_const_conflict(arg, cc_arg, val, cexp)) {
                return cfl;
            }
            Term* val_t = state_.mk_int(val);
            if (state_.are_disequal(arg, val_t)) {
                state_.explain_diseq(arg, val_t, cexp);
                dedup_lits(cexp);
                return state_.emit_conflict(cexp);
            }
            dedup_lits(cexp);
            state_.emit_lemma(cexp, state_.th().mk_eq(arg, val_t), /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
            return nullptr;
        }
        std::vector<Literal> r_lo, r_hi;
        auto lt0 = eval_int_lt_const_linar(arg, cc_arg, BigInt(0), &r_lo);
        auto lt_cap = eval_int_lt_const_linar(
            arg, cc_arg, BigInt(static_cast<int64_t>(kMaxCodePoint) + 1), &r_hi);
        if ((lt0.has_value() && *lt0) || (lt_cap.has_value() && !*lt_cap)) {
            state_.mark_simplified_this_check(n);
            return nullptr;
        }
        if (lt0.has_value() && !*lt0 && lt_cap.has_value() && *lt_cap) {
            append_lits(cexp, r_lo);
            append_lits(cexp, r_hi);
            dedup_lits(cexp);
            return state_.emit_conflict(cexp);
        }
        Term* out_range = state_.th().mk_or(
            state_.mk_int_lt(arg, state_.mk_int(0)),
            state_.mk_int_gt(arg, state_.mk_int(static_cast<int64_t>(kMaxCodePoint))));
        dedup_lits(cexp);
        state_.emit_lemma(cexp, out_range, /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    // 3. str.to_int(arg) = k (or < -1)
    //    - k < -1 => UNSAT (conflict)
    //    - k = -1 <=> ~(arg in [0-9]+)
    //    - k = 0  <=> arg in "0"+
    //    - k > 0  <=> arg in ("0"* ++ decimal(k))
    if (op == smtlib::STR_TO_INT) {
        // Eager zero-Skolem pure-LIA length-magnitude bounds (demand-driven on LinArSolve bounds):
        //   - Always emit `t >= -1` and `len(arg) <= 0 => t = -1` (reuses BaseSolver's len <= 0 atom).
        //   - Emit `len(arg) <= k => t <= 10^k - 1` (k=1..3) ONLY when LinArSolve has a lower bound
        //     `t >= 10^k` (or `len(arg) <= k` is already known), so we immediately unit-propagate
        //     `len(arg) >= k+1` / `t <= 10^k - 1` without introducing spurious undecided length atoms
        //     on unconstrained `str.to_int` terms (like `str.from_int(str.to_int(s))`)!
        Term* neg1_t = state_.mk_int(-1);
        Term* ge_neg1 = state_.mk_int_ge(n, neg1_t);
        if (state_.clausifier().find_literal(ge_neg1).is_null()) {
            Term* len_arg = state_.mk_len(arg);
            Term* zero = state_.mk_int(0);
            state_.emit_global_lemma(ge_neg1, /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
            state_.emit_global_lemma(
                state_.th().mk_implies(state_.mk_int_le(len_arg, zero), state_.th().mk_eq(n, neg1_t)),
                /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
        }
        // Check demand-driven decimal length bounds for k = 1, 2, 3 (10, 100, 1000).
        {
            static constexpr int64_t kPow10[3] = {10, 100, 1000};
            CCTerm* arg_cc = state_.cc().get_cc_term(arg);
            LenBounds lb_arg = arg_cc ? state_.get_len_bounds(arg_cc) : LenBounds{};
            for (int k = 1; k <= 3; ++k) {
                const int64_t max_val = kPow10[k - 1] - 1;
                auto lt_next = eval_int_lt_const_linar(n, cc_app, BigInt(max_val + 1));
                const bool have_ub_k = lb_arg.has_ub && lb_arg.ub <= BigInt(k);
                if ((lt_next.has_value() && !*lt_next) || have_ub_k) {
                    Term* len_arg = state_.mk_len(arg);
                    Term* imp = state_.th().mk_implies(
                        state_.mk_int_le(len_arg, state_.mk_int(k)),
                        state_.mk_int_le(n, state_.mk_int(max_val)));
                    state_.emit_global_lemma(imp, /*is_split=*/false);
                    if (state_.has_conflict()) return state_.take_conflict();
                }
            }
        }

        std::vector<Literal> lt_neg1_r;
        auto lt_neg1 = eval_int_lt_const_linar(n, cc_app, BigInt(-1), &lt_neg1_r);
        if (lt_neg1.has_value() && *lt_neg1) {
            dedup_lits(lt_neg1_r);
            return state_.emit_conflict(lt_neg1_r);
        }

        BigInt kv;
        std::vector<Literal> cexp;
        if (!explain_int_eq_const(n, cc_app, kv, cexp)) return nullptr;
        if (kv < BigInt(-1)) {
            dedup_lits(cexp);
            return state_.emit_conflict(cexp);
        }

        Term* re_target = nullptr;
        bool want_pos = true;
        if (kv == BigInt(-1)) {
            Term* rargs[2] = {state_.mk_string_const_utf8("0"), state_.mk_string_const_utf8("9")};
            Term* digit_re = state_.th().term(smtlib::RE_RANGE, rargs);
            Term* parg[1] = {digit_re};
            re_target = state_.th().term(smtlib::RE_PLUS, parg);
            want_pos = false;
        } else if (kv.is_zero()) {
            Term* zarg[1] = {state_.mk_string_const_utf8("0")};
            Term* z_re = state_.th().term(smtlib::STR_TO_RE, zarg);
            Term* parg[1] = {z_re};
            re_target = state_.th().term(smtlib::RE_PLUS, parg);
            want_pos = true;
        } else {
            Term* zarg[1] = {state_.mk_string_const_utf8("0")};
            Term* z_re = state_.th().term(smtlib::STR_TO_RE, zarg);
            Term* sarg[1] = {z_re};
            Term* z_star = state_.th().term(smtlib::RE_STAR, sarg);
            Term* karg[1] = {state_.mk_string_const_utf8(kv.to_string())};
            Term* k_re = state_.th().term(smtlib::STR_TO_RE, karg);
            Term* cargs[2] = {z_star, k_re};
            re_target = state_.th().term(smtlib::RE_CONCAT, cargs);
            want_pos = true;
        }

        Term* mem_term = state_.mk_in_re(arg, re_target);
        Literal mem_lit = state_.clausifier().find_literal(mem_term);
        if (!mem_lit.is_null()) {
            if (want_pos && state_.engine().is_true(mem_lit)) {
                state_.mark_simplified_this_check(n);
                return nullptr;
            }
            if (!want_pos && state_.engine().is_false(mem_lit)) {
                state_.mark_simplified_this_check(n);
                return nullptr;
            }
            if (want_pos && state_.engine().is_false(mem_lit)) {
                cexp.push_back(mem_lit.negate());
                dedup_lits(cexp);
                return state_.emit_conflict(cexp);
            }
            if (!want_pos && state_.engine().is_true(mem_lit)) {
                cexp.push_back(mem_lit);
                dedup_lits(cexp);
                return state_.emit_conflict(cexp);
            }
        }
        dedup_lits(cexp);
        Term* concl = want_pos ? mem_term : state_.th().mk_not(mem_term);
        state_.emit_lemma(cexp, concl, /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    return nullptr;
}

bool ExtfSolver::is_int_entailed_equal(Term* n, CCTerm* cc_n, const BigInt& k) const {
    Term* kt = state_.mk_int(k);
    if (state_.are_equal(n, kt)) return true;

    Term* eq_t = state_.th().mk_eq(n, kt);
    Literal eq_lit = state_.clausifier().find_literal(eq_t);
    if (!eq_lit.is_null() && state_.engine().is_true(eq_lit)) return true;

    const Rational rk = Rational::value_of(k);
    auto check_lv = [&](Term* term) -> bool {
        LinVar* lv = state_.linar().find_base_var(term);
        return lv && lv->is_int &&
               lv->lower.is_finite() && lv->upper.is_finite() &&
               lv->lower == lv->upper && lv->lower.eps() == 0 &&
               lv->lower.real() == rk;
    };
    if (check_lv(n)) return true;
    CCTerm* c = cc_n ? cc_n : state_.cc().get_cc_term(n);
    if (c) {
        for (CCTerm* m : c->rep()->members) {
            if (m->flat_term() && check_lv(m->flat_term())) return true;
        }
    }
    return false;
}

Clause* ExtfSolver::check_int_const_conflict(Term* n, CCTerm* cc_n, const BigInt& k,
                                             std::vector<Literal>& exp) {
    const Rational rk = Rational::value_of(k);
    auto check_lv = [&](Term* term, CCTerm* member_cc) -> Clause* {
        LinVar* lv = state_.linar().find_base_var(term);
        if (!lv || !lv->is_int) return nullptr;
        if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
            state_.engine().is_true(lv->lower_reason)) {
            const Rational& lb = lv->lower.real();
            const bool violated = (rk < lb) || (rk == lb && lv->lower.eps() > 0);
            if (violated) {
                if (cc_n && member_cc && cc_n != member_cc) {
                    state_.explain_eq(cc_n, member_cc, exp);
                }
                exp.push_back(lv->lower_reason);
                dedup_lits(exp);
                return state_.emit_conflict(exp);
            }
        }
        if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
            state_.engine().is_true(lv->upper_reason)) {
            const Rational& ub = lv->upper.real();
            const bool violated = (rk > ub) || (rk == ub && lv->upper.eps() < 0);
            if (violated) {
                if (cc_n && member_cc && cc_n != member_cc) {
                    state_.explain_eq(cc_n, member_cc, exp);
                }
                exp.push_back(lv->upper_reason);
                dedup_lits(exp);
                return state_.emit_conflict(exp);
            }
        }
        return nullptr;
    };

    if (Clause* c = check_lv(n, cc_n)) return c;
    CCTerm* ct = cc_n ? cc_n : state_.cc().get_cc_term(n);
    if (ct) {
        for (CCTerm* m : ct->rep()->members) {
            if (m->flat_term()) {
                if (Clause* c = check_lv(m->flat_term(), m)) return c;
            }
        }
    }
    return nullptr;
}

// ============================================================================
// ============================================================================
// Fast Ground Constant Folding (check_ground_const_fold)
// ============================================================================

Clause* ExtfSolver::check_ground_const_fold() {
    if (!state_.config().strings_exp) return nullptr;
    if (state_.extf_terms().empty()) return nullptr;

    ensure_int_ops_declared();

    // Only fold terms whose arguments are ALL already concrete constants in CClosure / LinAr,
    // caching sn -> nr so long chains of large constants (e.g. 1MB str.replace/indexof chains)
    // evaluate each step exactly once at level 0 before BaseSolver emits x = "" split atoms!
    for (CCAppTerm* cc_app : state_.extf_terms()) {
        if (!cc_app || !cc_app->flat_term() || !cc_app->flat_term()->is_application()) continue;
        ApplicationTerm* n = cc_app->flat_term()->as_app();
        std::string_view op = StringRewriter::canonical_op_name(n->function()->name());
        if (op == smtlib::STR_TO_CODE) continue;

        bool all_const = true;
        std::vector<Literal> exp;
        std::vector<Term*> schildren;
        schildren.reserve(n->num_params());
        bool changed = false;

        for (uint32_t i = 0; i < n->num_params(); ++i) {
            Term* arg = n->param(i);
            CCTerm* cc_arg = (i < cc_app->num_args()) ? cc_app->arg(i) : nullptr;
            Sort* sr = arg->sort()->real_sort();
            if (sr->is_string_sort()) {
                if (StringState::is_string_const(arg)) {
                    schildren.push_back(arg);
                } else {
                    CCTerm* ct = cc_arg ? cc_arg : state_.cc().get_cc_term(arg);
                    if (!ct || !state_.get_const_eqc(ct)) { all_const = false; break; }
                    std::vector<Literal> cexp;
                    Term* c = state_.explain_const_eqc(ct, cexp);
                    if (!c) { all_const = false; break; }
                    append_lits(exp, cexp);
                    schildren.push_back(c);
                    changed = true;
                }
            } else if (sr->is_int_sort()) {
                BigInt iv;
                if (StringRewriter::extract_int_const(arg, iv)) {
                    schildren.push_back(arg);
                } else {
                    Term* sarg = substitute_int_arg(0, arg, cc_arg, exp, 0);
                    if (!StringRewriter::extract_int_const(sarg, iv)) { all_const = false; break; }
                    schildren.push_back(sarg);
                    if (sarg != arg) changed = true;
                }
            } else {
                all_const = false;
                break;
            }
        }
        if (!all_const) continue;

        dedup_lits(exp);
        Term* sn = changed ? state_.th().term(n->function(), schildren) : static_cast<Term*>(n);
        Term* nr = nullptr;
        if (auto it = ground_rewrite_cache_.find(sn); it != ground_rewrite_cache_.end()) {
            nr = it->second;
        } else {
            nr = rewriter_.rewrite(sn);
            if (ground_rewrite_cache_.size() < 65536) {
                ground_rewrite_cache_.emplace(sn, nr);
            }
        }
        if (!is_const_term(nr, state_.th())) continue;

        const bool is_int = n->sort()->real_sort()->is_int_sort();
        BigInt kv;
        const bool has_k = is_int && StringRewriter::extract_int_const(nr, kv);

        if (state_.are_equal(n, nr) || (has_k && is_int_entailed_equal(n, cc_app, kv))) {
            state_.mark_simplified_this_check(n);
            continue;
        }
        if (state_.are_disequal(n, nr)) {
            state_.explain_diseq(n, nr, exp);
            dedup_lits(exp);
            return state_.emit_conflict(exp);
        }
        std::vector<Literal> cexp;
        if (Term* cur_c = explain_term_const(n, cc_app, cexp)) {
            if (!same_const_value(cur_c, nr, state_.th())) {
                append_lits(exp, cexp);
                dedup_lits(exp);
                return state_.emit_conflict(exp);
            }
        }
        if (has_k) {
            if (Clause* c = check_int_const_conflict(n, cc_app, kv, exp)) {
                return c;
            }
        }
        Term* target_const = has_k ? state_.mk_int(kv) : nr;
        state_.emit_lemma(exp, state_.th().mk_eq(n, target_const), /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
    }
    return nullptr;
}

// ============================================================================
// Context-Dependent Evaluation (check_extf_eval)
// ============================================================================

Clause* ExtfSolver::check_extf_eval(int effort) {
    if (!state_.config().strings_exp) return nullptr;
    if (state_.active_preds().empty() && state_.extf_terms().empty()) return nullptr;

    ensure_int_ops_declared();

    // Build O(1) lookup table for active Boolean string predicates (excluding str.in_re).
    ActivePredMap pred_map;
    pred_map.reserve(state_.active_preds().size());
    for (const ActivePred& ap : state_.active_preds()) {
        if (!ap.term) continue;
        std::string_view op = StringRewriter::canonical_op_name(ap.term->function()->name());
        if (is_in_re_op(op)) continue;
        pred_map.emplace(ap.term, ap);
    }

    OrigMap orig_map;
    CtnMap ctn_map;

    // 1. Evaluate active Boolean extended predicates (contains, prefixof, suffixof, is_digit, <, <=).
    for (const ActivePred& ap : state_.active_preds()) {
        if (!ap.term) continue;
        std::string_view op = StringRewriter::canonical_op_name(ap.term->function()->name());
        if (is_in_re_op(op)) continue;
        if (Clause* c = eval_predicate(effort, ap, pred_map, orig_map, ctn_map)) {
            return c;
        }
        if (state_.has_conflict()) return state_.take_conflict();
        // Fast length shortcuts for negative contains / prefixof / suffixof.
        if (!ap.polarity && !state_.is_simplified_this_check(ap.term)) {
            if (Clause* c = check_neg_pred_length_shortcuts(ap)) {
                return c;
            }
            if (state_.has_conflict()) return state_.take_conflict();
        }
    }

    // 2. Evaluate non-Boolean extended function terms (substr, at, indexof, replace*, to_int, etc.).
    for (CCAppTerm* cc_app : state_.extf_terms()) {
        if (!cc_app || !cc_app->flat_term() || !cc_app->flat_term()->is_application()) continue;
        if (Clause* c = eval_term(effort, cc_app, orig_map)) {
            return c;
        }
        if (state_.has_conflict()) return state_.take_conflict();
    }

    return nullptr;
}

Clause* ExtfSolver::eval_predicate(int effort,
                                   const ActivePred& ap,
                                   const ActivePredMap& pred_map,
                                   OrigMap& orig_map,
                                   CtnMap& ctn_map) {
    ApplicationTerm* n = ap.term;
    std::vector<Literal> exp;
    std::vector<Term*> schildren;
    schildren.reserve(n->num_params());
    bool changed = false;

    for (uint32_t i = 0; i < n->num_params(); ++i) {
        Term* arg = n->param(i);
        CCTerm* cc_arg = (ap.cc_app && i < ap.cc_app->num_args()) ? ap.cc_app->arg(i) : nullptr;
        Term* sarg = substitute_arg(effort, arg, cc_arg, exp, 0);
        if (sarg != arg) changed = true;
        schildren.push_back(sarg);
    }
    dedup_lits(exp);

    Term* sn = changed ? state_.th().term(n->function(), schildren) : static_cast<Term*>(n);
    Term* nr = rewriter_.rewrite(sn);

    // Case 1: Rewrote to true or false.
    if (nr == state_.th().true_term() || nr == state_.th().false_term()) {
        const bool val = (nr == state_.th().true_term());
        if (val != ap.polarity) {
            exp.push_back(ap.lit);
            dedup_lits(exp);
            return state_.emit_conflict(exp);
        }
        // Entailed value matches current SAT polarity => already satisfied in all models!
        state_.mark_simplified_this_check(n);
        return nullptr;
    }

    // Case 2: Rewrote to a simpler non-constant formula.
    if (nr != n) {
        // Direct equality simplification: e.g. contains("", y) -> (= y ""), prefixof(x, "") -> (= x "").
        if (nr->is_application() && nr->as_app()->function()->is_intern() &&
            nr->as_app()->function()->name() == smtlib::EQUALS && nr->as_app()->num_params() == 2) {
            Term* lhs = nr->as_app()->param(0);
            Term* rhs = nr->as_app()->param(1);
            if (ap.polarity) {
                if (state_.are_equal(lhs, rhs)) {
                    state_.mark_simplified_this_check(n);
                    return nullptr;
                }
                if (state_.are_disequal(lhs, rhs)) {
                    exp.push_back(ap.lit);
                    state_.explain_diseq(lhs, rhs, exp);
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                std::vector<Literal> lexp = exp;
                lexp.push_back(ap.lit);
                dedup_lits(lexp);
                state_.emit_lemma(lexp, nr, /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
            } else {
                if (state_.are_disequal(lhs, rhs)) {
                    state_.mark_simplified_this_check(n);
                    return nullptr;
                }
                if (state_.are_equal(lhs, rhs)) {
                    exp.push_back(ap.lit);
                    state_.explain_eq(lhs, rhs, exp);
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                std::vector<Literal> lexp = exp;
                lexp.push_back(ap.lit);
                dedup_lits(lexp);
                state_.emit_lemma(lexp, state_.th().mk_not(nr), /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
            }
        } else {
            // Check against existing DPLL literal for nr (catches immediate contradiction).
            Literal nr_lit = state_.clausifier().find_literal(nr);
            const bool nr_has_extf = contains_extf_op(nr);
            if (!nr_lit.is_null()) {
                if (ap.polarity && state_.engine().is_false(nr_lit)) {
                    exp.push_back(ap.lit);
                    exp.push_back(nr_lit.negate());
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                if (!ap.polarity && state_.engine().is_true(nr_lit)) {
                    exp.push_back(ap.lit);
                    exp.push_back(nr_lit);
                    dedup_lits(exp);
                    return state_.emit_conflict(exp);
                }
                if (!nr_has_extf &&
                    ((ap.polarity && state_.engine().is_true(nr_lit)) ||
                     (!ap.polarity && state_.engine().is_false(nr_lit)))) {
                    state_.mark_simplified_this_check(n);
                    return nullptr;
                }
            }
            // Emit decomposed implication only when it eliminates extf operators
            // (or at effort 0 when rewriting strictly simplified sn -> nr != sn) to avoid
            // duplicating equivalent extf predicates after EQC-rep renaming.
            if (!nr_has_extf || (effort == 0 && nr != sn)) {
                std::vector<Literal> lexp = exp;
                lexp.push_back(ap.lit);
                dedup_lits(lexp);
                Term* concl = ap.polarity ? nr : state_.th().mk_not(nr);
                state_.emit_lemma(lexp, concl, /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
            }
        }
    }

    // Case 3: Same-rewrite congruence across active predicates.
    if (auto it = orig_map.find(nr); it != orig_map.end()) {
        const OrigEntry& prev = it->second;
        if (prev.is_bool && prev.polarity != ap.polarity) {
            std::vector<Literal> cfl = prev.init_exp;
            append_lits(cfl, exp);
            cfl.push_back(prev.active_lit);
            cfl.push_back(ap.lit);
            dedup_lits(cfl);
            return state_.emit_conflict(cfl);
        }
    } else {
        orig_map.emplace(nr, OrigEntry{n, true, ap.lit, ap.polarity, exp});
    }

    // Case 4: Positive / negative containment decomposition & transitivity.
    std::vector<Literal> full_exp = exp;
    full_exp.push_back(ap.lit);
    dedup_lits(full_exp);

    // Positive 1-char constant contains over a concat:
    //   contains(a_0 ++ ... ++ a_{k-1}, ch)  <=>  \/_i contains(a_i, ch)
    // Strip any component `a_i` already proven ~contains(a_i, ch) on the trail (or constant
    // without `ch`). When <= 1 component remains (e.g. `P = P6 ++ suf6`, `~contains(P6, "@")`,
    // `contains(P, "@")` -> `contains(suf6, "@")`), directly eliminate `ap.term` with 0 splits!
    if (effort >= 1 && ap.polarity && nr && nr->is_application() &&
        nr->as_app()->function()->is_intern() && nr->as_app()->num_params() == 2 &&
        StringRewriter::canonical_op_name(nr->as_app()->function()->name()) == smtlib::STR_CONTAINS) {
        Term* hs = nr->as_app()->param(0);
        Term* nd = nr->as_app()->param(1);
        if (StringState::is_string_const(nd) &&
            StringState::utf8_codepoint_len(nd->as_const()->raw_string()) == 1) {
            std::vector<Term*> comps;
            StringRewriter::flatten_concat(hs, comps);
            if (comps.size() >= 2) {
                std::vector<Term*> kept;
                std::vector<Literal> strip_exp;
                for (Term* ci : comps) {
                    if (!explain_not_contains_const(ci, nd, strip_exp)) {
                        kept.push_back(ci);
                    }
                }
                if (kept.size() < comps.size()) {
                    std::vector<Literal> lexp = full_exp;
                    append_lits(lexp, strip_exp);
                    dedup_lits(lexp);
                    if (kept.empty()) {
                        return state_.emit_conflict(lexp);
                    }
                    Term* new_hs = state_.mk_concat(kept);
                    Term* new_ctn = state_.mk_contains(new_hs, nd);
                    Literal nl = state_.clausifier().find_literal(new_ctn);
                    if (!nl.is_null() && state_.engine().is_false(nl)) {
                        lexp.push_back(nl.negate());
                        dedup_lits(lexp);
                        return state_.emit_conflict(lexp);
                    }
                    if (!nl.is_null() && state_.engine().is_true(nl)) {
                        state_.mark_simplified_this_check(n);
                        return nullptr;
                    }
                    state_.emit_lemma(lexp, new_ctn, /*is_split=*/false);
                    state_.mark_simplified_this_check(n);
                    if (state_.has_conflict()) return state_.take_conflict();
                    return nullptr;
                }
            }
        }
    }

    CCTerm* orig_haystack_cc = nullptr;
    if (nr == sn && ap.cc_app && ap.cc_app->num_args() == 2) {
        std::string_view orig_op = StringRewriter::canonical_op_name(n->function()->name());
        if (orig_op == smtlib::STR_CONTAINS) {
            orig_haystack_cc = ap.cc_app->arg(0);
        } else if (orig_op == smtlib::STR_PREFIXOF || orig_op == smtlib::STR_SUFFIXOF) {
            orig_haystack_cc = ap.cc_app->arg(1);
        }
    }
    return check_containment_entailments(nr, ap.polarity, orig_haystack_cc, full_exp, pred_map, ctn_map);
}

Clause* ExtfSolver::eval_term(int effort, CCAppTerm* cc_app, OrigMap& orig_map) {
    ApplicationTerm* n = cc_app->flat_term()->as_app();
    if (state_.is_simplified_this_check(n)) return nullptr;
    std::vector<Literal> exp;
    std::vector<Term*> schildren;
    schildren.reserve(n->num_params());
    bool changed = false;

    for (uint32_t i = 0; i < n->num_params(); ++i) {
        Term* arg = n->param(i);
        CCTerm* cc_arg = (i < cc_app->num_args()) ? cc_app->arg(i) : nullptr;
        Term* sarg = substitute_arg(effort, arg, cc_arg, exp, 0);
        if (sarg != arg) changed = true;
        schildren.push_back(sarg);
    }
    dedup_lits(exp);

    Term* sn = changed ? state_.th().term(n->function(), schildren) : static_cast<Term*>(n);
    bool all_const_args = true;
    for (Term* sc : schildren) {
        if (!is_const_term(sc, state_.th())) { all_const_args = false; break; }
    }
    Term* nr = nullptr;
    if (all_const_args) {
        if (auto it = ground_rewrite_cache_.find(sn); it != ground_rewrite_cache_.end()) {
            nr = it->second;
        }
    }
    if (!nr) {
        nr = rewriter_.rewrite(sn);
        if (all_const_args && ground_rewrite_cache_.size() < 65536) {
            ground_rewrite_cache_.emplace(sn, nr);
        }
    }

    // Context-aware leftmost str.replace collapse:
    //   str.replace(p0 ++ ... ++ p_{k-1} ++ c ++ rest, c, to) -> p0 ++ ... ++ p_{k-1} ++ to ++ rest
    // whenever every p_j is already proven not to contain `c` on the trail (kills Python .lower()
    // duplicate rp_pre/rp_post Skolems after str.indexof!).
    if (effort >= 1) {
        std::vector<Literal> rep_exp;
        if (Term* collapsed = try_collapse_leftmost_replace(nr, rep_exp)) {
            append_lits(exp, rep_exp);
            dedup_lits(exp);
            nr = collapsed;
        }
    }

    // Case 1: Rewrote to a constant (String or Int).
    if (is_const_term(nr, state_.th())) {
        const bool is_int = n->sort()->real_sort()->is_int_sort();
        BigInt kv;
        const bool has_k = is_int && StringRewriter::extract_int_const(nr, kv);

        if (state_.are_equal(n, nr) || (has_k && is_int_entailed_equal(n, cc_app, kv))) {
            state_.mark_simplified_this_check(n);
            return nullptr;
        }
        // Check direct conflict against CClosure disequality / EQC constant / LinAr bounds.
        if (state_.are_disequal(n, nr)) {
            state_.explain_diseq(n, nr, exp);
            dedup_lits(exp);
            return state_.emit_conflict(exp);
        }
        std::vector<Literal> cexp;
        if (Term* cur_c = explain_term_const(n, cc_app, cexp)) {
            if (!same_const_value(cur_c, nr, state_.th())) {
                append_lits(exp, cexp);
                dedup_lits(exp);
                return state_.emit_conflict(exp);
            }
        }
        if (has_k) {
            if (Clause* c = check_int_const_conflict(n, cc_app, kv, exp)) {
                return c;
            }
        }
        Term* target_const = has_k ? state_.mk_int(kv) : nr;
        state_.emit_lemma(exp, state_.th().mk_eq(n, target_const), /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    // Case 2: Rewrote to a simpler non-extf term (e.g. replace(x, y, y) -> x, substr(x, 0, len(x)) -> x).
    if (nr != n && !contains_extf_op(nr) && nr->sort()->real_sort() == n->sort()->real_sort()) {
        if (state_.are_equal(n, nr)) {
            state_.mark_simplified_this_check(n);
            return nullptr;
        }
        if (state_.are_disequal(n, nr)) {
            state_.explain_diseq(n, nr, exp);
            dedup_lits(exp);
            return state_.emit_conflict(exp);
        }
        state_.emit_lemma(exp, state_.th().mk_eq(n, nr), /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
        return nullptr;
    }

    // Case 3: Same-rewrite congruence across non-Boolean extended functions.
    if (auto it = orig_map.find(nr); it != orig_map.end()) {
        const OrigEntry& prev = it->second;
        if (!prev.is_bool && prev.orig != n &&
            prev.orig->sort()->real_sort() == n->sort()->real_sort()) {
            if (state_.are_disequal(prev.orig, n)) {
                std::vector<Literal> cfl = prev.init_exp;
                append_lits(cfl, exp);
                state_.explain_diseq(prev.orig, n, cfl);
                dedup_lits(cfl);
                return state_.emit_conflict(cfl);
            }
            if (!state_.are_equal(prev.orig, n)) {
                std::vector<Literal> lexp = prev.init_exp;
                append_lits(lexp, exp);
                dedup_lits(lexp);
                state_.emit_lemma(lexp, state_.th().mk_eq(prev.orig, n), /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
            }
        }
    } else {
        orig_map.emplace(nr, OrigEntry{n, false, Literal(), true, exp});
    }

    // Case 4: Exact inversion when extended function EQC equals a constant
    // (str.from_int(n) = c, str.from_code(n) = c, str.to_int(s) = k).
    if (Clause* cfl = check_extf_const_inversion(n, cc_app)) {
        return cfl;
    }
    if (state_.has_conflict()) return state_.take_conflict();

    return nullptr;
}

// ============================================================================
// Containment Decomposition, Transitivity & Length Shortcuts
// ============================================================================

Clause* ExtfSolver::record_and_propagate_ctn(CCTerm* haystack_cc,
                                             Term* needle,
                                             bool polarity,
                                             const std::vector<Literal>& exp,
                                             const ActivePredMap& pred_map,
                                             CtnMap& ctn_map) {
    if (!haystack_cc || !needle) return nullptr;
    CCTerm* hrep = haystack_cc->rep();
    CtnBucket& bucket = ctn_map[hrep];

    // Dedup within this bucket by needle pointer / EQC rep.
    auto& same_vec = polarity ? bucket.pos : bucket.neg;
    CCTerm* needle_cc = state_.cc().get_cc_term(needle);
    for (const CtnEntry& existing : same_vec) {
        if (existing.needle == needle ||
            (needle_cc && state_.are_equal(existing.needle, needle))) {
            return nullptr;
        }
    }
    same_vec.push_back(CtnEntry{haystack_cc, needle, exp});

    // Transitive closure against opposite polarity entries on the same haystack EQC:
    //   contains(s, t) /\ ~contains(s, r) => ~contains(t, r)
    const auto& opp_vec = polarity ? bucket.neg : bucket.pos;
    for (const CtnEntry& opp : opp_vec) {
        Term* t = polarity ? needle : opp.needle;
        Term* r = polarity ? opp.needle : needle;
        const std::vector<Literal>& t_exp = polarity ? exp : opp.exp;
        const std::vector<Literal>& r_exp = polarity ? opp.exp : exp;

        std::vector<Literal> trans_exp = t_exp;
        append_lits(trans_exp, r_exp);
        if (haystack_cc != opp.haystack_cc) {
            state_.explain_eq(haystack_cc, opp.haystack_cc, trans_exp);
        }

        // Immediate conflict if t == r in CClosure.
        if (state_.are_equal(t, r)) {
            state_.explain_eq(t, r, trans_exp);
            dedup_lits(trans_exp);
            return state_.emit_conflict(trans_exp);
        }

        Term* c_tr = state_.mk_contains(t, r);
        Term* c_tr_rew = rewriter_.rewrite(c_tr);
        if (c_tr_rew == state_.th().true_term()) {
            dedup_lits(trans_exp);
            return state_.emit_conflict(trans_exp);
        }

        // Check if contains(t, r) is already asserted TRUE (conflict) or FALSE (already known).
        if (auto pit = pred_map.find(c_tr); pit != pred_map.end()) {
            if (pit->second.polarity) {
                trans_exp.push_back(pit->second.lit);
                dedup_lits(trans_exp);
                return state_.emit_conflict(trans_exp);
            }
            continue; // ~contains(t, r) already active
        }
        Literal c_lit = state_.clausifier().find_literal(c_tr);
        if (!c_lit.is_null()) {
            if (state_.engine().is_true(c_lit)) {
                trans_exp.push_back(c_lit);
                dedup_lits(trans_exp);
                return state_.emit_conflict(trans_exp);
            }
            if (state_.engine().is_false(c_lit)) {
                continue;
            }
        }

        // To ensure termination (matching cvc5), only emit ~contains(t, r) if c_tr did not rewrite
        // into a larger expression (or if it rewrote to an equality t = r, emit t != r).
        if (c_tr_rew == c_tr) {
            dedup_lits(trans_exp);
            state_.emit_lemma(trans_exp, state_.th().mk_not(c_tr), /*is_split=*/false);
            if (state_.has_conflict()) return state_.take_conflict();
        } else if (c_tr_rew->is_application() && c_tr_rew->as_app()->function()->is_intern() &&
                   c_tr_rew->as_app()->function()->name() == smtlib::EQUALS &&
                   c_tr_rew->as_app()->num_params() == 2) {
            Term* e0 = c_tr_rew->as_app()->param(0);
            Term* e1 = c_tr_rew->as_app()->param(1);
            if (state_.are_equal(e0, e1)) {
                state_.explain_eq(e0, e1, trans_exp);
                dedup_lits(trans_exp);
                return state_.emit_conflict(trans_exp);
            }
            if (!state_.are_disequal(e0, e1)) {
                dedup_lits(trans_exp);
                state_.emit_lemma(trans_exp, state_.th().mk_not(c_tr_rew), /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
            }
        }
    }
    return nullptr;
}

Clause* ExtfSolver::check_containment_entailments(Term* nr,
                                                  bool polarity,
                                                  CCTerm* orig_haystack_cc,
                                                  const std::vector<Literal>& full_exp,
                                                  const ActivePredMap& pred_map,
                                                  CtnMap& ctn_map) {
    if (!nr || !nr->is_application()) return nullptr;
    const auto* app = nr->as_app();
    if (!app->function()->is_intern() || app->num_params() != 2) return nullptr;
    const std::string_view op = StringRewriter::canonical_op_name(app->function()->name());

    // Positive prefixof(p, s) or suffixof(p, s) entails positive contains(s, p).
    if (polarity && (op == smtlib::STR_PREFIXOF || op == smtlib::STR_SUFFIXOF)) {
        Term* p = app->param(0);
        Term* s = app->param(1);
        CCTerm* hs_cc = state_.cc().get_cc_term(s);
        if (!hs_cc) hs_cc = orig_haystack_cc;
        if (hs_cc) {
            if (Clause* c = record_and_propagate_ctn(hs_cc, p, true, full_exp, pred_map, ctn_map)) {
                return c;
            }
        }
        return nullptr;
    }

    if (op != smtlib::STR_CONTAINS) return nullptr;

    Term* s = app->param(0);
    Term* t = app->param(1);

    // 1. Concatenation decomposition:
    //    - ~contains(s1 ++ ... ++ sk, t) => ~contains(si, t) for each i
    //    -  contains(s, t1 ++ ... ++ tk) =>  contains(s, ti) for each i
    if (!polarity && s->is_application() && s->as_app()->function()->is_intern() &&
        s->as_app()->function()->name() == smtlib::STR_CONCAT) {
        std::vector<Term*> comps;
        StringRewriter::flatten_concat(s, comps);
        for (Term* si : comps) {
            if (state_.are_equal(si, t)) {
                std::vector<Literal> cfl = full_exp;
                state_.explain_eq(si, t, cfl);
                dedup_lits(cfl);
                return state_.emit_conflict(cfl);
            }
            Term* c_si = state_.mk_contains(si, t);
            if (rewriter_.rewrite(c_si) == state_.th().true_term()) {
                return state_.emit_conflict(full_exp);
            }
            if (auto pit = pred_map.find(c_si); pit != pred_map.end() && pit->second.polarity) {
                std::vector<Literal> cfl = full_exp;
                cfl.push_back(pit->second.lit);
                dedup_lits(cfl);
                return state_.emit_conflict(cfl);
            }
            if (CCTerm* si_cc = state_.cc().get_cc_term(si)) {
                if (Clause* c = record_and_propagate_ctn(si_cc, t, false, full_exp, pred_map, ctn_map)) {
                    return c;
                }
            }
        }
    } else if (polarity && t->is_application() && t->as_app()->function()->is_intern() &&
               t->as_app()->function()->name() == smtlib::STR_CONCAT) {
        std::vector<Term*> comps;
        StringRewriter::flatten_concat(t, comps);
        CCTerm* hs_cc = state_.cc().get_cc_term(s);
        if (!hs_cc) hs_cc = orig_haystack_cc;
        for (Term* ti : comps) {
            Term* c_ti = state_.mk_contains(s, ti);
            if (rewriter_.rewrite(c_ti) == state_.th().false_term()) {
                return state_.emit_conflict(full_exp);
            }
            if (auto pit = pred_map.find(c_ti); pit != pred_map.end() && !pit->second.polarity) {
                std::vector<Literal> cfl = full_exp;
                cfl.push_back(pit->second.lit);
                dedup_lits(cfl);
                return state_.emit_conflict(cfl);
            }
            if (hs_cc) {
                if (Clause* c = record_and_propagate_ctn(hs_cc, ti, true, full_exp, pred_map, ctn_map)) {
                    return c;
                }
            }
        }
    }

    // 2. Record direct containment on s's EQC and apply transitive closure.
    CCTerm* hs_cc = state_.cc().get_cc_term(s);
    if (!hs_cc) hs_cc = orig_haystack_cc;
    if (hs_cc) {
        if (Clause* c = record_and_propagate_ctn(hs_cc, t, polarity, full_exp, pred_map, ctn_map)) {
            return c;
        }
    }
    return nullptr;
}

Clause* ExtfSolver::check_neg_pred_length_shortcuts(const ActivePred& ap) {
    if (ap.polarity || !ap.term || !ap.cc_app ||
        ap.term->num_params() != 2 || ap.cc_app->num_args() != 2) {
        return nullptr;
    }
    const std::string_view op = StringRewriter::canonical_op_name(ap.term->function()->name());
    const bool is_contains = (op == smtlib::STR_CONTAINS);
    const bool is_fix = (op == smtlib::STR_PREFIXOF || op == smtlib::STR_SUFFIXOF);
    if (!is_contains && !is_fix) return nullptr;

    CCTerm* a0 = ap.cc_app->arg(0);
    CCTerm* a1 = ap.cc_app->arg(1);
    Term* t0 = ap.term->param(0);
    Term* t1 = ap.term->param(1);

    // 1. Strict length impossibility guarantees the negative predicate holds in all models:
    //    - ~contains(t0, t1) holds whenever len(t0) < len(t1)
    //    - ~prefixof(t0, t1) / ~suffixof(t0, t1) holds whenever len(t0) > len(t1)
    CCTerm* short_cc = is_contains ? a0 : a1;
    CCTerm* long_cc = is_contains ? a1 : a0;
    Term* short_t = is_contains ? t0 : t1;
    Term* long_t = is_contains ? t1 : t0;

    LenBounds b_short = state_.get_len_bounds(short_cc);
    LenBounds b_long = state_.get_len_bounds(long_cc);
    if (b_short.has_ub && b_long.has_lb && b_short.ub < b_long.lb) {
        state_.mark_simplified_this_check(ap.term);
        return nullptr;
    }
    if (is_len_lt_entailed_linar(short_cc, long_cc, short_t, long_t)) {
        state_.mark_simplified_this_check(ap.term);
        return nullptr;
    }
    Term* lt_term = state_.mk_int_lt(state_.mk_len(short_t), state_.mk_len(long_t));
    Literal lt_lit = state_.clausifier().find_literal(lt_term);
    if (lt_lit.is_null()) {
        Term* lt_pre = state_.clausifier().preprocess(lt_term);
        if (lt_pre == state_.th().true_term()) {
            state_.mark_simplified_this_check(ap.term);
            return nullptr;
        }
        if (lt_pre != lt_term) {
            lt_lit = state_.clausifier().find_literal(lt_pre);
        }
    }
    if (!lt_lit.is_null() && state_.engine().is_true(lt_lit)) {
        state_.mark_simplified_this_check(ap.term);
        return nullptr;
    }

    // 2. Equal-length shortcut (cvc5 STRINGS_CTN_NEG_EQUAL):
    //    len(t0) == len(t1) /\ ~(contains|prefixof|suffixof)(t0, t1)  <=>  t0 != t1
    std::vector<Literal> len_eq_exp;
    if (state_.are_len_equal(a0, a1, &len_eq_exp)) {
        if (state_.are_equal(a0, a1)) {
            std::vector<Literal> cfl = {ap.lit};
            state_.explain_eq(a0, a1, cfl);
            dedup_lits(cfl);
            return state_.emit_conflict(cfl);
        }
        if (state_.are_disequal(a0, a1)) {
            // Equal lengths + active disequality guarantees ~(contains/prefixof/suffixof) in all models!
            state_.mark_simplified_this_check(ap.term);
            return nullptr;
        }
        len_eq_exp.push_back(ap.lit);
        dedup_lits(len_eq_exp);
        state_.emit_lemma(len_eq_exp, state_.th().mk_not(state_.th().mk_eq(t0, t1)), /*is_split=*/false);
        if (state_.has_conflict()) return state_.take_conflict();
    }
    return nullptr;
}

// ============================================================================
// Guarded ITE / Implies Branch Tracking for Internally Generated Skolem Terms
// ============================================================================

std::optional<bool> ExtfSolver::eval_cond_term(Term* cond, uint32_t depth) const {
    if (!cond || depth > kMaxSubstDepth) return std::nullopt;
    while (cond->is_annotated()) cond = cond->as_annot()->subterm();
    if (cond == state_.th().true_term()) return true;
    if (cond == state_.th().false_term()) return false;

    Literal lit = state_.clausifier().find_literal(cond);
    if (!lit.is_null()) {
        if (state_.engine().is_true(lit)) return true;
        if (state_.engine().is_false(lit)) return false;
    }

    if (!cond->is_application() || !cond->as_app()->function()->is_intern()) {
        return std::nullopt;
    }
    const auto* app = cond->as_app();
    const std::string_view fn = app->function()->name();

    if (fn == smtlib::NOT && app->num_params() == 1) {
        if (auto sub = eval_cond_term(app->param(0), depth + 1); sub.has_value()) {
            return !*sub;
        }
        return std::nullopt;
    }
    if (fn == smtlib::AND) {
        bool all_true = true;
        for (Term* ch : app->parameters()) {
            auto sub = eval_cond_term(ch, depth + 1);
            if (sub.has_value() && !*sub) return false;
            if (!sub.has_value()) all_true = false;
        }
        return all_true ? std::optional<bool>(true) : std::nullopt;
    }
    if (fn == smtlib::OR) {
        bool all_false = true;
        for (Term* ch : app->parameters()) {
            auto sub = eval_cond_term(ch, depth + 1);
            if (sub.has_value() && *sub) return true;
            if (!sub.has_value()) all_false = false;
        }
        return all_false ? std::optional<bool>(false) : std::nullopt;
    }
    if (fn == smtlib::EQUALS && app->num_params() == 2) {
        Term* a = app->param(0);
        Term* b = app->param(1);
        if (state_.are_equal(a, b)) return true;
        if (state_.are_disequal(a, b)) return false;
        BigInt ka, kb;
        if (a->sort()->real_sort()->is_int_sort() && b->sort()->real_sort()->is_int_sort()) {
            if (StringRewriter::extract_int_const(b, kb) && is_int_entailed_equal(a, nullptr, kb)) {
                return true;
            }
            if (StringRewriter::extract_int_const(a, ka) && is_int_entailed_equal(b, nullptr, ka)) {
                return true;
            }
        }
        return std::nullopt;
    }
    if ((fn == smtlib::LT || fn == smtlib::LEQ || fn == smtlib::GT || fn == smtlib::GEQ) &&
        app->num_params() == 2) {
        Term* a = app->param(0);
        Term* b = app->param(1);
        if (a->sort()->real_sort()->is_int_sort() && b->sort()->real_sort()->is_int_sort()) {
            BigInt kb;
            if (fn == smtlib::LT && StringRewriter::extract_int_const(b, kb)) {
                return eval_int_lt_const_linar(a, nullptr, kb);
            }
            if (fn == smtlib::LEQ && StringRewriter::extract_int_const(b, kb)) {
                return eval_int_lt_const_linar(a, nullptr, kb + BigInt(1));
            }
            if (fn == smtlib::GEQ && StringRewriter::extract_int_const(b, kb)) {
                auto r = eval_int_lt_const_linar(a, nullptr, kb);
                return r.has_value() ? std::optional<bool>(!*r) : std::nullopt;
            }
            if (fn == smtlib::GT && StringRewriter::extract_int_const(b, kb)) {
                auto r = eval_int_lt_const_linar(a, nullptr, kb + BigInt(1));
                return r.has_value() ? std::optional<bool>(!*r) : std::nullopt;
            }
            SMTAffineTerm diff = SMTAffineTerm::from_term(a);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
            Rational offset, scale;
            LinVar* lv = state_.linar().find_existing_affine_var(diff, offset, scale);
            if (lv && !scale.is_zero()) {
                bool has_lo = false, has_hi = false;
                Rational lo_r, hi_r;
                int lo_eps = 0, hi_eps = 0;
                if (!scale.is_negative()) {
                    if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
                        state_.engine().is_true(lv->lower_reason)) {
                        has_lo = true;
                        lo_r = scale.mul(lv->lower.real()).add(offset);
                        lo_eps = lv->lower.eps();
                    }
                    if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
                        state_.engine().is_true(lv->upper_reason)) {
                        has_hi = true;
                        hi_r = scale.mul(lv->upper.real()).add(offset);
                        hi_eps = lv->upper.eps();
                    }
                } else {
                    if (lv->upper.is_finite() && !lv->upper_reason.is_null() &&
                        state_.engine().is_true(lv->upper_reason)) {
                        has_lo = true;
                        lo_r = scale.mul(lv->upper.real()).add(offset);
                        lo_eps = -lv->upper.eps();
                    }
                    if (lv->lower.is_finite() && !lv->lower_reason.is_null() &&
                        state_.engine().is_true(lv->lower_reason)) {
                        has_hi = true;
                        hi_r = scale.mul(lv->lower.real()).add(offset);
                        hi_eps = -lv->lower.eps();
                    }
                }
                const bool lt0 = has_hi && (hi_r.is_negative() || (hi_r.is_zero() && hi_eps < 0));
                const bool le0 = has_hi && (hi_r.is_negative() || (hi_r.is_zero() && hi_eps <= 0));
                const bool gt0 = has_lo && (!lo_r.is_negative() && (!lo_r.is_zero() || lo_eps > 0));
                const bool ge0 = has_lo && (!lo_r.is_negative() && (!lo_r.is_zero() || lo_eps >= 0));
                if (fn == smtlib::LT)  { if (lt0) return true; if (ge0) return false; }
                if (fn == smtlib::LEQ) { if (le0) return true; if (gt0) return false; }
                if (fn == smtlib::GT)  { if (gt0) return true; if (le0) return false; }
                if (fn == smtlib::GEQ) { if (ge0) return true; if (lt0) return false; }
            }
        }
    }
    return std::nullopt;
}

bool ExtfSolver::is_guarded_term_dead_rec(
    Term* t, std::unordered_set<Term*, TermPtrHash, TermPtrEq>& visiting) const {
    auto it = branch_guards_.find(t);
    if (it == branch_guards_.end() || it->second.empty()) return false;
    if (!visiting.insert(t).second) return false;

    const uint32_t cur_level = state_.engine().stack_level();
    bool has_valid_guard = false;
    bool all_guards_dead = true;

    for (const BranchGuard& g : it->second) {
        if (g.stack_level > cur_level) continue;
        has_valid_guard = true;
        bool guard_dead = false;
        if (g.parent && is_guarded_term_dead_rec(g.parent, visiting)) {
            guard_dead = true;
        } else {
            for (const auto& [cond_term, want_true] : g.conds) {
                auto ev = eval_cond_term(cond_term);
                if (ev.has_value() && *ev != want_true) {
                    guard_dead = true;
                    break;
                }
            }
        }
        if (!guard_dead) {
            all_guards_dead = false;
            break;
        }
    }

    visiting.erase(t);
    return has_valid_guard && all_guards_dead;
}

bool ExtfSolver::is_guarded_term_dead(Term* t) const {
    if (!t || branch_guards_.empty()) return false;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> visiting;
    return is_guarded_term_dead_rec(t, visiting);
}

void ExtfSolver::collect_leaf_guards(
    Term* parent,
    Term* expr,
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& new_extfs,
    const std::vector<std::pair<Term*, bool>>& cond_path) {
    if (!expr) return;
    std::vector<Term*> stack{expr};
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> visited;
    const uint32_t cur_level = state_.engine().stack_level();
    while (!stack.empty()) {
        Term* cur = stack.back();
        stack.pop_back();
        if (!cur || !visited.insert(cur).second) continue;
        if (new_extfs.count(cur) || branch_guards_.count(cur)) {
            branch_guards_[cur].push_back(BranchGuard{parent, cur_level, cond_path});
            branch_guards_undo_.push_back(cur);
        }
        if (cur->is_application()) {
            for (Term* ch : cur->as_app()->parameters()) {
                stack.push_back(ch);
            }
        }
    }
}

void ExtfSolver::record_ite_branch_guards(
    Term* parent,
    Term* axiom,
    const std::unordered_set<Term*, TermPtrHash, TermPtrEq>& new_extfs,
    std::vector<std::pair<Term*, bool>>& cond_path,
    uint32_t depth) {
    if (!axiom || depth > kMaxExtfCheckDepth) return;
    while (axiom->is_annotated()) axiom = axiom->as_annot()->subterm();

    if (axiom->is_application() && axiom->as_app()->function()->is_intern()) {
        const auto* app = axiom->as_app();
        const std::string_view fn = app->function()->name();
        if (fn == smtlib::ITE && app->num_params() == 3) {
            // Condition param(0) is evaluated under the CURRENT cond_path (unconditional if empty!).
            collect_leaf_guards(parent, app->param(0), new_extfs, cond_path);
            cond_path.emplace_back(app->param(0), true);
            record_ite_branch_guards(parent, app->param(1), new_extfs, cond_path, depth + 1);
            cond_path.back().second = false;
            record_ite_branch_guards(parent, app->param(2), new_extfs, cond_path, depth + 1);
            cond_path.pop_back();
            return;
        }
        if (fn == smtlib::IMPLIES && app->num_params() == 2) {
            // Antecedent param(0) is evaluated under the CURRENT cond_path.
            collect_leaf_guards(parent, app->param(0), new_extfs, cond_path);
            cond_path.emplace_back(app->param(0), true);
            record_ite_branch_guards(parent, app->param(1), new_extfs, cond_path, depth + 1);
            cond_path.pop_back();
            return;
        }
        if (fn == smtlib::AND) {
            for (Term* ch : app->parameters()) {
                record_ite_branch_guards(parent, ch, new_extfs, cond_path, depth + 1);
            }
            return;
        }
    }

    collect_leaf_guards(parent, axiom, new_extfs, cond_path);
}

// ============================================================================
// Leftmost str.replace collapse & Stratified Lazy Reduction
// ============================================================================

bool ExtfSolver::explain_not_contains_const(Term* haystack, Term* needle,
                                            std::vector<Literal>& out_exp) const {
    if (!haystack || !needle || !StringState::is_string_const(needle)) return false;
    UString un = from_utf8(needle->as_const()->raw_string());
    if (un.empty()) return false;
    if (StringState::is_string_const(haystack)) {
        return !from_utf8(haystack->as_const()->raw_string()).contains(un);
    }
    CCTerm* h_cc = state_.cc().get_cc_term(haystack);
    if (!h_cc) return false;
    CCTerm* h_rep = h_cc->rep();

    // 1. Check active negative str.contains(h, needle) on the trail.
    for (const ActivePred& ap : state_.active_preds()) {
        if (ap.polarity || !ap.term || ap.term->num_params() != 2) continue;
        if (StringRewriter::canonical_op_name(ap.term->function()->name()) != smtlib::STR_CONTAINS) {
            continue;
        }
        Term* pn = ap.term->param(1);
        if (!StringState::is_string_const(pn) ||
            pn->as_const()->raw_string() != needle->as_const()->raw_string()) {
            continue;
        }
        CCTerm* ph_cc = (ap.cc_app && ap.cc_app->num_args() >= 1)
                            ? ap.cc_app->arg(0)
                            : state_.cc().get_cc_term(ap.term->param(0));
        if (ph_cc && ph_cc->rep() == h_rep) {
            out_exp.push_back(ap.lit);
            if (ph_cc != h_cc) state_.explain_eq(ph_cc, h_cc, out_exp);
            return true;
        }
    }

    // 2. Check active negative regex `~(h in (re.++ re.all (str.to_re needle) re.all))`.
    for (const ActiveMembership& am : state_.active_memberships()) {
        if (am.polarity || !am.str_term || !am.re_term) continue;
        if (am.str_term->rep() != h_rep) continue;
        Term* r = am.re_term;
        while (r && r->is_annotated()) r = r->as_annot()->subterm();
        if (!r || !r->is_application() || !r->as_app()->function()->is_intern()) continue;
        if (r->as_app()->function()->name() != smtlib::RE_CONCAT || r->as_app()->num_params() != 3) {
            continue;
        }
        auto is_re_all = [](const Term* x) -> bool {
            return x && x->is_application() && x->as_app()->function()->is_intern() &&
                   x->as_app()->function()->name() == smtlib::RE_ALL &&
                   x->as_app()->num_params() == 0;
        };
        Term* mid = r->as_app()->param(1);
        if (!is_re_all(r->as_app()->param(0)) || !is_re_all(r->as_app()->param(2))) continue;
        if (!mid || !mid->is_application() || !mid->as_app()->function()->is_intern()) continue;
        if (StringRewriter::canonical_op_name(mid->as_app()->function()->name()) != smtlib::STR_TO_RE ||
            mid->as_app()->num_params() != 1) {
            continue;
        }
        Term* ms = mid->as_app()->param(0);
        if (StringState::is_string_const(ms) &&
            ms->as_const()->raw_string() == needle->as_const()->raw_string()) {
            out_exp.push_back(am.lit);
            if (am.str_term != h_cc) state_.explain_eq(am.str_term, h_cc, out_exp);
            return true;
        }
    }
    return false;
}

Term* ExtfSolver::try_collapse_leftmost_replace(Term* nr, std::vector<Literal>& out_exp) const {
    if (!nr || !nr->is_application() || !nr->as_app()->function()->is_intern()) return nullptr;
    const auto* app = nr->as_app();
    if (StringRewriter::canonical_op_name(app->function()->name()) != smtlib::STR_REPLACE ||
        app->num_params() != 3) {
        return nullptr;
    }
    Term* s = app->param(0);
    Term* from = app->param(1);
    Term* to = app->param(2);
    if (!StringState::is_string_const(from) || StringState::is_empty_string_const(from)) return nullptr;

    UString ufrom = from_utf8(from->as_const()->raw_string());
    std::vector<Term*> comps;
    StringRewriter::flatten_concat(s, comps);
    if (comps.size() < 2) return nullptr;

    // Locate first component containing `ufrom` as an exact match or substring of a constant.
    size_t match_idx = comps.size();
    size_t match_pos = 0;
    for (size_t i = 0; i < comps.size(); ++i) {
        if (StringState::is_string_const(comps[i])) {
            UString uc = from_utf8(comps[i]->as_const()->raw_string());
            if (auto pos = uc.find(ufrom, 0); pos.has_value()) {
                match_idx = i;
                match_pos = *pos;
                break;
            }
        }
    }
    if (match_idx == comps.size() || match_idx == 0) return nullptr;

    std::vector<Literal> local_exp;
    if (ufrom.size() == 1) {
        // Single-character needle cannot straddle component boundaries: checking each prefix
        // component individually is 100% exact!
        for (size_t i = 0; i < match_idx; ++i) {
            if (!explain_not_contains_const(comps[i], from, local_exp)) return nullptr;
        }
    } else if (match_idx == 1 && match_pos == 0) {
        // Multi-char needle at start of comps[1]: check the exact leftmost condition emitted by
        // reduce_indexof: ~contains(comps[0] ++ from[0..|from|-2], from).
        Term* pfx_c = state_.mk_string_const_utf8(to_utf8(ufrom.prefix(ufrom.size() - 1)));
        Term* lhs_cat = state_.mk_concat(comps[0], pfx_c);
        if (!explain_not_contains_const(lhs_cat, from, local_exp)) return nullptr;
    } else {
        return nullptr;
    }

    UString uc = from_utf8(comps[match_idx]->as_const()->raw_string());
    std::vector<Term*> out_parts;
    out_parts.reserve(comps.size() + 2);
    for (size_t i = 0; i < match_idx; ++i) out_parts.push_back(comps[i]);
    if (match_pos > 0) {
        out_parts.push_back(state_.mk_string_const_utf8(to_utf8(uc.prefix(match_pos))));
    }
    out_parts.push_back(to);
    const size_t after = match_pos + ufrom.size();
    if (after < uc.size()) {
        out_parts.push_back(state_.mk_string_const_utf8(to_utf8(uc.substr(after, uc.size() - after))));
    }
    for (size_t i = match_idx + 1; i < comps.size(); ++i) out_parts.push_back(comps[i]);

    append_lits(out_exp, local_exp);
    return state_.mk_concat(out_parts);
}

void ExtfSolver::prefer_guard_false(Term* guard, uint32_t depth) {
    if (!guard || depth > 8) return;
    while (guard->is_annotated()) guard = guard->as_annot()->subterm();
    if (guard->is_application() && guard->as_app()->function()->is_intern()) {
        const auto* app = guard->as_app();
        if (app->function()->name() == smtlib::AND) {
            for (Term* ch : app->parameters()) prefer_guard_false(ch, depth + 1);
            return;
        }
    }
    Literal gl = state_.clausifier().find_literal(guard);
    if (!gl.is_null() && state_.engine().is_undecided(gl)) {
        // Set preferred_sign so DPLL branches on `gl.negate()` (the non-recursive base case) first!
        state_.engine().set_preferred_sign(gl.get_atom(), !gl.is_negated());
    }
}

uint32_t ExtfSolver::extf_nesting_depth(const Term* t, uint32_t depth) {
    if (!t || depth >= kMaxExtfCheckDepth || !t->is_application()) return 0;
    const auto* app = t->as_app();
    uint32_t max_sub = 0;
    for (Term* p : app->parameters()) {
        uint32_t d = extf_nesting_depth(p, depth + 1);
        if (d > max_sub) max_sub = d;
    }
    if (app->function()->is_intern()) {
        std::string_view nm = app->function()->name();
        if (StringState::is_string_extf_name(nm) ||
            (StringState::is_string_predicate_name(nm) && !is_in_re_op(nm))) {
            return max_sub + 1;
        }
    }
    return max_sub;
}

Clause* ExtfSolver::emit_reduction(const RedCandidate& cand) {
    const std::string_view op = StringRewriter::canonical_op_name(cand.app->function()->name());

    // Two-stage reduction for recursive operators (from_int, to_int, replace_all,
    // replace_re, replace_re_all): emit non-recursive base axioms first, and only
    // emit the recursive unfolding when `step_guard` is actually active on the trail.
    if (StringReductions::is_recursive_op(op)) {
        StagedReduction sr = reductions_.reduce_base(cand.app);
        if (sr.is_staged) {
            // 1. Emit non-recursive base axioms (push/pop deduplicated in StringState::lemma_seen_).
            for (Term* ax : sr.base_axioms) {
                state_.emit_global_lemma(ax, /*is_split=*/false);
                if (state_.has_conflict()) return state_.take_conflict();
            }
            if (state_.sent_lemma()) {
                // Bias DPLL polarity toward the non-recursive base case on newly created guard atoms!
                if (sr.step_guard && sr.step_guard != state_.th().false_term()) {
                    prefer_guard_false(sr.step_guard);
                }
                // Let DPLL + LinAr + CoreSolver decide base cases before spawning recursive Skolems!
                return nullptr;
            }
            // 2. Base axioms already emitted and decided: check if step_guard is FALSE (base case suffices).
            if (sr.step_guard) {
                if (sr.step_guard == state_.th().false_term()) {
                    state_.mark_reduced_global(cand.red_key);
                    return nullptr;
                }
                auto guard_val = eval_cond_term(sr.step_guard);
                if (guard_val.has_value() && !*guard_val) {
                    // Recursive step is dead on this SAT branch: mark backtrack-safe reduced_sat
                    // so RegExpSolver knows this extf is already satisfied on this branch
                    // (automatically undone on backtrack if DPLL later enters the recursive branch!).
                    state_.mark_reduced_sat(cand.app);
                    return nullptr;
                }
            }
            // 3. step_guard holds (or undecided): emit the guarded recursive step!
            if (state_.config().split_limit >= 0 && state_.splits_used() >= state_.config().split_limit) {
                state_.set_incomplete();
                return nullptr;
            }
            ReductionResult rr = reductions_.reduce_recursive_step(cand.app);
            if (!rr.reduced) {
                state_.set_incomplete();
                return nullptr;
            }
            const size_t prev_extf_count = state_.extf_terms().size();
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> new_subterms;
            for (size_t i = 0; i < rr.axioms.size(); ++i) {
                state_.emit_global_lemma(rr.axioms[i], /*is_split=*/(i == 0));
                if (state_.has_conflict()) return state_.take_conflict();
            }
            const auto& all_extfs = state_.extf_terms();
            for (size_t i = prev_extf_count; i < all_extfs.size(); ++i) {
                if (all_extfs[i] && all_extfs[i]->flat_term() &&
                    all_extfs[i]->flat_term() != cand.app &&
                    is_guardable_recursive_subterm(all_extfs[i]->flat_term())) {
                    new_subterms.insert(all_extfs[i]->flat_term());
                }
            }
            if (!new_subterms.empty() || !branch_guards_.empty()) {
                std::vector<std::pair<Term*, bool>> cond_path;
                for (Term* ax : rr.axioms) {
                    cond_path.clear();
                    record_ite_branch_guards(cand.app, ax, new_subterms, cond_path, 0);
                }
            }
            state_.mark_reduced_global(cand.red_key);
            return nullptr;
        }
    }

    if (cand.is_recursive && state_.config().split_limit >= 0 &&
        state_.splits_used() >= state_.config().split_limit) {
        state_.set_incomplete();
        return nullptr;
    }

    ReductionResult rr = reductions_.reduce(cand.app, cand.polarity);
    if (!rr.reduced) {
        state_.set_incomplete();
        return nullptr;
    }

    const size_t prev_extf_count = state_.extf_terms().size();
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> new_subterms;
    auto collect_unseen_preds = [&](Term* root) {
        std::vector<Term*> stk{root};
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        while (!stk.empty()) {
            Term* cur = stk.back();
            stk.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            if (cur->is_application() && cur->as_app()->function()->is_intern()) {
                const auto* a = cur->as_app();
                if (cur != cand.app &&
                    is_guardable_recursive_subterm(cur) &&
                    state_.clausifier().find_literal(cur).is_null()) {
                    new_subterms.insert(cur);
                }
                for (Term* ch : a->parameters()) stk.push_back(ch);
            }
        }
    };
    for (Term* ax : rr.axioms) collect_unseen_preds(ax);

    for (size_t i = 0; i < rr.axioms.size(); ++i) {
        const bool charge_split = (i == 0 && cand.is_recursive);
        state_.emit_global_lemma(rr.axioms[i], charge_split);
        if (state_.has_conflict()) {
            return state_.take_conflict();
        }
    }

    // For str.replace(s, from, to) with a CONSTANT `from`, prefer the zero-Skolem
    // `~contains(s, from)` (`t = s`) branch first whenever `contains(s, from)` is undecided!
    // (For symbolic `from`, `~contains` is recursive Tier 6 and should NOT be forced first.)
    if (op == smtlib::STR_REPLACE && cand.app->num_params() == 3 &&
        StringState::is_string_const(cand.app->param(1))) {
        prefer_guard_false(state_.mk_contains(cand.app->param(0), cand.app->param(1)));
    }

    const auto& all_extfs = state_.extf_terms();
    for (size_t i = prev_extf_count; i < all_extfs.size(); ++i) {
        if (all_extfs[i] && all_extfs[i]->flat_term() &&
            all_extfs[i]->flat_term() != cand.app &&
            is_guardable_recursive_subterm(all_extfs[i]->flat_term())) {
            new_subterms.insert(all_extfs[i]->flat_term());
        }
    }
    if (!new_subterms.empty() || !branch_guards_.empty()) {
        std::vector<std::pair<Term*, bool>> cond_path;
        for (Term* ax : rr.axioms) {
            cond_path.clear();
            record_ite_branch_guards(cand.app, ax, new_subterms, cond_path, 0);
        }
    }

    state_.mark_reduced_global(cand.red_key);

    if (cand.polarity.has_value() && !*cand.polarity &&
        cand.app->num_params() == 2) {
        if ((op == smtlib::STR_CONTAINS && StringState::is_string_const(cand.app->param(1))) ||
            ((op == smtlib::STR_PREFIXOF || op == smtlib::STR_SUFFIXOF) &&
             StringState::is_string_const(cand.app->param(0)))) {
            state_.mark_reduced_global(cand.app);
        }
    }

    return nullptr;
}

Clause* ExtfSolver::check_extf_reduction() {
    if (!state_.config().strings_exp) return nullptr;
    if (state_.active_preds().empty() && state_.extf_terms().empty()) return nullptr;

    ensure_int_ops_declared();

    std::vector<RedCandidate> candidates;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_keys;

    // Track (haystack_rep, needle_rep) pairs of active unreduced str.replace / str.replace_all
    // so positive str.contains(s, from) defers until AFTER replace/replace_all splits `s` once
    // (avoiding competing `ctn_pre ++ from ++ ctn_suf = rpa_pre ++ from ++ rpa_post` splits!).
    auto pair_key = [](uint32_t a, uint32_t b) noexcept -> uint64_t {
        return (static_cast<uint64_t>(a) << 32) | static_cast<uint64_t>(b);
    };
    std::unordered_set<uint64_t> replace_pairs;
    for (CCAppTerm* cc_app : state_.extf_terms()) {
        if (!cc_app || !cc_app->flat_term() || !cc_app->flat_term()->is_application()) continue;
        ApplicationTerm* app = cc_app->flat_term()->as_app();
        std::string_view op = StringRewriter::canonical_op_name(app->function()->name());
        if (op != smtlib::STR_REPLACE && op != smtlib::STR_REPLACE_ALL) continue;
        if (state_.is_simplified_this_check(app) || is_guarded_term_dead(app) ||
            state_.is_reduced_global(app) || state_.is_reduced_sat(app)) continue;
        if (cc_app->num_args() >= 2 && cc_app->arg(0) && cc_app->arg(1)) {
            replace_pairs.insert(pair_key(cc_app->arg(0)->rep()->id(), cc_app->arg(1)->rep()->id()));
        }
    }

    // 1. Collect active, unsimplified, unreduced Boolean extended predicates.
    for (const ActivePred& ap : state_.active_preds()) {
        if (!ap.term) continue;
        std::string_view op = StringRewriter::canonical_op_name(ap.term->function()->name());
        if (is_in_re_op(op) || !StringReductions::is_reducible_op(op)) continue;
        if (state_.is_simplified_this_check(ap.term)) continue;
        if (is_guarded_term_dead(ap.term)) continue;

        // Polarity-aware key for str.contains & const-pattern prefixof/suffixof.
        Term* red_key = state_.pred_red_key(ap);

        if (state_.is_reduced_global(red_key) || state_.is_reduced_sat(red_key)) continue;
        if (!seen_keys.insert(red_key).second) continue;

        int tier = 1;
        bool is_rec = false;
        const uint32_t d = extf_nesting_depth(ap.term);
        if (op == smtlib::STR_CONTAINS) {
            if (!ap.polarity) {
                if (ap.term->num_params() == 2 && StringState::is_string_const(ap.term->param(1))) {
                    // Negative constant contains -> zero-Skolem regex!
                    // Keep shallow (depth <= 1) at tier 1, but defer nested extf haystacks
                    // (e.g. ~contains(substr(substr(x, ...)), "A")) until after indexof (2)
                    // and substr (3) collapse the inner terms first!
                    tier = (d <= 1) ? 1 : 4;
                } else {
                    // Symbolic negative contains peels 1 character recursively.
                    tier = 6;
                    is_rec = true;
                }
            } else {
                // Positive str.contains: defer AFTER prefixof/suffixof (1), indexof (2),
                // at/substr (3), replace (4) — and if matching an active replace_all pair,
                // defer AFTER replace_all (7) so we never create duplicate ctn_pre/rpa_pre splits!
                if (ap.cc_app && ap.cc_app->num_args() >= 2 &&
                    ap.cc_app->arg(0) && ap.cc_app->arg(1) &&
                    replace_pairs.count(pair_key(ap.cc_app->arg(0)->rep()->id(),
                                                 ap.cc_app->arg(1)->rep()->id()))) {
                    tier = 8;
                } else {
                    tier = 5;
                }
            }
        }
        candidates.push_back(RedCandidate{ap.term, ap.polarity, red_key, tier, d, is_rec});
    }

    // 2. Collect active, unsimplified, unreduced non-Boolean extended functions.
    for (CCAppTerm* cc_app : state_.extf_terms()) {
        if (!cc_app || !cc_app->flat_term() || !cc_app->flat_term()->is_application()) continue;
        ApplicationTerm* app = cc_app->flat_term()->as_app();
        std::string_view op = StringRewriter::canonical_op_name(app->function()->name());

        // str.to_code is completely handled by CoreSolver::check_codes() (step 13).
        if (op == smtlib::STR_TO_CODE) continue;
        if (!StringReductions::is_reducible_op(op)) continue;
        if (state_.is_simplified_this_check(app)) continue;
        if (is_guarded_term_dead(app)) continue;
        if (state_.is_reduced_global(app) || state_.is_reduced_sat(app)) continue;
        if (!seen_keys.insert(app).second) continue;

        int tier = 4;
        bool is_rec = false;
        if (op == smtlib::STR_FROM_CODE) {
            tier = 1;
        } else if (op == smtlib::STR_INDEXOF) {
            tier = 2;
        } else if (op == smtlib::STR_AT) {
            tier = 3;
        } else if (op == smtlib::STR_SUBSTR) {
            // Keep `substr(s, 0, len(s) - 1)` (e.g. symbolic `from_pfx` emitted by reduce_replace)
            // at tier 4 alongside str.replace so unguarded symbolic prefixes don't preempt sibling replaces.
            bool is_proper_pfx_substr = false;
            if (app->num_params() == 3) {
                BigInt i0;
                Term* len_arg = app->param(2);
                if (StringRewriter::extract_int_const(app->param(1), i0) && i0.is_zero() &&
                    len_arg->is_application() && len_arg->as_app()->function()->is_intern() &&
                    len_arg->as_app()->function()->name() == smtlib::MINUS &&
                    len_arg->as_app()->num_params() == 2) {
                    Term* lhs_l = len_arg->as_app()->param(0);
                    BigInt c1;
                    if (lhs_l->is_application() && lhs_l->as_app()->function()->is_intern() &&
                        lhs_l->as_app()->function()->name() == smtlib::STR_LEN &&
                        lhs_l->as_app()->num_params() == 1 &&
                        lhs_l->as_app()->param(0) == app->param(0) &&
                        StringRewriter::extract_int_const(len_arg->as_app()->param(1), c1) &&
                        c1 == BigInt(1)) {
                        is_proper_pfx_substr = true;
                    }
                }
            }
            tier = is_proper_pfx_substr ? 4 : 3;
        } else if (op == smtlib::STR_REPLACE) {
            tier = 4;
        } else if (op == smtlib::STR_TO_INT && app->num_params() == 1 &&
                   app->param(0)->is_application() &&
                   app->param(0)->as_app()->function()->is_intern() &&
                   (app->param(0)->as_app()->function()->name() == smtlib::STR_AT ||
                    (app->param(0)->as_app()->function()->name() == smtlib::STR_SUBSTR &&
                     app->param(0)->as_app()->num_params() == 3 && [&]() {
                         BigInt lv;
                         return StringRewriter::extract_int_const(app->param(0)->as_app()->param(2), lv) &&
                                lv <= BigInt(1);
                     }()))) {
            // Syntactically bounded len <= 1 str.to_int is completely non-recursive!
            // Reduce ahead of recursive str.from_int/replace_all (tier 7) so bounds propagate first.
            tier = 3;
        } else {
            // Tier 7: replace_all, replace_re, replace_re_all, to_int, from_int
            tier = 7;
            is_rec = true;
        }
        uint32_t d = extf_nesting_depth(app);
        candidates.push_back(RedCandidate{app, std::nullopt, app, tier, d, is_rec});
    }

    if (candidates.empty()) return nullptr;

    // Sort by (tier, shallowest extf nesting depth) preserving registration order on ties,
    // so e.g. `indexof(x6, ":", 0)` ALWAYS reduces before `indexof(substr(x6, ...), ":", 0)`.
    std::stable_sort(candidates.begin(), candidates.end(),
                     [](const RedCandidate& a, const RedCandidate& b) noexcept {
                         if (a.tier != b.tier) return a.tier < b.tier;
                         return a.depth < b.depth;
                     });

    for (const RedCandidate& cand : candidates) {
        if (Clause* c = emit_reduction(cand)) {
            return c;
        }
        if (state_.has_conflict()) return state_.take_conflict();
        if (state_.sent_lemma()) return nullptr;
    }

    return nullptr;
}

} // namespace helix::strings
