#include "induct/induct_oracle.hpp"

#include "fo/fo_solver.hpp"
#include "induct/induct_term_clone.hpp"
#include "logic/exceptions.hpp"
#include "logic/function_symbol.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "option/option_map.hpp"
#include "util/logger.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <string>
#include <unordered_map>
#include <unordered_set>

namespace helix::induct {

namespace {

inline Term* unwrap_annot(Term* t) noexcept {
    while (t && t->is_annotated()) t = t->as_annot()->subterm();
    return t;
}

std::string_view tester_ctor_name(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_tester()) return {};
    if (!fn->indices().empty()) return fn->indices()[0];
    std::string_view nm = fn->name();
    if (nm.size() > 3 && nm.substr(0, 3) == "is-") return nm.substr(3);
    return {};
}

bool extract_int_const(const Term* t, int64_t& val) {
    if (!t) return false;
    t = unwrap_annot(const_cast<Term*>(t));
    if (t->is_constant() && t->as_const()->is_numeral()) {
        const BigInt bi = t->as_const()->as_bigint();
        if (bi.fits_i64()) {
            val = bi.to_i64();
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const auto* app = t->as_app();
        if (app->function()->name() == smtlib::MINUS && app->num_params() == 1) {
            int64_t inner = 0;
            if (extract_int_const(app->parameters()[0], inner) && inner != INT64_MIN) {
                val = -inner;
                return true;
            }
        }
    }
    return false;
}

Term* mk_int_const(Theory& th, int64_t v) {
    if (v >= 0) return th.numeral(v, th.int_sort());
    if (v == INT64_MIN) return th.numeral(BigInt(v), th.int_sort());
    return th.term(smtlib::MINUS, std::array<Term*, 1>{th.numeral(-v, th.int_sort())});
}

// Match an affine expression `v + offset` (including bare `v` with offset 0).
bool match_var_offset(Term* t, TermVariable* target_v, int64_t& out_offset) {
    t = unwrap_annot(t);
    if (!t || !target_v) return false;
    if (t == target_v) {
        out_offset = 0;
        return true;
    }
    if (t->is_application()) {
        auto* app = t->as_app();
        const std::string_view nm = app->function()->name();
        if (app->num_params() == 2 && (nm == smtlib::PLUS || nm == smtlib::MINUS)) {
            Term* a = unwrap_annot(app->parameters()[0]);
            Term* b = unwrap_annot(app->parameters()[1]);
            int64_t c = 0;
            if (a == target_v && extract_int_const(b, c)) {
                if (nm == smtlib::MINUS) {
                    if (c == INT64_MIN) return false;
                    out_offset = -c;
                } else {
                    out_offset = c;
                }
                return true;
            }
            if (nm == smtlib::PLUS && b == target_v && extract_int_const(a, c)) {
                out_offset = c;
                return true;
            }
        }
    }
    return false;
}

struct IntSimplCtx {
    TermVariable* k_var = nullptr;
    int64_t bound = 0;
    bool is_lower = true; // true: k_var >= bound; false: k_var <= bound
};

// Exact reduction of MatchTerm, DT testers/selectors, constructor equalities, Boolean constants,
// ground Int constant folding, algebraic `(- (+ k 1) 1) -> k` cancellation, and sound guarded
// Int comparisons under `k_var >= bound` (or `k_var <= bound`).
Term* simplify_dt_and_int(Theory& th, Term* root, const IntSimplCtx* ictx = nullptr) {
    if (!root) return nullptr;
    Term* cur = root;
    for (int iter = 0; iter < 4; ++iter) {
        Term* next = transform_term(th, cur, [&](Term* t) -> Term* {
            if (!t) return t;
            if (t->is_match()) {
                const auto* m = t->as_match();
                Term* dt = unwrap_annot(m->data_term());
                if (dt && dt->is_application() && dt->as_app()->function()->is_constructor()) {
                    FunctionSymbol* ctor = dt->as_app()->function();
                    auto ctor_args = dt->as_app()->parameters();
                    for (const auto& mc : m->cases()) {
                        if (mc.constructor == ctor && mc.vars.size() == ctor_args.size()) {
                            std::unordered_map<TermVariable*, Term*> subst;
                            subst.reserve(mc.vars.size() * 2 + 1);
                            for (size_t i = 0; i < mc.vars.size(); ++i) {
                                subst[mc.vars[i]] = ctor_args[i];
                            }
                            return substitute_term(th, mc.body, subst);
                        }
                        if (mc.constructor == nullptr) {
                            if (mc.vars.size() == 1) {
                                std::unordered_map<TermVariable*, Term*> subst{{mc.vars[0], dt}};
                                return substitute_term(th, mc.body, subst);
                            }
                            if (mc.vars.empty()) return mc.body;
                        }
                    }
                }
            } else if (t->is_application()) {
                const auto* app = t->as_app();
                FunctionSymbol* fn = app->function();
                const std::string_view nm = fn->name();

                if (fn->is_tester() && app->num_params() == 1) {
                    Term* arg = unwrap_annot(app->parameters()[0]);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        std::string_view expected = tester_ctor_name(fn);
                        if (!expected.empty()) {
                            return (arg->as_app()->function()->name() == expected)
                                       ? static_cast<Term*>(th.true_term())
                                       : static_cast<Term*>(th.false_term());
                        }
                    }
                } else if (fn->is_selector() && app->num_params() == 1) {
                    Term* arg = unwrap_annot(app->parameters()[0]);
                    if (arg && arg->is_application() && arg->as_app()->function()->is_constructor()) {
                        Sort* rs = arg->sort()->real_sort();
                        if (rs->is_datatype_sort()) {
                            const auto& ctors = rs->symbol()->dt_constructors();
                            for (const auto& c : ctors) {
                                if (c.name == arg->as_app()->function()->name()) {
                                    for (size_t si = 0; si < c.selectors.size(); ++si) {
                                        if (c.selectors[si] == fn->name() && si < arg->as_app()->num_params()) {
                                            return arg->as_app()->parameters()[si];
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if ((nm == smtlib::PLUS || nm == smtlib::MINUS) && app->num_params() == 2) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    int64_t ca = 0, cb = 0;
                    if (extract_int_const(a, ca) && extract_int_const(b, cb)) {
                        __int128 r = (nm == smtlib::PLUS)
                                         ? (static_cast<__int128>(ca) + static_cast<__int128>(cb))
                                         : (static_cast<__int128>(ca) - static_cast<__int128>(cb));
                        if (r >= INT64_MIN && r <= INT64_MAX) {
                            return mk_int_const(th, static_cast<int64_t>(r));
                        }
                    }
                    // Unconditional affine cancellation: `(- (+ k c1) c2)` -> `k` when `c1 == c2`, etc.
                    if (ictx && ictx->k_var && extract_int_const(b, cb)) {
                        int64_t off = 0;
                        if (match_var_offset(a, ictx->k_var, off)) {
                            __int128 noff = (nm == smtlib::PLUS)
                                                ? (static_cast<__int128>(off) + static_cast<__int128>(cb))
                                                : (static_cast<__int128>(off) - static_cast<__int128>(cb));
                            if (noff == 0) return ictx->k_var;
                            if (noff > 0 && noff <= INT64_MAX) {
                                return th.term(smtlib::PLUS, std::array<Term*, 2>{
                                    ictx->k_var, mk_int_const(th, static_cast<int64_t>(noff))});
                            }
                            if (noff < 0 && -noff <= INT64_MAX) {
                                return th.term(smtlib::MINUS, std::array<Term*, 2>{
                                    ictx->k_var, mk_int_const(th, static_cast<int64_t>(-noff))});
                            }
                        }
                    }
                } else if ((nm == smtlib::LEQ || nm == smtlib::LT ||
                            nm == smtlib::GEQ || nm == smtlib::GT ||
                            nm == smtlib::EQUALS) &&
                           app->num_params() == 2) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    if (nm == smtlib::EQUALS && a == b) return th.true_term();

                    // Ground Int comparison folding
                    int64_t ca = 0, cb = 0;
                    if (a && b && a->sort()->real_sort()->is_int_sort() &&
                        b->sort()->real_sort()->is_int_sort() &&
                        extract_int_const(a, ca) && extract_int_const(b, cb)) {
                        bool res = false;
                        if (nm == smtlib::LEQ) res = (ca <= cb);
                        else if (nm == smtlib::LT) res = (ca < cb);
                        else if (nm == smtlib::GEQ) res = (ca >= cb);
                        else if (nm == smtlib::GT) res = (ca > cb);
                        else if (nm == smtlib::EQUALS) res = (ca == cb);
                        return res ? static_cast<Term*>(th.true_term())
                                   : static_cast<Term*>(th.false_term());
                    }

                    // Sound guarded Int comparison folding for `k_var + off <op> c` under `k_var >= bound` (or `<= bound`).
                    if (ictx && ictx->k_var && a && b &&
                        a->sort()->real_sort()->is_int_sort() &&
                        b->sort()->real_sort()->is_int_sort()) {
                        int64_t off = 0, c = 0;
                        std::string_view eff_op = nm;
                        bool matched = false;
                        if (match_var_offset(a, ictx->k_var, off) && extract_int_const(b, c)) {
                            matched = true;
                        } else if (match_var_offset(b, ictx->k_var, off) && extract_int_const(a, c)) {
                            matched = true;
                            if (nm == smtlib::LEQ) eff_op = smtlib::GEQ;
                            else if (nm == smtlib::LT) eff_op = smtlib::GT;
                            else if (nm == smtlib::GEQ) eff_op = smtlib::LEQ;
                            else if (nm == smtlib::GT) eff_op = smtlib::LT;
                        }
                        if (matched) {
                            const __int128 eff_bound = static_cast<__int128>(ictx->bound) + static_cast<__int128>(off);
                            const __int128 rhs_c = static_cast<__int128>(c);
                            if (ictx->is_lower) {
                                // Known: (k_var + off) >= eff_bound
                                if (eff_op == smtlib::LEQ && rhs_c < eff_bound) return th.false_term();
                                if (eff_op == smtlib::LT && rhs_c <= eff_bound) return th.false_term();
                                if (eff_op == smtlib::EQUALS && rhs_c < eff_bound) return th.false_term();
                                if (eff_op == smtlib::GEQ && rhs_c <= eff_bound) return th.true_term();
                                if (eff_op == smtlib::GT && rhs_c < eff_bound) return th.true_term();
                            } else {
                                // Known: (k_var + off) <= eff_bound
                                if (eff_op == smtlib::GEQ && rhs_c > eff_bound) return th.false_term();
                                if (eff_op == smtlib::GT && rhs_c >= eff_bound) return th.false_term();
                                if (eff_op == smtlib::EQUALS && rhs_c > eff_bound) return th.false_term();
                                if (eff_op == smtlib::LEQ && rhs_c >= eff_bound) return th.true_term();
                                if (eff_op == smtlib::LT && rhs_c > eff_bound) return th.true_term();
                            }
                        }
                    }

                    // Constructor equality reduction
                    if (nm == smtlib::EQUALS && a && b && a->is_application() && b->is_application() &&
                        a->as_app()->function()->is_constructor() &&
                        b->as_app()->function()->is_constructor()) {
                        if (a->as_app()->function() != b->as_app()->function()) {
                            return th.false_term();
                        }
                        if (a->as_app()->num_params() == 0) return th.true_term();
                        std::vector<Term*> eqs;
                        eqs.reserve(a->as_app()->num_params());
                        for (size_t i = 0; i < a->as_app()->num_params(); ++i) {
                            eqs.push_back(th.mk_eq(a->as_app()->parameters()[i], b->as_app()->parameters()[i]));
                        }
                        return eqs.size() == 1 ? eqs[0] : static_cast<Term*>(th.mk_and(eqs));
                    }
                } else if (nm == smtlib::ITE && app->num_params() == 3) {
                    Term* cond = unwrap_annot(app->parameters()[0]);
                    if (cond == th.true_term()) return app->parameters()[1];
                    if (cond == th.false_term()) return app->parameters()[2];
                    if (app->parameters()[1] == app->parameters()[2]) return app->parameters()[1];
                } else if (nm == smtlib::NOT && app->num_params() == 1) {
                    Term* p = unwrap_annot(app->parameters()[0]);
                    if (p == th.true_term()) return th.false_term();
                    if (p == th.false_term()) return th.true_term();
                } else if (nm == smtlib::AND) {
                    std::vector<Term*> kept;
                    bool changed = false;
                    for (Term* p : app->parameters()) {
                        Term* sp = unwrap_annot(p);
                        if (sp == th.false_term()) return th.false_term();
                        if (sp == th.true_term()) { changed = true; continue; }
                        kept.push_back(p);
                    }
                    if (changed) {
                        if (kept.empty()) return th.true_term();
                        if (kept.size() == 1) return kept[0];
                        return th.mk_and(kept);
                    }
                } else if (nm == smtlib::OR) {
                    std::vector<Term*> kept;
                    bool changed = false;
                    for (Term* p : app->parameters()) {
                        Term* sp = unwrap_annot(p);
                        if (sp == th.true_term()) return th.true_term();
                        if (sp == th.false_term()) { changed = true; continue; }
                        kept.push_back(p);
                    }
                    if (changed) {
                        if (kept.empty()) return th.false_term();
                        if (kept.size() == 1) return kept[0];
                        return th.mk_or(kept);
                    }
                } else if (nm == smtlib::IMPLIES && app->num_params() == 2) {
                    Term* a = unwrap_annot(app->parameters()[0]);
                    Term* b = unwrap_annot(app->parameters()[1]);
                    if (a == th.false_term() || b == th.true_term()) return th.true_term();
                    if (a == th.true_term()) return b;
                }
            }
            return t;
        });
        if (!next || next == cur) break;
        cur = next;
    }
    return cur;
}

bool arg_is_unfold_trigger(const Term* arg) {
    if (!arg) return false;
    arg = unwrap_annot(const_cast<Term*>(arg));
    if (arg->is_constant()) return true;
    if (arg->is_application()) {
        const auto* app = arg->as_app();
        if (app->function()->is_constructor()) return true;
        if ((app->function()->name() == smtlib::PLUS ||
             app->function()->name() == smtlib::MINUS) &&
            app->num_params() == 2) {
            return true;
        }
    }
    return false;
}

TermVariable* find_tested_dt_var(Term* cond, std::span<TermVariable* const> candidates) {
    cond = unwrap_annot(cond);
    while (cond && cond->is_application() &&
           cond->as_app()->function()->name() == smtlib::NOT &&
           cond->as_app()->num_params() == 1) {
        cond = unwrap_annot(cond->as_app()->parameters()[0]);
    }
    if (!cond || !cond->is_application()) return nullptr;
    auto* app = cond->as_app();
    FunctionSymbol* fn = app->function();
    if (fn->is_tester() && app->num_params() == 1) {
        Term* arg = unwrap_annot(app->parameters()[0]);
        for (TermVariable* v : candidates) {
            if (arg == v && v->sort()->real_sort()->is_datatype_sort()) return v;
        }
    } else if (fn->name() == smtlib::EQUALS && app->num_params() == 2) {
        Term* a = unwrap_annot(app->parameters()[0]);
        Term* b = unwrap_annot(app->parameters()[1]);
        for (TermVariable* v : candidates) {
            if (!v->sort()->real_sort()->is_datatype_sort()) continue;
            if ((a == v && b->is_application() && b->as_app()->function()->is_constructor() && b->as_app()->num_params() == 0) ||
                (b == v && a->is_application() && a->as_app()->function()->is_constructor() && a->as_app()->num_params() == 0)) {
                return v;
            }
        }
    }
    return nullptr;
}

struct IntGuardMatch {
    TermVariable* var = nullptr;
    int64_t boundary = 0;     // Base point b (e.g. 0)
    bool try_upward = true;   // Specialize n := (+ k 1) under (>= k boundary)
    bool try_downward = false;// Specialize n := (- k 1) under (<= k boundary)
    bool emit_leq_range = false; // Also emit `(=> (<= n boundary) ...)` for `ite (<= n b)`
};

bool find_tested_int_var(Term* cond,
                         std::span<TermVariable* const> candidates,
                         Term* full_body,
                         IntGuardMatch& out) {
    cond = unwrap_annot(cond);
    while (cond && cond->is_application() &&
           cond->as_app()->function()->name() == smtlib::NOT &&
           cond->as_app()->num_params() == 1) {
        cond = unwrap_annot(cond->as_app()->parameters()[0]);
    }
    if (!cond || !cond->is_application()) return false;
    auto* app = cond->as_app();
    const std::string_view nm = app->function()->name();
    if (nm == smtlib::AND || nm == smtlib::OR) {
        for (Term* p : app->parameters()) {
            if (find_tested_int_var(p, candidates, full_body, out)) return true;
        }
        return false;
    }
    if (app->num_params() != 2) return false;
    if (nm != smtlib::LEQ && nm != smtlib::LT && nm != smtlib::GEQ &&
        nm != smtlib::GT && nm != smtlib::EQUALS) {
        return false;
    }

    Term* a = unwrap_annot(app->parameters()[0]);
    Term* b = unwrap_annot(app->parameters()[1]);
    int64_t c = 0;
    TermVariable* iv = nullptr;
    std::string_view eff = nm;
    for (TermVariable* v : candidates) {
        if (!v->sort()->real_sort()->is_int_sort()) continue;
        if (a == v && extract_int_const(b, c)) { iv = v; break; }
        if (b == v && extract_int_const(a, c)) {
            iv = v;
            if (nm == smtlib::LEQ) eff = smtlib::GEQ;
            else if (nm == smtlib::LT) eff = smtlib::GT;
            else if (nm == smtlib::GEQ) eff = smtlib::LEQ;
            else if (nm == smtlib::GT) eff = smtlib::LT;
            break;
        }
    }
    if (!iv || c < -4 || c > 4) return false;

    // Detect if body steps downward `(+ n 1)` (recursion toward `boundary` from below) vs upward `(- n 1)`.
    bool sees_plus1 = false;
    bool sees_minus1 = false;
    {
        std::vector<Term*> stk{full_body};
        std::unordered_set<Term*> vis;
        while (!stk.empty()) {
            Term* t = unwrap_annot(stk.back());
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                auto* tapp = t->as_app();
                const std::string_view tnm = tapp->function()->name();
                if (tapp->num_params() == 2 && (tnm == smtlib::PLUS || tnm == smtlib::MINUS)) {
                    int64_t k = 0;
                    Term* p0 = unwrap_annot(tapp->parameters()[0]);
                    Term* p1 = unwrap_annot(tapp->parameters()[1]);
                    if (p0 == iv && extract_int_const(p1, k)) {
                        if ((tnm == smtlib::PLUS && k > 0) || (tnm == smtlib::MINUS && k < 0)) sees_plus1 = true;
                        if ((tnm == smtlib::MINUS && k > 0) || (tnm == smtlib::PLUS && k < 0)) sees_minus1 = true;
                    } else if (tnm == smtlib::PLUS && p1 == iv && extract_int_const(p0, k)) {
                        if (k > 0) sees_plus1 = true;
                        if (k < 0) sees_minus1 = true;
                    }
                }
                for (Term* p : tapp->parameters()) stk.push_back(p);
            } else if (t->is_match()) {
                stk.push_back(t->as_match()->data_term());
                for (const auto& mc : t->as_match()->cases()) stk.push_back(mc.body);
            }
        }
    }

    out.var = iv;
    out.try_upward = true;
    out.try_downward = false;
    out.emit_leq_range = false;
    if (eff == smtlib::LEQ) {
        out.boundary = c;
        out.try_upward = true;
        out.emit_leq_range = true;
    } else if (eff == smtlib::LT) {
        out.boundary = c - 1;
        out.try_upward = true;
        out.emit_leq_range = true;
    } else if (eff == smtlib::GT) {
        out.boundary = c;
        out.try_upward = true;
        out.emit_leq_range = true;
    } else if (eff == smtlib::GEQ) {
        if (sees_plus1 && !sees_minus1) {
            out.boundary = c;
            out.try_upward = false;
            out.try_downward = true;
        } else {
            out.boundary = c - 1;
            out.try_upward = true;
            out.emit_leq_range = true;
        }
    } else {
        // `(= n c)`
        out.boundary = c;
        out.try_upward = true;
        out.try_downward = sees_plus1;
    }
    return true;
}

// Find a DT variable inside `term` that is directly scrutinized by `match` or `ite` tester/ctor-eq.
TermVariable* find_inner_dt_var(Term* term, std::span<TermVariable* const> candidates) {
    term = unwrap_annot(term);
    if (!term) return nullptr;
    std::vector<Term*> stk{term};
    std::unordered_set<Term*> vis;
    while (!stk.empty()) {
        Term* t = unwrap_annot(stk.back());
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_match()) {
            Term* dt = unwrap_annot(t->as_match()->data_term());
            for (TermVariable* v : candidates) {
                if (dt == v && v->sort()->real_sort()->is_datatype_sort()) return v;
            }
        } else if (t->is_application()) {
            auto* app = t->as_app();
            const std::string_view nm = app->function()->name();
            if (nm == smtlib::ITE && app->num_params() == 3) {
                if (TermVariable* v = find_tested_dt_var(app->parameters()[0], candidates)) return v;
            }
            if (nm == smtlib::EQUALS || nm == smtlib::IMPLIES || nm == smtlib::ITE || nm == smtlib::AND) {
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
    }
    return nullptr;
}

// Emit specialized constructor cases for `target_v` on `formula` (with optional `guard` implication).
void emit_dt_specializations(Theory& th,
                             Term* formula,
                             Term* guard,
                             std::span<TermVariable* const> qvars,
                             TermVariable* target_v,
                             const IntSimplCtx* ictx,
                             uint32_t src_idx,
                             int32_t src_lid,
                             size_t& added,
                             size_t cap,
                             std::vector<InductOracle::TrackedHint>& out_axioms) {
    if (!target_v || added >= cap) return;
    Sort* rs = target_v->sort()->real_sort();
    if (!rs->is_datatype_sort()) return;
    SortSymbol* sym = rs->symbol();
    auto dt_args = rs->args();
    const auto& ctors = sym->dt_constructors();
    if (ctors.size() < 2 || ctors.size() > 6) return;

    for (size_t ci = 0; ci < ctors.size() && added < cap; ++ci) {
        FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
        std::vector<TermVariable*> nvars;
        std::vector<Term*> cargs;
        for (size_t si = 0; si < ctors[ci].selector_sorts.size(); ++si) {
            Sort* ss = ctors[ci].selector_sorts[si];
            Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
            TermVariable* cv = th.create_fresh_term_variable("qc", inst_s);
            nvars.push_back(cv);
            cargs.push_back(cv);
        }
        for (TermVariable* ov : qvars) {
            if (ov != target_v) nvars.push_back(ov);
        }
        Term* ctor_app = cargs.empty() ? static_cast<Term*>(th.term(cfn))
                                       : static_cast<Term*>(th.term(cfn, cargs));
        std::unordered_map<TermVariable*, Term*> subst{{target_v, ctor_app}};
        Term* inst = substitute_term(th, formula, subst);
        Term* simp = simplify_dt_and_int(th, inst, ictx);
        if (!simp || simp == th.true_term()) continue;
        Term* body = guard ? static_cast<Term*>(th.mk_implies(guard, simp)) : simp;
        Term* closed = nvars.empty() ? body : static_cast<Term*>(th.forall(nvars, body));
        out_axioms.push_back(InductOracle::TrackedHint{closed, src_idx, src_lid});
        ++added;
    }
}

Term* flatten_curried_forall(Theory& th, Term* t) {
    if (!t) return t;
    Term* s = unwrap_annot(t);
    if (!s || !s->is_quantified() || !s->as_quant()->is_forall()) return t;
    Term* inner = unwrap_annot(s->as_quant()->subformula());
    if (!inner || !inner->is_quantified() || !inner->as_quant()->is_forall()) return t;
    std::vector<TermVariable*> vars;
    Term* cur = s;
    while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
        for (TermVariable* v : cur->as_quant()->variables()) vars.push_back(v);
        cur = unwrap_annot(cur->as_quant()->subformula());
    }
    return (cur && !vars.empty()) ? static_cast<Term*>(th.forall(vars, cur)) : t;
}

} // namespace

void InductOracle::collect_rec_unfold_hints(Theory& th,
                                            std::span<Term* const> roots,
                                            std::vector<TrackedHint>& out_hints) const {
    if (rec_defs_.empty() || cfg_.max_unfold_instances == 0) return;

    std::unordered_map<const FunctionSymbol*, std::pair<const RecFunDef*, uint32_t>> def_map;
    def_map.reserve(rec_defs_.size() * 2 + 1);
    for (size_t r = 0; r < rec_defs_.size(); ++r) {
        if (rec_defs_[r].fn && rec_defs_[r].body) {
            def_map[rec_defs_[r].fn] = {&rec_defs_[r], rec_def_source_idx(r)};
        }
    }

    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_apps;
    std::vector<Term*> frontier(roots.begin(), roots.end());

    for (int round = 0; round < 2 && out_hints.size() < cfg_.max_unfold_instances; ++round) {
        std::vector<Term*> next_frontier;
        std::unordered_set<const Term*> vis;
        std::vector<const Term*> stk(frontier.begin(), frontier.end());
        while (!stk.empty() && out_hints.size() < cfg_.max_unfold_instances) {
            const Term* cur = stk.back();
            stk.pop_back();
            if (!cur || !vis.insert(cur).second) continue;
            switch (cur->kind()) {
                case TermKind::Application: {
                    auto* app = const_cast<ApplicationTerm*>(cur->as_app());
                    for (Term* p : app->parameters()) stk.push_back(p);

                    auto dit = def_map.find(app->function());
                    if (dit == def_map.end()) break;
                    const RecFunDef* def = dit->second.first;
                    const uint32_t src_idx = dit->second.second;
                    if (def->params.size() != app->num_params()) break;
                    if (!seen_apps.insert(app).second) break;

                    compute_free_vars(app);
                    if (!is_closed(app)) break;
                    bool has_trigger = false;
                    for (Term* p : app->parameters()) {
                        if (arg_is_unfold_trigger(p)) {
                            has_trigger = true;
                            break;
                        }
                    }
                    if (!has_trigger) break;

                    std::unordered_map<TermVariable*, Term*> subst;
                    subst.reserve(def->params.size() * 2 + 1);
                    for (size_t i = 0; i < def->params.size(); ++i) {
                        subst[def->params[i]] = app->parameters()[i];
                    }
                    Term* inst_body = substitute_term(th, def->body, subst);
                    Term* simp_body = simplify_dt_and_int(th, inst_body);
                    if (simp_body) {
                        Term* eq = th.mk_eq(app, simp_body);
                        out_hints.push_back(TrackedHint{eq, src_idx, -1});
                        next_frontier.push_back(simp_body);
                    }
                    break;
                }
                case TermKind::Annotated:
                    stk.push_back(cur->as_annot()->subterm());
                    break;
                case TermKind::Let:
                    for (Term* v : cur->as_let()->values()) stk.push_back(v);
                    stk.push_back(cur->as_let()->subterm());
                    break;
                case TermKind::Match:
                    stk.push_back(cur->as_match()->data_term());
                    for (const auto& c : cur->as_match()->cases()) stk.push_back(c.body);
                    break;
                default:
                    break;
            }
        }
        if (next_frontier.empty()) break;
        frontier = std::move(next_frontier);
    }
}

void InductOracle::collect_rec_ctor_axioms(
    Theory& th,
    std::vector<TrackedHint>& out_axioms,
    std::unordered_set<const Term*>* out_replaced_rec_axioms) const {
    for (size_t r = 0; r < rec_defs_.size(); ++r) {
        const RecFunDef& def = rec_defs_[r];
        if (!def.fn || !def.body || def.params.empty()) continue;
        Term* body = formula_unlet(strip_annotations(def.body));
        if (!body) continue;
        const uint32_t src_idx = rec_def_source_idx(r);

        auto emit_for_param = [&](int match_param) -> bool {
            Sort* rs = def.params[match_param]->sort()->real_sort();
            if (!rs->is_datatype_sort()) return false;
            SortSymbol* sym = rs->symbol();
            auto dt_args = rs->args();
            const auto& ctors = sym->dt_constructors();
            if (ctors.empty() || ctors.size() > 8) return false;
            size_t emitted_cases = 0;
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                FunctionSymbol* cfn = th.instantiate_dt_constructor(sym, ci, dt_args);
                std::vector<TermVariable*> qvars;
                std::vector<Term*> call_args;
                call_args.reserve(def.params.size());
                std::unordered_map<TermVariable*, Term*> subst;

                std::vector<Term*> ctor_args;
                ctor_args.reserve(ctors[ci].selector_sorts.size());
                for (size_t si = 0; si < ctors[ci].selector_sorts.size(); ++si) {
                    Sort* ss = ctors[ci].selector_sorts[si];
                    Sort* inst_s = (sym->num_params() > 0) ? ss->map_sort(dt_args)->real_sort() : ss->real_sort();
                    TermVariable* cv = th.create_fresh_term_variable("mc", inst_s);
                    qvars.push_back(cv);
                    ctor_args.push_back(cv);
                }
                Term* ctor_app = ctor_args.empty() ? static_cast<Term*>(th.term(cfn))
                                                   : static_cast<Term*>(th.term(cfn, ctor_args));
                for (size_t pi = 0; pi < def.params.size(); ++pi) {
                    if (static_cast<int>(pi) == match_param) {
                        call_args.push_back(ctor_app);
                        subst[def.params[pi]] = ctor_app;
                    } else {
                        qvars.push_back(def.params[pi]);
                        call_args.push_back(def.params[pi]);
                    }
                }
                Term* inst_body = substitute_term(th, body, subst);
                Term* simp_body = simplify_dt_and_int(th, inst_body);
                if (!simp_body) continue;

                // If `simp_body` is a nested `match` on another ADT variable in `qvars`
                // (either another ADT parameter OR a constructor-field pattern variable),
                // expand that variable's constructors too so zero `match` terms remain!
                bool expanded_inner = false;
                if (simp_body->is_match()) {
                    Term* scrut2 = unwrap_annot(simp_body->as_match()->data_term());
                    TermVariable* inner_qv = nullptr;
                    for (TermVariable* qv : qvars) {
                        if (qv == scrut2) { inner_qv = qv; break; }
                    }
                    if (inner_qv) {
                        Sort* rs2 = inner_qv->sort()->real_sort();
                        if (rs2->is_datatype_sort() && !rs2->symbol()->dt_constructors().empty() &&
                            rs2->symbol()->dt_constructors().size() <= 6) {
                            SortSymbol* sym2 = rs2->symbol();
                            auto dt_args2 = rs2->args();
                            const auto& ctors2 = sym2->dt_constructors();
                            for (size_t ci2 = 0; ci2 < ctors2.size(); ++ci2) {
                                FunctionSymbol* cfn2 = th.instantiate_dt_constructor(sym2, ci2, dt_args2);
                                std::vector<TermVariable*> qvars2;
                                for (TermVariable* qv : qvars) {
                                    if (qv != inner_qv) qvars2.push_back(qv);
                                }
                                std::vector<Term*> cargs2;
                                for (Sort* ss2 : ctors2[ci2].selector_sorts) {
                                    Sort* is2 = (sym2->num_params() > 0) ? ss2->map_sort(dt_args2)->real_sort()
                                                                         : ss2->real_sort();
                                    TermVariable* cv2 = th.create_fresh_term_variable("mc2", is2);
                                    qvars2.push_back(cv2);
                                    cargs2.push_back(cv2);
                                }
                                Term* ctor2 = cargs2.empty() ? static_cast<Term*>(th.term(cfn2))
                                                             : static_cast<Term*>(th.term(cfn2, cargs2));
                                std::unordered_map<TermVariable*, Term*> sub2{{inner_qv, ctor2}};
                                std::vector<Term*> call_args2;
                                call_args2.reserve(call_args.size());
                                for (Term* ca : call_args) {
                                    call_args2.push_back(substitute_term(th, ca, sub2));
                                }
                                Term* sb2 = simplify_dt_and_int(th, substitute_term(th, simp_body, sub2));
                                if (!sb2) continue;
                                Term* lhs2 = th.term(def.fn, call_args2);
                                Term* eq2 = th.mk_eq(lhs2, sb2);
                                Term* ax2 = qvars2.empty() ? eq2 : static_cast<Term*>(th.forall(qvars2, eq2));
                                out_axioms.push_back(TrackedHint{ax2, src_idx, -1});
                            }
                            expanded_inner = true;
                        }
                    }
                }
                if (!expanded_inner) {
                    Term* lhs = th.term(def.fn, call_args);
                    Term* eq = th.mk_eq(lhs, simp_body);
                    Term* ax = qvars.empty() ? eq : static_cast<Term*>(th.forall(qvars, eq));
                    out_axioms.push_back(TrackedHint{ax, src_idx, -1});
                }
                ++emitted_cases;
            }
            return emitted_cases == ctors.size();
        };

        bool replaced = false;
        if (body->is_match()) {
            Term* scrut = unwrap_annot(body->as_match()->data_term());
            for (size_t i = 0; i < def.params.size(); ++i) {
                if (def.params[i] == scrut) {
                    replaced = emit_for_param(static_cast<int>(i));
                    break;
                }
            }
        } else if (body->is_application() && body->as_app()->function()->name() == smtlib::ITE &&
                   body->as_app()->num_params() == 3) {
            if (TermVariable* tv = find_tested_dt_var(body->as_app()->parameters()[0], def.params)) {
                for (size_t i = 0; i < def.params.size(); ++i) {
                    if (def.params[i] == tv) {
                        replaced = emit_for_param(static_cast<int>(i));
                        break;
                    }
                }
            }
        }
        if (replaced && out_replaced_rec_axioms && r < rec_axioms_.size() && rec_axioms_[r]) {
            out_replaced_rec_axioms->insert(rec_axioms_[r]);
            out_replaced_rec_axioms->insert(unwrap_annot(rec_axioms_[r]));
        }
    }
}

void InductOracle::collect_quant_ctor_axioms(
    Theory& th,
    std::span<Term* const> axioms,
    std::span<const uint32_t> axiom_indices,
    std::span<const int32_t> axiom_lemma_ids,
    std::vector<TrackedHint>& out_axioms,
    std::unordered_set<const Term*>* out_replaced_axioms) const {
    // Sound universal instantiation for quantified axioms testing:
    //   1) ADT variables via `((_ is C) v)` or `(= v nullary_ctor)` inside `ite` / `and` / `=>`
    //   2) Int variables via `ite (<= n b)` / `ite (< n b)` / `ite (= n b)` / `ite (>= n b)` / `ite (> n b)`
    //      on boundary `b` (e.g. `0`), step `k + 1` (guarded by `k >= b`), and nested ADT constructors!
    constexpr size_t kMaxQuantCtorHints = 48;
    size_t added = 0;

    auto find_var_in_cond = [](Term* cond, std::span<TermVariable* const> qvars) -> TermVariable* {
        if (!cond) return nullptr;
        if (TermVariable* v = find_tested_dt_var(cond, qvars)) return v;
        cond = unwrap_annot(cond);
        if (cond->is_application() && cond->as_app()->function()->name() == smtlib::AND) {
            for (Term* p : cond->as_app()->parameters()) {
                if (TermVariable* v = find_tested_dt_var(p, qvars)) return v;
            }
        }
        return nullptr;
    };

    for (size_t ai = 0; ai < axioms.size(); ++ai) {
        if (added >= kMaxQuantCtorHints) break;
        Term* raw_ax = axioms[ai];
        const uint32_t src_idx = (ai < axiom_indices.size()) ? axiom_indices[ai] : SubgoalRecord::kSyntheticIdx;
        const int32_t src_lid = (ai < axiom_lemma_ids.size()) ? axiom_lemma_ids[ai] : -1;

        Term* cur = unwrap_annot(raw_ax);
        if (!cur || !cur->is_quantified() || !cur->as_quant()->is_forall()) continue;

        std::vector<TermVariable*> qvars;
        while (cur && cur->is_quantified() && cur->as_quant()->is_forall()) {
            for (TermVariable* v : cur->as_quant()->variables()) qvars.push_back(v);
            cur = unwrap_annot(cur->as_quant()->subformula());
        }
        if (!cur || !cur->is_application() || qvars.size() > 6) continue;
        auto* app = cur->as_app();
        const std::string_view nm = app->function()->name();

        // 1. Check for ADT-tested variable in `=`, `=>`, `ite`, or `and`.
        TermVariable* target_dt_v = nullptr;
        IntGuardMatch int_match;
        bool has_int_guard = false;

        auto scan_side = [&](Term* side) {
            if (!side || !side->is_application()) return;
            auto* sapp = side->as_app();
            if (sapp->function()->name() == smtlib::ITE && sapp->num_params() == 3) {
                if (!target_dt_v) target_dt_v = find_var_in_cond(sapp->parameters()[0], qvars);
                if (!has_int_guard) {
                    has_int_guard = find_tested_int_var(sapp->parameters()[0], qvars, side, int_match);
                }
            } else if (sapp->function()->name() == smtlib::AND) {
                if (!target_dt_v) target_dt_v = find_var_in_cond(side, qvars);
            }
        };

        if (nm == smtlib::EQUALS && app->num_params() == 2) {
            scan_side(unwrap_annot(app->parameters()[0]));
            scan_side(unwrap_annot(app->parameters()[1]));
        } else if (nm == smtlib::IMPLIES && app->num_params() == 2) {
            target_dt_v = find_var_in_cond(unwrap_annot(app->parameters()[0]), qvars);
            if (!target_dt_v) {
                Term* rhs = unwrap_annot(app->parameters()[1]);
                if (rhs && rhs->is_application() && rhs->as_app()->function()->name() == smtlib::EQUALS &&
                    rhs->as_app()->num_params() == 2) {
                    scan_side(unwrap_annot(rhs->as_app()->parameters()[0]));
                    scan_side(unwrap_annot(rhs->as_app()->parameters()[1]));
                } else {
                    scan_side(rhs);
                }
            }
        } else if (nm == smtlib::ITE && app->num_params() == 3) {
            target_dt_v = find_var_in_cond(unwrap_annot(app->parameters()[0]), qvars);
            if (!has_int_guard) {
                has_int_guard = find_tested_int_var(app->parameters()[0], qvars, cur, int_match);
            }
        } else {
            continue;
        }

        // Emit DT constructor specializations if an ADT variable was tested directly.
        if (target_dt_v) {
            emit_dt_specializations(th, cur, nullptr, qvars, target_dt_v, nullptr,
                                    src_idx, src_lid, added, kMaxQuantCtorHints, out_axioms);
        }

        // Emit Int boundary (`b`, `<= b`) and step (`k + 1` under `k >= b`, or `k - 1` under `k <= b`)
        // specializations, PLUS mixed Int + ADT nested constructor specializations!
        if (has_int_guard && int_match.var && added < kMaxQuantCtorHints) {
            TermVariable* nv = int_match.var;
            std::vector<TermVariable*> rem_vars;
            for (TermVariable* ov : qvars) {
                if (ov != nv) rem_vars.push_back(ov);
            }

            // (a) Boundary point `n := b` (e.g. `n := 0`)
            {
                Term* b_term = mk_int_const(th, int_match.boundary);
                std::unordered_map<TermVariable*, Term*> subst{{nv, b_term}};
                Term* inst = substitute_term(th, cur, subst);
                Term* simp = simplify_dt_and_int(th, inst);
                if (simp && simp != th.true_term()) {
                    Term* closed = rem_vars.empty() ? simp : static_cast<Term*>(th.forall(rem_vars, simp));
                    out_axioms.push_back(TrackedHint{closed, src_idx, src_lid});
                    ++added;
                    // Mixed Int + ADT: if `simp` still tests/matches an ADT var, specialize it too!
                    if (added < kMaxQuantCtorHints) {
                        if (TermVariable* inner_dt = find_inner_dt_var(simp, rem_vars)) {
                            emit_dt_specializations(th, simp, nullptr, rem_vars, inner_dt, nullptr,
                                                    src_idx, src_lid, added, kMaxQuantCtorHints, out_axioms);
                        }
                    }
                }
            }

            // (b) Range base case `∀n, vs. (=> (<= n b) simp)` for `ite (<= n b)` / `ite (< n b+1)`!
            bool emitted_leq_range_ok = false;
            if (int_match.emit_leq_range && added < kMaxQuantCtorHints) {
                IntSimplCtx bctx{nv, int_match.boundary, /*is_lower=*/false};
                Term* simp_leq = simplify_dt_and_int(th, cur, &bctx);
                if (simp_leq && simp_leq != cur && simp_leq != th.true_term()) {
                    Term* guard = th.term(smtlib::LEQ, std::array<Term*, 2>{nv, mk_int_const(th, int_match.boundary)});
                    Term* imp = th.mk_implies(guard, simp_leq);
                    Term* closed = static_cast<Term*>(th.forall(qvars, imp));
                    out_axioms.push_back(TrackedHint{closed, src_idx, src_lid});
                    ++added;
                    emitted_leq_range_ok = true;
                }
            }

            // (c) Upward step `n := (+ k 1)` guarded by `(>= k b)` (e.g. `k >= 0 => f(k+1) = ...`)!
            if (int_match.try_upward && added < kMaxQuantCtorHints) {
                TermVariable* kv = th.create_fresh_term_variable("qi", th.int_sort());
                Term* k_plus_1 = th.term(smtlib::PLUS, std::array<Term*, 2>{kv, th.numeral(1, th.int_sort())});
                std::unordered_map<TermVariable*, Term*> subst{{nv, k_plus_1}};
                Term* inst = substitute_term(th, cur, subst);
                IntSimplCtx uctx{kv, int_match.boundary, /*is_lower=*/true};
                Term* simp = simplify_dt_and_int(th, inst, &uctx);
                if (simp && simp != th.true_term()) {
                    Term* guard = th.term(smtlib::GEQ, std::array<Term*, 2>{kv, mk_int_const(th, int_match.boundary)});
                    std::vector<TermVariable*> step_vars;
                    step_vars.reserve(1 + rem_vars.size());
                    step_vars.push_back(kv);
                    step_vars.insert(step_vars.end(), rem_vars.begin(), rem_vars.end());

                    // Mixed Int + ADT: if `simp` exposes a `match` or `ite` on a DT var `xs`
                    // (e.g. `take(k+1, xs)`), emit constructor-specialized step axioms directly
                    // (avoiding infinite `tl`/`ite` E-matching loops on bare `xs`!).
                    TermVariable* inner_dt = find_inner_dt_var(simp, rem_vars);
                    if (inner_dt &&
                        added + inner_dt->sort()->real_sort()->symbol()->dt_constructors().size() <= kMaxQuantCtorHints) {
                        emit_dt_specializations(th, simp, guard, step_vars, inner_dt, &uctx,
                                                src_idx, src_lid, added, kMaxQuantCtorHints, out_axioms);
                    } else {
                        Term* imp = th.mk_implies(guard, simp);
                        out_axioms.push_back(TrackedHint{th.forall(step_vars, imp), src_idx, src_lid});
                        ++added;
                    }
                }
                // Also emit direct range-step `∀n, vs. (=> (>= n b+1) simp)` (and inner DT split)
                // so functional induction queries using `n` (not `k+1`) unfold cleanly too!
                if (int_match.emit_leq_range && added < kMaxQuantCtorHints) {
                    IntSimplCtx gtctx{nv, int_match.boundary + 1, /*is_lower=*/true};
                    Term* simp_gt = simplify_dt_and_int(th, cur, &gtctx);
                    if (simp_gt && simp_gt != cur && simp_gt != th.true_term()) {
                        Term* gt_guard = th.term(smtlib::GEQ, std::array<Term*, 2>{
                            nv, mk_int_const(th, int_match.boundary + 1)});
                        TermVariable* inner_dt = find_inner_dt_var(simp_gt, rem_vars);
                        if (inner_dt && added + inner_dt->sort()->real_sort()->symbol()->dt_constructors().size() <= kMaxQuantCtorHints) {
                            const size_t before = added;
                            emit_dt_specializations(th, simp_gt, gt_guard, qvars, inner_dt, &gtctx,
                                                    src_idx, src_lid, added, kMaxQuantCtorHints, out_axioms);
                            if (emitted_leq_range_ok && added > before && out_replaced_axioms) {
                                // Exhaustive replacement: `<= b` + all DT constructors for `>= b+1`!
                                out_replaced_axioms->insert(raw_ax);
                                out_replaced_axioms->insert(unwrap_annot(raw_ax));
                            }
                        } else {
                            out_axioms.push_back(TrackedHint{
                                th.forall(qvars, th.mk_implies(gt_guard, simp_gt)), src_idx, src_lid});
                            ++added;
                            if (emitted_leq_range_ok && out_replaced_axioms) {
                                out_replaced_axioms->insert(raw_ax);
                                out_replaced_axioms->insert(unwrap_annot(raw_ax));
                            }
                        }
                    }
                }
            }

            // (d) Downward step `n := (- k 1)` guarded by `(<= k b)` when downward recursion detected!
            if (int_match.try_downward && added < kMaxQuantCtorHints) {
                TermVariable* kv = th.create_fresh_term_variable("qid", th.int_sort());
                Term* k_minus_1 = th.term(smtlib::MINUS, std::array<Term*, 2>{kv, th.numeral(1, th.int_sort())});
                std::unordered_map<TermVariable*, Term*> subst{{nv, k_minus_1}};
                Term* inst = substitute_term(th, cur, subst);
                IntSimplCtx dctx{kv, int_match.boundary, /*is_lower=*/false};
                Term* simp = simplify_dt_and_int(th, inst, &dctx);
                if (simp && simp != th.true_term()) {
                    Term* guard = th.term(smtlib::LEQ, std::array<Term*, 2>{kv, mk_int_const(th, int_match.boundary)});
                    std::vector<TermVariable*> step_vars;
                    step_vars.reserve(1 + rem_vars.size());
                    step_vars.push_back(kv);
                    step_vars.insert(step_vars.end(), rem_vars.begin(), rem_vars.end());
                    Term* imp = th.mk_implies(guard, simp);
                    out_axioms.push_back(TrackedHint{th.forall(step_vars, imp), src_idx, src_lid});
                    ++added;
                }
            }
        }
    }
}

LBool InductOracle::check_unsat(std::span<Term* const> axioms,
                                std::span<Term* const> extra_asserts,
                                int64_t timeout_ms,
                                bool emit_unfold_hints) {
    if (budget_exhausted()) return LBool::UNKNOWN;

    int64_t eff_timeout = std::max<int64_t>(20, timeout_ms);
    if (parent_timeout_ && parent_timeout_->has_timeout()) {
        int64_t rem = parent_timeout_->remaining_ms();
        if (rem <= 5) return LBool::UNKNOWN;
        eff_timeout = std::min<int64_t>(eff_timeout, rem);
    }

    ++stats_.subgoal_calls;

    try {
        std::vector<TrackedHint> unfold_hints;
        std::unordered_set<const Term*> replaced_rec_axioms;
        if (emit_unfold_hints) {
            if (!rec_defs_.empty()) {
                collect_rec_ctor_axioms(parent_.theory(), unfold_hints, &replaced_rec_axioms);
                collect_rec_unfold_hints(parent_.theory(), extra_asserts, unfold_hints);
            }
            if (axioms.size() <= 64) {
                collect_quant_ctor_axioms(parent_.theory(), axioms, {}, {}, unfold_hints, &replaced_rec_axioms);
            }
        }

        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        opts.set(smtlib::PRODUCE_MODELS, false);
        opts.set(smtlib::PRODUCE_PROOFS, false);
        opts.set(smtlib::PRODUCE_UNSAT_CORES, false);
        opts.set(smtlib::PRODUCE_INTERPOLANTS, false);
        opts.set(smtlib::MODEL_CHECK_MODE, false);
        opts.set(smtlib::STRICT_LOGIC_CHECK, false);
        opts.set(smtlib::SYGUS_INFERENCE, std::string("off"));
        opts.set(smtlib::INDUCT_MODE, std::string("off"));
        opts.set(smtlib::FMB_MODE, std::string("off"));
        opts.set(smtlib::FO_SUP_MODE, std::string("off"));
        opts.set(smtlib::TIMEOUT, eff_timeout);

        HelixSolver worker(opts);
        parent_.clone_declarations_to(worker);

        TermCloner cloner(worker.theory());

        std::vector<Term*> all_cloned;
        all_cloned.reserve(axioms.size() + unfold_hints.size() + extra_asserts.size());

        for (Term* ax : axioms) {
            if (!ax) continue;
            if (!replaced_rec_axioms.empty() &&
                (replaced_rec_axioms.count(ax) || replaced_rec_axioms.count(unwrap_annot(ax)))) {
                continue; // Replaced by logically equivalent constructor equations in `unfold_hints`
            }
            if (is_parent_expired()) return LBool::UNKNOWN;
            Term* cax = flatten_curried_forall(worker.theory(), cloner.clone_term(ax));
            if (cax) {
                all_cloned.push_back(cax);
                if (worker.assert_term(cax) == LBool::UNSAT) {
                    ++stats_.subgoals_unsat;
                    return LBool::UNSAT;
                }
            }
        }
        for (const TrackedHint& hint : unfold_hints) {
            if (!hint.term) continue;
            if (is_parent_expired()) return LBool::UNKNOWN;
            Term* ch = flatten_curried_forall(worker.theory(), cloner.clone_term(hint.term));
            if (ch) {
                all_cloned.push_back(ch);
                if (worker.assert_term(ch) == LBool::UNSAT) {
                    ++stats_.subgoals_unsat;
                    return LBool::UNSAT;
                }
            }
        }
        for (Term* ea : extra_asserts) {
            if (!ea) continue;
            if (is_parent_expired()) return LBool::UNKNOWN;
            Term* cea = flatten_curried_forall(worker.theory(), cloner.clone_term(ea));
            if (cea) {
                all_cloned.push_back(cea);
                if (worker.assert_term(cea) == LBool::UNSAT) {
                    ++stats_.subgoals_unsat;
                    return LBool::UNSAT;
                }
            }
        }

        if (is_parent_expired()) return LBool::UNKNOWN;
        LBool res = worker.check_sat();
        if (res == LBool::UNSAT) {
            ++stats_.subgoals_unsat;
            return LBool::UNSAT;
        }
        // Induct + FO Superposition synergy: on pure UF/UFDT subgoals where CDCL(T)+E-matching
        // returns UNKNOWN, run a short standalone FoSolver pass (demodulation + superposition)!
        if (res == LBool::UNKNOWN && axioms.size() <= 48 && !all_cloned.empty() &&
            !is_parent_expired() && parent_remaining_ms() > 150) {
            int64_t fo_ms = std::min<int64_t>(std::max<int64_t>(40, eff_timeout / 2), 120);
            if (parent_timeout_ && parent_timeout_->has_timeout()) {
                fo_ms = std::min<int64_t>(fo_ms, std::max<int64_t>(20, parent_timeout_->remaining_ms() / 2));
            }
            TimeoutHandler fo_to;
            fo_to.set_timeout_ms(fo_ms);
            fo::FoConfig fcfg;
            fcfg.max_given_clauses = 4000;
            fcfg.max_generated_clauses = 30000;
            // Forward-compatible recursion guard against FoSolver in-processing induction.
            auto disable_inproc_induct = [](auto& c) {
                if constexpr (requires { c.enable_inproc_induct = false; }) {
                    c.enable_inproc_induct = false;
                } else {
                    (void)c;
                }
            };
            disable_inproc_induct(fcfg);
            fo::FoSolver fo_solver(fcfg);
            if (fo_solver.solve(worker.theory(), all_cloned, /*enable_sine=*/false, &fo_to) == LBool::UNSAT) {
                ++stats_.subgoals_unsat;
                return LBool::UNSAT;
            }
        }
        return res;
    } catch (const std::exception&) {
        return LBool::UNKNOWN;
    }
}

bool InductOracle::extract_subgoal_core(const SubgoalRecord& rec,
                                        std::unordered_set<uint32_t>& out_input_indices,
                                        std::unordered_set<uint32_t>& out_lemma_ids,
                                        int64_t timeout_ms) const {
    auto add_conservative_fallback = [&]() {
        for (uint32_t idx : rec.axiom_indices) {
            if (idx != SubgoalRecord::kSyntheticIdx) out_input_indices.insert(idx);
        }
        for (int32_t lid : rec.axiom_lemma_ids) {
            if (lid >= 0) out_lemma_ids.insert(static_cast<uint32_t>(lid));
        }
        for (uint32_t idx : rec.extra_indices) {
            if (idx != SubgoalRecord::kSyntheticIdx) out_input_indices.insert(idx);
        }
        for (int32_t lid : rec.extra_lemma_ids) {
            if (lid >= 0) out_lemma_ids.insert(static_cast<uint32_t>(lid));
        }
        if (rec.emit_unfold_hints) {
            for (uint32_t ridx : rec_def_assert_indices_) {
                if (ridx != SubgoalRecord::kSyntheticIdx) out_input_indices.insert(ridx);
            }
        }
    };

    if (is_parent_expired() || parent_remaining_ms() <= 45) {
        add_conservative_fallback();
        return false;
    }

    int64_t eff_timeout = std::max<int64_t>(25, timeout_ms);
    if (parent_timeout_ && parent_timeout_->has_timeout()) {
        eff_timeout = std::min<int64_t>(eff_timeout, std::max<int64_t>(25, parent_timeout_->remaining_ms() / 2));
    }

    try {
        std::vector<TrackedHint> unfold_hints;
        std::unordered_set<const Term*> replaced_rec_axioms;
        if (rec.emit_unfold_hints) {
            if (!rec_defs_.empty()) {
                collect_rec_ctor_axioms(parent_.theory(), unfold_hints, &replaced_rec_axioms);
                collect_rec_unfold_hints(parent_.theory(), rec.extra_asserts, unfold_hints);
            }
            if (rec.axioms.size() <= 64) {
                collect_quant_ctor_axioms(parent_.theory(), rec.axioms,
                                          rec.axiom_indices, rec.axiom_lemma_ids, unfold_hints,
                                          &replaced_rec_axioms);
            }
        }

        DefaultLogger silent;
        silent.set_loglevel(LogProxy::LOGLEVEL_OFF);
        OptionMap opts(silent, false);
        opts.set(smtlib::PRODUCE_MODELS, false);
        opts.set(smtlib::PRODUCE_PROOFS, false);
        opts.set(smtlib::PRODUCE_UNSAT_CORES, true);
        opts.set(smtlib::PRODUCE_INTERPOLANTS, false);
        opts.set(smtlib::MODEL_CHECK_MODE, false);
        opts.set(smtlib::STRICT_LOGIC_CHECK, false);
        opts.set(smtlib::SYGUS_INFERENCE, std::string("off"));
        opts.set(smtlib::INDUCT_MODE, std::string("off"));
        opts.set(smtlib::FMB_MODE, std::string("off"));
        opts.set(smtlib::FO_SUP_MODE, std::string("off"));
        opts.set(smtlib::TIMEOUT, eff_timeout);

        HelixSolver worker(opts);
        parent_.clone_declarations_to(worker);
        TermCloner cloner(worker.theory());

        std::unordered_map<std::string, std::pair<uint32_t, int32_t>> lbl_to_prov;
        uint64_t lbl_ctr = 0;

        auto assert_with_prov = [&](Term* t, uint32_t in_idx, int32_t lem_id) -> bool {
            if (!t) return false;
            Term* ct = flatten_curried_forall(worker.theory(), cloner.clone_term(t));
            if (!ct) return false;
            if (in_idx != SubgoalRecord::kSyntheticIdx || lem_id >= 0) {
                std::string lbl = "@ic_" + std::to_string(lbl_ctr++);
                lbl_to_prov.emplace(lbl, std::make_pair(in_idx, lem_id));
                Annotation annot;
                annot.key = smtlib::NAMED;
                annot.value = worker.theory().intern_string(lbl);
                std::array<Annotation, 1> arr{annot};
                ct = worker.theory().annotated_term(arr, ct);
            }
            return worker.assert_term(ct) == LBool::UNSAT;
        };

        bool early_unsat = false;
        for (size_t i = 0; i < rec.axioms.size() && !early_unsat; ++i) {
            if (!replaced_rec_axioms.empty() && rec.axioms[i] &&
                (replaced_rec_axioms.count(rec.axioms[i]) ||
                 replaced_rec_axioms.count(unwrap_annot(rec.axioms[i])))) {
                continue;
            }
            uint32_t in_idx = (i < rec.axiom_indices.size()) ? rec.axiom_indices[i] : SubgoalRecord::kSyntheticIdx;
            int32_t lid = (i < rec.axiom_lemma_ids.size()) ? rec.axiom_lemma_ids[i] : -1;
            early_unsat = assert_with_prov(rec.axioms[i], in_idx, lid);
        }
        for (const TrackedHint& hint : unfold_hints) {
            if (early_unsat) break;
            early_unsat = assert_with_prov(hint.term, hint.source_idx, hint.source_lemma_id);
        }
        for (size_t i = 0; i < rec.extra_asserts.size() && !early_unsat; ++i) {
            uint32_t in_idx = (i < rec.extra_indices.size()) ? rec.extra_indices[i] : SubgoalRecord::kSyntheticIdx;
            int32_t lid = (i < rec.extra_lemma_ids.size()) ? rec.extra_lemma_ids[i] : -1;
            early_unsat = assert_with_prov(rec.extra_asserts[i], in_idx, lid);
        }

        if (worker.check_sat() == LBool::UNSAT) {
            std::vector<Term*> core = worker.get_unsat_core();
            for (Term* ct : core) {
                if (!ct || !ct->is_application()) continue;
                std::string name(ct->as_app()->function()->name());
                if (auto it = lbl_to_prov.find(name); it != lbl_to_prov.end()) {
                    if (it->second.first != SubgoalRecord::kSyntheticIdx) {
                        out_input_indices.insert(it->second.first);
                    }
                    if (it->second.second >= 0) {
                        out_lemma_ids.insert(static_cast<uint32_t>(it->second.second));
                    }
                }
            }
            return true;
        }
    } catch (const std::exception&) {
        // Fall through to conservative union
    }

    add_conservative_fallback();
    return false;
}

} // namespace helix::induct
