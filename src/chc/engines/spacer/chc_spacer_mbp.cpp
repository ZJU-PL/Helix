#include "chc/engines/spacer/chc_spacer_internal.hpp"

#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <sstream>
#include <unordered_set>

namespace helix::chc::spacer_detail {

namespace {

bool term_to_rational(const Term* t, Rational& out) {
    if (!t) return false;
    if (t->is_constant()) {
        const auto* c = t->as_const();
        if (c->is_numeral() || c->is_decimal() || c->const_kind() == ConstantKind::RationalVal) {
            out = c->rational();
            return true;
        }
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1) {
        Rational sub;
        if (term_to_rational(t->as_app()->param(0), sub)) {
            out = -sub;
            return true;
        }
    }
    return false;
}

// Compute floor(r) as Rational for exact integer inequality tightening.
Rational floor_rational(const Rational& r) {
    if (r.is_integral()) return r;
    const BigInt& num = r.numerator();
    const BigInt& den = r.denominator();
    // BigInt::smt_div is Euclidean floor division for positive denominator.
    BigInt q = BigInt::smt_div(num, den);
    return Rational::value_of(q);
}


std::string canonical_affine_key(const SMTAffineTerm& aff, bool is_int) {
    // Build a deterministic string key over sorted (Term*, Rational) pairs.
    std::vector<std::pair<const Term*, Rational>> terms;
    terms.reserve(aff.num_summands());
    for (const auto& se : aff.summands()) {
        terms.emplace_back(se.key, se.value);
    }
    std::sort(terms.begin(), terms.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    std::ostringstream oss;
    oss << (is_int ? "I:" : "R:");
    for (const auto& [k, v] : terms) {
        oss << reinterpret_cast<uintptr_t>(k) << "*" << v.to_string() << ";";
    }
    return oss.str();
}

// Normalize `aff <= rhs` (with aff having zero constant) by dividing by gcd(|coeffs|).

} // namespace

bool finish_halfspace(SMTAffineTerm aff, bool is_int, bool strict, NormCubeLit& out) {
    if (aff.is_constant()) return false;
    Rational rhs = -aff.constant();
    aff.set_constant(Rational::zero());
    // Ensure all summands are variables (pure linear over relation params).
    for (const auto& se : aff.summands()) {
        if (!se.key->is_variable()) return false;
    }
    if (is_int) {
        // Clear denominators first.
        Rational scale = aff.normalize_to_int();
        rhs = rhs.mul(scale);
        if (strict) {
            // aff < rhs over Z <=> aff <= ceil(rhs) - 1
            if (rhs.is_integral()) rhs = rhs.sub(Rational::one());
            else rhs = floor_rational(rhs);
        } else {
            rhs = floor_rational(rhs);
        }
        Rational g = aff.gcd_coeffs();
        if (!g.is_zero() && !g.is_one()) {
            Rational inv_g = Rational::one().div(g);
            aff.mul(inv_g);
            rhs = floor_rational(rhs.mul(inv_g));
        }
    } else {
        if (strict) return false; // Keep strict real bounds opaque for widening
        Rational g = aff.gcd_coeffs();
        if (!g.is_zero() && !g.is_one()) {
            Rational inv_g = Rational::one().div(g);
            aff.mul(inv_g);
            rhs = rhs.mul(inv_g);
        }
    }
    out.is_linear = true;
    out.is_int = is_int;
    out.lhs = std::move(aff);
    out.rhs = rhs;
    out.lhs_key = canonical_affine_key(out.lhs, is_int);
    return true;
}

// Parse a cube literal into 1 (or 2 for `=`) normalized half-spaces; non-linear lits stay opaque.
void decompose_cube_literal(Term* raw, std::vector<NormCubeLit>& out) {
    bool neg = false;
    Term* t = strip_annotations(raw);
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        neg = !neg;
        t = strip_annotations(t->as_app()->param(0));
    }
    if (t && t->is_application()) {
        auto* app = t->as_app();
        std::string_view nm = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() == 2 && ps[0]->sort()->is_numeric_sort() && ps[1]->sort()->is_numeric_sort()) {
            bool is_int = ps[0]->sort()->is_int_sort() && ps[1]->sort()->is_int_sort();
            SMTAffineTerm diff = SMTAffineTerm::from_term(ps[0]);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(ps[1]));

            if (nm == smtlib::EQUALS && !neg) {
                NormCubeLit lo, hi;
                SMTAffineTerm ndiff = diff;
                ndiff.negate();
                if (finish_halfspace(diff, is_int, false, lo) &&
                    finish_halfspace(ndiff, is_int, false, hi)) {
                    lo.orig_lit = raw;
                    hi.orig_lit = raw;
                    out.push_back(std::move(lo));
                    out.push_back(std::move(hi));
                    return;
                }
            } else if (nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) {
                bool strict = false;
                if (nm == smtlib::LEQ) {
                    if (neg) { diff.negate(); strict = true; }
                } else if (nm == smtlib::LT) {
                    if (!neg) { strict = true; }
                    else { diff.negate(); strict = false; }
                } else if (nm == smtlib::GEQ) {
                    if (!neg) { diff.negate(); strict = false; }
                    else { strict = true; }
                } else { // GT
                    if (!neg) { diff.negate(); strict = true; }
                    else { strict = false; }
                }
                NormCubeLit nl;
                if (finish_halfspace(std::move(diff), is_int, strict, nl)) {
                    nl.orig_lit = raw;
                    out.push_back(std::move(nl));
                    return;
                }
            }
        }
    }
    NormCubeLit opaque;
    opaque.is_linear = false;
    opaque.orig_lit = raw;
    opaque.lhs_key = "O:" + std::to_string(reinterpret_cast<uintptr_t>(raw));
    out.push_back(std::move(opaque));
}

Term* halfspace_to_term(Theory& th, const SMTAffineTerm& lhs, const Rational& rhs, bool is_int) {
    Sort* s = is_int ? th.int_sort() : th.real_sort();
    Sort* s2[2] = {s, s};
    Term* lhs_t = lhs.to_term(th, s);
    Term* rhs_t = th.constant(rhs, s);
    return simplify_chc_term(th, th.term(th.get_function(smtlib::LEQ, s2), lhs_t, rhs_t));
}

namespace {

// =========================================================================
// Model-Based Projection Wrapper (Linear + Multi-Body Nonlinear)
// =========================================================================

// Fast check whether any formula in `formulas` contains an `(ite ...)` application.
bool formulas_contain_ite(const std::vector<Term*>& formulas) {
    std::unordered_set<const Term*> vis;
    std::vector<const Term*> stk(formulas.begin(), formulas.end());
    while (!stk.empty()) {
        const Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            const auto* app = t->as_app();
            if (app->function()->name() == smtlib::ITE) return true;
            for (Term* p : app->parameters()) stk.push_back(p);
        } else if (t->is_annotated()) {
            stk.push_back(t->as_annot()->subterm());
        }
    }
    return false;
}

// Soundly resolve `(ite cond t e)` terms in `formulas` along the active SAT model `eval_fn`:
// replaces `(ite cond t e)` with `t` + asserts `cond` (when M(cond)=true) or `e` + asserts `!cond`.
// Produces pure linear arithmetic formulas for `mbp::generalize_model` on multi-phase CHCs!
void model_resolve_ites(Theory& th,
                        const mbp::EvalFn& eval_fn,
                        std::vector<Term*>& formulas) {
    if (!formulas_contain_ite(formulas)) return;
    std::vector<Term*> extra_guards;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_guards;
    bool any_ite = false;

    constexpr size_t MAX_EXTRA_GUARDS = 256;
    auto resolve_fn = [&](Term* t) -> Term* {
        if (!t || !t->is_application()) return t;
        auto* app = t->as_app();
        if (app->function()->name() != smtlib::ITE || app->num_params() != 3) return t;
        Term* cond = app->param(0);
        Term* thn = app->param(1);
        Term* els = app->param(2);
        Term* cv = eval_fn(cond);
        if (cv == th.true_term()) {
            if (cond != th.true_term() && !seen_guards.count(cond)) {
                if (extra_guards.size() >= MAX_EXTRA_GUARDS) return t;
                seen_guards.insert(cond);
                extra_guards.push_back(cond);
            }
            any_ite = true;
            return thn;
        }
        if (cv == th.false_term()) {
            if (cond != th.false_term()) {
                Term* nc = simplify_chc_term(th, th.mk_not(cond));
                if (nc && nc != th.true_term() && !seen_guards.count(nc)) {
                    if (extra_guards.size() >= MAX_EXTRA_GUARDS) return t;
                    seen_guards.insert(nc);
                    extra_guards.push_back(nc);
                }
            }
            any_ite = true;
            return els;
        }
        return t;
    };

    for (Term*& f : formulas) {
        if (!f) continue;
        f = transform_term(th, f, resolve_fn);
    }
    if (any_ite) {
        for (size_t i = 0; i < extra_guards.size(); ++i) {
            Term* g = extra_guards[i];
            Term* rg = transform_term(th, g, resolve_fn);
            if (rg && rg != th.true_term()) formulas.push_back(rg);
        }
    }
}

// Fast memoizing + local Bool/DT/equality wrapper over an active model EvalFn.
// Uses a non-cyclic shared state so ASan/LSan sees zero reference-cycle leaks.
struct CachedEvalState {
    Theory& th;
    mbp::EvalFn base_eval;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> cache;

    CachedEvalState(Theory& t, mbp::EvalFn be) : th(t), base_eval(std::move(be)) {
        cache.reserve(64);
    }

    Term* eval(Term* raw) {
        if (!raw) return nullptr;
        Term* t = strip_annotations(raw);
        if (!t) return nullptr;
        if (t == th.true_term() || t == th.false_term() || t->is_constant()) return t;
        if (auto it = cache.find(t); it != cache.end()) return it->second;

        Term* res = nullptr;
        if (t->is_application()) {
            auto* app = t->as_app();
            FunctionSymbol* fn = app->function();
            std::string_view nm = fn->name();
            auto ps = app->parameters();
            if (nm == smtlib::NOT && ps.size() == 1) {
                Term* v = eval(ps[0]);
                if (v == th.true_term()) res = th.false_term();
                else if (v == th.false_term()) res = th.true_term();
            } else if (nm == smtlib::AND && !ps.empty()) {
                bool all_t = true;
                for (Term* p : ps) {
                    Term* v = eval(p);
                    if (v == th.false_term()) { res = th.false_term(); all_t = false; break; }
                    if (v != th.true_term()) all_t = false;
                }
                if (!res && all_t) res = th.true_term();
            } else if (nm == smtlib::OR && !ps.empty()) {
                bool all_f = true;
                for (Term* p : ps) {
                    Term* v = eval(p);
                    if (v == th.true_term()) { res = th.true_term(); all_f = false; break; }
                    if (v != th.false_term()) all_f = false;
                }
                if (!res && all_f) res = th.false_term();
            } else if (nm == smtlib::ITE && ps.size() == 3) {
                Term* cv = eval(ps[0]);
                if (cv == th.true_term()) res = eval(ps[1]);
                else if (cv == th.false_term()) res = eval(ps[2]);
            } else if (fn->is_tester() && ps.size() == 1 && !fn->indices().empty()) {
                Term* av = eval(ps[0]);
                if (av && av->is_application() && av->as_app()->function()->is_constructor()) {
                    res = (av->as_app()->function()->name() == fn->indices()[0])
                              ? th.true_term()
                              : th.false_term();
                }
            } else if (fn->is_selector() && ps.size() == 1) {
                Term* av = eval(ps[0]);
                if (av && av->is_application() && av->as_app()->function()->is_constructor()) {
                    Sort* ds = av->sort()->real_sort();
                    const auto& ctors = ds->symbol()->dt_constructors();
                    for (const auto& ci : ctors) {
                        if (ci.name != av->as_app()->function()->name()) continue;
                        for (size_t si = 0; si < ci.selectors.size() && si < av->as_app()->num_params(); ++si) {
                            if (ci.selectors[si] == nm) {
                                res = av->as_app()->param(si);
                                break;
                            }
                        }
                        break;
                    }
                }
            } else if (nm == smtlib::EQUALS && ps.size() == 2) {
                Term* a = eval(ps[0]);
                Term* b = eval(ps[1]);
                if (a && b) {
                    if (a == b) {
                        res = th.true_term();
                    } else if (a->sort()->is_bool_sort() &&
                               (a == th.true_term() || a == th.false_term()) &&
                               (b == th.true_term() || b == th.false_term())) {
                        res = th.false_term();
                    } else if (a->sort()->is_numeric_sort()) {
                        Rational ra, rb;
                        if (term_to_rational(a, ra) && term_to_rational(b, rb)) {
                            res = (ra == rb) ? th.true_term() : th.false_term();
                        }
                    } else if (a->sort()->real_sort()->is_datatype_sort() &&
                               a->is_application() && a->as_app()->function()->is_constructor() &&
                               b->is_application() && b->as_app()->function()->is_constructor()) {
                        if (a->as_app()->function()->name() != b->as_app()->function()->name()) {
                            res = th.false_term();
                        }
                    }
                }
            }
        }
        if (!res) res = base_eval(t);
        cache[t] = res;
        return res;
    }
};

} // namespace

mbp::EvalFn make_cached_eval(Theory& th, const mbp::EvalFn& base_eval) {
    auto state = std::make_shared<CachedEvalState>(th, base_eval);
    return [state](Term* t) -> Term* { return state->eval(t); };
}

// Canonicalize nested affine sums inside a cube literal (e.g., `(+ 1 (+ 1 (+ 1 x)))` -> `(+ 3 x)`

namespace {

Term* fold_cube_literal_arith(Theory& th, Term* raw) {
    if (!raw) return raw;
    // Fast path: rewrite `(mod aff m)` / `((_ divisible m) aff)` arguments by reducing coeffs & const mod m.
    Term* t = strip_annotations(raw);
    if (!t) return raw;
    bool neg = false;
    while (t && t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
           t->as_app()->num_params() == 1) {
        neg = !neg;
        t = strip_annotations(t->as_app()->param(0));
    }
    if (!t || !t->is_application()) return raw;
    auto* app = t->as_app();
    std::string_view nm = app->function()->name();
    auto ps = app->parameters();

    auto rebuild_mod_expr = [&](Term* expr, const BigInt& mod_k) -> Term* {
        if (!expr || !expr->sort()->is_int_sort() || mod_k < BigInt(2) || mod_k > BigInt(64)) {
            return nullptr;
        }
        SMTAffineTerm aff = SMTAffineTerm::from_term(expr);
        if (!aff.constant().is_integral()) return nullptr;
        SMTAffineTerm red;
        for (const auto& se : aff.summands()) {
            if (!se.key || !se.key->is_variable() || !se.value.is_integral()) return nullptr;
            BigInt c = BigInt::smt_mod(se.value.numerator(), mod_k);
            if (!c.is_zero()) red.add(Rational::value_of(c), se.key);
        }
        BigInt c0 = BigInt::smt_mod(aff.constant().numerator(), mod_k);
        if (!c0.is_zero()) red.set_constant(Rational::value_of(c0));
        return red.to_term(th, th.int_sort());
    };

    if (nm == smtlib::DIVISIBLE && ps.size() == 1 && app->function()->indices().size() == 1) {
        std::string_view idx_sv = app->function()->indices()[0];
        bool all_dig = !idx_sv.empty() && idx_sv.size() <= 4;
        for (char ch : idx_sv) {
            if (ch < '0' || ch > '9') { all_dig = false; break; }
        }
        if (all_dig) {
            BigInt mk(idx_sv);
            if (Term* re = rebuild_mod_expr(ps[0], mk); re && re != ps[0]) {
                Term* nt = th.term(app->function(), re);
                return simplify_chc_term(th, neg ? th.mk_not(nt) : nt);
            }
        }
        return raw;
    }

    if ((nm == smtlib::EQUALS || nm == smtlib::DISTINCT) && ps.size() == 2 &&
        ps[0]->sort()->is_int_sort() && ps[1]->sort()->is_int_sort()) {
        for (int side = 0; side < 2; ++side) {
            Term* ms = ps[side];
            Term* os = ps[1 - side];
            Rational rem_r, mod_r;
            if (ms->is_application() && ms->as_app()->function()->name() == smtlib::MOD &&
                ms->as_app()->num_params() == 2 &&
                term_to_rational(os, rem_r) && rem_r.is_integral() &&
                term_to_rational(ms->as_app()->param(1), mod_r) && mod_r.is_integral() &&
                mod_r.numerator() >= BigInt(2) && mod_r.numerator() <= BigInt(64)) {
                bool is_eq = (nm == smtlib::EQUALS) ? !neg : neg;
                // `(mod _ mk)` always lies in `[0, mk - 1]`, so any out-of-range constant `rem_r`
                // makes `(= (mod _ mk) rem_r)` identically false and `(not =)`/`distinct` identically true!
                if (rem_r.signum() < 0 || rem_r >= mod_r) {
                    return is_eq ? th.false_term() : th.true_term();
                }
                BigInt mk = mod_r.numerator();
                SMTAffineTerm aff = SMTAffineTerm::from_term(ms->as_app()->param(0));
                if (aff.constant().is_integral()) {
                    SMTAffineTerm red;
                    bool ok = true;
                    for (const auto& se : aff.summands()) {
                        if (!se.key || !se.key->is_variable() || !se.value.is_integral()) { ok = false; break; }
                        BigInt c = BigInt::smt_mod(se.value.numerator(), mk);
                        if (!c.is_zero()) red.add(Rational::value_of(c), se.key);
                    }
                    if (ok && !red.summands().empty()) {
                        BigInt eff_rem = BigInt::smt_mod(rem_r.numerator() - aff.constant().numerator(), mk);
                        Term* red_t = red.to_term(th, th.int_sort());
                        Sort* i2[2] = {th.int_sort(), th.int_sort()};
                        Term* mod_t = th.term(th.get_function(smtlib::MOD, i2), red_t,
                                              th.constant(Rational::value_of(mk), th.int_sort()));
                        Term* eq_t = th.mk_eq(mod_t, th.constant(Rational::value_of(eff_rem), th.int_sort()));
                        return simplify_chc_term(th, is_eq ? eq_t : th.mk_not(eq_t));
                    }
                }
            }
        }
    }

    // Only fold deeply nested affine chains (e.g. `(+ 1 (+ 1 ... (+ 1 x)))` with dag >= 36)
    // so normal clause-shaped atoms preserve exact SAT-literal sharing in RelSolver!
    if (dag_size(raw) >= 36) {
        std::vector<NormAtom> nas;
        Term* one[1] = {raw};
        if (decompose_cube_atoms(one, nas) && nas.size() == 1 && nas[0].is_linear()) {
            if (Term* nt = norm_atom_to_term(th, nas[0]); nt && dag_size(nt) * 2 < dag_size(raw)) {
                return nt;
            }
        }
    }
    return raw;
}

// Compute selector nesting depth of a term (0 for plain variables).
uint32_t dt_selector_depth(const Term* t) {
    uint32_t d = 0;
    while (t && t->is_application() && t->as_app()->function()->is_selector() &&
           t->as_app()->num_params() == 1) {
        ++d;
        t = strip_annotations(t->as_app()->param(0));
    }
    return d;
}


} // namespace

// Match `(= lhs (C a_1 ... a_k))` or `(= (C a_1 ... a_k) lhs)` where `C` is a DT constructor
// with `k >= 1` arguments and `lhs` is a non-constructor DT term of shallow selector depth.
bool match_dt_ctor_eq(Term* lit, Term*& out_lhs, ApplicationTerm*& out_ctor_app) {
    if (!lit) return false;
    Term* t = strip_annotations(lit);
    if (!t || !t->is_application() || t->as_app()->function()->name() != smtlib::EQUALS ||
        t->as_app()->num_params() != 2) {
        return false;
    }
    Term* a = strip_annotations(t->as_app()->param(0));
    Term* b = strip_annotations(t->as_app()->param(1));
    if (!a || !b || !a->sort()->real_sort()->is_datatype_sort()) return false;
    auto is_pos_ctor = [](Term* x) -> bool {
        return x && x->is_application() && x->as_app()->function()->is_constructor() &&
               x->as_app()->num_params() >= 1;
    };
    auto is_any_ctor = [](Term* x) -> bool {
        return x && x->is_application() && x->as_app()->function()->is_constructor();
    };
    if (!is_any_ctor(a) && is_pos_ctor(b) && dt_selector_depth(a) <= 2) {
        out_lhs = a;
        out_ctor_app = b->as_app();
        return true;
    }
    if (!is_any_ctor(b) && is_pos_ctor(a) && dt_selector_depth(b) <= 2) {
        out_lhs = b;
        out_ctor_app = a->as_app();
        return true;
    }
    return false;
}

// Fast ground evaluation of a term under `params -> vals` (used for fast ReachFact filtering).
// Returns nullptr if indeterminate (e.g. selector on mismatched constructor or exotic theory op).
Term* eval_term_at_ground(Theory& th,
                          Term* raw,
                          const std::unordered_map<TermVariable*, Term*>& sub,
                          std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq>& memo) {
    if (!raw) return nullptr;
    Term* t = strip_annotations(raw);
    if (!t) return nullptr;
    if (t == th.true_term() || t == th.false_term() || t->is_constant()) return t;
    if (auto it = memo.find(t); it != memo.end()) return it->second;

    Term* res = nullptr;
    if (t->is_variable()) {
        if (auto it = sub.find(t->as_var()); it != sub.end()) res = it->second;
    } else if (t->is_application()) {
        auto* app = t->as_app();
        FunctionSymbol* fn = app->function();
        std::string_view nm = fn->name();
        auto ps = app->parameters();
        if (nm == smtlib::NOT && ps.size() == 1) {
            Term* v = eval_term_at_ground(th, ps[0], sub, memo);
            if (v == th.true_term()) res = th.false_term();
            else if (v == th.false_term()) res = th.true_term();
        } else if (nm == smtlib::AND && !ps.empty()) {
            bool all_t = true;
            for (Term* p : ps) {
                Term* v = eval_term_at_ground(th, p, sub, memo);
                if (v == th.false_term()) { res = th.false_term(); all_t = false; break; }
                if (v != th.true_term()) all_t = false;
            }
            if (!res && all_t) res = th.true_term();
        } else if (nm == smtlib::OR && !ps.empty()) {
            bool all_f = true;
            for (Term* p : ps) {
                Term* v = eval_term_at_ground(th, p, sub, memo);
                if (v == th.true_term()) { res = th.true_term(); all_f = false; break; }
                if (v != th.false_term()) all_f = false;
            }
            if (!res && all_f) res = th.false_term();
        } else if (nm == smtlib::ITE && ps.size() == 3) {
            Term* cv = eval_term_at_ground(th, ps[0], sub, memo);
            if (cv == th.true_term()) res = eval_term_at_ground(th, ps[1], sub, memo);
            else if (cv == th.false_term()) res = eval_term_at_ground(th, ps[2], sub, memo);
        } else if (fn->is_tester() && ps.size() == 1 && !fn->indices().empty()) {
            Term* av = eval_term_at_ground(th, ps[0], sub, memo);
            if (av && av->is_application() && av->as_app()->function()->is_constructor()) {
                res = (av->as_app()->function()->name() == fn->indices()[0])
                          ? th.true_term()
                          : th.false_term();
            }
        } else if (fn->is_selector() && ps.size() == 1) {
            Term* av = eval_term_at_ground(th, ps[0], sub, memo);
            if (av && av->is_application() && av->as_app()->function()->is_constructor()) {
                Sort* ds = av->sort()->real_sort();
                for (const auto& ci : ds->symbol()->dt_constructors()) {
                    if (ci.name != av->as_app()->function()->name()) continue;
                    for (size_t si = 0; si < ci.selectors.size() && si < av->as_app()->num_params(); ++si) {
                        if (ci.selectors[si] == nm) {
                            res = av->as_app()->param(si);
                            break;
                        }
                    }
                    break;
                }
            }
        } else if (fn->is_constructor()) {
            bool ch = false;
            std::vector<Term*> nps;
            nps.reserve(ps.size());
            bool ok = true;
            for (Term* p : ps) {
                Term* np = eval_term_at_ground(th, p, sub, memo);
                if (!np) { ok = false; break; }
                if (np != p) ch = true;
                nps.push_back(np);
            }
            if (ok) res = ch ? th.term(fn, nps) : t;
        } else if ((nm == smtlib::PLUS || nm == smtlib::MINUS || nm == smtlib::MUL) && !ps.empty() &&
                   t->sort()->is_numeric_sort()) {
            std::vector<Rational> vals;
            vals.reserve(ps.size());
            bool ok = true;
            for (Term* p : ps) {
                Term* v = eval_term_at_ground(th, p, sub, memo);
                Rational r;
                if (!v || !term_to_rational(v, r)) { ok = false; break; }
                vals.push_back(std::move(r));
            }
            if (ok) {
                Rational acc = vals[0];
                if (nm == smtlib::PLUS) {
                    for (size_t i = 1; i < vals.size(); ++i) acc = acc.add(vals[i]);
                } else if (nm == smtlib::MINUS) {
                    if (vals.size() == 1) acc = acc.negate();
                    else for (size_t i = 1; i < vals.size(); ++i) acc = acc.sub(vals[i]);
                } else {
                    for (size_t i = 1; i < vals.size(); ++i) acc = acc.mul(vals[i]);
                }
                res = th.constant(acc, t->sort()->real_sort());
            }
        } else if ((nm == smtlib::LEQ || nm == smtlib::LT || nm == smtlib::GEQ || nm == smtlib::GT) &&
                   ps.size() == 2 && ps[0]->sort()->is_numeric_sort()) {
            Term* a = eval_term_at_ground(th, ps[0], sub, memo);
            Term* b = eval_term_at_ground(th, ps[1], sub, memo);
            Rational ra, rb;
            if (a && b && term_to_rational(a, ra) && term_to_rational(b, rb)) {
                bool ok = false;
                if (nm == smtlib::LEQ) ok = (ra <= rb);
                else if (nm == smtlib::LT) ok = (ra < rb);
                else if (nm == smtlib::GEQ) ok = (ra >= rb);
                else ok = (ra > rb);
                res = ok ? th.true_term() : th.false_term();
            }
        } else if (nm == smtlib::EQUALS && ps.size() == 2) {
            Term* a = eval_term_at_ground(th, ps[0], sub, memo);
            Term* b = eval_term_at_ground(th, ps[1], sub, memo);
            if (a && b) {
                if (a == b) {
                    res = th.true_term();
                } else if (a->sort()->is_numeric_sort()) {
                    Rational ra, rb;
                    if (term_to_rational(a, ra) && term_to_rational(b, rb)) {
                        res = (ra == rb) ? th.true_term() : th.false_term();
                    }
                } else if (a->sort()->is_bool_sort() &&
                           (a == th.true_term() || a == th.false_term()) &&
                           (b == th.true_term() || b == th.false_term())) {
                    res = th.false_term();
                } else if (a->sort()->real_sort()->is_datatype_sort() &&
                           a->is_application() && a->as_app()->function()->is_constructor() &&
                           b->is_application() && b->as_app()->function()->is_constructor()) {
                    if (a->as_app()->function()->name() != b->as_app()->function()->name()) {
                        res = th.false_term();
                    } else {
                        bool eq_all = true;
                        for (size_t k = 0; k < a->as_app()->num_params() && k < b->as_app()->num_params(); ++k) {
                            Term* ce = eval_term_at_ground(th, th.mk_eq(a->as_app()->param(k), b->as_app()->param(k)), sub, memo);
                            if (ce == th.false_term()) { res = th.false_term(); eq_all = false; break; }
                            if (ce != th.true_term()) { eq_all = false; break; }
                        }
                        if (!res && eq_all) res = th.true_term();
                    }
                }
            }
        }
    }
    memo[t] = res;
    return res;
}

bool find_dt_ctor_idx(SortSymbol* dsym, std::string_view ctor_name, size_t& out_ci) {
    const auto& ctors = dsym->dt_constructors();
    for (size_t ci = 0; ci < ctors.size(); ++ci) {
        if (ctors[ci].name == ctor_name) {
            out_ci = ci;
            return true;
        }
    }
    return false;
}

// Project a SAT model of `formulas` onto `keep_params` (eliminating `elim_vars`) using
// Helix's multi-theory MBP (DT <-> Array -> BV -> LRA/LIA + Bool) with clean EUF-safe
// fallback for uninterpreted / unprojected vars.
Term* project_cube_mbp(Theory& th,
                       const mbp::EvalFn& raw_eval_fn,
                       const std::vector<Term*>& formulas,
                       const std::vector<TermVariable*>& keep_params,
                       const std::vector<TermVariable*>& elim_vars,
                       bool use_mbp) {
    mbp::EvalFn eval_fn = make_cached_eval(th, raw_eval_fn);
    std::unordered_set<TermVariable*> keep_set(keep_params.begin(), keep_params.end());
    std::vector<Term*> elim_terms;
    elim_terms.reserve(elim_vars.size());
    for (TermVariable* v : elim_vars) {
        if (!keep_set.count(v)) elim_terms.push_back(v);
    }

    // Attempt multi-theory MBP when all eliminated variables have supported sorts
    // (Bool, Int, Real, Array, BitVec, Datatype).
    bool can_mbp = use_mbp && !elim_terms.empty();
    if (can_mbp) {
        for (Term* vt : elim_terms) {
            Sort* s = vt->sort()->real_sort();
            if (!s->is_int_sort() && !s->is_real_sort() && !s->is_bool_sort() &&
                !s->is_array_sort() && !s->is_bitvec_sort() && !s->is_datatype_sort()) {
                can_mbp = false;
                break;
            }
        }
    }
    if (can_mbp) {
        try {
            std::vector<Term*> resolved_forms = formulas;
            model_resolve_ites(th, eval_fn, resolved_forms);
            Term* proj = mbp::generalize_model(th, eval_fn, resolved_forms, elim_terms,
                                               mbp::GenMode::PROJ_LOCAL, 8);
            if (proj && proj != th.false_term()) {
                bool pure = !term_has_leaked_aux_symbol(proj);
                if (pure) {
                    for (TermVariable* fv : proj->free_vars()) {
                        if (!keep_set.count(fv)) { pure = false; break; }
                    }
                }
                if (pure) {
                    Term* simp = simplify_chc_term(th, proj);
                    if (simp && simp != th.false_term() &&
                        (simp != th.true_term() || keep_params.empty())) {
                        // Drop only provably closed tautologies (zero free vars and zero
                        // uninterpreted symbols, e.g. closed ground mod/div) and strictly
                        // subsumed duplicate-LHS inequalities while preserving literal order.
                        std::vector<Term*> plits;
                        flatten_conjunction(simp, plits);
                        if (!plits.empty()) {
                            std::vector<Term*> kept_lits;
                            kept_lits.reserve(plits.size());
                            bool has_closed_false = false;
                            bool folded_any = false;
                            for (Term* pl : plits) {
                                if (!pl) continue;
                                if (auto cv = eval_closed_bool(pl)) {
                                    if (*cv) continue;
                                    has_closed_false = true;
                                    break;
                                }
                                // Soundness guard: every projected literal must hold in M!
                                if (eval_fn(pl) == th.false_term()) {
                                    has_closed_false = true;
                                    break;
                                }
                                Term* folded = fold_cube_literal_arith(th, pl);
                                if (folded == th.false_term()) {
                                    has_closed_false = true;
                                    break;
                                }
                                if (folded == th.true_term()) {
                                    folded_any = true;
                                    continue;
                                }
                                if (folded && folded != pl && eval_fn(folded) != th.false_term()) {
                                    pl = folded;
                                    folded_any = true;
                                }
                                kept_lits.push_back(pl);
                            }
                            if (has_closed_false) {
                                simp = nullptr;
                            } else if (kept_lits.empty()) {
                                simp = keep_params.empty() ? th.true_term() : nullptr;
                            } else {
                                bool changed = folded_any || (kept_lits.size() < plits.size());
                                if (changed) plits = std::move(kept_lits);

                                std::vector<NormAtom> natoms;
                                if (plits.size() >= 2 && decompose_cube_atoms(plits, natoms) &&
                                    !natoms.empty() && natoms.size() < plits.size()) {
                                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> keep_lset;
                                    keep_lset.reserve(natoms.size() * 2 + 1);
                                    for (const NormAtom& na : natoms) {
                                        if (na.orig_lit) keep_lset.insert(na.orig_lit);
                                    }
                                    std::vector<Term*> kept_ordered;
                                    kept_ordered.reserve(natoms.size());
                                    for (Term* pl : plits) {
                                        if (keep_lset.erase(pl)) kept_ordered.push_back(pl);
                                    }
                                    if (!kept_ordered.empty() && kept_ordered.size() < plits.size()) {
                                        plits = std::move(kept_ordered);
                                        changed = true;
                                    }
                                }
                                if (changed) {
                                    simp = simplify_chc_term(th, mk_conj(th, plits));
                                }
                            }
                        }
                        if (simp && simp != th.false_term() &&
                            (simp != th.true_term() || keep_params.empty())) {
                            return simp;
                        }
                    }
                }
            }
        } catch (const std::exception&) {
            // Fall through to model-value cube
        }
    }

    // Sound concrete cube fallback: p_i = M(p_i) for clean constants, and ground-term
    // equalities/disequalities for uninterpreted/model-value sorts (never leaking model values).
    std::vector<Term*> eqs;
    eqs.reserve(keep_params.size());

    std::vector<Term*> ground_terms;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_gt;
    {
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
        std::vector<Term*> stk(formulas.begin(), formulas.end());
        while (!stk.empty()) {
            Term* t = stk.back();
            stk.pop_back();
            if (!t || !vis.insert(t).second) continue;
            if (t->is_application()) {
                auto* app = t->as_app();
                if (t->free_vars().empty() && !t->sort()->is_bool_sort() &&
                    !term_has_leaked_aux_symbol(t)) {
                    if (seen_gt.insert(t).second) ground_terms.push_back(t);
                }
                for (Term* p : app->parameters()) stk.push_back(p);
            }
        }
    }

    for (TermVariable* p : keep_params) {
        Term* mv = eval_fn(p);
        if (!mv) continue;
        if (p->sort()->is_bool_sort()) {
            eqs.push_back(mv == th.true_term() ? static_cast<Term*>(p) : th.mk_not(p));
        } else if (!term_has_leaked_aux_symbol(mv) && mv->free_vars().empty()) {
            eqs.push_back(th.mk_eq(p, mv));
        } else {
            for (Term* gt : ground_terms) {
                if (!gt->sort()->real_sort()->equals_sort(p->sort()->real_sort())) continue;
                Term* gmv = eval_fn(gt);
                if (!gmv) continue;
                if (gmv == mv) eqs.push_back(th.mk_eq(p, gt));
                else eqs.push_back(th.mk_not(th.mk_eq(p, gt)));
            }
        }
    }
    return simplify_chc_term(th, mk_conj(th, eqs));
}

// Fast, general ReachFact separator: refines `pred_cube` (true under `eval_fn`) to exclude
// every already-discovered ReachFact of `rel_id` using maximally general Bool / Int-Real
// half-space / Datatype constructor tester & nested selector separators (avoiding O(N^2)
// AST simplification and concrete disequality blowup on nonlinear DT/LIA clauses!).
Term* separate_from_reach_facts(Theory& th,
                                const ChcProblem& prob,
                                const ChcPropSolver& prop,
                                uint32_t rel_id,
                                Term* pred_cube,
                                const mbp::EvalFn& eval_fn) {
    const auto& rids = prop.reach_facts_for(rel_id);
    if (rids.empty() || !pred_cube || pred_cube == th.false_term()) return pred_cube;
    const auto& params = prob.rels[rel_id].canonical_params;
    if (params.empty()) return pred_cube;

    std::vector<Term*> model_vals(params.size(), nullptr);
    std::vector<bool> model_has_rat(params.size(), false);
    std::vector<Rational> model_rats(params.size(), Rational::zero());
    for (size_t i = 0; i < params.size(); ++i) {
        model_vals[i] = eval_fn(params[i]);
        if (model_vals[i] && params[i]->sort()->real_sort()->is_numeric_sort()) {
            model_has_rat[i] = term_to_rational(model_vals[i], model_rats[i]);
        }
    }

    const auto& all_rf = prop.all_reach_facts();
    auto eval_lit_on_rf = [&](Term* lit, const ReachFact& rf) -> Term* {
        std::unordered_map<TermVariable*, Term*> sub;
        sub.reserve(params.size() * 2 + 1);
        for (size_t i = 0; i < params.size(); ++i) sub[params[i]] = rf.concrete_args[i];
        std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
        Term* ev = eval_term_at_ground(th, lit, sub, memo);
        if (ev == th.true_term() || ev == th.false_term()) return ev;
        return simplify_chc_term(th, substitute_term(th, lit, sub));
    };

    // 1. Filter down to only ReachFacts that currently satisfy `pred_cube`.
    std::vector<uint32_t> surviving;
    surviving.reserve(std::min<size_t>(rids.size(), 64));
    for (uint32_t rid : rids) {
        const ReachFact& rf = all_rf[rid];
        if (rf.concrete_args.size() != params.size()) continue;
        if (eval_lit_on_rf(pred_cube, rf) != th.false_term()) {
            surviving.push_back(rid);
        }
    }
    if (surviving.empty()) return pred_cube;

    std::vector<Term*> extra_lits;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_extra;
    constexpr size_t MAX_SEP_LITS = 16;

    // Helper: find a nested DT selector separator (depth 1..3) between matching-constructor `mv` and `rv`.
    auto find_dt_nested_sep = [&](Term* base_term, Term* mv, Term* rv,
                                  std::vector<Term*>& out_seps) -> bool {
        Term* cur_t = base_term;
        Term* cur_m = mv;
        Term* cur_r = rv;
        std::vector<Term*> guards;
        for (int depth = 0; depth < 3; ++depth) {
            if (!cur_m || !cur_r || cur_m == cur_r) return false;
            if (!cur_m->is_application() || !cur_m->as_app()->function()->is_constructor() ||
                !cur_r->is_application() || !cur_r->as_app()->function()->is_constructor()) {
                return false;
            }
            auto* ma = cur_m->as_app();
            auto* ra = cur_r->as_app();
            Sort* ds = cur_t->sort()->real_sort();
            SortSymbol* dsym = ds->symbol();
            if (ma->function()->name() != ra->function()->name()) {
                FunctionSymbol* tst = th.instantiate_dt_tester(dsym, ma->function()->name(), ds);
                guards.push_back(th.term(tst, cur_t));
                out_seps = std::move(guards);
                return true;
            }
            size_t ci = 0;
            if (!find_dt_ctor_idx(dsym, ma->function()->name(), ci)) return false;
            FunctionSymbol* tst = th.instantiate_dt_tester(dsym, ma->function()->name(), ds);
            guards.push_back(th.term(tst, cur_t));
            // Find first child argument where `ma` and `ra` differ (preferring Bool/Int/Real first!).
            size_t diff_si = ma->num_params();
            for (size_t si = 0; si < ma->num_params() && si < ra->num_params(); ++si) {
                if (ma->param(si) == ra->param(si)) continue;
                Sort* fs = ma->param(si)->sort()->real_sort();
                if (fs->is_bool_sort() || fs->is_int_sort() || fs->is_real_sort()) {
                    diff_si = si;
                    break;
                }
                if (diff_si == ma->num_params()) diff_si = si;
            }
            if (diff_si >= ma->num_params()) return false;
            FunctionSymbol* sel = th.instantiate_dt_selector(dsym, ci, diff_si, ds->args());
            Term* next_t = th.term(sel, cur_t);
            Term* next_m = ma->param(diff_si);
            Term* next_r = ra->param(diff_si);
            Sort* fs = next_t->sort()->real_sort();
            if (fs->is_bool_sort()) {
                if (next_m != th.true_term() && next_m != th.false_term()) return false;
                guards.push_back(next_m == th.true_term() ? next_t : th.mk_not(next_t));
                out_seps = std::move(guards);
                return true;
            }
            if (fs->is_int_sort()) {
                Rational mr, rr;
                if (term_to_rational(next_m, mr) && term_to_rational(next_r, rr) && mr != rr) {
                    Sort* i2[2] = {th.int_sort(), th.int_sort()};
                    Term* hs = (mr > rr)
                                   ? th.term(th.get_function(smtlib::GEQ, i2), next_t,
                                             th.constant(rr.add(Rational::one()), th.int_sort()))
                                   : th.term(th.get_function(smtlib::LEQ, i2), next_t,
                                             th.constant(rr.sub(Rational::one()), th.int_sort()));
                    guards.push_back(hs);
                    out_seps = std::move(guards);
                    return true;
                }
            }
            if (fs->is_real_sort()) {
                Rational mr, rr;
                if (term_to_rational(next_m, mr) && term_to_rational(next_r, rr) && mr != rr) {
                    Sort* r2[2] = {th.real_sort(), th.real_sort()};
                    Term* hs = (mr > rr)
                                   ? th.term(th.get_function(smtlib::GT, r2), next_t, next_r)
                                   : th.term(th.get_function(smtlib::LT, r2), next_t, next_r);
                    guards.push_back(hs);
                    out_seps = std::move(guards);
                    return true;
                }
            }
            if (fs->is_datatype_sort()) {
                cur_t = next_t;
                cur_m = next_m;
                cur_r = next_r;
                continue;
            }
            return false;
        }
        return false;
    };

    auto filter_surviving = [&](const std::vector<Term*>& added) -> size_t {
        size_t before = surviving.size();
        std::vector<uint32_t> next_s;
        next_s.reserve(surviving.size());
        for (uint32_t rid : surviving) {
            const ReachFact& rf = all_rf[rid];
            bool excl = false;
            for (Term* sl : added) {
                if (eval_lit_on_rf(sl, rf) == th.false_term()) {
                    excl = true;
                    break;
                }
            }
            if (!excl) next_s.push_back(rid);
        }
        surviving.swap(next_s);
        return before - surviving.size();
    };

    while (!surviving.empty() && extra_lits.size() < MAX_SEP_LITS) {
        std::vector<Term*> best_seps;
        size_t best_elim = 0;

        // Priority 1: Bool parameter splitting the most surviving ReachFacts.
        for (size_t i = 0; i < params.size(); ++i) {
            Term* mv = model_vals[i];
            if (!mv || !params[i]->sort()->real_sort()->is_bool_sort()) continue;
            if (mv != th.true_term() && mv != th.false_term()) continue;
            size_t cnt = 0;
            for (uint32_t rid : surviving) {
                if (all_rf[rid].concrete_args[i] != mv) ++cnt;
            }
            if (cnt > best_elim) {
                best_elim = cnt;
                best_seps = {mv == th.true_term() ? static_cast<Term*>(params[i])
                                                  : th.mk_not(params[i])};
            }
        }

        // Priority 2: Tightest general Int/Real half-space eliminating the most surviving ReachFacts!
        if (best_elim == 0) {
            for (size_t i = 0; i < params.size(); ++i) {
                if (!model_has_rat[i]) continue;
                Sort* rs = params[i]->sort()->real_sort();
                const Rational& mr = model_rats[i];
                size_t below_cnt = 0, above_cnt = 0;
                Rational max_below = Rational::zero();
                Rational min_above = Rational::zero();
                Term* max_below_t = nullptr;
                Term* min_above_t = nullptr;
                for (uint32_t rid : surviving) {
                    Term* rv = all_rf[rid].concrete_args[i];
                    Rational rr;
                    if (!rv || !term_to_rational(rv, rr) || rr == mr) continue;
                    if (rr < mr) {
                        if (below_cnt == 0 || rr > max_below) { max_below = rr; max_below_t = rv; }
                        ++below_cnt;
                    } else {
                        if (above_cnt == 0 || rr < min_above) { min_above = rr; min_above_t = rv; }
                        ++above_cnt;
                    }
                }
                if (below_cnt > best_elim) {
                    best_elim = below_cnt;
                    if (rs->is_int_sort()) {
                        Sort* i2[2] = {th.int_sort(), th.int_sort()};
                        best_seps = {th.term(th.get_function(smtlib::GEQ, i2), params[i],
                                             th.constant(max_below.add(Rational::one()), th.int_sort()))};
                    } else {
                        Sort* r2[2] = {th.real_sort(), th.real_sort()};
                        best_seps = {th.term(th.get_function(smtlib::GT, r2), params[i], max_below_t)};
                    }
                }
                if (above_cnt > best_elim) {
                    best_elim = above_cnt;
                    if (rs->is_int_sort()) {
                        Sort* i2[2] = {th.int_sort(), th.int_sort()};
                        best_seps = {th.term(th.get_function(smtlib::LEQ, i2), params[i],
                                             th.constant(min_above.sub(Rational::one()), th.int_sort()))};
                    } else {
                        Sort* r2[2] = {th.real_sort(), th.real_sort()};
                        best_seps = {th.term(th.get_function(smtlib::LT, r2), params[i], min_above_t)};
                    }
                }
            }
        }

        // Priority 3: Datatype top-level constructor tester `((_ is C) params[i])`!
        if (best_elim == 0) {
            for (size_t i = 0; i < params.size(); ++i) {
                Term* mv = model_vals[i];
                Sort* rs = params[i]->sort()->real_sort();
                if (!mv || !rs->is_datatype_sort() || !mv->is_application() ||
                    !mv->as_app()->function()->is_constructor()) {
                    continue;
                }
                std::string_view mctor = mv->as_app()->function()->name();
                size_t cnt = 0;
                for (uint32_t rid : surviving) {
                    Term* rv = all_rf[rid].concrete_args[i];
                    if (rv && rv->is_application() && rv->as_app()->function()->is_constructor() &&
                        rv->as_app()->function()->name() != mctor) {
                        ++cnt;
                    }
                }
                if (cnt > best_elim) {
                    best_elim = cnt;
                    FunctionSymbol* tst = th.instantiate_dt_tester(rs->symbol(), mctor, rs);
                    best_seps = {th.term(tst, params[i])};
                }
            }
        }

        // Priority 4: Datatype nested selector path (tester or Int/Real/Bool sub-field bound)!
        if (best_elim == 0) {
            const ReachFact& rf0 = all_rf[surviving[0]];
            for (size_t i = 0; i < params.size(); ++i) {
                Term* mv = model_vals[i];
                Term* rv = rf0.concrete_args[i];
                if (!mv || !rv || mv == rv || !params[i]->sort()->real_sort()->is_datatype_sort()) {
                    continue;
                }
                std::vector<Term*> nseps;
                if (find_dt_nested_sep(params[i], mv, rv, nseps) && !nseps.empty()) {
                    best_seps = std::move(nseps);
                    best_elim = 1;
                    break;
                }
            }
        }

        // Priority 5: Direct disequality fallback on first differing parameter.
        if (best_elim == 0) {
            const ReachFact& rf0 = all_rf[surviving[0]];
            for (size_t i = 0; i < params.size(); ++i) {
                Term* mv = model_vals[i];
                Term* rv = rf0.concrete_args[i];
                if (!mv || !rv || mv == rv || term_has_leaked_aux_symbol(mv) ||
                    term_has_leaked_aux_symbol(rv)) {
                    continue;
                }
                best_seps = {th.mk_not(th.mk_eq(params[i], rv))};
                best_elim = 1;
                break;
            }
        }

        if (best_seps.empty()) break;
        std::vector<Term*> newly_added;
        for (Term* sl : best_seps) {
            Term* simp_sl = simplify_chc_term(th, sl);
            if (simp_sl && simp_sl != th.true_term() && seen_extra.insert(simp_sl).second) {
                extra_lits.push_back(simp_sl);
                newly_added.push_back(simp_sl);
            }
        }
        if (newly_added.empty() || filter_surviving(newly_added) == 0) break;
    }

    // If many surviving ReachFacts remain after MAX_SEP_LITS (e.g. exotic Array/UF values),
    // pin 1-2 differing parameters to their exact model value to guarantee strict progress cleanly.
    if (!surviving.empty()) {
        const ReachFact& rf0 = all_rf[surviving[0]];
        for (size_t i = 0; i < params.size() && !surviving.empty(); ++i) {
            Term* mv = model_vals[i];
            Term* rv = rf0.concrete_args[i];
            if (!mv || !rv || mv == rv || !mv->free_vars().empty() ||
                term_has_leaked_aux_symbol(mv)) {
                continue;
            }
            Term* eq = simplify_chc_term(th, th.mk_eq(params[i], mv));
            if (eq && eq != th.true_term() && seen_extra.insert(eq).second) {
                extra_lits.push_back(eq);
                filter_surviving({eq});
            }
        }
    }

    if (extra_lits.empty()) return pred_cube;
    std::vector<Term*> parts;
    parts.reserve(1 + extra_lits.size());
    parts.push_back(pred_cube);
    for (Term* e : extra_lits) parts.push_back(e);
    return simplify_chc_term(th, mk_conj(th, parts));
}

// Extract ground values of `prob.rels[rel_id].canonical_params` from an active fast evaluator.
std::vector<Term*> extract_rel_model_vals(const ChcProblem& prob,
                                          uint32_t rel_id,
                                          const mbp::EvalFn& eval_fn) {
    const auto& params = prob.rels[rel_id].canonical_params;
    std::vector<Term*> vals;
    if (params.empty() || params.size() > 64) return vals;
    vals.reserve(params.size());
    for (TermVariable* p : params) {
        Term* mv = eval_fn(p);
        if (mv && mv->free_vars().empty() && !term_has_leaked_aux_symbol(mv)) {
            vals.push_back(mv);
        } else {
            vals.push_back(nullptr);
        }
    }
    return vals;
}

// Count top-level disjuncts in a lemma (for preferring simpler linear-combination interpolants).
size_t count_lemma_disjuncts(Term* lemma) {
    if (!lemma) return 0;
    std::vector<Term*> ds;
    flatten_disjunction(lemma, ds);
    return ds.size();
}

// Decompose `not(lemma)` into cube conjuncts cleanly (avoiding double negation).
void negate_lemma_to_cube_lits(Theory& th, Term* lemma, std::vector<Term*>& out_lits) {
    out_lits.clear();
    if (!lemma || lemma == th.true_term()) {
        out_lits.push_back(th.false_term());
        return;
    }
    if (lemma == th.false_term()) {
        return; // Empty cube == true (whose negation is false)
    }
    Term* t = strip_annotations(lemma);
    if (t->is_application() && t->as_app()->function()->name() == smtlib::NOT &&
        t->as_app()->num_params() == 1) {
        flatten_conjunction(t->as_app()->param(0), out_lits);
        return;
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::OR) {
        for (Term* p : t->as_app()->parameters()) {
            out_lits.push_back(simplify_chc_term(th, th.mk_not(p)));
        }
        return;
    }
    out_lits.push_back(simplify_chc_term(th, th.mk_not(t)));
}


} // namespace helix::chc::spacer_detail
