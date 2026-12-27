#include "chc/chc_spacer.hpp"

#include "chc/chc_abstraction.hpp"
#include "chc/chc_global_guide.hpp"
#include "chc/chc_prop_solver.hpp"
#include "chc/chc_spacer_iuc.hpp"
#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbp.hpp"
#include "model/mbp/mbi.hpp"

#include <algorithm>
#include <chrono>
#include <deque>
#include <functional>
#include <queue>
#include <sstream>
#include <unordered_set>

namespace helix::chc {

namespace {

struct Pob {
    uint32_t id = 0;
    uint32_t parent_id = UINT32_MAX;
    uint32_t rel_id = 0;
    uint32_t level = 0;
    uint32_t depth = 0;
    Term* cube = nullptr; // Over prob.rels[rel_id].canonical_params
    bool closed = false;
    bool is_conjecture = false;        // May-POB from Global Guidance (never triggers query UNSAT)
    uint8_t conj_gen = 0;              // Conjecture nesting generation (0 = real POB)
    uint64_t last_must_rf_epoch = UINT64_MAX;
    std::vector<Term*> model_vals;     // Optional concrete model values over canonical_params
    uint32_t blocked_level = 0;        // Highest level at which this persistent POB is proven blocked
    bool in_queue = false;             // True while this POB ID is currently sitting in `pq`
    bool expand_bnd_enabled = true;    // Allow one round of Spacer `expand_bnd` per POB
    uint8_t concretize_count = 0;      // Bounded GSpacer `Concretize` splits on speculative POBs
    std::vector<TermVariable*> split_vars; // Pattern variables for GSpacer `Concretize`
};

struct PersistentPobKey {
    uint32_t rel_id = 0;
    Term* cube = nullptr;
    bool operator==(const PersistentPobKey& o) const noexcept {
        return rel_id == o.rel_id && cube == o.cube;
    }
};

struct PersistentPobKeyHash {
    size_t operator()(const PersistentPobKey& k) const noexcept {
        return std::hash<uint32_t>{}(k.rel_id) ^ (std::hash<const void*>{}(k.cube) * 2654435761u);
    }
};

struct PobCmp {
    const std::vector<Pob>* pobs = nullptr;
    bool operator()(uint32_t a, uint32_t b) const noexcept {
        const Pob& pa = (*pobs)[a];
        const Pob& pb = (*pobs)[b];
        if (pa.level != pb.level) return pa.level > pb.level; // smallest level first
        return pa.depth < pb.depth;                           // deeper POB first
    }
};

struct LemmaEntry {
    Term* formula = nullptr;
    uint32_t max_level = 1; // 1..N+1 or ChcPropSolver::INF_LEVEL
};

// Extract exact Rational from a constant or unary-minus constant term.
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

// =========================================================================
// Constant-Drift Widening Helpers (Normalized Linear Half-Space Decomposition)
// =========================================================================

struct NormCubeLit {
    bool is_linear = false;
    bool is_int = false;
    std::string lhs_key; // Canonical signature of LHS (or opaque literal identity)
    SMTAffineTerm lhs;   // Zero-constant normalized LHS (gcd of coeffs == 1)
    Rational rhs = Rational::zero(); // Represents: lhs <= rhs
    Term* orig_lit = nullptr;
};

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

struct DriftObservation {
    uint32_t level = 0;
    std::vector<Rational> rhs_vec;
};

struct DriftBucket {
    std::vector<NormCubeLit> template_lits;
    std::deque<DriftObservation> obs;
};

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

mbp::EvalFn make_cached_eval(Theory& th, const mbp::EvalFn& base_eval) {
    auto state = std::make_shared<CachedEvalState>(th, base_eval);
    return [state](Term* t) -> Term* { return state->eval(t); };
}

// Canonicalize nested affine sums inside a cube literal (e.g., `(+ 1 (+ 1 (+ 1 x)))` -> `(+ 3 x)`
// and `(mod (+ 2 x) 2)` -> `(mod x 2)`) so backward unrolling keeps O(1) AST depth and clean keys!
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

} // namespace

SpacerResult ChcSpacer::solve(const ChcProblem& prob,
                              const SpacerConfig& cfg,
                              const TimeoutHandler* timeout) {
    SpacerResult res;
    Theory& th = *prob.th;
    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());

    ChcPropSolver prop(prob, timeout, cfg.sat_solver);
    const std::vector<BigInt> problem_int_consts = collect_problem_int_constants(prob);
    const std::vector<Rational> problem_rat_consts = collect_problem_rational_constants(prob, 96u);

    // Compact delta-style lemma store per relation (each lemma stored once with its max_level).
    std::vector<std::vector<LemmaEntry>> rel_lemmas(num_rels);
    std::vector<std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq>> lemma_idx_map(num_rels);

    // Per-relation sliding history for constant-drift widening (ablation fallback).
    std::vector<std::unordered_map<std::string, DriftBucket>> drift_buckets(num_rels);
    // Global Guidance engine (LemmaCluster, ConvexClosure, Subsume, Conjecture, Project).
    const bool gg_enabled =
        cfg.use_global_guidance && (prob.has_ints() || prob.has_reals()) && !prob.has_bv();
    const bool prob_is_linear = prob.is_linear();
    GuidanceConfig gg_cfg;
    gg_cfg.cluster_threshold = cfg.gg_cluster_threshold;
    gg_cfg.max_clusters_per_rel = cfg.gg_max_clusters_per_rel;
    ChcGlobalGuide guide(prob, gg_cfg);
    uint32_t gg_may_pobs_spawned = 0;
    uint32_t gg_verifications = 0;
    uint64_t gg_clause_checks = 0;
    int64_t gg_elapsed_us = 0;
    uint32_t gg_lemmas_absorbed = 0;
    uint32_t init_inf_checks = 0;

    // Precompute per-relation structural complexity & body-relation metadata once.
    std::vector<size_t> rel_max_clause_dag(num_rels, 0);
    std::vector<size_t> rel_total_clause_dag(num_rels, 0);
    std::vector<bool> rel_has_body_clause(num_rels, false);
    std::vector<std::vector<uint32_t>> rel_nonfact_clauses(num_rels);
    std::vector<std::vector<uint32_t>> rel_body_rels_uniq(num_rels);
    size_t max_problem_rel_dag = 0;
    size_t max_problem_arity = 0;
    for (uint32_t r = 0; r < num_rels; ++r) {
        std::unordered_set<uint32_t> brels;
        max_problem_arity = std::max<size_t>(max_problem_arity, prob.rels[r].arity());
        for (uint32_t ci : prop.head_clauses(r)) {
            const HornClause& c = prob.clauses[ci];
            size_t d = c.constraint ? dag_size(c.constraint) : 1u;
            rel_max_clause_dag[r] = std::max(rel_max_clause_dag[r], d);
            rel_total_clause_dag[r] += d;
            if (!c.body.empty()) {
                rel_has_body_clause[r] = true;
                rel_nonfact_clauses[r].push_back(ci);
                for (const RelApp& b : c.body) brels.insert(b.rel_id);
            }
        }
        max_problem_rel_dag = std::max(max_problem_rel_dag, rel_total_clause_dag[r]);
        rel_body_rels_uniq[r].assign(brels.begin(), brels.end());
    }
    const bool compact_linear =
        prob_is_linear && max_problem_rel_dag <= 150 && max_problem_arity <= 8;

    auto can_fire_nonfact_must = [&](uint32_t r) -> bool {
        for (uint32_t ci : rel_nonfact_clauses[r]) {
            const HornClause& c = prob.clauses[ci];
            bool ok = true;
            for (const RelApp& b : c.body) {
                if (prop.reach_facts_for(b.rel_id).empty()) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
        }
        return false;
    };

    auto rel_body_rf_epoch = [&](uint32_t r) -> uint64_t {
        uint64_t sum = 0;
        for (uint32_t br : rel_body_rels_uniq[r]) {
            sum += static_cast<uint64_t>(prop.reach_facts_for(br).size());
        }
        return sum;
    };

    // Tier classification for budgeted Global Guidance (lifts hard head_clauses > 6 cutoff
    // while keeping nonlinear & huge-DAG state machines like kind2/DRAGON lean and fast).
    // Returns 0 (full), 1 (medium), 2 (light), or 3 (skip).
    auto gg_rel_tier = [&](uint32_t r) -> uint8_t {
        size_t nhc = prop.head_clauses(r).size();
        size_t cost = rel_total_clause_dag[r];
        size_t maxd = rel_max_clause_dag[r];
        size_t ar = prob.rels[r].arity();
        if (nhc == 0 || ar == 0 || ar > 24) return 3;
        if (!prob_is_linear) {
            if (nhc <= 6 && maxd <= 80 && cost <= 200 && ar <= 6) return 0;
            return 3;
        }
        if (nhc <= 6 && cost <= 400 && ar <= 12) return 0;
        if (nhc <= 24 && cost <= 1200 && ar <= 16) return 1;
        if (nhc <= 64 && cost <= 3000 && ar <= 20) return 2;
        return 3;
    };

    auto gg_budget_ok = [&]() -> bool {
        uint32_t dyn_max_ver =
            compact_linear
                ? (480u + 48u * std::min<uint32_t>(gg_lemmas_absorbed, 12u))
                : (prob_is_linear ? 256u : (96u + 24u * std::min<uint32_t>(gg_lemmas_absorbed, 6u)));
        uint64_t dyn_max_cc = compact_linear ? 4096u : (prob_is_linear ? 1536u : 1024u);
        if (gg_verifications >= dyn_max_ver || gg_clause_checks >= dyn_max_cc) {
            return false;
        }
        if (!prob_is_linear) {
            int64_t nl_cap = (gg_lemmas_absorbed >= 2) ? 250000 : 80000;
            return gg_elapsed_us < nl_cap;
        }
        if (!compact_linear) {
            // Large-arity / large-DAG linear state machines (e.g. VMT Lustre): strict cap so
            // GG never steals time from core PDR while still capturing quick Subsume/Conjecture wins.
            if (gg_elapsed_us >= 120000 && gg_lemmas_absorbed == 0) return false;
            int64_t max_big_us = 250000;
            if (timeout && timeout->has_timeout()) {
                max_big_us = std::min<int64_t>(max_big_us, std::max<int64_t>(120000, timeout->remaining_ms() * 120));
            }
            return gg_elapsed_us < max_big_us;
        }
        int64_t max_gg_us = (gg_lemmas_absorbed > 0 || max_problem_rel_dag <= 120) ? 1800000 : 900000;
        if (timeout && timeout->has_timeout()) {
            max_gg_us = std::min<int64_t>(max_gg_us, std::max<int64_t>(300000, timeout->remaining_ms() * 600));
        }
        return gg_elapsed_us < max_gg_us;
    };

    // Track recently failed candidate cubes per relation to avoid redundant probes:
    // key -> res.lemmas_learned count when last rejected.
    std::vector<std::unordered_map<std::string, uint32_t>> gg_failed_cache(num_rels);
    std::vector<bool> rel_nonneg_seeded(num_rels, false);
    // Active POB loop context pointers for optional targeted may-POB spawning.
    std::vector<Pob>* active_pobs_ptr = nullptr;
    std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>* active_pq_ptr = nullptr;
    uint32_t* active_total_pobs_ptr = nullptr;
    uint32_t active_frontier_N = 0;
    bool has_new_inf_lemma = false;
    // Adaptive backoff for Craig interpolation calls so failed proofs never stall Spacer.
    uint32_t interp_calls_total = 0;
    uint32_t interp_fail_streak = 0;
    uint32_t interp_skip_countdown = 0;

    auto export_frames = [&](uint32_t max_lvl) -> std::vector<std::vector<std::vector<Term*>>> {
        std::vector<std::vector<std::vector<Term*>>> out(num_rels);
        for (uint32_t r = 0; r < num_rels; ++r) {
            out[r].resize(max_lvl + 2);
            for (const LemmaEntry& le : rel_lemmas[r]) {
                uint32_t hi = (le.max_level == ChcPropSolver::INF_LEVEL)
                                  ? (max_lvl + 1)
                                  : std::min<uint32_t>(le.max_level, max_lvl + 1);
                for (uint32_t lv = 1; lv <= hi; ++lv) {
                    out[r][lv].push_back(le.formula);
                }
            }
        }
        return out;
    };

    auto add_lemma_up_to = [&](uint32_t r, uint32_t lvl, Term* lemma) -> bool {
        lemma = simplify_chc_term(th, lemma);
        if (!lemma || lemma == th.true_term() || term_has_leaked_aux_symbol(lemma)) return false;
        if (lvl == 0) return false;
        auto& idx_map = lemma_idx_map[r];
        auto it = idx_map.find(lemma);
        if (it != idx_map.end()) {
            LemmaEntry& existing = rel_lemmas[r][it->second];
            if (existing.max_level == ChcPropSolver::INF_LEVEL ||
                (lvl != ChcPropSolver::INF_LEVEL && lvl <= existing.max_level)) {
                return false;
            }
            existing.max_level = lvl;
            prop.add_lemma(r, lvl, lemma);
            if (lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
            return true;
        }
        size_t pos = rel_lemmas[r].size();
        rel_lemmas[r].push_back(LemmaEntry{lemma, lvl});
        idx_map[lemma] = pos;
        prop.add_lemma(r, lvl, lemma);
        if (lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
        ++res.lemmas_learned;
        return true;
    };

    auto active_lemmas_at = [&](uint32_t r, uint32_t lvl) -> std::vector<Term*> {
        std::vector<Term*> out;
        if (lvl == 0) {
            out.push_back(th.false_term());
            return out;
        }
        for (const LemmaEntry& le : rel_lemmas[r]) {
            if (le.max_level == ChcPropSolver::INF_LEVEL || le.max_level >= lvl) {
                out.push_back(le.formula);
            }
        }
        return out;
    };

    auto frame_formula = [&](uint32_t r, uint32_t lvl, std::span<Term* const> args) -> Term* {
        if (lvl == 0) return th.false_term();
        auto ls = active_lemmas_at(r, lvl);
        if (ls.empty()) return th.true_term();
        Term* conj = mk_conj(th, ls);
        const auto& params = prob.rels[r].canonical_params;
        if (params.empty() || args.empty()) return conj;
        std::unordered_map<TermVariable*, Term*> subst;
        subst.reserve(params.size() * 2 + 1);
        for (size_t i = 0; i < params.size() && i < args.size(); ++i) subst[params[i]] = args[i];
        return substitute_term(th, conj, subst);
    };

    auto build_cex_from_reach = [&](uint32_t query_cid,
                                    const std::vector<uint32_t>& body_rids) -> ChcCounterexample {
        ChcCounterexample cex;
        cex.valid = true;
        const auto& all_rf = prop.all_reach_facts();
        std::unordered_map<uint32_t, uint32_t> r2n;
        std::function<uint32_t(uint32_t)> add_r = [&](uint32_t rid) -> uint32_t {
            if (auto it = r2n.find(rid); it != r2n.end()) return it->second;
            const ReachFact& rf = all_rf[rid];
            std::vector<uint32_t> ch;
            for (uint32_t cr : rf.child_reach_ids) ch.push_back(add_r(cr));
            uint32_t nid = static_cast<uint32_t>(cex.nodes.size());
            CexNode node;
            node.id = nid;
            node.clause_id = rf.clause_id;
            node.head_instance = RelApp{rf.rel_id, rf.concrete_args};
            node.children = std::move(ch);
            cex.nodes.push_back(std::move(node));
            r2n[rid] = nid;
            return nid;
        };
        std::vector<uint32_t> rch;
        for (uint32_t br : body_rids) rch.push_back(add_r(br));
        CexNode root;
        root.id = static_cast<uint32_t>(cex.nodes.size());
        root.clause_id = query_cid;
        root.children = std::move(rch);
        cex.root = root.id;
        cex.nodes.push_back(std::move(root));
        return cex;
    };

    // Helper to verify a candidate initial lemma on base facts (and promote to INF_LEVEL on
    // compact linear relations so inductive Karr invariants are immediately available globally!).
    auto verify_and_seed_initial = [&](uint32_t rid, Term* l) {
        if (rid >= num_rels || !l || l == th.true_term() || term_has_leaked_aux_symbol(l)) return;
        if (timeout && timeout->is_termination_requested()) return;
        const auto& cparams = prob.rels[rid].canonical_params;
        std::unordered_set<TermVariable*> allowed(cparams.begin(), cparams.end());
        for (TermVariable* fv : l->free_vars()) {
            if (!allowed.count(fv)) return;
        }
        std::vector<Term*> neg_lits;
        negate_lemma_to_cube_lits(th, l, neg_lits);
        PropCheckResult cr = prop.check_rel_transition(rid, 0, neg_lits, false);
        if (cr.status != LBool::UNSAT) return;
        uint32_t seed_lvl = cr.block_level > 0 ? cr.block_level : 1u;
        if (seed_lvl != ChcPropSolver::INF_LEVEL && gg_enabled && prob_is_linear &&
            init_inf_checks < 24u && prop.head_clauses(rid).size() <= 6 &&
            cparams.size() <= 10 && rel_total_clause_dag[rid] <= 400) {
            ++init_inf_checks;
            PropCheckResult ir = prop.check_rel_transition(
                rid, ChcPropSolver::INF_LEVEL, neg_lits, /*use_self_inductive=*/true);
            if (ir.status == LBool::UNSAT) {
                seed_lvl = ChcPropSolver::INF_LEVEL;
            }
        }
        add_lemma_up_to(rid, seed_lvl, l);
    };

    // Seed Karr affine equality invariants when enabled (bounded sub-timeout; verified on base facts).
    if (cfg.use_karr_invariants && (prob.has_ints() || prob.has_reals()) &&
        !prob.has_bv() && num_rels <= 256 &&
        (!timeout || !timeout->is_termination_requested())) {
        class KarrSubTimeout final : public TimeoutHandler {
        public:
            KarrSubTimeout(const TimeoutHandler* parent, int64_t ms) : parent_(parent) {
                int64_t eff = ms;
                if (parent_ && parent_->has_timeout()) {
                    eff = std::min(eff, parent_->remaining_ms());
                }
                if (eff > 0) set_timeout_ms(eff);
            }
            bool is_cancelled() const noexcept override {
                return TimeoutHandler::is_cancelled() || (parent_ && parent_->is_cancelled());
            }
            bool is_termination_requested() const override {
                return TimeoutHandler::is_termination_requested() ||
                       (parent_ && parent_->is_termination_requested());
            }
        private:
            const TimeoutHandler* parent_ = nullptr;
        };
        KarrSubTimeout karr_tmo(timeout, 150);
        auto karr_invs = KarrAffineAnalyzer::analyze(prob, &karr_tmo);
        auto karr_lemmas = KarrAffineAnalyzer::export_invariants(
            prob, karr_invs, /*include_unreachable_false=*/true);
        const size_t max_karr_per_rel = (num_rels > 48) ? 8u : 24u;
        for (const auto& [rid, llist] : karr_lemmas) {
            size_t cnt = 0;
            for (Term* l : llist) {
                if (cnt >= max_karr_per_rel) break;
                if (timeout && timeout->is_termination_requested()) break;
                verify_and_seed_initial(rid, l);
                ++cnt;
            }
        }
    }

    // Seed caller-provided initial cover lemmas at level 1 (or INF if inductive) ONLY if verified sound!
    for (const auto& [rid, llist] : cfg.initial_lemmas) {
        if (rid >= num_rels) continue;
        for (Term* l : llist) {
            if (timeout && timeout->is_termination_requested()) break;
            verify_and_seed_initial(rid, l);
        }
    }

    // Project a predecessor cube for body slot `target_bi` of clause `c`, given an active SAT model
    // on either a RelSolver or QuerySolver. Supports both linear (body.size()==1) and multi-body
    // nonlinear clauses (with concrete ReachFacts on MUST slots and lean, variable-relevant
    // model-true frame literals on MAY slots).
    auto project_clause_slot_mbp = [&](const HornClause& c,
                                       size_t target_bi,
                                       uint32_t body_lvl,
                                       Term* head_cube,
                                       std::span<const int8_t> slot_modes,
                                       std::span<const uint32_t> must_rids,
                                       const mbp::EvalFn& raw_eval_fn,
                                       bool force_no_mbp = false) -> Term* {
        mbp::EvalFn eval_fn = make_cached_eval(th, raw_eval_fn);
        const RelApp& tb = c.body[target_bi];
        const auto& bparams = prob.rels[tb.rel_id].canonical_params;
        std::vector<Term*> pforms;
        if (c.constraint && c.constraint != th.true_term()) {
            pforms.push_back(c.constraint);
        }
        if (head_cube && head_cube != th.true_term() && c.head.has_value()) {
            const auto& hparams = prob.rels[c.head->rel_id].canonical_params;
            std::unordered_map<TermVariable*, Term*> hsub;
            hsub.reserve(hparams.size() * 2 + 1);
            for (size_t i = 0; i < hparams.size() && i < c.head->args.size(); ++i) {
                hsub[hparams[i]] = c.head->args[i];
            }
            pforms.push_back(substitute_term(th, head_cube, hsub));
        }

        // Constrain all OTHER body slots (MUST -> exact concrete ReachFact; MAY -> F[body_lvl]).
        const auto& all_rf = prop.all_reach_facts();
        for (size_t j = 0; j < c.body.size(); ++j) {
            if (j == target_bi) continue;
            int8_t mode = (j < slot_modes.size()) ? slot_modes[j] : ChcPropSolver::SLOT_MAY;
            if (mode == ChcPropSolver::SLOT_MUST && j < must_rids.size() &&
                must_rids[j] < all_rf.size()) {
                const ReachFact& rf = all_rf[must_rids[j]];
                for (size_t a = 0; a < c.body[j].args.size() && a < rf.concrete_args.size(); ++a) {
                    pforms.push_back(th.mk_eq(c.body[j].args[a], rf.concrete_args[a]));
                }
            }
        }
        for (size_t j = 0; j < c.body.size(); ++j) {
            if (j == target_bi) continue;
            int8_t mode = (j < slot_modes.size()) ? slot_modes[j] : ChcPropSolver::SLOT_MAY;
            if (mode == ChcPropSolver::SLOT_MUST) continue;
            if (body_lvl == 0) continue;

            uint32_t jrel = c.body[j].rel_id;
            auto ls = active_lemmas_at(jrel, body_lvl);
            if (ls.empty()) continue;

            // Keep full F[body_lvl](B_j) on compact frames (preserves complete MBP guidance!);
            // only compress into model-true implicants when a relation accumulates > 48 lemmas.
            if (ls.size() <= 48) {
                Term* ff = frame_formula(jrel, body_lvl, c.body[j].args);
                if (ff && ff != th.true_term()) pforms.push_back(ff);
                continue;
            }

            const auto& jparams = prob.rels[jrel].canonical_params;
            std::unordered_map<TermVariable*, Term*> jsub;
            jsub.reserve(jparams.size() * 2 + 1);
            for (size_t i = 0; i < jparams.size() && i < c.body[j].args.size(); ++i) {
                jsub[jparams[i]] = c.body[j].args[i];
            }

            std::vector<std::pair<size_t, Term*>> picked;
            picked.reserve(std::min<size_t>(ls.size(), 48));
            std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_imp;
            for (Term* lem : ls) {
                if (!lem || lem == th.true_term() || dag_size(lem) > 96) continue;
                Term* inst = jsub.empty() ? lem : substitute_term(th, lem, jsub);
                if (!inst || inst == th.true_term()) continue;

                std::vector<Term*> disjs;
                flatten_disjunction(inst, disjs);
                Term* chosen = nullptr;
                if (disjs.size() == 1) {
                    if (eval_fn(disjs[0]) != th.false_term()) chosen = disjs[0];
                } else {
                    size_t best_sz = SIZE_MAX;
                    for (Term* d : disjs) {
                        size_t dsz = dag_size(d);
                        if (dsz >= best_sz) continue;
                        if (eval_fn(d) == th.true_term()) {
                            best_sz = dsz;
                            chosen = d;
                        }
                    }
                    if (!chosen && dag_size(inst) <= 48) chosen = inst;
                }
                if (chosen && seen_imp.insert(chosen).second) {
                    picked.emplace_back(dag_size(chosen), chosen);
                }
            }
            if (picked.size() > 48) {
                std::nth_element(picked.begin(), picked.begin() + 48, picked.end(),
                                 [](const auto& a, const auto& b) { return a.first < b.first; });
                picked.resize(48);
            }
            for (const auto& [_, t] : picked) pforms.push_back(t);
        }

        for (size_t a = 0; a < bparams.size() && a < tb.args.size(); ++a) {
            pforms.push_back(th.mk_eq(bparams[a], tb.args[a]));
        }

        Term* cube = project_cube_mbp(th, eval_fn, pforms, bparams, c.vars,
                                      cfg.use_mbp && !force_no_mbp);
        if (c.body.size() > 1) {
            cube = separate_from_reach_facts(th, prob, prop, tb.rel_id, cube, eval_fn);
        }
        return cube;
    };

    // Constant-drift widening: detect >= 3 lemmas with identical normalized linear structure
    // and drifting constants; probe dropping drifting bounds and opposite-drift Fourier-Motzkin
    // linear combinations via relative-inductiveness checks!
    auto try_constant_drift_widening = [&](uint32_t rel_id,
                                           uint32_t body_lvl,
                                           uint32_t learned_lvl,
                                           const std::vector<Term*>& cube_lits) {
        if (!cfg.use_drift_widening) return;
        if (!prob.has_ints() && !prob.has_reals()) return;
        if (cube_lits.empty() || cube_lits.size() > 8) return;
        const uint32_t probe_body_lvl =
            (learned_lvl == ChcPropSolver::INF_LEVEL) ? ChcPropSolver::INF_LEVEL : body_lvl;

        std::vector<NormCubeLit> nlits;
        nlits.reserve(cube_lits.size() + 2);
        for (Term* l : cube_lits) decompose_cube_literal(l, nlits);
        if (nlits.empty() || nlits.size() > 10) return;

        bool any_linear = false;
        for (const auto& nl : nlits) {
            if (nl.is_linear) { any_linear = true; break; }
        }
        if (!any_linear) return;

        std::sort(nlits.begin(), nlits.end(),
                  [](const NormCubeLit& a, const NormCubeLit& b) { return a.lhs_key < b.lhs_key; });

        std::string sig;
        std::vector<Rational> rhs_vec;
        for (const auto& nl : nlits) {
            sig += nl.lhs_key;
            sig += "|";
            if (nl.is_linear) rhs_vec.push_back(nl.rhs);
        }

        auto& bmap = drift_buckets[rel_id];
        if (!bmap.count(sig) && bmap.size() >= 64) return;
        DriftBucket& bucket = bmap[sig];
        if (bucket.template_lits.empty()) {
            bucket.template_lits = nlits;
        }
        for (const auto& ob : bucket.obs) {
            if (ob.rhs_vec == rhs_vec) return; // Already recorded identical constant tuple
        }
        bucket.obs.push_back(DriftObservation{learned_lvl, rhs_vec});
        if (bucket.obs.size() > 6) bucket.obs.pop_front();
        if (bucket.obs.size() < 3) return;

        const size_t nobs = bucket.obs.size();
        const auto& v0 = bucket.obs[nobs - 3].rhs_vec;
        const auto& v1 = bucket.obs[nobs - 2].rhs_vec;
        const auto& v2 = bucket.obs[nobs - 1].rhs_vec;
        const size_t nlin = v2.size();

        std::vector<Rational> d1(nlin), d2(nlin);
        bool consistent = true;
        bool any_drifting = false;
        for (size_t i = 0; i < nlin; ++i) {
            d1[i] = v1[i].sub(v0[i]);
            d2[i] = v2[i].sub(v1[i]);
            int s1 = d1[i].signum();
            int s2 = d2[i].signum();
            if (s1 != s2) {
                consistent = false;
                break;
            }
            if (s2 != 0) any_drifting = true;
        }
        if (!consistent || !any_drifting) return;

        // Map linear indices back to template_lits indices
        std::vector<size_t> lin_to_tpl;
        lin_to_tpl.reserve(nlin);
        for (size_t ti = 0; ti < bucket.template_lits.size(); ++ti) {
            if (bucket.template_lits[ti].is_linear) lin_to_tpl.push_back(ti);
        }

        // Collect stationary literals (opaque or linear with d2 == 0)
        std::vector<Term*> stationary;
        std::vector<size_t> pos_drift, neg_drift, all_drift;
        size_t li = 0;
        for (size_t ti = 0; ti < bucket.template_lits.size(); ++ti) {
            const auto& tpl = bucket.template_lits[ti];
            if (!tpl.is_linear) {
                stationary.push_back(tpl.orig_lit);
            } else {
                int s = d2[li].signum();
                if (s == 0) {
                    stationary.push_back(halfspace_to_term(th, tpl.lhs, v2[li], tpl.is_int));
                } else {
                    all_drift.push_back(li);
                    if (s > 0) pos_drift.push_back(li);
                    else neg_drift.push_back(li);
                }
                ++li;
            }
        }

        auto probe_and_accept = [&](std::vector<Term*> cand) -> bool {
            if (cand.empty() || (timeout && timeout->is_termination_requested())) return false;

            // Try probing `cand` with up to 4 cross-relation CTG propagation hops (cycle-free)!
            // If `cand` fails on `rel_id` solely because an upstream relation `b_rel` lacks the
            // projected invariant (e.g. `itp1 -> itp2` multi-phase loops), prove it on `b_rel`
            // first and retry `cand` on `rel_id`.
            std::unordered_set<uint32_t> active_rels;
            std::function<bool(uint32_t, const std::vector<Term*>&, uint32_t, PropCheckResult&)>
                probe_rel_with_ctg = [&](uint32_t cur_rel,
                                         const std::vector<Term*>& cur_cand,
                                         uint32_t hop_depth,
                                         PropCheckResult& out_pr) -> bool {
                active_rels.insert(cur_rel);
                bool ok = false;
                for (uint32_t tries = 0; tries < 2; ++tries) {
                    if (timeout && timeout->is_termination_requested()) break;
                    out_pr = prop.check_rel_transition(cur_rel, probe_body_lvl, cur_cand, /*use_self_inductive=*/true);
                    if (out_pr.status == LBool::UNSAT) {
                        ok = true;
                        break;
                    }
                    if (out_pr.status != LBool::SAT || hop_depth == 0) break;
                    const HornClause& sc = prob.clauses[out_pr.sat_clause_id];
                    if (sc.body.size() != 1) break;
                    uint32_t b_rel = sc.body[0].rel_id;
                    if (active_rels.count(b_rel)) break; // Avoid cycles and self-loops

                    mbp::EvalFn pev = prop.make_rel_model_eval(cur_rel, out_pr.sat_clause_local_idx, 0);
                    std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                    Term* up_cube = project_clause_slot_mbp(
                        sc, 0, probe_body_lvl, mk_conj(th, cur_cand), one_may, {}, pev);
                    std::vector<Term*> up_lits;
                    flatten_conjunction(up_cube, up_lits);
                    if (up_lits.empty()) break;

                    PropCheckResult up_pr;
                    if (!probe_rel_with_ctg(b_rel, up_lits, hop_depth - 1, up_pr)) break;

                    std::vector<Term*> up_core;
                    up_core.reserve(up_pr.core_indices.size());
                    for (size_t idx : up_pr.core_indices) {
                        if (idx < up_lits.size()) up_core.push_back(up_lits[idx]);
                    }
                    Term* up_lem = simplify_chc_term(th, th.mk_not(mk_conj(th, up_core)));
                    uint32_t up_lvl = (up_pr.block_level == ChcPropSolver::INF_LEVEL ||
                                       probe_body_lvl == ChcPropSolver::INF_LEVEL)
                                          ? ChcPropSolver::INF_LEVEL
                                          : std::max<uint32_t>(up_pr.block_level, probe_body_lvl + 1);
                    if (!add_lemma_up_to(b_rel, up_lvl, up_lem)) break;
                }
                active_rels.erase(cur_rel);
                return ok;
            };

            PropCheckResult pr;
            if (!probe_rel_with_ctg(rel_id, cand, 4, pr)) return false;

            // Shrink using core + quick literal dropping
            std::vector<Term*> cur;
            cur.reserve(pr.core_indices.size());
            for (size_t idx : pr.core_indices) cur.push_back(cand[idx]);
            uint32_t cur_lvl = pr.block_level;

            for (size_t i = 0; i < cur.size();) {
                if (timeout && timeout->is_termination_requested()) break;
                std::vector<Term*> sub;
                sub.reserve(cur.size() - 1);
                for (size_t j = 0; j < cur.size(); ++j) {
                    if (j != i) sub.push_back(cur[j]);
                }
                PropCheckResult sr = prop.check_rel_transition(rel_id, probe_body_lvl, sub, /*use_self_inductive=*/true);
                if (sr.status == LBool::UNSAT) {
                    std::vector<Term*> shrunk;
                    shrunk.reserve(sr.core_indices.size());
                    for (size_t idx : sr.core_indices) shrunk.push_back(sub[idx]);
                    cur = std::move(shrunk);
                    cur_lvl = sr.block_level;
                } else {
                    ++i;
                }
            }
            Term* wlem = simplify_chc_term(th, th.mk_not(mk_conj(th, cur)));
            uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL ||
                                probe_body_lvl == ChcPropSolver::INF_LEVEL)
                                   ? ChcPropSolver::INF_LEVEL
                                   : std::max<uint32_t>(cur_lvl, probe_body_lvl + 1);
            if (add_lemma_up_to(rel_id, eff_lvl, wlem)) {
                bucket.obs.clear();
                return true;
            }
            return false;
        };

        // 1. Probe dropping all drifting bounds (keeping stationary bounds)
        if (!stationary.empty()) {
            if (probe_and_accept(stationary)) return;
        }

        // 2. Opposite-drift Fourier-Motzkin linear-combination probes!
        //    For d2[pi] > 0 and d2[ni] < 0, (-d2[ni])*(L_pi <= v[pi]) + d2[pi]*(L_ni <= v[ni])
        //    cancels the scalar drift parameter completely!
        uint32_t pairs_tried = 0;
        for (size_t pi : pos_drift) {
            for (size_t ni : neg_drift) {
                if (pairs_tried >= 6) break;
                const auto& t_pos = bucket.template_lits[lin_to_tpl[pi]];
                const auto& t_neg = bucket.template_lits[lin_to_tpl[ni]];
                if (t_pos.is_int != t_neg.is_int) continue;
                ++pairs_tried;

                Rational wp = -d2[ni]; // > 0
                Rational wn = d2[pi];  // > 0
                SMTAffineTerm comb = t_pos.lhs;
                comb.mul(wp);
                comb.add(wn, t_neg.lhs);
                if (comb.is_constant()) continue;

                // Ensure the combined bound covers all 3 observations safely.
                Rational r0 = wp.mul(v0[pi]).add(wn.mul(v0[ni]));
                Rational r1 = wp.mul(v1[pi]).add(wn.mul(v1[ni]));
                Rational r2 = wp.mul(v2[pi]).add(wn.mul(v2[ni]));
                Rational r_max = r0;
                if (r1 > r_max) r_max = r1;
                if (r2 > r_max) r_max = r2;

                comb.set_constant(-r_max);
                NormCubeLit norm_comb;
                if (!finish_halfspace(std::move(comb), t_pos.is_int, false, norm_comb)) continue;
                Term* comb_lit = halfspace_to_term(th, norm_comb.lhs, norm_comb.rhs, norm_comb.is_int);

                // Probe 2a: combined linear bound alone (discovers global invariants like A >= B, 2A+C >= 0)
                if (probe_and_accept(std::vector<Term*>{comb_lit})) return;

                // Probe 2b: stationary bounds + combined linear bound (discovers phased invariants like A >= 5000 => B <= A)
                if (!stationary.empty()) {
                    std::vector<Term*> with_stat = stationary;
                    with_stat.push_back(comb_lit);
                    if (probe_and_accept(std::move(with_stat))) return;
                }
            }
        }

        // 3. Fallback: probe dropping individual drifting bounds (when <= 3 drifting bounds).
        //    Use the widest observed RHS `max(v0, v2)` first to generalize over all drifted points at once!
        if (all_drift.size() >= 2 && all_drift.size() <= 3) {
            for (size_t drop_li : all_drift) {
                std::vector<Term*> cand_wide = stationary;
                std::vector<Term*> cand_cur = stationary;
                bool differs = false;
                for (size_t keep_li : all_drift) {
                    if (keep_li == drop_li) continue;
                    const auto& tpl = bucket.template_lits[lin_to_tpl[keep_li]];
                    Rational wide_rhs = (v0[keep_li] > v2[keep_li]) ? v0[keep_li] : v2[keep_li];
                    if (wide_rhs != v2[keep_li]) differs = true;
                    cand_wide.push_back(halfspace_to_term(th, tpl.lhs, wide_rhs, tpl.is_int));
                    cand_cur.push_back(halfspace_to_term(th, tpl.lhs, v2[keep_li], tpl.is_int));
                }
                if (probe_and_accept(std::move(cand_wide))) return;
                if (differs && probe_and_accept(std::move(cand_cur))) return;
            }
        }
    };

    // =========================================================================
    // Global Guidance Verification, Refinement, Project Phase-Leap & May-POBs
    // =========================================================================
    auto run_global_guidance = [&](uint32_t rel_id,
                                   uint32_t body_lvl,
                                   uint32_t learned_lvl,
                                   const std::vector<GuidanceCandidate>& candidates,
                                   const std::string& triggered_key,
                                   std::span<Term* const> bad_cube_lits,
                                   std::span<Term* const> bad_model_vals,
                                   uint8_t source_conj_gen = 0) -> bool {
        if (candidates.empty() || !gg_budget_ok()) return false;
        if (timeout && timeout->is_termination_requested()) return false;
        const uint8_t tier = gg_rel_tier(rel_id);
        if (tier >= 3) return false;
        const uint32_t max_cands_here = (tier == 0) ? 10u : ((tier == 1) ? 4u : 2u);
        const uint32_t max_refine_here = (tier == 0) ? 3u : ((tier == 1) ? 2u : 1u);
        const uint8_t max_prio_here = (tier == 0) ? 3u : ((tier == 1) ? 1u : 0u);
        const uint32_t max_leap_depth = (tier == 0) ? 1u : 0u;
        const bool allow_may_pob_tier =
            compact_linear && (tier == 0) && (source_conj_gen < 2);

        const auto gg_t0 = std::chrono::steady_clock::now();
        struct GgTimerGuard {
            std::chrono::steady_clock::time_point t0;
            int64_t& acc;
            ~GgTimerGuard() {
                acc += std::chrono::duration_cast<std::chrono::microseconds>(
                           std::chrono::steady_clock::now() - t0)
                           .count();
            }
        } gg_timer{gg_t0, gg_elapsed_us};

        auto charge_rel_check = [&](uint32_t r) {
            ++gg_verifications;
            gg_clause_checks += std::max<uint64_t>(1u, prop.head_clauses(r).size());
        };

        // Helper: cascade-probe coordinate non-negativity (`v >= 0`, i.e., `not(v <= -1)`) at
        // INF_LEVEL once per compact Tier-0 linear relation (captures chains like `A>=0 => B>=0 => C>=0 => D>=0`).
        auto try_seed_nonneg_once = [&]() -> bool {
            if (!prob_is_linear || tier != 0 || rel_nonneg_seeded[rel_id] || !gg_budget_ok()) {
                return false;
            }
            rel_nonneg_seeded[rel_id] = true;
            const auto& cparams = prob.rels[rel_id].canonical_params;
            Sort* i2[2] = {th.int_sort(), th.int_sort()};
            FunctionSymbol* leq_i = th.get_function(smtlib::LEQ, i2);
            Term* neg_one = th.constant(Rational::mone(), th.int_sort());
            std::vector<Term*> neg_probes;
            for (TermVariable* p : cparams) {
                if (p->sort()->real_sort()->is_int_sort() && neg_probes.size() < 6) {
                    neg_probes.push_back(th.term(leq_i, p, neg_one));
                }
            }
            if (neg_probes.empty()) return false;
            bool seeded_any = false;
            std::vector<bool> done(neg_probes.size(), false);
            for (uint32_t pass = 0; pass < neg_probes.size() && gg_budget_ok(); ++pass) {
                bool learned_any = false;
                for (size_t pi = 0; pi < neg_probes.size() && gg_budget_ok(); ++pi) {
                    if (done[pi]) continue;
                    if (timeout && timeout->is_termination_requested()) break;
                    Term* one[1] = {neg_probes[pi]};
                    if (prop.is_blocked_in_frame(rel_id, ChcPropSolver::INF_LEVEL, one) == LBool::UNSAT) {
                        done[pi] = true;
                        continue;
                    }
                    charge_rel_check(rel_id);
                    PropCheckResult nr = prop.check_rel_transition(
                        rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                    if (nr.status == LBool::UNSAT) {
                        done[pi] = true;
                        if (add_lemma_up_to(rel_id, ChcPropSolver::INF_LEVEL,
                                            simplify_chc_term(th, th.mk_not(neg_probes[pi])))) {
                            ++gg_lemmas_absorbed;
                            learned_any = true;
                            seeded_any = true;
                        }
                    }
                }
                if (!learned_any) break;
            }
            return seeded_any;
        };

        // Eagerly seed non-negativity ONLY if `bad_cube_lits` explicitly involves a small negative-RHS
        // positive-sum bound (e.g., `D <= -1` or `A+B+C+D <= -2`); otherwise defer until needed!
        if (prob_is_linear && tier == 0 && !rel_nonneg_seeded[rel_id] && !bad_cube_lits.empty()) {
            std::vector<NormAtom> bnas;
            if (decompose_cube_atoms(bad_cube_lits, bnas)) {
                bool wants_nonneg = false;
                for (const NormAtom& na : bnas) {
                    if (na.kind == GuideAtomKind::LinLeq && na.is_int &&
                        na.rhs.signum() < 0 && na.rhs >= Rational::value_of(-64)) {
                        bool all_pos = true;
                        for (const auto& se : na.lhs.summands()) {
                            if (se.value.signum() <= 0) { all_pos = false; break; }
                        }
                        if (all_pos) { wants_nonneg = true; break; }
                    }
                }
                if (wants_nonneg) (void)try_seed_nonneg_once();
            }
        }

        auto make_cand_key = [](const std::vector<Term*>& lits, uint32_t plvl) -> std::string {
            std::vector<uint32_t> ids;
            ids.reserve(lits.size());
            for (Term* t : lits) {
                if (t) ids.push_back(t->id());
            }
            std::sort(ids.begin(), ids.end());
            ids.erase(std::unique(ids.begin(), ids.end()), ids.end());
            std::ostringstream oss;
            oss << plvl << ":";
            for (uint32_t id : ids) oss << id << ",";
            return oss.str();
        };

        auto shrink_and_absorb = [&](uint32_t target_rel,
                                     uint32_t probe_lvl,
                                     const std::vector<Term*>& cand,
                                     const PropCheckResult& pr) -> bool {
            std::vector<Term*> cur;
            cur.reserve(pr.core_indices.size());
            for (size_t idx : pr.core_indices) {
                if (idx < cand.size()) cur.push_back(cand[idx]);
            }
            uint32_t cur_lvl = pr.block_level;
            // Split linear equalities `lhs = rhs` in `cur` into `{lhs <= rhs, lhs >= rhs}`
            // per-element without ever dropping any other literal, and re-verify `expanded`
            // before replacing `cur`.
            if (cur.size() <= 4) {
                std::vector<Term*> expanded;
                expanded.reserve(cur.size() * 2);
                bool split_any = false;
                for (Term* lit : cur) {
                    if (!lit) continue;
                    std::vector<NormAtom> one;
                    if (decompose_cube_atoms(std::span<Term* const>(&lit, 1), one) &&
                        one.size() == 1 && one[0].kind == GuideAtomKind::LinEq &&
                        one[0].lhs.num_summands() <= 2) {
                        NormAtom le_a = one[0];
                        le_a.kind = GuideAtomKind::LinLeq;
                        NormAtom ge_a = one[0];
                        ge_a.kind = GuideAtomKind::LinLeq;
                        ge_a.lhs.negate();
                        ge_a.rhs = ge_a.rhs.negate();
                        Term* t1 = norm_atom_to_term(th, le_a);
                        Term* t2 = norm_atom_to_term(th, ge_a);
                        if (t1 && t2) {
                            expanded.push_back(t1);
                            expanded.push_back(t2);
                            split_any = true;
                            continue;
                        }
                    }
                    expanded.push_back(lit);
                }
                if (split_any && !expanded.empty()) {
                    PropCheckResult chk = prop.check_rel_transition(
                        target_rel, probe_lvl, expanded, /*use_self_inductive=*/true);
                    if (chk.status == LBool::UNSAT) {
                        cur.clear();
                        cur.reserve(chk.core_indices.size());
                        for (size_t idx : chk.core_indices) {
                            if (idx < expanded.size()) cur.push_back(expanded[idx]);
                        }
                        cur_lvl = chk.block_level;
                    }
                }
            }
            for (size_t i = 0; i < cur.size();) {
                if (timeout && timeout->is_termination_requested()) break;
                std::vector<Term*> sub;
                sub.reserve(cur.size() - 1);
                for (size_t j = 0; j < cur.size(); ++j) {
                    if (j != i) sub.push_back(cur[j]);
                }
                PropCheckResult sr = prop.check_rel_transition(
                    target_rel, probe_lvl, sub, /*use_self_inductive=*/true);
                if (sr.status == LBool::UNSAT) {
                    std::vector<Term*> shrunk;
                    shrunk.reserve(sr.core_indices.size());
                    for (size_t idx : sr.core_indices) {
                        if (idx < sub.size()) shrunk.push_back(sub[idx]);
                    }
                    cur = std::move(shrunk);
                    cur_lvl = sr.block_level;
                } else {
                    ++i;
                }
            }
            uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL ||
                                probe_lvl == ChcPropSolver::INF_LEVEL)
                                   ? ChcPropSolver::INF_LEVEL
                                   : std::max<uint32_t>(cur_lvl, probe_lvl + 1);
            // Reject tautological/contradictory cubes and lemmas already implied by F[eff_lvl]!
            if (!cur.empty() &&
                prop.is_blocked_in_frame(target_rel, eff_lvl, cur) == LBool::UNSAT) {
                return false;
            }
            Term* wlem = simplify_chc_term(th, th.mk_not(mk_conj(th, cur)));
            if (add_lemma_up_to(target_rel, eff_lvl, wlem)) {
                ++gg_lemmas_absorbed;
                return true;
            }
            return false;
        };

        // Cycle-free cross-relation CTG propagation across linear AND multi-body nonlinear clauses!
        std::unordered_set<uint32_t> active_rels;
        std::function<bool(uint32_t, const std::vector<Term*>&, uint32_t, uint32_t, PropCheckResult&)>
            probe_cross_rel = [&](uint32_t cur_rel,
                                  const std::vector<Term*>& cur_cand,
                                  uint32_t probe_lvl,
                                  uint32_t hop_depth,
                                  PropCheckResult& out_pr) -> bool {
            active_rels.insert(cur_rel);
            bool ok = false;
            for (uint32_t tries = 0; tries < 2; ++tries) {
                if (timeout && timeout->is_termination_requested()) break;
                if (!gg_budget_ok()) break;
                charge_rel_check(cur_rel);
                out_pr = prop.check_rel_transition(
                    cur_rel, probe_lvl, cur_cand, /*use_self_inductive=*/true);
                if (out_pr.status == LBool::UNSAT) {
                    ok = true;
                    break;
                }
                if (out_pr.status != LBool::SAT || hop_depth == 0) break;
                const HornClause& sc = prob.clauses[out_pr.sat_clause_id];
                if (sc.body.empty()) break;

                // Extract ALL body-slot MBP projections FIRST while `cur_rel`'s SAT model is active!
                const size_t nslots = std::min<size_t>(sc.body.size(), 4u);
                std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
                Term* cur_conj = mk_conj(th, cur_cand);
                std::vector<std::pair<uint32_t, std::vector<Term*>>> upstream_slots;
                std::vector<std::vector<Term*>> self_slots;
                for (size_t bi = 0; bi < nslots; ++bi) {
                    uint32_t b_rel = sc.body[bi].rel_id;
                    mbp::EvalFn pev = prop.make_rel_model_eval(
                        cur_rel, out_pr.sat_clause_local_idx, static_cast<int>(bi));
                    Term* up_cube = project_clause_slot_mbp(
                        sc, bi, probe_lvl, cur_conj, all_may, {}, pev);
                    std::vector<Term*> up_lits;
                    flatten_conjunction(up_cube, up_lits);
                    if (up_lits.empty() || up_lits.size() > 8) continue;
                    if (b_rel == cur_rel) {
                        self_slots.push_back(std::move(up_lits));
                    } else if (!active_rels.count(b_rel) && gg_rel_tier(b_rel) < 3 &&
                               rel_has_body_clause[b_rel]) {
                        upstream_slots.emplace_back(b_rel, std::move(up_lits));
                    }
                }

                // Prefer upstream non-self slots first (blocking ANY one slot blocks the multi-body clause!).
                bool helped = false;
                for (const auto& [b_rel, up_lits] : upstream_slots) {
                    if (timeout && timeout->is_termination_requested()) break;
                    if (!gg_budget_ok()) break;
                    PropCheckResult up_pr;
                    if (probe_cross_rel(b_rel, up_lits, probe_lvl, hop_depth - 1, up_pr)) {
                        if (shrink_and_absorb(b_rel, probe_lvl, up_lits, up_pr)) {
                            helped = true;
                            break;
                        }
                    }
                }
                if (helped) continue;

                // If self-loop slot(s) fired on an intermediate relation, check single-literal INF
                // helpers from `pre_ls` & `cur_cand` (plus strict-side splits of `!=` and
                // phase-guard scoping!) so sequential loops like `FUN -> SAD -> WEE` close cleanly!
                std::vector<Term*> up_helpers;
                std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_uh;
                auto add_uh = [&](Term* t) {
                    if (t && seen_uh.insert(t).second) up_helpers.push_back(t);
                };
                for (const auto& pre_ls : self_slots) {
                    for (Term* pl : pre_ls) add_uh(pl);
                }
                {
                    std::vector<NormAtom> cnas;
                    if (decompose_cube_atoms(cur_cand, cnas)) {
                        for (const NormAtom& na : cnas) {
                            if (na.kind == GuideAtomKind::LinLeq && na.is_int) {
                                // Also try tightened strict bound `lhs <= rhs - 1` (e.g. `a >= c /\ a != c` -> `a >= c + 1`!)
                                NormAtom strict_na = na;
                                strict_na.rhs = strict_na.rhs.sub(Rational::one());
                                if (Term* st = norm_atom_to_term(th, strict_na)) add_uh(st);
                            } else if (na.kind == GuideAtomKind::LinNeq && na.is_int) {
                                NormAtom lt_a = na;
                                lt_a.kind = GuideAtomKind::LinLeq;
                                lt_a.rhs = lt_a.rhs.sub(Rational::one());
                                if (Term* t1 = norm_atom_to_term(th, lt_a)) add_uh(t1);
                                NormAtom gt_a = na;
                                gt_a.kind = GuideAtomKind::LinLeq;
                                gt_a.lhs.negate();
                                gt_a.rhs = gt_a.rhs.negate().sub(Rational::one());
                                if (Term* t2 = norm_atom_to_term(th, gt_a)) add_uh(t2);
                            }
                        }
                    }
                }
                for (Term* pl : up_helpers) {
                    if (timeout && timeout->is_termination_requested()) break;
                    if (!gg_budget_ok()) break;
                    if (std::find(cur_cand.begin(), cur_cand.end(), pl) != cur_cand.end()) continue;
                    Term* one[1] = {pl};
                    if (prop.is_blocked_in_frame(cur_rel, ChcPropSolver::INF_LEVEL, one) == LBool::UNSAT) {
                        continue;
                    }
                    charge_rel_check(cur_rel);
                    PropCheckResult hr = prop.check_rel_transition(
                        cur_rel, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                    if (hr.status == LBool::UNSAT) {
                        if (add_lemma_up_to(cur_rel, ChcPropSolver::INF_LEVEL,
                                            simplify_chc_term(th, th.mk_not(pl)))) {
                            ++gg_lemmas_absorbed;
                            helped = true;
                        }
                    }
                }
                if (helped) continue;
                // Also try scoping `cur_cand` with a non-contradictory phase guard of `cur_rel` at INF_LEVEL!
                if (!self_slots.empty() && cur_cand.size() <= 4 && gg_budget_ok()) {
                    uint32_t g_tried = 0;
                    for (Term* pg : guide.phase_guards(cur_rel)) {
                        if (g_tried >= 4 || !gg_budget_ok()) break;
                        if (std::find(cur_cand.begin(), cur_cand.end(), pg) != cur_cand.end()) continue;
                        std::vector<Term*> ext = cur_cand;
                        ext.push_back(pg);
                        if (prop.is_blocked_in_frame(cur_rel, ChcPropSolver::INF_LEVEL, ext) == LBool::UNSAT) {
                            continue;
                        }
                        ++g_tried;
                        charge_rel_check(cur_rel);
                        PropCheckResult gr = prop.check_rel_transition(
                            cur_rel, ChcPropSolver::INF_LEVEL, ext, /*use_self_inductive=*/true);
                        if (gr.status == LBool::UNSAT &&
                            shrink_and_absorb(cur_rel, ChcPropSolver::INF_LEVEL, ext, gr)) {
                            helped = true;
                            break;
                        }
                    }
                }
                if (helped) continue;
                break;
            }
            active_rels.erase(cur_rel);
            return ok;
        };

        // Try verifying a single candidate cube at `probe_lvl` with bounded CEG refinement:
        //  (1) Init counterexample separation (phase guards + variable bounds)
        //  (2) Upstream multi-body cross-relation CTG propagation
        //  (3) Self-loop single-literal INF helpers + 2-clause mutual inductiveness +
        //      GSpacer Phase-Leap `Project` (backward 3..4-step self-loop unroll -> ConvexClosure -> recurse!)
        std::function<bool(const std::vector<Term*>&, uint32_t, bool&, std::vector<Term*>&, uint32_t)>
            verify_cand_at_level = [&](const std::vector<Term*>& init_cand,
                                       uint32_t probe_lvl,
                                       bool& out_passed_init,
                                       std::vector<Term*>& out_best_init_safe,
                                       uint32_t leap_depth) -> bool {
            out_passed_init = false;
            std::string ck = make_cand_key(init_cand, probe_lvl);
            auto& fcache = gg_failed_cache[rel_id];
            if (auto it = fcache.find(ck); it != fcache.end() &&
                res.lemmas_learned < it->second + 2u) {
                return false;
            }

            // Skip if already blocked at probe_lvl (or INF_LEVEL).
            uint32_t check_lvl = (probe_lvl == ChcPropSolver::INF_LEVEL)
                                     ? ChcPropSolver::INF_LEVEL
                                     : (probe_lvl + 1);
            uint32_t already_lvl = 0;
            if (prop.is_blocked_in_frame(rel_id, check_lvl, init_cand, &already_lvl) == LBool::UNSAT &&
                (already_lvl == ChcPropSolver::INF_LEVEL ||
                 (check_lvl != ChcPropSolver::INF_LEVEL && already_lvl >= check_lvl))) {
                return false;
            }

            std::vector<Term*> cur = init_cand;
            for (uint32_t refine_iter = 0; refine_iter < max_refine_here; ++refine_iter) {
                if (timeout && timeout->is_termination_requested()) return false;
                if (!gg_budget_ok()) return false;
                charge_rel_check(rel_id);

                PropCheckResult pr = prop.check_rel_transition(
                    rel_id, probe_lvl, cur, /*use_self_inductive=*/true);
                if (pr.status == LBool::UNSAT) {
                    if (shrink_and_absorb(rel_id, probe_lvl, cur, pr)) return true;
                    return false;
                }
                if (pr.status != LBool::SAT) return false;

                const HornClause& sc = prob.clauses[pr.sat_clause_id];

                // Case A: Refuted by a BASE FACT clause -> refine using Init counterexample separation!
                if (sc.body.empty()) {
                    std::vector<Term*> init_vals;
                    if (!prop.eval_rel_head_ground(rel_id, pr.sat_clause_local_idx, init_vals)) {
                        break;
                    }
                    auto seps = guide.refine_against_init(
                        rel_id, cur, init_vals, bad_model_vals, bad_cube_lits);
                    if (seps.empty()) break;

                    const std::vector<Term*> base_cur = cur;
                    std::vector<Term*> next_cur;
                    bool adopted_next = false;
                    for (Term* sep : seps) {
                        if (timeout && timeout->is_termination_requested()) return false;
                        if (!gg_budget_ok()) return false;
                        std::vector<Term*> ext = base_cur;
                        ext.push_back(sep);
                        if (prop.is_blocked_in_frame(rel_id, check_lvl, ext) == LBool::UNSAT) {
                            continue;
                        }
                        charge_rel_check(rel_id);
                        PropCheckResult er = prop.check_rel_transition(
                            rel_id, probe_lvl, ext, /*use_self_inductive=*/true);
                        if (er.status == LBool::UNSAT) {
                            if (shrink_and_absorb(rel_id, probe_lvl, ext, er)) return true;
                            continue;
                        }
                        if (er.status == LBool::SAT && !adopted_next &&
                            !prob.clauses[er.sat_clause_id].body.empty()) {
                            // Separator eliminated the base-fact counterexample! Keep for Trans refinement.
                            next_cur = std::move(ext);
                            out_passed_init = true;
                            out_best_init_safe = next_cur;
                            adopted_next = true;
                        }
                    }
                    if (!adopted_next) break;
                    cur = std::move(next_cur);
                    continue;
                }

                // Fact clauses were checked first by ChcPropSolver, so reaching here means `cur` passed Init!
                out_passed_init = true;
                if (out_best_init_safe.empty()) out_best_init_safe = cur;

                // Extract head-state ground values AND all body-slot projections while
                // `rel_id`'s SAT model is active (handles linear & nonlinear clauses!).
                std::vector<Term*> self_head_mvals;
                (void)prop.eval_rel_head_ground(rel_id, pr.sat_clause_local_idx, self_head_mvals);
                const size_t nslots = std::min<size_t>(sc.body.size(), 4u);
                std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
                Term* cur_conj = mk_conj(th, cur);
                std::vector<std::pair<uint32_t, std::vector<Term*>>> upstream_slots;
                std::vector<std::pair<size_t, std::vector<Term*>>> self_slots;
                std::vector<Term*> first_self_mvals;
                for (size_t bi = 0; bi < nslots; ++bi) {
                    mbp::EvalFn pev = prop.make_rel_model_eval(
                        rel_id, pr.sat_clause_local_idx, static_cast<int>(bi));
                    Term* pre_cube = project_clause_slot_mbp(
                        sc, bi, probe_lvl, cur_conj, all_may, {}, pev);
                    std::vector<Term*> pre_ls;
                    flatten_conjunction(pre_cube, pre_ls);
                    if (pre_ls.empty() || pre_ls.size() > 8) continue;
                    if (sc.body[bi].rel_id == rel_id) {
                        if (first_self_mvals.empty()) {
                            first_self_mvals = extract_rel_model_vals(prob, rel_id, pev);
                        }
                        self_slots.emplace_back(bi, std::move(pre_ls));
                    } else if (gg_rel_tier(sc.body[bi].rel_id) < 3 &&
                               rel_has_body_clause[sc.body[bi].rel_id]) {
                        upstream_slots.emplace_back(sc.body[bi].rel_id, std::move(pre_ls));
                    }
                }

                // Case B: Upstream relation slot(s) (linear chain OR nonlinear helper call) -> cross-rel CTG!
                if (!upstream_slots.empty()) {
                    bool blocked_upstream = false;
                    for (const auto& [b_rel, up_lits] : upstream_slots) {
                        if (timeout && timeout->is_termination_requested()) return false;
                        if (!gg_budget_ok()) break;
                        PropCheckResult up_pr;
                        if (probe_cross_rel(b_rel, up_lits, probe_lvl, 6, up_pr)) {
                            if (shrink_and_absorb(b_rel, probe_lvl, up_lits, up_pr)) {
                                blocked_upstream = true;
                                break;
                            }
                        }
                    }
                    if (blocked_upstream) continue; // Retry `cur` immediately with new upstream lemma!
                    if (self_slots.empty()) break;
                }

                // Case C: Self-loop counterexample(s) -> extract predecessor cube `pre_lits`!
                if (self_slots.empty()) break;
                const std::vector<Term*>& pre_lits = self_slots[0].second;

                // C0 (Phase-Guard Scoping): If `cur` passed Init and failed a self-loop in ONE
                //     phase branch (e.g. `c < a` in s_split_54 failing at head `a' = 8001`, or `c != 400`
                //     in s_split_02 failing at head `a' = 201`), try scoping `cur` with a non-contradictory
                //     transition phase guard `pg` that is FALSE on the failing HEAD state `self_head_mvals`!
                if (tier == 0 && cur.size() <= 4 && !self_head_mvals.empty() && gg_budget_ok()) {
                    const auto& cparams = prob.rels[rel_id].canonical_params;
                    std::unordered_map<TermVariable*, Term*> smap;
                    smap.reserve(cparams.size() * 2 + 1);
                    for (size_t i = 0; i < cparams.size() && i < self_head_mvals.size(); ++i) {
                        if (self_head_mvals[i]) smap[cparams[i]] = self_head_mvals[i];
                    }
                    if (!smap.empty()) {
                        uint32_t g_tried = 0;
                        bool scoped_ok = false;
                        for (Term* pg : guide.phase_guards(rel_id)) {
                            if (g_tried >= 6 || !gg_budget_ok()) break;
                            if (timeout && timeout->is_termination_requested()) return false;
                            if (std::find(cur.begin(), cur.end(), pg) != cur.end()) continue;
                            std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> gmemo;
                            Term* ev_head = eval_term_at_ground(th, pg, smap, gmemo);
                            if (ev_head != th.false_term()) continue;
                            std::vector<Term*> ext = cur;
                            ext.push_back(pg);
                            // Never emit tautologies or already-implied scoped cubes!
                            if (prop.is_blocked_in_frame(rel_id, check_lvl, ext) == LBool::UNSAT) {
                                continue;
                            }
                            ++g_tried;
                            charge_rel_check(rel_id);
                            PropCheckResult gr = prop.check_rel_transition(
                                rel_id, probe_lvl, ext, /*use_self_inductive=*/true);
                            if (gr.status == LBool::UNSAT) {
                                if (shrink_and_absorb(rel_id, probe_lvl, ext, gr)) {
                                    scoped_ok = true;
                                    break;
                                }
                            }
                        }
                        if (scoped_ok) continue; // Learned phase-scoped invariant -> retry `cur`!
                    }
                }

                // C1: Check if any single literal of `pre_lits` (or a 1-step FM/transitivity
                //     consequence of two linear literals in `pre_lits`) is self-inductive at INF_LEVEL!
                std::vector<Term*> helper_cands = pre_lits;
                if (tier == 0 && pre_lits.size() >= 2 && pre_lits.size() <= 5) {
                    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_h(
                        helper_cands.begin(), helper_cands.end());
                    std::vector<NormAtom> pnas;
                    if (decompose_cube_atoms(pre_lits, pnas)) {
                        for (size_t i = 0; i < pnas.size(); ++i) {
                            if (pnas[i].kind != GuideAtomKind::LinLeq && pnas[i].kind != GuideAtomKind::LinLt) continue;
                            for (size_t j = i + 1; j < pnas.size(); ++j) {
                                if (pnas[j].kind != GuideAtomKind::LinLeq && pnas[j].kind != GuideAtomKind::LinLt) continue;
                                if (pnas[i].is_int != pnas[j].is_int) continue;
                                for (const auto& se : pnas[i].lhs.summands()) {
                                    const Rational* cj = pnas[j].lhs.summands().find_ptr(se.key);
                                    if (!cj || se.value.signum() == cj->signum()) continue;
                                    Rational wi = cj->abs();
                                    Rational wj = se.value.abs();
                                    SMTAffineTerm comb = pnas[i].lhs;
                                    comb.mul(wi);
                                    comb.add(wj, pnas[j].lhs);
                                    if (comb.is_constant() || comb.num_summands() > 2) continue;
                                    Rational crhs = wi.mul(pnas[i].rhs).add(wj.mul(pnas[j].rhs));
                                    comb.set_constant(crhs.negate());
                                    bool is_strict = (pnas[i].kind == GuideAtomKind::LinLt ||
                                                      pnas[j].kind == GuideAtomKind::LinLt);
                                    GuideAtomKind ck_k = (!pnas[i].is_int && is_strict)
                                                             ? GuideAtomKind::LinLt
                                                             : GuideAtomKind::LinLeq;
                                    NormAtom cna;
                                    if (normalize_linear_atom(std::move(comb), ck_k, pnas[i].is_int, false, cna)) {
                                        if (Term* ct = norm_atom_to_term(th, cna);
                                            ct && seen_h.insert(ct).second) {
                                            helper_cands.push_back(ct);
                                        }
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
                bool learned_helper = false;
                for (Term* pl : helper_cands) {
                    if (timeout && timeout->is_termination_requested()) return false;
                    if (!gg_budget_ok()) break;
                    if (std::find(cur.begin(), cur.end(), pl) != cur.end()) continue;
                    Term* one[1] = {pl};
                    if (prop.is_blocked_in_frame(rel_id, ChcPropSolver::INF_LEVEL, one) == LBool::UNSAT) {
                        continue;
                    }
                    charge_rel_check(rel_id);
                    PropCheckResult hr = prop.check_rel_transition(
                        rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                    if (hr.status == LBool::UNSAT) {
                        Term* hlem = simplify_chc_term(th, th.mk_not(pl));
                        if (add_lemma_up_to(rel_id, ChcPropSolver::INF_LEVEL, hlem)) {
                            ++gg_lemmas_absorbed;
                            learned_helper = true;
                        }
                    }
                }
                if (learned_helper) continue;

                // C2: 2-clause Mutual Inductiveness check `not(cur \/ pre_cube)`!
                if (tier == 0 && cur.size() <= 4 && pre_lits.size() <= 4 && gg_budget_ok()) {
                    Term* disj_bad = simplify_chc_term(
                        th, th.mk_or(mk_conj(th, cur), mk_conj(th, pre_lits)));
                    if (disj_bad && disj_bad != th.true_term() && disj_bad != th.false_term()) {
                        Term* one_disj[1] = {disj_bad};
                        charge_rel_check(rel_id);
                        PropCheckResult mr = prop.check_rel_transition(
                            rel_id, probe_lvl, one_disj, /*use_self_inductive=*/true);
                        if (mr.status == LBool::UNSAT) {
                            uint32_t eff_lvl = (mr.block_level == ChcPropSolver::INF_LEVEL ||
                                                probe_lvl == ChcPropSolver::INF_LEVEL)
                                                   ? ChcPropSolver::INF_LEVEL
                                                   : std::max<uint32_t>(mr.block_level, probe_lvl + 1);
                            bool a1 = add_lemma_up_to(rel_id, eff_lvl,
                                                      simplify_chc_term(th, th.mk_not(mk_conj(th, cur))));
                            bool a2 = add_lemma_up_to(rel_id, eff_lvl,
                                                      simplify_chc_term(th, th.mk_not(mk_conj(th, pre_lits))));
                            if (a1 || a2) {
                                ++gg_lemmas_absorbed;
                                return true;
                            }
                        }
                    }
                }

                // C3 (True GSpacer Phase-Leap `Project` Rule):
                // When `cur` passed Init and failed a self-loop with predecessor `pre_1`, unroll
                // up to 3 additional backward MBP steps `pre_1 -> pre_2 -> pre_3 -> pre_4` along
                // the failing self-loop, cluster them via exact ConvexClosure + Project, and prove
                // the earlier-phase invariant recursively (`leap_depth < max_leap_depth`)!
                if (leap_depth < max_leap_depth && sc.body.size() <= 2 &&
                    pre_lits.size() <= 6 && gg_budget_ok()) {
                    LemmaCluster leap_cl;
                    leap_cl.rel_id = rel_id;
                    leap_cl.source = ClusterSource::Pob;
                    std::string leap_sig;
                    bool leap_absorbed = false;

                    auto record_leap_step = [&](const std::vector<Term*>& step_lits,
                                                std::span<Term* const> step_mvals) -> bool {
                        std::vector<NormAtom> nas;
                        if (!decompose_cube_atoms(step_lits, nas) || nas.empty() || nas.size() > 8) {
                            return false;
                        }
                        std::vector<size_t> lin_idx;
                        std::vector<Rational> rhs_v;
                        std::string sig;
                        for (size_t i = 0; i < nas.size(); ++i) {
                            sig += nas[i].lhs_key;
                            sig += "|";
                            if (nas[i].is_linear()) {
                                lin_idx.push_back(i);
                                rhs_v.push_back(nas[i].rhs);
                            }
                        }
                        if (lin_idx.empty()) return false;
                        if (leap_cl.template_atoms.empty()) {
                            leap_sig = sig;
                            leap_cl.template_atoms = std::move(nas);
                            leap_cl.linear_indices = std::move(lin_idx);
                        } else if (sig != leap_sig) {
                            return false;
                        }
                        for (const auto& ob : leap_cl.obs) {
                            if (ob.rhs_vec == rhs_v) return false;
                        }
                        ClusterObservation ob;
                        ob.level = probe_lvl;
                        ob.rhs_vec = std::move(rhs_v);
                        ob.model_point = guide.extract_model_point(rel_id, step_mvals);
                        ob.orig_pob_lits = step_lits;
                        leap_cl.obs.push_back(std::move(ob));
                        return true;
                    };

                    std::vector<Term*> step_cur = pre_lits;
                    std::vector<Term*> last_step_mvals = first_self_mvals;
                    (void)record_leap_step(step_cur, last_step_mvals);

                    for (uint32_t unroll = 0; unroll < 3 && gg_budget_ok(); ++unroll) {
                        if (timeout && timeout->is_termination_requested()) return false;
                        charge_rel_check(rel_id);
                        PropCheckResult ur = prop.check_rel_transition(
                            rel_id, probe_lvl, step_cur, /*use_self_inductive=*/true);
                        if (ur.status == LBool::UNSAT) {
                            if (shrink_and_absorb(rel_id, probe_lvl, step_cur, ur)) {
                                leap_absorbed = true;
                            }
                            break;
                        }
                        if (ur.status != LBool::SAT) break;
                        const HornClause& usc = prob.clauses[ur.sat_clause_id];
                        if (usc.body.empty()) break; // Reached base fact: stop phase leap!
                        size_t self_bi = usc.body.size();
                        for (size_t bi = 0; bi < usc.body.size(); ++bi) {
                            if (usc.body[bi].rel_id == rel_id) { self_bi = bi; break; }
                        }
                        if (self_bi >= usc.body.size()) break;

                        mbp::EvalFn uev = prop.make_rel_model_eval(
                            rel_id, ur.sat_clause_local_idx, static_cast<int>(self_bi));
                        std::vector<int8_t> umay(usc.body.size(), ChcPropSolver::SLOT_MAY);
                        Term* next_cube = project_clause_slot_mbp(
                            usc, self_bi, probe_lvl, mk_conj(th, step_cur), umay, {}, uev);
                        std::vector<Term*> next_lits;
                        flatten_conjunction(next_cube, next_lits);
                        if (next_lits.empty() || next_lits.size() > 6) break;
                        last_step_mvals = extract_rel_model_vals(prob, rel_id, uev);
                        if (!record_leap_step(next_lits, last_step_mvals)) break;
                        step_cur = std::move(next_lits);
                    }

                    if (!leap_absorbed && leap_cl.obs.size() >= 3 && gg_budget_ok()) {
                        auto leap_cands = guide.synthesize_subsume_candidates(leap_cl);
                        auto leap_proj = guide.synthesize_project_pobs(rel_id, step_cur, last_step_mvals);
                        for (auto& pc : leap_proj) leap_cands.push_back(std::move(pc));
                        std::stable_sort(leap_cands.begin(), leap_cands.end(),
                                         [](const GuidanceCandidate& a, const GuidanceCandidate& b) {
                                             return a.priority < b.priority;
                                         });
                        uint32_t leap_tried = 0;
                        for (const GuidanceCandidate& lc : leap_cands) {
                            if (leap_tried >= 4 || !gg_budget_ok()) break;
                            if (lc.priority > 1) continue;
                            if (timeout && timeout->is_termination_requested()) return false;
                            ++leap_tried;
                            bool l_init = false;
                            std::vector<Term*> l_safe;
                            if (verify_cand_at_level(lc.cube_lits, probe_lvl, l_init, l_safe, leap_depth + 1)) {
                                leap_absorbed = true;
                                break;
                            }
                        }
                    }
                    if (leap_absorbed) continue; // Earlier-phase invariant learned -> retry `cur`!
                }

                // C4: If probing at finite level `body_lvl >= 1`, try blocking `pre_lits` at `body_lvl - 1`!
                if (tier == 0 && probe_lvl != ChcPropSolver::INF_LEVEL && probe_lvl >= 1 &&
                    gg_budget_ok()) {
                    charge_rel_check(rel_id);
                    PropCheckResult br = prop.check_rel_transition(
                        rel_id, probe_lvl - 1, pre_lits, /*use_self_inductive=*/true);
                    if (br.status == LBool::UNSAT) {
                        if (shrink_and_absorb(rel_id, probe_lvl - 1, pre_lits, br)) {
                            continue;
                        }
                    }
                }
                break;
            }

            if (fcache.size() < 256) fcache[ck] = res.lemmas_learned;
            return false;
        };

        auto enqueue_may_pob = [&](const std::vector<Term*>& spawn_vec, uint32_t spawn_lvl,
                                   const std::vector<TermVariable*>& svars = {}) {
            if (!allow_may_pob_tier || active_pobs_ptr == nullptr || active_pq_ptr == nullptr ||
                active_total_pobs_ptr == nullptr ||
                gg_may_pobs_spawned >= cfg.gg_max_may_pobs ||
                *active_total_pobs_ptr >= cfg.max_pobs || spawn_vec.empty()) {
                return;
            }
            Term* spawn_cube = simplify_chc_term(th, mk_conj(th, spawn_vec));
            if (spawn_cube && spawn_cube != th.true_term() && spawn_cube != th.false_term() &&
                prop.is_blocked_in_frame(rel_id, spawn_lvl, spawn_vec) != LBool::UNSAT) {
                uint32_t mpid = static_cast<uint32_t>(active_pobs_ptr->size());
                std::vector<Term*> mvals(bad_model_vals.begin(), bad_model_vals.end());
                Pob mp;
                mp.id = mpid;
                mp.parent_id = UINT32_MAX;
                mp.rel_id = rel_id;
                mp.level = spawn_lvl;
                mp.depth = 1;
                mp.cube = spawn_cube;
                mp.closed = false;
                mp.is_conjecture = true;
                mp.conj_gen = static_cast<uint8_t>(source_conj_gen + 1);
                mp.last_must_rf_epoch = UINT64_MAX;
                mp.model_vals = std::move(mvals);
                mp.blocked_level = 0u;
                mp.in_queue = true;
                mp.expand_bnd_enabled = true;
                mp.concretize_count = 0u;
                mp.split_vars = svars;
                active_pobs_ptr->push_back(std::move(mp));
                active_pq_ptr->push(mpid);
                ++(*active_total_pobs_ptr);
                ++gg_may_pobs_spawned;
            }
        };

        bool any_absorbed = false;
        uint32_t cands_tried = 0;
        const uint32_t primary_probe_lvl =
            (tier == 0 || learned_lvl == ChcPropSolver::INF_LEVEL) ? ChcPropSolver::INF_LEVEL
                                                                   : body_lvl;
        for (const GuidanceCandidate& gc : candidates) {
            if (cands_tried >= max_cands_here || !gg_budget_ok()) break;
            if (gc.priority > max_prio_here) continue;
            if (timeout && timeout->is_termination_requested()) break;
            ++cands_tried;

            bool passed_init = false;
            std::vector<Term*> best_init_safe;
            if (verify_cand_at_level(gc.cube_lits, primary_probe_lvl, passed_init, best_init_safe, 0)) {
                any_absorbed = true;
                if (!triggered_key.empty()) guide.mark_cluster_subsumed(rel_id, triggered_key);
                uint32_t blk_check_lvl = (primary_probe_lvl == ChcPropSolver::INF_LEVEL)
                                             ? ChcPropSolver::INF_LEVEL
                                             : (primary_probe_lvl + 1);
                if (bad_cube_lits.empty() ||
                    prop.is_blocked_in_frame(rel_id, blk_check_lvl, bad_cube_lits) == LBool::UNSAT) {
                    break;
                }
                continue;
            }

            // If INF_LEVEL passed Init but failed Trans, try absorbing at finite `body_lvl` on linear problems.
            if (prob_is_linear && primary_probe_lvl == ChcPropSolver::INF_LEVEL && passed_init &&
                body_lvl >= 1 && body_lvl != ChcPropSolver::INF_LEVEL && gg_budget_ok()) {
                const auto& probe_vec = best_init_safe.empty() ? gc.cube_lits : best_init_safe;
                bool dummy_init = false;
                std::vector<Term*> dummy_safe;
                if (verify_cand_at_level(probe_vec, body_lvl, dummy_init, dummy_safe, 0)) {
                    any_absorbed = true;
                    if (!triggered_key.empty()) guide.mark_cluster_subsumed(rel_id, triggered_key);
                    if (bad_cube_lits.empty() ||
                        prop.is_blocked_in_frame(rel_id, body_lvl + 1, bad_cube_lits) == LBool::UNSAT) {
                        break;
                    }
                    continue;
                }
            }

            // Targeted GSpacer Conjecture / Project May-POB fallback:
            // If a high-priority conjecture passed Init cleanly but needs multi-step backward
            // refinement, enqueue it (and any Init-safe MBP-projected Global POB) as a bounded May-POB!
            if (allow_may_pob_tier && passed_init && gc.allow_may_pob && gc.priority <= 1 &&
                gg_may_pobs_spawned < cfg.gg_max_may_pobs) {
                const auto& spawn_vec = best_init_safe.empty() ? gc.cube_lits : best_init_safe;
                uint32_t spawn_lvl = std::min<uint32_t>(
                    std::max<uint32_t>(1u, active_frontier_N),
                    std::max<uint32_t>(1u, body_lvl + 1));
                enqueue_may_pob(spawn_vec, spawn_lvl, gc.split_vars);

                if (tier == 0 && !bad_model_vals.empty() && gg_budget_ok() &&
                    gg_may_pobs_spawned < cfg.gg_max_may_pobs) {
                    auto proj_pobs = guide.synthesize_project_pobs(
                        rel_id, spawn_vec, bad_model_vals, triggered_key);
                    for (const auto& pp : proj_pobs) {
                        if (gg_may_pobs_spawned >= cfg.gg_max_may_pobs || !gg_budget_ok()) break;
                        charge_rel_check(rel_id);
                        PropCheckResult p_init = prop.check_rel_transition(rel_id, 0, pp.cube_lits, false);
                        if (p_init.status == LBool::UNSAT) {
                            enqueue_may_pob(pp.cube_lits, spawn_lvl);
                            break;
                        }
                    }
                }
            }
        }
        // Deferred non-negativity seeding if standard candidates could not absorb yet!
        if (!any_absorbed && try_seed_nonneg_once()) {
            any_absorbed = true;
        }
        return any_absorbed;
    };

    // Inductive generalization: Proof-based Farkas IUC -> UNSAT-core shrink -> MIC + CTG -> optional IUC/interpolation!
    // Returns (generalized lemma, valid max level).
    std::function<std::pair<Term*, uint32_t>(uint32_t, uint32_t, const std::vector<Term*>&,
                                             const std::vector<size_t>&, uint32_t, uint32_t,
                                             std::span<Term* const>, std::span<Term* const>, bool)>
        generalize_blocked_cube =
            [&](uint32_t rel_id,
                uint32_t body_lvl,
                const std::vector<Term*>& orig_lits,
                const std::vector<size_t>& init_core_indices,
                uint32_t init_block_lvl,
                uint32_t ctg_depth,
                std::span<Term* const> pob_model_vals,
                std::span<Term* const> proof_farkas_lits,
                bool allow_expand_bnd) -> std::pair<Term*, uint32_t> {
        // 0. Fast inductive-literal check at body_lvl == 0: before Init's arbitrary UNSAT core
        //    discards a multi-variable relational literal in favor of a transient loop-bound literal
        //    (e.g. `D >= 2*E` vs `A + B < D`), test whether any single literal in `orig_lits` is
        //    already self-inductive at INF_LEVEL!
        std::vector<Term*> lits;
        uint32_t cur_lvl = (init_block_lvl == 0) ? (body_lvl + 1) : init_block_lvl;
        bool found_single_ind = false;
        if (ctg_depth == 0 && body_lvl == 0 && orig_lits.size() >= 2 && orig_lits.size() <= 6 &&
            init_block_lvl != ChcPropSolver::INF_LEVEL && rel_max_clause_dag[rel_id] <= 256) {
            std::vector<Term*> sorted_single = orig_lits;
            std::stable_sort(sorted_single.begin(), sorted_single.end(),
                             [](const Term* a, const Term* b) {
                                 return a->free_vars().size() > b->free_vars().size();
                             });
            for (Term* sl : sorted_single) {
                if (timeout && timeout->is_termination_requested()) break;
                Term* one[1] = {sl};
                PropCheckResult ir = prop.check_rel_transition(
                    rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                if (ir.status == LBool::UNSAT) {
                    lits = {sl};
                    cur_lvl = ChcPropSolver::INF_LEVEL;
                    found_single_ind = true;
                    break;
                }
            }
        }

        // 1. Otherwise start from the UNSAT core subset of cube literals!
        //    For pure Int/Real relations, split `(= a b)` in the compact core into
        //    `(<= a b) /\ (>= a b)` BEFORE MIC so MIC can drop one side and learn half-spaces
        //    (`x > c` or `x < c`) in a single step instead of enumerating disequalities `x != c`!
        const bool pure_arith_rel = !prob.has_bv() && !prob.has_datatypes() && !prob.has_arrays() &&
                                    (prob.has_ints() || prob.has_reals());
        bool proof_farkas_used = false;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> proof_farkas_set;
        if (!found_single_ind) {
            lits.reserve(init_core_indices.size());
            for (size_t idx : init_core_indices) {
                if (idx < orig_lits.size()) lits.push_back(orig_lits[idx]);
            }
            // 1a. Native Simplex Proof-Based Farkas IUC: test exact Farkas half-spaces extracted
            //     directly from LAAnnotation conflict proofs before running MIC!
            if (pure_arith_rel && !proof_farkas_lits.empty() &&
                !(timeout && timeout->is_termination_requested())) {
                std::vector<Term*> pf_vec;
                pf_vec.reserve(proof_farkas_lits.size());
                for (Term* fl : proof_farkas_lits) {
                    if (fl && proof_farkas_set.insert(fl).second) pf_vec.push_back(fl);
                }
                if (!pf_vec.empty()) {
                    PropCheckResult pfr = prop.check_rel_transition(
                        rel_id, body_lvl, pf_vec, /*use_self_inductive=*/true);
                    if (pfr.status == LBool::UNSAT && !pfr.core_indices.empty()) {
                        uint32_t pf_lvl = (pfr.block_level == 0) ? (body_lvl + 1) : pfr.block_level;
                        bool lvl_ok = (pf_lvl == ChcPropSolver::INF_LEVEL) ||
                                      (cur_lvl != ChcPropSolver::INF_LEVEL && pf_lvl >= cur_lvl);
                        if (lvl_ok || pfr.core_indices.size() <= lits.size()) {
                            std::vector<Term*> shrunk;
                            shrunk.reserve(pfr.core_indices.size());
                            for (size_t idx : pfr.core_indices) {
                                if (idx < pf_vec.size()) shrunk.push_back(pf_vec[idx]);
                            }
                            if (!shrunk.empty()) {
                                lits = std::move(shrunk);
                                // Soundness: a generalized cube `pf_vec` is ONLY proven up to `pf_lvl`,
                                // never inherit `orig_lits`'s higher `cur_lvl`!
                                cur_lvl = pf_lvl;
                                proof_farkas_used = true;
                            }
                        }
                    }
                    // Mixed/multi-clause fallback: append exact proof Farkas half-spaces to `lits`
                    // with lowest drop priority so MIC immediately drops redundant point bounds
                    // while retaining the exact Simplex-derived thresholds/differences!
                    if (!proof_farkas_used && pf_vec.size() <= 8 && lits.size() + pf_vec.size() <= 24) {
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> cur_set(lits.begin(), lits.end());
                        for (Term* fl : pf_vec) {
                            if (cur_set.insert(fl).second) lits.push_back(fl);
                        }
                    }
                }
            }
            if (!proof_farkas_used && pure_arith_rel && lits.size() <= 32) {
                lits = split_arith_equalities_for_mic(th, lits);
            }
            // Order literals so concrete/single-var/large-DAG literals are tried for dropping FIRST,
            // preserving proof-derived Farkas half-spaces and compact relational & DT tester literals!
            if (lits.size() >= 2) {
                auto drop_priority = [&](const Term* t) -> int {
                    if (!t) return 0;
                    const size_t nv = t->free_vars().size();
                    const size_t sz = dag_size(t);
                    int sc = 0;
                    if (proof_farkas_set.count(const_cast<Term*>(t))) sc -= 60;
                    if (nv <= 1) sc += 40;
                    if (t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS) sc += 20;
                    if (t->is_application() && t->as_app()->function()->is_tester()) sc -= 25;
                    sc += static_cast<int>(std::min<size_t>(sz, 32));
                    return sc;
                };
                std::stable_sort(lits.begin(), lits.end(), [&](const Term* a, const Term* b) {
                    return drop_priority(a) > drop_priority(b);
                });
            }
        }
        if (lits.empty()) {
            return {th.false_term(), cur_lvl};
        }

        // 2. MIC + CTG literal dropping with relative-inductiveness checks
        const bool heavy_rel = (rel_max_clause_dag[rel_id] > 256 || prob.rels[rel_id].arity() > 12);
        const uint32_t eff_max_ctgs = heavy_rel ? 1u : (prob.has_datatypes() ? 2u : 3u);
        const uint32_t eff_max_ctg_depth =
            heavy_rel ? std::min<uint32_t>(cfg.max_ctg_depth, 1u) : cfg.max_ctg_depth;
        for (size_t i = 0; !found_single_ind && i < lits.size();) {
            if (timeout && timeout->is_termination_requested()) break;
            std::vector<Term*> cand;
            cand.reserve(lits.size() - 1);
            for (size_t j = 0; j < lits.size(); ++j) {
                if (j != i) cand.push_back(lits[j]);
            }

            bool dropped = false;
            uint32_t ctg_tries = 0;
            while (true) {
                if (timeout && timeout->is_termination_requested()) break;
                PropCheckResult dr = prop.check_rel_transition(rel_id, body_lvl, cand, /*use_self_inductive=*/true);
                if (dr.status == LBool::UNSAT) {
                    std::vector<Term*> shrunk;
                    shrunk.reserve(dr.core_indices.size());
                    for (size_t idx : dr.core_indices) {
                        if (idx < cand.size()) shrunk.push_back(cand[idx]);
                    }
                    lits = std::move(shrunk);
                    cur_lvl = (dr.block_level == 0) ? (body_lvl + 1) : dr.block_level;
                    dropped = true;
                    break;
                }
                if (dr.status != LBool::SAT) break;

                // CTG: try blocking the counterexample predecessor at `body_lvl - 1`!
                if (!cfg.use_ctg || ctg_depth >= eff_max_ctg_depth ||
                    body_lvl == 0 || ctg_tries >= eff_max_ctgs) {
                    break;
                }
                const HornClause& sc = prob.clauses[dr.sat_clause_id];
                if (sc.body.empty()) break; // Fact counterexample cannot be blocked

                // Extract ALL CTG predecessor cubes FIRST while `rel_id`'s SAT model is still active!
                // Prioritize non-self / smaller-arity slots on nonlinear clauses.
                Term* cand_cube = mk_conj(th, cand);
                std::vector<size_t> slot_order(sc.body.size());
                for (size_t bi = 0; bi < sc.body.size(); ++bi) slot_order[bi] = bi;
                if (sc.body.size() > 1) {
                    std::stable_sort(slot_order.begin(), slot_order.end(), [&](size_t a, size_t b) {
                        bool sa = (sc.body[a].rel_id != rel_id);
                        bool sb = (sc.body[b].rel_id != rel_id);
                        if (sa != sb) return sa;
                        return prob.rels[sc.body[a].rel_id].arity() < prob.rels[sc.body[b].rel_id].arity();
                    });
                }
                size_t slots_to_try = (sc.body.size() == 1) ? 1u : std::min<size_t>(sc.body.size(), 3u);
                std::vector<std::pair<uint32_t, std::vector<Term*>>> ctg_candidates;
                ctg_candidates.reserve(slots_to_try);
                std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
                for (size_t si = 0; si < slots_to_try; ++si) {
                    size_t bi = slot_order[si];
                    mbp::EvalFn ctg_eval = prop.make_rel_model_eval(
                        rel_id, dr.sat_clause_local_idx, static_cast<int>(bi));
                    Term* ctg_cube = project_clause_slot_mbp(
                        sc, bi, body_lvl, cand_cube, all_may, {}, ctg_eval);
                    std::vector<Term*> ctg_lits;
                    flatten_conjunction(ctg_cube, ctg_lits);
                    if (!ctg_lits.empty()) {
                        ctg_candidates.emplace_back(sc.body[bi].rel_id, std::move(ctg_lits));
                    }
                }

                bool blocked_any_ctg = false;
                for (const auto& [b_rel, ctg_lits] : ctg_candidates) {
                    PropCheckResult cr = prop.check_rel_transition(
                        b_rel, body_lvl - 1, ctg_lits, /*use_self_inductive=*/true, /*extract_farkas=*/true);
                    if (cr.status == LBool::UNSAT) {
                        auto [ctg_lem, ctg_lvl] = generalize_blocked_cube(
                            b_rel, body_lvl - 1, ctg_lits, cr.core_indices, cr.block_level,
                            ctg_depth + 1, {}, cr.farkas_lits, /*allow_expand_bnd=*/false);
                        uint32_t eff_ctg_lvl = (ctg_lvl == ChcPropSolver::INF_LEVEL)
                                                   ? ChcPropSolver::INF_LEVEL
                                                   : std::max<uint32_t>(ctg_lvl, body_lvl);
                        if (add_lemma_up_to(b_rel, eff_ctg_lvl, ctg_lem)) {
                            blocked_any_ctg = true;
                            break;
                        }
                    }
                }
                if (!blocked_any_ctg) break;
                ++ctg_tries;
            }

            if (!dropped) ++i;
            // If dropped, `lits` shrank (possibly by more than 1 via UNSAT core), so re-check from `i` (clamped).
            if (dropped && i > lits.size()) i = lits.size();
        }

        // 2b. Datatype Constructor Generalization (ADT-LIA / ADT-Spacer):
        //     Weaken concrete constructor equalities `(= x (C a_1 ... a_k))` (k >= 1) to:
        //       (a) just constructor tester `((_ is C) x)` if already blocked (blocks ALL `C(...)` at once!)
        //       (b) tester + selector unfolding `((_ is C) x) /\ (= (sel_j x) a_j)` with MIC literal
        //           dropping of irrelevant payload fields (e.g. drops `(= (head x) 2)` while keeping
        //           `((_ is cons) x) /\ (= (tail x) nil)`, preventing infinite payload enumeration!).
        if (prob.has_datatypes() && ctg_depth == 0 && !lits.empty() && lits.size() <= 8) {
            uint32_t dt_gen_steps = 0;
            for (size_t i = 0; i < lits.size() && dt_gen_steps < 6;) {
                if (timeout && timeout->is_termination_requested()) break;
                Term* lhs = nullptr;
                ApplicationTerm* ctor_app = nullptr;
                if (!match_dt_ctor_eq(lits[i], lhs, ctor_app)) {
                    ++i;
                    continue;
                }
                Sort* ds = lhs->sort()->real_sort();
                SortSymbol* dsym = ds->symbol();
                if (dsym->dt_constructors().size() < 2) {
                    ++i;
                    continue;
                }
                size_t ci = 0;
                if (!find_dt_ctor_idx(dsym, ctor_app->function()->name(), ci)) {
                    ++i;
                    continue;
                }
                ++dt_gen_steps;
                FunctionSymbol* tst_fn = th.instantiate_dt_tester(dsym, ctor_app->function()->name(), ds);
                Term* tst_lit = simplify_chc_term(th, th.term(tst_fn, lhs));

                // (a) Direct tester weakening `(= lhs (C ...))` -> `((_ is C) lhs)` for payloaded ADTs
                //     (e.g. `conslistOfInt(Int, list)`, `node(Int, tree, tree)`) so irrelevant concrete
                //     payloads are generalized immediately without slowing pure unary Peano `Nat` UNSAT.
                bool has_non_dt_payload = false;
                for (Term* p : ctor_app->parameters()) {
                    if (!p->sort()->real_sort()->is_datatype_sort()) {
                        has_non_dt_payload = true;
                        break;
                    }
                }
                if (has_non_dt_payload) {
                    std::vector<Term*> cand = lits;
                    cand[i] = tst_lit;
                    PropCheckResult tr = prop.check_rel_transition(
                        rel_id, body_lvl, cand, /*use_self_inductive=*/true);
                    if (tr.status == LBool::UNSAT) {
                        std::vector<Term*> shrunk;
                        shrunk.reserve(tr.core_indices.size());
                        for (size_t idx : tr.core_indices) {
                            if (idx < cand.size()) shrunk.push_back(cand[idx]);
                        }
                        lits = std::move(shrunk);
                        cur_lvl = (tr.block_level == 0) ? (body_lvl + 1) : tr.block_level;
                        if (i > lits.size()) i = lits.size();
                        continue;
                    }
                }

                // (b) 1-level selector unfolding ONLY for payloaded constructors (e.g. `cons(Int, list)`,
                //     `node(Int, tree, tree)`) so irrelevant concrete payloads like `head = 2` are dropped
                //     without injecting nested selectors on pure unary Peano `Nat` terms!
                const size_t ar = ctor_app->num_params();
                if (has_non_dt_payload && ar >= 2 && ar <= 4 && lits.size() + ar <= 12) {
                    std::vector<Term*> unfolded;
                    unfolded.reserve(lits.size() + ar);
                    for (size_t j = 0; j < lits.size(); ++j) {
                        if (j != i) unfolded.push_back(lits[j]);
                    }
                    unfolded.push_back(tst_lit);
                    // Put non-datatype payload fields (Int/Bool/Real) FIRST so they are tried for dropping first!
                    std::vector<size_t> sel_order(ar);
                    for (size_t s = 0; s < ar; ++s) sel_order[s] = s;
                    std::stable_sort(sel_order.begin(), sel_order.end(), [&](size_t a, size_t b) {
                        bool da = ctor_app->param(a)->sort()->real_sort()->is_datatype_sort();
                        bool db = ctor_app->param(b)->sort()->real_sort()->is_datatype_sort();
                        return !da && db;
                    });
                    size_t sel_start = unfolded.size();
                    for (size_t s : sel_order) {
                        FunctionSymbol* sel_fn = th.instantiate_dt_selector(dsym, ci, s, ds->args());
                        Term* sel_eq = simplify_chc_term(
                            th, th.mk_eq(th.term(sel_fn, lhs), ctor_app->param(s)));
                        unfolded.push_back(sel_eq);
                    }

                    bool any_sel_generalized = false;
                    uint32_t uf_lvl = cur_lvl;
                    for (size_t k = sel_start; k < unfolded.size();) {
                        if (timeout && timeout->is_termination_requested()) break;
                        // Try dropping selector equality `unfolded[k]` completely.
                        std::vector<Term*> drop_cand;
                        drop_cand.reserve(unfolded.size() - 1);
                        for (size_t j = 0; j < unfolded.size(); ++j) {
                            if (j != k) drop_cand.push_back(unfolded[j]);
                        }
                        PropCheckResult dr = prop.check_rel_transition(
                            rel_id, body_lvl, drop_cand, /*use_self_inductive=*/true);
                        if (dr.status == LBool::UNSAT) {
                            unfolded.erase(unfolded.begin() + static_cast<std::ptrdiff_t>(k));
                            uf_lvl = (dr.block_level == 0) ? (body_lvl + 1) : dr.block_level;
                            any_sel_generalized = true;
                            continue;
                        }
                        // Otherwise, if `unfolded[k]` is itself `(= (sel lhs) (C2 ...))`, try weakening to tester!
                        Term* sub_lhs = nullptr;
                        ApplicationTerm* sub_ctor = nullptr;
                        if (match_dt_ctor_eq(unfolded[k], sub_lhs, sub_ctor)) {
                            Sort* sds = sub_lhs->sort()->real_sort();
                            FunctionSymbol* stst = th.instantiate_dt_tester(
                                sds->symbol(), sub_ctor->function()->name(), sds);
                            Term* stst_lit = simplify_chc_term(th, th.term(stst, sub_lhs));
                            std::vector<Term*> weak_cand = unfolded;
                            weak_cand[k] = stst_lit;
                            PropCheckResult wr = prop.check_rel_transition(
                                rel_id, body_lvl, weak_cand, /*use_self_inductive=*/true);
                            if (wr.status == LBool::UNSAT) {
                                unfolded[k] = stst_lit;
                                uf_lvl = (wr.block_level == 0) ? (body_lvl + 1) : wr.block_level;
                                any_sel_generalized = true;
                            }
                        }
                        ++k;
                    }
                    if (any_sel_generalized) {
                        lits = std::move(unfolded);
                        cur_lvl = uf_lvl;
                        continue; // Re-scan from `i` in case more DT equalities can be generalized!
                    }
                }
                ++i;
            }
        }

        if (pure_arith_rel) {
            remerge_arith_equalities_after_mic(th, lits);
            // 2c. Fast algebraic Farkas linear-combination + problem-constant bound weakening (IUC):
            //     skip heuristic Farkas enumeration when native proof-based Farkas already succeeded!
            if (ctg_depth == 0 && !found_single_ind && !lits.empty() && lits.size() <= 14 &&
                !(timeout && timeout->is_termination_requested())) {
                FarkasIucOutcome iuc = generalize_farkas_and_weaken(
                    th, prop, prob, rel_id, body_lvl, lits, cur_lvl, timeout,
                    &problem_int_consts, /*enable_farkas=*/!proof_farkas_used,
                    &problem_rat_consts, /*enable_expand_bnd=*/allow_expand_bnd);
                if (iuc.improved && !iuc.lits.empty()) {
                    lits = std::move(iuc.lits);
                    cur_lvl = iuc.block_level;
                }
            }
        }

        Term* mic_lemma = simplify_chc_term(th, th.mk_not(mk_conj(th, lits)));

        // 3. Optional IUC / Craig + Model-Based Interpolation (MBI) over ALL defining clauses of
        //    `rel_id` at `body_lvl` when MIC left >= 2 literals.
        //    Uses proof-based Craig interpolation + MBI fallback on LIA/LRA, and direct MBI
        //    (multi-theory MBP over DT/Array/LIA) on ADT/Array relations! Rate-limited with
        //    exponential backoff so misses never stall Spacer.
        const bool mbi_dt_arr_mode = !prob.has_bv() && (prob.has_datatypes() || prob.has_arrays());
        bool try_interp = cfg.use_interp_gen && ctg_depth == 0 && lits.size() >= 2 &&
                          cur_lvl != ChcPropSolver::INF_LEVEL &&
                          !prob.has_bv() &&
                          (prob.has_ints() || prob.has_reals() || mbi_dt_arr_mode) &&
                          prob.rels[rel_id].arity() <= (mbi_dt_arr_mode ? 8u : 10u) &&
                          prop.head_clauses(rel_id).size() <= 6 &&
                          rel_max_clause_dag[rel_id] <= 180 &&
                          interp_calls_total < 24;
        if (try_interp && interp_skip_countdown > 0) {
            --interp_skip_countdown;
            try_interp = false;
        }
        if (try_interp) {
            const auto& hcs = prop.head_clauses(rel_id);
            const auto& params = prob.rels[rel_id].canonical_params;
            std::vector<Term*> branches;
            branches.reserve(hcs.size());
            size_t total_frame_lits = 0;
            size_t total_branch_nodes = 0;

            for (uint32_t ci : hcs) {
                const HornClause& c = prob.clauses[ci];
                if (body_lvl == 0 && !c.body.empty()) continue;
                if (c.constraint && dag_size(c.constraint) > 180) {
                    branches.clear();
                    break;
                }
                std::unordered_map<TermVariable*, Term*> fresh;
                for (TermVariable* v : c.vars) {
                    fresh[v] = th.create_fresh_term_variable("ig", v->sort());
                }
                std::vector<Term*> a_parts;
                if (c.constraint && c.constraint != th.true_term()) {
                    a_parts.push_back(substitute_term(th, c.constraint, fresh));
                }
                for (const RelApp& b : c.body) {
                    auto b_ls = active_lemmas_at(b.rel_id, body_lvl);
                    total_frame_lits += b_ls.size();
                    std::vector<Term*> fa;
                    fa.reserve(b.args.size());
                    for (Term* a : b.args) fa.push_back(substitute_term(th, a, fresh));
                    Term* ff = frame_formula(b.rel_id, body_lvl, fa);
                    if (ff != th.true_term()) a_parts.push_back(ff);
                }
                for (size_t k = 0; k < params.size() && k < c.head->args.size(); ++k) {
                    a_parts.push_back(th.mk_eq(params[k], substitute_term(th, c.head->args[k], fresh)));
                }
                Term* br = mk_conj(th, a_parts);
                total_branch_nodes += dag_size(br);
                branches.push_back(br);
            }

            if (!branches.empty() && total_frame_lits <= 20 && total_branch_nodes <= 240 &&
                (!timeout || !timeout->is_termination_requested())) {
                ++interp_calls_total;
                TimeoutHandler itp_to;
                int64_t budget_ms = mbi_dt_arr_mode ? 20 : 15;
                if (timeout && timeout->has_timeout()) {
                    budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(1, timeout->remaining_ms() / 10));
                }
                itp_to.set_timeout_ms(budget_ms);

                Term* fa = mk_disj(th, branches);
                Term* fb = mk_conj(th, lits);
                Term* itp = nullptr;
                if (!mbi_dt_arr_mode) {
                    itp = ChcTreeInterpolator::compute_binary_cut_interpolant(
                        th, fa, fb, params, &itp_to, cfg.sat_solver);
                }
                // Model-Based Interpolation (MBI) on ADT/Array or when proof interpolation fails!
                // Reverse polarity (`B` vs `A`, negated) yields CNF clauses directly suited for Spacer.
                if (!itp && !itp_to.is_termination_requested()) {
                    mbp::MbiConfig mcfg;
                    mcfg.max_iters = 8;
                    mcfg.max_disjuncts = 6;
                    mcfg.use_dual_implicant = true;
                    mcfg.reverse_polarity = true;
                    mcfg.sat_solver = cfg.sat_solver;
                    mbp::MbiResult mr = mbp::compute_mbi_interpolant(
                        th, fa, fb, params, {}, mcfg, &itp_to);
                    if (mr.status == mbp::MbiStatus::INTERPOLATED && mr.interpolant) {
                        itp = mr.interpolant;
                    }
                }
                if (itp && itp != th.true_term() && itp != th.false_term() &&
                    !term_has_leaked_aux_symbol(itp) && dag_size(itp) <= 48) {
                    Term* simp_itp = simplify_chc_term(th, itp);
                    std::vector<Term*> itp_neg_lits;
                    negate_lemma_to_cube_lits(th, simp_itp, itp_neg_lits);
                    PropCheckResult ir = prop.check_rel_transition(
                        rel_id, body_lvl, itp_neg_lits, /*use_self_inductive=*/true);
                    if (ir.status == LBool::UNSAT) {
                        uint32_t itp_lvl = (ir.block_level == 0) ? (body_lvl + 1) : ir.block_level;
                        bool strictly_higher = (itp_lvl == ChcPropSolver::INF_LEVEL) ||
                                               (cur_lvl != ChcPropSolver::INF_LEVEL && itp_lvl > cur_lvl);
                        bool strictly_simpler = count_lemma_disjuncts(simp_itp) < lits.size();
                        if (strictly_higher || strictly_simpler) {
                            interp_fail_streak = 0;
                            return {simp_itp, itp_lvl};
                        }
                    }
                }
                ++interp_fail_streak;
                interp_skip_countdown = std::min<uint32_t>(24u, 1u << std::min<uint32_t>(interp_fail_streak, 4u));
            }
        }

        // Record for Global Guidance (with lightweight constant-drift fallback when GG skips
        // a Tier-3 relation, exhausts budget, or does not absorb on a nonlinear relation!).
        if (ctg_depth == 0) {
            uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL)
                                   ? ChcPropSolver::INF_LEVEL
                                   : std::max<uint32_t>(cur_lvl, body_lvl + 1);
            add_lemma_up_to(rel_id, eff_lvl, mic_lemma);
            bool gg_absorbed_here = false;
            if (gg_enabled && gg_budget_ok() && gg_rel_tier(rel_id) < 3) {
                const auto obs_t0 = std::chrono::steady_clock::now();
                std::vector<GuidanceCandidate> gg_cands;
                std::string trig_key;
                guide.observe_lemma(rel_id, eff_lvl, lits, orig_lits, pob_model_vals,
                                    gg_cands, &trig_key);
                gg_elapsed_us += std::chrono::duration_cast<std::chrono::microseconds>(
                                     std::chrono::steady_clock::now() - obs_t0)
                                     .count();
                if (!gg_cands.empty()) {
                    gg_absorbed_here = run_global_guidance(
                        rel_id, body_lvl, eff_lvl, gg_cands, trig_key, orig_lits, pob_model_vals);
                }
            }
            if (!gg_absorbed_here &&
                (!gg_enabled || (!prob_is_linear && rel_max_clause_dag[rel_id] <= 256))) {
                try_constant_drift_widening(rel_id, body_lvl, eff_lvl, lits);
            }
        }

        return {mic_lemma, cur_lvl};
    };

    // Persistent POB pool surviving across frontier levels `N = 0, 1, 2, ...` and query waves!
    // Each unique `(rel_id, cube)` is stored once with its highest proven `blocked_level` so
    // deep multi-location CFGs and nonlinear CHCs reuse POBs instead of re-deriving them.
    std::vector<Pob> persistent_pobs;
    std::unordered_map<PersistentPobKey, uint32_t, PersistentPobKeyHash> persistent_pob_table;

    auto enqueue_persistent_pob = [&](uint32_t rel_id,
                                      uint32_t lvl,
                                      uint32_t depth,
                                      Term* cube,
                                      uint32_t parent_id,
                                      bool is_conj,
                                      uint8_t conj_gen,
                                      std::vector<Term*> mvals,
                                      std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>& pq,
                                      uint32_t& wave_pob_steps) -> uint32_t {
        if (!is_conj) {
            PersistentPobKey key{rel_id, cube};
            auto it = persistent_pob_table.find(key);
            if (it != persistent_pob_table.end()) {
                uint32_t eid = it->second;
                Pob& ep = persistent_pobs[eid];
                // Already proven blocked at >= target level?
                if (ep.blocked_level == ChcPropSolver::INF_LEVEL ||
                    (lvl > 0 && ep.blocked_level >= lvl)) {
                    ++wave_pob_steps;
                    return UINT32_MAX;
                }
                // Already waiting in priority queue at <= target level?
                if (ep.in_queue && ep.level <= lvl) {
                    ++wave_pob_steps;
                    return eid;
                }
                // Reuse existing POB in place when not currently inside the heap!
                if (!ep.in_queue) {
                    ep.parent_id = parent_id;
                    ep.level = lvl;
                    ep.depth = depth;
                    ep.closed = false;
                    ep.in_queue = true;
                    if (!mvals.empty()) ep.model_vals = std::move(mvals);
                    pq.push(eid);
                    ++wave_pob_steps;
                    return eid;
                }
                // Otherwise `ep` is already queued at a strictly higher level: allocate a lower-level
                // node without mutating heap keys in place, and point the table at it.
            }
            uint32_t npid = static_cast<uint32_t>(persistent_pobs.size());
            Pob np;
            np.id = npid;
            np.parent_id = parent_id;
            np.rel_id = rel_id;
            np.level = lvl;
            np.depth = depth;
            np.cube = cube;
            np.closed = false;
            np.is_conjecture = false;
            np.conj_gen = 0;
            np.last_must_rf_epoch = UINT64_MAX;
            np.model_vals = std::move(mvals);
            np.blocked_level = 0;
            np.in_queue = true;
            persistent_pobs.push_back(std::move(np));
            persistent_pob_table[key] = npid;
            pq.push(npid);
            ++wave_pob_steps;
            return npid;
        }
        uint32_t npid = static_cast<uint32_t>(persistent_pobs.size());
        Pob np;
        np.id = npid;
        np.parent_id = parent_id;
        np.rel_id = rel_id;
        np.level = lvl;
        np.depth = depth;
        np.cube = cube;
        np.closed = false;
        np.is_conjecture = true;
        np.conj_gen = conj_gen;
        np.last_must_rf_epoch = UINT64_MAX;
        np.model_vals = std::move(mvals);
        np.blocked_level = 0;
        np.in_queue = true;
        persistent_pobs.push_back(std::move(np));
        pq.push(npid);
        ++wave_pob_steps;
        return npid;
    };

    // Multi-body nonlinear MUST/MAY split + MBP predecessor selection.
    // Returns true if a child POB was pushed; returns false only on solver UNKNOWN / stall.
    auto expand_nonlinear_predecessor = [&](bool is_query,
                                            uint32_t rel_or_qidx,
                                            uint32_t clause_local_idx,
                                            uint32_t clause_id,
                                            uint32_t body_lvl,
                                            Term* head_cube,
                                            const std::vector<Term*>& head_cube_lits,
                                            uint32_t parent_pob_id,
                                            uint32_t child_depth,
                                            bool child_is_conjecture,
                                            uint8_t child_conj_gen,
                                            std::vector<Pob>& /*pobs*/,
                                            std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp>& pq,
                                            uint32_t& total_pobs_created) -> bool {
        const HornClause& c = prob.clauses[clause_id];
        const size_t m = c.body.size();

        auto run_split = [&](const std::vector<int8_t>& modes) -> PropCheckResult {
            if (is_query) {
                return prop.check_query_may_must(rel_or_qidx, body_lvl, modes);
            }
            return prop.check_rel_clause_may_must(
                rel_or_qidx, clause_local_idx, body_lvl, modes, head_cube_lits);
        };

        auto push_for_slot = [&](size_t target_k,
                                 const std::vector<int8_t>& modes,
                                 const std::vector<uint32_t>& must_rids) {
            uint32_t target_rel = c.body[target_k].rel_id;
            mbp::EvalFn ev = is_query
                                 ? prop.make_query_model_eval(rel_or_qidx, static_cast<int>(target_k))
                                 : prop.make_rel_model_eval(rel_or_qidx, clause_local_idx, static_cast<int>(target_k));
            Term* pred_cube = project_clause_slot_mbp(
                c, target_k, body_lvl, head_cube, modes, must_rids, ev);
            // Safeguard against any MBP corner case producing an over-strong cube already blocked
            // in F[body_lvl]: cleanly fall back to the exact model-value cube!
            if (body_lvl > 0 && pred_cube && pred_cube != th.true_term()) {
                std::vector<Term*> plits;
                flatten_conjunction(pred_cube, plits);
                if (!plits.empty() &&
                    prop.is_blocked_in_frame(target_rel, body_lvl, plits) == LBool::UNSAT) {
                    pred_cube = project_clause_slot_mbp(
                        c, target_k, body_lvl, head_cube, modes, must_rids, ev, /*force_no_mbp=*/true);
                }
            }
            std::vector<Term*> mvals = (gg_enabled && gg_budget_ok() && gg_rel_tier(target_rel) < 3)
                                           ? extract_rel_model_vals(prob, target_rel, ev)
                                           : std::vector<Term*>{};
            enqueue_persistent_pob(target_rel, body_lvl, child_depth, pred_cube, parent_pob_id,
                                   child_is_conjecture, child_conj_gen, std::move(mvals),
                                   pq, total_pobs_created);
        };

        // Pass 1: Prefer (m - 1) MUST slots + 1 (MAY & !MUST) slot so MBP fixes m-1 slots to ReachFacts!
        // Preserves natural clause order `0..m-1` by default, switching to ascending ReachFact
        // count ONLY on severe starvation (`max_rf >= 8 && max_rf >= 4 * min_rf`).
        std::vector<size_t> pass1_order(m);
        size_t min_rf = SIZE_MAX, max_rf = 0;
        for (size_t k = 0; k < m; ++k) {
            pass1_order[k] = k;
            size_t rfs = prop.reach_facts_for(c.body[k].rel_id).size();
            if (rfs < min_rf) min_rf = rfs;
            if (rfs > max_rf) max_rf = rfs;
        }
        if (max_rf >= 8 && max_rf >= 4 * std::max<size_t>(1u, min_rf)) {
            std::stable_sort(pass1_order.begin(), pass1_order.end(), [&](size_t a, size_t b) {
                return prop.reach_facts_for(c.body[a].rel_id).size() <
                       prop.reach_facts_for(c.body[b].rel_id).size();
            });
        }
        for (size_t k : pass1_order) {
            if (timeout && timeout->is_termination_requested()) return false;
            bool others_have_rf = true;
            for (size_t j = 0; j < m; ++j) {
                if (j != k && prop.reach_facts_for(c.body[j].rel_id).empty()) {
                    others_have_rf = false;
                    break;
                }
            }
            if (!others_have_rf) continue;
            std::vector<int8_t> modes(m, ChcPropSolver::SLOT_MUST);
            modes[k] = ChcPropSolver::SLOT_MAY_NOT_MUST;
            PropCheckResult sr = run_split(modes);
            if (sr.status == LBool::SAT) {
                push_for_slot(k, modes, sr.must_reach_ids);
                return true;
            }
        }

        // Pass 2: Complete deterministic partition scan: prefix [0..k-1] MUST, slot k (MAY & !MUST),
        // suffix [k+1..m-1] MAY. Try largest k first to maximize ReachFact reuse in clause order.
        for (size_t k = m; k-- > 0;) {
            if (timeout && timeout->is_termination_requested()) return false;
            bool prefix_ok = true;
            for (size_t j = 0; j < k; ++j) {
                if (prop.reach_facts_for(c.body[j].rel_id).empty()) {
                    prefix_ok = false;
                    break;
                }
            }
            if (!prefix_ok) continue;
            std::vector<int8_t> modes(m, ChcPropSolver::SLOT_MAY);
            for (size_t j = 0; j < k; ++j) modes[j] = ChcPropSolver::SLOT_MUST;
            modes[k] = ChcPropSolver::SLOT_MAY_NOT_MUST;
            PropCheckResult sr = run_split(modes);
            if (sr.status == LBool::SAT) {
                push_for_slot(k, modes, sr.must_reach_ids);
                return true;
            }
        }

        return false;
    };

    // Sound UNSAT return helper: when background uninterpreted symbols exist, ReachFacts
    // derived across independent per-clause solvers may pick inconsistent interpretations
    // of shared background constants, so always verify the full counterexample tree via
    // ChcVerifier before committing to UNSAT!
    auto try_commit_unsat = [&](uint32_t qci,
                                const std::vector<uint32_t>& body_rids,
                                uint32_t cur_N) -> bool {
        ChcCounterexample cand_cex = build_cex_from_reach(qci, body_rids);
        if (!prob.bg_funs.empty()) {
            std::string verr;
            if (!ChcVerifier::verify_counterexample(prob, cand_cex, verr)) {
                return false;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(cand_cex);
        res.frames = export_frames(cur_N);
        return true;
    };

    // 1. Main Spacer/PDR frontier loop: N = 0, 1, 2, ...
    const auto& qclauses = prop.query_clauses();
    for (uint32_t N = 0; N <= cfg.max_level; ++N) {
        if (timeout && timeout->is_termination_requested()) {
            res.status = LBool::UNKNOWN;
            res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
            res.frames = export_frames(N);
            return res;
        }
        res.max_level_reached = N;

        uint32_t total_pobs_created = 0;

        while (true) {
            if (timeout && timeout->is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                res.frames = export_frames(N);
                return res;
            }
            if (total_pobs_created >= cfg.max_pobs) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = "max-pobs";
                res.frames = export_frames(N);
                return res;
            }

            bool any_query_sat = false;
            for (uint32_t qi = 0; qi < qclauses.size(); ++qi) {
                uint32_t qci = qclauses[qi];
                const HornClause& qc = prob.clauses[qci];

                // Fast incremental concrete reachability check (MUST) first!
                std::vector<uint32_t> r_children;
                if (prop.check_query_must(qi, r_children) && try_commit_unsat(qci, r_children, N)) {
                    return res;
                }

                PropCheckResult qr = prop.check_query_may(qi, N);
                if (qr.status == LBool::UNSAT) continue;
                if (qr.status == LBool::UNKNOWN) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = (timeout && timeout->is_termination_requested())
                                             ? (timeout->is_cancelled() ? "cancelled" : "timeout")
                                             : "solver-unknown";
                    res.frames = export_frames(N);
                    return res;
                }

                any_query_sat = true;
                if (qc.body.empty()) {
                    res.status = LBool::UNSAT;
                    res.cex = build_cex_from_reach(qci, {});
                    res.frames = export_frames(N);
                    return res;
                }

                // Keep `persistent_pobs` intact across waves & frontier levels N!
                auto& pobs = persistent_pobs;
                std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp> pq(PobCmp{&pobs});
                auto drain_pq = [&]() {
                    while (!pq.empty()) {
                        pobs[pq.top()].in_queue = false;
                        pq.pop();
                    }
                };
                active_pobs_ptr = &pobs;
                active_pq_ptr = &pq;
                active_total_pobs_ptr = &total_pobs_created;
                active_frontier_N = N;

                if (qc.body.size() == 1) {
                    mbp::EvalFn qev = prop.make_query_model_eval(qi, 0);
                    std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                    Term* cube = project_clause_slot_mbp(qc, 0, N, nullptr, one_may, {}, qev);
                    uint32_t qrel = qc.body[0].rel_id;
                    if (N > 0 && cube && cube != th.true_term()) {
                        std::vector<Term*> qlits;
                        flatten_conjunction(cube, qlits);
                        if (!qlits.empty() &&
                            prop.is_blocked_in_frame(qrel, N, qlits) == LBool::UNSAT) {
                            cube = project_clause_slot_mbp(
                                qc, 0, N, nullptr, one_may, {}, qev, /*force_no_mbp=*/true);
                        }
                    }
                    std::vector<Term*> qmvals = (gg_enabled && gg_budget_ok() && gg_rel_tier(qrel) < 3)
                                                    ? extract_rel_model_vals(prob, qrel, qev)
                                                    : std::vector<Term*>{};
                    enqueue_persistent_pob(qrel, N, 1, cube, UINT32_MAX, false, 0,
                                           std::move(qmvals), pq, total_pobs_created);
                } else {
                    if (!expand_nonlinear_predecessor(
                            true, qi, 0, qci, N, nullptr, {}, UINT32_MAX, 1, false, 0, pobs, pq, total_pobs_created)) {
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "nonlinear-query-split-failed";
                        res.frames = export_frames(N);
                        return res;
                    }
                }

                // Close a speculative conjecture POB and all conjecture ancestors waiting on it
                // so aborting a conjecture branch never causes its parent to re-expand in a loop!
                auto abort_conj_chain = [&](uint32_t start_pid) {
                    uint32_t cur_id = start_pid;
                    while (cur_id != UINT32_MAX && cur_id < pobs.size() && pobs[cur_id].is_conjecture) {
                        pobs[cur_id].closed = true;
                        cur_id = pobs[cur_id].parent_id;
                    }
                };

                bool progressed = false;
                while (!pq.empty()) {
                    if (timeout && timeout->is_termination_requested()) {
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                        res.frames = export_frames(N);
                        return res;
                    }
                    if (total_pobs_created >= cfg.max_pobs) {
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "max-pobs";
                        res.frames = export_frames(N);
                        return res;
                    }

                    uint32_t pid = pq.top();
                    pq.pop();
                    pobs[pid].in_queue = false;
                    if (pobs[pid].closed) continue;

                    const uint32_t rel_id = pobs[pid].rel_id;
                    const uint32_t lvl = pobs[pid].level;
                    Term* cube = pobs[pid].cube;
                    const uint32_t depth = pobs[pid].depth;
                    const bool is_conj = pobs[pid].is_conjecture;
                    const uint8_t conj_gen = pobs[pid].conj_gen;
                    const std::vector<Term*> pob_mvals = pobs[pid].model_vals;

                    if (lvl == 0) {
                        pobs[pid].closed = true;
                        continue;
                    }

                    std::vector<Term*> cube_lits;
                    flatten_conjunction(cube, cube_lits);

                    // Already blocked by existing frame lemmas at `lvl`?
                    uint32_t frame_blk_lvl = lvl;
                    if (prop.is_blocked_in_frame(rel_id, lvl, cube_lits, &frame_blk_lvl) == LBool::UNSAT) {
                        if (frame_blk_lvl == ChcPropSolver::INF_LEVEL ||
                            (pobs[pid].blocked_level != ChcPropSolver::INF_LEVEL &&
                             frame_blk_lvl > pobs[pid].blocked_level)) {
                            pobs[pid].blocked_level = frame_blk_lvl;
                        }
                        pobs[pid].closed = true;
                        continue;
                    }

                    // Global Guidance POB observation: detect drifting backward POB chains
                    // on linear relations (including bounded conjecture POB chains!) before
                    // local UNSAT cores strip multi-variable relations. On nonlinear CHCs,
                    // GG triggers from verified learned-lemma clusters (`observe_lemma`) cleanly.
                    if (gg_enabled && prob_is_linear && gg_budget_ok() &&
                        gg_rel_tier(rel_id) <= 1u &&
                        (!is_conj || (conj_gen < 2 && depth <= 5))) {
                        const auto pob_t0 = std::chrono::steady_clock::now();
                        std::vector<GuidanceCandidate> pob_cands;
                        std::string pob_trig_key;
                        guide.observe_pob(rel_id, lvl, cube_lits, pob_mvals,
                                          pob_cands, &pob_trig_key);
                        gg_elapsed_us += std::chrono::duration_cast<std::chrono::microseconds>(
                                             std::chrono::steady_clock::now() - pob_t0)
                                             .count();
                        if (!pob_cands.empty()) {
                            run_global_guidance(rel_id, lvl > 0 ? lvl - 1 : 0u, lvl, pob_cands,
                                                pob_trig_key, cube_lits, pob_mvals, conj_gen);
                            // Check if Global Guidance already blocked this POB!
                            if (prop.is_blocked_in_frame(rel_id, lvl, cube_lits, &frame_blk_lvl) == LBool::UNSAT) {
                                if (frame_blk_lvl == ChcPropSolver::INF_LEVEL ||
                                    (pobs[pid].blocked_level != ChcPropSolver::INF_LEVEL &&
                                     frame_blk_lvl > pobs[pid].blocked_level)) {
                                    pobs[pid].blocked_level = frame_blk_lvl;
                                }
                                pobs[pid].closed = true;
                                progressed = true;
                                continue;
                            }
                        }
                    }

                    // Incremental concrete MUST check: skip if no non-fact clause can fire on ReachFacts
                    // (fact clauses are checked first inside check_rel_transition!) or epoch unchanged.
                    // Never harvest ReachFacts from speculative conjecture POBs when background symbols exist.
                    if ((!is_conj || prob.bg_funs.empty()) && can_fire_nonfact_must(rel_id)) {
                        uint64_t rf_epoch = rel_body_rf_epoch(rel_id);
                        if (pobs[pid].last_must_rf_epoch != rf_epoch) {
                            pobs[pid].last_must_rf_epoch = rf_epoch;
                            uint32_t reached_cid = UINT32_MAX;
                            std::vector<uint32_t> ch_rids;
                            std::vector<Term*> hvals;
                            if (prop.check_rel_must(rel_id, cube_lits, reached_cid, ch_rids, hvals)) {
                                prop.add_reach_fact(rel_id, reached_cid, std::move(hvals), std::move(ch_rids));
                                pobs[pid].closed = true;
                                if (!is_conj) progressed = true;

                                // Immediately check if REAL query is now concretely reachable!
                                std::vector<uint32_t> qr_ch;
                                if (prop.check_query_must(qi, qr_ch) && try_commit_unsat(qci, qr_ch, N)) {
                                    drain_pq();
                                    return res;
                                }
                                continue;
                            }
                        }
                    }

                    // Persistent per-relation transition check across ALL defining clauses at `lvl - 1`
                    PropCheckResult tr = prop.check_rel_transition(
                        rel_id, lvl - 1, cube_lits, /*use_self_inductive=*/false, /*extract_farkas=*/true);
                    if (tr.status == LBool::UNKNOWN) {
                        if (is_conj) {
                            abort_conj_chain(pid);
                            continue;
                        }
                        drain_pq();
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = (timeout && timeout->is_termination_requested())
                                                 ? (timeout->is_cancelled() ? "cancelled" : "timeout")
                                                 : "solver-unknown";
                        res.frames = export_frames(N);
                        return res;
                    }

                    if (tr.status == LBool::UNSAT) {
                        const bool do_expand_bnd = pobs[pid].expand_bnd_enabled;
                        pobs[pid].expand_bnd_enabled = false;
                        auto [lemma, block_lvl] = generalize_blocked_cube(
                            rel_id, lvl - 1, cube_lits, tr.core_indices, tr.block_level, 0,
                            pob_mvals, tr.farkas_lits, do_expand_bnd);
                        uint32_t eff_lvl = (block_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(block_lvl, lvl);
                        add_lemma_up_to(rel_id, eff_lvl, lemma);
                        if (eff_lvl == ChcPropSolver::INF_LEVEL ||
                            (pobs[pid].blocked_level != ChcPropSolver::INF_LEVEL &&
                             eff_lvl > pobs[pid].blocked_level)) {
                            pobs[pid].blocked_level = eff_lvl;
                        }
                        pobs[pid].closed = true;
                        progressed = true;

                        // Reuse persistent POB in place when lifting to `eff_lvl + 1 <= N`!
                        // For huge multi-location CFGs (num_rels >= 16), restrict eager lifting
                        // to root POBs to prevent O(N^2) intermediate-location POB blowup.
                        const bool lift_allowed = (num_rels < 16u) || (pobs[pid].parent_id == UINT32_MAX);
                        if (!is_conj && lift_allowed &&
                            eff_lvl != ChcPropSolver::INF_LEVEL && eff_lvl < N) {
                            pobs[pid].level = eff_lvl + 1;
                            pobs[pid].closed = false;
                            pobs[pid].in_queue = true;
                            pq.push(pid);
                            ++total_pobs_created;
                        }
                    } else {
                        // Defining clause `tr.sat_clause_id` fired at `lvl - 1`!
                        const HornClause& hc = prob.clauses[tr.sat_clause_id];
                        auto try_concretize_conj = [&](std::span<Term* const> ref_mvals) {
                            if (!is_conj || !gg_enabled || pobs[pid].split_vars.empty() ||
                                pobs[pid].concretize_count >= 2u ||
                                gg_may_pobs_spawned >= cfg.gg_max_may_pobs ||
                                total_pobs_created >= cfg.max_pobs || ref_mvals.empty()) {
                                return;
                            }
                            std::vector<Term*> conc_lits;
                            if (!guide.concretize_pob_cube(rel_id, cube_lits, pobs[pid].split_vars,
                                                           ref_mvals, conc_lits)) {
                                return;
                            }
                            Term* conc_cube = simplify_chc_term(th, mk_conj(th, conc_lits));
                            if (!conc_cube || conc_cube == th.true_term() || conc_cube == th.false_term() ||
                                conc_cube == cube) {
                                return;
                            }
                            if (prop.is_blocked_in_frame(rel_id, lvl, conc_lits) == LBool::UNSAT) return;
                            uint32_t cid = static_cast<uint32_t>(pobs.size());
                            Pob cp;
                            cp.id = cid;
                            cp.parent_id = UINT32_MAX;
                            cp.rel_id = rel_id;
                            cp.level = lvl;
                            cp.depth = 1u;
                            cp.cube = conc_cube;
                            cp.closed = false;
                            cp.is_conjecture = true;
                            cp.conj_gen = conj_gen;
                            cp.last_must_rf_epoch = UINT64_MAX;
                            cp.model_vals.assign(ref_mvals.begin(), ref_mvals.end());
                            cp.blocked_level = 0u;
                            cp.in_queue = true;
                            cp.expand_bnd_enabled = true;
                            cp.concretize_count = static_cast<uint8_t>(pobs[pid].concretize_count + 1u);
                            cp.split_vars = pobs[pid].split_vars;
                            pobs.push_back(std::move(cp));
                            pq.push(cid);
                            ++total_pobs_created;
                            ++gg_may_pobs_spawned;
                        };
                        if (hc.body.empty()) {
                            if (is_conj && !prob.bg_funs.empty()) {
                                try_concretize_conj(pob_mvals);
                                abort_conj_chain(pid);
                                continue;
                            }
                            std::vector<Term*> fvals;
                            if (prop.eval_rel_head_ground(rel_id, tr.sat_clause_local_idx, fvals)) {
                                if (is_conj) try_concretize_conj(fvals);
                                prop.add_reach_fact(rel_id, tr.sat_clause_id, std::move(fvals), {});
                                pobs[pid].closed = true;
                                if (!is_conj) progressed = true;
                                std::vector<uint32_t> qr_ch;
                                if (prop.check_query_must(qi, qr_ch) && try_commit_unsat(qci, qr_ch, N)) {
                                    drain_pq();
                                    return res;
                                }
                                continue;
                            }
                            if (is_conj) {
                                try_concretize_conj(pob_mvals);
                                abort_conj_chain(pid);
                                continue;
                            }
                            drain_pq();
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = "non-ground-fact-eval";
                            res.frames = export_frames(N);
                            return res;
                        }

                        // Bound conjecture may-POB expansion depth (deep enough to trigger 3-step clusters
                        // across phase boundaries, concretizing multi-var inequalities on cutoff before
                        // aborting the speculative chain!).
                        if (is_conj && depth >= 6) {
                            try_concretize_conj(pob_mvals);
                            abort_conj_chain(pid);
                            continue;
                        }

                        // Re-enqueue current POB after predecessor(s) are processed.
                        pobs[pid].in_queue = true;
                        pq.push(pid);

                        if (hc.body.size() == 1) {
                            mbp::EvalFn hev = prop.make_rel_model_eval(rel_id, tr.sat_clause_local_idx, 0);
                            std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                            uint32_t brel = hc.body[0].rel_id;
                            Term* pred_cube = project_clause_slot_mbp(
                                hc, 0, lvl - 1, cube, one_may, {}, hev);
                            if (lvl > 1 && pred_cube && pred_cube != th.true_term()) {
                                std::vector<Term*> plits;
                                flatten_conjunction(pred_cube, plits);
                                if (!plits.empty() &&
                                    prop.is_blocked_in_frame(brel, lvl - 1, plits) == LBool::UNSAT) {
                                    pred_cube = project_clause_slot_mbp(
                                        hc, 0, lvl - 1, cube, one_may, {}, hev, /*force_no_mbp=*/true);
                                }
                            }
                            std::vector<Term*> pmvals = (gg_enabled && gg_budget_ok() && gg_rel_tier(brel) < 3)
                                                            ? extract_rel_model_vals(prob, brel, hev)
                                                            : std::vector<Term*>{};
                            enqueue_persistent_pob(brel, lvl - 1, depth + 1, pred_cube, pid,
                                                   is_conj, conj_gen, std::move(pmvals),
                                                   pq, total_pobs_created);
                        } else {
                            if (!expand_nonlinear_predecessor(
                                    false, rel_id, tr.sat_clause_local_idx, tr.sat_clause_id,
                                    lvl - 1, cube, cube_lits, pid, depth + 1, is_conj, conj_gen,
                                    pobs, pq, total_pobs_created)) {
                                if (is_conj) {
                                    abort_conj_chain(pid);
                                    continue;
                                }
                                drain_pq();
                                res.status = LBool::UNKNOWN;
                                res.reason_unknown = "nonlinear-split-failed";
                                res.frames = export_frames(N);
                                return res;
                            }
                        }
                    }
                }
                drain_pq();
                active_pobs_ptr = nullptr;
                active_pq_ptr = nullptr;
                active_total_pobs_ptr = nullptr;

                if (!progressed) {
                    res.status = LBool::UNKNOWN;
                    res.reason_unknown = "spacer-stalled";
                    res.frames = export_frames(N);
                    return res;
                }
                break; // Re-check queries from start after making progress
            }

            if (!any_query_sat) break; // All queries blocked at frontier N!
        }

        // Fast INF_LEVEL fixed-point check: whenever any new INF_LEVEL lemma was learned,
        // cascade-promote any downstream lemmas (e.g., 0-ary `fail = false`, sequential phases,
        // or compact nonlinear relations) that are now inductive modulo F[INF_LEVEL], then check
        // if F[INF_LEVEL] blocks all queries!
        auto check_inf_fixed_point = [&]() -> bool {
            if (!has_new_inf_lemma) return false;
            has_new_inf_lemma = false;
            // Bounded fixed-point promotion pass at INF_LEVEL for compact relations / 0-ary `fail`.
            for (uint32_t pass = 0; pass < std::min<uint32_t>(num_rels + 1, 6u); ++pass) {
                bool promoted = false;
                for (uint32_t r = 0; r < num_rels; ++r) {
                    if (prob.rels[r].arity() > 0 &&
                        (prop.head_clauses(r).size() > 6 || prob.rels[r].arity() > 12 ||
                         rel_total_clause_dag[r] > 400)) {
                        continue;
                    }
                    for (LemmaEntry& le : rel_lemmas[r]) {
                        if (le.max_level == ChcPropSolver::INF_LEVEL) continue;
                        if (timeout && timeout->is_termination_requested()) return false;
                        if (prob.rels[r].arity() > 0 && le.max_level < N) continue;
                        std::vector<Term*> neg_lits;
                        negate_lemma_to_cube_lits(th, le.formula, neg_lits);
                        PropCheckResult pr = prop.check_rel_transition(
                            r, ChcPropSolver::INF_LEVEL, neg_lits, /*use_self_inductive=*/true);
                        if (pr.status == LBool::UNSAT) {
                            le.max_level = ChcPropSolver::INF_LEVEL;
                            prop.add_lemma(r, ChcPropSolver::INF_LEVEL, le.formula);
                            promoted = true;
                        }
                    }
                }
                if (!promoted) break;
            }
            for (uint32_t qi = 0; qi < qclauses.size(); ++qi) {
                if (timeout && timeout->is_termination_requested()) return false;
                if (prop.check_query_may(qi, ChcPropSolver::INF_LEVEL).status != LBool::UNSAT) {
                    return false;
                }
            }
            ChcSolution sol;
            for (uint32_t r = 0; r < num_rels; ++r) {
                auto inv_lits = active_lemmas_at(r, ChcPropSolver::INF_LEVEL);
                Term* inv = inv_lits.empty()
                                ? static_cast<Term*>(th.true_term())
                                : simplify_chc_term(th, mk_conj(th, inv_lits));
                sol.set(r, prob.rels[r].fn, prob.rels[r].canonical_params, inv);
            }
            res.status = LBool::SAT;
            res.solution = std::move(sol);
            res.frames = export_frames(N);
            return true;
        };

        if (check_inf_fixed_point()) return res;

        // 2. Incremental frame propagation with frame-subsumption short-circuit,
        //    multi-step recursive CTP (depth <= 3), and inductive fixed-point detection!
        for (uint32_t k = 1; k <= N; ++k) {
            if (timeout && timeout->is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                res.frames = export_frames(N);
                return res;
            }
            bool all_pushed = true;
            uint32_t ctp_budget_level = 128u;

            // Bounded multi-step recursive Counterexample-To-Pushing (depth <= 3) over cross-location
            // single-body CFG edges. Maintains exact fixed-point soundness via `all_pushed = false`
            // whenever a newly discovered CTP lemma lands at level <= k!
            std::function<bool(uint32_t, uint32_t, const std::vector<Term*>&, uint32_t)> try_block_ctp =
                [&](uint32_t target_rel, uint32_t target_lvl,
                    const std::vector<Term*>& ctp_lits, uint32_t depth) -> bool {
                if (ctp_lits.empty() || target_lvl == 0) return false;
                if (timeout && timeout->is_termination_requested()) return false;
                if (prop.is_blocked_in_frame(target_rel, target_lvl, ctp_lits) == LBool::UNSAT) {
                    return true;
                }
                for (uint32_t attempt = 0; attempt < 2u; ++attempt) {
                    if (timeout && timeout->is_termination_requested()) return false;
                    PropCheckResult cpr = prop.check_rel_transition(
                        target_rel, target_lvl - 1, ctp_lits, /*use_self_inductive=*/true, /*extract_farkas=*/true);
                    if (cpr.status == LBool::UNSAT) {
                        auto [ctp_lem, ctp_lvl] = generalize_blocked_cube(
                            target_rel, target_lvl - 1, ctp_lits, cpr.core_indices, cpr.block_level,
                            1, {}, cpr.farkas_lits, /*allow_expand_bnd=*/false);
                        uint32_t eff_ctp_lvl = (ctp_lvl == ChcPropSolver::INF_LEVEL)
                                                   ? ChcPropSolver::INF_LEVEL
                                                   : std::max<uint32_t>(ctp_lvl, target_lvl);
                        if (add_lemma_up_to(target_rel, eff_ctp_lvl, ctp_lem)) {
                            if (eff_ctp_lvl != ChcPropSolver::INF_LEVEL && eff_ctp_lvl <= k) {
                                all_pushed = false;
                            }
                        }
                        return true;
                    }
                    if (cpr.status == LBool::SAT && target_lvl >= 2u && depth < 3u &&
                        ctp_budget_level > 0u && cpr.sat_clause_id < prob.clauses.size()) {
                        const HornClause& sub_c = prob.clauses[cpr.sat_clause_id];
                        if (sub_c.body.size() == 1 && sub_c.body[0].rel_id != target_rel) {
                            --ctp_budget_level;
                            uint32_t sub_rel = sub_c.body[0].rel_id;
                            mbp::EvalFn sub_ev = prop.make_rel_model_eval(
                                target_rel, cpr.sat_clause_local_idx, 0);
                            std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                            Term* sub_cube = project_clause_slot_mbp(
                                sub_c, 0, target_lvl - 1, mk_conj(th, ctp_lits), one_may, {}, sub_ev);
                            if (sub_cube && sub_cube != th.true_term() && sub_cube != th.false_term()) {
                                std::vector<Term*> sub_lits;
                                flatten_conjunction(sub_cube, sub_lits);
                                if (!sub_lits.empty() &&
                                    try_block_ctp(sub_rel, target_lvl - 1, sub_lits, depth + 1u)) {
                                    continue; // Retry blocking `target_rel` at `target_lvl`!
                                }
                            }
                        }
                    }
                    break;
                }
                return false;
            };

            for (uint32_t r = 0; r < num_rels; ++r) {
                const size_t orig_lem_cnt = rel_lemmas[r].size();
                for (size_t li = 0; li < orig_lem_cnt; ++li) {
                    if (rel_lemmas[r][li].max_level != k) continue; // Already pushed to >= k+1 or INF_LEVEL!
                    if (timeout && timeout->is_termination_requested()) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                        res.frames = export_frames(N);
                        return res;
                    }
                    Term* lem_form = rel_lemmas[r][li].formula;
                    std::vector<Term*> neg_lits;
                    negate_lemma_to_cube_lits(th, lem_form, neg_lits);

                    // Fast frame-subsumption short-circuit: if stronger lemmas already in F[k+1]
                    // block `neg_lits`, promote `lem_form` immediately without transition queries!
                    uint32_t sub_lvl = k + 1;
                    if (!neg_lits.empty() &&
                        prop.is_blocked_in_frame(r, k + 1, neg_lits, &sub_lvl) == LBool::UNSAT) {
                        uint32_t new_lvl = (sub_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(sub_lvl, k + 1);
                        rel_lemmas[r][li].max_level = new_lvl;
                        prop.add_lemma(r, new_lvl, lem_form);
                        if (new_lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
                        continue;
                    }

                    bool pushed = false;
                    uint32_t ctp_tries = 0;
                    while (true) {
                        PropCheckResult pr = prop.check_rel_transition(
                            r, k, neg_lits, /*use_self_inductive=*/true);
                        if (pr.status == LBool::UNSAT) {
                            uint32_t new_lvl = (pr.block_level == ChcPropSolver::INF_LEVEL)
                                                   ? ChcPropSolver::INF_LEVEL
                                                   : std::max<uint32_t>(pr.block_level, k + 1);
                            rel_lemmas[r][li].max_level = new_lvl;
                            prop.add_lemma(r, new_lvl, lem_form);
                            if (new_lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
                            pushed = true;
                            break;
                        }
                        // Multi-step recursive CTP over cross-location CFG edges
                        if (pr.status == LBool::SAT && ctp_tries < 2u && ctp_budget_level > 0u &&
                            num_rels >= 3u && pr.sat_clause_id < prob.clauses.size()) {
                            const HornClause& ctp_c = prob.clauses[pr.sat_clause_id];
                            if (ctp_c.body.size() == 1 && ctp_c.body[0].rel_id != r) {
                                --ctp_budget_level;
                                ++ctp_tries;
                                uint32_t brel = ctp_c.body[0].rel_id;
                                mbp::EvalFn ctp_ev = prop.make_rel_model_eval(r, pr.sat_clause_local_idx, 0);
                                std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                                Term* neg_cube = mk_conj(th, neg_lits);
                                Term* ctp_cube = project_clause_slot_mbp(
                                    ctp_c, 0, k, neg_cube, one_may, {}, ctp_ev);
                                if (ctp_cube && ctp_cube != th.true_term() && ctp_cube != th.false_term()) {
                                    std::vector<Term*> ctp_lits;
                                    flatten_conjunction(ctp_cube, ctp_lits);
                                    if (!ctp_lits.empty() && try_block_ctp(brel, k, ctp_lits, 0u)) {
                                        continue; // Retry pushing `lem_form` to k + 1!
                                    }
                                }
                            }
                        }
                        break;
                    }
                    if (!pushed) {
                        all_pushed = false;
                    }
                }
            }
            if (all_pushed && N >= 1) {
                // Fixed point F[k] == F[k+1] across ALL relations -> INDUCTIVE INVARIANT FOUND!
                ChcSolution sol;
                for (uint32_t r = 0; r < num_rels; ++r) {
                    auto inv_lits = active_lemmas_at(r, k + 1);
                    Term* inv = inv_lits.empty()
                                    ? static_cast<Term*>(th.true_term())
                                    : simplify_chc_term(th, mk_conj(th, inv_lits));
                    sol.set(r, prob.rels[r].fn, prob.rels[r].canonical_params, inv);
                }
                res.status = LBool::SAT;
                res.solution = std::move(sol);
                res.frames = export_frames(N);
                return res;
            }
        }
        if (check_inf_fixed_point()) return res;
    }

    res.status = LBool::UNKNOWN;
    res.reason_unknown = "max-level";
    res.frames = export_frames(cfg.max_level);
    return res;
}

} // namespace helix::chc
