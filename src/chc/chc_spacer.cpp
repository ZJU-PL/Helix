#include "chc/chc_spacer.hpp"

#include "chc/chc_abstraction.hpp"
#include "chc/chc_global_guide.hpp"
#include "chc/chc_prop_solver.hpp"
#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/mbp.hpp"

#include <algorithm>
#include <deque>
#include <functional>
#include <queue>
#include <sstream>
#include <unordered_set>

namespace helix::chc {

namespace {

struct Pob {
    uint32_t id = 0;
    uint32_t rel_id = 0;
    uint32_t level = 0;
    uint32_t depth = 0;
    Term* cube = nullptr; // Over prob.rels[rel_id].canonical_params
    bool closed = false;
    bool is_conjecture = false;    // May-POB from Global Guidance (never triggers query UNSAT)
    std::vector<Term*> model_vals; // Optional concrete model values over canonical_params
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

// Project a SAT model of `formulas` onto `keep_params` (eliminating `elim_vars`) using
// Helix's multi-theory MBP (DT <-> Array -> BV -> LRA/LIA + Bool) with clean EUF-safe
// fallback for uninterpreted / unprojected vars.
Term* project_cube_mbp(Theory& th,
                       const mbp::EvalFn& eval_fn,
                       const std::vector<Term*>& formulas,
                       const std::vector<TermVariable*>& keep_params,
                       const std::vector<TermVariable*>& elim_vars,
                       bool use_mbp) {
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
                            for (Term* pl : plits) {
                                if (!pl) continue;
                                if (auto cv = eval_closed_bool(pl)) {
                                    if (*cv) continue;
                                    has_closed_false = true;
                                    break;
                                }
                                kept_lits.push_back(pl);
                            }
                            if (has_closed_false) {
                                simp = nullptr;
                            } else if (kept_lits.empty()) {
                                simp = keep_params.empty() ? th.true_term() : nullptr;
                            } else {
                                bool changed = (kept_lits.size() < plits.size());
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

// Refine `pred_cube` (true under `eval_fn`) so it excludes every already-discovered ReachFact
// of `rel_id` using general half-space separators (guaranteeing strict progress on nonlinear clauses).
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
    for (size_t i = 0; i < params.size(); ++i) {
        model_vals[i] = eval_fn(params[i]);
    }

    const auto& all_rf = prop.all_reach_facts();
    std::vector<Term*> extra_lits;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_extra;

    for (uint32_t rid : rids) {
        const ReachFact& rf = all_rf[rid];
        if (rf.concrete_args.size() != params.size()) continue;

        // Check if rf satisfies pred_cube /\ extra_lits
        std::unordered_map<TermVariable*, Term*> sub;
        sub.reserve(params.size() * 2 + 1);
        for (size_t i = 0; i < params.size(); ++i) sub[params[i]] = rf.concrete_args[i];

        Term* ev_base = simplify_chc_term(th, substitute_term(th, pred_cube, sub));
        if (ev_base == th.false_term()) continue;
        bool already_excluded = false;
        for (Term* ex : extra_lits) {
            if (simplify_chc_term(th, substitute_term(th, ex, sub)) == th.false_term()) {
                already_excluded = true;
                break;
            }
        }
        if (already_excluded) continue;

        // Find a parameter where model value differs from rf and emit a general separator!
        Term* sep = nullptr;
        for (size_t i = 0; i < params.size(); ++i) {
            Term* mv = model_vals[i];
            Term* rv = rf.concrete_args[i];
            if (!mv || !rv || mv == rv || term_has_leaked_aux_symbol(mv)) continue;
            Sort* rs = params[i]->sort()->real_sort();
            if (rs->is_int_sort()) {
                Rational mr, rr;
                if (term_to_rational(mv, mr) && term_to_rational(rv, rr) && mr != rr) {
                    Sort* i2[2] = {th.int_sort(), th.int_sort()};
                    if (mr > rr) {
                        sep = th.term(th.get_function(smtlib::GEQ, i2), params[i],
                                      th.constant(rr.add(Rational::one()), th.int_sort()));
                    } else {
                        sep = th.term(th.get_function(smtlib::LEQ, i2), params[i],
                                      th.constant(rr.sub(Rational::one()), th.int_sort()));
                    }
                    break;
                }
            } else if (rs->is_real_sort()) {
                Rational mr, rr;
                if (term_to_rational(mv, mr) && term_to_rational(rv, rr) && mr != rr) {
                    Sort* r2[2] = {th.real_sort(), th.real_sort()};
                    if (mr > rr) {
                        sep = th.term(th.get_function(smtlib::GT, r2), params[i], rv);
                    } else {
                        sep = th.term(th.get_function(smtlib::LT, r2), params[i], rv);
                    }
                    break;
                }
            } else if (rs->is_bool_sort()) {
                sep = (mv == th.true_term()) ? static_cast<Term*>(params[i])
                                             : th.mk_not(params[i]);
                break;
            } else if (!term_has_leaked_aux_symbol(rv)) {
                sep = th.mk_not(th.mk_eq(params[i], rv));
                break;
            }
        }
        if (sep && seen_extra.insert(sep).second) {
            extra_lits.push_back(sep);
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

    // Compact delta-style lemma store per relation (each lemma stored once with its max_level).
    std::vector<std::vector<LemmaEntry>> rel_lemmas(num_rels);
    std::vector<std::unordered_map<Term*, size_t, TermPtrHash, TermPtrEq>> lemma_idx_map(num_rels);

    // Per-relation sliding history for constant-drift widening (ablation fallback).
    std::vector<std::unordered_map<std::string, DriftBucket>> drift_buckets(num_rels);
    // Global Guidance engine (LemmaCluster, ConvexClosure, Subsume, Conjecture).
    const bool gg_enabled =
        cfg.use_global_guidance && (prob.has_ints() || prob.has_reals()) && !prob.has_bv();
    const bool prob_is_linear = prob.is_linear();
    GuidanceConfig gg_cfg;
    gg_cfg.cluster_threshold = cfg.gg_cluster_threshold;
    gg_cfg.max_clusters_per_rel = cfg.gg_max_clusters_per_rel;
    ChcGlobalGuide guide(prob, gg_cfg);
    uint32_t gg_may_pobs_spawned = 0;
    uint32_t gg_verifications = 0;
    const uint32_t gg_max_verifications = 256u;
    uint32_t init_inf_checks = 0;
    // Track recently failed candidate cubes per relation to avoid redundant probes:
    // key -> res.lemmas_learned count when last rejected.
    std::vector<std::unordered_map<std::string, uint32_t>> gg_failed_cache(num_rels);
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
            init_inf_checks < 20u && prop.head_clauses(rid).size() <= 4 && cparams.size() <= 8) {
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
    // nonlinear clauses (with concrete ReachFacts on MUST slots and frame constraints on MAY slots).
    auto project_clause_slot_mbp = [&](const HornClause& c,
                                       size_t target_bi,
                                       uint32_t body_lvl,
                                       Term* head_cube,
                                       std::span<const int8_t> slot_modes,
                                       std::span<const uint32_t> must_rids,
                                       const mbp::EvalFn& eval_fn) -> Term* {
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
            } else if (body_lvl > 0) {
                Term* ff = frame_formula(c.body[j].rel_id, body_lvl, c.body[j].args);
                if (ff && ff != th.true_term()) pforms.push_back(ff);
            }
        }

        for (size_t a = 0; a < bparams.size() && a < tb.args.size(); ++a) {
            pforms.push_back(th.mk_eq(bparams[a], tb.args[a]));
        }

        Term* cube = project_cube_mbp(th, eval_fn, pforms, bparams, c.vars, cfg.use_mbp);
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
    // Global Guidance Verification, Refinement, Absorption & Targeted May-POBs
    // =========================================================================
    auto run_global_guidance = [&](uint32_t rel_id,
                                   uint32_t body_lvl,
                                   uint32_t learned_lvl,
                                   const std::vector<GuidanceCandidate>& candidates,
                                   const std::string& triggered_key,
                                   std::span<Term* const> bad_cube_lits,
                                   std::span<Term* const> bad_model_vals) -> bool {
        if (candidates.empty() || gg_verifications >= gg_max_verifications) return false;
        if (timeout && timeout->is_termination_requested()) return false;
        const bool compact_rel = prob_is_linear && prop.head_clauses(rel_id).size() <= 6;
        if (!compact_rel && prop.head_clauses(rel_id).size() > 6) return false;
        const uint32_t max_cands_here = compact_rel ? 10u : 6u;
        const uint32_t max_refine_here = compact_rel ? 3u : 1u;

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
            Term* wlem = simplify_chc_term(th, th.mk_not(mk_conj(th, cur)));
            uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL ||
                                probe_lvl == ChcPropSolver::INF_LEVEL)
                                   ? ChcPropSolver::INF_LEVEL
                                   : std::max<uint32_t>(cur_lvl, probe_lvl + 1);
            return add_lemma_up_to(target_rel, eff_lvl, wlem);
        };

        // Cycle-free cross-relation CTG propagation (up to 6 hops across multi-phase chains).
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
                if (gg_verifications >= gg_max_verifications) break;
                ++gg_verifications;
                out_pr = prop.check_rel_transition(
                    cur_rel, probe_lvl, cur_cand, /*use_self_inductive=*/true);
                if (out_pr.status == LBool::UNSAT) {
                    ok = true;
                    break;
                }
                if (out_pr.status != LBool::SAT || hop_depth == 0) break;
                const HornClause& sc = prob.clauses[out_pr.sat_clause_id];
                if (sc.body.size() != 1) break;
                uint32_t b_rel = sc.body[0].rel_id;
                if (b_rel == cur_rel) {
                    // Self-loop fired on an intermediate relation (e.g. `inv2` in a multi-phase chain):
                    // check if a single literal of its MBP predecessor is self-inductive at INF_LEVEL
                    // (e.g. `A >= C` guard on `inv2` enabling `B >= A`!).
                    mbp::EvalFn sev = prop.make_rel_model_eval(cur_rel, out_pr.sat_clause_local_idx, 0);
                    std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                    Term* pre_c = project_clause_slot_mbp(
                        sc, 0, probe_lvl, mk_conj(th, cur_cand), one_may, {}, sev);
                    std::vector<Term*> pre_ls;
                    flatten_conjunction(pre_c, pre_ls);
                    bool helped = false;
                    for (Term* pl : pre_ls) {
                        if (timeout && timeout->is_termination_requested()) break;
                        if (gg_verifications >= gg_max_verifications) break;
                        if (std::find(cur_cand.begin(), cur_cand.end(), pl) != cur_cand.end()) continue;
                        Term* one[1] = {pl};
                        ++gg_verifications;
                        PropCheckResult hr = prop.check_rel_transition(
                            cur_rel, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                        if (hr.status == LBool::UNSAT) {
                            if (add_lemma_up_to(cur_rel, ChcPropSolver::INF_LEVEL,
                                                simplify_chc_term(th, th.mk_not(pl)))) {
                                helped = true;
                            }
                        }
                    }
                    if (helped) continue;
                    break;
                }
                if (active_rels.count(b_rel)) break;

                mbp::EvalFn pev = prop.make_rel_model_eval(cur_rel, out_pr.sat_clause_local_idx, 0);
                std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                Term* up_cube = project_clause_slot_mbp(
                    sc, 0, probe_lvl, mk_conj(th, cur_cand), one_may, {}, pev);
                std::vector<Term*> up_lits;
                flatten_conjunction(up_cube, up_lits);
                if (up_lits.empty()) break;

                PropCheckResult up_pr;
                if (!probe_cross_rel(b_rel, up_lits, probe_lvl, hop_depth - 1, up_pr)) break;
                if (!shrink_and_absorb(b_rel, probe_lvl, up_lits, up_pr)) break;
            }
            active_rels.erase(cur_rel);
            return ok;
        };

        // Try verifying a single candidate cube at `probe_lvl` with bounded CEG refinement:
        //  (1) Init counterexample separation (phase guards + variable bounds)
        //  (2) Self-loop single-literal INF helper + 2-clause mutual inductiveness
        //  (3) Cross-relation CTG propagation
        auto verify_cand_at_level = [&](const std::vector<Term*>& init_cand,
                                        uint32_t probe_lvl,
                                        bool& out_passed_init,
                                        std::vector<Term*>& out_best_init_safe) -> bool {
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
                if (gg_verifications >= gg_max_verifications) return false;
                ++gg_verifications;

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
                        if (gg_verifications >= gg_max_verifications) return false;
                        std::vector<Term*> ext = base_cur;
                        ext.push_back(sep);
                        ++gg_verifications;
                        PropCheckResult er = prop.check_rel_transition(
                            rel_id, probe_lvl, ext, /*use_self_inductive=*/true);
                        if (er.status == LBool::UNSAT) {
                            if (shrink_and_absorb(rel_id, probe_lvl, ext, er)) return true;
                            return false;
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

                if (sc.body.size() != 1) break;
                uint32_t b_rel = sc.body[0].rel_id;

                // Case B: Upstream relation in multi-phase chain -> cross-relation CTG propagation!
                if (b_rel != rel_id) {
                    PropCheckResult cr;
                    if (probe_cross_rel(rel_id, cur, probe_lvl, 6, cr)) {
                        if (shrink_and_absorb(rel_id, probe_lvl, cur, cr)) return true;
                    }
                    break;
                }

                // Case C: Self-loop counterexample -> extract predecessor cube `pre_lits` via MBP!
                mbp::EvalFn pev = prop.make_rel_model_eval(rel_id, pr.sat_clause_local_idx, 0);
                std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                Term* pre_cube = project_clause_slot_mbp(
                    sc, 0, probe_lvl, mk_conj(th, cur), one_may, {}, pev);
                std::vector<Term*> pre_lits;
                flatten_conjunction(pre_cube, pre_lits);
                if (pre_lits.empty() || pre_lits.size() > 8) break;

                // C1: Check if any single literal of `pre_lits` (or a 1-step FM/transitivity
                //     consequence of two linear literals in `pre_lits`, e.g. `a <= 4999 /\ b <= a => b <= 4999`)
                //     is independently self-inductive at INF_LEVEL!
                std::vector<Term*> helper_cands = pre_lits;
                if (compact_rel && pre_lits.size() >= 2 && pre_lits.size() <= 5) {
                    std::vector<NormAtom> pnas;
                    if (decompose_cube_atoms(pre_lits, pnas)) {
                        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen_h(
                            helper_cands.begin(), helper_cands.end());
                        for (size_t i = 0; i < pnas.size(); ++i) {
                            if (pnas[i].kind != GuideAtomKind::LinLeq && pnas[i].kind != GuideAtomKind::LinLt) continue;
                            for (size_t j = i + 1; j < pnas.size(); ++j) {
                                if (pnas[j].kind != GuideAtomKind::LinLeq && pnas[j].kind != GuideAtomKind::LinLt) continue;
                                if (pnas[i].is_int != pnas[j].is_int) continue;
                                // Find a shared variable with opposite-sign coefficients to cancel.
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
                                    GuideAtomKind ck = (!pnas[i].is_int && is_strict)
                                                           ? GuideAtomKind::LinLt
                                                           : GuideAtomKind::LinLeq;
                                    NormAtom cna;
                                    if (normalize_linear_atom(std::move(comb), ck, pnas[i].is_int, false, cna)) {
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
                    if (gg_verifications >= gg_max_verifications) break;
                    if (std::find(cur.begin(), cur.end(), pl) != cur.end()) continue;
                    Term* one[1] = {pl};
                    ++gg_verifications;
                    PropCheckResult hr = prop.check_rel_transition(
                        rel_id, ChcPropSolver::INF_LEVEL, one, /*use_self_inductive=*/true);
                    if (hr.status == LBool::UNSAT) {
                        Term* hlem = simplify_chc_term(th, th.mk_not(pl));
                        if (add_lemma_up_to(rel_id, ChcPropSolver::INF_LEVEL, hlem)) {
                            learned_helper = true;
                        }
                    }
                }
                if (learned_helper) continue; // Retry `cur` immediately with the new helper invariant!

                // C2: 2-clause Mutual Inductiveness check `not(cur \/ pre_cube)`!
                //     (Handles alternating-phase loops like `A=1 => C<=B` <-> `A=-1 => C<=B-1`!)
                if (compact_rel && cur.size() <= 4 && pre_lits.size() <= 4 &&
                    gg_verifications < gg_max_verifications) {
                    Term* disj_bad = simplify_chc_term(
                        th, th.mk_or(mk_conj(th, cur), mk_conj(th, pre_lits)));
                    if (disj_bad && disj_bad != th.true_term() && disj_bad != th.false_term()) {
                        Term* one_disj[1] = {disj_bad};
                        ++gg_verifications;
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
                            if (a1 || a2) return true;
                        }
                    }
                }

                // C3: If probing at finite level `body_lvl >= 1`, try blocking `pre_lits` at `body_lvl - 1`!
                if (compact_rel && probe_lvl != ChcPropSolver::INF_LEVEL && probe_lvl >= 1 &&
                    gg_verifications < gg_max_verifications) {
                    ++gg_verifications;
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

        bool any_absorbed = false;
        uint32_t cands_tried = 0;
        const uint32_t primary_probe_lvl =
            (compact_rel || learned_lvl == ChcPropSolver::INF_LEVEL) ? ChcPropSolver::INF_LEVEL
                                                                     : body_lvl;
        for (const GuidanceCandidate& gc : candidates) {
            if (cands_tried >= max_cands_here || gg_verifications >= gg_max_verifications) break;
            if (timeout && timeout->is_termination_requested()) break;
            ++cands_tried;

            bool passed_init = false;
            std::vector<Term*> best_init_safe;
            // On compact linear relations, try global INF_LEVEL inductiveness first;
            // on nonlinear / multi-clause relations, probe at `primary_probe_lvl` so we never
            // instantiate dozens of unused clause solvers at body_lvl == 0!
            if (verify_cand_at_level(gc.cube_lits, primary_probe_lvl, passed_init, best_init_safe)) {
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

            // If INF_LEVEL passed Init but failed Trans, try absorbing at finite `body_lvl` (when >= 1).
            if (primary_probe_lvl == ChcPropSolver::INF_LEVEL && passed_init &&
                body_lvl >= 1 && body_lvl != ChcPropSolver::INF_LEVEL) {
                const auto& probe_vec = best_init_safe.empty() ? gc.cube_lits : best_init_safe;
                bool dummy_init = false;
                std::vector<Term*> dummy_safe;
                if (verify_cand_at_level(probe_vec, body_lvl, dummy_init, dummy_safe)) {
                    any_absorbed = true;
                    if (!triggered_key.empty()) guide.mark_cluster_subsumed(rel_id, triggered_key);
                    if (bad_cube_lits.empty() ||
                        prop.is_blocked_in_frame(rel_id, body_lvl + 1, bad_cube_lits) == LBool::UNSAT) {
                        break;
                    }
                    continue;
                }
            }

            // Targeted May-POB fallback: if a high-priority conjecture passed Init cleanly on a
            // compact linear relation but needs multi-step backward refinement, enqueue it as a
            // bounded conjecture may-POB!
            if (compact_rel && passed_init && gc.allow_may_pob && gc.priority <= 1 &&
                active_pobs_ptr != nullptr && active_pq_ptr != nullptr &&
                active_total_pobs_ptr != nullptr &&
                gg_may_pobs_spawned < cfg.gg_max_may_pobs &&
                *active_total_pobs_ptr < cfg.max_pobs) {
                const auto& spawn_vec = best_init_safe.empty() ? gc.cube_lits : best_init_safe;
                Term* spawn_cube = simplify_chc_term(th, mk_conj(th, spawn_vec));
                uint32_t spawn_lvl = std::min<uint32_t>(
                    std::max<uint32_t>(1u, active_frontier_N),
                    std::max<uint32_t>(1u, body_lvl + 1));
                if (spawn_cube && spawn_cube != th.true_term() && spawn_cube != th.false_term() &&
                    prop.is_blocked_in_frame(rel_id, spawn_lvl, spawn_vec) != LBool::UNSAT) {
                    uint32_t mpid = static_cast<uint32_t>(active_pobs_ptr->size());
                    std::vector<Term*> mvals(bad_model_vals.begin(), bad_model_vals.end());
                    active_pobs_ptr->push_back(
                        Pob{mpid, rel_id, spawn_lvl, 1, spawn_cube, false, /*is_conjecture=*/true, std::move(mvals)});
                    active_pq_ptr->push(mpid);
                    ++(*active_total_pobs_ptr);
                    ++gg_may_pobs_spawned;
                }
            }
        }
        return any_absorbed;
    };

    // Inductive generalization: UNSAT-core shrink -> MIC + CTG -> optional IUC/interpolation!
    // Returns (generalized lemma, valid max level).
    std::function<std::pair<Term*, uint32_t>(uint32_t, uint32_t, const std::vector<Term*>&,
                                             const std::vector<size_t>&, uint32_t, uint32_t,
                                             std::span<Term* const>)>
        generalize_blocked_cube =
            [&](uint32_t rel_id,
                uint32_t body_lvl,
                const std::vector<Term*>& orig_lits,
                const std::vector<size_t>& init_core_indices,
                uint32_t init_block_lvl,
                uint32_t ctg_depth,
                std::span<Term* const> pob_model_vals) -> std::pair<Term*, uint32_t> {
        // 0. Fast inductive-literal check at body_lvl == 0: before Init's arbitrary UNSAT core
        //    discards a multi-variable relational literal in favor of a transient loop-bound literal
        //    (e.g. `D >= 2*E` vs `A + B < D`), test whether any single literal in `orig_lits` is
        //    already self-inductive at INF_LEVEL!
        std::vector<Term*> lits;
        uint32_t cur_lvl = (init_block_lvl == 0) ? (body_lvl + 1) : init_block_lvl;
        bool found_single_ind = false;
        if (ctg_depth == 0 && body_lvl == 0 && orig_lits.size() >= 2 && orig_lits.size() <= 6 &&
            init_block_lvl != ChcPropSolver::INF_LEVEL) {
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
        if (!found_single_ind) {
            lits.reserve(init_core_indices.size());
            for (size_t idx : init_core_indices) {
                if (idx < orig_lits.size()) lits.push_back(orig_lits[idx]);
            }
        }
        if (lits.empty()) {
            return {th.false_term(), cur_lvl};
        }

        // 2. MIC + CTG literal dropping with relative-inductiveness checks
        constexpr uint32_t MAX_CTGS_PER_LIT = 3;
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
                if (!cfg.use_ctg || ctg_depth >= cfg.max_ctg_depth ||
                    body_lvl == 0 || ctg_tries >= MAX_CTGS_PER_LIT) {
                    break;
                }
                const HornClause& sc = prob.clauses[dr.sat_clause_id];
                if (sc.body.empty()) break; // Fact counterexample cannot be blocked

                // Extract ALL CTG predecessor cubes FIRST while `rel_id`'s SAT model is still active!
                // (Checking `b_rel` when `b_rel == rel_id` overwrites `rel_id`'s solver model.)
                Term* cand_cube = mk_conj(th, cand);
                size_t slots_to_try = (sc.body.size() == 1) ? 1u : std::min<size_t>(sc.body.size(), 2u);
                std::vector<std::pair<uint32_t, std::vector<Term*>>> ctg_candidates;
                ctg_candidates.reserve(slots_to_try);
                std::vector<int8_t> all_may(sc.body.size(), ChcPropSolver::SLOT_MAY);
                for (size_t bi = 0; bi < slots_to_try; ++bi) {
                    mbp::EvalFn ctg_eval = prop.make_rel_model_eval(
                        rel_id, dr.sat_clause_local_idx, static_cast<int>(bi));
                    Term* ctg_cube = project_clause_slot_mbp(
                        sc, bi, body_lvl, cand_cube, all_may, {}, ctg_eval);
                    std::vector<Term*> ctg_lits;
                    flatten_conjunction(ctg_cube, ctg_lits);
                    ctg_candidates.emplace_back(sc.body[bi].rel_id, std::move(ctg_lits));
                }

                bool blocked_any_ctg = false;
                for (const auto& [b_rel, ctg_lits] : ctg_candidates) {
                    PropCheckResult cr = prop.check_rel_transition(
                        b_rel, body_lvl - 1, ctg_lits, /*use_self_inductive=*/true);
                    if (cr.status == LBool::UNSAT) {
                        auto [ctg_lem, ctg_lvl] = generalize_blocked_cube(
                            b_rel, body_lvl - 1, ctg_lits, cr.core_indices, cr.block_level,
                            ctg_depth + 1, {});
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

        Term* mic_lemma = simplify_chc_term(th, th.mk_not(mk_conj(th, lits)));

        // 3. Optional IUC / Craig interpolation over ALL defining clauses of `rel_id` at `body_lvl`
        //    to synthesize linear-combination lemmas (e.g. a*x + b*y >= c) when MIC left >= 2 literals.
        //    Rate-limited with exponential backoff on misses so failed proof calls never stall Spacer.
        bool try_interp = cfg.use_interp_gen && ctg_depth == 0 && lits.size() >= 2 &&
                          cur_lvl != ChcPropSolver::INF_LEVEL && !prob.has_bv() &&
                          (prob.has_ints() || prob.has_reals()) &&
                          prob.rels[rel_id].arity() <= 16 &&
                          prop.head_clauses(rel_id).size() <= 6 &&
                          interp_calls_total < 40;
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
                if (c.constraint && dag_size(c.constraint) > 256) {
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

            if (!branches.empty() && total_frame_lits <= 24 && total_branch_nodes <= 320 &&
                (!timeout || !timeout->is_termination_requested())) {
                ++interp_calls_total;
                TimeoutHandler itp_to;
                int64_t budget_ms = 25;
                if (timeout && timeout->has_timeout()) {
                    budget_ms = std::min<int64_t>(budget_ms, std::max<int64_t>(1, timeout->remaining_ms() / 8));
                }
                itp_to.set_timeout_ms(budget_ms);

                Term* itp = ChcTreeInterpolator::compute_binary_cut_interpolant(
                    th, mk_disj(th, branches), mk_conj(th, lits), params, &itp_to, cfg.sat_solver);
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
                interp_skip_countdown = std::min<uint32_t>(16u, 1u << std::min<uint32_t>(interp_fail_streak, 4u));
            }
        }

        // Record for Global Guidance (or legacy constant-drift widening when ablated).
        if (ctg_depth == 0) {
            uint32_t eff_lvl = (cur_lvl == ChcPropSolver::INF_LEVEL)
                                   ? ChcPropSolver::INF_LEVEL
                                   : std::max<uint32_t>(cur_lvl, body_lvl + 1);
            add_lemma_up_to(rel_id, eff_lvl, mic_lemma);
            if (cfg.use_global_guidance && (prob.has_ints() || prob.has_reals()) && !prob.has_bv()) {
                std::vector<GuidanceCandidate> gg_cands;
                std::string trig_key;
                guide.observe_lemma(rel_id, eff_lvl, lits, orig_lits, pob_model_vals,
                                    gg_cands, &trig_key);
                if (!gg_cands.empty()) {
                    run_global_guidance(rel_id, body_lvl, eff_lvl, gg_cands, trig_key,
                                        orig_lits, pob_model_vals);
                }
            } else {
                try_constant_drift_widening(rel_id, body_lvl, eff_lvl, lits);
            }
        }

        return {mic_lemma, cur_lvl};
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
                                            uint32_t child_depth,
                                            bool child_is_conjecture,
                                            std::vector<Pob>& pobs,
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
            mbp::EvalFn ev = is_query
                                 ? prop.make_query_model_eval(rel_or_qidx, static_cast<int>(target_k))
                                 : prop.make_rel_model_eval(rel_or_qidx, clause_local_idx, static_cast<int>(target_k));
            Term* pred_cube = project_clause_slot_mbp(
                c, target_k, body_lvl, head_cube, modes, must_rids, ev);
            std::vector<Term*> mvals = (gg_enabled && prob_is_linear)
                                           ? extract_rel_model_vals(prob, c.body[target_k].rel_id, ev)
                                           : std::vector<Term*>{};
            uint32_t npid = static_cast<uint32_t>(pobs.size());
            pobs.push_back(Pob{npid, c.body[target_k].rel_id, body_lvl, child_depth, pred_cube,
                               false, child_is_conjecture, std::move(mvals)});
            pq.push(npid);
            ++total_pobs_created;
        };

        // Pass 1: Prefer (m - 1) MUST slots + 1 (MAY & !MUST) slot so MBP fixes m-1 slots to ReachFacts!
        for (size_t k = 0; k < m; ++k) {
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

        // Pass 2: Complete partition scan: prefix [0..k-1] MUST, slot k (MAY & !MUST), suffix [k+1..m-1] MAY.
        // Try largest k first to reuse as many existing ReachFacts as possible.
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

        std::vector<Pob> pobs;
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
                if (prop.check_query_must(qi, r_children)) {
                    res.status = LBool::UNSAT;
                    res.cex = build_cex_from_reach(qci, r_children);
                    res.frames = export_frames(N);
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

                pobs.clear();
                std::priority_queue<uint32_t, std::vector<uint32_t>, PobCmp> pq(PobCmp{&pobs});
                active_pobs_ptr = &pobs;
                active_pq_ptr = &pq;
                active_total_pobs_ptr = &total_pobs_created;
                active_frontier_N = N;

                if (qc.body.size() == 1) {
                    mbp::EvalFn qev = prop.make_query_model_eval(qi, 0);
                    std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                    Term* cube = project_clause_slot_mbp(qc, 0, N, nullptr, one_may, {}, qev);
                    std::vector<Term*> qmvals = (gg_enabled && prob_is_linear)
                                                    ? extract_rel_model_vals(prob, qc.body[0].rel_id, qev)
                                                    : std::vector<Term*>{};
                    uint32_t pid = static_cast<uint32_t>(pobs.size());
                    pobs.push_back(Pob{pid, qc.body[0].rel_id, N, 1, cube, false, false, std::move(qmvals)});
                    pq.push(pid);
                    ++total_pobs_created;
                } else {
                    if (!expand_nonlinear_predecessor(
                            true, qi, 0, qci, N, nullptr, {}, 1, false, pobs, pq, total_pobs_created)) {
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = "nonlinear-query-split-failed";
                        res.frames = export_frames(N);
                        return res;
                    }
                }

                bool progressed = false;
                while (!pq.empty()) {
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

                    uint32_t pid = pq.top();
                    pq.pop();
                    if (pobs[pid].closed) continue;

                    const uint32_t rel_id = pobs[pid].rel_id;
                    const uint32_t lvl = pobs[pid].level;
                    Term* cube = pobs[pid].cube;
                    const uint32_t depth = pobs[pid].depth;
                    const bool is_conj = pobs[pid].is_conjecture;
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
                        pobs[pid].closed = true;
                        continue;
                    }

                    // Global Guidance POB observation: detect drifting backward POB chains
                    // on compact linear relations before local UNSAT cores strip multi-var relations!
                    if (gg_enabled && prob_is_linear && !is_conj &&
                        prop.head_clauses(rel_id).size() <= 6) {
                        std::vector<GuidanceCandidate> pob_cands;
                        std::string pob_trig_key;
                        guide.observe_pob(rel_id, lvl, cube_lits, pob_mvals,
                                          pob_cands, &pob_trig_key);
                        if (!pob_cands.empty()) {
                            run_global_guidance(rel_id, lvl > 0 ? lvl - 1 : 0u, lvl, pob_cands,
                                                pob_trig_key, cube_lits, pob_mvals);
                            // Check if Global Guidance already blocked this POB!
                            if (prop.is_blocked_in_frame(rel_id, lvl, cube_lits, &frame_blk_lvl) == LBool::UNSAT) {
                                pobs[pid].closed = true;
                                progressed = true;
                                continue;
                            }
                        }
                    }

                    // Incremental concrete MUST check (facts or discovered ReachFacts)
                    uint32_t reached_cid = UINT32_MAX;
                    std::vector<uint32_t> ch_rids;
                    std::vector<Term*> hvals;
                    if (prop.check_rel_must(rel_id, cube_lits, reached_cid, ch_rids, hvals)) {
                        prop.add_reach_fact(rel_id, reached_cid, std::move(hvals), std::move(ch_rids));
                        pobs[pid].closed = true;
                        if (!is_conj) progressed = true;

                        // Immediately check if REAL query is now concretely reachable!
                        std::vector<uint32_t> qr_ch;
                        if (prop.check_query_must(qi, qr_ch)) {
                            res.status = LBool::UNSAT;
                            res.cex = build_cex_from_reach(qci, qr_ch);
                            res.frames = export_frames(N);
                            return res;
                        }
                        continue;
                    }

                    // Persistent per-relation transition check across ALL defining clauses at `lvl - 1`
                    PropCheckResult tr = prop.check_rel_transition(
                        rel_id, lvl - 1, cube_lits, /*use_self_inductive=*/false);
                    if (tr.status == LBool::UNKNOWN) {
                        if (is_conj) {
                            pobs[pid].closed = true;
                            continue;
                        }
                        res.status = LBool::UNKNOWN;
                        res.reason_unknown = (timeout && timeout->is_termination_requested())
                                                 ? (timeout->is_cancelled() ? "cancelled" : "timeout")
                                                 : "solver-unknown";
                        res.frames = export_frames(N);
                        return res;
                    }

                    if (tr.status == LBool::UNSAT) {
                        auto [lemma, block_lvl] = generalize_blocked_cube(
                            rel_id, lvl - 1, cube_lits, tr.core_indices, tr.block_level, 0, pob_mvals);
                        uint32_t eff_lvl = (block_lvl == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(block_lvl, lvl);
                        add_lemma_up_to(rel_id, eff_lvl, lemma);
                        pobs[pid].closed = true;
                        progressed = true;

                        if (!is_conj && eff_lvl != ChcPropSolver::INF_LEVEL && eff_lvl < N) {
                            uint32_t next_lvl = eff_lvl + 1;
                            uint32_t npid = static_cast<uint32_t>(pobs.size());
                            pobs.push_back(Pob{npid, rel_id, next_lvl, depth, cube, false, false, pob_mvals});
                            pq.push(npid);
                            ++total_pobs_created;
                        }
                    } else {
                        // Defining clause `tr.sat_clause_id` fired at `lvl - 1`!
                        const HornClause& hc = prob.clauses[tr.sat_clause_id];
                        if (hc.body.empty()) {
                            std::vector<Term*> fvals;
                            if (prop.eval_rel_head_ground(rel_id, tr.sat_clause_local_idx, fvals)) {
                                prop.add_reach_fact(rel_id, tr.sat_clause_id, std::move(fvals), {});
                                pobs[pid].closed = true;
                                if (!is_conj) progressed = true;
                                std::vector<uint32_t> qr_ch;
                                if (prop.check_query_must(qi, qr_ch)) {
                                    res.status = LBool::UNSAT;
                                    res.cex = build_cex_from_reach(qci, qr_ch);
                                    res.frames = export_frames(N);
                                    return res;
                                }
                                continue;
                            }
                            if (is_conj) {
                                pobs[pid].closed = true;
                                continue;
                            }
                            res.status = LBool::UNKNOWN;
                            res.reason_unknown = "non-ground-fact-eval";
                            res.frames = export_frames(N);
                            return res;
                        }

                        // Bound conjecture may-POB expansion depth so speculative POBs never dominate.
                        if (is_conj && depth >= 3) {
                            pobs[pid].closed = true;
                            continue;
                        }

                        // Re-enqueue current POB after predecessor(s) are processed.
                        pq.push(pid);

                        if (hc.body.size() == 1) {
                            mbp::EvalFn hev = prop.make_rel_model_eval(rel_id, tr.sat_clause_local_idx, 0);
                            std::vector<int8_t> one_may{ChcPropSolver::SLOT_MAY};
                            Term* pred_cube = project_clause_slot_mbp(
                                hc, 0, lvl - 1, cube, one_may, {}, hev);
                            std::vector<Term*> pmvals = (gg_enabled && prob_is_linear)
                                                            ? extract_rel_model_vals(prob, hc.body[0].rel_id, hev)
                                                            : std::vector<Term*>{};
                            uint32_t npid = static_cast<uint32_t>(pobs.size());
                            pobs.push_back(Pob{npid, hc.body[0].rel_id, lvl - 1, depth + 1, pred_cube,
                                               false, is_conj, std::move(pmvals)});
                            pq.push(npid);
                            ++total_pobs_created;
                        } else {
                            if (!expand_nonlinear_predecessor(
                                    false, rel_id, tr.sat_clause_local_idx, tr.sat_clause_id,
                                    lvl - 1, cube, cube_lits, depth + 1, is_conj, pobs, pq, total_pobs_created)) {
                                if (is_conj) {
                                    pobs[pid].closed = true;
                                    continue;
                                }
                                res.status = LBool::UNKNOWN;
                                res.reason_unknown = "nonlinear-split-failed";
                                res.frames = export_frames(N);
                                return res;
                            }
                        }
                    }
                }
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
        // cascade-promote any downstream lemmas (e.g., 0-ary `fail = false` or sequential phases)
        // that are now inductive modulo F[INF_LEVEL], then check if F[INF_LEVEL] blocks all queries!
        auto check_inf_fixed_point = [&]() -> bool {
            if (!has_new_inf_lemma) return false;
            has_new_inf_lemma = false;
            // Bounded fixed-point promotion pass at INF_LEVEL for compact linear relations / 0-ary `fail`.
            if (prob_is_linear) {
                for (uint32_t pass = 0; pass < std::min<uint32_t>(num_rels + 1, 6u); ++pass) {
                    bool promoted = false;
                    for (uint32_t r = 0; r < num_rels; ++r) {
                        if (prob.rels[r].arity() > 0 &&
                            (prop.head_clauses(r).size() > 4 || prob.rels[r].arity() > 8)) {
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

        // 2. Incremental frame propagation & inductive fixed-point detection!
        for (uint32_t k = 1; k <= N; ++k) {
            if (timeout && timeout->is_termination_requested()) {
                res.status = LBool::UNKNOWN;
                res.reason_unknown = timeout->is_cancelled() ? "cancelled" : "timeout";
                res.frames = export_frames(N);
                return res;
            }
            bool all_pushed = true;
            for (uint32_t r = 0; r < num_rels; ++r) {
                for (LemmaEntry& le : rel_lemmas[r]) {
                    if (le.max_level != k) continue; // Already pushed to >= k+1 or INF_LEVEL!
                    std::vector<Term*> neg_lits;
                    negate_lemma_to_cube_lits(th, le.formula, neg_lits);
                    PropCheckResult pr = prop.check_rel_transition(
                        r, k, neg_lits, /*use_self_inductive=*/true);
                    if (pr.status == LBool::UNSAT) {
                        uint32_t new_lvl = (pr.block_level == ChcPropSolver::INF_LEVEL)
                                               ? ChcPropSolver::INF_LEVEL
                                               : std::max<uint32_t>(pr.block_level, k + 1);
                        le.max_level = new_lvl;
                        prop.add_lemma(r, new_lvl, le.formula);
                        if (new_lvl == ChcPropSolver::INF_LEVEL) has_new_inf_lemma = true;
                    } else {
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
