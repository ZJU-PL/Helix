#include "chc/chc_tpa.hpp"

#include "chc/chc_abstraction.hpp"
#include "chc/chc_pred_store.hpp"
#include "chc/chc_tree_interp.hpp"
#include "chc/chc_verifier.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "model/mbp/lra_qe.hpp"
#include "model/mbp/mbp.hpp"

#include <algorithm>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace helix::chc {

namespace {

// =========================================================================
// Shared Utilities
// =========================================================================

class ScopedSliceTimeout final : public TimeoutHandler {
public:
    ScopedSliceTimeout(const TimeoutHandler* parent, int64_t slice_ms) : parent_(parent) {
        int64_t eff_ms = slice_ms;
        if (parent_ && parent_->has_timeout()) {
            int64_t rem = parent_->remaining_ms();
            eff_ms = (eff_ms > 0) ? std::min(eff_ms, rem) : rem;
        }
        if (eff_ms > 0) set_timeout_ms(eff_ms);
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

bool is_timed_out(const TimeoutHandler* timeout) {
    return timeout && timeout->is_termination_requested();
}

Term* default_const_for_sort(Theory& th, Sort* s) {
    if (!s) return nullptr;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort()) return th.false_term();
    if (rs->is_int_sort()) return th.numeral(0, rs);
    if (rs->is_real_sort()) return th.constant(Rational::zero(), rs);
    if (rs->is_bitvec_sort()) return th.bitvec_const(BigInt(0), rs->bitvec_width());
    return nullptr;
}

bool sort_supported_for_ts(Sort* s, bool allow_bv) {
    if (!s) return false;
    Sort* rs = s->real_sort();
    if (rs->is_bool_sort() || rs->is_int_sort() || rs->is_real_sort()) return true;
    if (allow_bv && rs->is_bitvec_sort()) return true;
    return false;
}

bool is_pure_over_vars(const Term* t, const std::unordered_set<TermVariable*>& allowed) {
    if (!t || term_has_leaked_aux_symbol(t)) return false;
    for (TermVariable* fv : t->free_vars()) {
        if (!allowed.count(fv)) return false;
    }
    return true;
}

// Compute the unshared tree node count of `root` (saturated at `cap + 1`) in O(dag_size) time.
// Prevents exponentially shared resolution DAGs from exploding when formatted as SMT-LIB2 models.
size_t bounded_tree_size(const Term* root, size_t cap) {
    if (!root) return 0;
    std::unordered_map<const Term*, size_t> memo;
    std::function<size_t(const Term*)> go = [&](const Term* t) -> size_t {
        if (!t) return 0;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        size_t sz = 1;
        if (t->is_application()) {
            for (Term* p : t->as_app()->parameters()) {
                size_t c = go(p);
                if (c > cap || sz > cap - c) {
                    sz = cap + 1;
                    break;
                }
                sz += c;
            }
        } else if (t->is_let()) {
            for (Term* v : t->as_let()->values()) {
                size_t c = go(v);
                if (c > cap || sz > cap - c) {
                    sz = cap + 1;
                    break;
                }
                sz += c;
            }
            if (sz <= cap) {
                size_t c = go(t->as_let()->subterm());
                sz = (c > cap || sz > cap - c) ? (cap + 1) : (sz + c);
            }
        } else if (t->is_annotated()) {
            sz = go(t->as_annot()->subterm());
        }
        memo[t] = sz;
        return sz;
    };
    return go(root);
}

Term* rename_state_vars(Theory& th, Term* formula,
                        const std::vector<TermVariable*>& from_vars,
                        const std::vector<TermVariable*>& to_vars,
                        const std::vector<TermVariable*>& local_vars = {},
                        std::string_view local_prefix = "loc") {
    if (!formula) return th.true_term();
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(from_vars.size() + local_vars.size() + 1);
    const size_t n = std::min(from_vars.size(), to_vars.size());
    for (size_t i = 0; i < n; ++i) {
        subst[from_vars[i]] = to_vars[i];
    }
    for (TermVariable* lv : local_vars) {
        if (!subst.count(lv)) {
            subst[lv] = th.create_fresh_term_variable(local_prefix, lv->sort());
        }
    }
    return simplify_chc_term(th, substitute_term(th, formula, subst));
}

Term* rename_state_and_primed(Theory& th, Term* formula,
                              const std::vector<TermVariable*>& x_from,
                              const std::vector<TermVariable*>& x_to,
                              const std::vector<TermVariable*>& xp_from,
                              const std::vector<TermVariable*>& xp_to,
                              const std::vector<TermVariable*>& local_vars = {},
                              std::string_view local_prefix = "tloc") {
    if (!formula) return th.true_term();
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(x_from.size() + xp_from.size() + local_vars.size() + 1);
    const size_t n = std::min(x_from.size(), x_to.size());
    for (size_t i = 0; i < n; ++i) subst[x_from[i]] = x_to[i];
    const size_t m = std::min(xp_from.size(), xp_to.size());
    for (size_t i = 0; i < m; ++i) subst[xp_from[i]] = xp_to[i];
    for (TermVariable* lv : local_vars) {
        if (!subst.count(lv)) {
            subst[lv] = th.create_fresh_term_variable(local_prefix, lv->sort());
        }
    }
    return simplify_chc_term(th, substitute_term(th, formula, subst));
}

// Eliminate non-keep variables via exact equality substitution on a conjunction formula.
// Sets `out_exact` to true iff no variable outside `keep` remains anywhere in the formula.
Term* eq_elim_non_keep(Theory& th, Term* formula,
                       const std::unordered_set<TermVariable*>& keep,
                       bool& out_exact) {
    std::vector<Term*> conjs;
    flatten_conjunction(formula, conjs);
    bool progress = true;
    uint32_t rounds = 0;
    while (progress && rounds < 256) {
        progress = false;
        ++rounds;
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            if (!c || c == th.true_term()) continue;
            TermVariable* ev = nullptr;
            Term* repl = nullptr;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                bool al = a->is_variable() && !keep.count(a->as_var());
                bool bl = b->is_variable() && !keep.count(b->as_var());
                if (al && !term_contains_var(b, a->as_var()) && dag_size(b) <= 128) {
                    ev = a->as_var();
                    repl = b;
                } else if (bl && !term_contains_var(a, b->as_var()) && dag_size(a) <= 128) {
                    ev = b->as_var();
                    repl = a;
                }
            }
            if (ev && repl) {
                std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                conjs[i] = th.true_term();
                std::vector<Term*> nxt;
                nxt.reserve(conjs.size());
                for (Term* cj : conjs) {
                    if (!cj || cj == th.true_term()) continue;
                    flatten_conjunction(simplify_chc_term(th, substitute_term(th, cj, step)), nxt);
                }
                conjs = std::move(nxt);
                progress = true;
                break;
            }
        }
    }
    Term* res = simplify_chc_term(th, mk_conj(th, conjs));
    out_exact = true;
    for (TermVariable* fv : res->free_vars()) {
        if (!keep.count(fv)) {
            out_exact = false;
            break;
        }
    }
    return res;
}

// Check if `a` and `b` are syntactically distinct and build `x = x'` conjunction.
Term* mk_state_eq(Theory& th,
                  const std::vector<TermVariable*>& a,
                  const std::vector<TermVariable*>& b) {
    std::vector<Term*> eqs;
    eqs.reserve(a.size());
    const size_t n = std::min(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        eqs.push_back(th.mk_eq(a[i], b[i]));
    }
    return mk_conj(th, eqs);
}

// =========================================================================
// Timeout-Safe Strong Relational Craig Interpolation (for TPA & k-Induction)
// =========================================================================

// Eliminate non-Bool term-level `ite(c, t, e)` inside Boolean atoms via
//   P(ite(c, t, e))  <=>  (=> c P(t)) /\ (=> (not c) P(e))
// This prevents internal ITE-flattening auxiliary symbols (`@ite.*`) from leaking
// into Craig interpolants across all polarities.
Term* find_first_term_ite(Term* root) {
    if (!root) return nullptr;
    std::vector<Term*> stk{root};
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> vis;
    while (!stk.empty()) {
        Term* t = stk.back();
        stk.pop_back();
        if (!t || !vis.insert(t).second) continue;
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function()->name() == smtlib::ITE && app->num_params() == 3 &&
                !t->sort()->real_sort()->is_bool_sort()) {
                return t;
            }
            for (Term* p : app->parameters()) stk.push_back(p);
        }
    }
    return nullptr;
}

Term* lift_term_ites_atom(Theory& th, Term* atom, int depth) {
    if (!atom || depth >= 5) return atom;
    Term* ite_term = find_first_term_ite(atom);
    if (!ite_term) return atom;
    auto* app = ite_term->as_app();
    Term* cond = app->param(0);
    Term* t_br = app->param(1);
    Term* e_br = app->param(2);
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> mt{{ite_term, t_br}};
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> me{{ite_term, e_br}};
    Term* at = substitute_terms_map(th, atom, mt);
    Term* ae = substitute_terms_map(th, atom, me);
    Term* lc = lift_term_ites_atom(th, cond, depth + 1);
    Term* lat = lift_term_ites_atom(th, at, depth + 1);
    Term* lae = lift_term_ites_atom(th, ae, depth + 1);
    return th.mk_or(th.mk_and(lc, lat), th.mk_and(th.mk_not(lc), lae));
}

Term* lift_term_ites(Theory& th, Term* root) {
    if (!root) return nullptr;
    std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> memo;
    std::function<Term*(Term*)> go = [&](Term* t) -> Term* {
        if (!t) return nullptr;
        if (auto it = memo.find(t); it != memo.end()) return it->second;
        Term* res = t;
        if (t->is_application() && t->sort()->real_sort()->is_bool_sort()) {
            auto* app = t->as_app();
            std::string_view nm = app->function()->name();
            if (nm == smtlib::AND || nm == smtlib::OR || nm == smtlib::NOT ||
                nm == smtlib::IMPLIES || nm == smtlib::XOR || nm == smtlib::ITE) {
                bool changed = false;
                std::vector<Term*> args;
                args.reserve(app->num_params());
                for (Term* p : app->parameters()) {
                    Term* np = go(p);
                    if (np != p) changed = true;
                    args.push_back(np);
                }
                if (changed) {
                    if (nm == smtlib::AND) res = th.mk_and(args);
                    else if (nm == smtlib::OR) res = th.mk_or(args);
                    else if (nm == smtlib::NOT && args.size() == 1) res = th.mk_not(args[0]);
                    else if (nm == smtlib::IMPLIES && args.size() == 2) res = th.mk_implies(args[0], args[1]);
                    else if (nm == smtlib::XOR) res = th.mk_xor(args);
                    else if (nm == smtlib::ITE && args.size() == 3) res = th.mk_ite(args[0], args[1], args[2]);
                    else res = th.term(app->function(), args);
                }
            } else {
                res = lift_term_ites_atom(th, t, 0);
            }
        }
        memo[t] = res;
        return res;
    };
    return simplify_chc_term(th, go(root));
}

// Rewrite Int/Real equalities `(= a b)` into `(and (<= a b) (<= b a))` so linear arithmetic
// proof interpolation extracts pure Farkas inequalities instead of equality-closure identities.
Term* arith_eq_to_leq(Theory& th, Term* root) {
    return transform_term(th, root, [&](Term* t) -> Term* {
        if (t && t->is_application() && t->as_app()->function()->name() == smtlib::EQUALS &&
            t->as_app()->num_params() == 2) {
            Term* a = t->as_app()->param(0);
            Term* b = t->as_app()->param(1);
            Sort* s = a->sort()->real_sort();
            if (s->is_int_sort() || s->is_real_sort()) {
                Sort* s2[2] = {s, s};
                FunctionSymbol* leq = th.get_function(smtlib::LEQ, s2);
                return th.mk_and(th.term(leq, a, b), th.term(leq, b, a));
            }
        }
        return t;
    });
}

// Shadow only the interface variables that actually occur in `b` with fresh B-local variables
// linked by `sh <= v /\ v <= sh` (for Int/Real) or `sh = v` (for Bool). This forces all literals
// originating in B to be strictly B-colored while avoiding unnecessary variables on large-arity
// transition systems.
Term* shadow_b_formula(Theory& th, Term* b, const std::vector<TermVariable*>& iface) {
    const auto b_fvs_span = b->free_vars();
    std::unordered_set<TermVariable*> b_fvs(b_fvs_span.begin(), b_fvs_span.end());
    std::unordered_map<TermVariable*, Term*> subst;
    subst.reserve(b_fvs.size() * 2 + 1);
    std::vector<Term*> parts;
    parts.reserve(b_fvs.size() * 2 + 1);
    for (size_t i = 0; i < iface.size(); ++i) {
        TermVariable* v = iface[i];
        if (!b_fvs.count(v)) continue;
        Sort* s = v->sort()->real_sort();
        TermVariable* sh = th.create_fresh_term_variable("shb_" + std::to_string(i), v->sort());
        subst[v] = sh;
        if (s->is_int_sort() || s->is_real_sort()) {
            Sort* s2[2] = {s, s};
            FunctionSymbol* leq = th.get_function(smtlib::LEQ, s2);
            parts.push_back(th.term(leq, sh, v));
            parts.push_back(th.term(leq, v, sh));
        } else {
            parts.push_back(th.mk_eq(sh, v));
        }
    }
    if (subst.empty()) return b;
    parts.push_back(substitute_term(th, b, subst));
    return mk_conj(th, parts);
}

// Drop disjuncts `d_i` that are implied by another disjunct `d_j` (e.g., `a'-a <= 0` subsumed by `a'-a <= 1`).
Term* simplify_disj_subsumption(Theory& th,
                                std::vector<Term*> disjs,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver) {
    if (disjs.size() <= 1) return simplify_chc_term(th, mk_disj(th, disjs));
    std::vector<bool> keep(disjs.size(), true);
    ScopedSliceTimeout tmo(timeout, 150);
    for (size_t i = 0; i < disjs.size(); ++i) {
        if (!keep[i] || is_timed_out(&tmo)) continue;
        for (size_t j = 0; j < disjs.size(); ++j) {
            if (i == j || !keep[j] || is_timed_out(&tmo)) continue;
            ChcWorkerSolver w(th, WorkerMode::Standard, 0, &tmo, sat_solver);
            w.assert_formula(disjs[i]);
            w.assert_formula(th.mk_not(disjs[j]));
            if (w.check_sat() == LBool::UNSAT) {
                keep[i] = false;
                break;
            }
        }
    }
    std::vector<Term*> kept;
    kept.reserve(disjs.size());
    for (size_t i = 0; i < disjs.size(); ++i) {
        if (keep[i]) kept.push_back(disjs[i]);
    }
    return simplify_chc_term(th, mk_disj(th, kept));
}

// Drop redundant conjuncts `c_i` already implied by earlier kept conjuncts.
Term* simplify_conj_redundant(Theory& th,
                              Term* formula,
                              const TimeoutHandler* timeout,
                              const std::string& sat_solver) {
    std::vector<Term*> raw;
    flatten_conjunction(formula, raw);
    if (raw.size() <= 1 || raw.size() > 12) return formula;
    std::vector<Term*> kept;
    kept.reserve(raw.size());
    ScopedSliceTimeout tmo(timeout, 120);
    ChcWorkerSolver w(th, WorkerMode::Standard, 0, &tmo, sat_solver);
    for (Term* c : raw) {
        if (!c || c == th.true_term()) continue;
        if (kept.empty() || is_timed_out(&tmo)) {
            kept.push_back(c);
            w.assert_formula(c);
            continue;
        }
        w.push(1);
        w.assert_formula(th.mk_not(c));
        LBool r = w.check_sat();
        w.pop(1);
        if (r != LBool::UNSAT) {
            kept.push_back(c);
            w.assert_formula(c);
        }
    }
    return simplify_chc_term(th, mk_conj(th, kept));
}

// Expand a formula with small top-level disjunctions / `ite`-lifted implications
// `(=> c a) /\ (=> (not c) b)` into at most `max_branches` pure conjunctive branches.
// Returns true iff expansion stayed within `max_branches` and produced > 1 branch.
bool expand_small_dnf(Theory& th, Term* formula, size_t max_branches, std::vector<Term*>& out) {
    out.clear();
    if (!formula) return false;
    std::vector<Term*> cur{th.true_term()};

    // Flatten top-level disjunction first
    std::vector<Term*> top_disjs;
    flatten_disjunction(formula, top_disjs);
    if (top_disjs.size() > max_branches) return false;

    std::vector<Term*> result;
    for (Term* d : top_disjs) {
        std::vector<Term*> conjs;
        flatten_conjunction(d, conjs);
        std::vector<std::vector<Term*>> branch_lists(1);
        for (Term* c : conjs) {
            if (!c || c == th.true_term()) continue;
            // Detect `(=> cond body)` -> 2 branches: `(not cond)` or `(cond /\ body)`
            // Detect `(or a b ...)` -> k branches
            std::vector<Term*> opts;
            if (c->is_application() && c->as_app()->function()->name() == smtlib::IMPLIES &&
                c->as_app()->num_params() == 2) {
                Term* cond = c->as_app()->param(0);
                Term* body = c->as_app()->param(1);
                opts.push_back(th.mk_not(cond));
                opts.push_back(th.mk_and(cond, body));
            } else if (c->is_application() && c->as_app()->function()->name() == smtlib::OR) {
                flatten_disjunction(c, opts);
            } else {
                opts.push_back(c);
            }
            if (opts.size() == 1) {
                for (auto& bl : branch_lists) bl.push_back(opts[0]);
            } else {
                if (branch_lists.size() * opts.size() > max_branches) {
                    // Too many combinations: keep `c` unexpanded inside existing branches
                    for (auto& bl : branch_lists) bl.push_back(c);
                } else {
                    std::vector<std::vector<Term*>> nxt;
                    nxt.reserve(branch_lists.size() * opts.size());
                    for (const auto& bl : branch_lists) {
                        for (Term* o : opts) {
                            auto copy = bl;
                            flatten_conjunction(o, copy);
                            // Prune obvious contradictory branches `p` and `(not p)`
                            bool contra = false;
                            for (size_t a = 0; a < copy.size() && !contra; ++a) {
                                Term* na = th.mk_not(copy[a]);
                                for (size_t b = a + 1; b < copy.size(); ++b) {
                                    if (copy[b] == na || th.mk_not(copy[b]) == copy[a]) {
                                        contra = true;
                                        break;
                                    }
                                }
                            }
                            if (!contra) nxt.push_back(std::move(copy));
                        }
                    }
                    branch_lists = std::move(nxt);
                }
            }
        }
        for (auto& bl : branch_lists) {
            Term* bf = simplify_chc_term(th, mk_conj(th, bl));
            if (bf == th.false_term()) continue;
            result.push_back(bf);
            if (result.size() > max_branches) return false;
        }
    }
    if (result.size() <= 1) return false;
    out = std::move(result);
    return true;
}

Term* compute_clean_interpolant(Theory& th,
                                Term* formula_a,
                                Term* formula_b,
                                const std::vector<TermVariable*>& iface,
                                bool strong_a_shadow,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver) {
    if (is_timed_out(timeout)) return nullptr;
    std::unordered_set<TermVariable*> allowed(iface.begin(), iface.end());

    auto verify_itp = [&](Term* cand) -> bool {
        if (!cand || !is_pure_over_vars(cand, allowed)) return false;
        if (bounded_tree_size(cand, 12000) > 12000) return false;
        ScopedSliceTimeout vtmo(timeout, 250);
        ChcWorkerSolver c1(th, WorkerMode::Standard, 0, &vtmo, sat_solver);
        c1.assert_formula(formula_a);
        c1.assert_formula(th.mk_not(cand));
        if (c1.check_sat() != LBool::UNSAT) return false;
        ChcWorkerSolver c2(th, WorkerMode::Standard, 0, &vtmo, sat_solver);
        c2.assert_formula(cand);
        c2.assert_formula(formula_b);
        return c2.check_sat() == LBool::UNSAT;
    };

    auto run_proof_interp = [&](Term* a_in, Term* b_in, bool eq2leq, bool shadow_b,
                                int64_t slice_ms) -> Term* {
        if (is_timed_out(timeout)) return nullptr;
        int64_t eff = slice_ms;
        if (timeout && timeout->has_timeout()) {
            int64_t rem = timeout->remaining_ms();
            eff = std::min<int64_t>(slice_ms, std::max<int64_t>(80, rem / 3));
        }
        ScopedSliceTimeout ptmo(timeout, eff);
        try {
            Term* la = lift_term_ites(th, a_in);
            Term* lb = lift_term_ites(th, b_in);
            Term* pa = eq2leq ? arith_eq_to_leq(th, la) : la;
            Term* pb = shadow_b ? shadow_b_formula(th, lb, iface) : lb;
            ChcWorkerSolver w(th, WorkerMode::ProofInterp, 0, &ptmo, sat_solver);
            Term* wa = w.assert_named(pa, "@a");
            Term* wb = w.assert_named(pb, "@b");
            if (w.check_sat() != LBool::UNSAT) return nullptr;
            Term* part[2] = {wa, wb};
            int starts[2] = {0, 0};
            auto itps = w.get_interpolants(part, starts);
            if (itps.size() != 1 || !itps[0]) return nullptr;
            Term* cand = simplify_chc_term(th, itps[0]);
            if (is_pure_over_vars(cand, allowed)) return cand;
        } catch (const std::exception&) {
        }
        return nullptr;
    };

    // 1. Preferred for TPA (`strong_a_shadow`):
    //    On compact transition formulas, expand <= 6 pure conjunctive DNF branches and interpolate
    //    each with `arith_eq_to_leq + shadow_b` for crisp atomic Farkas inequalities. On large-arity
    //    transition systems (dag_size > 300 or iface > 32), prefer lightweight shadow_b without
    //    doubling every equality to keep ProofInterp fast.
    const size_t a_dag = dag_size(formula_a);
    const bool compact_a = (a_dag <= 300 && iface.size() <= 32);
    if (strong_a_shadow) {
        if (compact_a && !is_timed_out(timeout)) {
            std::vector<Term*> dnf_branches;
            Term* lifted_a = lift_term_ites(th, formula_a);
            if (expand_small_dnf(th, lifted_a, 6, dnf_branches)) {
                std::vector<Term*> sub_itps;
                sub_itps.reserve(dnf_branches.size());
                bool all_ok = true;
                for (Term* br : dnf_branches) {
                    if (is_timed_out(timeout)) {
                        all_ok = false;
                        break;
                    }
                    Term* si = run_proof_interp(br, formula_b, true, true, 250);
                    if (!si) si = run_proof_interp(br, formula_b, false, true, 200);
                    if (!si) {
                        all_ok = false;
                        break;
                    }
                    si = simplify_conj_redundant(th, si, timeout, sat_solver);
                    if (si != th.false_term()) sub_itps.push_back(si);
                }
                if (all_ok) {
                    Term* merged = sub_itps.empty()
                                       ? th.false_term()
                                       : simplify_disj_subsumption(th, std::move(sub_itps), timeout, sat_solver);
                    if (verify_itp(merged)) return merged;
                }
            }
        }
        if (compact_a) {
            if (Term* c = run_proof_interp(formula_a, formula_b, true, true, 400)) {
                c = simplify_conj_redundant(th, c, timeout, sat_solver);
                if (verify_itp(c)) return c;
            }
        }
        if (Term* c = run_proof_interp(formula_a, formula_b, false, true, 350)) {
            c = simplify_conj_redundant(th, c, timeout, sat_solver);
            if (verify_itp(c)) return c;
        }
    } else {
        // When A and B already have distinct local variables (e.g. k-induction frames),
        // try direct ProofInterp first (fastest on large LRA/LIA formulas).
        if (Term* c = run_proof_interp(formula_a, formula_b, false, false, 450)) {
            c = simplify_conj_redundant(th, c, timeout, sat_solver);
            if (verify_itp(c)) return c;
        }
        if (compact_a) {
            if (Term* c = run_proof_interp(formula_a, formula_b, true, true, 350)) {
                c = simplify_conj_redundant(th, c, timeout, sat_solver);
                if (verify_itp(c)) return c;
            }
        }
    }

    // 3. DNF split of small top-level disjunction in A (e.g., T^{<=1} = id \/ trans)
    {
        std::vector<Term*> a_disjs;
        flatten_disjunction(formula_a, a_disjs);
        if (a_disjs.size() > 1 && a_disjs.size() <= 6 && !is_timed_out(timeout)) {
            std::vector<Term*> sub_itps;
            sub_itps.reserve(a_disjs.size());
            bool all_ok = true;
            for (Term* ai : a_disjs) {
                if (is_timed_out(timeout)) {
                    all_ok = false;
                    break;
                }
                Term* si = strong_a_shadow
                               ? run_proof_interp(ai, formula_b, true, true, 300)
                               : run_proof_interp(ai, formula_b, false, false, 300);
                if (!si) si = run_proof_interp(ai, formula_b, false, strong_a_shadow, 250);
                if (!si) si = run_proof_interp(ai, formula_b, false, false, 250);
                if (!si) {
                    all_ok = false;
                    break;
                }
                sub_itps.push_back(simplify_conj_redundant(th, si, timeout, sat_solver));
            }
            if (all_ok && !sub_itps.empty()) {
                Term* merged = simplify_disj_subsumption(th, std::move(sub_itps), timeout, sat_solver);
                if (verify_itp(merged)) return merged;
            }
        }
    }

    // 4. Direct monolithic ProofInterp without shadowing
    if (Term* c = run_proof_interp(formula_a, formula_b, false, false, 400)) {
        c = simplify_conj_redundant(th, c, timeout, sat_solver);
        if (verify_itp(c)) return c;
    }

    // 5. Fast exact equality-elimination projection of A onto iface
    {
        bool exact = false;
        Term* proj = eq_elim_non_keep(th, formula_a, allowed, exact);
        if (exact && proj != th.true_term() && verify_itp(proj)) {
            return proj;
        }
    }

    // 6. Small-scale LRA QE only (strictly capped to prevent Fourier-Motzkin blowup!)
    std::vector<TermVariable*> a_local;
    bool all_real = true;
    bool all_mbp_ok = true;
    for (TermVariable* fv : formula_a->free_vars()) {
        if (!allowed.count(fv)) {
            a_local.push_back(fv);
            Sort* rs = fv->sort()->real_sort();
            if (!rs->is_real_sort()) all_real = false;
            if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bool_sort()) {
                all_mbp_ok = false;
            }
        }
    }
    if (!a_local.empty() && all_real && a_local.size() <= 3 &&
        dag_size(formula_a) <= 64 && !term_contains_quantifier(formula_a)) {
        bool changed = false;
        Term* qe = mbp::eliminate_lra_quantifiers(th, th.exists(a_local, formula_a), changed);
        if (qe && !term_contains_quantifier(qe)) {
            Term* cand = simplify_chc_term(th, qe);
            if (verify_itp(cand)) return cand;
        }
    }

    // 7. Timeout-safe bounded MBP + UNSAT-core disjunctive cover
    if (all_mbp_ok && !term_contains_quantifier(formula_a) && !iface.empty() && !is_timed_out(timeout)) {
        ScopedSliceTimeout mbp_tmo(timeout, 400);
        ChcWorkerSolver wa(th, WorkerMode::Standard, 0, &mbp_tmo, sat_solver);
        wa.assert_formula(formula_a);
        ChcWorkerSolver wb(th, WorkerMode::Standard, 0, &mbp_tmo, sat_solver);
        wb.assert_formula(formula_b);

        std::vector<Term*> a_conjs;
        flatten_conjunction(formula_a, a_conjs);
        std::vector<Term*> elim_terms(a_local.begin(), a_local.end());
        std::vector<Term*> disjuncts;

        for (uint32_t iter = 0; iter < 8 && !is_timed_out(&mbp_tmo); ++iter) {
            LBool ra = wa.check_sat();
            if (ra == LBool::UNSAT) {
                Term* cand = simplify_chc_term(th, mk_disj(th, disjuncts));
                if (verify_itp(cand)) return cand;
                break;
            }
            if (ra != LBool::SAT) break;

            mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return wa.eval(t); };
            Term* cube = nullptr;
            if (!elim_terms.empty()) {
                try {
                    Term* mp = mbp::generalize_model(th, eval_fn, a_conjs, elim_terms,
                                                     mbp::GenMode::PROJ_LOCAL, 8);
                    if (mp && mp != th.false_term() && is_pure_over_vars(mp, allowed)) {
                        cube = simplify_chc_term(th, mp);
                    }
                } catch (const std::exception&) {
                    cube = nullptr;
                }
            }
            if (!cube) {
                std::vector<Term*> eqs;
                for (TermVariable* iv : iface) {
                    Term* v = wa.eval(iv);
                    if (v) eqs.push_back(th.mk_eq(iv, v));
                }
                cube = simplify_chc_term(th, mk_conj(th, eqs));
            }

            std::vector<Term*> raw_lits;
            flatten_conjunction(cube, raw_lits);
            std::vector<Term*> lits;
            for (Term* lit : raw_lits) {
                if (lit && lit != th.true_term()) lits.push_back(lit);
            }
            if (lits.empty()) {
                if (wb.check_sat() != LBool::UNSAT) break;
            } else {
                wb.push(1);
                std::vector<Term*> w_assumps;
                std::unordered_map<Term*, Term*, TermPtrHash, TermPtrEq> w_to_orig;
                for (Term* lit : lits) {
                    Term* wl = wb.to_worker(lit);
                    w_assumps.push_back(wl);
                    w_to_orig[wl] = lit;
                }
                LBool rb = wb.check_sat_assuming_worker(w_assumps);
                if (rb == LBool::UNSAT) {
                    auto core = wb.get_unsat_assumptions_worker();
                    wb.pop(1);
                    std::vector<Term*> shrunk;
                    for (Term* wc : core) {
                        if (auto it = w_to_orig.find(wc); it != w_to_orig.end()) {
                            shrunk.push_back(it->second);
                        }
                    }
                    if (!shrunk.empty()) cube = simplify_chc_term(th, mk_conj(th, shrunk));
                } else {
                    wb.pop(1);
                    break;
                }
            }
            disjuncts.push_back(cube);
            wa.assert_formula(th.mk_not(cube));
        }
    }
    return nullptr;
}

// =========================================================================
// Linear Transition System Representation (1-Rel & Multi-Rel Linear CHCs)
// =========================================================================

struct FactEntry {
    uint32_t clause_id = 0;
    Term* formula = nullptr; // Over x + local_vars
    std::vector<TermVariable*> local_vars;
};

struct TransEntry {
    uint32_t clause_id = 0;
    Term* formula = nullptr; // Over x + xp + local_vars
    std::vector<TermVariable*> local_vars;
};

struct BadEntry {
    std::vector<uint32_t> clause_ids; // 1 clause (direct query) or 2 clauses (via peeled 0-ary sink)
    Term* formula = nullptr;          // Over x + local_vars
    std::vector<TermVariable*> local_vars;
    Term* qf_formula = nullptr;       // Exact quantifier-free formula over x only (nullptr if uneliminable locals)
};

struct FunctionalBranch {
    Term* guard = nullptr;    // Over x only
    std::vector<Term*> next;  // next[i] over x only, aligned with ts.x
};

struct LinearTS {
    const ChcProblem* prob = nullptr;
    Theory* th = nullptr;
    bool pure_bv = false;
    bool allow_bv = false;

    // Trivial outcomes detected during construction
    bool trivial_sat = false;
    bool trivial_unsat = false;
    ChcSolution trivial_solution;
    ChcCounterexample trivial_cex;
    std::string reject_reason;

    // Active relation mapping
    std::vector<uint32_t> active_rels; // original rel IDs encoded into TS
    std::unordered_map<uint32_t, uint32_t> rel_to_active_idx;
    std::unordered_set<uint32_t> fwd_reachable_rels;
    std::unordered_set<uint32_t> peeled_sink_rels;
    bool use_loc = false;
    uint32_t loc_bits = 0;

    // Canonical state variables (unprimed x, primed xp)
    std::vector<TermVariable*> x;
    std::vector<TermVariable*> xp;
    std::unordered_set<TermVariable*> x_set;
    std::unordered_set<TermVariable*> xp_set;

    // Per active relation: parameter index -> index in `x` (data slots start at `loc_bits`)
    std::vector<std::vector<uint32_t>> active_param_slot;

    // Transition system components
    std::vector<FactEntry> facts;
    std::vector<TransEntry> trans;
    std::vector<BadEntry> bads;
    bool bad_qf_exact = true; // true iff every BadEntry has an exact qf_formula over x

    WorkerMode worker_mode() const noexcept {
        return pure_bv ? WorkerMode::NativeBv : WorkerMode::Standard;
    }

    std::vector<TermVariable*> make_fresh_state(std::string_view prefix) const {
        std::vector<TermVariable*> out;
        out.reserve(x.size());
        for (size_t i = 0; i < x.size(); ++i) {
            out.push_back(th->create_fresh_term_variable(
                std::string(prefix) + "_" + std::to_string(i), x[i]->sort()));
        }
        return out;
    }

    Term* loc_eq_formula(uint32_t active_idx, const std::vector<TermVariable*>& st) const {
        if (!use_loc) return th->true_term();
        std::vector<Term*> bits;
        bits.reserve(loc_bits);
        for (uint32_t b = 0; b < loc_bits; ++b) {
            bool bit = ((active_idx >> b) & 1u) != 0;
            bits.push_back(bit ? static_cast<Term*>(st[b]) : th->mk_not(st[b]));
        }
        return mk_conj(*th, bits);
    }

    // Instantiate Init(st) with fresh locals per disjunct.
    // If `out_selectors` is non-null and there are > 1 facts, emits Boolean selector variables.
    Term* instantiate_init(const std::vector<TermVariable*>& st,
                           std::vector<Term*>* out_selectors = nullptr,
                           std::string_view prefix = "init") const {
        if (facts.empty()) return th->false_term();
        if (facts.size() == 1) {
            Term* f = rename_state_vars(*th, facts[0].formula, x, st, facts[0].local_vars, prefix);
            if (out_selectors) out_selectors->clear();
            return f;
        }
        if (!out_selectors) {
            std::vector<Term*> disjs;
            disjs.reserve(facts.size());
            for (size_t i = 0; i < facts.size(); ++i) {
                disjs.push_back(rename_state_vars(
                    *th, facts[i].formula, x, st, facts[i].local_vars,
                    std::string(prefix) + "_" + std::to_string(i)));
            }
            return simplify_chc_term(*th, mk_disj(*th, disjs));
        }
        out_selectors->clear();
        out_selectors->reserve(facts.size());
        std::vector<Term*> parts;
        parts.reserve(facts.size() + 1);
        for (size_t i = 0; i < facts.size(); ++i) {
            Term* sel = th->create_fresh_term_variable(
                std::string(prefix) + "_sel_" + std::to_string(i), th->bool_sort());
            out_selectors->push_back(sel);
            Term* f = rename_state_vars(*th, facts[i].formula, x, st, facts[i].local_vars,
                                        std::string(prefix) + "_" + std::to_string(i));
            parts.push_back(th->mk_implies(sel, f));
        }
        parts.push_back(mk_disj(*th, *out_selectors));
        return mk_conj(*th, parts);
    }

    // Instantiate Trans(st, st_next) with fresh locals per disjunct.
    Term* instantiate_trans(const std::vector<TermVariable*>& st,
                            const std::vector<TermVariable*>& st_next,
                            std::vector<Term*>* out_selectors = nullptr,
                            std::string_view prefix = "tr") const {
        if (trans.empty()) return th->false_term();
        if (trans.size() == 1) {
            Term* f = rename_state_and_primed(*th, trans[0].formula, x, st, xp, st_next,
                                              trans[0].local_vars, prefix);
            if (out_selectors) out_selectors->clear();
            return f;
        }
        if (!out_selectors) {
            std::vector<Term*> disjs;
            disjs.reserve(trans.size());
            for (size_t i = 0; i < trans.size(); ++i) {
                disjs.push_back(rename_state_and_primed(
                    *th, trans[i].formula, x, st, xp, st_next, trans[i].local_vars,
                    std::string(prefix) + "_" + std::to_string(i)));
            }
            return simplify_chc_term(*th, mk_disj(*th, disjs));
        }
        out_selectors->clear();
        out_selectors->reserve(trans.size());
        std::vector<Term*> parts;
        parts.reserve(trans.size() + 1);
        for (size_t i = 0; i < trans.size(); ++i) {
            Term* sel = th->create_fresh_term_variable(
                std::string(prefix) + "_sel_" + std::to_string(i), th->bool_sort());
            out_selectors->push_back(sel);
            Term* f = rename_state_and_primed(*th, trans[i].formula, x, st, xp, st_next,
                                              trans[i].local_vars,
                                              std::string(prefix) + "_" + std::to_string(i));
            parts.push_back(th->mk_implies(sel, f));
        }
        parts.push_back(mk_disj(*th, *out_selectors));
        return mk_conj(*th, parts);
    }

    // Instantiate Bad(st) with fresh locals per disjunct.
    Term* instantiate_bad(const std::vector<TermVariable*>& st,
                          std::vector<Term*>* out_selectors = nullptr,
                          std::string_view prefix = "bad") const {
        if (bads.empty()) return th->false_term();
        if (bads.size() == 1) {
            Term* f = rename_state_vars(*th, bads[0].formula, x, st, bads[0].local_vars, prefix);
            if (out_selectors) out_selectors->clear();
            return f;
        }
        if (!out_selectors) {
            std::vector<Term*> disjs;
            disjs.reserve(bads.size());
            for (size_t i = 0; i < bads.size(); ++i) {
                disjs.push_back(rename_state_vars(
                    *th, bads[i].formula, x, st, bads[i].local_vars,
                    std::string(prefix) + "_" + std::to_string(i)));
            }
            return simplify_chc_term(*th, mk_disj(*th, disjs));
        }
        out_selectors->clear();
        out_selectors->reserve(bads.size());
        std::vector<Term*> parts;
        parts.reserve(bads.size() + 1);
        for (size_t i = 0; i < bads.size(); ++i) {
            Term* sel = th->create_fresh_term_variable(
                std::string(prefix) + "_sel_" + std::to_string(i), th->bool_sort());
            out_selectors->push_back(sel);
            Term* f = rename_state_vars(*th, bads[i].formula, x, st, bads[i].local_vars,
                                        std::string(prefix) + "_" + std::to_string(i));
            parts.push_back(th->mk_implies(sel, f));
        }
        parts.push_back(mk_disj(*th, *out_selectors));
        return mk_conj(*th, parts);
    }

    // Exact quantifier-free under-approximation of Bad(st) (exact iff `bad_qf_exact`).
    // Negating this (`!instantiate_bad_qf(st)`) is ALWAYS a sound over-approximation of `!Bad(st)`!
    Term* instantiate_bad_qf(const std::vector<TermVariable*>& st) const {
        std::vector<Term*> disjs;
        disjs.reserve(bads.size());
        for (const BadEntry& be : bads) {
            if (be.qf_formula) {
                disjs.push_back(rename_state_vars(*th, be.qf_formula, x, st));
            }
        }
        if (disjs.empty()) return th->false_term();
        return simplify_chc_term(*th, mk_disj(*th, disjs));
    }

    // Lift a per-relation predicate `pred` (over `prob.rels[rel_id].canonical_params`)
    // into a TS predicate over `ts.x`:
    //   - Single active rel: direct parameter substitution
    //   - Multi active rel:  (loc == enc(active_idx) => pred(slots))
    Term* lift_rel_pred(uint32_t rel_id, Term* rel_pred) const {
        if (!rel_pred) return nullptr;
        auto it = rel_to_active_idx.find(rel_id);
        if (it == rel_to_active_idx.end()) return nullptr;
        const uint32_t aidx = it->second;
        const RelSym& rs = prob->rels[rel_id];
        std::unordered_map<TermVariable*, Term*> subst;
        subst.reserve(rs.arity() * 2 + 1);
        for (size_t j = 0; j < rs.arity(); ++j) {
            subst[rs.canonical_params[j]] = x[active_param_slot[aidx][j]];
        }
        Term* mapped = simplify_chc_term(*th, substitute_term(*th, rel_pred, subst));
        if (!is_pure_over_vars(mapped, x_set)) return nullptr;
        if (!use_loc) return mapped;
        return simplify_chc_term(*th, th->mk_implies(loc_eq_formula(aidx, x), mapped));
    }

    // Project a TS-level invariant `ts_inv` (pure over `ts.x`) back to a `ChcSolution`
    // over every relation in `prob`.
    ChcSolution build_solution(Term* ts_inv) const {
        ChcSolution sol;
        for (const RelSym& r : prob->rels) {
            auto it = rel_to_active_idx.find(r.id);
            if (it == rel_to_active_idx.end()) {
                // Unreachable or peeled 0-ary query sink -> false
                sol.set(r.id, r.fn, r.canonical_params, th->false_term());
                continue;
            }
            const uint32_t aidx = it->second;
            std::unordered_map<TermVariable*, Term*> subst;
            subst.reserve(x.size() * 2 + 1);
            if (use_loc) {
                for (uint32_t b = 0; b < loc_bits; ++b) {
                    bool bit = ((aidx >> b) & 1u) != 0;
                    subst[x[b]] = bit ? th->true_term() : th->false_term();
                }
            }
            std::vector<bool> slot_used(x.size(), false);
            for (size_t j = 0; j < r.arity(); ++j) {
                uint32_t s = active_param_slot[aidx][j];
                subst[x[s]] = r.canonical_params[j];
                slot_used[s] = true;
            }
            for (size_t s = loc_bits; s < x.size(); ++s) {
                if (!slot_used[s]) {
                    subst[x[s]] = default_const_for_sort(*th, x[s]->sort());
                }
            }
            Term* body = simplify_chc_term(*th, substitute_term(*th, ts_inv, subst));
            sol.set(r.id, r.fn, r.canonical_params, body);
        }
        return sol;
    }

    ChcCounterexample build_cex(uint32_t init_clause_id,
                                const std::vector<uint32_t>& trans_clause_ids,
                                const BadEntry& bad_entry) const {
        ChcCounterexample cex;
        cex.valid = true;
        cex.nodes.reserve(1 + trans_clause_ids.size() + bad_entry.clause_ids.size());

        CexNode init_node;
        init_node.id = 0;
        init_node.clause_id = init_clause_id;
        cex.nodes.push_back(std::move(init_node));
        uint32_t prev = 0;

        for (uint32_t cid : trans_clause_ids) {
            CexNode tn;
            tn.id = static_cast<uint32_t>(cex.nodes.size());
            tn.clause_id = cid;
            tn.children.push_back(prev);
            prev = tn.id;
            cex.nodes.push_back(std::move(tn));
        }

        for (uint32_t bcid : bad_entry.clause_ids) {
            CexNode bn;
            bn.id = static_cast<uint32_t>(cex.nodes.size());
            bn.clause_id = bcid;
            bn.children.push_back(prev);
            prev = bn.id;
            cex.nodes.push_back(std::move(bn));
        }
        cex.root = prev;
        return cex;
    }

    // Attempt to extract exact piecewise-functional update branches from `trans`.
    // Returns true iff `trans` is an exact disjunction of <= max_branches functional updates
    // with no existential local variables.
    bool extract_functional_branches(std::vector<FunctionalBranch>& out_branches,
                                     size_t max_branches = 6) const {
        out_branches.clear();
        if (trans.empty()) return true;

        std::vector<Term*> raw_branches;
        for (const TransEntry& te : trans) {
            if (!te.local_vars.empty()) return false;
            std::vector<Term*> disjs;
            flatten_disjunction(te.formula, disjs);
            for (Term* d : disjs) {
                raw_branches.push_back(d);
                if (raw_branches.size() > max_branches) return false;
            }
        }

        const size_t n = x.size();
        for (Term* br : raw_branches) {
            std::vector<Term*> conjs;
            flatten_conjunction(br, conjs);

            std::unordered_map<TermVariable*, Term*> xp_def;
            std::vector<Term*> guards;
            // Iterative topological extraction of `xp_i = rhs`
            std::vector<bool> used(conjs.size(), false);
            bool progress = true;
            while (progress) {
                progress = false;
                for (size_t ci = 0; ci < conjs.size(); ++ci) {
                    if (used[ci]) continue;
                    Term* c = conjs[ci];
                    if (!c || c == th->true_term()) {
                        used[ci] = true;
                        continue;
                    }
                    // Handle direct boolean literal `xp_i` or `(not xp_i)`
                    if (c->is_variable() && xp_set.count(c->as_var()) && !xp_def.count(c->as_var())) {
                        xp_def[c->as_var()] = th->true_term();
                        used[ci] = true;
                        progress = true;
                        continue;
                    }
                    if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
                        c->as_app()->num_params() == 1 && c->as_app()->param(0)->is_variable()) {
                        TermVariable* v = c->as_app()->param(0)->as_var();
                        if (xp_set.count(v) && !xp_def.count(v)) {
                            xp_def[v] = th->false_term();
                            used[ci] = true;
                            progress = true;
                            continue;
                        }
                    }
                    if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                        c->as_app()->num_params() == 2) {
                        Term* lhs = c->as_app()->param(0);
                        Term* rhs = c->as_app()->param(1);
                        auto try_bind = [&](Term* v_side, Term* e_side) -> bool {
                            if (!v_side->is_variable()) return false;
                            TermVariable* v = v_side->as_var();
                            if (!xp_set.count(v) || xp_def.count(v)) return false;
                            Term* sub_e = xp_def.empty() ? e_side : substitute_term(*th, e_side, xp_def);
                            if (is_pure_over_vars(sub_e, x_set)) {
                                xp_def[v] = simplify_chc_term(*th, sub_e);
                                return true;
                            }
                            return false;
                        };
                        if (try_bind(lhs, rhs) || try_bind(rhs, lhs)) {
                            used[ci] = true;
                            progress = true;
                            continue;
                        }
                    }
                }
            }

            if (xp_def.size() != n) return false;

            // Remaining conjuncts become guards (must be pure over x after substituting xp_def)
            for (size_t ci = 0; ci < conjs.size(); ++ci) {
                if (used[ci]) continue;
                Term* g = simplify_chc_term(*th, substitute_term(*th, conjs[ci], xp_def));
                if (!is_pure_over_vars(g, x_set)) return false;
                if (g != th->true_term()) guards.push_back(g);
            }

            FunctionalBranch fb;
            fb.guard = simplify_chc_term(*th, mk_conj(*th, guards));
            fb.next.resize(n, nullptr);
            for (size_t i = 0; i < n; ++i) {
                fb.next[i] = xp_def[xp[i]];
                if (!fb.next[i]) return false;
            }
            out_branches.push_back(std::move(fb));
        }
        return !out_branches.empty();
    }

    static bool build(const ChcProblem& prob,
                      bool allow_bv,
                      const TimeoutHandler* timeout,
                      const std::string& sat_solver,
                      LinearTS& out) {
        out = LinearTS{};
        out.prob = &prob;
        out.th = prob.th;
        out.allow_bv = allow_bv;
        Theory& th = *prob.th;

        if (!prob.is_linear()) {
            out.reject_reason = "nonlinear-chc";
            return false;
        }
        if (prob.has_quantifiers_in_constraints() || prob.has_arrays() || prob.has_datatypes()) {
            out.reject_reason = "unsupported-theory";
            return false;
        }
        if (!allow_bv && prob.has_bv()) {
            out.reject_reason = "bv-not-supported";
            return false;
        }
        for (const RelSym& r : prob.rels) {
            for (Sort* s : r.arg_sorts) {
                if (!sort_supported_for_ts(s, allow_bv)) {
                    out.reject_reason = "unsupported-rel-sort";
                    return false;
                }
            }
        }
        out.pure_bv = prob.has_bv() && !prob.has_ints() && !prob.has_reals();

        // 1. No queries at all -> trivially SAT (every relation = true)
        if (!prob.has_queries()) {
            out.trivial_sat = true;
            for (const RelSym& r : prob.rels) {
                out.trivial_solution.set(r.id, r.fn, r.canonical_params, th.true_term());
            }
            return true;
        }

        // 2. Check 0-body query clauses (`phi => false`)
        bool has_unknown_nullary_query = false;
        for (const HornClause& c : prob.clauses) {
            if (!c.is_query() || !c.body.empty()) continue;
            if (is_timed_out(timeout)) {
                out.reject_reason = "timeout";
                return false;
            }
            Term* phi = c.constraint ? simplify_chc_term(th, c.constraint) : th.true_term();
            if (phi == th.false_term()) continue;
            ChcWorkerSolver w(th, out.worker_mode(), 0, timeout, sat_solver);
            w.assert_formula(phi);
            LBool r = w.check_sat();
            if (r == LBool::SAT) {
                ChcCounterexample cex;
                cex.valid = true;
                cex.root = 0;
                CexNode n;
                n.id = 0;
                n.clause_id = c.id;
                cex.nodes.push_back(std::move(n));
                out.trivial_unsat = true;
                out.trivial_cex = std::move(cex);
                return true;
            }
            if (r != LBool::UNSAT) {
                has_unknown_nullary_query = true;
            }
        }
        if (has_unknown_nullary_query) {
            out.reject_reason = "unknown-nullary-query";
            return false;
        }

        // 3. Syntactic forward reachability from fact clauses
        const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
        std::vector<bool> reachable(num_rels, false);
        std::vector<uint32_t> queue;
        for (const HornClause& c : prob.clauses) {
            if (c.is_fact() && c.head.has_value()) {
                uint32_t hid = c.head->rel_id;
                if (!reachable[hid]) {
                    reachable[hid] = true;
                    queue.push_back(hid);
                }
            }
        }
        std::vector<std::vector<uint32_t>> adj(num_rels);
        for (const HornClause& c : prob.clauses) {
            if (c.head.has_value() && c.body.size() == 1) {
                adj[c.body[0].rel_id].push_back(c.head->rel_id);
            }
        }
        for (size_t qi = 0; qi < queue.size(); ++qi) {
            uint32_t u = queue[qi];
            for (uint32_t v : adj[u]) {
                if (!reachable[v]) {
                    reachable[v] = true;
                    queue.push_back(v);
                }
            }
        }
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (reachable[r]) out.fwd_reachable_rels.insert(r);
        }

        // Check if any query touches a forward-reachable relation
        bool any_live_query = false;
        for (const HornClause& c : prob.clauses) {
            if (c.is_query() && c.body.size() == 1 && reachable[c.body[0].rel_id]) {
                any_live_query = true;
                break;
            }
        }
        if (!any_live_query) {
            out.trivial_sat = true;
            for (const RelSym& r : prob.rels) {
                out.trivial_solution.set(
                    r.id, r.fn, r.canonical_params,
                    reachable[r.id] ? th.true_term() : th.false_term());
            }
            return true;
        }

        // 4. Peel 0-ary pure query sinks (e.g. `inv(...) /\ bad => fail`, `fail => false`)
        std::vector<bool> has_fact(num_rels, false);
        std::vector<bool> has_outgoing_trans(num_rels, false);
        std::vector<std::optional<uint32_t>> true_query_clause(num_rels);
        for (const HornClause& c : prob.clauses) {
            if (c.is_fact() && c.head.has_value()) {
                has_fact[c.head->rel_id] = true;
            } else if (c.head.has_value() && c.body.size() == 1) {
                if (reachable[c.body[0].rel_id]) {
                    has_outgoing_trans[c.body[0].rel_id] = true;
                }
            } else if (c.is_query() && c.body.size() == 1) {
                Term* q = c.constraint ? simplify_chc_term(th, c.constraint) : th.true_term();
                if (q == th.true_term() && !true_query_clause[c.body[0].rel_id].has_value()) {
                    true_query_clause[c.body[0].rel_id] = c.id;
                }
            }
        }
        for (uint32_t r = 0; r < num_rels; ++r) {
            if (reachable[r] && prob.rels[r].arity() == 0 && !has_fact[r] &&
                !has_outgoing_trans[r] && true_query_clause[r].has_value()) {
                // Ensure no self-loop on r (already guaranteed by !has_outgoing_trans[r])
                out.peeled_sink_rels.insert(r);
            }
        }

        for (uint32_t r = 0; r < num_rels; ++r) {
            if (reachable[r] && !out.peeled_sink_rels.count(r)) {
                out.rel_to_active_idx[r] = static_cast<uint32_t>(out.active_rels.size());
                out.active_rels.push_back(r);
            }
        }
        if (out.active_rels.empty()) {
            out.reject_reason = "no-active-relations";
            return false;
        }
        if (out.active_rels.size() > 64) {
            out.reject_reason = "too-many-relations";
            return false;
        }

        // 5. Allocate state variables `x` and primed `xp`
        if (out.active_rels.size() == 1) {
            out.use_loc = false;
            out.loc_bits = 0;
            const RelSym& rs = prob.rels[out.active_rels[0]];
            out.active_param_slot.resize(1);
            out.active_param_slot[0].resize(rs.arity());
            for (size_t j = 0; j < rs.arity(); ++j) {
                Sort* ps = rs.canonical_params[j]->sort();
                TermVariable* xv = th.create_fresh_term_variable(
                    "ts_x_" + std::to_string(j), ps);
                TermVariable* xpv = th.create_fresh_term_variable(
                    "ts_xp_" + std::to_string(j), ps);
                out.active_param_slot[0][j] = static_cast<uint32_t>(j);
                out.x.push_back(xv);
                out.xp.push_back(xpv);
                out.x_set.insert(xv);
                out.xp_set.insert(xpv);
            }
        } else {
            out.use_loc = true;
            uint32_t m = static_cast<uint32_t>(out.active_rels.size());
            out.loc_bits = 1;
            while ((1u << out.loc_bits) < m) ++out.loc_bits;
            for (uint32_t b = 0; b < out.loc_bits; ++b) {
                TermVariable* lv = th.create_fresh_term_variable(
                    "loc_" + std::to_string(b), th.bool_sort());
                TermVariable* lpv = th.create_fresh_term_variable(
                    "locp_" + std::to_string(b), th.bool_sort());
                out.x.push_back(lv);
                out.xp.push_back(lpv);
                out.x_set.insert(lv);
                out.xp_set.insert(lpv);
            }

            // Sort-pooled data slots across active relations
            std::vector<Sort*> pool_sorts;
            std::vector<uint32_t> pool_counts;
            auto find_or_add_sort = [&](Sort* s) -> size_t {
                Sort* rs = s->real_sort();
                for (size_t i = 0; i < pool_sorts.size(); ++i) {
                    if (pool_sorts[i]->equals_sort(rs)) return i;
                }
                pool_sorts.push_back(rs);
                pool_counts.push_back(0);
                return pool_sorts.size() - 1;
            };
            for (uint32_t rid : out.active_rels) {
                std::vector<uint32_t> local_cnt(pool_sorts.size(), 0);
                for (Sort* s : prob.rels[rid].arg_sorts) {
                    size_t si = find_or_add_sort(s);
                    if (si >= local_cnt.size()) local_cnt.resize(si + 1, 0);
                    ++local_cnt[si];
                    if (local_cnt[si] > pool_counts[si]) pool_counts[si] = local_cnt[si];
                }
            }
            std::vector<uint32_t> sort_base_slot(pool_sorts.size(), 0);
            for (size_t si = 0; si < pool_sorts.size(); ++si) {
                sort_base_slot[si] = static_cast<uint32_t>(out.x.size());
                for (uint32_t k = 0; k < pool_counts[si]; ++k) {
                    TermVariable* sv = th.create_fresh_term_variable(
                        "s_" + std::to_string(si) + "_" + std::to_string(k), pool_sorts[si]);
                    TermVariable* spv = th.create_fresh_term_variable(
                        "sp_" + std::to_string(si) + "_" + std::to_string(k), pool_sorts[si]);
                    out.x.push_back(sv);
                    out.xp.push_back(spv);
                    out.x_set.insert(sv);
                    out.xp_set.insert(spv);
                }
            }

            out.active_param_slot.resize(out.active_rels.size());
            for (size_t aidx = 0; aidx < out.active_rels.size(); ++aidx) {
                const RelSym& rs = prob.rels[out.active_rels[aidx]];
                out.active_param_slot[aidx].resize(rs.arity());
                std::vector<uint32_t> used_cnt(pool_sorts.size(), 0);
                for (size_t j = 0; j < rs.arity(); ++j) {
                    size_t si = find_or_add_sort(rs.arg_sorts[j]);
                    out.active_param_slot[aidx][j] = sort_base_slot[si] + used_cnt[si]++;
                }
            }
        }

        // Helper to emit unused-slot default equalities for an active relation on state vector `st`
        auto emit_unused_defaults = [&](uint32_t aidx, const std::vector<TermVariable*>& st,
                                        std::vector<Term*>& parts) {
            if (!out.use_loc) return;
            std::vector<bool> used(st.size(), false);
            for (uint32_t s : out.active_param_slot[aidx]) used[s] = true;
            for (size_t s = out.loc_bits; s < st.size(); ++s) {
                if (!used[s]) {
                    parts.push_back(th.mk_eq(st[s], default_const_for_sort(th, st[s]->sort())));
                }
            }
        };

        auto collect_locals = [&](Term* f, const std::unordered_set<TermVariable*>& exclude_a,
                                  const std::unordered_set<TermVariable*>* exclude_b) {
            std::vector<TermVariable*> locals;
            for (TermVariable* fv : f->free_vars()) {
                if (exclude_a.count(fv)) continue;
                if (exclude_b && exclude_b->count(fv)) continue;
                locals.push_back(fv);
            }
            return locals;
        };

        // 6. Encode clauses into FactEntry / TransEntry / BadEntry
        for (const HornClause& c : prob.clauses) {
            // Skip dead clauses whose body relation is unreachable
            if (c.body.size() == 1 && !reachable[c.body[0].rel_id]) continue;

            if (c.is_fact() && c.head.has_value()) {
                auto it = out.rel_to_active_idx.find(c.head->rel_id);
                if (it == out.rel_to_active_idx.end()) continue;
                const uint32_t aidx = it->second;

                std::unordered_map<TermVariable*, Term*> subst;
                std::vector<std::pair<Term*, Term*>> deferred_eqs;
                for (size_t j = 0; j < c.head->args.size(); ++j) {
                    Term* arg = c.head->args[j];
                    TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                    if (arg->is_variable() && !subst.count(arg->as_var())) {
                        subst[arg->as_var()] = sx;
                    } else {
                        deferred_eqs.emplace_back(sx, arg);
                    }
                }
                std::vector<Term*> parts;
                if (out.use_loc) {
                    parts.push_back(out.loc_eq_formula(aidx, out.x));
                    emit_unused_defaults(aidx, out.x, parts);
                }
                if (c.constraint && c.constraint != th.true_term()) {
                    parts.push_back(substitute_term(th, c.constraint, subst));
                }
                for (const auto& [lhs, rhs] : deferred_eqs) {
                    parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
                }
                Term* f = simplify_chc_term(th, mk_conj(th, parts));
                if (f == th.false_term()) continue;
                FactEntry fe;
                fe.clause_id = c.id;
                fe.formula = f;
                fe.local_vars = collect_locals(f, out.x_set, nullptr);
                out.facts.push_back(std::move(fe));
            } else if (c.head.has_value() && c.body.size() == 1 &&
                       out.peeled_sink_rels.count(c.head->rel_id)) {
                // Virtual query via peeled 0-ary sink
                auto it = out.rel_to_active_idx.find(c.body[0].rel_id);
                if (it == out.rel_to_active_idx.end()) continue;
                const uint32_t aidx = it->second;

                std::unordered_map<TermVariable*, Term*> subst;
                std::vector<std::pair<Term*, Term*>> deferred_eqs;
                for (size_t j = 0; j < c.body[0].args.size(); ++j) {
                    Term* arg = c.body[0].args[j];
                    TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                    if (arg->is_variable() && !subst.count(arg->as_var())) {
                        subst[arg->as_var()] = sx;
                    } else {
                        deferred_eqs.emplace_back(sx, arg);
                    }
                }
                std::vector<Term*> parts;
                if (out.use_loc) {
                    parts.push_back(out.loc_eq_formula(aidx, out.x));
                    emit_unused_defaults(aidx, out.x, parts);
                }
                if (c.constraint && c.constraint != th.true_term()) {
                    parts.push_back(substitute_term(th, c.constraint, subst));
                }
                for (const auto& [lhs, rhs] : deferred_eqs) {
                    parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
                }
                Term* f = simplify_chc_term(th, mk_conj(th, parts));
                if (f == th.false_term()) continue;

                BadEntry be;
                be.clause_ids = {c.id, *true_query_clause[c.head->rel_id]};
                bool exact = false;
                Term* elim = eq_elim_non_keep(th, f, out.x_set, exact);
                be.formula = exact ? elim : f;
                be.local_vars = collect_locals(be.formula, out.x_set, nullptr);
                if (exact) {
                    be.qf_formula = elim;
                } else {
                    // Try exact LRA QE when all remaining local vars are Real
                    bool all_real_locals = !be.local_vars.empty() && !prob.has_ints() && !prob.has_bv();
                    for (TermVariable* lv : be.local_vars) {
                        if (!lv->sort()->real_sort()->is_real_sort()) {
                            all_real_locals = false;
                            break;
                        }
                    }
                    if (all_real_locals && be.local_vars.size() <= 3 && dag_size(be.formula) <= 96) {
                        bool changed = false;
                        Term* qe = mbp::eliminate_lra_quantifiers(
                            th, th.exists(be.local_vars, be.formula), changed);
                        if (qe && !term_contains_quantifier(qe) && is_pure_over_vars(qe, out.x_set)) {
                            be.qf_formula = simplify_chc_term(th, qe);
                            be.formula = be.qf_formula;
                            be.local_vars.clear();
                        }
                    }
                }
                if (!be.qf_formula) out.bad_qf_exact = false;
                out.bads.push_back(std::move(be));
            } else if (c.head.has_value() && c.body.size() == 1) {
                auto it1 = out.rel_to_active_idx.find(c.body[0].rel_id);
                auto it2 = out.rel_to_active_idx.find(c.head->rel_id);
                if (it1 == out.rel_to_active_idx.end() || it2 == out.rel_to_active_idx.end()) continue;
                const uint32_t a1 = it1->second;
                const uint32_t a2 = it2->second;

                std::unordered_map<TermVariable*, Term*> subst;
                std::vector<std::pair<Term*, Term*>> deferred_eqs;
                for (size_t j = 0; j < c.body[0].args.size(); ++j) {
                    Term* arg = c.body[0].args[j];
                    TermVariable* sx = out.x[out.active_param_slot[a1][j]];
                    if (arg->is_variable() && !subst.count(arg->as_var())) {
                        subst[arg->as_var()] = sx;
                    } else {
                        deferred_eqs.emplace_back(sx, arg);
                    }
                }
                for (size_t j = 0; j < c.head->args.size(); ++j) {
                    Term* arg = c.head->args[j];
                    TermVariable* sxp = out.xp[out.active_param_slot[a2][j]];
                    if (arg->is_variable() && !subst.count(arg->as_var())) {
                        subst[arg->as_var()] = sxp;
                    } else {
                        deferred_eqs.emplace_back(sxp, arg);
                    }
                }
                std::vector<Term*> parts;
                if (out.use_loc) {
                    parts.push_back(out.loc_eq_formula(a1, out.x));
                    emit_unused_defaults(a1, out.x, parts);
                    parts.push_back(out.loc_eq_formula(a2, out.xp));
                    emit_unused_defaults(a2, out.xp, parts);
                }
                if (c.constraint && c.constraint != th.true_term()) {
                    parts.push_back(substitute_term(th, c.constraint, subst));
                }
                for (const auto& [lhs, rhs] : deferred_eqs) {
                    parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
                }
                Term* f = simplify_chc_term(th, mk_conj(th, parts));
                if (f == th.false_term()) continue;

                // Try exact local-variable equality elimination on transitions too!
                std::unordered_set<TermVariable*> keep_xxp = out.x_set;
                keep_xxp.insert(out.xp_set.begin(), out.xp_set.end());
                bool exact = false;
                Term* elim = eq_elim_non_keep(th, f, keep_xxp, exact);

                TransEntry te;
                te.clause_id = c.id;
                te.formula = exact ? elim : f;
                te.local_vars = collect_locals(te.formula, out.x_set, &out.xp_set);
                out.trans.push_back(std::move(te));
            } else if (c.is_query() && c.body.size() == 1) {
                if (out.peeled_sink_rels.count(c.body[0].rel_id)) continue;
                auto it = out.rel_to_active_idx.find(c.body[0].rel_id);
                if (it == out.rel_to_active_idx.end()) continue;
                const uint32_t aidx = it->second;

                std::unordered_map<TermVariable*, Term*> subst;
                std::vector<std::pair<Term*, Term*>> deferred_eqs;
                for (size_t j = 0; j < c.body[0].args.size(); ++j) {
                    Term* arg = c.body[0].args[j];
                    TermVariable* sx = out.x[out.active_param_slot[aidx][j]];
                    if (arg->is_variable() && !subst.count(arg->as_var())) {
                        subst[arg->as_var()] = sx;
                    } else {
                        deferred_eqs.emplace_back(sx, arg);
                    }
                }
                std::vector<Term*> parts;
                if (out.use_loc) {
                    parts.push_back(out.loc_eq_formula(aidx, out.x));
                    emit_unused_defaults(aidx, out.x, parts);
                }
                if (c.constraint && c.constraint != th.true_term()) {
                    parts.push_back(substitute_term(th, c.constraint, subst));
                }
                for (const auto& [lhs, rhs] : deferred_eqs) {
                    parts.push_back(th.mk_eq(lhs, substitute_term(th, rhs, subst)));
                }
                Term* f = simplify_chc_term(th, mk_conj(th, parts));
                if (f == th.false_term()) continue;

                BadEntry be;
                be.clause_ids = {c.id};
                bool exact = false;
                Term* elim = eq_elim_non_keep(th, f, out.x_set, exact);
                be.formula = exact ? elim : f;
                be.local_vars = collect_locals(be.formula, out.x_set, nullptr);
                if (exact) {
                    be.qf_formula = elim;
                } else {
                    bool all_real_locals = !be.local_vars.empty() && !prob.has_ints() && !prob.has_bv();
                    for (TermVariable* lv : be.local_vars) {
                        if (!lv->sort()->real_sort()->is_real_sort()) {
                            all_real_locals = false;
                            break;
                        }
                    }
                    if (all_real_locals && be.local_vars.size() <= 3 && dag_size(be.formula) <= 96) {
                        bool changed = false;
                        Term* qe = mbp::eliminate_lra_quantifiers(
                            th, th.exists(be.local_vars, be.formula), changed);
                        if (qe && !term_contains_quantifier(qe) && is_pure_over_vars(qe, out.x_set)) {
                            be.qf_formula = simplify_chc_term(th, qe);
                            be.formula = be.qf_formula;
                            be.local_vars.clear();
                        }
                    }
                }
                if (!be.qf_formula) out.bad_qf_exact = false;
                out.bads.push_back(std::move(be));
            }
        }

        if (out.facts.empty()) {
            out.trivial_sat = true;
            for (const RelSym& r : prob.rels) {
                out.trivial_solution.set(r.id, r.fn, r.canonical_params, th.false_term());
            }
            return true;
        }
        if (out.bads.empty()) {
            out.trivial_sat = true;
            for (const RelSym& r : prob.rels) {
                out.trivial_solution.set(
                    r.id, r.fn, r.canonical_params,
                    out.rel_to_active_idx.count(r.id) ? th.true_term() : th.false_term());
            }
            return true;
        }

        return true;
    }
};

// =========================================================================
// Houdini 1-Inductive Auxiliary Invariant Discovery (Karr + Interval + Init)
// =========================================================================

struct AuxInvResult {
    std::vector<Term*> invariants; // Each verified 1-inductive simultaneously, over ts.x
    Term* conjunction = nullptr;   // Conjunction over ts.x (true_term if empty)
};

bool check_ts_consecution(const LinearTS& ts,
                          Term* inv,
                          Term* extra_ctx_x,
                          Term* extra_ctx_xp,
                          const TimeoutHandler* timeout,
                          const std::string& sat_solver);

AuxInvResult discover_aux_invariants(const LinearTS& ts,
                                     bool use_karr,
                                     bool use_interval,
                                     const TimeoutHandler* timeout,
                                     const std::string& sat_solver) {
    AuxInvResult res;
    Theory& th = *ts.th;
    res.conjunction = th.true_term();
    const ChcProblem& prob = *ts.prob;

    if (is_timed_out(timeout)) return res;

    std::vector<Term*> candidates;
    std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
    auto add_cand = [&](Term* t) {
        if (!t || candidates.size() >= 96) return;
        t = simplify_chc_term(th, t);
        if (t == th.true_term() || t == th.false_term()) return;
        if (!is_pure_over_vars(t, ts.x_set)) return;
        if (dag_size(t) > 64) return;
        if (seen.insert(t).second) {
            candidates.push_back(t);
        }
    };

    // 1. Karr affine invariants (for numeric non-BV problems)
    int64_t rem_ms = (timeout && timeout->has_timeout()) ? timeout->remaining_ms() : 0;
    int64_t karr_ms = (rem_ms > 0) ? std::clamp<int64_t>(rem_ms / 6, 30, 120) : 150;
    int64_t houdini_ms = (rem_ms > 0) ? std::clamp<int64_t>(rem_ms / 4, 50, 220) : 300;

    std::vector<Term*> karr_cands;
    if (use_karr && (prob.has_ints() || prob.has_reals()) && !prob.has_bv() &&
        prob.rels.size() <= 128 && !is_timed_out(timeout)) {
        ScopedSliceTimeout karr_tmo(timeout, karr_ms);
        auto karr_invs = KarrAffineAnalyzer::analyze(prob, &karr_tmo);
        auto exported = KarrAffineAnalyzer::export_invariants(
            prob, karr_invs, /*include_unreachable_false=*/false);
        for (const auto& [rid, list] : exported) {
            for (Term* inv : list) {
                std::vector<Term*> conjs;
                flatten_conjunction(inv, conjs);
                for (Term* c : conjs) {
                    if (Term* lifted = ts.lift_rel_pred(rid, c)) {
                        size_t prev_sz = candidates.size();
                        add_cand(lifted);
                        if (candidates.size() > prev_sz) karr_cands.push_back(candidates.back());
                    }
                }
            }
        }
    }

    // 2. IntervalPropagator bounds (for numeric non-BV problems)
    if (use_interval && (prob.has_ints() || prob.has_reals()) && !prob.has_bv() &&
        prob.rels.size() <= 64 && !is_timed_out(timeout)) {
        PredStore store(prob);
        IntervalPropagator::mine_predicates(prob, store, /*run_karr=*/false);
        for (uint32_t rid : ts.active_rels) {
            for (Term* p : store.preds(rid)) {
                if (Term* lifted = ts.lift_rel_pred(rid, p)) add_cand(lifted);
            }
        }
    }

    // 3. Direct Init conjuncts (pure over x, plus directional <=/>= relaxations of numeric equalities
    //    so monotone counters inherit bounds like `x >= 0` even across complex `ite`/`let` transitions)
    //    and negated Bad_qf conjuncts (works for LRA/LIA/BV/Bool!).
    if (ts.facts.size() == 1) {
        std::vector<Term*> iconjs;
        flatten_conjunction(ts.facts[0].formula, iconjs);
        for (Term* c : iconjs) {
            if (!is_pure_over_vars(c, ts.x_set)) continue;
            add_cand(c);
            if (c->is_application() && c->as_app()->function()->name() == smtlib::EQUALS &&
                c->as_app()->num_params() == 2) {
                Term* a = c->as_app()->param(0);
                Term* b = c->as_app()->param(1);
                Sort* rs = a->sort()->real_sort();
                if (rs->is_int_sort() || rs->is_real_sort()) {
                    Sort* s2[2] = {rs, rs};
                    FunctionSymbol* leq = th.get_function(smtlib::LEQ, s2);
                    add_cand(th.term(leq, a, b));
                    add_cand(th.term(leq, b, a));
                }
            }
        }
    }
    if (!ts.use_loc) {
        for (const BadEntry& be : ts.bads) {
            if (!be.qf_formula) continue;
            std::vector<Term*> bconjs;
            flatten_conjunction(be.qf_formula, bconjs);
            if (bconjs.size() <= 6) {
                for (Term* bc : bconjs) {
                    add_cand(th.mk_not(bc));
                }
            }
        }
    }

    if (candidates.empty() || is_timed_out(timeout)) return res;

    // 4. Fast batch incremental Houdini fixedpoint filter (1 SMT call per convergence round!)
    ScopedSliceTimeout houdini_tmo(timeout, houdini_ms);
    std::vector<bool> alive(candidates.size(), true);
    size_t alive_count = candidates.size();

    // 4a. Batch initiation filter: `Init(x) /\ (\/_{i in alive} !c_i(x))`
    {
        ChcWorkerSolver init_w(th, ts.worker_mode(), 0, &houdini_tmo, sat_solver);
        init_w.assert_formula(ts.instantiate_init(ts.x, nullptr, "h_init"));
        bool init_ok = true;
        while (alive_count > 0 && !is_timed_out(&houdini_tmo)) {
            std::vector<Term*> negs;
            negs.reserve(alive_count);
            for (size_t i = 0; i < candidates.size(); ++i) {
                if (alive[i]) negs.push_back(th.mk_not(candidates[i]));
            }
            init_w.push(1);
            init_w.assert_formula(mk_disj(th, negs));
            LBool r = init_w.check_sat();
            if (r == LBool::UNSAT) {
                init_w.pop(1);
                break;
            }
            if (r == LBool::SAT) {
                size_t dropped = 0;
                for (size_t i = 0; i < candidates.size(); ++i) {
                    if (!alive[i]) continue;
                    Term* ev = init_w.eval(candidates[i]);
                    if (ev == th.false_term()) {
                        alive[i] = false;
                        --alive_count;
                        ++dropped;
                    }
                }
                init_w.pop(1);
                if (dropped == 0) {
                    // Fallback: drop any candidate not confirmed true in the model
                    for (size_t i = 0; i < candidates.size(); ++i) {
                        if (!alive[i]) continue;
                        init_w.push(1);
                        init_w.assert_formula(th.mk_not(candidates[i]));
                        LBool ri = init_w.check_sat();
                        init_w.pop(1);
                        if (ri != LBool::UNSAT) {
                            alive[i] = false;
                            --alive_count;
                            break;
                        }
                    }
                }
            } else {
                init_w.pop(1);
                init_ok = false;
                break;
            }
        }
        if (!init_ok || is_timed_out(&houdini_tmo)) {
            alive_count = 0;
        }
    }

    if (alive_count == 0 || is_timed_out(&houdini_tmo)) return res;

    // 4b. Batch consecution fixedpoint filter: `Active(x) /\ T(x, x') /\ (\/_{i in alive} !c_i(x'))`
    std::vector<Term*> primed_cands(candidates.size(), nullptr);
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (alive[i]) primed_cands[i] = rename_state_vars(th, candidates[i], ts.x, ts.xp);
    }

    ChcWorkerSolver step_w(th, ts.worker_mode(), 0, &houdini_tmo, sat_solver);
    step_w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "h_tr"));
    std::vector<Term*> act_lits(candidates.size(), nullptr);
    for (size_t i = 0; i < candidates.size(); ++i) {
        if (!alive[i]) continue;
        Term* al = th.create_fresh_term_variable("h_act_" + std::to_string(i), th.bool_sort());
        act_lits[i] = al;
        step_w.assert_formula(th.mk_implies(al, candidates[i]));
    }

    bool converged = false;
    while (alive_count > 0 && !is_timed_out(&houdini_tmo)) {
        std::vector<Term*> assumps;
        std::vector<Term*> neg_primed;
        assumps.reserve(alive_count);
        neg_primed.reserve(alive_count);
        for (size_t i = 0; i < candidates.size(); ++i) {
            if (alive[i]) {
                assumps.push_back(act_lits[i]);
                neg_primed.push_back(th.mk_not(primed_cands[i]));
            }
        }
        step_w.push(1);
        step_w.assert_formula(mk_disj(th, neg_primed));
        LBool r = step_w.check_sat_assuming(assumps);
        if (r == LBool::UNSAT) {
            step_w.pop(1);
            converged = true;
            break;
        }
        if (r == LBool::SAT) {
            size_t dropped = 0;
            for (size_t i = 0; i < candidates.size(); ++i) {
                if (!alive[i]) continue;
                Term* ev = step_w.eval(primed_cands[i]);
                if (ev == th.false_term()) {
                    alive[i] = false;
                    --alive_count;
                    ++dropped;
                }
            }
            step_w.pop(1);
            if (dropped == 0) {
                for (size_t i = 0; i < candidates.size(); ++i) {
                    if (!alive[i]) continue;
                    step_w.push(1);
                    step_w.assert_formula(th.mk_not(primed_cands[i]));
                    LBool ri = step_w.check_sat_assuming(assumps);
                    step_w.pop(1);
                    if (ri != LBool::UNSAT) {
                        alive[i] = false;
                        --alive_count;
                        break;
                    }
                }
            }
        } else {
            step_w.pop(1);
            break;
        }
    }

    if (!converged) {
        // Fallback: if batch Houdini timed out, quickly check whether Karr invariants alone are valid
        if (!karr_cands.empty() && !is_timed_out(timeout)) {
            Term* kc = simplify_chc_term(th, mk_conj(th, karr_cands));
            ScopedSliceTimeout ktmo(timeout, 60);
            ChcWorkerSolver wi(th, ts.worker_mode(), 0, &ktmo, sat_solver);
            wi.assert_formula(ts.instantiate_init(ts.x, nullptr, "hk_i"));
            wi.assert_formula(th.mk_not(kc));
            if (wi.check_sat() == LBool::UNSAT &&
                check_ts_consecution(ts, kc, nullptr, nullptr, &ktmo, sat_solver)) {
                res.invariants = std::move(karr_cands);
                res.conjunction = kc;
            }
        }
        return res;
    }

    for (size_t i = 0; i < candidates.size(); ++i) {
        if (alive[i]) res.invariants.push_back(candidates[i]);
    }
    res.conjunction = simplify_chc_term(th, mk_conj(th, res.invariants));
    return res;
}

// =========================================================================
// 1-Inductive Invariant Verification Helper on LinearTS
// =========================================================================

bool check_ts_1inductive(const LinearTS& ts,
                         Term* inv,
                         const TimeoutHandler* timeout,
                         const std::string& sat_solver) {
    if (!inv) return false;
    Theory& th = *ts.th;
    if (!is_pure_over_vars(inv, ts.x_set)) return false;

    // 1. Init(x) /\ !inv(x) UNSAT
    {
        ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
        w.assert_formula(ts.instantiate_init(ts.x, nullptr, "chk_i"));
        w.assert_formula(th.mk_not(inv));
        if (w.check_sat() != LBool::UNSAT) return false;
    }
    // 2. inv(x) /\ T(x, x') /\ !inv(x') UNSAT
    if (!ts.trans.empty()) {
        ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
        w.assert_formula(inv);
        w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "chk_t"));
        w.assert_formula(th.mk_not(rename_state_vars(th, inv, ts.x, ts.xp)));
        if (w.check_sat() != LBool::UNSAT) return false;
    }
    // 3. inv(x) /\ Bad(x) UNSAT
    {
        ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
        w.assert_formula(inv);
        w.assert_formula(ts.instantiate_bad(ts.x, nullptr, "chk_b"));
        if (w.check_sat() != LBool::UNSAT) return false;
    }
    return true;
}

// Check if `inv(x) /\ T(x, x') => inv(x')` holds (assuming Init => inv and inv /\ Bad UNSAT)
bool check_ts_consecution(const LinearTS& ts,
                          Term* inv,
                          Term* extra_ctx_x,
                          Term* extra_ctx_xp,
                          const TimeoutHandler* timeout,
                          const std::string& sat_solver) {
    if (!inv) return false;
    if (ts.trans.empty()) return true;
    Theory& th = *ts.th;
    ChcWorkerSolver w(th, ts.worker_mode(), 0, timeout, sat_solver);
    if (extra_ctx_x && extra_ctx_x != th.true_term()) w.assert_formula(extra_ctx_x);
    w.assert_formula(inv);
    w.assert_formula(ts.instantiate_trans(ts.x, ts.xp, nullptr, "cons_t"));
    if (extra_ctx_xp && extra_ctx_xp != th.true_term()) w.assert_formula(extra_ctx_xp);
    w.assert_formula(th.mk_not(rename_state_vars(th, inv, ts.x, ts.xp)));
    return w.check_sat() == LBool::UNSAT;
}

// Identify index of the true selector in a SAT worker model (or 0 if single entry).
size_t pick_firing_index(Theory& th,
                         ChcWorkerSolver& worker,
                         const std::vector<Term*>& selectors,
                         size_t num_entries) {
    if (num_entries <= 1 || selectors.empty()) return 0;
    for (size_t i = 0; i < selectors.size(); ++i) {
        Term* ev = worker.eval(selectors[i]);
        if (ev == th.true_term()) return i;
    }
    return 0;
}

// =========================================================================
// ChcKind: 1-Inductive Invariant Synthesis from k-Inductive Proof (k >= 1)
// =========================================================================

// Method 1: Exact bounded weakest-preimage conjunction W_{k-1} for piecewise-functional transitions.
// Works natively across LRA, LIA, BV, and Bool without requiring interpolation!
Term* synthesize_functional_kind_invariant(const LinearTS& ts,
                                           uint32_t k,
                                           Term* aux_inv,
                                           Term* prop_p,
                                           const TimeoutHandler* timeout,
                                           const std::string& sat_solver) {
    if (k == 0 || !prop_p) return nullptr;
    Theory& th = *ts.th;
    std::vector<FunctionalBranch> branches;
    if (!ts.extract_functional_branches(branches, 6)) return nullptr;

    Term* cur = simplify_chc_term(th, prop_p);
    constexpr size_t kMaxDagSize = 4096;
    for (uint32_t step = 1; step < k; ++step) {
        if (is_timed_out(timeout)) return nullptr;
        std::vector<Term*> parts;
        parts.reserve(branches.size() + 1);
        parts.push_back(prop_p);
        for (const FunctionalBranch& br : branches) {
            std::unordered_map<TermVariable*, Term*> subst;
            subst.reserve(ts.x.size() * 2 + 1);
            for (size_t i = 0; i < ts.x.size(); ++i) {
                subst[ts.x[i]] = br.next[i];
            }
            Term* wp_br = substitute_term(th, cur, subst);
            Term* guarded = (br.guard == th.true_term()) ? wp_br : th.mk_implies(br.guard, wp_br);
            parts.push_back(guarded);
        }
        cur = simplify_chc_term(th, mk_conj(th, parts));
        if (dag_size(cur) > kMaxDagSize || bounded_tree_size(cur, 16000) > 16000) return nullptr;
    }
    Term* full = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{aux_inv, cur}));
    if (check_ts_1inductive(ts, full, timeout, sat_solver)) return full;
    return nullptr;
}

// Method 2: Sequential Craig-interpolated 1-inductive invariant synthesis for k >= 1.
// Given UNSAT Step(k) and UNSAT Base(0..k-1), computes J_1..J_k via binary cuts:
//   A_j = Init(X_j) \/ (J_{j-1}(X_{j-1}) /\ P(X_{j-1}) /\ T(X_{j-1}, X_j))
//   B_j = /\_{m=j}^{k-1} (P(X_m) /\ T(X_m, X_{m+1})) /\ Aux(X_k) /\ Bad(X_k)
// Guarantees I(x) = Aux(x) /\ J_1(x) /\ ... /\ J_k(x) is 1-inductive and safe!
Term* synthesize_interpolated_kind_invariant(const LinearTS& ts,
                                             uint32_t k,
                                             Term* aux_inv,
                                             Term* prop_p,
                                             const TimeoutHandler* timeout,
                                             const std::string& sat_solver) {
    if (k == 0 || !prop_p || ts.pure_bv) return nullptr;
    Theory& th = *ts.th;

    // Create fresh state variable vectors X_0, X_1, ..., X_k
    std::vector<std::vector<TermVariable*>> states(k + 1);
    for (uint32_t i = 0; i <= k; ++i) {
        states[i] = ts.make_fresh_state("ki_" + std::to_string(i));
    }

    // Pre-instantiate P(X_m) /\ T(X_m, X_{m+1}) for m = 0 .. k-1, and Aux(X_k) /\ Bad(X_k)
    std::vector<Term*> step_f(k, nullptr);
    for (uint32_t m = 0; m < k; ++m) {
        Term* pm = rename_state_vars(th, prop_p, ts.x, states[m]);
        Term* tm = ts.instantiate_trans(states[m], states[m + 1], nullptr,
                                        "ki_tr_" + std::to_string(m));
        step_f[m] = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{pm, tm}));
    }
    Term* bad_k = simplify_chc_term(
        th, mk_conj(th, std::vector<Term*>{
                            rename_state_vars(th, aux_inv, ts.x, states[k]),
                            ts.instantiate_bad(states[k], nullptr, "ki_bad")}));

    std::vector<Term*> j_list; // J_1 .. J_k over canonical ts.x
    j_list.reserve(k);
    Term* j_prev = prop_p; // J_0 = P(x)

    for (uint32_t j = 1; j <= k; ++j) {
        if (is_timed_out(timeout)) return nullptr;

        Term* init_j = ts.instantiate_init(states[j], nullptr, "ki_init_" + std::to_string(j));
        Term* prev_step = simplify_chc_term(
            th, mk_conj(th, std::vector<Term*>{
                                rename_state_vars(th, j_prev, ts.x, states[j - 1]),
                                step_f[j - 1]}));
        Term* formula_a = simplify_chc_term(th, th.mk_or(init_j, prev_step));

        std::vector<Term*> b_parts;
        b_parts.reserve(k - j + 1);
        for (uint32_t m = j; m < k; ++m) b_parts.push_back(step_f[m]);
        b_parts.push_back(bad_k);
        Term* formula_b = simplify_chc_term(th, mk_conj(th, b_parts));

        Term* itp_j = compute_clean_interpolant(
            th, formula_a, formula_b, states[j], /*strong_a_shadow=*/false, timeout, sat_solver);
        if (!itp_j) return nullptr;

        Term* j_canon = rename_state_vars(th, itp_j, states[j], ts.x);
        if (!is_pure_over_vars(j_canon, ts.x_set)) return nullptr;

        j_list.push_back(j_canon);
        j_prev = j_canon;

        // Early check: if Aux /\ J_1 /\ ... /\ J_j is ALREADY safe and 1-inductive, stop early!
        if (j < k && dag_size(j_canon) <= 256) {
            std::vector<Term*> cand_parts;
            cand_parts.reserve(j_list.size() + 1);
            if (aux_inv != th.true_term()) cand_parts.push_back(aux_inv);
            for (Term* jc : j_list) cand_parts.push_back(jc);
            Term* cand = simplify_chc_term(th, mk_conj(th, cand_parts));
            if (check_ts_consecution(ts, cand, nullptr, nullptr, timeout, sat_solver)) {
                ChcWorkerSolver bw(th, ts.worker_mode(), 0, timeout, sat_solver);
                bw.assert_formula(cand);
                bw.assert_formula(ts.instantiate_bad(ts.x, nullptr, "ki_early_b"));
                if (bw.check_sat() == LBool::UNSAT) {
                    return cand;
                }
            }
        }
    }

    // Final check with Aux /\ J_1 /\ ... /\ J_k (and optionally P)
    std::vector<Term*> all_parts;
    all_parts.reserve(j_list.size() + 2);
    if (aux_inv != th.true_term()) all_parts.push_back(aux_inv);
    for (Term* jc : j_list) all_parts.push_back(jc);
    Term* full = simplify_chc_term(th, mk_conj(th, all_parts));
    if (check_ts_1inductive(ts, full, timeout, sat_solver)) return full;

    all_parts.push_back(prop_p);
    Term* full_p = simplify_chc_term(th, mk_conj(th, all_parts));
    if (check_ts_1inductive(ts, full_p, timeout, sat_solver)) return full_p;

    return nullptr;
}

// =========================================================================
// Binary Transition Power Abstraction (TPA) Internal Engine
// =========================================================================

class TpaEngine {
public:
    TpaEngine(const ChcProblem& prob,
              const LinearTS& ts,
              const TpaConfig& cfg,
              const TimeoutHandler* timeout)
        : prob_(prob),
          ts_(ts),
          th_(*ts.th),
          cfg_(cfg),
          timeout_(timeout) {
        // Canonical 3-state variable copies: X0 (= ts.x), X1 (= ts.xp), X2 (fresh)
        x0_ = ts_.x;
        x1_ = ts_.xp;
        x2_ = ts_.make_fresh_state("tpa_x2");

        x0_set_.insert(x0_.begin(), x0_.end());
        x1_set_.insert(x1_.begin(), x1_.end());
        x2_set_.insert(x2_.begin(), x2_.end());
        x01_set_ = x0_set_;
        x01_set_.insert(x1_.begin(), x1_.end());
        x02_set_ = x0_set_;
        x02_set_.insert(x2_.begin(), x2_.end());

        x01_vec_.reserve(x0_.size() + x1_.size());
        x01_vec_.insert(x01_vec_.end(), x0_.begin(), x0_.end());
        x01_vec_.insert(x01_vec_.end(), x1_.begin(), x1_.end());

        x02_vec_.reserve(x0_.size() + x2_.size());
        x02_vec_.insert(x02_vec_.end(), x0_.begin(), x0_.end());
        x02_vec_.insert(x02_vec_.end(), x2_.begin(), x2_.end());
    }

    TpaResult run() {
        TpaResult res;
        if (is_timed_out(timeout_)) {
            res.reason_unknown = "timeout";
            return res;
        }

        // 1. Discover Houdini-verified 1-inductive auxiliary invariants (Karr + interval bounds)
        AuxInvResult aux;
        aux.conjunction = th_.true_term();
        if (cfg_.use_karr_invariants) {
            aux = discover_aux_invariants(ts_, /*use_karr=*/true, /*use_interval=*/true,
                                          timeout_, cfg_.sat_solver);
        }
        aux_inv_ = aux.conjunction;
        aux_inv_x1_ = rename_state_vars(th_, aux_inv_, x0_, x1_);

        // Immediate k=0 safety check with Aux alone
        if (aux_inv_ != th_.true_term()) {
            ChcWorkerSolver w(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            w.assert_formula(aux_inv_);
            w.assert_formula(ts_.instantiate_bad(x0_, nullptr, "tpa_aux_b"));
            if (w.check_sat() == LBool::UNSAT) {
                if (try_finalize_sat(aux_inv_, res)) return res;
            }
        }

        // Build effective Init, Trans, Bad restricted to verified 1-inductive Aux
        init_eff_ = simplify_chc_term(
            th_, mk_conj(th_, std::vector<Term*>{
                                  aux_inv_, ts_.instantiate_init(x0_, nullptr, "tpa_init")}));
        bad_eff_ = simplify_chc_term(
            th_, mk_conj(th_, std::vector<Term*>{
                                  aux_inv_, ts_.instantiate_bad(x0_, nullptr, "tpa_bad")}));
        trans_eff_ = simplify_chc_term(
            th_, mk_conj(th_, std::vector<Term*>{
                                  aux_inv_,
                                  ts_.instantiate_trans(x0_, x1_, nullptr, "tpa_tr"),
                                  aux_inv_x1_}));
        t_le1_ = simplify_chc_term(th_, th_.mk_or(mk_state_eq(th_, x0_, x1_), trans_eff_));

        // 2. Check 0-step reachability: Init_eff(X0) /\ Bad_eff(X0)
        {
            ChcWorkerSolver w0(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            std::vector<Term*> init_sels, bad_sels;
            w0.assert_formula(ts_.instantiate_init(x0_, &init_sels, "tpa0_i"));
            w0.assert_formula(ts_.instantiate_bad(x0_, &bad_sels, "tpa0_b"));
            LBool r0 = w0.check_sat();
            if (r0 == LBool::SAT) {
                size_t ii = pick_firing_index(th_, w0, init_sels, ts_.facts.size());
                size_t bi = pick_firing_index(th_, w0, bad_sels, ts_.bads.size());
                ChcCounterexample cex = ts_.build_cex(ts_.facts[ii].clause_id, {}, ts_.bads[bi]);
                if (try_finalize_unsat(std::move(cex), res)) return res;
                res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "cex-verification-failed";
                return res;
            }
            if (r0 != LBool::UNSAT) {
                res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "init-bad-unknown";
                return res;
            }
            // r0 == LBool::UNSAT:
            // Quick check: does a direct Craig interpolant of (Init_eff, Bad_eff) already work?
            Term* itp0 = compute_clean_interpolant(
                th_, init_eff_, bad_eff_, x0_, /*strong_a_shadow=*/true, timeout_, cfg_.sat_solver);
            if (itp0) {
                Term* cand = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{aux_inv_, itp0}));
                if (check_ts_consecution(ts_, cand, nullptr, nullptr, timeout_, cfg_.sat_solver)) {
                    if (try_finalize_sat(cand, res)) return res;
                }
            }
        }

        if (ts_.trans.empty()) {
            // No transitions at all and 0-step Init /\ Bad was proved UNSAT -> !Bad_qf or Aux /\ itp0 is inductive!
            if (ts_.bad_qf_exact) {
                Term* cand = simplify_chc_term(th_, th_.mk_not(ts_.instantiate_bad_qf(x0_)));
                if (try_finalize_sat(cand, res)) return res;
            }
            Term* itp0 = compute_clean_interpolant(
                th_, init_eff_, bad_eff_, x0_, /*strong_a_shadow=*/false, timeout_, cfg_.sat_solver);
            if (itp0) {
                Term* cand = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{aux_inv_, itp0}));
                if (try_finalize_sat(cand, res)) return res;
            }
            res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "empty-trans-invariant-failed";
            return res;
        }

        // 3. Initialize persistent base solver (level 0 exact T^{<=1}) and mine frame equalities
        init_base_solver();
        mine_frame_equalities();

        // 4. Main Binary Transition Power Abstraction loop over levels k = 0 .. cfg_.max_level
        for (uint32_t k = 0; k <= cfg_.max_level; ++k) {
            if (is_timed_out(timeout_)) {
                res.reason_unknown = "timeout";
                return res;
            }
            if (refinements_ >= cfg_.max_refinements) {
                res.reason_unknown = "refinement-limit";
                return res;
            }
            res.max_level_reached = k;
            ensure_level(k);

            ConcreteTrace trace;
            ProbeBudget root_budget{0, 0};
            PowerStatus st = check_power(k, init_eff_, bad_eff_, /*probe=*/false, root_budget, trace);
            res.refinements = refinements_;
            res.power_lemmas = total_power_lemmas();

            if (st == PowerStatus::Reachable) {
                // Verify and build exact counterexample from concrete trace
                if (trace.trans_clauses.size() <= cfg_.max_cex_steps) {
                    ChcCounterexample cex;
                    if (build_verified_trace_cex(trace, cex) &&
                        try_finalize_unsat(std::move(cex), res)) {
                        return res;
                    }
                }
                res.reason_unknown = "cex-exceeds-verifier-limit";
                return res;
            }
            if (st == PowerStatus::BudgetExceeded) {
                res.reason_unknown = "cex-step-budget-exceeded";
                return res;
            }
            if (st == PowerStatus::Failed) {
                res.reason_unknown = is_timed_out(timeout_) ? "timeout" : "interpolation-failed";
                return res;
            }

            // st == PowerStatus::Unreachable:
            // Init_eff(X0) /\ R_k(X0, X1) /\ Bad_eff(X1) is UNSAT!
            // Check fixedpoint & extract genuine 1-inductive invariant!
            if (Term* inv = try_extract_inductive_invariant(k)) {
                if (try_finalize_sat(inv, res)) return res;
            }
        }

        res.reason_unknown = "max-level-reached";
        return res;
    }

private:
    enum class PowerStatus : uint8_t {
        Unreachable = 0,
        Reachable = 1,
        BudgetExceeded = 2,
        Failed = 3,
    };

    struct ProbeBudget {
        int leaf_budget = 0; // Counts ONLY reachable leaves at level 0
        int node_budget = 0; // Counts recursive calls (decrements by 1, never halved!)
    };

    struct ConcreteTrace {
        std::vector<Term*> start_vals;      // Ground values of x0 at start
        std::vector<Term*> end_vals;        // Ground values of x0 at end
        std::vector<uint32_t> trans_clauses;
    };

    struct LevelState {
        std::vector<Term*> lemmas; // Each over (x0_, x1_)
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> lemma_set;

        // Persistent solver for `From(X0) /\ R_k(X0, X1) /\ To(X1)`
        std::unique_ptr<ChcWorkerSolver> reach_solver;
        size_t reach_synced = 0;

        // Persistent solver for `From(X0) /\ R_{k-1}(X0, X1) /\ R_{k-1}(X1, X2) /\ To(X2)` (k >= 1)
        std::unique_ptr<ChcWorkerSolver> comp_solver;
        size_t comp_synced = 0;
    };

    void init_base_solver() {
        base_solver_ = std::make_unique<ChcWorkerSolver>(
            th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
        base_sel_id_ = th_.create_fresh_term_variable("tpa_b_id", th_.bool_sort());
        std::vector<Term*> all_sels;
        all_sels.push_back(base_sel_id_);
        base_solver_->assert_formula(th_.mk_implies(base_sel_id_, mk_state_eq(th_, x0_, x1_)));
        base_trans_sels_.clear();
        base_trans_sels_.reserve(ts_.trans.size());
        for (size_t i = 0; i < ts_.trans.size(); ++i) {
            Term* sel = th_.create_fresh_term_variable("tpa_b_tr_" + std::to_string(i), th_.bool_sort());
            base_trans_sels_.push_back(sel);
            all_sels.push_back(sel);
            Term* tf = rename_state_and_primed(th_, ts_.trans[i].formula, ts_.x, x0_, ts_.xp, x1_,
                                               ts_.trans[i].local_vars, "tpa_bt_" + std::to_string(i));
            Term* full_t = mk_conj(th_, std::vector<Term*>{aux_inv_, tf, aux_inv_x1_});
            base_solver_->assert_formula(th_.mk_implies(sel, full_t));
        }
        base_solver_->assert_formula(mk_disj(th_, all_sels));
    }

    void mine_frame_equalities() {
        global_transitive_lemmas_.clear();
        if (ts_.trans.empty() || is_timed_out(timeout_)) return;
        int64_t rem = (timeout_ && timeout_->has_timeout()) ? timeout_->remaining_ms() : 0;
        int64_t ms = (rem > 0) ? std::clamp<int64_t>(rem / 6, 30, 120) : 150;
        ScopedSliceTimeout tmo(timeout_, ms);
        ChcWorkerSolver w(th_, WorkerMode::Standard, 0, &tmo, cfg_.sat_solver);
        w.assert_formula(trans_eff_);
        for (size_t i = 0; i < x0_.size(); ++i) {
            if (is_timed_out(&tmo)) break;
            Term* eq = th_.mk_eq(x0_[i], x1_[i]);
            w.push(1);
            w.assert_formula(th_.mk_not(eq));
            LBool r_eq = w.check_sat();
            w.pop(1);
            if (r_eq == LBool::UNSAT) {
                global_transitive_lemmas_.emplace_back(0u, eq);
                continue;
            }
            // For Int/Real state variables that do change, check global monotonicity
            // (`x' >= x` or `x' <= x`): both are reflexive and globally transitive!
            Sort* rs = x0_[i]->sort()->real_sort();
            if ((rs->is_int_sort() || rs->is_real_sort()) && !is_timed_out(&tmo)) {
                Sort* s2[2] = {rs, rs};
                FunctionSymbol* leq = th_.get_function(smtlib::LEQ, s2);
                Term* inc = th_.term(leq, x0_[i], x1_[i]); // x0 <= x1 (monotone non-decreasing)
                w.push(1);
                w.assert_formula(th_.mk_not(inc));
                LBool r_inc = w.check_sat();
                w.pop(1);
                if (r_inc == LBool::UNSAT) {
                    global_transitive_lemmas_.emplace_back(0u, inc);
                    continue;
                }
                if (!is_timed_out(&tmo)) {
                    Term* dec = th_.term(leq, x1_[i], x0_[i]); // x1 <= x0 (monotone non-increasing)
                    w.push(1);
                    w.assert_formula(th_.mk_not(dec));
                    LBool r_dec = w.check_sat();
                    w.pop(1);
                    if (r_dec == LBool::UNSAT) {
                        global_transitive_lemmas_.emplace_back(0u, dec);
                    }
                }
            }
        }
    }

    void ensure_level(uint32_t k) {
        while (levels_.size() <= k) {
            uint32_t cur_lvl = static_cast<uint32_t>(levels_.size());
            auto ls = std::make_unique<LevelState>();
            for (const auto& [min_lvl, gl] : global_transitive_lemmas_) {
                if (cur_lvl >= min_lvl && ls->lemma_set.insert(gl).second) {
                    ls->lemmas.push_back(gl);
                }
            }
            levels_.push_back(std::move(ls));
        }
    }

    void sync_reach_solver(uint32_t k) {
        LevelState& ls = *levels_[k];
        if (!ls.reach_solver) {
            ls.reach_solver = std::make_unique<ChcWorkerSolver>(
                th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            ls.reach_synced = 0;
        }
        while (ls.reach_synced < ls.lemmas.size()) {
            ls.reach_solver->assert_formula(ls.lemmas[ls.reach_synced]);
            ++ls.reach_synced;
        }
    }

    void sync_comp_solver(uint32_t k) {
        LevelState& ls = *levels_[k];
        const LevelState& prev = *levels_[k - 1];
        if (!ls.comp_solver) {
            ls.comp_solver = std::make_unique<ChcWorkerSolver>(
                th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            ls.comp_synced = 0;
        }
        while (ls.comp_synced < prev.lemmas.size()) {
            Term* lem01 = prev.lemmas[ls.comp_synced];
            Term* lem12 = rename_state_and_primed(th_, lem01, x0_, x1_, x1_, x2_);
            ls.comp_solver->assert_formula(lem01);
            ls.comp_solver->assert_formula(lem12);
            ++ls.comp_synced;
        }
    }

    bool add_level_lemma(uint32_t k, Term* raw_itp) {
        if (!raw_itp) return false;
        LevelState& ls = *levels_[k];
        std::vector<Term*> conjs;
        flatten_conjunction(simplify_chc_term(th_, raw_itp), conjs);
        std::vector<Term*> newly_added;
        for (Term* c : conjs) {
            if (!c || c == th_.true_term()) continue;
            if (!is_pure_over_vars(c, x01_set_)) continue;
            if (ls.lemmas.size() >= cfg_.max_lemmas_per_level) break;
            if (ls.lemma_set.insert(c).second) {
                ls.lemmas.push_back(c);
                newly_added.push_back(c);
            }
        }
        if (newly_added.empty()) return false;

        // Transitive & upward relative-transitive lemma promotion!
        // Any lemma L(x0, x1) satisfying L(x0, x1) /\ L(x1, x2) => L(x0, x2) holds across ALL
        // higher power levels m >= k without re-interpolating; even conditional lemmas like
        // (a >= 5000 => b' - b >= a' - a) push straight up through existing levels via comp_solver!
        for (Term* c : newly_added) {
            if (is_timed_out(timeout_) || dag_size(c) > 64) continue;
            Term* c12 = rename_state_and_primed(th_, c, x0_, x1_, x1_, x2_);
            Term* c02 = rename_state_vars(th_, c, x1_, x2_);
            bool self_trans = false;
            {
                ScopedSliceTimeout ttmo(timeout_, 30);
                ChcWorkerSolver tw(th_, WorkerMode::Standard, 0, &ttmo, cfg_.sat_solver);
                tw.assert_formula(c);
                tw.assert_formula(c12);
                tw.assert_formula(th_.mk_not(c02));
                self_trans = (tw.check_sat() == LBool::UNSAT);
            }
            if (self_trans) {
                global_transitive_lemmas_.emplace_back(k, c);
                for (uint32_t m = k + 1; m < levels_.size(); ++m) {
                    LevelState& ml = *levels_[m];
                    if (ml.lemmas.size() < cfg_.max_lemmas_per_level && ml.lemma_set.insert(c).second) {
                        ml.lemmas.push_back(c);
                    }
                }
            } else {
                // Push upward through existing levels m = k+1 .. where R_{m-1} o R_{m-1} => c(x0, x2)
                for (uint32_t m = k + 1; m < levels_.size() && !is_timed_out(timeout_); ++m) {
                    LevelState& ml = *levels_[m];
                    if (ml.lemma_set.count(c)) continue;
                    if (ml.lemmas.size() >= cfg_.max_lemmas_per_level) break;
                    sync_comp_solver(m);
                    ChcWorkerSolver& cw = *ml.comp_solver;
                    cw.push(1);
                    cw.assert_formula(th_.mk_not(c02));
                    LBool pr = cw.check_sat();
                    cw.pop(1);
                    if (pr == LBool::UNSAT) {
                        ml.lemma_set.insert(c);
                        ml.lemmas.push_back(c);
                    } else {
                        break;
                    }
                }
            }
        }
        return true;
    }

    Term* level_formula(uint32_t k) const {
        if (k >= levels_.size() || levels_[k]->lemmas.empty()) return th_.true_term();
        return simplify_chc_term(th_, mk_conj(th_, levels_[k]->lemmas));
    }

    uint32_t total_power_lemmas() const noexcept {
        uint32_t n = 0;
        for (const auto& ls : levels_) n += static_cast<uint32_t>(ls->lemmas.size());
        return n;
    }

    // Build point-state formula `/\ (x0_[i] = vals[i])` over x0_.
    Term* mk_point_formula(const std::vector<Term*>& vals) const {
        std::vector<Term*> eqs;
        eqs.reserve(x0_.size());
        for (size_t i = 0; i < x0_.size() && i < vals.size(); ++i) {
            if (vals[i]) eqs.push_back(th_.mk_eq(x0_[i], vals[i]));
        }
        return simplify_chc_term(th_, mk_conj(th_, eqs));
    }

    bool eval_state_vector(ChcWorkerSolver& w,
                           const std::vector<TermVariable*>& vars,
                           std::vector<Term*>& out_vals) const {
        out_vals.clear();
        out_vals.reserve(vars.size());
        for (TermVariable* v : vars) {
            Term* ev = w.eval(v);
            if (!ev || !ev->free_vars().empty()) return false;
            out_vals.push_back(ev);
        }
        return true;
    }

    // Generalize midpoint state X1 from active SAT model in `comp_solver` via MBP.
    // Returns formula over canonical `x0_` (or nullptr if MBP cannot project).
    Term* project_midpoint_cube(ChcWorkerSolver& w,
                                const std::vector<Term*>& formulas_over_x012) const {
        if (!cfg_.use_mbp) return nullptr;
        std::vector<Term*> flat;
        for (Term* f : formulas_over_x012) {
            if (f && f != th_.true_term()) flatten_conjunction(f, flat);
        }
        if (flat.empty()) return nullptr;

        std::vector<Term*> elim_terms;
        std::unordered_set<TermVariable*> seen_elim;
        for (Term* f : flat) {
            for (TermVariable* fv : f->free_vars()) {
                if (x1_set_.count(fv)) continue;
                Sort* rs = fv->sort()->real_sort();
                if (!rs->is_int_sort() && !rs->is_real_sort() && !rs->is_bool_sort()) {
                    return nullptr;
                }
                if (seen_elim.insert(fv).second) {
                    elim_terms.push_back(fv);
                }
            }
        }
        if (elim_terms.empty()) {
            Term* raw = simplify_chc_term(th_, mk_conj(th_, flat));
            if (is_pure_over_vars(raw, x1_set_)) {
                return rename_state_vars(th_, raw, x1_, x0_);
            }
            return nullptr;
        }

        mbp::EvalFn eval_fn = [&](Term* t) -> Term* { return w.eval(t); };
        try {
            Term* proj = mbp::generalize_model(th_, eval_fn, flat, elim_terms,
                                               mbp::GenMode::PROJ_LOCAL, 8);
            if (proj && proj != th_.false_term() && proj != th_.true_term() &&
                is_pure_over_vars(proj, x1_set_) && dag_size(proj) <= 256) {
                return rename_state_vars(th_, simplify_chc_term(th_, proj), x1_, x0_);
            }
        } catch (const std::exception&) {
            return nullptr;
        }
        return nullptr;
    }

    // Collect local variables of a state formula `f` (free vars outside `x0_`).
    std::vector<TermVariable*> state_locals(Term* f) const {
        std::vector<TermVariable*> locs;
        if (!f) return locs;
        for (TermVariable* fv : f->free_vars()) {
            if (!x0_set_.count(fv)) locs.push_back(fv);
        }
        return locs;
    }

    PowerStatus check_power(uint32_t level,
                            Term* from_x0,
                            Term* to_x0,
                            bool probe,
                            ProbeBudget& budget,
                            ConcreteTrace& out_trace) {
        if (is_timed_out(timeout_)) return PowerStatus::Failed;
        if (refinements_ >= cfg_.max_refinements) return PowerStatus::Failed;
        if (probe) {
            if (budget.leaf_budget <= 0 || budget.node_budget <= 0) {
                return PowerStatus::BudgetExceeded;
            }
            --budget.node_budget;
        }

        ensure_level(level);
        const auto from_locs = state_locals(from_x0);
        const auto to_locs = state_locals(to_x0);

        // Quick abstract check against current R_level(X0, X1)
        {
            sync_reach_solver(level);
            ChcWorkerSolver& rw = *levels_[level]->reach_solver;
            Term* from_inst = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "rf");
            Term* to_inst = rename_state_vars(th_, to_x0, x0_, x1_, to_locs, "rt");
            rw.push(1);
            rw.assert_formula(from_inst);
            rw.assert_formula(to_inst);
            LBool r = rw.check_sat();
            rw.pop(1);
            if (r == LBool::UNSAT) return PowerStatus::Unreachable;
            if (r == LBool::UNKNOWN) return PowerStatus::Failed;
        }

        // Base case level == 0: check exact 0-or-1 step T^{<=1}(X0, X1)
        if (level == 0) {
            Term* from_inst = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "bf");
            Term* to_inst = rename_state_vars(th_, to_x0, x0_, x1_, to_locs, "bt");

            // Prefer 0-step reachability (`sel_id`) first to keep counterexamples minimal!
            base_solver_->push(1);
            base_solver_->assert_formula(from_inst);
            base_solver_->assert_formula(to_inst);
            Term* id_assump[1] = {base_sel_id_};
            LBool r_id = base_solver_->check_sat_assuming(id_assump);
            if (r_id == LBool::SAT) {
                out_trace.trans_clauses.clear();
                bool ok_s = eval_state_vector(*base_solver_, x0_, out_trace.start_vals);
                out_trace.end_vals = out_trace.start_vals;
                base_solver_->pop(1);
                if (probe) --budget.leaf_budget;
                return ok_s ? PowerStatus::Reachable : PowerStatus::Failed;
            }

            LBool r = base_solver_->check_sat();
            if (r == LBool::SAT) {
                out_trace.trans_clauses.clear();
                bool ok_s = eval_state_vector(*base_solver_, x0_, out_trace.start_vals);
                bool ok_e = eval_state_vector(*base_solver_, x1_, out_trace.end_vals);
                if (base_solver_->eval(base_sel_id_) != th_.true_term() && !ts_.trans.empty()) {
                    size_t ti = pick_firing_index(th_, *base_solver_, base_trans_sels_, ts_.trans.size());
                    out_trace.trans_clauses.push_back(ts_.trans[ti].clause_id);
                }
                base_solver_->pop(1);
                if (probe) --budget.leaf_budget;
                return (ok_s && ok_e) ? PowerStatus::Reachable : PowerStatus::Failed;
            }
            base_solver_->pop(1);
            if (r != LBool::UNSAT) return PowerStatus::Failed;

            // UNSAT at level 0: compute Craig interpolant I_0(X0, X1) between A = T^{<=1} and B = From /\ To
            Term* formula_b = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{from_inst, to_inst}));
            Term* itp0 = compute_clean_interpolant(
                th_, t_le1_, formula_b, x01_vec_, /*strong_a_shadow=*/true, timeout_, cfg_.sat_solver);
            if (!itp0) return PowerStatus::Failed;
            ++refinements_;
            if (!add_level_lemma(0, itp0)) return PowerStatus::Failed;
            return PowerStatus::Unreachable;
        }

        // Recursive case level >= 1: check `From(X0) /\ R_{k-1}(X0, X1) /\ R_{k-1}(X1, X2) /\ To(X2)`
        const uint32_t max_local_iters = probe ? 16u : 48u;
        for (uint32_t iter = 0; iter < max_local_iters; ++iter) {
            if (is_timed_out(timeout_)) return PowerStatus::Failed;
            if (refinements_ >= cfg_.max_refinements) return PowerStatus::Failed;
            if (probe && (budget.leaf_budget <= 0 || budget.node_budget <= 0)) {
                return PowerStatus::BudgetExceeded;
            }

            // Check if R_level already blocks (From, To)
            if (iter > 0) {
                sync_reach_solver(level);
                ChcWorkerSolver& rw = *levels_[level]->reach_solver;
                Term* from_inst = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "rf2");
                Term* to_inst = rename_state_vars(th_, to_x0, x0_, x1_, to_locs, "rt2");
                rw.push(1);
                rw.assert_formula(from_inst);
                rw.assert_formula(to_inst);
                LBool rr = rw.check_sat();
                rw.pop(1);
                if (rr == LBool::UNSAT) return PowerStatus::Unreachable;
                if (rr == LBool::UNKNOWN) return PowerStatus::Failed;
            }

            sync_comp_solver(level);
            ChcWorkerSolver& cw = *levels_[level]->comp_solver;
            Term* from_inst = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "cf");
            Term* to_inst = rename_state_vars(th_, to_x0, x0_, x2_, to_locs, "ct");
            cw.push(1);
            cw.assert_formula(from_inst);
            cw.assert_formula(to_inst);
            LBool r = cw.check_sat();

            if (r == LBool::UNSAT) {
                cw.pop(1);
                // Interpolate A = R_{k-1}(X0, X1) /\ R_{k-1}(X1, X2), B = From(X0) /\ To(X2) over (X0, X2)
                Term* r_prev01 = level_formula(level - 1);
                Term* r_prev12 = rename_state_and_primed(th_, r_prev01, x0_, x1_, x1_, x2_);
                Term* formula_a = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{r_prev01, r_prev12}));
                Term* formula_b = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{from_inst, to_inst}));
                Term* itp_k = compute_clean_interpolant(
                    th_, formula_a, formula_b, x02_vec_, /*strong_a_shadow=*/true, timeout_, cfg_.sat_solver);
                if (!itp_k) return PowerStatus::Failed;
                Term* itp_canon = rename_state_vars(th_, itp_k, x2_, x1_);
                ++refinements_;
                if (!add_level_lemma(level, itp_canon)) return PowerStatus::Failed;
                return PowerStatus::Unreachable;
            }

            if (r != LBool::SAT) {
                cw.pop(1);
                return PowerStatus::Failed;
            }

            // SAT: extract concrete midpoint s_mid and MBP-generalized Mid_L / Mid_R cubes
            std::vector<Term*> mid_vals;
            bool got_mid = eval_state_vector(cw, x1_, mid_vals);
            Term* mid_pt = got_mid ? mk_point_formula(mid_vals) : nullptr;

            Term* mid_l = nullptr;
            Term* mid_r = nullptr;
            if (cfg_.use_mbp) {
                Term* r_prev01 = level_formula(level - 1);
                Term* r_prev12 = rename_state_and_primed(th_, r_prev01, x0_, x1_, x1_, x2_);
                mid_l = project_midpoint_cube(cw, {from_inst, r_prev01});
                mid_r = project_midpoint_cube(cw, {r_prev12, to_inst});
            }
            cw.pop(1); // Pop BEFORE recursive calls!

            if (!mid_pt) return PowerStatus::Failed;

            const size_t prev_lemmas_before = levels_[level - 1]->lemmas.size();
            auto can_probe = [&]() -> bool {
                return !probe || (budget.leaf_budget > 0 && budget.node_budget > 0);
            };
            auto try_refute_half = [&](Term* sub_from, Term* sub_to,
                                       ConcreteTrace& sub_trace) -> PowerStatus {
                if (probe) {
                    // Pure binary-search descent: cap child to 1 reachable leaf so any
                    // 2^k-step reachable half aborts in O(level) and yields to its sibling!
                    ProbeBudget sub_b{1, budget.node_budget};
                    PowerStatus s = check_power(level - 1, sub_from, sub_to, /*probe=*/true, sub_b, sub_trace);
                    budget.node_budget = sub_b.node_budget;
                    if (s == PowerStatus::Reachable && budget.leaf_budget > 0) --budget.leaf_budget;
                    return s;
                }
                int k_int = static_cast<int>(std::min<uint32_t>(level, 1000u));
                ProbeBudget fresh_b{2, k_int * (k_int + 3) + 40};
                return check_power(level - 1, sub_from, sub_to, /*probe=*/true, fresh_b, sub_trace);
            };

            // Inside deep probes (`probe == true`), skip extra Mid_R / Mid_L branching and do pure
            // O(k^2) midpoint binary search (`From -> mid_pt`, then `mid_pt -> To`) so we never
            // branch 4-ways at every depth! At the root (`!probe`), try MBP-generalized Mid_R/Mid_L
            // first for maximum relational interpolant quality!
            if (!probe && mid_r && mid_r != mid_pt) {
                ConcreteTrace tr1;
                PowerStatus s1 = try_refute_half(from_x0, mid_r, tr1);
                if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                    continue;
                }
                if (s1 == PowerStatus::Failed) return PowerStatus::Failed;
                if (s1 == PowerStatus::Reachable && !tr1.end_vals.empty()) {
                    Term* end_pt = mk_point_formula(tr1.end_vals);
                    ConcreteTrace tr2;
                    PowerStatus s2 = try_refute_half(end_pt, to_x0, tr2);
                    if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                        continue;
                    }
                    if (s2 == PowerStatus::Reachable) {
                        out_trace = stitch_traces(tr1, tr2);
                        return PowerStatus::Reachable;
                    }
                    if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
                }
            }

            if (!probe && mid_l && mid_l != mid_pt) {
                ConcreteTrace tr2;
                PowerStatus s2 = try_refute_half(mid_l, to_x0, tr2);
                if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                    continue;
                }
                if (s2 == PowerStatus::Failed) return PowerStatus::Failed;
            }

            // Pure midpoint bisection `From -> Pt(s_mid)` and `Pt(s_mid) -> To`
            if (can_probe()) {
                ConcreteTrace tr1, tr2;
                PowerStatus s1 = try_refute_half(from_x0, mid_pt, tr1);
                if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                    continue;
                }
                if (s1 == PowerStatus::Unreachable || s1 == PowerStatus::Failed) {
                    return PowerStatus::Failed;
                }

                // Always check the sibling half if the first half was reachable or exceeded budget!
                if (!probe || budget.node_budget > 0) {
                    PowerStatus s2 = try_refute_half(mid_pt, to_x0, tr2);
                    if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                        continue;
                    }
                    if (s2 == PowerStatus::Unreachable || s2 == PowerStatus::Failed) {
                        return PowerStatus::Failed;
                    }

                    if (s1 == PowerStatus::Reachable && s2 == PowerStatus::Reachable) {
                        out_trace = stitch_traces(tr1, tr2);
                        return PowerStatus::Reachable;
                    }
                }
            }

            if (probe) {
                return PowerStatus::BudgetExceeded;
            }

            // Step 4 (Root exact CEX confirmation): try concrete check on BOTH halves before giving up
            // (if one half exceeds max_cex_steps, the OTHER half might still be unreachable and refine R!)
            ConcreteTrace ex1, ex2;
            const int capped_cex_steps = static_cast<int>(std::min<uint32_t>(cfg_.max_cex_steps, 100000u));
            int cex_b1 = capped_cex_steps;
            PowerStatus es1 = check_power_concrete(level - 1, from_x0, mid_pt, cex_b1, ex1);
            if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                continue;
            }
            if (es1 == PowerStatus::Unreachable || es1 == PowerStatus::Failed) {
                return PowerStatus::Failed;
            }
            int cex_b2 = (es1 == PowerStatus::Reachable)
                             ? (capped_cex_steps - static_cast<int>(std::min<size_t>(ex1.trans_clauses.size(), 100000u)))
                             : capped_cex_steps;
            if (cex_b2 >= 0) {
                PowerStatus es2 = check_power_concrete(level - 1, mid_pt, to_x0, cex_b2, ex2);
                if (levels_[level - 1]->lemmas.size() > prev_lemmas_before) {
                    continue;
                }
                if (es2 == PowerStatus::Unreachable || es2 == PowerStatus::Failed) {
                    return PowerStatus::Failed;
                }
                if (es1 == PowerStatus::Reachable && es2 == PowerStatus::Reachable) {
                    out_trace = stitch_traces(ex1, ex2);
                    return PowerStatus::Reachable;
                }
            }
            return PowerStatus::BudgetExceeded;
        }
        return PowerStatus::Failed;
    }

    // Exact concrete path constructor (bounded by `step_budget`), still refining R if UNSAT is found!
    PowerStatus check_power_concrete(uint32_t level,
                                     Term* from_x0,
                                     Term* to_x0,
                                     int& step_budget,
                                     ConcreteTrace& out_trace) {
        if (is_timed_out(timeout_)) return PowerStatus::Failed;
        if (step_budget < 0) return PowerStatus::BudgetExceeded;
        if (level == 0) {
            ProbeBudget dummy{1, 1};
            PowerStatus s = check_power(0, from_x0, to_x0, /*probe=*/false, dummy, out_trace);
            if (s == PowerStatus::Reachable) {
                step_budget -= static_cast<int>(out_trace.trans_clauses.size());
                if (step_budget < 0) return PowerStatus::BudgetExceeded;
            }
            return s;
        }
        ensure_level(level);
        const auto from_locs = state_locals(from_x0);
        const auto to_locs = state_locals(to_x0);

        for (uint32_t iter = 0; iter < 32; ++iter) {
            if (is_timed_out(timeout_)) return PowerStatus::Failed;
            if (refinements_ >= cfg_.max_refinements) return PowerStatus::Failed;

            sync_comp_solver(level);
            ChcWorkerSolver& cw = *levels_[level]->comp_solver;
            Term* from_inst = rename_state_vars(th_, from_x0, x0_, x0_, from_locs, "ecf");
            Term* to_inst = rename_state_vars(th_, to_x0, x0_, x2_, to_locs, "ect");
            cw.push(1);
            cw.assert_formula(from_inst);
            cw.assert_formula(to_inst);
            LBool r = cw.check_sat();
            if (r == LBool::UNSAT) {
                cw.pop(1);
                Term* r_prev01 = level_formula(level - 1);
                Term* r_prev12 = rename_state_and_primed(th_, r_prev01, x0_, x1_, x1_, x2_);
                Term* formula_a = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{r_prev01, r_prev12}));
                Term* formula_b = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{from_inst, to_inst}));
                Term* itp_k = compute_clean_interpolant(
                    th_, formula_a, formula_b, x02_vec_, /*strong_a_shadow=*/true, timeout_, cfg_.sat_solver);
                if (!itp_k) return PowerStatus::Failed;
                Term* itp_canon = rename_state_vars(th_, itp_k, x2_, x1_);
                ++refinements_;
                if (!add_level_lemma(level, itp_canon)) return PowerStatus::Failed;
                return PowerStatus::Unreachable;
            }
            if (r != LBool::SAT) {
                cw.pop(1);
                return PowerStatus::Failed;
            }
            std::vector<Term*> mid_vals;
            bool ok = eval_state_vector(cw, x1_, mid_vals);
            cw.pop(1);
            if (!ok) return PowerStatus::Failed;
            Term* mid_pt = mk_point_formula(mid_vals);

            const size_t prev_cnt = levels_[level - 1]->lemmas.size();
            ConcreteTrace t1, t2;
            PowerStatus s1 = check_power_concrete(level - 1, from_x0, mid_pt, step_budget, t1);
            if (levels_[level - 1]->lemmas.size() > prev_cnt) {
                continue;
            }
            if (s1 == PowerStatus::Unreachable) return PowerStatus::Failed;
            if (s1 != PowerStatus::Reachable) return s1;

            PowerStatus s2 = check_power_concrete(level - 1, mid_pt, to_x0, step_budget, t2);
            if (levels_[level - 1]->lemmas.size() > prev_cnt) {
                continue;
            }
            if (s2 == PowerStatus::Unreachable) return PowerStatus::Failed;
            if (s2 != PowerStatus::Reachable) return s2;

            out_trace = stitch_traces(t1, t2);
            return PowerStatus::Reachable;
        }
        return PowerStatus::Failed;
    }

    static ConcreteTrace stitch_traces(const ConcreteTrace& a, const ConcreteTrace& b) {
        ConcreteTrace out;
        out.start_vals = a.start_vals;
        out.end_vals = b.end_vals;
        out.trans_clauses.reserve(a.trans_clauses.size() + b.trans_clauses.size());
        out.trans_clauses.insert(out.trans_clauses.end(),
                                 a.trans_clauses.begin(), a.trans_clauses.end());
        out.trans_clauses.insert(out.trans_clauses.end(),
                                 b.trans_clauses.begin(), b.trans_clauses.end());
        return out;
    }

    bool build_verified_trace_cex(const ConcreteTrace& trace, ChcCounterexample& out_cex) const {
        if (trace.start_vals.empty() || trace.end_vals.empty()) return false;
        // Identify matching fact clause for start_vals
        uint32_t init_cid = ts_.facts[0].clause_id;
        if (ts_.facts.size() > 1) {
            ChcWorkerSolver wi(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            std::vector<Term*> sels;
            wi.assert_formula(mk_point_formula(trace.start_vals));
            wi.assert_formula(ts_.instantiate_init(x0_, &sels, "tpa_ci"));
            if (wi.check_sat() != LBool::SAT) return false;
            size_t idx = pick_firing_index(th_, wi, sels, ts_.facts.size());
            init_cid = ts_.facts[idx].clause_id;
        }
        // Identify matching bad entry for end_vals
        size_t bad_idx = 0;
        if (ts_.bads.size() > 1) {
            ChcWorkerSolver wb(th_, WorkerMode::Standard, 0, timeout_, cfg_.sat_solver);
            std::vector<Term*> sels;
            wb.assert_formula(mk_point_formula(trace.end_vals));
            wb.assert_formula(ts_.instantiate_bad(x0_, &sels, "tpa_cb"));
            if (wb.check_sat() != LBool::SAT) return false;
            bad_idx = pick_firing_index(th_, wb, sels, ts_.bads.size());
        }
        out_cex = ts_.build_cex(init_cid, trace.trans_clauses, ts_.bads[bad_idx]);
        return true;
    }

    // =====================================================================
    // Fixedpoint Detection & 1-Inductive Invariant Extraction at Level k
    // =====================================================================
    Term* try_extract_inductive_invariant(uint32_t k) {
        Term* rk01 = level_formula(k);
        Term* bad_x1 = rename_state_vars(th_, bad_eff_, x0_, x1_, state_locals(bad_eff_), "inv_b1");

        // 1. Fast Check 1: Direct forward state interpolant of (Init_eff(X0) /\ R_k(X0, X1), Bad_eff(X1))
        Term* init_rk01 = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{init_eff_, rk01}));
        Term* inv_fwd = nullptr;
        {
            ScopedSliceTimeout ftmo(timeout_, 250);
            if (Term* itp_fwd = compute_clean_interpolant(
                    th_, init_rk01, bad_x1, x1_, /*strong_a_shadow=*/false, &ftmo, cfg_.sat_solver)) {
                Term* canon = rename_state_vars(th_, itp_fwd, x1_, x0_);
                inv_fwd = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{aux_inv_, canon}));
                if (check_ts_consecution(ts_, inv_fwd, nullptr, nullptr, &ftmo, cfg_.sat_solver)) {
                    return inv_fwd;
                }
            }
        }

        if (is_timed_out(timeout_)) return nullptr;

        // 2. Exact Fixedpoint Check 2: Init-restricted forward T-closure of R_k:
        //    Init_eff(X0) /\ R_k(X0, X1) /\ T_eff(X1, X2) /\ !R_k(X0, X2)  UNSAT?
        Term* tr12 = rename_state_and_primed(th_, trans_eff_, x0_, x1_, x1_, x2_,
                                             state_locals_2(trans_eff_), "fp_t12");
        Term* rk02 = rename_state_vars(th_, rk01, x1_, x2_);
        bool fwd_closed = false;
        {
            ScopedSliceTimeout ctmo(timeout_, 200);
            ChcWorkerSolver w(th_, WorkerMode::Standard, 0, &ctmo, cfg_.sat_solver);
            w.assert_formula(init_rk01);
            w.assert_formula(tr12);
            w.assert_formula(th_.mk_not(rk02));
            fwd_closed = (w.check_sat() == LBool::UNSAT);
        }
        if (fwd_closed) {
            // 2a. Exact equality elimination of X0 from `Init_eff(X0) /\ R_k(X0, X1)`
            bool exact = false;
            Term* elim = eq_elim_non_keep(th_, init_rk01, x1_set_, exact);
            if (exact) {
                Term* cand = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{
                                          aux_inv_, rename_state_vars(th_, elim, x1_, x0_)}));
                if (check_ts_1inductive(ts_, cand, timeout_, cfg_.sat_solver)) return cand;
            }
            // 2b. Small-scale LRA QE if pure Real/Bool
            if (!prob_.has_ints() && !prob_.has_bv() && dag_size(init_rk01) <= 64) {
                std::vector<TermVariable*> elim_v;
                bool all_real = true;
                for (TermVariable* fv : init_rk01->free_vars()) {
                    if (!x1_set_.count(fv)) {
                        if (!fv->sort()->real_sort()->is_real_sort()) {
                            all_real = false;
                            break;
                        }
                        elim_v.push_back(fv);
                    }
                }
                if (all_real && !elim_v.empty() && elim_v.size() <= 3) {
                    bool changed = false;
                    Term* qe = mbp::eliminate_lra_quantifiers(th_, th_.exists(elim_v, init_rk01), changed);
                    if (qe && !term_contains_quantifier(qe) && is_pure_over_vars(qe, x1_set_)) {
                        Term* cand = simplify_chc_term(
                            th_, mk_conj(th_, std::vector<Term*>{
                                                  aux_inv_, rename_state_vars(th_, qe, x1_, x0_)}));
                        if (check_ts_1inductive(ts_, cand, timeout_, cfg_.sat_solver)) return cand;
                    }
                }
            }
            // 2c. Iterative Craig strengthening of `inv_fwd` against guaranteed-inductive S(X1):
            //     A = Init_eff(X0) /\ R_k(X0, X1),  B = T_eff(X1, X2) /\ !I(X2)  (GUARANTEED UNSAT!)
            Term* cur = inv_fwd ? inv_fwd : aux_inv_;
            for (uint32_t s_it = 0; s_it < 16 && !is_timed_out(timeout_); ++s_it) {
                Term* cur_x2 = rename_state_vars(th_, cur, x0_, x2_);
                Term* form_b = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{tr12, th_.mk_not(cur_x2)}));
                Term* j1 = compute_clean_interpolant(
                    th_, init_rk01, form_b, x1_, /*strong_a_shadow=*/false, timeout_, cfg_.sat_solver);
                if (!j1) break;
                Term* j0 = rename_state_vars(th_, j1, x1_, x0_);
                Term* nxt = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{cur, j0}));
                if (nxt == cur) break;
                cur = nxt;
                if (check_ts_1inductive(ts_, cur, timeout_, cfg_.sat_solver)) return cur;
            }
        }

        if (is_timed_out(timeout_)) return nullptr;

        // 3. Exact Fixedpoint Check 3: Bad-restricted backward T-closure of R_k:
        //    T_eff(X0, X1) /\ R_k(X1, X2) /\ Bad_eff(X2) /\ !R_k(X0, X2)  UNSAT?
        Term* rk12 = rename_state_and_primed(th_, rk01, x0_, x1_, x1_, x2_);
        Term* bad_x2 = rename_state_vars(th_, bad_eff_, x0_, x2_, state_locals(bad_eff_), "inv_b2");
        Term* rk_bad12 = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{rk12, bad_x2}));
        bool bwd_closed = false;
        {
            ScopedSliceTimeout ctmo(timeout_, 200);
            ChcWorkerSolver w(th_, WorkerMode::Standard, 0, &ctmo, cfg_.sat_solver);
            w.assert_formula(trans_eff_);
            w.assert_formula(rk_bad12);
            w.assert_formula(th_.mk_not(rk02));
            bwd_closed = (w.check_sat() == LBool::UNSAT);
        }
        if (bwd_closed) {
            Term* rk_bad01 = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{rk01, bad_x1}));
            // 3a. Exact equality elimination of X1 from `R_k(X0, X1) /\ Bad_eff(X1)`
            bool exact = false;
            Term* elim = eq_elim_non_keep(th_, rk_bad01, x0_set_, exact);
            if (exact) {
                Term* cand = simplify_chc_term(
                    th_, mk_conj(th_, std::vector<Term*>{aux_inv_, th_.mk_not(elim)}));
                if (check_ts_1inductive(ts_, cand, timeout_, cfg_.sat_solver)) return cand;
            }
            // 3b. Direct dual state interpolant + iterative dual Craig weakening of `inv_bwd`:
            Term* inv_bwd = nullptr;
            if (Term* itp_bwd = compute_clean_interpolant(
                    th_, init_eff_, rk_bad01, x0_, /*strong_a_shadow=*/false, timeout_, cfg_.sat_solver)) {
                inv_bwd = simplify_chc_term(th_, mk_conj(th_, std::vector<Term*>{aux_inv_, itp_bwd}));
                if (check_ts_consecution(ts_, inv_bwd, nullptr, nullptr, timeout_, cfg_.sat_solver)) {
                    return inv_bwd;
                }
            }
            if (inv_bwd) {
                Term* cur = inv_bwd;
                for (uint32_t s_it = 0; s_it < 16 && !is_timed_out(timeout_); ++s_it) {
                    Term* form_a = simplify_chc_term(
                        th_, mk_conj(th_, std::vector<Term*>{cur, trans_eff_}));
                    Term* j1 = compute_clean_interpolant(
                        th_, form_a, rk_bad12, x1_, /*strong_a_shadow=*/false, timeout_, cfg_.sat_solver);
                    if (!j1) break;
                    Term* j0 = rename_state_vars(th_, j1, x1_, x0_);
                    Term* nxt = simplify_chc_term(
                        th_, mk_conj(th_, std::vector<Term*>{aux_inv_, th_.mk_or(cur, j0)}));
                    if (nxt == cur) break;
                    cur = nxt;
                    if (check_ts_1inductive(ts_, cur, timeout_, cfg_.sat_solver)) return cur;
                }
            }
        }

        return nullptr;
    }

    std::vector<TermVariable*> state_locals_2(Term* f) const {
        std::vector<TermVariable*> locs;
        if (!f) return locs;
        for (TermVariable* fv : f->free_vars()) {
            if (!x01_set_.count(fv)) locs.push_back(fv);
        }
        return locs;
    }

    bool try_finalize_sat(Term* ts_inv, TpaResult& res) const {
        if (!ts_inv || !is_pure_over_vars(ts_inv, ts_.x_set)) return false;
        if (bounded_tree_size(ts_inv, 24000) > 24000) return false;
        ChcSolution sol = ts_.build_solution(ts_inv);
        if (cfg_.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_solution(prob_, sol, err, timeout_, cfg_.sat_solver)) {
                return false;
            }
        }
        res.status = LBool::SAT;
        res.solution = std::move(sol);
        res.reason_unknown.clear();
        return true;
    }

    bool try_finalize_unsat(ChcCounterexample cex, TpaResult& res) const {
        if (cfg_.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_counterexample(prob_, cex, err, timeout_, cfg_.sat_solver, &cex)) {
                return false;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(cex);
        res.reason_unknown.clear();
        return true;
    }

    const ChcProblem& prob_;
    const LinearTS& ts_;
    Theory& th_;
    const TpaConfig& cfg_;
    const TimeoutHandler* timeout_ = nullptr;

    std::vector<TermVariable*> x0_, x1_, x2_;
    std::unordered_set<TermVariable*> x0_set_, x1_set_, x2_set_, x01_set_, x02_set_;
    std::vector<TermVariable*> x01_vec_, x02_vec_;

    Term* aux_inv_ = nullptr;
    Term* aux_inv_x1_ = nullptr;
    Term* init_eff_ = nullptr;
    Term* bad_eff_ = nullptr;
    Term* trans_eff_ = nullptr;
    Term* t_le1_ = nullptr;

    std::vector<std::pair<uint32_t, Term*>> global_transitive_lemmas_;
    std::unique_ptr<ChcWorkerSolver> base_solver_;
    Term* base_sel_id_ = nullptr;
    std::vector<Term*> base_trans_sels_;

    std::vector<std::unique_ptr<LevelState>> levels_;
    uint32_t refinements_ = 0;
};

} // namespace

// =========================================================================
// ChcKind::solve
// =========================================================================

KindResult ChcKind::solve(const ChcProblem& prob,
                          const KindConfig& cfg,
                          const TimeoutHandler* timeout) {
    KindResult res;
    Theory& th = *prob.th;

    if (is_timed_out(timeout)) {
        res.reason_unknown = "timeout";
        return res;
    }

    LinearTS ts;
    if (!LinearTS::build(prob, /*allow_bv=*/true, timeout, cfg.sat_solver, ts)) {
        res.reason_unknown = ts.reject_reason.empty() ? "unsupported-chc" : ts.reject_reason;
        return res;
    }

    auto finalize_sat = [&](ChcSolution sol) -> bool {
        if (cfg.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_solution(prob, sol, err, timeout, cfg.sat_solver)) {
                res.reason_unknown = "verification-failed: " + err;
                return false;
            }
        }
        res.status = LBool::SAT;
        res.solution = std::move(sol);
        res.reason_unknown.clear();
        return true;
    };

    auto finalize_unsat = [&](ChcCounterexample cex) -> bool {
        if (cfg.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_counterexample(prob, cex, err, timeout, cfg.sat_solver, &cex)) {
                res.reason_unknown = "cex-verification-failed: " + err;
                return false;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(cex);
        res.reason_unknown.clear();
        return true;
    };

    if (ts.trivial_sat) {
        (void)finalize_sat(std::move(ts.trivial_solution));
        return res;
    }
    if (ts.trivial_unsat) {
        (void)finalize_unsat(std::move(ts.trivial_cex));
        return res;
    }

    // 1. Discover Houdini-verified 1-inductive auxiliary invariants (Karr + Interval + Init)
    AuxInvResult aux;
    aux.conjunction = th.true_term();
    if (cfg.use_karr_invariants || cfg.use_interval_bounds) {
        aux = discover_aux_invariants(ts, cfg.use_karr_invariants, cfg.use_interval_bounds,
                                      timeout, cfg.sat_solver);
        res.aux_invariants_used = static_cast<uint32_t>(aux.invariants.size());
    }
    Term* aux_inv = aux.conjunction;

    // 2. Check k = 0 safety with Aux alone (`Aux(X) /\ Bad(X)` UNSAT)
    if (aux_inv != th.true_term()) {
        ChcWorkerSolver w0(th, ts.worker_mode(), 0, timeout, cfg.sat_solver);
        w0.assert_formula(aux_inv);
        w0.assert_formula(ts.instantiate_bad(ts.x, nullptr, "k0_bad"));
        if (w0.check_sat() == LBool::UNSAT) {
            if (finalize_sat(ts.build_solution(aux_inv))) return res;
        }
    }

    // 3. Incremental BMC solver + incremental k-inductive step solver
    Term* not_bad_qf = simplify_chc_term(th, th.mk_not(ts.instantiate_bad_qf(ts.x)));
    Term* prop_p = simplify_chc_term(th, mk_conj(th, std::vector<Term*>{aux_inv, not_bad_qf}));

    ChcWorkerSolver bmc_w(th, ts.worker_mode(), 0, timeout, cfg.sat_solver);
    ChcWorkerSolver ind_w(th, ts.worker_mode(), 0, timeout, cfg.sat_solver);

    std::vector<std::vector<TermVariable*>> bmc_states;
    std::vector<std::vector<TermVariable*>> ind_states;
    std::vector<Term*> init_sels;
    std::vector<std::vector<Term*>> bmc_trans_sels;

    bmc_states.push_back(ts.make_fresh_state("bmc_0"));
    bmc_w.assert_formula(ts.instantiate_init(bmc_states[0], &init_sels, "bmc_init"));
    if (aux_inv != th.true_term()) {
        bmc_w.assert_formula(rename_state_vars(th, aux_inv, ts.x, bmc_states[0]));
    }

    ind_states.push_back(ts.make_fresh_state("ind_0"));
    if (prop_p != th.true_term()) {
        ind_w.assert_formula(rename_state_vars(th, prop_p, ts.x, ind_states[0]));
    }

    for (uint32_t k = 0; k <= cfg.max_k; ++k) {
        if (is_timed_out(timeout)) {
            res.reason_unknown = "timeout";
            return res;
        }
        res.k_reached = k;

        // 3a. Base check at depth k: Init(X_0) /\ T(X_0,X_1) /\ ... /\ T(X_{k-1},X_k) /\ Bad(X_k)
        {
            std::vector<Term*> bad_sels;
            Term* bad_k = ts.instantiate_bad(bmc_states[k], &bad_sels,
                                             "bmc_bad_" + std::to_string(k));
            bmc_w.push(1);
            bmc_w.assert_formula(bad_k);
            LBool br = bmc_w.check_sat();
            if (br == LBool::SAT) {
                size_t ii = pick_firing_index(th, bmc_w, init_sels, ts.facts.size());
                size_t bi = pick_firing_index(th, bmc_w, bad_sels, ts.bads.size());
                std::vector<uint32_t> tr_cids;
                tr_cids.reserve(k);
                for (uint32_t step = 0; step < k; ++step) {
                    size_t ti = pick_firing_index(th, bmc_w, bmc_trans_sels[step], ts.trans.size());
                    tr_cids.push_back(ts.trans[ti].clause_id);
                }
                bmc_w.pop(1);
                ChcCounterexample cex = ts.build_cex(ts.facts[ii].clause_id, tr_cids, ts.bads[bi]);
                if (finalize_unsat(std::move(cex))) return res;
                return res;
            }
            bmc_w.pop(1);
            if (br != LBool::UNSAT) {
                res.reason_unknown = is_timed_out(timeout) ? "timeout" : "bmc-solver-unknown";
                return res;
            }
            // Add !Bad_qf(X_k) as learned fact in BMC solver
            if (not_bad_qf != th.true_term()) {
                bmc_w.assert_formula(rename_state_vars(th, not_bad_qf, ts.x, bmc_states[k]));
            }
        }

        // 3b. Inductive step check for k >= 1:
        //     /\_{i=0}^{k-1} (Aux(X_i) /\ !Bad_qf(X_i) /\ T(X_i, X_{i+1})) /\ Aux(X_k) /\ Bad(X_k)
        if (k >= 1) {
            Term* ind_bad_k = ts.instantiate_bad(ind_states[k], nullptr,
                                                 "ind_bad_" + std::to_string(k));
            ind_w.push(1);
            ind_w.assert_formula(ind_bad_k);
            LBool ir = ind_w.check_sat();
            ind_w.pop(1);

            if (ir == LBool::UNSAT) {
                // Step(k) is UNSAT AND Base(0..k-1) are all UNSAT!
                // Synthesize a genuine 1-inductive invariant over original relation parameters!
                Term* inv = nullptr;

                // Fast path for k == 1 when Bad_qf is exact and no simple-path constraint was needed:
                // Aux(x) /\ !Bad_qf(x) is directly 1-inductive!
                if (k == 1 && ts.bad_qf_exact && !cfg.use_simple_path) {
                    inv = prop_p;
                    if (finalize_sat(ts.build_solution(inv))) return res;
                    inv = nullptr;
                }

                // General k >= 1 strengthening (only when simple-path wasn't solely responsible,
                // or still attempt synthesis & ALWAYS verify via ChcVerifier!)
                if (!inv && cfg.use_inductive_strengthening) {
                    // Method 1: Exact piecewise-functional weakest-preimage W_{k-1} (works for LRA/LIA/BV/Bool!)
                    if (!cfg.use_simple_path) {
                        inv = synthesize_functional_kind_invariant(
                            ts, k, aux_inv, prop_p, timeout, cfg.sat_solver);
                    }
                    // Method 2: Sequential Craig-interpolated 1-inductive invariant (handles non-deterministic LRA/LIA/Bool!)
                    if (!inv && !ts.pure_bv && !cfg.use_simple_path) {
                        inv = synthesize_interpolated_kind_invariant(
                            ts, k, aux_inv, prop_p, timeout, cfg.sat_solver);
                    }
                    if (inv && bounded_tree_size(inv, 24000) <= 24000 &&
                        finalize_sat(ts.build_solution(inv))) {
                        return res;
                    }
                }

                // If Step(k) was UNSAT (system is safe) but 1-inductive invariant synthesis did not
                // succeed (e.g. non-deterministic BV with k > 1 or simple-path-only proof),
                // NEVER return an unverified SAT!
                res.reason_unknown = "kind-invariant-synthesis-failed";
                return res;
            }
            if (ir == LBool::UNKNOWN) {
                res.reason_unknown = is_timed_out(timeout) ? "timeout" : "ind-solver-unknown";
                return res;
            }
        }

        // 3c. Advance BMC and Induction solvers from k to k + 1
        if (k < cfg.max_k) {
            // Advance BMC
            auto bmc_next = ts.make_fresh_state("bmc_" + std::to_string(k + 1));
            std::vector<Term*> tsels;
            bmc_w.assert_formula(ts.instantiate_trans(
                bmc_states[k], bmc_next, &tsels, "bmc_tr_" + std::to_string(k)));
            if (aux_inv != th.true_term()) {
                bmc_w.assert_formula(rename_state_vars(th, aux_inv, ts.x, bmc_next));
            }
            bmc_trans_sels.push_back(std::move(tsels));
            bmc_states.push_back(std::move(bmc_next));

            // Advance Induction solver
            if (k >= 1 && not_bad_qf != th.true_term()) {
                ind_w.assert_formula(rename_state_vars(th, not_bad_qf, ts.x, ind_states[k]));
            }
            auto ind_next = ts.make_fresh_state("ind_" + std::to_string(k + 1));
            ind_w.assert_formula(ts.instantiate_trans(
                ind_states[k], ind_next, nullptr, "ind_tr_" + std::to_string(k)));
            if (aux_inv != th.true_term()) {
                ind_w.assert_formula(rename_state_vars(th, aux_inv, ts.x, ind_next));
            }
            if (cfg.use_simple_path) {
                for (uint32_t j = 0; j <= k; ++j) {
                    ind_w.assert_formula(th.mk_not(mk_state_eq(th, ind_states[j], ind_next)));
                }
            }
            ind_states.push_back(std::move(ind_next));
        }
    }

    res.reason_unknown = "max-k-reached";
    return res;
}

// =========================================================================
// ChcTpa::solve
// =========================================================================

TpaResult ChcTpa::solve(const ChcProblem& prob,
                        const TpaConfig& cfg,
                        const TimeoutHandler* timeout) {
    TpaResult res;
    if (is_timed_out(timeout)) {
        res.reason_unknown = "timeout";
        return res;
    }

    LinearTS ts;
    if (!LinearTS::build(prob, /*allow_bv=*/false, timeout, cfg.sat_solver, ts)) {
        res.reason_unknown = ts.reject_reason.empty() ? "unsupported-chc" : ts.reject_reason;
        return res;
    }

    if (ts.trivial_sat) {
        if (cfg.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_solution(prob, ts.trivial_solution, err, timeout, cfg.sat_solver)) {
                res.reason_unknown = "verification-failed: " + err;
                return res;
            }
        }
        res.status = LBool::SAT;
        res.solution = std::move(ts.trivial_solution);
        return res;
    }
    if (ts.trivial_unsat) {
        if (cfg.verify_solution) {
            std::string err;
            if (!ChcVerifier::verify_counterexample(prob, ts.trivial_cex, err, timeout,
                                                    cfg.sat_solver, &ts.trivial_cex)) {
                res.reason_unknown = "cex-verification-failed: " + err;
                return res;
            }
        }
        res.status = LBool::UNSAT;
        res.cex = std::move(ts.trivial_cex);
        return res;
    }

    TpaEngine engine(prob, ts, cfg, timeout);
    return engine.run();
}

} // namespace helix::chc
