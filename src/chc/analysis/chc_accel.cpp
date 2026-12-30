#include "chc/analysis/chc_accel.hpp"

#include "chc/chc_verifier.hpp"
#include "convert/smt_affine_term.hpp"
#include "logic/bigint.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"

#include <algorithm>
#include <functional>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace helix::chc {

namespace {

// Flatten conjunctions including negated disjunctions / implications.
void flatten_conj_extended(Theory& th, Term* t, std::vector<Term*>& out) {
    if (!t) return;
    std::vector<Term*> stk{t};
    while (!stk.empty()) {
        Term* cur = stk.back();
        stk.pop_back();
        if (!cur) continue;
        cur = strip_annotations(cur);
        if (cur == th.true_term()) continue;
        if (cur->is_application()) {
            auto* app = cur->as_app();
            std::string_view fn = app->function()->name();
            if (fn == smtlib::AND) {
                auto ps = app->parameters();
                for (size_t i = ps.size(); i-- > 0;) stk.push_back(ps[i]);
                continue;
            }
            if (fn == smtlib::NOT && app->num_params() == 1 && app->param(0)->is_application()) {
                auto* iapp = app->param(0)->as_app();
                std::string_view ifn = iapp->function()->name();
                if (ifn == smtlib::OR) {
                    auto ips = iapp->parameters();
                    for (size_t i = ips.size(); i-- > 0;) stk.push_back(th.mk_not(ips[i]));
                    continue;
                }
                if (ifn == smtlib::IMPLIES && iapp->num_params() == 2) {
                    stk.push_back(th.mk_not(iapp->param(1)));
                    stk.push_back(iapp->param(0));
                    continue;
                }
            }
        }
        out.push_back(cur);
    }
}

// Normalize a single negated comparison into a positive comparison.
Term* normalize_comparison(Theory& th, Term* t) {
    if (!t || !t->is_application()) return t;
    auto* app = t->as_app();
    if (app->function()->name() == smtlib::NOT && app->num_params() == 1 &&
        app->param(0)->is_application()) {
        auto* iapp = app->param(0)->as_app();
        std::string_view ifn = iapp->function()->name();
        auto ps = iapp->parameters();
        if (ps.size() == 2 && ps[0]->sort()->is_numeric_sort()) {
            Sort* s = ps[0]->sort()->real_sort();
            Sort* s2[2] = {s, s};
            if (ifn == smtlib::LEQ) return th.term(th.get_function(smtlib::GT, s2), ps[0], ps[1]);
            if (ifn == smtlib::LT) return th.term(th.get_function(smtlib::GEQ, s2), ps[0], ps[1]);
            if (ifn == smtlib::GEQ) return th.term(th.get_function(smtlib::LT, s2), ps[0], ps[1]);
            if (ifn == smtlib::GT) return th.term(th.get_function(smtlib::LEQ, s2), ps[0], ps[1]);
            if (ifn == smtlib::EQUALS) return th.term(th.get_function(smtlib::DISTINCT, s2), ps[0], ps[1]);
            if (ifn == smtlib::DISTINCT) return th.mk_eq(ps[0], ps[1]);
        }
    }
    return t;
}

bool contains_any_var(const Term* t, const std::unordered_set<TermVariable*>& vars) {
    if (!t || vars.empty()) return false;
    for (TermVariable* fv : t->free_vars()) {
        if (vars.count(fv)) return true;
    }
    return false;
}

// Fixpoint Boolean unit propagation + local equality/linear substitution.
// Preserves all constraints over `keep_vars` (never drops a constraint over `keep_vars`,
// and only eliminates a local variable `v` when `v = expr` has an exact witness for all inputs).
// Returns false if a contradiction (`false`) is detected.
bool simplify_transition_conjuncts(Theory& th,
                                   std::vector<Term*>& conjs,
                                   const std::unordered_set<TermVariable*>& keep_vars) {
    auto apply_subst = [&](const std::unordered_map<TermVariable*, Term*>& step,
                           size_t skip_idx,
                           bool drop_skip) {
        std::vector<Term*> next;
        next.reserve(conjs.size());
        for (size_t i = 0; i < conjs.size(); ++i) {
            if (i == skip_idx) {
                if (!drop_skip) next.push_back(conjs[i]);
                continue;
            }
            Term* c = conjs[i];
            if (!c || c == th.true_term()) continue;
            Term* sc = simplify_chc_term(th, substitute_term(th, c, step));
            flatten_conj_extended(th, sc, next);
        }
        conjs = std::move(next);
    };

    // Initial normalize + flatten
    {
        std::vector<Term*> flat;
        for (Term* c : conjs) {
            flatten_conj_extended(th, simplify_chc_term(th, c), flat);
        }
        conjs = std::move(flat);
    }

    std::unordered_set<TermVariable*> propagated_keep_bools;

    for (int round = 0; round < 96; ++round) {
        // Deduplicate & check for false
        std::vector<Term*> dedup;
        std::unordered_set<Term*, TermPtrHash, TermPtrEq> seen;
        for (Term* c : conjs) {
            c = simplify_chc_term(th, c);
            if (!c || c == th.true_term()) continue;
            if (c == th.false_term()) return false;
            if (seen.insert(c).second) dedup.push_back(c);
        }
        conjs = std::move(dedup);

        bool progress = false;

        // Pass 1: Boolean unit propagation (local vars eliminated, kept vars propagated into others)
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            TermVariable* bv = nullptr;
            Term* bval = nullptr;
            if (c->is_variable() && c->sort()->is_bool_sort()) {
                bv = c->as_var();
                bval = th.true_term();
            } else if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
                       c->as_app()->num_params() == 1 && c->as_app()->param(0)->is_variable() &&
                       c->as_app()->param(0)->sort()->is_bool_sort()) {
                bv = c->as_app()->param(0)->as_var();
                bval = th.false_term();
            }
            if (!bv) continue;
            if (!keep_vars.count(bv)) {
                std::unordered_map<TermVariable*, Term*> step{{bv, bval}};
                apply_subst(step, i, true);
                progress = true;
                break;
            }
            if (propagated_keep_bools.insert(bv).second) {
                bool used_elsewhere = false;
                for (size_t j = 0; j < conjs.size(); ++j) {
                    if (j != i && term_contains_var(conjs[j], bv)) {
                        used_elsewhere = true;
                        break;
                    }
                }
                if (used_elsewhere) {
                    std::unordered_map<TermVariable*, Term*> step{{bv, bval}};
                    apply_subst(step, i, false);
                    progress = true;
                    break;
                }
            }
        }
        if (progress) continue;

        // Pass 2: Direct equality substitution for local variables `(= v expr)` (any sort)
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            if (!c->is_application() || c->as_app()->function()->name() != smtlib::EQUALS ||
                c->as_app()->num_params() != 2) {
                continue;
            }
            Term* a = c->as_app()->param(0);
            Term* b = c->as_app()->param(1);
            if (a == b) {
                conjs[i] = th.true_term();
                progress = true;
                break;
            }
            TermVariable* ev = nullptr;
            Term* repl = nullptr;
            if (a->is_variable() && !keep_vars.count(a->as_var()) &&
                !term_contains_var(b, a->as_var()) && dag_size(b) <= 64) {
                ev = a->as_var();
                repl = b;
            } else if (b->is_variable() && !keep_vars.count(b->as_var()) &&
                       !term_contains_var(a, b->as_var()) && dag_size(a) <= 64) {
                ev = b->as_var();
                repl = a;
            }
            if (ev && repl) {
                std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                apply_subst(step, i, true);
                progress = true;
                break;
            }
        }
        if (progress) continue;

        // Pass 3: Linear equality solving for local numeric variables with unit coefficient (+1/-1 for Int)
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            if (!c->is_application() || c->as_app()->function()->name() != smtlib::EQUALS ||
                c->as_app()->num_params() != 2) {
                continue;
            }
            Term* a = c->as_app()->param(0);
            Term* b = c->as_app()->param(1);
            if (!a->sort()->is_numeric_sort()) continue;
            Sort* ns = a->sort()->real_sort();
            SMTAffineTerm diff = SMTAffineTerm::from_term(a);
            diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
            if (diff.is_constant()) {
                if (!diff.constant().is_zero()) return false;
                conjs[i] = th.true_term();
                progress = true;
                break;
            }
            TermVariable* ev = nullptr;
            Rational ev_coeff;
            for (const auto& entry : diff.summands()) {
                if (!entry.key->is_variable()) continue;
                TermVariable* cand = entry.key->as_var();
                if (keep_vars.count(cand)) continue;
                if (ns->is_int_sort()) {
                    if (entry.value == Rational::one() || entry.value == Rational::mone()) {
                        ev = cand;
                        ev_coeff = entry.value;
                        break;
                    }
                } else {
                    if (!entry.value.is_zero()) {
                        ev = cand;
                        ev_coeff = entry.value;
                        break;
                    }
                }
            }
            if (ev) {
                SMTAffineTerm rhs = diff;
                rhs.add(ev_coeff.negate(), ev);
                rhs.mul(ev_coeff.negate().inverse());
                if (!ns->is_int_sort() || rhs.is_integral()) {
                    Term* repl = simplify_chc_term(th, rhs.to_term(th, ns));
                    if (!term_contains_var(repl, ev) && dag_size(repl) <= 64) {
                        std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                        apply_subst(step, i, true);
                        progress = true;
                        break;
                    }
                }
            }
        }
        if (progress) continue;

        // Pass 4: Boolean negation equivalence `(= (not v) expr)` for local Bool var `v`
        for (size_t i = 0; i < conjs.size(); ++i) {
            Term* c = conjs[i];
            if (!c->is_application() || c->as_app()->function()->name() != smtlib::EQUALS ||
                c->as_app()->num_params() != 2) {
                continue;
            }
            Term* a = c->as_app()->param(0);
            Term* b = c->as_app()->param(1);
            auto unwrap_neg_local = [&](Term* side, Term* other) -> std::pair<TermVariable*, Term*> {
                if (side->is_application() && side->as_app()->function()->name() == smtlib::NOT &&
                    side->as_app()->num_params() == 1 && side->as_app()->param(0)->is_variable()) {
                    TermVariable* v = side->as_app()->param(0)->as_var();
                    if (!keep_vars.count(v) && !term_contains_var(other, v) && dag_size(other) <= 48) {
                        return {v, simplify_chc_term(th, th.mk_not(other))};
                    }
                }
                return {nullptr, nullptr};
            };
            auto [ev, repl] = unwrap_neg_local(a, b);
            if (!ev) std::tie(ev, repl) = unwrap_neg_local(b, a);
            if (ev && repl) {
                std::unordered_map<TermVariable*, Term*> step{{ev, repl}};
                apply_subst(step, i, true);
                progress = true;
                break;
            }
        }
        if (!progress) break;
    }

    // Final check for false
    for (Term* c : conjs) {
        if (c == th.false_term()) return false;
    }
    return true;
}

enum class VarUpdateKind : uint8_t {
    Unknown = 0,
    Unchanged = 1,
    ConstStep = 2,
    ResetConst = 3,
    Havoc = 4,
};

struct VarUpdate {
    VarUpdateKind kind = VarUpdateKind::Unknown;
    Rational step = Rational::zero(); // for ConstStep (integral)
    Term* reset_expr = nullptr;       // for ResetConst (depends only on Unchanged vars)
};

// Try to accelerate a single conjunction branch of a normalized self-loop
// `P(pre[0..n-1]) /\ branch_conjs(pre, post, locals) => P(post[0..n-1])`.
std::optional<std::pair<HornClause, TermVariable*>> accelerate_conj_branch(
    const ChcProblem& prob,
    uint32_t rel_id,
    const std::vector<TermVariable*>& pre,
    const std::vector<TermVariable*>& post,
    std::vector<Term*> conjs) {
    Theory& th = *prob.th;
    const size_t n = pre.size();

    std::unordered_set<TermVariable*> keep_vars;
    std::unordered_set<TermVariable*> pre_set(pre.begin(), pre.end());
    std::unordered_set<TermVariable*> post_set(post.begin(), post.end());
    std::unordered_map<TermVariable*, size_t> pre_idx;
    std::unordered_map<TermVariable*, size_t> post_idx;
    for (size_t i = 0; i < n; ++i) {
        keep_vars.insert(pre[i]);
        keep_vars.insert(post[i]);
        pre_idx[pre[i]] = i;
        post_idx[post[i]] = i;
    }

    if (!simplify_transition_conjuncts(th, conjs, keep_vars)) {
        return std::nullopt;
    }

    // Normalize negated numeric comparisons in place
    for (Term*& c : conjs) {
        c = simplify_chc_term(th, normalize_comparison(th, c));
        if (c == th.false_term()) return std::nullopt;
    }

    // Step 1: Extract explicit definitions `post[i] = rhs_i` (iteratively resolving post-to-post chains)
    std::vector<Term*> post_def(n, nullptr);
    std::vector<bool> used_as_def(conjs.size(), false);

    bool def_progress = true;
    while (def_progress) {
        def_progress = false;
        for (size_t ci = 0; ci < conjs.size(); ++ci) {
            if (used_as_def[ci]) continue;
            Term* c = conjs[ci];
            if (!c) continue;

            // Bool unit on post[i]: `post[i]` or `(not post[i])`
            if (c->is_variable() && post_idx.count(c->as_var())) {
                size_t idx = post_idx[c->as_var()];
                if (!post_def[idx]) {
                    post_def[idx] = th.true_term();
                    used_as_def[ci] = true;
                    def_progress = true;
                    continue;
                }
            }
            if (c->is_application() && c->as_app()->function()->name() == smtlib::NOT &&
                c->as_app()->num_params() == 1 && c->as_app()->param(0)->is_variable() &&
                post_idx.count(c->as_app()->param(0)->as_var())) {
                size_t idx = post_idx[c->as_app()->param(0)->as_var()];
                if (!post_def[idx]) {
                    post_def[idx] = th.false_term();
                    used_as_def[ci] = true;
                    def_progress = true;
                    continue;
                }
            }

            if (!c->is_application() || c->as_app()->function()->name() != smtlib::EQUALS ||
                c->as_app()->num_params() != 2) {
                continue;
            }
            Term* a = c->as_app()->param(0);
            Term* b = c->as_app()->param(1);

            auto try_bind = [&](Term* lhs, Term* rhs) -> bool {
                if (!lhs->is_variable()) return false;
                auto it = post_idx.find(lhs->as_var());
                if (it == post_idx.end() || post_def[it->second] != nullptr) return false;
                if (contains_any_var(rhs, post_set)) return false;
                post_def[it->second] = simplify_chc_term(th, rhs);
                return true;
            };

            if (try_bind(a, b) || try_bind(b, a)) {
                used_as_def[ci] = true;
                def_progress = true;
                continue;
            }

            // Linear solve for a unique undefined post[i] with coeff +/-1 (Int) or nonzero (Real)
            if (a->sort()->is_numeric_sort()) {
                Sort* ns = a->sort()->real_sort();
                SMTAffineTerm diff = SMTAffineTerm::from_term(a);
                diff.add(Rational::mone(), SMTAffineTerm::from_term(b));
                TermVariable* pv = nullptr;
                Rational pv_coeff;
                int post_count = 0;
                for (const auto& entry : diff.summands()) {
                    if (entry.key->is_variable() && post_idx.count(entry.key->as_var())) {
                        ++post_count;
                        pv = entry.key->as_var();
                        pv_coeff = entry.value;
                    }
                }
                if (post_count == 1 && pv && !post_def[post_idx[pv]]) {
                    bool coeff_ok = ns->is_int_sort()
                                        ? (pv_coeff == Rational::one() || pv_coeff == Rational::mone())
                                        : !pv_coeff.is_zero();
                    if (coeff_ok) {
                        SMTAffineTerm rhs = diff;
                        rhs.add(pv_coeff.negate(), pv);
                        rhs.mul(pv_coeff.negate().inverse());
                        if (!ns->is_int_sort() || rhs.is_integral()) {
                            Term* rterm = simplify_chc_term(th, rhs.to_term(th, ns));
                            if (!contains_any_var(rterm, post_set)) {
                                post_def[post_idx[pv]] = rterm;
                                used_as_def[ci] = true;
                                def_progress = true;
                            }
                        }
                    }
                }
            }
        }

        // Substitute newly discovered post_def into remaining conjuncts
        if (def_progress) {
            std::unordered_map<TermVariable*, Term*> psubst;
            for (size_t i = 0; i < n; ++i) {
                if (post_def[i]) psubst[post[i]] = post_def[i];
            }
            for (size_t ci = 0; ci < conjs.size(); ++ci) {
                if (used_as_def[ci] || !conjs[ci]) continue;
                conjs[ci] = simplify_chc_term(th, substitute_term(th, conjs[ci], psubst));
                if (conjs[ci] == th.false_term()) return std::nullopt;
            }
        }
    }

    // Collect remaining guard conjuncts; reject if ANY post variable remains unconstrained by equality
    std::vector<Term*> guards;
    std::unordered_set<TermVariable*> guard_vars;
    for (size_t ci = 0; ci < conjs.size(); ++ci) {
        if (used_as_def[ci]) continue;
        Term* g = conjs[ci];
        if (!g || g == th.true_term()) continue;
        if (g == th.false_term()) return std::nullopt;
        if (contains_any_var(g, post_set)) {
            // Unresolved constraint mentioning a post variable (e.g. inequality on post[i])
            return std::nullopt;
        }
        flatten_conj_extended(th, normalize_comparison(th, g), guards);
    }
    for (Term* g : guards) {
        if (g == th.false_term()) return std::nullopt;
        for (TermVariable* fv : g->free_vars()) guard_vars.insert(fv);
    }

    // Detect pre[i] == constant (or Bool unit) in guards so `pre[i] = c /\ post[i] = c` => Unchanged!
    std::unordered_map<size_t, Term*> pre_const_guard;
    for (Term* g : guards) {
        if (g->is_variable() && pre_idx.count(g->as_var())) {
            pre_const_guard[pre_idx[g->as_var()]] = th.true_term();
        } else if (g->is_application() && g->as_app()->function()->name() == smtlib::NOT &&
                   g->as_app()->num_params() == 1 && g->as_app()->param(0)->is_variable() &&
                   pre_idx.count(g->as_app()->param(0)->as_var())) {
            pre_const_guard[pre_idx[g->as_app()->param(0)->as_var()]] = th.false_term();
        } else if (g->is_application() && g->as_app()->function()->name() == smtlib::EQUALS &&
                   g->as_app()->num_params() == 2) {
            Term* a = g->as_app()->param(0);
            Term* b = g->as_app()->param(1);
            if (a->is_variable() && pre_idx.count(a->as_var()) && b->free_vars().empty()) {
                pre_const_guard[pre_idx[a->as_var()]] = b;
            } else if (b->is_variable() && pre_idx.count(b->as_var()) && a->free_vars().empty()) {
                pre_const_guard[pre_idx[b->as_var()]] = a;
            }
        }
    }

    // Step 2: Classify every state variable i in 0..n-1
    std::vector<VarUpdate> updates(n);
    std::unordered_set<TermVariable*> unchanged_pre;
    std::unordered_set<TermVariable*> stepped_pre;
    std::unordered_set<TermVariable*> reset_pre;
    std::unordered_set<TermVariable*> havoc_pre;
    uint32_t num_const_step = 0;

    // First pass: Unchanged, ConstStep, Havoc
    for (size_t i = 0; i < n; ++i) {
        if (!post_def[i]) {
            updates[i].kind = VarUpdateKind::Havoc;
            havoc_pre.insert(pre[i]);
            continue;
        }
        Term* rhs = post_def[i];
        // Any remaining local variable in an update cannot be soundly accelerated
        for (TermVariable* fv : rhs->free_vars()) {
            if (!pre_set.count(fv)) return std::nullopt;
        }

        if (rhs == pre[i]) {
            updates[i].kind = VarUpdateKind::Unchanged;
            unchanged_pre.insert(pre[i]);
            continue;
        }
        if (auto cit = pre_const_guard.find(i); cit != pre_const_guard.end() && cit->second == rhs) {
            updates[i].kind = VarUpdateKind::Unchanged;
            unchanged_pre.insert(pre[i]);
            continue;
        }
        if (pre[i]->sort()->real_sort()->is_int_sort()) {
            SMTAffineTerm diff = SMTAffineTerm::from_term(rhs);
            diff.add(Rational::mone(), pre[i]);
            if (diff.is_zero()) {
                updates[i].kind = VarUpdateKind::Unchanged;
                unchanged_pre.insert(pre[i]);
                continue;
            }
            if (diff.is_constant() && diff.constant().is_integral()) {
                updates[i].kind = VarUpdateKind::ConstStep;
                updates[i].step = diff.constant();
                stepped_pre.insert(pre[i]);
                ++num_const_step;
                continue;
            }
        }
    }

    // Second pass: ResetConst (depends ONLY on unchanged_pre and constants)
    for (size_t i = 0; i < n; ++i) {
        if (updates[i].kind != VarUpdateKind::Unknown) continue;
        Term* rhs = post_def[i];
        bool only_unchanged = true;
        for (TermVariable* fv : rhs->free_vars()) {
            if (!unchanged_pre.count(fv)) {
                only_unchanged = false;
                break;
            }
        }
        if (!only_unchanged) return std::nullopt;
        updates[i].kind = VarUpdateKind::ResetConst;
        updates[i].reset_expr = rhs;
        reset_pre.insert(pre[i]);
    }

    // Must have at least one non-zero constant-step Int variable to make acceleration worthwhile
    if (num_const_step == 0) return std::nullopt;

    // Soundness check for Havoc: pre[i] must NOT be referenced in any guard or other update
    for (TermVariable* hv : havoc_pre) {
        if (guard_vars.count(hv)) return std::nullopt;
        for (size_t j = 0; j < n; ++j) {
            if (post_def[j] && term_contains_var(post_def[j], hv)) return std::nullopt;
        }
    }

    // Step 3: Verify convexity of all guards along the trajectory x^(t)
    std::unordered_set<TermVariable*> changing_pre = stepped_pre;
    for (TermVariable* rv : reset_pre) changing_pre.insert(rv);

    bool reset_in_guards = false;
    for (TermVariable* rv : reset_pre) {
        if (guard_vars.count(rv)) {
            reset_in_guards = true;
            break;
        }
    }

    // Precompute linear drift per variable
    std::unordered_map<Term*, Rational, TermPtrHash, TermPtrEq> var_step_map;
    for (size_t i = 0; i < n; ++i) {
        if (updates[i].kind == VarUpdateKind::ConstStep) {
            var_step_map[pre[i]] = updates[i].step;
        }
    }

    struct AnalyzedGuard {
        Term* orig = nullptr;
        bool invariant = false;       // does not change with t
        bool is_eq = false;
        Rational drift = Rational::zero(); // drift of (lhs - rhs) for LEQ/LT (flipped for GEQ/GT)
    };
    std::vector<AnalyzedGuard> analyzed;
    analyzed.reserve(guards.size());

    for (Term* g : guards) {
        if (!g || g == th.true_term()) continue;
        if (!contains_any_var(g, changing_pre)) {
            analyzed.push_back(AnalyzedGuard{g, true, false, Rational::zero()});
            continue;
        }
        if (!g->is_application()) return std::nullopt;
        auto* app = g->as_app();
        std::string_view fn = app->function()->name();
        auto ps = app->parameters();
        if (ps.size() != 2 || !ps[0]->sort()->is_numeric_sort()) return std::nullopt;
        bool is_le = (fn == smtlib::LEQ || fn == smtlib::LT);
        bool is_ge = (fn == smtlib::GEQ || fn == smtlib::GT);
        bool is_eq = (fn == smtlib::EQUALS);
        bool is_neq = (fn == smtlib::DISTINCT);
        if (!is_le && !is_ge && !is_eq && !is_neq) return std::nullopt;

        // Parse affine difference: for <=/<, we inspect (lhs - rhs <= 0);
        // for >=/>, we inspect (rhs - lhs <= 0).
        SMTAffineTerm diff = is_ge ? SMTAffineTerm::from_term(ps[1])
                                   : SMTAffineTerm::from_term(ps[0]);
        diff.add(Rational::mone(), is_ge ? SMTAffineTerm::from_term(ps[0])
                                         : SMTAffineTerm::from_term(ps[1]));

        // Check every summand: any term containing a changing var MUST be that exact TermVariable
        Rational drift = Rational::zero();
        bool mentions_reset = false;
        for (const auto& entry : diff.summands()) {
            if (entry.key->is_variable() && changing_pre.count(entry.key->as_var())) {
                TermVariable* v = entry.key->as_var();
                if (reset_pre.count(v)) mentions_reset = true;
                if (auto sit = var_step_map.find(v); sit != var_step_map.end()) {
                    drift = drift.add(entry.value.mul(sit->second));
                }
            } else if (contains_any_var(entry.key, changing_pre)) {
                // Nonlinear / opaque subterm containing a changing variable -> not convex!
                return std::nullopt;
            }
        }

        if (is_neq) {
            // Disequality is convex along t ONLY when invariant (zero drift and no reset var)
            if (!drift.is_zero() || mentions_reset) return std::nullopt;
            analyzed.push_back(AnalyzedGuard{g, true, false, Rational::zero()});
            continue;
        }
        if (is_eq) {
            if (!drift.is_zero()) {
                // Linear equality with nonzero drift can hold at most once -> cannot run k >= 2
                return std::nullopt;
            }
            analyzed.push_back(AnalyzedGuard{g, !mentions_reset, true, Rational::zero()});
            continue;
        }
        if (drift.is_zero() && !mentions_reset) {
            analyzed.push_back(AnalyzedGuard{g, true, false, Rational::zero()});
        } else {
            analyzed.push_back(AnalyzedGuard{g, false, false, drift});
        }
    }

    // Step 4: Construct the sound closed-form accelerated shortcut clause!
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    FunctionSymbol* geq_f = th.get_function(smtlib::GEQ, i2);
    FunctionSymbol* plus_f = th.get_function(smtlib::PLUS, i2);
    FunctionSymbol* minus_f = th.get_function(smtlib::MINUS, i2);
    FunctionSymbol* mul_f = th.get_function(smtlib::MUL, i2);

    TermVariable* k_var = th.create_fresh_term_variable("acc_k", is);
    Term* k_min = th.numeral(reset_in_guards ? 2 : 1, is);

    auto mk_linear_shift = [&](TermVariable* x, const Rational& c, Term* steps_term) -> Term* {
        Term* prod = c.is_one()
                         ? steps_term
                         : th.term(mul_f, th.constant(c, is), steps_term);
        return simplify_chc_term(th, th.term(plus_f, x, prod));
    };

    Term* km1 = simplify_chc_term(th, th.term(minus_f, k_var, th.numeral(1, is)));
    std::unordered_map<TermVariable*, Term*> subst_1;
    std::unordered_map<TermVariable*, Term*> subst_km1;
    for (size_t i = 0; i < n; ++i) {
        if (updates[i].kind == VarUpdateKind::ConstStep) {
            subst_1[pre[i]] = simplify_chc_term(
                th, th.term(plus_f, pre[i], th.constant(updates[i].step, is)));
            subst_km1[pre[i]] = mk_linear_shift(pre[i], updates[i].step, km1);
        } else if (updates[i].kind == VarUpdateKind::ResetConst) {
            subst_1[pre[i]] = updates[i].reset_expr;
            subst_km1[pre[i]] = updates[i].reset_expr;
        }
    }

    std::vector<Term*> acc_conjs;
    acc_conjs.push_back(th.term(geq_f, k_var, k_min));

    for (const AnalyzedGuard& ag : analyzed) {
        if (ag.invariant) {
            acc_conjs.push_back(ag.orig);
        } else if (!reset_in_guards) {
            // No reset vars in guards: trajectory x^(t) is strictly affine on t in [0, k-1].
            // For L(x) <= 0 (or < 0):
            //   drift > 0 => max at t = k-1 => guard(x^(k-1)) implies guard(x^(t)) for all 0 <= t < k.
            //   drift < 0 => max at t = 0   => guard(x^(0)) implies guard(x^(t)) for all 0 <= t < k.
            if (ag.drift > Rational::zero()) {
                acc_conjs.push_back(simplify_chc_term(th, substitute_term(th, ag.orig, subst_km1)));
            } else if (ag.drift < Rational::zero()) {
                acc_conjs.push_back(ag.orig);
            } else {
                acc_conjs.push_back(ag.orig);
                acc_conjs.push_back(simplify_chc_term(th, substitute_term(th, ag.orig, subst_km1)));
            }
        } else {
            // Reset vars appear in guards (k >= 2):
            // Step 0 uses x^(0), steps 1..k-1 are strictly affine between x^(1) and x^(k-1).
            acc_conjs.push_back(ag.orig);
            acc_conjs.push_back(simplify_chc_term(th, substitute_term(th, ag.orig, subst_1)));
            acc_conjs.push_back(simplify_chc_term(th, substitute_term(th, ag.orig, subst_km1)));
        }
    }

    Term* acc_constraint = simplify_chc_term(th, mk_conj(th, acc_conjs));
    if (acc_constraint == th.false_term()) return std::nullopt;

    // Build accelerated clause head & body
    HornClause acc;
    RelApp body_app;
    body_app.rel_id = rel_id;
    body_app.args.reserve(n);
    for (TermVariable* pv : pre) body_app.args.push_back(pv);
    acc.body.push_back(std::move(body_app));

    RelApp head_app;
    head_app.rel_id = rel_id;
    head_app.args.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        switch (updates[i].kind) {
            case VarUpdateKind::Unchanged:
                head_app.args.push_back(pre[i]);
                break;
            case VarUpdateKind::ConstStep:
                head_app.args.push_back(mk_linear_shift(pre[i], updates[i].step, k_var));
                break;
            case VarUpdateKind::ResetConst:
                head_app.args.push_back(updates[i].reset_expr);
                break;
            case VarUpdateKind::Havoc:
                head_app.args.push_back(
                    th.create_fresh_term_variable("acc_h", pre[i]->sort()));
                break;
            case VarUpdateKind::Unknown:
                return std::nullopt;
        }
    }
    acc.head = std::move(head_app);
    acc.constraint = acc_constraint;
    prob.refresh_clause_vars(acc);

    return std::make_pair(std::move(acc), k_var);
}

// Compose a sequence of linear clauses `c_0 -> c_1 -> ... -> c_{m-1}` into one linear clause.
std::optional<HornClause> compose_linear_cycle(const ChcProblem& prob,
                                               const std::vector<uint32_t>& cycle_cids) {
    if (cycle_cids.empty()) return std::nullopt;
    Theory& th = *prob.th;
    const HornClause& first = prob.clauses[cycle_cids.front()];
    const HornClause& last = prob.clauses[cycle_cids.back()];
    if (first.body.size() != 1 || !last.head.has_value()) return std::nullopt;
    if (first.body[0].rel_id != last.head->rel_id) return std::nullopt;

    std::vector<Term*> all_conjs;
    RelApp composed_body;
    std::vector<Term*> prev_head_args;

    for (size_t step = 0; step < cycle_cids.size(); ++step) {
        const HornClause& c = prob.clauses[cycle_cids[step]];
        if (c.body.size() != 1 || !c.head.has_value()) return std::nullopt;
        if (term_contains_quantifier(c.constraint)) return std::nullopt;

        std::unordered_map<TermVariable*, Term*> ren;
        for (TermVariable* v : c.vars) {
            ren[v] = th.create_fresh_term_variable("cyc", v->sort());
        }
        if (c.constraint && c.constraint != th.true_term()) {
            all_conjs.push_back(substitute_term(th, c.constraint, ren));
        }

        std::vector<Term*> bargs;
        bargs.reserve(c.body[0].args.size());
        for (Term* a : c.body[0].args) bargs.push_back(substitute_term(th, a, ren));

        if (step == 0) {
            composed_body.rel_id = c.body[0].rel_id;
            composed_body.args = std::move(bargs);
        } else {
            if (prev_head_args.size() != bargs.size()) return std::nullopt;
            for (size_t j = 0; j < bargs.size(); ++j) {
                all_conjs.push_back(th.mk_eq(prev_head_args[j], bargs[j]));
            }
        }

        prev_head_args.clear();
        prev_head_args.reserve(c.head->args.size());
        for (Term* a : c.head->args) prev_head_args.push_back(substitute_term(th, a, ren));
    }

    HornClause comp;
    comp.body.push_back(std::move(composed_body));
    comp.head = RelApp{last.head->rel_id, std::move(prev_head_args)};
    comp.constraint = simplify_chc_term(th, mk_conj(th, all_conjs));
    if (comp.constraint == th.false_term()) return std::nullopt;
    prob.refresh_clause_vars(comp);
    return comp;
}

} // namespace

std::vector<std::pair<HornClause, TermVariable*>> ChcAccelerator::accelerate_self_loop(
    const ChcProblem& prob,
    const HornClause& clause,
    const AccelConfig& cfg) {
    std::vector<std::pair<HornClause, TermVariable*>> out;
    if (!clause.head.has_value() || clause.body.size() != 1) return out;
    if (clause.head->rel_id != clause.body[0].rel_id) return out;
    if (term_contains_quantifier(clause.constraint)) return out;

    Theory& th = *prob.th;
    const uint32_t rel_id = clause.head->rel_id;
    const auto& sorts = prob.rels[rel_id].arg_sorts;
    const size_t n = sorts.size();
    if (n == 0 || clause.body[0].args.size() != n || clause.head->args.size() != n) return out;

    // Require at least one Int parameter and no BV sorts in this clause (BV wraps modulo 2^w)
    bool has_int_param = false;
    for (Sort* s : sorts) {
        if (sort_has_bv_rec(s)) return out;
        if (s->real_sort()->is_int_sort()) has_int_param = true;
    }
    if (!has_int_param) return out;
    for (TermVariable* v : clause.vars) {
        if (sort_has_bv_rec(v->sort())) return out;
    }

    // Normalize into fresh pre[0..n-1] and post[0..n-1] variables
    std::vector<TermVariable*> pre(n), post(n);
    std::unordered_set<TermVariable*> keep_vars;
    for (size_t i = 0; i < n; ++i) {
        pre[i] = th.create_fresh_term_variable("ax_" + std::to_string(i), sorts[i]);
        post[i] = th.create_fresh_term_variable("axp_" + std::to_string(i), sorts[i]);
        keep_vars.insert(pre[i]);
        keep_vars.insert(post[i]);
    }
    std::unordered_map<TermVariable*, Term*> ren;
    for (TermVariable* v : clause.vars) {
        ren[v] = th.create_fresh_term_variable("al", v->sort());
    }

    std::vector<Term*> conjs;
    for (size_t i = 0; i < n; ++i) {
        conjs.push_back(th.mk_eq(pre[i], substitute_term(th, clause.body[0].args[i], ren)));
        conjs.push_back(th.mk_eq(post[i], substitute_term(th, clause.head->args[i], ren)));
    }
    if (clause.constraint && clause.constraint != th.true_term()) {
        flatten_conj_extended(th, substitute_term(th, clause.constraint, ren), conjs);
    }

    if (!simplify_transition_conjuncts(th, conjs, keep_vars)) {
        return out;
    }

    // Check if there is a single small top-level disjunction we can branch-split
    int or_idx = -1;
    int or_count = 0;
    for (size_t i = 0; i < conjs.size(); ++i) {
        if (conjs[i]->is_application() && conjs[i]->as_app()->function()->name() == smtlib::OR) {
            ++or_count;
            or_idx = static_cast<int>(i);
        }
    }

    if (or_count == 1 && cfg.max_dnf_branches > 1) {
        std::vector<Term*> disj;
        flatten_disjunction(conjs[static_cast<size_t>(or_idx)], disj);
        if (disj.size() >= 2 && disj.size() <= cfg.max_dnf_branches) {
            for (Term* d : disj) {
                std::vector<Term*> branch = conjs;
                branch[static_cast<size_t>(or_idx)] = d;
                if (auto res = accelerate_conj_branch(prob, rel_id, pre, post, std::move(branch))) {
                    out.push_back(std::move(*res));
                }
            }
            return out;
        }
    }

    if (auto res = accelerate_conj_branch(prob, rel_id, pre, post, std::move(conjs))) {
        out.push_back(std::move(*res));
    }
    return out;
}

AccelResult ChcAccelerator::accelerate(const ChcProblem& prob,
                                       const AccelConfig& cfg,
                                       const TimeoutHandler* timeout) {
    AccelResult res;
    res.problem = std::make_unique<ChcProblem>(prob);
    res.num_orig_clauses = static_cast<uint32_t>(prob.clauses.size());

    if (prob.has_bv() || prob.has_quantifiers_in_constraints()) {
        return res;
    }

    const uint32_t num_rels = static_cast<uint32_t>(prob.rels.size());
    const uint32_t num_clauses = static_cast<uint32_t>(prob.clauses.size());

    // 1. Accelerate direct linear self-loops
    if (cfg.accelerate_self_loops) {
        for (uint32_t ci = 0; ci < num_clauses && res.num_accelerated < cfg.max_accel_clauses; ++ci) {
            if (timeout && timeout->is_termination_requested()) break;
            const HornClause& c = prob.clauses[ci];
            if (!c.head.has_value() || c.body.size() != 1 || c.head->rel_id != c.body[0].rel_id) {
                continue;
            }
            auto shortcuts = accelerate_self_loop(prob, c, cfg);
            for (auto& [sc, kvar] : shortcuts) {
                if (res.num_accelerated >= cfg.max_accel_clauses) break;
                sc.name = "accel_" + std::to_string(ci);
                uint32_t new_id = res.problem->add_clause(std::move(sc));
                size_t oidx = res.origins.size();
                res.origins.push_back(AccelClauseOrigin{new_id, {ci}, kvar});
                res.clause_to_origin[new_id] = oidx;
                ++res.num_accelerated;
            }
        }
    }

    // 2. Accelerate short simple linear cycles (length 2 .. cfg.max_cycle_len)
    if (cfg.accelerate_short_cycles && cfg.max_cycle_len >= 2 &&
        res.num_accelerated < cfg.max_accel_clauses && num_rels <= 64) {
        // Build linear transition adjacency: rel -> list of (clause_id, target_rel)
        std::vector<std::vector<std::pair<uint32_t, uint32_t>>> adj(num_rels);
        for (uint32_t ci = 0; ci < num_clauses; ++ci) {
            const HornClause& c = prob.clauses[ci];
            if (c.body.size() == 1 && c.head.has_value() && c.body[0].rel_id != c.head->rel_id) {
                adj[c.body[0].rel_id].emplace_back(ci, c.head->rel_id);
            }
        }

        std::set<std::vector<uint32_t>> seen_cycles;
        std::vector<uint32_t> path_cids;
        std::vector<bool> in_path(num_rels, false);
        uint32_t cycles_tried = 0;
        constexpr uint32_t kMaxCyclesTried = 64;

        std::function<void(uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t start_rel, uint32_t cur_rel, uint32_t depth) {
                if (res.num_accelerated >= cfg.max_accel_clauses || cycles_tried >= kMaxCyclesTried) {
                    return;
                }
                if (timeout && timeout->is_termination_requested()) return;
                if (depth >= cfg.max_cycle_len) return;

                for (const auto& [cid, nxt] : adj[cur_rel]) {
                    if (res.num_accelerated >= cfg.max_accel_clauses ||
                        cycles_tried >= kMaxCyclesTried) {
                        return;
                    }
                    if (nxt == start_rel && depth >= 1) {
                        std::vector<uint32_t> cyc = path_cids;
                        cyc.push_back(cid);
                        if (seen_cycles.insert(cyc).second) {
                            ++cycles_tried;
                            if (auto comp = compose_linear_cycle(prob, cyc)) {
                                auto shortcuts = accelerate_self_loop(prob, *comp, cfg);
                                for (auto& [sc, kvar] : shortcuts) {
                                    if (res.num_accelerated >= cfg.max_accel_clauses) break;
                                    sc.name = "accel_cyc_" + std::to_string(start_rel);
                                    uint32_t new_id = res.problem->add_clause(std::move(sc));
                                    size_t oidx = res.origins.size();
                                    res.origins.push_back(AccelClauseOrigin{new_id, cyc, kvar});
                                    res.clause_to_origin[new_id] = oidx;
                                    ++res.num_accelerated;
                                }
                            }
                        }
                    } else if (nxt > start_rel && !in_path[nxt] && depth + 1 < cfg.max_cycle_len) {
                        // Canonical start_rel = min rel_id in cycle avoids duplicate rotations
                        in_path[nxt] = true;
                        path_cids.push_back(cid);
                        dfs(start_rel, nxt, depth + 1);
                        path_cids.pop_back();
                        in_path[nxt] = false;
                    }
                }
            };

        for (uint32_t r = 0; r < num_rels && res.num_accelerated < cfg.max_accel_clauses; ++r) {
            if (adj[r].empty()) continue;
            in_path[r] = true;
            dfs(r, r, 0);
            in_path[r] = false;
        }
    }

    return res;
}

bool ChcAccelerator::cex_uses_accelerated(const AccelResult& accel,
                                          const ChcCounterexample& cex) noexcept {
    if (accel.origins.empty() || !cex.valid) return false;
    for (const CexNode& n : cex.nodes) {
        if (n.clause_id >= accel.num_orig_clauses) return true;
    }
    return false;
}

bool ChcAccelerator::expand_cex(const ChcProblem& orig_prob,
                                const AccelResult& accel,
                                const ChcCounterexample& accel_cex,
                                ChcCounterexample& out_orig_cex,
                                const TimeoutHandler* timeout,
                                const std::string& sat_solver,
                                uint32_t max_nodes) {
    if (!accel_cex.valid || accel_cex.nodes.empty() || accel_cex.root >= accel_cex.nodes.size()) {
        return false;
    }
    if (!cex_uses_accelerated(accel, accel_cex)) {
        out_orig_cex = accel_cex;
        return true;
    }
    if (!accel.problem) return false;

    const ChcProblem& acc_prob = *accel.problem;
    Theory& th = *orig_prob.th;

    // 1. Unfold `accel_cex` into a fresh tree so every visit of an accelerated node has its own `k`
    struct UnfoldedNode {
        uint32_t id = 0;
        uint32_t clause_id = 0;
        std::vector<uint32_t> children;
        TermVariable* k_var_fresh = nullptr;
        size_t origin_idx = SIZE_MAX;
    };
    std::vector<UnfoldedNode> tree;
    std::vector<Term*> tree_conjs;
    std::vector<TermVariable*> all_k_vars;

    std::function<bool(uint32_t, uint32_t&, std::vector<Term*>&)> unfold =
        [&](uint32_t dag_nid, uint32_t& out_tid, std::vector<Term*>& out_head_args) -> bool {
        if (tree.size() >= max_nodes || dag_nid >= accel_cex.nodes.size()) return false;
        const CexNode& dn = accel_cex.nodes[dag_nid];
        if (dn.clause_id >= acc_prob.clauses.size()) return false;
        const HornClause& c = acc_prob.clauses[dn.clause_id];
        if (dn.children.size() != c.body.size()) return false;

        std::unordered_map<TermVariable*, Term*> ren;
        for (TermVariable* v : c.vars) {
            ren[v] = th.create_fresh_term_variable("axu", v->sort());
        }
        if (c.constraint && c.constraint != th.true_term()) {
            tree_conjs.push_back(substitute_term(th, c.constraint, ren));
        }

        std::vector<uint32_t> ch_tids;
        ch_tids.reserve(c.body.size());
        for (size_t bi = 0; bi < c.body.size(); ++bi) {
            uint32_t ctid = 0;
            std::vector<Term*> ch_head;
            if (!unfold(dn.children[bi], ctid, ch_head)) return false;
            if (ch_head.size() != c.body[bi].args.size()) return false;
            for (size_t j = 0; j < ch_head.size(); ++j) {
                Term* ba = substitute_term(th, c.body[bi].args[j], ren);
                tree_conjs.push_back(th.mk_eq(ba, ch_head[j]));
            }
            ch_tids.push_back(ctid);
        }

        out_head_args.clear();
        if (c.head.has_value()) {
            out_head_args.reserve(c.head->args.size());
            for (Term* ha : c.head->args) {
                out_head_args.push_back(substitute_term(th, ha, ren));
            }
        }

        UnfoldedNode un;
        un.id = static_cast<uint32_t>(tree.size());
        un.clause_id = dn.clause_id;
        un.children = std::move(ch_tids);
        if (auto oit = accel.clause_to_origin.find(dn.clause_id); oit != accel.clause_to_origin.end()) {
            un.origin_idx = oit->second;
            TermVariable* orig_k = accel.origins[un.origin_idx].iter_var;
            if (auto rit = ren.find(orig_k); rit != ren.end() && rit->second->is_variable()) {
                un.k_var_fresh = rit->second->as_var();
                all_k_vars.push_back(un.k_var_fresh);
            } else {
                return false;
            }
        }
        out_tid = un.id;
        tree.push_back(std::move(un));
        return true;
    };

    uint32_t root_tid = 0;
    std::vector<Term*> root_head;
    if (!unfold(accel_cex.root, root_tid, root_head)) return false;

    // 2. Solve unfolded CEX tree and obtain small concrete integer values for all `k` counters
    ChcWorkerSolver w(th, WorkerMode::Standard, 0, timeout, sat_solver);
    for (Term* f : tree_conjs) w.assert_formula(f);
    if (orig_prob.has_datatypes()) {
        std::vector<Term*> sz_axioms;
        ChcVerifier::collect_dt_size_axioms(th, tree_conjs, sz_axioms);
        for (Term* ax : sz_axioms) w.assert_formula(ax);
    }

    // Build weighted sum of expanded steps: sum_u (k_u * cycle_len_u)
    Sort* is = th.int_sort();
    Sort* i2[2] = {is, is};
    std::vector<Term*> sum_terms;
    for (const UnfoldedNode& un : tree) {
        if (un.origin_idx != SIZE_MAX && un.k_var_fresh) {
            uint32_t clen = static_cast<uint32_t>(accel.origins[un.origin_idx].cycle_clauses.size());
            Term* t = (clen == 1)
                          ? static_cast<Term*>(un.k_var_fresh)
                          : static_cast<Term*>(th.term(th.get_function(smtlib::MUL, i2),
                                                       th.numeral(clen, is), un.k_var_fresh));
            sum_terms.push_back(t);
        }
    }
    Term* total_k_term = nullptr;
    if (sum_terms.size() == 1) {
        total_k_term = sum_terms[0];
    } else if (sum_terms.size() > 1) {
        total_k_term = th.term(th.get_function(smtlib::PLUS, i2), sum_terms);
    }

    // Try progressive bounds on total expanded steps so we get a compact verifiable CEX!
    const uint32_t budget = (max_nodes > tree.size())
                                ? (max_nodes - static_cast<uint32_t>(tree.size()))
                                : 0u;
    bool got_sat = false;
    if (total_k_term && budget > 0) {
        uint32_t tries[] = {std::min<uint32_t>(64u, budget),
                            std::min<uint32_t>(512u, budget),
                            budget};
        for (uint32_t lim : tries) {
            w.push(1);
            w.assert_formula(th.term(th.get_function(smtlib::LEQ, i2),
                                     total_k_term, th.numeral(lim, is)));
            LBool sr = w.check_sat();
            if (sr == LBool::SAT) {
                got_sat = true;
                break;
            }
            w.pop(1);
            if (sr == LBool::UNKNOWN) break;
        }
    }
    if (!got_sat) {
        if (w.check_sat() != LBool::SAT) return false;
    }

    // Extract concrete k values for each accelerated node
    std::vector<uint32_t> k_vals(tree.size(), 0);
    uint64_t est_nodes = 0;
    for (size_t i = 0; i < tree.size(); ++i) {
        const UnfoldedNode& un = tree[i];
        if (un.origin_idx == SIZE_MAX) {
            ++est_nodes;
            continue;
        }
        Term* kv = w.eval(un.k_var_fresh);
        if (!kv || !kv->is_constant() || !kv->as_const()->is_numeral()) return false;
        const Rational& r = kv->as_const()->rational();
        if (!r.is_integral() || r < Rational::one()) return false;
        BigInt bi = r.numerator();
        if (bi > BigInt(max_nodes)) return false;
        uint32_t kval = static_cast<uint32_t>(bi.to_i64());
        k_vals[i] = kval;
        est_nodes += static_cast<uint64_t>(kval) * accel.origins[un.origin_idx].cycle_clauses.size();
        if (est_nodes > max_nodes) return false;
    }

    // 3. Reconstruct expanded ChcCounterexample using ONLY original clause IDs!
    out_orig_cex = {};
    out_orig_cex.valid = true;
    out_orig_cex.nodes.reserve(static_cast<size_t>(est_nodes));

    std::function<uint32_t(uint32_t)> emit = [&](uint32_t tid) -> uint32_t {
        const UnfoldedNode& un = tree[tid];
        if (un.origin_idx == SIZE_MAX) {
            std::vector<uint32_t> new_ch;
            new_ch.reserve(un.children.size());
            for (uint32_t ctid : un.children) new_ch.push_back(emit(ctid));
            CexNode cn;
            cn.id = static_cast<uint32_t>(out_orig_cex.nodes.size());
            cn.clause_id = un.clause_id;
            cn.children = std::move(new_ch);
            out_orig_cex.nodes.push_back(std::move(cn));
            return out_orig_cex.nodes.back().id;
        }

        // Accelerated linear node: unroll `k_vals[tid]` repetitions of `cycle_clauses`
        uint32_t cur_child = emit(un.children[0]);
        const auto& cyc = accel.origins[un.origin_idx].cycle_clauses;
        for (uint32_t rep = 0; rep < k_vals[tid]; ++rep) {
            for (uint32_t orig_cid : cyc) {
                CexNode cn;
                cn.id = static_cast<uint32_t>(out_orig_cex.nodes.size());
                cn.clause_id = orig_cid;
                cn.children = {cur_child};
                out_orig_cex.nodes.push_back(std::move(cn));
                cur_child = out_orig_cex.nodes.back().id;
            }
        }
        return cur_child;
    };

    out_orig_cex.root = emit(root_tid);
    return true;
}

} // namespace helix::chc
